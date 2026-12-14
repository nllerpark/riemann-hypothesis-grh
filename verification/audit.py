"""Release integrity, build inputs, and the union of the two kernel predecessor graphs."""
import csv
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

root = Path.cwd()
out = root / '.verification'
roots = ['OrbitalMasses.riemannHypothesis','OrbitalMasses.generalizedRiemannHypothesis']
standard = {'propext','Classical.choice','Quot.sound'}

def require(condition, message):
    if not condition:
        raise SystemExit(message)

def digest(path):
    h = hashlib.sha256()
    with path.open('rb') as f:
        for block in iter(lambda: f.read(1 << 20), b''):
            h.update(block)
    return h.hexdigest()

def output(name, data):
    (out/name).write_text(json.dumps(data, indent=2, sort_keys=True)+'\n')

def integrity():
    files = {}
    for line in Path('SHA256SUMS').read_text().splitlines():
        h,n = line.split('  ',1)
        p = Path(n)
        require(n not in files and not p.is_absolute() and '..' not in p.parts, n)
        require(p.is_file() and not p.is_symlink() and p.resolve().is_relative_to(root), 'nonlocal entry: '+n)
        require(digest(p)==h, 'SHA-256 mismatch: '+n)
        files[n] = h
    actual = set()
    for directory, dirs, names in os.walk(root):
        if Path(directory) == root:
            dirs[:] = [d for d in dirs if d not in {'.git','.lake','.verification'}]
        for n in dirs:
            require(not (Path(directory)/n).is_symlink(),'symlinked source directory: '+n)
        for n in names:
            path = (Path(directory)/n).relative_to(root)
            if str(path) not in {'SHA256SUMS','.git'}:
                actual.add(str(path))
    require(actual == set(files), 'distribution coverage mismatch: '+str(sorted(actual.symmetric_difference(files))[:15]))
    print(f'{len(files)} distribution checksums matched')

def check_source_tokens(paths):
    # Recognize Lean nested block comments before testing the prohibited words.
    candidates = re.compile(r'\b(?:sorryAx|sorry|admit|axiom|native_decide)\b')
    token = re.compile(r'/-|-/|--[^\n]*|"(?:\\.|[^"\\])*"|\b(?:sorryAx|sorry|admit|axiom|native_decide)\b')
    block = re.compile(r'/-|-/')
    for p in paths:
        s = p.read_text()
        if not candidates.search(s): continue
        pos,depth=0,0
        while match := (block if depth else token).search(s,pos):
            pos=match.end()
            t=match.group()
            if t=='/-': depth+=1
            elif t=='-/': depth-=1
            elif candidates.fullmatch(t): raise SystemExit(f'{p}:{s.count(chr(10),0,pos)+1}: {t}')
        require(depth==0, 'comment mismatch: '+str(p))

def supplementary_sources():
    rows = list(csv.DictReader(Path('supplementary/PROVENANCE.tsv').open(),delimiter='\t'))
    checked = {Path(row['path']) for row in rows}
    require(checked==set(Path('supplementary').rglob('*.lean')),'supplement source coverage')
    for row in rows:
        require(digest(Path(row['path']))==row['release_sha256'],'changed supplement source')
    check_source_tokens(checked)
    print(f'{len(checked)} separately declared supplement sources matched')

def environment():
    out.mkdir(exist_ok=True)
    version = subprocess.check_output(['lean','--version'],text=True).strip()
    require('4.35.0' in version and 'eb6cafb' in version, 'unexpected Lean build: '+version)
    deps = {}
    for pkg in json.loads(Path('lake-manifest.json').read_text())['packages']:
        name = pkg['name']
        cmd = ['git','--no-optional-locks','-C',str(root/'.lake/packages'/name)]
        rev = subprocess.check_output(cmd+['rev-parse','HEAD'],text=True).strip()
        require(rev == pkg['rev'], 'package revision: '+name)
        subprocess.run(cmd+['diff','--quiet','HEAD'],check=True)
        deps[name] = rev
    rows = list(csv.DictReader(open('FILE_PROVENANCE_MANIFEST.tsv'),delimiter='\t'))
    for row in rows:
        require(digest(Path(row['path']))==row['sha256'], 'frozen source bytes: '+row['path'])
    paths = [Path(row['path']) for row in rows]+[Path('GRH.lean'),*sorted(Path('verification').glob('*.lean'))]
    check_source_tokens(paths)
    output('environment.json',dict(lean=version,packages=deps,checked_sources=len(paths),
           python=sys.version.split()[0],lake=subprocess.check_output(['lake','--version'],text=True).strip(),
           git=subprocess.check_output(['git','--version'],text=True).strip()))

def graph():
    source = {r['module']:Path(r['path']) for r in csv.DictReader(open('FILE_PROVENANCE_MANIFEST.tsv'),delimiter='\t')}
    source['GRH'] = Path('GRH.lean')
    inv = {m:int(n) for m,n in csv.reader((out/'inventory.tsv').open(),delimiter='\t')}
    require(source.keys()<=inv.keys(), 'retained module missing from release environment')
    # Each Lake module trace identifies the precise normalized source input, including
    # its location. Recompute the hash using the pinned build tool implementation.
    lake_hashes = dict(row.split('\t') for row in subprocess.check_output(
        ['lake','env','lean','--run','verification/SourceHashes.lean'],text=True).splitlines())
    require(lake_hashes.keys()==source.keys(), 'Lake input hash coverage')
    build_root = (root/'.lake/build').resolve()
    require(build_root.is_relative_to(root) and build_root == root/'.lake/build', 'external project build directory')
    compiled = {}
    # resolved-oleans.tsv lists the project modules of the actual import closure of GRH.
    for m,f in csv.reader((out/'resolved-oleans.tsv').open(),delimiter='\t'):
        require(m in source, 'compiled project module without a provenance row: '+m)
        expected=root/'.lake/build/lib/lean'/(m.replace('.','/')+'.olean')
        require(Path(f).resolve()==expected and expected.is_file() and not expected.is_symlink(), 'foreign olean: '+m)
        trace = json.loads(expected.with_suffix('.trace').read_text())
        source_path = (root / source[m]).resolve()
        direct_inputs = dict(trace['inputs'])
        require(direct_inputs.get(str(source_path)) == lake_hashes[m], 'stale compiled source: '+m)
        compiled[m] = digest(expected)
    require(compiled.keys()==source.keys(),'module/artifact coverage mismatch')
    (out/'olean-sha256.tsv').write_text(''.join(f'{m}\t{h}\n' for m,h in sorted(compiled.items())))
    wanted = {'New.Data.seesaw_identity','New.Selmer.exists_mFoldTwist_hasDivisibleSelmerLengthLe',
              'New.exists_isRegularFamily','New.Data.heightLe_liftDeterminant_ratio','New.Data.exists_chainDeterminant_one_div_eq'}
    axioms,visited,required=set(),set(),set(roots)
    analytic_owners = {
        'RiemannHypothesis':'Mathlib.NumberTheory.LSeries.RiemannZeta',
        'riemannZeta':'Mathlib.NumberTheory.LSeries.RiemannZeta',
        'DirichletCharacter.LFunction':'Mathlib.NumberTheory.LSeries.DirichletContinuation',
        'DirichletLZerosOnLine':'Statements',
    }
    analytic={}
    counts={}; parents={}
    for fields in csv.reader((out/'closure.tsv').open(),delimiter='\t',quoting=csv.QUOTE_NONE):
        n,m,k,*edges=fields
        require(n not in visited,'duplicate graph node: '+n)
        visited.add(n); required.update(edges)
        if k=='axiom': axioms.add(n)
        require(k!='unsafe','unsafe proof predecessor: '+n)
        if n in analytic_owners:
            require(m==analytic_owners[n],'unexpected analytic definition owner: '+n)
            if m=='Statements':
                p=source[m]
            else:
                p=Path('.lake/packages/mathlib')/(m.replace('.','/')+'.lean')
            analytic[n]={'module':m,'source':p.as_posix(),'source_sha256':digest(p)}
        counts[m]=counts.get(m,0)+1
        for dep in edges:
            if dep not in visited and dep not in parents: parents[dep]=n
    require(analytic.keys()==analytic_owners.keys(),'missing analytic definition')
    output('analytic-objects.json',analytic)
    require(required==visited,'graph has dangling edges or unexpected nodes')
    require(all(inv[m] >= count for m,count in counts.items()),'inconsistent module ownership counts')
    require(axioms==standard,'kernel axiom closure: '+str(sorted(axioms)))
    require(wanted<=visited,'reported inherited theorem absent from graph')
    cover={'OrbitalMasses.Nonvanishing.priced_cover','OrbitalMasses.SingleOrbit.local_supply'}
    require(cover<=visited,'single-orbit supply missing from closure')
    parallel={'New.grh','New.eventually_primeRemainder_real_logarithmic_totient'}
    require(not (parallel & visited),'unexpected shortcut or changed dependency path')
    local_results = {
        'New.Data.exists_colengthDvd_gaugeLe_compositeLift',
        'New.Data.exists_err_gaugeLe_compositeLift',
        'New.Selmer.summand_defect_le_at_place',
        'New.Selmer.normLength_dualDefect_le_of_isSummandClass',
        'New.Selmer.normLength_dualDefect_le_defectBound_of_isTameType',
        'New.Selmer.crystalline_bound_le_defectBound',
        'New.Selmer.two_mul_tame_exponent_le_defectBound',
        'New.Lift.hasCupExponent_of_isTameType',
        'New.Selmer.CrystallineSizes.hasCupExponent_of_cube_le',
        'New.Selmer.LettersReadThick.hasCupExponent_of_le',
        'New.Selmer.normLength_dualDefect_le_of_noMultipleNear',
        'New.Lift.KummerChart.dualDefect_eq_zero_and_dualDefect_le',
        'New.Congruences.FontaineLaffaille.KummerChart.dualDefect_eq_zero_of_two_mul_lt',
        'New.Congruences.FontaineLaffaille.dualDefect_eq_zero_of_letterWindows',
        'New.Congruences.FontaineLaffaille.exists_unramFL_realization_of_isCrystalline',
        'New.Congruences.FontaineLaffaille.LiftedUnramFLModule.gr_projective',
        'TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.span_short_integralRamified_eq_top',
        'TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.exists_rank_collision',
    }
    require(local_results <= visited, 'missing reviewed local arithmetic dependency')
    chains={}
    for n in sorted(wanted | local_results):
        path=[n]
        while path[-1] not in roots:path.append(parents[path[-1]])
        chains[n]=list(reversed(path))
    output('inherited-paths.json', {n: chains[n] for n in wanted})
    output('local-arithmetic-paths.json', {n: chains[n] for n in local_results})
    src_lines=sum(len(p.read_bytes().splitlines()) for p in source.values())
    core_audit = list(Path('verification').glob('*.lean'))
    all_audit = list(Path('verification').rglob('*.lean'))
    supplements = list(Path('supplementary').rglob('*.lean'))
    output('statistics.json',dict(roots=roots,transitive_declarations=len(visited),local_reachable=sum(counts.get(m,0) for m in source),
          local_module_declarations=sum(inv[m] for m in source),proof_source_files=len(source),proof_source_lines=src_lines,
          audit_source_files=len(all_audit),audit_source_lines=sum(len(p.read_bytes().splitlines()) for p in all_audit),
          core_audit_source_files=len(core_audit),core_audit_source_lines=sum(len(p.read_bytes().splitlines()) for p in core_audit),
          optional_proof_sources=len(supplements),optional_proof_source_lines=sum(len(p.read_bytes().splitlines()) for p in supplements),
          defining_modules=len(counts),axioms=sorted(axioms),single_orbit_dependencies=sorted(cover),parallel_roots_outside_closure=sorted(parallel),graph_sha256=digest(out/'closure.tsv')))
    print((out/'statistics.json').read_text())
    (out/'reachable-modules.tsv').write_text('module\treachable\tin_module\n'+''.join(f'{m}\t{counts.get(m,0)}\t{inv[m]}\n' for m in sorted(source)))
    log=(out/'theorems.log').read_text()
    for name in roots:
        hit=re.search(re.escape(name)+r"'? depends on axioms:\s*\[([^\]]*)\]",log)
        require(hit and set(t.strip() for t in hit[1].split(','))==standard,'printed axiom mismatch: '+name)

{'integrity':integrity,'environment':environment,'graph':graph,'supplementary-sources':supplementary_sources}[sys.argv[1]]()
