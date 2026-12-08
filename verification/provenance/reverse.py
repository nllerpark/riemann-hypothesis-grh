"""Remove an actual local declaration in a shadow module; require the expected compiler error."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile


CASES = {
    'incidence': ('New.A30.AveragedIncidence', 'card_mul_sum_det_eq_zero_le_averaged', 'end New', 'New.A30.FlagSupply'),
    'flag': ('New.A30.FlagSupply', 'joint_failure_of_child_price', 'variable [S.IsAdmissible] [WeilData E]', 'New.A30.FlagSupply'),
    'trace': ('New.A30.ConvolutionTrace', 'traceCut_error_sq_le', 'end New', 'New.A30.LocalTracePrice'),
    'a30-conductor': ('New.A30.ConductorCut','conductorShell_localTracePrice','/-- On every datum','New.A30.ConductorCut'),
    'a30-shell': ('New.A30.ConductorShell','sum_norm_reducedCharMean_sq_conductor','end New.Filling','New.A30.ConductorCut'),
    'readable': ('New.Reduction.OneSidedBound', 'grh', 'end New', 'Main'),
}

def source(p):
    return Path(*p.split('.')).with_suffix('.lean')

def run(project, case, scratch):
    producer, name, following, consumer = CASES[case]
    lib = project / '.lake/build/lib/lean'
    original = (project/'src'/source(producer)).read_bytes()
    s = original.decode()
    start = re.search(rf'^(?:theorem|lemma) {name}\b', s, re.M).start()
    end = s.index('\n' + following, start)
    doc = s[:start].rstrip()
    if doc.endswith('-/'):
        start = doc.rindex('/--')
    edited = s[:start] + '\n' + s[end+1:]
    with tempfile.TemporaryDirectory(dir=scratch) as t:
        tmp = Path(t)
        # Overlay the entire project namespace. Caches in the source repositories are read-only.
        top = source(producer).parts[0]
        for p in (lib/top).rglob('*.olean*'):
            if not p.is_file() or (p.relative_to(lib).parent == source(producer).parent and p.name.startswith(source(producer).stem+'.olean')):
                continue
            q = tmp/p.relative_to(lib)
            q.parent.mkdir(exist_ok=True, parents=True)
            q.symlink_to(p)
        p = tmp/source(producer)
        p.parent.mkdir(parents=True,exist_ok=True)
        p.write_text(edited)
        path = [tmp,lib,*sorted((project/'.lake/packages').glob('*/.lake/build/lib/lean'))]
        env = {**os.environ,'LEAN_PATH':os.pathsep.join(map(str,path)),
               'ELAN_TOOLCHAIN':(project/'lean-toolchain').read_text().strip()}
        flags = ['lean','--tstack=400000','-DautoImplicit=false','-DrelaxedAutoImplicit=false','-DmaxSynthPendingDepth=3','-DmaxHeartbeats=4000000']
        def compile_file(mod, output=False):
            pp=source(mod);cmd=flags+(['-o',str(pp.with_suffix('.olean'))] if output else [])+[str(pp)]
            return subprocess.run(cmd,cwd=tmp,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        prod = compile_file(producer, output=(producer != consumer))
        if producer != consumer:
            if prod.returncode:
                raise RuntimeError(prod.stdout)
            cp = tmp/source(consumer);cp.parent.mkdir(exist_ok=True,parents=True);cp.write_bytes((project/'src'/source(consumer)).read_bytes())
            failed = compile_file(consumer)
        else:
            failed = prod
        lines = [l for l in failed.stdout.splitlines() if ': error' in l and name in l and ('unknown' in l.lower() or 'Invalid field' in l)]
        if not lines or failed.returncode != 1:
            raise RuntimeError(f'Expected missing {name}, obtained {failed.returncode}: {failed.stdout}')
        return {'case':case,'producer':producer,'consumer':consumer,'deleted':name,
                'producer_source_sha256':sha256(original).hexdigest(),
                'consumer_source_sha256':sha256((project/'src'/source(consumer)).read_bytes()).hexdigest(),
                'edited_source_sha256':sha256(edited.encode()).hexdigest(),
                'producer_exit':prod.returncode,'consumer_exit':failed.returncode,'diagnostic':lines}

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('project',type=Path);p.add_argument('case',choices=CASES);p.add_argument('scratch',type=Path);p.add_argument('output',type=Path)
    a=p.parse_args();a.output.write_text(json.dumps(run(a.project.resolve(),a.case,a.scratch.resolve()),indent=2)+'\n')
