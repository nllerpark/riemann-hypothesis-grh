"""Reduce the joint proof-term comparison into a portable receipt and selected witness paths."""
import argparse
from collections import Counter, deque
from hashlib import sha256
import json
from pathlib import Path

WITNESSES = ['New.grh','New.Filling.sum_secondMoment_le_exact','New.Data.isNearIsometry_e₀_comp_scaledPoincare',
   'New.Data.seesaw_identity','New.Selmer.exists_mFoldTwist_hasDivisibleSelmerLengthLe',
   'New.exists_isRegularFamily','New.Data.heightLe_liftDeterminant_ratio','New.Data.exists_chainDeterminant_one_div_eq',
   'New.Filling.joint_failure_of_child_price','New.card_mul_sum_det_eq_zero_le_averaged','New.traceCut_error_sq_le',
   'TrackA30.Conductor.LFunction_ne_zero_of_half_lt_re','OrbitalMasses.Nonvanishing.priced_cover']

WITNESSES += [
    'New.Filling.sum_norm_reducedCharMean_sq_le',
    'New.Filling.re_sum_coeff_mul_trace_besselTranslate_le',
    'New.Filling.sum_norm_reducedCharMean_sq_conductor',
    'New.Data.conductorShell_localTracePrice',
    'New.Data.projectedSource_conductorShell',
    'New.Filling.trace_besselTranslate_eq_mul_reducedChar',
    'New.Filling.besselTranslate',
    'New.Floors.IntegralPlace.IsLargeLatticeData.massIntegral_le_main_add_error',
    'New.Filling.sum_norm_sum_cosetAmplitude_sq_le',
    'New.Filling.secondMoment_covered_fixer_le',
    'New.Data.raw_second_flag',
    'TrackA35.Final.Rebuilt.TrackA34.Repriced.New.Filling.HasAmplitudeBlocks.localTrace_error_price',
    'TrackA35.Cumulative.Rebuilt.TrackA35.Final.Rebuilt.TrackA34.Repriced.New.Data.projectedSource_half_count',
]

def digest(p):
    h=sha256()
    with p.open('rb') as f:
        for b in iter(lambda:f.read(1<<20),b''):h.update(b)
    return h.hexdigest()

def read_graph(file):
    ownership={}; edges={}
    for line in file.open():
        d,m,k,*deps=line.rstrip('\n').split('\t');ownership[d]=m
        dest=edges.setdefault(d,[]);dest.extend((p,k) for p in deps)
    return ownership,edges

def paths(edges, roots):
    out={}
    for root in roots:
        q=deque([root]);previous={root:(None,None)}
        while q:
            u=q.popleft()
            for v,k in edges[u]:
                if v not in previous:previous[v]=(u,k);q.append(v)
        def trace(n):
            if n not in previous:return None
            ret=[]
            while n!=root:
                p,k=previous[n];ret.append([p,k,n]);n=p
            return ret[::-1]
        out[root]={n:trace(n) for n in WITNESSES}
    return out

def main(d,out):
    sides=[('readable',['riemannHypothesis','LFunction_eq_zero_re']),('release',['OrbitalMasses.riemannHypothesis','OrbitalMasses.generalizedRiemannHypothesis'])]
    names={};loc={};res={};hashed={}
    for name,roots in sides:
        stem=d/(name+'.tsv');own,graph=read_graph(stem);loc[name]=set(own)
        np=stem.with_suffix('.tsv.names');names[name]=set(np.read_text().splitlines())
        if len(names[name])!=sum(1 for _ in np.open()):raise ValueError('duplicate kernel name')
        am=Counter(m for m in own.values() if m.startswith('New.A30.'))
        res[name]={'roots':roots,'distinct_kernel_names':len(names[name]),'project_names':len(own),'a30_modules':dict(sorted(am.items())),
                   'a30_names':sorted(n for n,m in own.items() if m.startswith('New.A30.')),
                   'bessel_suffix_matches':{s:sorted(n for n in own if n==s or n.endswith('.'+s)) for s in ['New.Filling.sum_norm_reducedCharMean_sq_le','New.Filling.re_sum_coeff_mul_trace_besselTranslate_le','New.Data.conductorShell_localTracePrice']},'paths':paths(graph,roots)}
        for p in [np,stem]:hashed[p.name]=digest(p)
    bd=d/'body-diff.tsv';pairs=d/'paired-roots.tsv';rows=[line.split('\t') for line in bd.read_text().splitlines()[1:]]
    if set(x[0] for x in rows)!=loc['readable']&loc['release']:raise ValueError('incomplete shared body table')
    if any(x.split('\t')[2:]!=['equal','different'] for x in pairs.read_text().splitlines()):raise ValueError('public types or bodies unexpected')
    for p in [bd,pairs,d/'correspondence-bodies.tsv']:hashed[p.name]=digest(p)
    answer={'comparison':res,'all_shared_kernel_names':len(names['readable']&names['release']),
            'only_readable_kernel_names':len(names['readable']-names['release']), 'only_release_kernel_names':len(names['release']-names['readable']),
            'shared_project_names':len(rows),'only_readable_project_names':len(loc['readable']-loc['release']),
            'only_release_project_names':len(loc['release']-loc['readable']),
            'shared_type_body_counts':dict(sorted(Counter(f'{t} / {b}' for _,t,b in rows).items())),
            'selected_shared_declarations':{n:{'type':t,'body':b} for n,t,b in rows if n in WITNESSES},
            'paired_roots':[x.split('\t') for x in pairs.read_text().splitlines()],'table_sha256':hashed}
    out.write_text(json.dumps(answer,indent=2,ensure_ascii=False)+'\n')

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('comparison_directory',type=Path);p.add_argument('output',type=Path)
    a=p.parse_args();main(a.comparison_directory,a.output)
