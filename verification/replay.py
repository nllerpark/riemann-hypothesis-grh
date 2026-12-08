"""Export the release roots and replay the resulting file without a Lean search path."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time

parser = argparse.ArgumentParser()
parser.add_argument('--keep-export', action='store_true',help='retain the checked kernel terms locally')
parser.add_argument('--supplement', help='named supplementary certificate from supplementary-roots.json')
args = parser.parse_args()
out = Path('.verification')
module = 'GRH'
roots = ['OrbitalMasses.riemannHypothesis', 'OrbitalMasses.generalizedRiemannHypothesis']
if args.supplement:
    groups = json.loads(Path('verification/supplementary-roots.json').read_text())
    if args.supplement not in groups:
        parser.error('unknown supplementary group')
    group = groups[args.supplement]
    roots = group['roots']
    module = group['module']
    out = out/'supplementary'/args.supplement
out.mkdir(parents=True,exist_ok=True)
(out/"replay.json").unlink(missing_ok=True)
tools = Path(subprocess.check_output(['lean', '--print-prefix'], text=True).strip()) / 'bin'

def digest(path):
    h = hashlib.sha256()
    with path.open('rb') as f:
        for block in iter(lambda: f.read(8 << 20), b''):
            h.update(block)
    return h.hexdigest()

def inspect_export(terms):
    # Read only name fragments and theorem records. The kernel checks all records.
    # Only complete hierarchical names matching the selected roots can identify their theorem
    # records. Different target namespaces can share the same terminal name.
    targets = {tuple(name.split('.')):name for name in roots}
    prefixes = {path[:k] for path in targets for k in range(1,len(path)+1)}
    labels = {path[-1].encode() for path in prefixes}
    relevant = {0:()}
    ids, checked = {}, {}
    h = hashlib.sha256()
    with terms.open('rb') as rows:
        for row in rows:
            h.update(row)
            if b'"in":' in row and any(label in row for label in labels):
                obj = json.loads(row)
                part = obj.get('str', {})
                parent = relevant.get(part.get('pre'))
                if parent is not None:
                    path = (*parent,part.get('str'))
                    if path in prefixes:
                        relevant[obj['in']] = path
                        if path in targets:
                            ids[obj['in']] = targets[path]
            elif row.startswith(b'{"thm":'):
                data = json.loads(row)['thm']
                if data['name'] in ids:
                    checked[ids[data['name']]] = {'name_id':data['name'],'type_id':data['type'],'value_id':data['value']}
    if set(checked) != set(roots):
        raise ValueError('Principal theorem records absent from export: '+str(checked))
    return h.hexdigest(), checked

with tempfile.TemporaryDirectory(dir=out) as temp:
    terms = Path(temp) / 'terms.ndjson'
    start = time.monotonic()
    with terms.open('wb') as stream:
        subprocess.run([tools/'leanexport', module, '--', *roots], stdout=stream, check=True)
    export_seconds = time.monotonic() - start
    env = dict(os.environ)
    env.pop('LEAN_PATH', None)
    start = time.monotonic()
    with (out/'con-ron.log').open('w') as log:
        subprocess.run([tools/'con-ron', '--verified', '--jobs=4', terms], env=env,
                       stdout=log, stderr=subprocess.STDOUT, check=True)
    replay_seconds = time.monotonic() - start
    result = (out/'con-ron.log').read_text()
    print(result, end='')
    export_hash, records = inspect_export(terms)
    accepted = re.search(r'accepted ([0-9,]+) declarations \(\-\-verified\)', result)
    if not accepted:
        raise ValueError('Independent checker acceptance record missing')
    receipt = dict(module=module, export_seconds=round(export_seconds,3), con_ron_seconds=round(replay_seconds,3), roots=roots, theorem_records=records, accepted_declarations=int(accepted[1].replace(',','')),
                   export_bytes=terms.stat().st_size, export_sha256=export_hash,
                   export_exit=0, replay_exit=0, kernel_mode='verified', result=result.strip(),
                   tools={n: digest(tools/n) for n in ['lean','leanchecker','leanexport','con-ron']})
    (out/'replay.json').write_text(json.dumps(receipt, indent=2)+'\n')
    if args.keep_export:
        os.replace(terms,out/'terms.ndjson')
