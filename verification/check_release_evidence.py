"""Read-only checks of the retained proof inputs and the historical verification receipts."""
import gzip
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
RECEIPTS = ROOT / 'verification/receipts'


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def read_json(path):
    return json.loads(path.read_text())


def main():
    record = read_json(RECEIPTS / 'receipt-provenance.json')
    inventory = RECEIPTS / 'checked-inputs.sha256'
    require(sha(inventory.read_bytes()) == record['input_list_sha256'], 'Changed proof input list')
    entries = {}
    for line in inventory.read_text().splitlines():
        digest, name = line.split('  ', 1)
        require(name not in entries, f'Duplicate input {name}')
        entries[name] = digest
        require(sha((ROOT / name).read_bytes()) == digest, f'Changed proof input {name}')
    sources = {p.relative_to(ROOT).as_posix() for top in ['src', 'OrbitalMasses']
               for p in (ROOT / top).rglob('*') if p.is_file()}
    inputs = {'GRH.lean', 'lean-toolchain', 'lakefile.toml', 'lake-manifest.json', 'verify.sh',
              'verification/Closure.lean', 'verification/SourceHashes.lean', 'verification/Statements.lean',
              'verification/audit.py', 'verification/replay.py'}
    require(set(entries) == sources | inputs, 'Proof input coverage changed')
    for name, digest in record['receipt_sha256'].items():
        require(sha((RECEIPTS / name).read_bytes()) == digest, f'Changed receipt {name}')
    replay = read_json(RECEIPTS / 'replay.json')
    scope = read_json(RECEIPTS / 'core-scope.json')
    require(replay['roots'] == scope['roots'] and replay['replay_exit'] == replay['export_exit'] == 0,
            'Root or replay status mismatch')
    require((RECEIPTS / 'verification-status.txt').read_text().strip() == 'verify.sh exit=0',
            'Source checkout verification status')
    require(replay['result'] in (RECEIPTS / 'con-ron.log').read_text(), 'Replay count mismatch')
    comp = RECEIPTS / 'provenance'
    evidence = read_json(comp / 'upstream-comparison.json')
    require(sha(gzip.decompress((comp / 'shared-bodies.tsv.gz').read_bytes())) ==
            evidence['table_sha256']['body-diff.tsv'], 'Shared declaration table mismatch')
    retained = ['New.Data.seesaw_identity', 'New.Selmer.exists_mFoldTwist_hasDivisibleSelmerLengthLe',
                'New.exists_isRegularFamily', 'New.Data.heightLe_liftDeterminant_ratio',
                'New.Data.exists_chainDeterminant_one_div_eq']
    old = ['New.Filling.sum_norm_reducedCharMean_sq_le',
           'New.Filling.re_sum_coeff_mul_trace_besselTranslate_le']
    new = ['New.Filling.joint_failure_of_child_price', 'New.card_mul_sum_det_eq_zero_le_averaged',
           'New.traceCut_error_sq_le']
    for name in retained:
        require(evidence['selected_shared_declarations'][name] == {'type':'equal','body':'equal'}, name)
    for edition in ['readable', 'release']:
        for root, paths in evidence['comparison'][edition]['paths'].items():
            for name in retained + old + new:
                path = paths[name]
                expected = name in retained or name in (new if edition == 'release' else old)
                require(bool(path) == expected, f'{root} membership of {name}')
                if path:
                    require(path[0][0] == root and path[-1][-1] == name and
                            all(a[-1] == b[0] for a,b in zip(path,path[1:])), f'Broken path to {name}')
    for item in comp.glob('*-removal.json'):
        receipt = read_json(item)
        require(receipt['consumer_exit'] == 1 and any(receipt['deleted'] in line
                for line in receipt['diagnostic']), f'Missing removal diagnostic in {item.name}')
        if item.name.startswith('pruned-'):
            for role in ['producer', 'consumer']:
                src = ROOT / 'src' / (receipt[role].replace('.', '/') + '.lean')
                require(sha(src.read_bytes()) == receipt[role + '_source_sha256'], f'Changed {src}')
    print(f'{len(entries)} proof and build inputs matched; inherited receipts and both dependency comparisons matched.')


if __name__ == '__main__':
    main()
