# External full reproduction, run 50703607467

[GitHub Actions run](https://github.com/nllerpark/riemann-hypothesis-grh/actions/runs/50703607467) completed with conclusion `success` on December 21, 2026 at 04:43:37 UTC (attempt 1). The tested checkout was `1ce27bc64eb177ef521241496175bc6197e80db8` on `ci/reproduction-fl-v2`, dispatched through `.github/workflows/verify.yml`. The frozen mathematical baseline was `016d66a5ae6ac471915c35715fb4942966540639`. The `receipt-only` job was skipped and all nine full-mode jobs succeeded, including final certification.

## Evidence retained

The nine `experimental-*` directories contain all 32 original files from the downloaded small artifacts in `.verification/external-50703607467/`, copied byte-for-byte, with their original artifact names and internal filenames. They include the four build logs, metrics and cumulative chains, the preflight identity, live audit logs and metrics, export and replay records, and the original [certification report](experimental-full-certification-1/certification.json). The original payloads total 454,356 bytes. The large `experimental-build-*` checkpoint archives and `experimental-export-1` export payload are represented by their recorded hash and size and GitHub artifact metadata.

The three metadata files are selected fields retrieved on December 21, 2026 from the GitHub Actions REST API for `nllerpark/riemann-hypothesis-grh`, formatted as JSON for retention:

- [`github-run.json`](github-run.json) — `GET /actions/runs/50703607467`.
- [`github-jobs.json`](github-jobs.json) — `GET /actions/runs/50703607467/attempts/1/jobs`.
- [`github-artifacts.json`](github-artifacts.json) — `GET /actions/runs/50703607467/artifacts` (14 artifacts, including the four build checkpoints and the export).

GitHub artifact digests identify the uploaded archive bytes. The per-file hashes in this directory identify the extracted files and metadata snapshots. Fresh artifact download was unavailable during the audit; the GitHub ZIP digests were recorded as returned by the API, without independently recomputing them from ZIP bytes. The retained chain and certification were checked against the existing downloaded evidence. The large checkpoint and export bytes were verified by the hosted workflow, and are not present in this evidence directory.

## Promotion audit

- The received preflight identity matches the run ID, attempt, repository, workflow path, branch, exact SHA and Linux x86_64 GitHub-hosted environment from the actual run and job metadata. All nine required full-mode jobs succeeded on `ubuntu-24.04`; the certification download and certification steps succeeded. Every build, audit, export and replay receipt producer matches its actual GitHub runner name. Available command timestamps fall within the corresponding job timestamps.
- The live source-freeze report computed from the experimental branch matched every field of the original preflight source report. The frozen input list has 1,350 entries, SHA-256 `e8443481cb2957eef946b5143ebb0985e8cf36eb2c6d605f77fb25649fd21c63`; the mathematical source-tree SHA-256 is `6d5dc2919853137a26a6bf9bf17a6673835cd3a1668106acca29330ec434683f`. The lockfile, package revisions and pinned Lean toolchain match. The Git diff from the frozen baseline to the tested SHA contains CI infrastructure and distribution-manifest changes only.
- The tested `pipeline.certify_full` was called offline with the downloaded artifacts, original identity and actual GitHub job and evidence-download conclusions. Its result matched the complete original certification JSON. This checks cumulative source/run/attempt/parent provenance, tool hashes, expected module inventory counts (496, 596, 940, 1,339), build log and metrics SHA-256, command and exit status, audit log and metrics hashes, package pins, root signatures and axiom list, local closure counts and graph SHA-256, export identity and two theorem records, and the verified-mode replay command, exit status and acceptance count. The four build metrics report 496, 100, 344 and 399 newly built modules respectively.
- The external theorem and `con-ron` logs are byte-identical to the December 14 local logs. The three `leanchecker` module lines agree with the local log, in a different order. The graph SHA-256 is `ccc82cd3ee31f369f882e1260ac484261bbebea3e55e181aab53dc1bc71dadc8` (229,785 constants, 59,383 project dependencies, only `Classical.choice`, `Quot.sound`, `propext`). The raw export has 5,086,968,352 bytes, SHA-256 `ca3842a5976bf929b6464f03b443b0d878d7e50cf24f9a4362de8c1c657367d1`, and 226,313 declarations accepted by `con-ron --verified --jobs=4`. The official upstream Mathlib cache was used. Project compiled artifacts came from this run and attempt.

The results concern the formal objects at the exact tested checkout. No fresh Lean execution was performed during this promotion audit. The December 14 local receipts remain in `verification/receipts/`, and the v1.1.0 CI runs remain historical evidence for their own frozen tree. Formal machine reproduction does not constitute independent mathematical peer review.

## Offline integrity and receipt checks

From the repository root:

```sh
(cd verification/external/50703607467 && shasum -a 256 -c SHA256SUMS)
python3 -B scripts/ci/check_source_freeze.py
python3 -B verification/check_release_evidence.py
python3 -B verification/audit.py integrity
```

The same certification logic can recheck the retained receipt chain without executing Lean. It uses the original tested identity, even when the documentation has a later checkout SHA:

```sh
python3 -B - <<'PY'
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, 'scripts/ci/reproduction')
import pipeline

base = Path('verification/external/50703607467').resolve()
jobs = {job['name'].removesuffix(' / build'): job
        for job in pipeline.read_json(base / 'github-jobs.json')['jobs']}
stages = ('preflight', *pipeline.STAGES, 'audit', 'export', 'replay')
results = {stage: jobs[stage]['conclusion'] for stage in stages}
results['download'] = next(step['conclusion'] for step in jobs['certify']['steps']
                           if step['name'] == 'Download same-attempt evidence only')
identity = pipeline.read_json(base / 'experimental-evidence-preflight-1/identity.json')
original = pipeline.read_json(base / 'experimental-full-certification-1/certification.json')
with tempfile.TemporaryDirectory() as work:
    for stage in stages:
        (Path(work) / stage).symlink_to(base / f'experimental-evidence-{stage}-1',
                                       target_is_directory=True)
    report = pipeline.certify_full(Path(work), identity, results)
    assert report == original
    print('Retained full certification report reproduced from receipts')
PY
```
