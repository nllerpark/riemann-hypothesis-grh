# External CI Verification Architecture

## Integrated source tree (December 21, 2026)

[Run `50703607467`](https://github.com/nllerpark/riemann-hypothesis-grh/actions/runs/50703607467), attempt 1, passed full reproduction at `1ce27bc64eb177ef521241496175bc6197e80db8` on `ci/reproduction-fl-v2`. The frozen mathematical baseline is `016d66a5ae6ac471915c35715fb4942966540639`. The tested workflow is [`.github/workflows/verify.yml`](.github/workflows/verify.yml), using [`experimental-reproduction-build.yml`](.github/workflows/experimental-reproduction-build.yml) as its reusable build job and [`scripts/ci/reproduction/pipeline.py`](scripts/ci/reproduction/pipeline.py) for identity, build, audit, export, replay and certification.

```text
preflight → lib (496) → fl (596) → new (940) → grh (1,339)
                                                 ├→ audit ─────────┐
                                                 └→ export → replay ┤
                                                                    ↓
                                                                  certify
```

Each build count is cumulative. `fl` builds `+New.Congruences.FontaineLaffaille.LocalLossImport` and includes all 89 Fontaine–Laffaille modules. All build jobs start with the pinned Lean toolchain and official upstream Mathlib cache. The project build checkpoints are packed with their exact module inventory, tool hashes, source/run/attempt identity, archive hash and parent provenance. Every downstream stage verifies its parent before extraction into a fresh build directory. Audit performs the statement, closure, integrity and sequential three-endpoint `leanchecker` checks, while export and replay verify the exact two-root raw export. Replay installs only the toolchain and invokes `con-ron --verified --jobs=4` without the project libraries.

Certification runs on all full-mode outcomes and requires success of preflight, all four builds, audit, export, replay and the same-attempt evidence download. The certifier verifies the entire evidence chain against the frozen baseline, including exact closure and export fingerprints. The original report is [certification.json](verification/external/50703607467/experimental-full-certification-1/certification.json). Large build/export artifacts expire after three days and small evidence artifacts after 90 days. The compact original evidence is preserved in the repository.

### Dispatch and restart

Use the registered `verify.yml` entrypoint with explicit full mode:

```sh
gh workflow run verify.yml --repo nllerpark/riemann-hypothesis-grh \
  --ref ci/reproduction-fl-v2 -f mode=full
```

Select the promoted ref after promotion. The tested default is `receipt-only`. That mode performs preflight and historical receipt integrity checks and skips the live build, audit, export, replay and full certification. The full path supports `heavy_runner` and `heavy_swap_gib` for the preflight, export and replay resource checks. Each full reproduction requires a complete successful attempt; cross-run resume and recovery from a previous attempt are unsupported. Dispatch a new full run after a failed attempt. The legacy `kernel-replay.yml` and `con-ron-diagnostic.yml` workflows remain in the tree, but their old resume inputs and artifact formats are outside the integrated pipeline.

## Historical v1.1.0 architecture (December 8–9, 2026)

The following sections preserve the design, measurements and recovery mechanism of the 1,250-module v1.1.0 pipeline. Its run IDs, artifact formats, limits and resume inputs refer to that generation of CI. Current reproduction uses the integrated workflow above.

This document specifies the redesigned GitHub Actions verification architecture for `nllerpark/riemann-hypothesis-grh` (v1.1.0). The mathematical proof tree (`1,250` Lean 4 source files, `1,261` frozen proof and build inputs) and verification standard are completely frozen; only the external execution infrastructure is redesigned.

## 1. Diagnosis of Run `48010785859`

Run [`48010785859`](https://github.com/nllerpark/riemann-hypothesis-grh/actions/runs/48010785859) executed the original single-job workflow on an externally hosted private-repository `ubuntu-24.04` runner (2 vCPUs, 8 GB RAM):

- **Outcome:** `cancelled` at **6h 0m 13s** due to GitHub Actions' hard 6-hour single-job timeout.
- **Root cause:** Pure wall-clock infrastructure timeout, **not** a mathematical or kernel verification failure.
  - Distribution integrity (`1,342` checksums) and frozen receipt provenance (`1,261` inputs) **passed**.
  - Pinned Lean `4.35.0` installation and official Mathlib cache acquisition (`9,031` files from `cache.mathlib.org`) **passed** (~8–10 minutes).
  - `lake build GRH` compiled **`1,238 / 1,250` project modules (`[10284/10297]` targets) with zero compilation errors**, totaling `42,010.0` CPU-seconds (`11.67` CPU-hours) before hitting the 6-hour wall-clock ceiling with only 12 modules (~7–10 wall-minutes) remaining.
- **Observability defect:** Redirecting `lake build GRH > .verification/build.log 2>&1` hid compilation progress for 6 hours until post-timeout artifact upload.

## 2. Redesigned 6-Stage Independently Recoverable Pipeline

Following run [`48072144842`](https://github.com/nllerpark/riemann-hypothesis-grh/actions/runs/48072144842)—in which Stage 0, Stage 1 (`Lib`, 496 modules), Stage 2 (`GRH`, remaining 754 modules), `Statements.lean`, `Closure.lean`, and `audit.py graph` all passed externally, while the combined 3-module `leanchecker` invocation exited with `code 143` (`SIGTERM`) after 94 s due to concurrent `.olean` environment mapping (`26.33 GiB` measured max RSS vs. 8 GB runner RAM)—the historical workflow was structured into **six independently recoverable stages**:

```text
Stage 0: preflight (~20 s)
  └─ Source freeze (1,261 inputs), SHA256SUMS integrity, receipt provenance
         │
         ▼
Stage 1: stage-1-lib (~2–3.5 h on 2 vCPU; reusable via resume_stage1_run_id)
  └─ lake build Lib (496 modules) -> stage-1-lib-artifact (14-day retention)
         │
         ▼
Stage 2: stage-2-grh-build (~2 h on 2 vCPU; reusable via resume_stage2_run_id)
  └─ Verify Stage 1 -> lake build GRH (843 modules) -> stage-2-grh-artifact (delta, 14-day retention)
         │
    ┌────┴───────────────────────────────┐
    ▼                                    ▼
Stage 3: stage-3-audits (~5 min)    Stage 4: stage-4-leanchecker (~5 min)
  ├─ Statements.lean                  ├─ Clean runner + optional 4 GiB swap headroom
  ├─ Closure.lean + audit.py graph    └─ Sequential leanchecker --verbose per module
  └─ audit.py integrity + freeze         (5.56 GiB RSS vs 26.33 GiB combined; 4.73x lower)
    │                                    │
    └────┬───────────────────────────────┘
         ▼
Stage 5: certify (if: always(), fail-closed)
  └─ scripts/ci/certify.py -> certification-report.json + CERTIFICATION_REPORT.md
```

Each expensive build stage publishes its provenance-bound artifact (`retention-days: 14`) immediately upon completion before any downstream audit runs. Both Stage 1 (`resume_stage1_run_id`) and Stage 2 (`resume_stage2_run_id`) support verified cross-run recovery via `workflow_dispatch`.

## 3. Real-Time Observability

All long-running commands execute through [`scripts/ci/stage_runner.py`](scripts/ci/stage_runner.py):

- Unbuffered line-by-line streaming to live GitHub Actions logs while simultaneously writing persistent stage logs (`stage-1-build.log`, `stage-2-build.log`, `theorems.log`, `closure.log`, `leanchecker.log`).
- Strict subprocess exit-code propagation (`sys.exit(rc)`), never masking failures behind shell pipelines.
- Explicit UTC start/end timestamps, elapsed wall-clock seconds, and periodic (120 s) telemetry lines reporting CPU load, memory usage, free disk space, last built module `[X/Y]`, and evidence-based remaining-time estimate.
- Structured JSON metrics (`stage-*-metrics.json`) uploaded at each completed stage boundary.

## 4. Artifact Transfer Optimization

Empirical inspection of `.lake/build` showed:

- `.lake/build/lib/lean` (`.olean`, `.ilean`, `.hash`, `.trace`): **2.5 GB** uncompressed (`Lib` + `UnifiedHodgeheg` = 1.40 GB).
- `.lake/build/ir`: **7.9 GB** uncompressed, of which **8,479.9 MB (99.8%)** consists of transient `*.setup.json` files not referenced by Lake's trace validator (`schemaVersion: 2025-09-10`); the required `*.c` + `*.c.hash` files total only **13.2 MB** across all 1,250 modules.

Packaging `.lake/build/lib/lean/` and `.lake/build/ir/{*.c,*.c.hash}` with `zstd -9` shrinks Stage 1 (`Lib` + `UnifiedHodgeheg`) to **432.3 MB** (`432,337,153` bytes), which fits within GitHub Free's 500 MB artifact storage quota while preserving 100% of Lake's trace metadata so Stage 2 performs zero redundant recompilation.

## 5. Fail-Closed Certification

Stage 5 ([`scripts/ci/certify.py`](scripts/ci/certify.py)) runs with `if: always()` and succeeds **only** if:

1. `preflight`, `stage-3-audits` and `stage-4-leanchecker` succeeded, and `stage-1-lib` and `stage-2-grh-build` succeeded (or were explicitly skipped under a verified `resume_stage1_run_id` or `resume_stage2_run_id`).
2. `source-integrity.json` confirms all `1,261` frozen inputs match `checked-inputs.sha256`.
3. Stage 1 provenance matches the live source tree, toolchain, Mathlib revision, lockfile, and runner OS/arch.
4. `theorems.log` verifies exact signatures `OrbitalMasses.riemannHypothesis : RiemannHypothesis` and `OrbitalMasses.generalizedRiemannHypothesis : DirichletLZerosOnLine`, zero `sorryAx`, and axioms strictly within `{Classical.choice, Quot.sound, propext}`.
5. `statistics.json` (live `Closure.lean` + `audit.py graph`) confirms the exact roots, non-empty transitive closure, and zero unauthorized axioms.
6. `leanchecker.log` confirms replay of `GRH`, `OrbitalMasses.RiemannHypothesis`, and `OrbitalMasses.GeneralizedRiemannHypothesis`.

Outputs conform to [`scripts/ci/certification-report.schema.json`](scripts/ci/certification-report.schema.json).

## 6. Historical recovery mechanism (v1.1.0)

The v1.1.0 workflow accepted `resume_stage1_run_id` and `resume_stage2_run_id` after a transient runner interruption. A new dispatch could use a prior successful stage's retained artifact (14 days), with unconditional preflight and `scripts/ci/provenance.py verify-and-unpack --expected-run-id <RUN_ID>` checking source, toolchain, Mathlib, lockfile, runner and artifact identities before extraction. Recovery still required the live statement, closure, graph, leanchecker, integrity and certification checks. These inputs do not exist in the integrated `verify.yml` entrypoint.
