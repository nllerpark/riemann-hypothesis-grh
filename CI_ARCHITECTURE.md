# External CI Verification Architecture

This document specifies the redesigned GitHub Actions verification architecture for `nllerpark/riemann-hypothesis-grh` (v1.1.0). The mathematical proof tree (`1,250` Lean 4 source files, `1,261` frozen proof and build inputs) and verification standard are completely frozen; only the external execution infrastructure is redesigned.

## 1. Diagnosis of Run `48010785859`

Run [`48010785859`](https://github.com/nllerpark/riemann-hypothesis-grh/actions/runs/48010785859) executed the original single-job workflow on an externally hosted private-repository `ubuntu-24.04` runner (2 vCPUs, 8 GB RAM):

- **Outcome:** `cancelled` at **6h 0m 13s** due to GitHub Actions' hard 6-hour single-job timeout.
- **Root cause:** Pure wall-clock infrastructure timeout, **not** a mathematical or kernel verification failure.
  - Distribution integrity (`1,342` checksums) and frozen receipt provenance (`1,261` inputs) **passed**.
  - Pinned Lean `4.35.0` installation and official Mathlib cache acquisition (`9,031` files from `cache.mathlib.org`) **passed** (~8–10 minutes).
  - `lake build GRH` compiled **`1,238 / 1,250` project modules (`[10284/10297]` targets) with zero compilation errors**, totaling `42,010.0` CPU-seconds (`11.67` CPU-hours) before hitting the 6-hour wall-clock ceiling with only 12 modules (~7–10 wall-minutes) remaining.
- **Observability defect:** Redirecting `lake build GRH > .verification/build.log 2>&1` hid compilation progress for 6 hours until post-timeout artifact upload.

## 2. Redesigned Pipeline Overview

The replacement workflow ([`.github/workflows/verify.yml`](.github/workflows/verify.yml)) partitions verification into four fail-closed stages running exclusively on ephemeral GitHub-hosted `ubuntu-24.04` runners:

```text
Stage 0: preflight (~2 min)
  ├─ scripts/ci/check_source_freeze.py (1,261 frozen inputs -> source-integrity.json)
  ├─ verification/audit.py integrity
  └─ verification/check_release_evidence.py
         │
         ▼
Stage 1: stage-1-lib (~2h 25m on 2 vCPU; ~1h 10m on 4 vCPU)
  ├─ Official pinned Mathlib cache (.lake/packages only; never GRH binaries)
  ├─ lake build Lib (496 modules, dependency-closed, real-time streamed + telemetry)
  └─ scripts/ci/provenance.py pack -> stage-1-lib-build.tar.zst (~432 MB) + stage-1-provenance.json
         │  (run-scoped GitHub Actions Artifact, 1-day retention, SHA-256 + 9-field provenance)
         ▼
Stage 2: stage-2-grh-verify (~3h 55m on 2 vCPU; ~1h 55m on 4 vCPU)
  ├─ scripts/ci/provenance.py verify-and-unpack (fail-closed validation before extraction)
  ├─ lake build GRH (remaining 754 modules: New + Portfolio + Statements + OrbitalMasses + GRH)
  ├─ lake env lean verification/Statements.lean (exact RH & Dirichlet GRH types + axioms)
  ├─ verification/Closure.lean + verification/audit.py graph (complete transitive closure)
  ├─ lake env leanchecker --verbose OrbitalMasses.GeneralizedRiemannHypothesis OrbitalMasses.RiemannHypothesis GRH
  ├─ verification/audit.py integrity + post-verify source-freeze check
  └─ Upload compact (<5 MB) verification receipt bundle (90-day retention)
         │
         ▼
Stage 3: certify (~1 min, if: always(), fail-closed)
  ├─ scripts/ci/certify.py (rejects any failed/cancelled/skipped/timed-out mandatory stage)
  └─ Emits certification-report.json + CERTIFICATION_REPORT.md (+ $GITHUB_STEP_SUMMARY)
```

A companion manually triggered workflow ([`.github/workflows/kernel-replay.yml`](.github/workflows/kernel-replay.yml)) executes the same staged architecture plus `lake env python3 verification/replay.py` (`leanexport` + `con-ron --verified`).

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

Stage 3 ([`scripts/ci/certify.py`](scripts/ci/certify.py)) runs with `if: always()` and succeeds **only** if:

1. `preflight` and `stage-2-grh-verify` succeeded, and `stage-1-lib` succeeded (or was explicitly skipped under a verified `resume_run_id`).
2. `source-integrity.json` confirms all `1,261` frozen inputs match `checked-inputs.sha256`.
3. Stage 1 provenance matches the live source tree, toolchain, Mathlib revision, lockfile, and runner OS/arch.
4. `theorems.log` verifies exact signatures `OrbitalMasses.riemannHypothesis : RiemannHypothesis` and `OrbitalMasses.generalizedRiemannHypothesis : DirichletLZerosOnLine`, zero `sorryAx`, and axioms strictly within `{Classical.choice, Quot.sound, propext}`.
5. `statistics.json` (live `Closure.lean` + `audit.py graph`) confirms the exact roots, non-empty transitive closure, and zero unauthorized axioms.
6. `leanchecker.log` confirms replay of `GRH`, `OrbitalMasses.RiemannHypothesis`, and `OrbitalMasses.GeneralizedRiemannHypothesis`.

Outputs conform to [`scripts/ci/certification-report.schema.json`](scripts/ci/certification-report.schema.json).

## 6. Recovery and Restart Instructions

If Stage 2 fails due to a transient runner interruption after Stage 1 has already uploaded `stage-1-lib-artifact` (retained for 1 day):

1. Locate the completed run ID `<RUN_ID>` whose `stage-1-lib` job succeeded.
2. Trigger **Lean Build, Statement & Axiom Audit** (or **Independent Kernel Replay**) via `workflow_dispatch` with input `resume_run_id=<RUN_ID>`:
   ```bash
   gh workflow run verify.yml \
     --repo nllerpark/riemann-hypothesis-grh \
     -f resume_run_id=<RUN_ID>
   ```
3. Stage 0 (`preflight`) still runs unconditionally. Stage 2 downloads `stage-1-lib-artifact` from `<RUN_ID>` and runs fail-closed `scripts/ci/provenance.py verify-and-unpack --expected-run-id <RUN_ID>`. Any mismatch in `math_source_tree_sha256`, `frozen_inputs_tree_sha256`, `lean_toolchain`, `mathlib_rev`, `lockfile_sha256`, `runner_os`, `runner_arch`, `runner_environment`, or `artifact_sha256` immediately aborts the job.
4. Recovery can never bypass `preflight`, `Statements.lean`, `Closure.lean`, `audit.py graph`, `leanchecker`, `audit.py integrity`, or `certify`.
