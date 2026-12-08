# Trust Boundary, Artifact Provenance, and Source Integrity

## 1. Trust Boundary

The external CI verification architecture enforces a strict separation between three artifact classes:

| Artifact Class | Origin | Trust Handling |
|---|---|---|
| **1. Frozen Mathematical Source Tree** (`1,250` Lean files, `1,261` checked inputs) | Git commit in `nllerpark/riemann-hypothesis-grh` | Verified byte-for-byte in Stage 0 and post-build against `verification/receipts/checked-inputs.sha256` (`scripts/ci/check_source_freeze.py`). |
| **2. Upstream Dependencies** (`lean4@v4.35.0`, `mathlib@56a00585...` and Lake packages) | Official `leanprover/elan` (SHA-256 verified) and `https://cache.mathlib.org/mathlib4-master` | Cached in `.lake/packages` keyed strictly on `lean-toolchain` + `lake-manifest.json`. **Explicit disclosure:** official precompiled Mathlib `.olean`s are used; the certification report explicitly states that Mathlib was fetched from the pinned official cache rather than rebuilt from source. |
| **3. Project GRH Compilation Artifacts** (`.lake/build/lib/lean`, `.lake/build/ir/*.c`) | Ephemeral GitHub-hosted `ubuntu-24.04` runner in Stage 1 | **Never** stored in or restored from `actions/cache`, self-hosted runners, or author machines. Transferred exclusively as run-scoped GitHub Actions Artifacts with cryptographic provenance verification before extraction. |

## 2. Mathematical Source Integrity Comparison

The frozen v1.1.0 mathematical source tree is anchored by `scripts/ci/check_source_freeze.py`:

- **Frozen baseline commit:** `b2abeef05dd8a56e063a0a6b32117c1df1b23386` (parentless v1.1.0 release commit).
- **Checked input count:** `1,261` files (`1,250` mathematical Lean modules + `11` build/verification inputs).
- **`input_list_sha256` (`checked-inputs.sha256`):** `913eabdaa636fcbce1148eccf9609d3c791b3aa85199d36a43a9d230e7969a82`.
- **`math_source_tree_sha256` (1,250 Lean modules):** `67fc314f362bf23fa748b47a5136ef39d6307281601d97dc409caff605133668`.
- **`lockfile_sha256` (`lakefile.toml` + `lake-manifest.json`):** `9a578cc7c6ee8f044bb7eba774fd6ec369252ea4b972b9668fd960803714d559`.

Every infrastructure-only commit is automatically checked against these exact digests in Stage 0 (`preflight`) and again after compilation in Stage 2. Any 1-byte modification to a theorem statement, proof term, definition, dependency pin, or core verifier fails the pipeline immediately.

## 3. Intermediate Artifact Provenance Schema (`grh-ci-artifact-provenance/v1`)

Stage 1 (`scripts/ci/provenance.py pack`) emits `stage-1-provenance.json` alongside `stage-1-lib-build.tar.zst`, recording:

1. `math_source_commit` (`GITHUB_SHA`)
2. `math_source_tree_sha256` & `frozen_inputs_tree_sha256`
3. `lean_toolchain` & `lean_version_string`
4. `mathlib_rev`
5. `lockfile_sha256`
6. `runner_os`, `runner_arch`, `platform_uname`, `runner_environment` (`github-hosted`)
7. `workflow_run_id` & `workflow_run_attempt`
8. `job_id` & `runner_name`
9. `artifact_sha256`, `artifact_bytes`, `file_count`, `olean_count`

Before Stage 2 extracts `stage-1-lib-build.tar.zst`, `scripts/ci/provenance.py verify-and-unpack` enforces **fail-closed** checks on every field above, verifies that `runner_environment == "github-hosted"`, verifies that `workflow_run_id` matches the current run (or the explicitly authorized `resume_run_id`), verifies the SHA-256 digest of the archive, and verifies that every tar entry resolves strictly inside `.lake/build/` with no path traversal.

## 4. Verification Obligations & Scope Disclaimer

| Checker | What It Independently Verifies |
|---|---|
| `lake build Lib` + `lake build GRH` | Full Lean 4.35.0 elaboration and kernel type-checking of all 1,250 modules from frozen source on external runners. |
| `verification/Statements.lean` | Exact definitional/syntactic types of `OrbitalMasses.riemannHypothesis : RiemannHypothesis` and `OrbitalMasses.generalizedRiemannHypothesis : DirichletLZerosOnLine`, plus `#print axioms`. |
| `verification/Closure.lean` + `verification/audit.py graph` | Complete transitive constant dependency graph (`222,565` declarations) and strict axiom allowlist (`{Classical.choice, Quot.sound, propext}`, zero `sorryAx`). |
| `leanchecker --verbose` | Standalone C++ kernel replay of the compiled `.olean` environment for `GRH`, `OrbitalMasses.RiemannHypothesis`, and `OrbitalMasses.GeneralizedRiemannHypothesis`. |
| `con-ron --verified` (in `kernel-replay.yml` & local receipts) | Independent Rust type-checker replay of the exported 4.57 GB NDJSON kernel term stream (`219,149` declarations) with `LEAN_PATH` unset. |

**Scholarly scope:** External CI verification demonstrates independent machine reproducibility of the Lean 4 formalization outside the author's hardware. It does **not** constitute independent mathematical peer review of the 175-page manuscript.
