# Trust Boundary, Artifact Provenance, and Source Integrity

## Integrated full reproduction (December 21, 2026)

[Run `50703607467`](https://github.com/nllerpark/riemann-hypothesis-grh/actions/runs/50703607467), attempt 1, tested commit `1ce27bc64eb177ef521241496175bc6197e80db8` at `ci/reproduction-fl-v2`. All full-mode jobs succeeded. See the [original report and external evidence](verification/external/50703607467/).

| Artifact class | Current provenance and trust handling |
|---|---|
| Frozen source and verifier | Baseline `016d66a5ae6ac471915c35715fb4942966540639`; 1,350 checked inputs, including 1,339 mathematical Lean modules. `pipeline.py` preflight checks the frozen input list, receipt and provenance hashes, distribution, local receipt integrity and actual import DAG. Source identity is checked again during live stages. |
| Upstream dependencies | Lean 4.35.0 at `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, pinned Lake packages, official upstream precompiled Mathlib cache obtained via `lake exe cache get`. The package revisions are checked and the report explicitly records `upstream_mathlib_cache_used: true`. This is a fresh project build against the upstream cache. |
| Project build checkpoints | Created on GitHub-hosted `ubuntu-24.04` runners, transferred via same-run, same-attempt Actions artifacts. Each chain record binds the checkout, source and lockfile hashes, tool binary hashes, producer, parent, archive hash and inventory. Restore requires a fresh project build directory and verifies archive size and digest, member paths, counts and expected module set. |
| Kernel export and live evidence | Export and audit both consume the final `grh` checkpoint. Export records the raw size, SHA-256 and two theorem records. Replay checks the compressed payload and the raw export hash before running `con-ron --verified --jobs=4` with no project libraries, and verifies the hash again after execution. Certification binds the audit and replay logs and metrics to the same chain and identity. |

The chain is `grh-experimental-reproduction/v1`. It requires the same GitHub repository, checkout SHA, workflow reference, run ID and attempt throughout. The full mode of `verify.yml` has no cross-run resume inputs and expects every required job and evidence download to succeed. The default receipt-only dispatch checks existing evidence integrity; full reproduction requires explicit `mode=full`. The historical v1.1.0 schema and legacy workflows below use different artifact formats and are outside this certification path.

The external audit reproduced the local graph SHA-256 `ccc82cd3ee31f369f882e1260ac484261bbebea3e55e181aab53dc1bc71dadc8`, the three-axiom closure of 229,785 constants, and the raw export SHA-256 `ca3842a5976bf929b6464f03b443b0d878d7e50cf24f9a4362de8c1c657367d1` (5,086,968,352 bytes, 226,313 declarations accepted). Scholarly examination of the mathematics and manuscript remains outstanding.

## Historical v1.1.0 trust model and source comparison

The following sections describe the earlier v1.1.0 CI architecture (December 8–9, 2026), with the integrated source fingerprints retained for comparison in §2.

## 1. Trust Boundary

The external CI verification architecture enforces a strict separation between three artifact classes:

| Artifact Class | Origin | Trust Handling |
|---|---|---|
| **1. Frozen Mathematical Source Tree** (`1,250` Lean files, `1,261` checked inputs) | Git commit in `nllerpark/riemann-hypothesis-grh` | Verified byte-for-byte in Stage 0 and post-build against `verification/receipts/checked-inputs.sha256` (`scripts/ci/check_source_freeze.py`). |
| **2. Upstream Dependencies** (`lean4@v4.35.0`, `mathlib@56a00585...` and Lake packages) | Official `leanprover/elan` (SHA-256 verified) and `https://cache.mathlib.org/mathlib4-master` | Cached in `.lake/packages` keyed strictly on `lean-toolchain` + `lake-manifest.json`. **Explicit disclosure:** official precompiled Mathlib `.olean`s are used; the certification report explicitly states that Mathlib was fetched from the pinned official cache rather than rebuilt from source. |
| **3. Project GRH Compilation Artifacts** (`.lake/build/lib/lean`, `.lake/build/ir/*.c`) | Ephemeral GitHub-hosted `ubuntu-24.04` runner in Stage 1 | **Never** stored in or restored from `actions/cache`, self-hosted runners, or author machines. Transferred exclusively as run-scoped GitHub Actions Artifacts with cryptographic provenance verification before extraction. |

## 2. Mathematical Source Integrity Comparison

`scripts/ci/check_source_freeze.py` anchors the mathematical source tree to the receipts `verification/receipts/checked-inputs.sha256` and `receipt-provenance.json` of the commit under test.

Current source tree (values reported by `check_source_freeze.py` on December 14, 2026):

- **Checked input count:** `1,350` files (`1,339` mathematical Lean modules + `11` build/verification inputs).
- **`input_list_sha256` (`checked-inputs.sha256`):** `e8443481cb2957eef946b5143ebb0985e8cf36eb2c6d605f77fb25649fd21c63`.
- **`math_source_tree_sha256` (1,339 Lean modules):** `6d5dc2919853137a26a6bf9bf17a6673835cd3a1668106acca29330ec434683f`.
- **`lockfile_sha256` (`lakefile.toml` + `lake-manifest.json`):** `9a578cc7c6ee8f044bb7eba774fd6ec369252ea4b972b9668fd960803714d559` (unchanged from v1.1.0).

v1.1.0 (frozen baseline commit `b2abeef05dd8a56e063a0a6b32117c1df1b23386`, the parentless v1.1.0 release commit): `1,261` checked inputs (`1,250` Lean modules + `11`), `input_list_sha256` `913eabdaa636fcbce1148eccf9609d3c791b3aa85199d36a43a9d230e7969a82`, `math_source_tree_sha256` `67fc314f362bf23fa748b47a5136ef39d6307281601d97dc409caff605133668`.

The v1.1.0 pipeline performed this check in Stage 0 (`preflight`) and again after compilation in Stage 3 (`stage-3-audits`). Any 1-byte modification to a theorem statement, proof term, definition, dependency pin, or core verifier fails the source-freeze check. The integrated workflow validates these same categories of inputs using the updated fingerprint above.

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

Before Stage 2 extracts `stage-1-lib-build.tar.zst`, `scripts/ci/provenance.py verify-and-unpack` enforces **fail-closed** checks on every field above, verifies that `runner_environment == "github-hosted"`, verifies that `workflow_run_id` matches the current run (or the explicitly authorized `resume_stage1_run_id` or `resume_stage2_run_id`), verifies the SHA-256 digest of the archive, and verifies that every tar entry resolves strictly inside `.lake/build/` with no path traversal.

## 4. Verification Obligations & Scope Disclaimer

| Checker | What It Independently Verifies |
|---|---|
| `lake build Lib` + `lake build GRH` | Full Lean 4.35.0 elaboration and kernel type-checking of all 1,250 modules from frozen source on external runners. |
| `verification/Statements.lean` | Exact definitional/syntactic types of `OrbitalMasses.riemannHypothesis : RiemannHypothesis` and `OrbitalMasses.generalizedRiemannHypothesis : DirichletLZerosOnLine`, plus `#print axioms`. |
| `verification/Closure.lean` + `verification/audit.py graph` | Complete transitive constant dependency graph (`222,565` declarations) and strict axiom allowlist (`{Classical.choice, Quot.sound, propext}`, zero `sorryAx`). |
| `leanchecker --verbose` | Standalone C++ kernel replay of the compiled `.olean` environment for `GRH`, `OrbitalMasses.RiemannHypothesis`, and `OrbitalMasses.GeneralizedRiemannHypothesis`. |
| `con-ron --verified` (in `kernel-replay.yml` & local receipts) | Independent Rust type-checker replay of the exported 4.57 GB NDJSON kernel term stream (`219,149` declarations) with `LEAN_PATH` unset. |

**Scholarly scope:** External CI verification demonstrates independent machine reproducibility of the Lean 4 formalization outside the author's hardware. It does **not** constitute independent mathematical peer review of the 184-page manuscript (175 pages in v1.1.0).
