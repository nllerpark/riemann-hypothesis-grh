# Verification: what is checked, how to reproduce it, and what it does not show

This document describes the formal verification of the two public Lean theorems of this repository in its current source tree, which integrates the Fontaine–Laffaille development. All numbers below were measured on this source tree on December 14, 2026; the machine-readable records are in [`verification/receipts/`](../verification/receipts/).

## 1. The statements that are checked

[`GRH.lean`](../GRH.lean) exposes two theorems:

```lean
theorem OrbitalMasses.riemannHypothesis : RiemannHypothesis
theorem OrbitalMasses.generalizedRiemannHypothesis : DirichletLZerosOnLine
```

`RiemannHypothesis` is Mathlib's definition, in `Mathlib.NumberTheory.LSeries.RiemannZeta`. `DirichletLZerosOnLine` is defined in [`src/Statements.lean`](../src/Statements.lean), a file of 16 lines that imports only Mathlib. The verifier prints both as Lean sees them ([`theorems.log`](../verification/receipts/theorems.log)):

```lean
def RiemannHypothesis : Prop :=
∀ (s : ℂ), riemannZeta s = 0 → (¬∃ n, s = -2 * (↑n + 1)) → s ≠ 1 → s.re = 1 / 2

def DirichletLZerosOnLine : Prop :=
∀ (N : ℕ) [inst : NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
  0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2
```

In the first, `n` ranges over the natural numbers, so the excluded points are the trivial zeros $-2,-4,\dots$; the point $s=1$ is excluded because Mathlib assigns `riemannZeta` a value there. The second quantifies over every modulus $N\ge1$ and every Dirichlet character modulo $N$, primitive or not, and concerns the open strip $0<\mathrm{Re}(s)<1$.

`riemannZeta` and `DirichletCharacter.LFunction` are Mathlib's functions. The verifier checks that they are defined in the expected Mathlib modules and that on $\mathrm{Re}(s)>1$ they are given by the Dirichlet series $\sum_{n\ge1}n^{-s}$ and $\sum_{n\ge1}\chi(n)n^{-s}$ ([`verification/Statements.lean`](../verification/Statements.lean)).

`src/Statements.lean` is unchanged from the previous release (SHA-256 `79ef7ca776e42abe1f46caee13ea09bd19f1e2d0b1620d8d5d200258f33b47bf`), and Mathlib is at the same revision.

## 2. Pinned environment

| Component | Pin |
|---|---|
| Lean | `leanprover/lean4:v4.35.0` ([`lean-toolchain`](../lean-toolchain)), commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` |
| Mathlib | `56a005855ea17e0b0958f73ec801ae140b0a1679` |
| Other packages | `batteries`, `aesop`, `Qq`, `proofwidgets`, `importGraph`, `plausible`, `LeanSearchClient`, `Cli`, at the revisions of [`lake-manifest.json`](../lake-manifest.json) |
| Kernel checkers | `leanchecker`, `leanexport` and `con-ron` as shipped with the pinned toolchain; their SHA-256 digests are recorded in [`replay.json`](../verification/receipts/replay.json) |

The verifier refuses to run if a package is not at its pinned revision or has local modifications.

## 3. Reproducing the verification

Requirements: [elan](https://github.com/leanprover/elan), Git, Python 3.9 or later and a C compiler. The two runs of the script on this source tree peaked at 17.0 GB and 18.7 GB of memory in one process, and each wrote a kernel export of 5.1 GB to a temporary directory.

```sh
git clone https://github.com/nllerpark/riemann-hypothesis-grh.git
cd riemann-hypothesis-grh
elan toolchain install "$(cat lean-toolchain)"
bash ./verify.sh
```

[`verify.sh`](../verify.sh) stops at the first failure. Its steps:

| Step | Command | What it establishes |
|---|---|---|
| Distribution integrity | `python3 verification/audit.py integrity` | Every file of the tree is listed in [`SHA256SUMS`](../SHA256SUMS) with its hash, and nothing unlisted is present. |
| Environment | `python3 verification/audit.py environment` | Toolchain and package revisions are the pinned ones; every Lean source has the hash recorded in [`FILE_PROVENANCE_MANIFEST.tsv`](../FILE_PROVENANCE_MANIFEST.tsv); no source contains `sorry`, `admit`, `axiom` or `native_decide`. |
| Build | `lake build GRH` | Lean elaborates and kernel-checks every module in the import closure of `GRH`. |
| Statements | `lake env lean verification/Statements.lean` | Prints the two theorems, the unfolded propositions, their axioms, the local arithmetic estimates and the Fontaine–Laffaille endpoint; checks the two Dirichlet-series identities. Output: [`theorems.log`](../verification/receipts/theorems.log). |
| Dependency closure | `verification/Closure.lean`, then `python3 verification/audit.py graph` | Computes every constant on which the two theorems depend, from the compiled environment. Requires: the only axioms are `propext`, `Classical.choice`, `Quot.sound`; no unsafe constant; every project module in the import closure was compiled in this tree from a source with a provenance row, and every provenance row is such a module; the named local estimates, including the Fontaine–Laffaille endpoint, are in the closure. |
| Lean's kernel, again | `lake env leanchecker --verbose OrbitalMasses.GeneralizedRiemannHypothesis OrbitalMasses.RiemannHypothesis GRH` | Replays the declarations of the three endpoint modules in a fresh process. |
| Independent kernel | `lake env python3 verification/replay.py` | `leanexport` writes the two theorems with their whole dependency closure to a text file; `con-ron --verified`, an independent type checker written in Rust, checks every declaration of that file without access to the Lean libraries. |
| Distribution integrity | as in the first step | Nothing changed during the run. |

A copy that was not rebuilt can still be compared with the recorded run:

```sh
python3 verification/audit.py integrity
python3 verification/check_release_evidence.py
```

The second command checks that every proof source and verification program has the hash it had in the recorded run ([`checked-inputs.sha256`](../verification/receipts/checked-inputs.sha256)) and that the receipts are the recorded ones.

## 4. Results of the recorded run

Machine: Apple M3 Ultra, 32 cores, `arm64-apple-darwin`. The build started from an empty build directory with the Mathlib object files already present.

| Quantity | Value |
|---|---:|
| Lean source files of the project in the import closure of `GRH` | 1,339 |
| Lines in those files | 633,376 |
| Lake jobs in `lake build GRH` | 10,386 |
| Declarations in the project modules | 80,763 |
| Project declarations on which the two theorems depend | 59,383 |
| All constants on which the two theorems depend (project, Mathlib, Lean core) | 229,785 |
| Axioms in that closure | `propext`, `Classical.choice`, `Quot.sound` |
| Unsafe constants in that closure | 0 |
| Declarations accepted by `con-ron --verified` | 226,313 |
| Size of the kernel export | 5,086,968,352 bytes |
| SHA-256 of the kernel export | `ca3842a5976bf929b6464f03b443b0d878d7e50cf24f9a4362de8c1c657367d1` |
| SHA-256 of the dependency table | `ccc82cd3ee31f369f882e1260ac484261bbebea3e55e181aab53dc1bc71dadc8` |

| Stage | Result | Wall time |
|---|---|---:|
| `lake build GRH` from an empty build directory | exit 0 | 16,915 s |
| `leanchecker`, three endpoint modules | exit 0 | 79 s |
| `leanexport`, two theorems | exit 0 | 684.71 s |
| `con-ron --verified` | exit 0 | 454.757 s |
| `bash ./verify.sh` on the built tree, all steps | exit 0 | 1,931 s |

The build time was measured while other jobs were running on the same machine; it is a record of this run, not a benchmark. The build step of `verify.sh` recompiled one module (430 s), `New.Congruences.FontaineLaffaille.O3FiniteLevelRealization`, because trailing spaces were removed from its source after the build from the empty directory had started; that time is included in the 1,931 s. The three kernel stages also took longer than recorded for the previous release on the same machine (19 s, 172 s and 109 s); the reason was not investigated. The closure table and the independent kernel count different things (constant names reached from the two theorems; declarations accepted from the export), so the two numbers are not expected to be equal.

### Additional checks of the current source tree

* **All Fontaine–Laffaille modules under `leanchecker`.** The run of `verify.sh` replays three endpoint modules with `leanchecker`. Separately, `leanchecker` replayed every declaration of the 89 modules of `New.Congruences.FontaineLaffaille` and of the two modules of the local estimate that use them (`New.Congruences.LocalLoss.CrystallineCocycles`, `New.Congruences.LocalLoss.CrystallineDefect`): exit 0 in 2,251 s. Record: [`leanchecker-fontaine-laffaille.log`](../verification/receipts/leanchecker-fontaine-laffaille.log).
* **The statements did not move.** `src/Statements.lean` is byte-identical to the previous release. The lines of the theorem receipt that print the two theorems, the two unfolded propositions and their axioms are identical to those of the previous release. The dependency closure of the two propositions themselves (the constants needed to state them) consists of the same 53,310 constants as in the previous release, defined in modules whose compiled files are identical or belong to the same toolchain.
* **Repetition.** `bash ./verify.sh` was run a second time, on the final contents of the tree: exit 0 in 1,488 s. Its theorem receipt, dependency records, compiled-file hashes, `leanchecker` and `con-ron` logs and the hash of the kernel export were identical to those of the first run; only the two timing fields of `replay.json` differed.
* **Compiled files.** [`olean-sha256.tsv`](../verification/receipts/olean-sha256.tsv) records the hash of each compiled module of the recorded build. Of the 1,250 modules of the previous release, 1,221 compiled to the same bytes as recorded for that release. The other 29 are the changed module, 21 modules that import it, and 7 modules with unchanged sources that do not import it (`New.A30.Mixed`, `New.OneLift.ComparisonOperator.ProductsSpan` and five modules of `Portfolio`). For these 7 the only differing part of the compiled file is the stored log of linter warnings, in which Lean records the absolute path of the source file; after that path is replaced, the logs are identical, and the constants, imports and generated code are identical. Rebuilt in the same directory they gave the same bytes each time; rebuilt after moving the checkout they gave different bytes. The same path dependence affects every module whose compilation records linter warnings. Nine of the importing modules record no warnings and compiled to the same bytes in every rebuild, also after a move; they differ from the previous release in compiler data (not in their constants), and the mechanism by which the changed import alters that data was not identified. The hashes of compiled files are therefore a record of one build in one directory and should not be expected to reproduce elsewhere; the quantities that should reproduce are the theorem receipt, the declaration counts and the hash of the kernel export.
* **Comparison with the previous release.** The previous release recorded 222,565 constants in the closure and 219,149 declarations accepted by the independent kernel. The current source tree adds 7,220 constants to the closure and removes 0. The additions are the Fontaine–Laffaille development and the Mathlib and library constants it uses; see [FONTAINE_LAFFAILLE.md](FONTAINE_LAFFAILLE.md).

## 5. External continuous integration

The repository contains three GitHub Actions workflows, all started by hand: [`verify.yml`](../.github/workflows/verify.yml), [`kernel-replay.yml`](../.github/workflows/kernel-replay.yml) and [`con-ron-diagnostic.yml`](../.github/workflows/con-ron-diagnostic.yml). Their design and the measurements behind it are described in [CI_ARCHITECTURE.md](../CI_ARCHITECTURE.md), [CI_DEPENDENCY_DAG.md](../CI_DEPENDENCY_DAG.md), [CI_RUNTIME_AND_COST_ESTIMATE.md](../CI_RUNTIME_AND_COST_ESTIMATE.md) and [CI_TRUST_AND_PROVENANCE.md](../CI_TRUST_AND_PROVENANCE.md).

**The external runs recorded in those documents verified the previous release (v1.1.0), not the current source tree.** At the time of writing the workflows have not yet been run on the integrated source tree; the results in §4 are from one local machine. The constants the workflows compare against (source count, declaration count, export size and hash) have been set to the values of §4, so an external run on another platform would test whether these values reproduce there.

## 6. What these checks establish, and what they do not

**Established, at the level of the source.** In the pinned version of Lean and Mathlib, the two theorems of §1 have proofs that Lean's kernel accepts, that depend on no axioms beyond the three standard ones, and whose complete dependency closure is also accepted by an independent kernel. Anyone can repeat this with the commands of §3. This is a replay of a formal object: it shows that the stated theorems follow in Lean's logic from Mathlib's definitions.

**Not established by these checks.**

1. *That the Lean statements are the intended ones.* This is a question about the two definitions displayed in §1 and the Mathlib definitions they use. It is small enough to be read by a person, and should be.
2. *That the manuscript's argument is correct as written.* The formal proof and the 184-page manuscript are two objects. [Section 23 of the manuscript](../manuscript/main.pdf) describes their correspondence; the kernel does not check the manuscript, and at several places the formal proof follows a different route from the text. The manuscript is a human-readable argument, not a fully expanded one: at a number of steps it states a result with only an indication of its proof, and the complete derivation is in the formal library (for example the structural properties of the cohomology realization in Lemma 15.12, and the integrality and packing estimates behind the vacuum constant of Lemma 3.3). The case $p\nmid MJ$ of the local estimate, where the formal proof formerly followed a different route and now follows the manuscript's Fontaine–Laffaille paragraph, is the subject of [FONTAINE_LAFFAILLE.md](FONTAINE_LAFFAILLE.md).
3. *That the mathematical community has examined or accepted the work.* It has not been peer reviewed. Neither the manuscript nor the formalization has, to the author's knowledge, been independently examined in full by other mathematicians. A successful kernel replay is not an endorsement by any journal, society or institution, and it is not offered as a substitute for one.
4. *Soundness of the foundations.* The result is relative to the consistency of Lean's type theory with the three axioms and to the correctness of the two kernels and of the hardware. Using two unrelated kernels reduces the last risk and does not remove it.

Criticism, reports of gaps and independent reproductions are welcome.
