# RH & GRH — General Manuscript and Formal Companion (v1.1.0)

Park Junhu. Manuscript dated December 7, 2026, revised December 8. Review package `v1.1.0-rc.2`.

The current source tree of the repository follows v1.1.0. It adds the Fontaine–Laffaille proof of one case of the local estimate to the formal library and revises § 23 of the manuscript accordingly (December 13–14, 2026). The manuscript also writes out derivations that several proofs had left implicit and adds two lemmas with proofs (Lemmas 3.3 and 15.12), changing no earlier statement or numbering, replaces some repeated passages by cross-references, and completes its bibliography (the year of Fischer, 1908, and an entry for Koizumi). Values measured for v1.1.0 are kept below and labelled as such.

| Component | Location and scope |
|---|---|
| General manuscript | [184-page PDF](manuscript/main.pdf), [TeX](manuscript/main.tex), [bibliography](manuscript/references.bib), [build script](manuscript/build.sh). PDF SHA-256 `13f6bb9a7b2725cf76e6734111058c04dd224c22e4537493004c48102c961dff` (v1.1.0: `f9f66dc27e1e826d68aca73654a9af173477fb29e76c690f5646a0ea4d1b9fba`). |
| Mathematical guide | [README](README.md), [construction-by-construction and dependency comparison](MATHEMATICAL_CONTRIBUTIONS.md), [quantitative estimates](QUANTITATIVE_COMPARISON.md), [the Fontaine–Laffaille case](docs/FONTAINE_LAFFAILLE.md), [verification guide](docs/VERIFICATION.md), [companion essay](docs/Human_Readable_Mathematical_Proof.md). |
| Core source | [Public endpoint module](GRH.lean), [theorem types and axiom receipt](verification/receipts/theorems.log), [file provenance](FILE_PROVENANCE_MANIFEST.tsv). |
| Build and verification | [Lean toolchain](lean-toolchain), [Lake pins](lake-manifest.json), [verification script](verify.sh), [CI workflow](.github/workflows/verify.yml), [source and receipt identity](verification/receipts/receipt-provenance.json). |
| Reuse and citation | [Rights review](RIGHTS.md), [notices](NOTICE), [citation](CITATION.cff), [proposed repository metadata](REPOSITORY_METADATA.md). |
| File integrity | [Distribution SHA-256 manifest](SHA256SUMS) covers every distributed file except the manifest itself. The archive has a separate SHA-256 sidecar. |

## Mathematical scope

At each required cut degree $e=r_0^j$, the polarization kernel $K$ fixes the coordinate count and the rank sequence before the cutoff $J$ and level are chosen. On p. 78 the elementary divisors give $ed_g\mid e\lvert K\rvert\mid r_0^{J+1}\lvert K\rvert\mid\mathfrak{N}$. The same page supplies the marked representative of each dual class used in the strict integral evaluation test (p. 83). The level already fixes the original form. The same chosen level supplies the model and the safe-place eigenvalues. [PEL construction](src/Lib/Shimura/IntegralModel/PELDataExistence.lean#L409) · [Level and eigenform](src/Lib/GaloisRep/Main/SeedRepresentation.lean#L716) · [Normalized evaluations](src/Lib/Shimura/ThetaNormality/RiemannRelation.lean#L684)

The root comparison retains five upstream arithmetic proofs and identifies the two replaced local Bessel bounds. The independent numerator estimate developed for a different determinant does not close that alternative proof. Independent mathematical review of the positive-budget local comparisons in §15 remains outstanding. The release separates these questions from formal verification of the endpoint declarations.

## Formal source and receipt coverage

| Measured quantity | Current source tree | v1.1.0 |
|---|---:|---:|
| Mathematical Lean source files | 1,339 | 1,250 |
| Lines in those files | 633,376 | 513,558 |
| Local declarations in retained modules | 80,763 | 69,320 |
| Project declarations reached by either root | 59,383 | 52,321 |
| All constant names in their transitive kernel closure | 229,785 | 222,565 |
| Declarations accepted in the recorded independent two-root replay | 226,313 | 219,149 |
| Export size in bytes | 5,086,968,352 | 4,570,728,561 |
| Proof and build inputs with recorded hashes | 1,350 | 1,261 |

The source files are `GRH.lean` and the 1,338 files with a row in the [provenance manifest](FILE_PROVENANCE_MANIFEST.tsv). The 89 files of `src/New/Congruences/FontaineLaffaille/` were added when the Fontaine–Laffaille development was integrated; their rows carry the lineage "A47 research source added in the Fontaine–Laffaille revision" and have no frozen-archive member and no baseline hash, because they were written after the v1.1.0 baseline. One previously released source, `src/New/Congruences/LocalLoss/CrystallineCocycles.lean`, was modified; its row records the new hash. All other sources are byte-identical to v1.1.0.

The dependency audit now takes the list of project modules from the import closure of `GRH` in the compiled environment and requires it to coincide with the provenance manifest in both directions. In v1.1.0 that list was read from the manifest itself, so a module imported by the proof but absent from the manifest would not have been detected by this comparison.

The v1.1.0 source closure preserves elaboration support. Starting from 1,331 mathematical files, the pruning removed modules without root predecessors, unused source commands and redundant imports. The final terminal-command scan reached a fixed point under its documented eligibility rule. In particular the elaborator reads a predecessor by constructed name; deleting that predecessor breaks rebuilding. Four source commands needed to compile the local arithmetic arguments were restored. These conservative retentions distinguish the distributable source from its smaller logical closure. No pruning was applied to the Fontaine–Laffaille files, all of which are in the import closure of `GRH`. Three Lean verification programs and one optional comparison program lie outside the mathematical files. [Per-module counts](verification/receipts/reachable-modules.tsv) · [Pruning ledger](verification/receipts/pruning.tsv.gz) · [Elaboration dependency](verification/receipts/elaboration-retention.json) · [Local proof retention](verification/receipts/local-proof-retention.json)

The two exported declarations are `OrbitalMasses.riemannHypothesis : RiemannHypothesis` and `OrbitalMasses.generalizedRiemannHypothesis : DirichletLZerosOnLine`. Each depends on `propext`, `Classical.choice` and `Quot.sound`. The theorem receipt unfolds the zeta exclusions and the Dirichlet open-strip predicate for every nonzero modulus. Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` are pinned. For v1.1.0, the private preparation of the package matched all 1,261 proof and build inputs byte for byte with the successfully verified checkout, including the substitution tables and core verification programs. The object hashes, statement output, leanchecker log and independent replay receipt also matched. The con-ron export SHA-256 of v1.1.0 is `97368e69364790e4453e4ab076245e3cc4ea6a23c2deea6c0e5c5ec3962d5647`. The receipts linked here were written by the recorded verification of the integrated source tree (1,350 proof and build inputs; con-ron export SHA-256 `ca3842a5976bf929b6464f03b443b0d878d7e50cf24f9a4362de8c1c657367d1`), except the pruning, retention and upstream-comparison records, which are those of v1.1.0 and concern sources that did not change. [Input hashes](verification/receipts/checked-inputs.sha256) · [leanchecker](verification/receipts/leanchecker.log) · [leanchecker, Fontaine–Laffaille modules](verification/receipts/leanchecker-fontaine-laffaille.log) · [Rust replay](verification/receipts/replay.json) · [Compiler objects](verification/receipts/olean-sha256.tsv)

To verify an extracted copy against the release and the retained evidence, run:

```sh
python3 verification/audit.py integrity
python3 verification/check_release_evidence.py
```

To reproduce the PDF, run `bash manuscript/build.sh` with LuaLaTeX, latexmk, BibTeX and Latin Modern available. For a new kernel verification on an independent machine, the separate command is `bash ./verify.sh`. It checks integrity, builds from the pinned inputs, inspects the theorem types and axioms, audits the dependency graph, and runs leanchecker and the verified-mode con-ron replay. For v1.1.0, external GitHub Actions CI (`verify.yml`, Run #4 `48145220534`, `2026-12-08T22:45:16Z`) independently compiled all 1,250 Lean modules from frozen source (754 in Run #4 itself, on the verified Stage 1 artifact of run `48072144842`, which compiled the other 496) (`math_source_tree_sha256 = 67fc314f362bf23fa748b47a5136ef39d6307281601d97dc409caff605133668`), verified both theorem statements, axioms, and transitive closure (`222,565` declarations), passed sequential `leanchecker` replay on all three endpoint modules, and achieved fail-closed `CERTIFIED` with GitHub conclusion `success`. Independent `con-ron --verified` replay has passed both locally on M3 Ultra (`arm64`) and externally via the manual `kernel-replay.yml` CI workflow (`x86_64`, execution Run `48181399018` + fail-closed certified Run `48200562632`, `2026-12-09T00:57:35Z`, GitHub conclusion `success`), accepting all `219,149` declarations from a bit-for-bit identical `4,570,728,561`-byte export (`export_sha256 = 97368e69364790e4453e4ab076245e3cc4ea6a23c2deea6c0e5c5ec3962d5647`).

The integrated tree was externally reproduced in full mode by [GitHub Actions run `50703607467`](https://github.com/nllerpark/riemann-hypothesis-grh/actions/runs/50703607467), attempt 1, on December 21, 2026. The exact tested commit is `1ce27bc64eb177ef521241496175bc6197e80db8` on `ci/reproduction-fl-v2`, with frozen mathematical baseline `016d66a5ae6ac471915c35715fb4942966540639`. The run compiled all 1,339 project modules using the official upstream Mathlib cache, matched the local graph and raw export hashes, passed the three endpoint `leanchecker` checks and accepted 226,313 declarations with `con-ron --verified`. Its certification and original compact artifacts are preserved in [external evidence](verification/external/50703607467/). For another full hosted run, select `mode=full` in `verify.yml`; the default is receipt-only integrity checking. See the [verification guide](docs/VERIFICATION.md).
