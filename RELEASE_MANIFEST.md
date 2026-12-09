# RH & GRH — General Manuscript and Formal Companion (v1.1.0)

Park Junhu. Manuscript dated December 7, 2026, revised December 8. Review package `v1.1.0-rc.2`.

| Component | Location and scope |
|---|---|
| General manuscript | [175-page PDF](manuscript/main.pdf), [TeX](manuscript/main.tex), [bibliography](manuscript/references.bib), [build script](manuscript/build.sh). PDF SHA-256 `f9f66dc27e1e826d68aca73654a9af173477fb29e76c690f5646a0ea4d1b9fba`. |
| Mathematical guide | [README](README.md), [construction-by-construction and dependency comparison](MATHEMATICAL_CONTRIBUTIONS.md), [quantitative estimates](QUANTITATIVE_COMPARISON.md). |
| Core source | [Public endpoint module](GRH.lean), [theorem types and axiom receipt](verification/receipts/theorems.log), [file provenance](FILE_PROVENANCE_MANIFEST.tsv). |
| Build and verification | [Lean toolchain](lean-toolchain), [Lake pins](lake-manifest.json), [verification script](verify.sh), [CI workflow](.github/workflows/verify.yml), [source and receipt identity](verification/receipts/receipt-provenance.json). |
| Reuse and citation | [Rights review](RIGHTS.md), [notices](NOTICE), [citation](CITATION.cff), [proposed repository metadata](REPOSITORY_METADATA.md). |
| File integrity | [Distribution SHA-256 manifest](SHA256SUMS) covers every distributed file except the manifest itself. The archive has a separate SHA-256 sidecar. |

## Mathematical scope

At each required cut degree $e=r_0^j$, the polarization kernel $K$ fixes the coordinate count and the rank sequence before the cutoff $J$ and level are chosen. On p. 73 the elementary divisors give $ed_g\mid e\lvert K\rvert\mid r_0^{J+1}\lvert K\rvert\mid\mathfrak{N}$. Page 78 uses the marked representative of each dual class for the strict integral evaluation test. The level already fixes the original form. The same chosen level supplies the model and the safe-place eigenvalues. [PEL construction](src/Lib/Shimura/IntegralModel/PELDataExistence.lean#L409) · [Level and eigenform](src/Lib/GaloisRep/Main/SeedRepresentation.lean#L716) · [Normalized evaluations](src/Lib/Shimura/ThetaNormality/RiemannRelation.lean#L684)

The root comparison retains five upstream arithmetic proofs and identifies the two replaced local Bessel bounds. The independent numerator estimate developed for a different determinant does not close that alternative proof. Independent mathematical review of the positive-budget local comparisons in §15 remains outstanding. The release separates these questions from formal verification of the endpoint declarations.

## Formal source and receipt coverage

| Measured quantity | Value |
|---|---:|
| Mathematical Lean source files | 1,250 |
| Lines in those files | 513,558 |
| Local declarations in retained modules | 69,320 |
| Project declarations reached by either root | 52,321 |
| All constant names in their transitive kernel closure | 222,565 |
| Declarations accepted in the recorded independent two-root replay | 219,149 |
| Export size in bytes | 4,570,728,561 |

The source closure preserves elaboration support. Starting from 1,331 mathematical files, the pruning removed modules without root predecessors, unused source commands and redundant imports. The final terminal-command scan reached a fixed point under its documented eligibility rule. In particular the elaborator reads a predecessor by constructed name; deleting that predecessor breaks rebuilding. Four source commands needed to compile the local arithmetic arguments were restored. These conservative retentions distinguish the distributable source from its smaller logical closure. Three Lean verification programs and one optional comparison program lie outside the 1,250 mathematical files. [Per-module counts](verification/receipts/reachable-modules.tsv) · [Pruning ledger](verification/receipts/pruning.tsv.gz) · [Elaboration dependency](verification/receipts/elaboration-retention.json) · [Local proof retention](verification/receipts/local-proof-retention.json)

The two exported declarations are `OrbitalMasses.riemannHypothesis : RiemannHypothesis` and `OrbitalMasses.generalizedRiemannHypothesis : DirichletLZerosOnLine`. Each depends on `propext`, `Classical.choice` and `Quot.sound`. The theorem receipt unfolds the zeta exclusions and the Dirichlet open-strip predicate for every nonzero modulus. Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` are pinned. The private preparation of this package matched all 1,261 proof and build inputs byte for byte with the successfully verified checkout, including the substitution tables and core verification programs. The object hashes, statement output, leanchecker log and independent replay receipt also matched. The con-ron export SHA-256 is `97368e69364790e4453e4ab076245e3cc4ea6a23c2deea6c0e5c5ec3962d5647`. The recorded verification belongs to that checkout. [Input hashes](verification/receipts/checked-inputs.sha256) · [leanchecker](verification/receipts/leanchecker.log) · [Rust replay](verification/receipts/replay.json) · [Compiler objects](verification/receipts/olean-sha256.tsv)

To verify an extracted copy against the release and the retained evidence, run:

```sh
python3 verification/audit.py integrity
python3 verification/check_release_evidence.py
```

To reproduce the PDF, run `bash manuscript/build.sh` with LuaLaTeX, latexmk, BibTeX and Latin Modern available. For a new kernel verification on an independent machine, the separate command is `bash ./verify.sh`. It checks integrity, builds from the pinned inputs, inspects the theorem types and axioms, audits the dependency graph, and runs leanchecker and the verified-mode con-ron replay. External GitHub Actions CI (`verify.yml`, Run #4 `48145220534`, `2026-12-08T22:45:16Z`) independently compiled all 1,250 Lean modules from frozen source (`math_source_tree_sha256 = 67fc314f362bf23fa748b47a5136ef39d6307281601d97dc409caff605133668`), verified both theorem statements, axioms, and transitive closure (`222,565` declarations), passed sequential `leanchecker` replay on all three endpoint modules, and achieved fail-closed `CERTIFIED` with GitHub conclusion `success`. Independent `con-ron --verified` replay has passed both locally on M3 Ultra (`arm64`) and externally via the manual `kernel-replay.yml` CI workflow (`x86_64`, execution Run `48181399018` + fail-closed certified Run `48200562632`, `2026-12-09T00:57:35Z`, GitHub conclusion `success`), accepting all `219,149` declarations from a bit-for-bit identical `4,570,728,561`-byte export (`export_sha256 = 97368e69364790e4453e4ab076245e3cc4ea6a23c2deea6c0e5c5ec3962d5647`).
