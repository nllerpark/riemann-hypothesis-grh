# Lean 4 Module Dependency DAG Analysis

## Integrated source tree (December 21, 2026)

The actual import DAG of the 1,339-module integrated tree is checked by `scripts/ci/reproduction/pipeline.py`. [Run `50703607467`](https://github.com/nllerpark/riemann-hypothesis-grh/actions/runs/50703607467), attempt 1, tested `1ce27bc64eb177ef521241496175bc6197e80db8` and completed each cumulative checkpoint on GitHub-hosted Ubuntu 24.04 x86_64 runners.

| Stage | Lake target | Added project modules | Cumulative closure |
|---|---|---:|---:|
| `lib` | `Lib` | 496 | 496 |
| `fl` | `+New.Congruences.FontaineLaffaille.LocalLossImport` | 100 | 596 |
| `new` | `New` | 344 | 940 |
| `grh` | `GRH` | 399 | 1,339 |

The second checkpoint includes all 89 Fontaine–Laffaille modules and their additional prerequisites. The build metrics report exactly the added module counts above, using only parent checkpoints from the same run attempt. Audit and export depend on `grh`; replay depends on export. See [CI architecture](CI_ARCHITECTURE.md) and the [build chains and metrics](verification/external/50703607467/).

## Historical v1.1.0 DAG analysis (December 8, 2026)

The following measurements, partition comparison and artifact quota projections apply to the 1,250-module v1.1.0 tree and its earlier runner configuration.

All metrics in this document were measured directly from the frozen `1,250`-module Lean 4 source tree (`src/`, `OrbitalMasses/`, `GRH.lean`) and the actual 2-vCPU x86_64 compilation log of GitHub Actions run `48010785859` (`1,238` built modules; `30 s` conservative estimate for the `12` remaining terminal modules).

## 1. Global DAG Properties

| Metric | Measured Value |
|---|---:|
| Total project Lean modules | 1,250 |
| Modules compiled before 6h timeout in run `48010785859` | 1,238 (zero errors) |
| Modules remaining at 6h timeout | 12 |
| Maximum DAG depth (longest import chain) | 131 hops |
| Total compilation work (2-vCPU CI x86_64) | 42,370.0 s (706.2 CPU-min / 11.77 CPU-h) |
| Critical-path length (single-thread lower bound on CI x86_64) | 5,930.3 s (98.8 min) ending at `GRH` |
| Average available parallelism (`total_work / critical_path`) | 7.14× |

## 2. Work Distribution by Top-Level Lake Library

| Library | Modules | Measured CI CPU Time | Share of Work |
|---|---:|---:|---:|
| `Lib` | 494 | 16,179.4 s (269.7 CPU-min) | 38.2% |
| `OrbitalMasses` | 398 (+1 `GRH`) | ~14,775.1 s (246.3 CPU-min) | 34.9% |
| `New` | 345 | 11,271.8 s (187.9 CPU-min) | 26.6% |
| `Portfolio` | 8 | 103.2 s (1.7 CPU-min) | 0.2% |
| `UnifiedHodgeheg` | 3 | 35.3 s (0.6 CPU-min) | 0.1% |
| `Statements` | 1 | 5.2 s (0.1 CPU-min) | <0.1% |

## 3. Inter-Library Dependency Edges

```text
Statements (1) ───────────────────────► New (345) ──► OrbitalMasses (398) ──► GRH (1)
                                          ▲  │              ▲
Portfolio (8) ──(1)──► UnifiedHodgeheg (3)│  │(1)           │(2)
      │                      │            │  ▼              │
      └────────(8)───────────┼────────────┘  Portfolio ─────┘
                             │(2)
                             ▼
                          Lib (494) ──(208)──► New (345)
                             └───────(22)────► OrbitalMasses (398)
```

Exact cross-library import edge counts (`dependency -> consumer`):

| Dependency | Consumer | Edge Count |
|---|---|---:|
| `Lib` | `New` | 208 |
| `New` | `OrbitalMasses` | 44 |
| `Lib` | `OrbitalMasses` | 22 |
| `Portfolio` | `New` | 8 |
| `Portfolio` | `OrbitalMasses` | 2 |
| `UnifiedHodgeheg` | `Lib` | 2 |
| `New` | `Portfolio` | 1 |
| `Portfolio` | `UnifiedHodgeheg` | 1 |
| `Statements` | `New` | 1 |
| `UnifiedHodgeheg` | `New` | 1 |
| `OrbitalMasses` | `GRH` | 1 |

## 4. Why Horizontal Parallel Partitioning Inside `Lib` Was Rejected

Closure analysis of all 18 `Lib.*` sub-namespaces showed dense mutual layering across sub-namespaces:

- `Lib.GaloisRep`: closure = `357` modules (`209.5` CPU-min), depends on 17 other `Lib.*` namespaces.
- `Lib.ClassField`: closure = `328` modules (`192.3` CPU-min), depends on 17 other `Lib.*` namespaces.
- `Lib.Shimura`: closure = `272` modules (`160.3` CPU-min), depends on 16 other `Lib.*` namespaces.
- `Lib.SiegelWeil`: closure = `258` modules (`125.4` CPU-min), depends on 17 other `Lib.*` namespaces.
- `Lib.Weil`: closure = `255` modules (`122.2` CPU-min), depends on 17 other `Lib.*` namespaces.

Splitting `Lib` horizontally across separate runners would cause severe redundant recompilation of shared foundational closures (`Lib.General`, `Lib.Adelic`, `Lib.Cohomology`, `Lib.PadicHodge`).

## 5. Optimal Dependency-Closed Stage Partition

Comparing the two clean dependency-closed library cuts on 2-vCPU GitHub-hosted runners:

| Partition | Stage Breakdown | Max Stage Wall Time (2 vCPU) | Intermediate Artifact Size (`zstd -9`) | Fits 500 MB Free Artifact Quota? |
|---|---|---:|---:|:---:|
| **2-Stage (Implemented)** | **Stage 1:** `Closure(Lib)` (496 mods, 270.1 CPU-min)<br>**Stage 2:** `GRH \ Stage 1` (754 mods, 436.1 CPU-min) + audits + `leanchecker` | ~2h 25m (Stage 1)<br>~3h 55m (Stage 2) | **432.3 MB** (1 artifact) | **Yes** |
| **3-Stage (Alternative)** | **Stage 1:** `Closure(Lib)` (496 mods)<br>**Stage 2:** `Closure(New) \ S1` (355 mods)<br>**Stage 3:** `OrbitalMasses + GRH` (399 mods) | ~2h 25m (Stage 1)<br>~1h 45m (Stage 2)<br>~2h 15m (Stage 3) | **762.1 MB** (432.3 + 329.8 MB) | No (exceeds 500 MB Free limit) |

**Selection rationale:** The 2-stage dependency-closed partition (`Lib` → `GRH` + verification) achieves **zero redundant module compilation**, leaves **>2 hours of wall-clock headroom** below the 6-hour limit on every stage even on 2-vCPU private runners, and keeps intermediate artifact storage (`432.3 MB`) strictly inside GitHub Free's 500 MB artifact quota.
