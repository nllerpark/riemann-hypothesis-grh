# External Runner Evaluation, Runtime, and Cost Estimate

## Measured integrated-tree run (December 21, 2026)

[Run `50703607467`](https://github.com/nllerpark/riemann-hypothesis-grh/actions/runs/50703607467), attempt 1, at `1ce27bc64eb177ef521241496175bc6197e80db8`, passed full reproduction on GitHub-hosted Ubuntu 24.04 x86_64 runners. GitHub records 00:51:31–04:43:37 UTC (3 h 52 min 6 s elapsed). The original [metrics and build chains](verification/external/50703607467/) give the following command times and compressed project checkpoint sizes. Command times exclude job setup and artifact transfer.

| Stage | Command time (s) | Compressed project checkpoint (bytes) |
|---|---:|---:|
| `lib` | 4,295.751 | 449,934,489 |
| `fl` | 4,639.553 | 697,014,782 |
| `new` | 2,788.172 | 1,025,119,072 |
| `grh` | 748.550 | 1,093,017,105 |
| Statement audit | 7.321 | — |
| Closure command | 53.549 | — |
| Three sequential `leanchecker` calls | 14.645 | — |
| Raw export | 373.703 | — |
| `con-ron --verified --jobs=4` | 273.932 | — |

The compressed export payload was 821,947,995 bytes. Large checkpoints and export artifacts have three-day retention; the small evidence artifacts have 90-day retention. The workflow checks actual available memory, swap and disk for admission, export and replay. The run's receipts do not establish an actual billed cost, peak memory or a runtime guarantee on another runner. The older cost and quota projections below concern a different pipeline and runner configuration.

## Historical v1.1.0 runner and cost estimates (December 8, 2026)

All runtime projections below are grounded in two empirical baselines:

1. **External CI baseline (run `48010785859`, `ubuntu-24.04` private runner, 2 vCPUs / 8 GB RAM):**
   - `1,238 / 1,250` modules compiled in `~350` wall-minutes (`42,010 s` module CPU time; `42,370 s` projected for all `1,250` modules including the last 12).
   - Mathlib cache download + decompression (`9,031` files): ~`8–10` minutes (not the primary bottleneck; `<3%` of total runtime).
   - Effective parallelism achieved on 2 vCPUs: `42,010 s / (350 × 60 s) ≈ 2.00×` (near-100% saturation of both cores).
2. **Local reference baseline (M3 Ultra, `arm64-apple-darwin24.6.0`, fresh `verify.sh` run):**
   - `lake build GRH`: `1,807 s` (`30.1` min) wall, `15,472.71 s` user CPU.
   - `leanchecker`: `19 s`.
   - `leanexport`: `171.694 s`; `con-ron --verified`: `109.084 s`; peak RSS `15.33 GiB`.

## 1. Externally Hosted GitHub Runner Specifications & Eligibility

Verified against official GitHub Actions documentation (`docs.github.com`):

| Runner Configuration | vCPU | RAM | SSD | Max Job Timeout | Eligibility for `nllerpark` (Personal Account) | Cost |
|---|---:|---:|---:|---:|---|---|
| Standard `ubuntu-24.04` (private repo) | 2 | 8 GB | 14 GB (+~18 GB freed) | 6 hours | **Eligible now** | Included in monthly allowance (2,000 free min/mo on Free; 3,000 on Pro; $0.008/min overage) |
| Standard `ubuntu-24.04` (public repo) | 4 | 16 GB | 14 GB (+~18 GB freed) | 6 hours | Eligible **only after** public visibility approval | Free / unlimited minutes |
| GitHub Larger Runners (4 / 8 / 16 vCPU) | 4 / 8 / 16 | 16 / 32 / 64 GB | 150–600 GB | 6 hours | **Not eligible** on personal Free/Pro account (requires GitHub Team or Enterprise Cloud org) | Paid per minute ($0.016 / $0.032 / $0.064 per min) |

**Artifact storage limits (GitHub Actions):** 500 MB (Free), 1 GB (Pro), 2 GB (Team), 50 GB (Enterprise). Cache storage is 10 GB per repository across plans.

**Policy decision:** Because personal accounts cannot provision GitHub Larger Runners without upgrading to a paid Team/Enterprise organization—and no paid infrastructure is authorized—the redesigned workflow targets standard ephemeral `ubuntu-24.04` runners at **$0 incremental infrastructure cost**.

## 2. Sub-Linear Scaling Model Across vCPU Counts

Compilation wall-clock time is bounded below by both Amdahl's law (the **98.8-minute critical path** on CI x86_64) and work divided by cores (`706.2 CPU-min / P`), plus fixed setup/cache/audit overhead (~12 min per job):

$$T_{\text{build}}(P) \approx \max\!\left(T_{\text{crit}},\, \frac{T_{\text{work}}}{\eta(P) \cdot P}\right) + T_{\text{overhead}}$$

where measured `T_work = 706.2 CPU-min`, `T_crit = 98.8 min`, and `η(P)` captures scheduling/tail-straggler efficiency (`~0.98` at 2 vCPU, `~0.92` at 4 vCPU, `~0.78` at 8 vCPU, `~0.55` at 16 vCPU because average DAG parallelism is `7.14×`):

| Runner vCPUs | Stage 1 (`Lib`, 496 mods) | Stage 2 (`GRH` + Audits, 754 mods) | Total Pipeline Wall Time | Single-Job Alternative? |
|---:|---:|---:|---:|---|
| **2 vCPU (private `ubuntu-24.04`)** | **~145 min** (~2h 25m) | **~235 min** (~3h 55m) | **~385 min** (~6h 25m) | No (exceeds 6h cap by ~15 min) |
| **4 vCPU (public `ubuntu-24.04`)** | ~78 min (~1h 18m) | ~125 min (~2h 05m) | ~205 min (~3h 25m) | Yes (~3h 15m single-job) |
| **8 vCPU (Team/Ent larger runner)** | ~52 min | ~82 min | ~135 min (~2h 15m) | Yes (~2h 00m, near critical path) |
| **16 vCPU (Team/Ent larger runner)** | ~45 min | ~72 min | ~118 min (~1h 58m) | Yes (~1h 50m, critical-path bound) |

*Key insight:* Scaling from 8 to 16 vCPUs yields minimal speedup (<15%) because the 131-hop critical path (`98.8 min` on CI x86_64) dominates once `P > 7.14`.

## 3. Resource & Cost Budget (2-Stage Pipeline on Private `ubuntu-24.04`)

- **Billable minutes per full run:** `~2 + 145 + 235 + 1 ≈ 383` minutes (~19% of GitHub Free's 2,000 min/month quota).
- **Peak memory:** `lake build` on 2 vCPUs ran cleanly within the 8 GB RAM envelope in run `48010785859`. Note that `con-ron --verified` on the 4.57 GB NDJSON export peaked at 15.33 GiB RSS on macOS; therefore `con-ron` is placed in the manual `kernel-replay.yml` workflow (ideal on 16 GB public runners or larger runners), while `leanchecker` (~19 s locally, low RSS) runs in `verify.yml` Stage 4 (`stage-4-leanchecker`).
- **Disk usage:** Freeing `/usr/local/lib/android/sdk` provides `>30 GiB` free SSD space; `.lake/packages` (~7.2 GB) + `.lake/build` (~10 GB peak) fits comfortably.
- **Artifact storage:** Stage 1 tarball (`432.3 MB`, 14-day retention) + receipts (`<5 MB`, 90-day retention) = `~437 MB` peak, staying below the 500 MB Free quota.
