# The Riemann Hypothesis and the Generalized Riemann Hypothesis

### A Structural Reconstruction through Orbital Masses, Integral Determinants, and Theta Lifts

**Park Junhu · Seoul National University** (`nller.park@snu.ac.kr`)\
184-page human-readable mathematical argument · Lean 4 formalization · Zero sorry · Independent kernel verification

[![Recorded full external verification: PASS (2026-12-21)](https://img.shields.io/badge/Recorded%20full%20external%20verification-PASS%20%282026--12--21%29-brightgreen)](https://github.com/nllerpark/riemann-hypothesis-grh/actions/runs/50703607467)
[Recorded full external verification (December 21, 2026)](https://github.com/nllerpark/riemann-hypothesis-grh/actions/runs/50703607467) · [Certification evidence](verification/external/50703607467/)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24883549.svg)](https://doi.org/10.5281/zenodo.24883549)

[Read the 184-page manuscript (PDF)](manuscript/main.pdf) · [TeX sources](manuscript/main.tex) · [Public Lean entry point (`GRH.lean`)](GRH.lean) · [Mathematical contributions](MATHEMATICAL_CONTRIBUTIONS.md) · [Verification receipts](RELEASE_MANIFEST.md)

Additional documentation: [Verification guide](docs/VERIFICATION.md) · [The Fontaine–Laffaille case of the local estimate](docs/FONTAINE_LAFFAILLE.md) · [Companion essay](docs/Human_Readable_Mathematical_Proof.md) ([PDF](docs/Human_Readable_Mathematical_Proof.pdf))

This repository presents a 184-page human-readable mathematical argument for the Riemann Hypothesis (RH) and the Generalized Riemann Hypothesis (GRH) for Dirichlet $L$-functions, drawing on structural mathematical machinery developed during an ongoing investigation of the Yang–Mills mass gap problem.

The accompanying Lean 4 formalization has passed the recorded native and independent kernel verification procedures. The manuscript, its mathematical architecture, and its relationship to the formalized statements are presented for independent scholarly examination.

| Headline Summary | Recorded Status |
|---|---|
| **Formalized theorem statements** | **Riemann Hypothesis (RH)** (`OrbitalMasses.riemannHypothesis : RiemannHypothesis`) and **Dirichlet GRH** (`OrbitalMasses.generalizedRiemannHypothesis : DirichletLZerosOnLine`), exposed in [GRH.lean](GRH.lean) |
| **Human-readable mathematical argument** | *Orbital Masses, Integral Determinants and Nonvanishing of Dirichlet $L$-Functions* — **184-page manuscript** ([`manuscript/main.pdf`](manuscript/main.pdf), December 7, 2026, revised December 8, 2026; § 23 revised, derivations supplemented and bibliography completed December 13–14, 2026) with full TeX sources |
| **`sorry` / axioms** | **Zero `sorryAx` dependencies** in the audited theorem closure; depends strictly on the **three standard foundational axioms** `propext`, `Classical.choice`, and `Quot.sound` ([theorems.log](verification/receipts/theorems.log)) |
| **Native kernel replay** | **`leanchecker` passed** on `GRH`, `OrbitalMasses.RiemannHypothesis`, and `OrbitalMasses.GeneralizedRiemannHypothesis` ([leanchecker.log](verification/receipts/leanchecker.log)) |
| **Independent Rust kernel** | `con-ron --verified` accepted 226,313 declarations from the 5,086,968,352-byte two-root export ([con-ron.log](verification/receipts/con-ron.log) · [replay.json](verification/receipts/replay.json)); v1.1.0: 219,149 declarations from 4,570,728,561 bytes |
| **External full reproduction** | Passed on GitHub-hosted Linux x86_64 runners, [run `50703607467`](https://github.com/nllerpark/riemann-hypothesis-grh/actions/runs/50703607467), attempt 1; tested SHA `1ce27bc64eb177ef521241496175bc6197e80db8`. The closure graph and raw export hashes match the local verification. |
| **Toolchain & library** | Lean 4.35.0, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, 1,339 mathematical Lean 4 source files (633,376 lines); v1.1.0: 1,250 files (513,558 lines) |
| **Direct Fontaine–Laffaille formalization** | The case $p\nmid MJ$ of the local estimate (Lemma 15.10), which the manuscript proves by a Fontaine–Laffaille extension (and also through the Kummer chart), is now proved in Lean by the Fontaine–Laffaille argument. The four other local cases proceed through the Kummer chart, in the manuscript and in Lean ([details](docs/FONTAINE_LAFFAILLE.md)) |
| Scholarly status | Manuscript and formalization presented for independent mathematical examination. Kernel verification and scholarly acceptance are distinguished throughout this repository. |

---

## Overview of the Mathematical Architecture

The manuscript presents a derivation of a bound on a one-sided prime remainder in arithmetic progressions, with exponent $-1/2+4\alpha+\delta$ for fixed $0<\delta\le\alpha<1/100$ and an eventual coefficient strictly below $2.004267 \cdot \varphi(q)$ at each fixed admissible modulus $18480 \mid q$, through the Gram determinant of integral theta lifts over a CM field $E = K(\mu_{q_1})$.

The proposed mathematical argument pairs this signed remainder with a common quadratic prime selector and a one-sided Landau order-comparison principle to obtain the nonvanishing of every Dirichlet $L(s,\chi)$ in the open half-plane $\mathrm{Re}(s)>1/2$, with the simple pole at $s=1$ of the principal character treated separately. Functional-equation reflection then yields the critical-line assertions for Dirichlet $L$-functions and for the Riemann zeta function.

| Part | Manuscript Sections | Core Mathematical Content |
|---|---|---|
| **Part I** | §§ 2–3 | Uniform Jacobi second moment, common quadratic twist prime $d \equiv 7 \pmod 8$, CM datum, principal levels $M = p_0p_1$, junction prime $N$, and digit-box sparse weight set $\Phi_b$. |
| **Part II** | §§ 4–9 | Degree-uniform ideal-zeta excess $(\zeta(4)-1)2^{-u}$, short Krylov subspace moments at selected split primes ($20q^{-29k/30}$), single-orbit valuation-tuple shell certificates, common priced denominator cover $\mathcal{I}_T(K_T)\le\mu_T(K_T)\mu_T(C_T)(1+b^{-6})$, and cardinality-independent relative denominator control. |
| **Part III** | §§ 10–14 | Common-lattice corank stratification, rational pair counting, two-gauge Schur comparison, simultaneous Poincaré moment bounds ($e=2.000001\cdot b^{-6}$), SPADES centered orthogonal decomposition, and centered translate selection covering a fraction of at least $1-x^{-63}$ within a budget of $66\log x$. |
| **Part IV** | §§ 15–20 | FINER finite harmonic truncation, simultaneous cyclotomic specialization, HODGEHEG valuation-ring clearing, integral seesaw identity across the $m\times m$ turn grid, short spanning columns at polynomial auxiliary depth $\lceil x\rceil^{38}$, occupancy-sensitive long-form Gram determinant inequality, and zero exclusion. |

The ramified theta chain, integral seesaw, and lift-height comparison follow Alpöge’s approach and the readable edition of Sernau and collaborators.

Park Junhu’s single-orbit construction prices denominators orbit by orbit. Joint-minor incidence and a finite-subgroup trace estimate control two moments of the same Poincaré map; SPADES selects translates, and the determinant comparison charges the short completion only in the missing dimensions.

The two older local Bessel bounds drop out of both formal theorem closures. Five arithmetic results, including the integral seesaw and the signed height comparison, retain their upstream proofs.

The mathematical comparison identifies each result and links the corresponding proof paths and removal tests.

The observed-column numerator-ideal estimate in § 22 provides a separate comparison. Its required lower bound for an independent zero-exclusion argument remains open.

Section 15 presents the zero-budget local argument and the positive-budget comparison; independent review of the auxiliary estimates in the latter case remains outstanding.

The present work is therefore described as a structural reconstruction within an established mathematical lineage, rather than as an entirely independent replacement of every upstream arithmetic component.

---

## Provenance, Folklore & Mathematical Lineage

> “This letter originated in the United Kingdom and has circled the globe several times…”

Strictly speaking, the problem originated in Berlin in 1859, acquired its British postage through Hardy and Littlewood, and eventually reached a workstation in Seoul.

Forwarding this repository to seven colleagues within twenty-four hours is optional. Running `lake build` is encouraged, although the author makes no guarantees concerning subsequent good fortune.

The arithmetic traditions underlying the present work substantially predate contemporary automated theorem proving. They draw on four established lines of inquiry:

- Prime remainder estimates and one-sided oscillation principles stemming from Riemann (1859), von Koch, Landau, and Hardy–Littlewood.
- Multiplicity and determinant arguments originating in Stepanov’s (1969) and Bombieri’s (1973–1974) function-field proofs of the Weil bounds.
- Classical theta correspondences, Siegel–Weil and seesaw identities, and automorphic period and mass estimates.
- Finite-place integral structures, valuation-ring duality, and simultaneous cyclotomic specialization.

Each of these traditions carries longstanding quantitative difficulties: balancing arithmetic divisibility gains against archimedean height costs, enforcing simultaneous rather than individual constraints across families of places and twists, controlling non-diagonal orbital contributions, and bridging the gap between averaged and individual estimates.

---

## Historical Context & Quantitative Obstructions

The technical obstacles addressed in the manuscript sit within well-documented problems in analytic and arithmetic number theory.

### 1. Prime remainders and one-sided zero exclusion

Since Riemann’s 1859 memoir and von Koch’s conditional remainder estimates, two-sided prime-counting errors have been linked directly to zero-free half-planes.

Landau’s positivity principle for Laplace and Mellin transforms provides a mechanism through which a suitably calibrated one-sided bound on a signed prime remainder can preclude off-line zeros without requiring symmetric cancellation.

Explicit conditional criteria and empirical threshold studies continue to appear, including unreviewed preprints such as Vega’s Cambridge Open Engage manuscript 61dda30ce7b75159bd967416 on Chebyshev-function thresholds.

Converting a one-sided criterion into an unconditional mathematical argument requires an arithmetic mechanism capable of producing the necessary signed remainder bound in fixed progressions.

### 2. Multiplicity, determinants, and the characteristic-zero obstruction

Stepanov (1969) and Bombieri (1973–1974) bypassed cohomological intersection theory over finite fields by constructing auxiliary rational functions vanishing to high multiplicity $m\approx\sqrt{q}$ at $\mathbb{F}_q$-rational points, using Frobenius and Hasse derivatives to keep pole orders controlled while proving nonvanishing of the associated linear system.

In characteristic zero, the absence of a global Frobenius endomorphism and the factorial growth of ordinary derivatives obstruct direct transfer.

Producing a comparable divisibility gain without overwhelming archimedean norms motivates the replacement of high-order differentiation with arithmetic lattices, integral theta lifts, and Gram determinant comparisons whose covolume and index losses remain quantitatively balanced.

### 3. Automorphic masses, periods, and averaged versus individual bounds

The period-and-moment literature—from Kohnen–Zagier (1981), Goldfeld–Hoffstein (1985), Katok–Sarnak (1993), Heath-Brown (1995), and Conrey–Iwaniec (2000) through Ichino’s pullback formula for Saito–Kurokawa lifts (2005), Blomer–Khan–Young (2013), Liu–Young (2014), Blomer (2015, 2019), and Duke–Imamoğlu–Tóth (2016)—illustrates a persistent gap between unconditional averaged asymptotics and individual estimates.

A concrete benchmark is provided by Blomer and Corbett (2022, Math. Ann. 382, 1323–1424, DOI: 10.1007/s00208-021-02268-6), who study restriction norms of degree-2 Siegel modular forms.

Their introduction contrasts the available individual bound

$$\mathcal{N}(F_h)\ll k^{2+\varepsilon}$$

with the Lindelöf-type target

$$\mathcal{N}(F_h)\ll k^{\varepsilon},$$

which lies beyond the techniques considered there, while establishing the unconditional averaged asymptotic

$$\mathcal{N}_{\mathrm{av}}(K)=4\log K+O(1).$$

Along the way, they document the difficulty of applying existing spectral summation formulae directly to quadrilinear products of half-integral-weight Fourier coefficients, the $\varepsilon$-power loss in preliminary large-sieve bounds, and the need for a new relative trace formula for pairs of Heegner periods with further quantitative savings.

The present manuscript does not claim to resolve their individual restriction-norm conjecture. The example illustrates the structural tension between averaged and individual automorphic bounds.

### 4. Finite-place orbital masses and integral clearing

Turning automorphic period identities (Weil 1965; Kudla 1984) into integral determinant bounds requires uniform control of local orbital integrals, noncompact congruence complements, and denominator accumulation across arbitrary finite sets of places, together with simultaneous cyclotomic specialization and valuation-ring clearing across all lift indices and embeddings.

Where contemporary formalization infrastructure provides algebraic and adelic building blocks—specifically sources from Anthropic’s readable edition of Levent Alpöge’s Lean development, including unchanged and modified modules in src/Lib/ and src/New/ and the shared src/Statements.lean—this provenance is preserved explicitly in NOTICE and [ATTRIBUTION.md](ATTRIBUTION.md).

The upstream nonvanishing endpoint is excluded from the proof closure of the present formalized theorem statements.

---

## Structural Frameworks Developed During the Yang–Mills Investigation

The structural mathematical machinery employed in this manuscript was originally developed with an entirely different problem in mind: the Yang–Mills mass gap.

Three structural frameworks—SPADES, FINER, and HODGEHEG—were developed in the course of an ongoing attempt to address quantitative and structural obstructions in four-dimensional lattice gauge theory.

None was originally designed for the study of Dirichlet $L$-functions.

The target theorem was not the original design specification of these theories. It became an application of them.

Their arithmetic application does not imply that the original Yang–Mills mass gap problem has been resolved.

### SPADES — Selective Structural Preservation via Conditional Decomposition and Minimal Response Spaces

Originally developed to isolate structurally relevant responses without retaining unnecessary ambient degrees of freedom, SPADES separates scalar contributions from traceless Hilbert–Schmidt responses through a centered orthogonal decomposition.

In the present manuscript (§ 14), this decomposition is applied to the compressed group average $C_0$ of the scaled Poincaré map.

Combining the lower trace bound and upper second-moment bound with simultaneous error

$$e=2.000001\cdot b^{-6}$$

yields the variance estimate

$$\Vert C_0-(u/D)I\Vert_{\mathrm{HS}}^2\le 3eu^2/D,$$

driving a two-phase deterministic translate selection that compresses the uncovered target fraction below $x^{-63}$ within a normalized translate budget of $66\log x$.

### FINER — Filtered Infinitesimal Nets for Energetic Recovery

Originally developed to recover quantitative information through filtered approximation and conditional variational structures, FINER controls explicit finite approximation horizons from summable error budgets.

In its arithmetic application (§ 15, Lemma 15.3), FINER supplies a uniform finite harmonic cutoff on cyclotomic root radii: given

$$\sum_{h\ge0}u_h\le B_0,\qquad u_h\ge0,$$

and parameters $\delta,\rho>0$, a single index $h\ge1$ satisfies both

$$(h+1)u_h\le\delta$$

and

$$1/\varphi(\ell^h)\le\rho$$

for all primes $\ell$ simultaneously.

Simultaneous specialization is stronger than separate existence statements for individual constraints, because a single torsion-point selection for each coefficient embedding must accommodate all lift powers, ramified critical pairs, and signs at once without multiplying separate denominator penalties.

### HODGEHEG — Unified Analytical and Integral Hodge–Obstruction Decomposition

Originally developed to study splitting obstructions across analytical and integral settings, HODGEHEG links structural decomposition defects with quantitative spectral and valuation-theoretic invariants.

In the integral determinant construction (§ 15, Lemma 15.2), its valuation-ring splitting duality equates the length of a full-rank lattice inclusion over a DVR with that of its dual, bounds the splitting defect of an idempotent projection by the valuation of a clearing operator on the retained component, and combines Teichmüller hyperplane avoidance over the residue field to attain the minimum coefficient valuation simultaneously across retained eigencomponents.

---

## Arithmetic Architecture and Structural Contributions

The following sections summarize the mathematical constructions and estimates presented in the manuscript. Their statements, assumptions, derivations, and formal counterparts are available for examination in the accompanying sources.

### Finite-place orbital mass and denominator control

At the two selected split level primes (§ 5), positive Fourier collision on the compact quotient converts short Krylov subspace moments (Lemma 5.1) into the oriented frame fixer bound

$$20q^{-29k/30}$$

and relative fixer price

$$4b^{6k}I\cdot\mathcal{I}(Z)\le\mathcal{I}(K)$$

(Proposition 5.4).

On every remaining conjugation star-orbit $U=\lbrace w,\bar{w}\rbrace$ (§ 8), each nonempty denominator ideal of index at most $2^t$ is injectively encoded by its tuple of local valuation exponents, yielding at most

$$(t+1)^{|U|}\le(t+1)^2$$

active ideals per dyadic shell without any ideal-zeta assumption (Theorem 8.2).

Integrating the two-frame majorant (§§ 6–7) produces the single-orbit bound

$$1+b^{-101}p(w)^{-2}$$

(Theorem 8.6), where $p(w)$ is the least prime factor of $q_w$.

Because the reciprocal squares satisfy the degree-uniform sum bound

$$\sum p(w)^{-2}\le[E:\mathbb{Q}]/2$$

(Lemma 4.1), and the Euler excess is at most $(\zeta(4)-1)2^{-u}$ (Proposition 4.2), Haar disintegration across measurable boxes (Lemma 9.1) assembles a common priced denominator cover

$$\mathcal{I}_T(K_T)\le\mu_T(K_T)\mu_T(C_T)(1+b^{-6})$$

(Theorem 9.4), whose relative denominator cost is independent of the cardinality of the denominator set $T$.

### Rational pair counting and simultaneous Poincaré control

Using the priced cover, rational pairs are stratified by the corank of their common lattice (§§ 10–12).

Fixed-Gram and all-corank counts are combined with discriminant and principal-minor gauges via a two-gauge Schur comparison, controlling both the witnessed rational links and the minor-failure mass.

On a single scaled Poincaré map (§ 13), this produces simultaneous lower projected-trace and upper mixed-moment bounds with error

$$e=2.000001\cdot b^{-6},$$

which feed directly into the SPADES centered translate-selection argument (§ 14).

### Simultaneous specialization and integral clearing

At each coefficient embedding $\iota:\mathbb{C}\simeq\overline{\mathbb{Q}}_\ell$ (§ 15), FINER finite harmonic truncation (Lemma 15.3) and HODGEHEG valuation-ring splitting duality with Teichmüller hyperplane avoidance (Lemma 15.2) combine with simultaneous cyclotomic specialization (Proposition 15.1, Lemmas 15.4–15.5) and shift-loss removal along the abelian-variety arc (Lemma 15.6, together with torsion detection and DVR normal generation in Lemmas 15.7–15.8).

The simultaneous congruence clearing (SCC) step normalizes selected rows at their minimal valuations; Proposition 15.11 distinguishes the additive row price from a uniform cap.

A single $m$-fold twist per embedding serves every lift index, ramified critical pair, and sign across the $m\times m$ turn grid, keeping the total finite-place denominator contribution within the regular-family budget.

### Occupancy-sensitive determinant assembly

The integral seesaw identity across adjacent arrows of the chain (Proposition 16.1) transfers lattice estimates to lifted columns using one nonzero scalar common to all twists.

Missing target dimensions are completed by short spanning columns constructed at polynomial auxiliary depth

$$h=\lceil x\rceil^{38}$$

(§ 17, Corollary 17.2), each incurring a logarithmic cost of at most

$$x^{99}+x^{75}b+b.$$

In the long-form Gram determinant inequality (Proposition 18.1, Corollary 18.2), the occupied proportion

$$r_0\ge1-x^{-63}$$

enters the principal arithmetic gain, while the auxiliary spanning cost is charged only to the unoccupied proportion

$$1-r_0\le x^{-63}.$$

The manuscript derives from the resulting determinant bound an eventual one-sided prime-remainder coefficient strictly below

$$2.004267\cdot\varphi(q)$$

(§ 18).

This is the quantitative input used in the concluding argument for nonvanishing in $\mathrm{Re}(s)>1/2$ and the critical-line assertions (§§ 19–20).

---

## From Gauge Theory to Arithmetic

The present research programme was originally directed towards an attempt to address the Yang–Mills mass gap problem, rather than designed exclusively as a search for a mathematical argument for GRH.

The structural theories developed during that investigation were subsequently transferred into an arithmetic setting.

The distinction between this workflow and approaches organised primarily around large-scale autonomous proof search lies in the provenance, organisation, and deployment of the mathematical machinery.

Artificial intelligence tools and large language models participated substantially in human-directed mathematical exploration, development of arguments, quantitative estimation, adversarial examination, formal implementation, and manuscript preparation.

The organisation of the mathematical framework, selection of proof obligations, and acceptance or rejection of reductions remained under the author’s direction.

The distinction is therefore not the absence of artificial intelligence, but the origin of the mathematical architecture and the manner in which it was developed and examined.

The original gauge-theoretic problem remains under investigation. Its arithmetic detour is the subject of the present manuscript.

---

## Formal Verification (Lean 4)

The companion library uses Lean 4.35.0 and Mathlib revision 56a005855ea17e0b0958f73ec801ae140b0a1679.

The two-root distribution contains 1,339 mathematical Lean source files and 633,376 source lines: the 1,250 files (513,558 lines) of v1.1.0 and the 89 files of the Fontaine–Laffaille development integrated into this repository. The earlier 1,331-module distribution exposed five theorem roots.

The verification results reported below concern the formalized theorem statements and their transitive dependencies. They are distinguished from independent scholarly assessment of the human-readable manuscript.

### Audited Public Declarations

The entry point [GRH.lean](GRH.lean) imports the following theorem declarations:

- `OrbitalMasses.riemannHypothesis : RiemannHypothesis`
- `OrbitalMasses.generalizedRiemannHypothesis : DirichletLZerosOnLine`

The [statement checks](verification/Statements.lean) expand the zeta and Dirichlet predicates, including their domains and exclusions.

### Reproduction and Verification Commands

Install elan, Git, Python 3.9 or later, and a C compiler.

The verifier checks the dependency revisions, builds the sources, and checks the statements. It then traces the proof closure, runs leanchecker, replays the two-root export with con-ron, and checks the distribution hashes.

```sh
elan toolchain install "$(cat lean-toolchain)"
bash ./verify.sh
```

For full hosted CI reproduction, explicitly select `mode=full` when dispatching `verify.yml`:

```sh
gh workflow run verify.yml --repo nllerpark/riemann-hypothesis-grh \
  --ref main -f mode=full -f heavy_swap_gib=16
```

The workflow defaults to `receipt-only`, which checks the frozen inputs and historical receipts without executing Lean. Full mode builds and checks the project and runs the independent Rust kernel in a single run attempt. See [CI architecture](CI_ARCHITECTURE.md).

[Release manifest and reproducibility](RELEASE_MANIFEST.md) · [Repository metadata](REPOSITORY_METADATA.md)

### Recorded Verification Status

The record in this subsection is that of the v1.1.0 release of December 8, 2026. The verification of the current integrated source tree is recorded in the subsection that follows it.

The frozen v1.1.0 mathematical source tree (`1,261` frozen inputs, `1,250` Lean 4 source files, `513,558` lines, mathematical source tree SHA-256 `67fc314f362bf23fa748b47a5136ef39d6307281601d97dc409caff605133668`) has been verified both locally on M3 Ultra and externally on ephemeral GitHub-hosted `ubuntu-24.04` runners using Lean 4.35.0 and pinned Mathlib (`56a005855ea17e0b0958f73ec801ae140b0a1679`).

#### Verification Provenance Matrix

| Verification Layer | Environment | Status | Recorded Evidence |
|---|---|---|---|
| **Local clean full pipeline (`bash ./verify.sh`)** | Local M3 Ultra (`arm64-apple-darwin24.6.0`) | **Passed** (`exit 0`, 37 min 19 s) | [resource-usage.json](https://github.com/nllerpark/riemann-hypothesis-grh/blob/d287bebcb02f62a8cd823f569d579df1a1aed849/verification/receipts/resource-usage.json) · [replay.json](https://github.com/nllerpark/riemann-hypothesis-grh/blob/d287bebcb02f62a8cd823f569d579df1a1aed849/verification/receipts/replay.json) (v1.1.0 receipts) |
| **External GitHub Actions compilation** | Ephemeral GitHub-hosted `ubuntu-24.04` (`x86_64`) | **Passed** (Stage 1: 496 mods in run `48072144842`; Stage 2: 754 mods in run `48145220534`, 10,176.7 s) | [Run #4 (`48145220534`, `success`)](https://github.com/nllerpark/riemann-hypothesis-grh/actions/runs/48145220534) |
| **External statement, axiom & transitive closure audits** | Ephemeral GitHub-hosted `ubuntu-24.04` (`Stage 3`) | **Passed** (`Statements.lean` 118.8 s; `Closure.lean` 118.0 s; `222,565` declarations; `0` `sorryAx`; standard 3 axioms only; `graph_sha256` identical to local) | [Run #4 (`48145220534`)](https://github.com/nllerpark/riemann-hypothesis-grh/actions/runs/48145220534) |
| **External `leanchecker` kernel replay** | Ephemeral GitHub-hosted `ubuntu-24.04` (`Stage 4`) | **Passed** (219.0 s total across all 3 endpoint modules sequentially, all `exit 0`) | [Run #4 (`48145220534`)](https://github.com/nllerpark/riemann-hypothesis-grh/actions/runs/48145220534) |
| **Independent `con-ron --verified` kernel replay** | Local M3 Ultra (`arm64`) **and** external GitHub-hosted `ubuntu-24.04` (`x86_64`) | **Passed locally & externally** (`219,149` declarations accepted, `4,570,728,561 B`, bit-for-bit identical export SHA-256 `97368e69364790e4453e4ab076245e3cc4ea6a23c2deea6c0e5c5ec3962d5647`; external `con-ron` `489.0 s`) | [Run `48181399018`](https://github.com/nllerpark/riemann-hypothesis-grh/actions/runs/48181399018) · [Certified Run `48200562632` (`success`)](https://github.com/nllerpark/riemann-hypothesis-grh/actions/runs/48200562632) · [replay.json](https://github.com/nllerpark/riemann-hypothesis-grh/blob/d287bebcb02f62a8cd823f569d579df1a1aed849/verification/receipts/replay.json) |
| **Final fail-closed CI certification** | Ephemeral GitHub-hosted `ubuntu-24.04` (`verify.yml` & `kernel-replay.yml`) | **CERTIFIED** (`verify.yml`: `2026-12-08T22:45:16Z`; `kernel-replay.yml` incl. `leanchecker` & `con-ron --verified`: `2026-12-09T00:57:35Z`; both GitHub conclusion `success`) | [Run `48145220534`](https://github.com/nllerpark/riemann-hypothesis-grh/actions/runs/48145220534) · [Run `48200562632`](https://github.com/nllerpark/riemann-hypothesis-grh/actions/runs/48200562632) · [CI_ARCHITECTURE.md](CI_ARCHITECTURE.md) |

Here, CERTIFIED denotes the recorded status of the fail-closed computational verification pipeline. It does not denote certification by a mathematical society, journal, university, or prize-awarding institution.

*Note on preserved Run #3 (`48141186341`):* Run #3 also completed every executed verification stage with green `success` and fail-closed `CERTIFIED` (`2026-12-08T22:32:28Z`), while its GitHub run-level conclusion remained `cancelled` due to an earlier cancellation request.

Run #4 (48145220534) independently reproduced Stage 2–Stage 5 and achieved both CERTIFIED and GitHub conclusion success.

Official precompiled Mathlib .oleans were fetched from cache.mathlib.org at the pinned revision; all 1,250 project Lean modules were compiled from frozen source on external runners.

#### Local Clean Verification Timings (M3 Ultra, December 8, 2026)

| Verification stage | Result | Execution time |
|---|---|---:|
| Clean Lean build | Passed | 1,807 s |
| RH and Dirichlet GRH theorem statement checks | Passed | — |
| Foundational axiom audit | Passed — standard three axioms only | — |
| `sorryAx` dependencies | Zero | — |
| Native kernel replay (`leanchecker`) | Passed | 19 s |
| Lean theorem export | Completed | 171.694 s |
| Independent kernel replay (`con-ron --verified`) | Passed | 109.084 s |
| Complete verification pipeline | Passed (exit code 0) | 37 min 19 s |

The independent Rust kernel (`con-ron --verified`, reproduced both locally on M3 Ultra `arm64` and externally on GitHub-hosted `ubuntu-24.04` `x86_64`) accepted 219,149 declarations from a 4,570,728,561-byte export.

Both platforms produced a bit-for-bit identical export with SHA-256:

```text
97368e69364790e4453e4ab076245e3cc4ea6a23c2deea6c0e5c5ec3962d5647
```

The project inventory contains 69,320 declarations in the retained modules, of which 52,321 are reachable from the two theorem roots.

The transitive dependency audit (matching identically between M3 Ultra and external GitHub Actions Run #4, `graph_sha256 = 210762ae8a9dcaaa9d095c12284ef4d93bce3e55593485dba4d2729e98136a40`) identifies 222,565 declarations and exactly three standard foundational axioms: `propext`, `Classical.choice`, and `Quot.sound`.

All 1,261 frozen proof and build inputs matched the verified source fingerprints (`math_source_tree_sha256 = 67fc314f362bf23fa748b47a5136ef39d6307281601d97dc409caff605133668`).

[Source and closure counts](https://github.com/nllerpark/riemann-hypothesis-grh/blob/d287bebcb02f62a8cd823f569d579df1a1aed849/verification/receipts/core-scope.json) · [Theorem and axiom checks](https://github.com/nllerpark/riemann-hypothesis-grh/blob/d287bebcb02f62a8cd823f569d579df1a1aed849/verification/receipts/theorems.log) · [Independent replay](https://github.com/nllerpark/riemann-hypothesis-grh/blob/d287bebcb02f62a8cd823f569d579df1a1aed849/verification/receipts/replay.json) · [Resource usage](https://github.com/nllerpark/riemann-hypothesis-grh/blob/d287bebcb02f62a8cd823f569d579df1a1aed849/verification/receipts/resource-usage.json) · [CI architecture](CI_ARCHITECTURE.md)

### Direct Fontaine–Laffaille Formalization

The manuscript proves its local estimate (Lemma 15.10) case by case. Write $M=p_0p_1$ for the product of the two level primes, $J$ for the integer defined in that lemma, and $\lambda=v_p(J)$; for a prime $p\nmid M$, the condition $p\nmid J$ is equivalent to $p>2b$. For the primes $p\nmid MJ$ the text uses a Fontaine–Laffaille extension argument (pp. 95–96); it also obtains this case from the Kummer-chart estimate ("Integral cup products and the vanishing case", pp. 97–99), and the proof of Lemma 15.10 treats it within the chart range $p>Q$, $\lambda<H^3$. The four remaining cases are Kummer-chart arguments in the manuscript itself. In v1.1.0 the Lean proof of the first case also proceeded through the Kummer chart, as § 23 of the manuscript stated.

In the current GRH repository, the Lean proof of that case directly formalizes the Fontaine–Laffaille argument.

This is not an assertion that the Kummer-chart and Fontaine–Laffaille methods reach equivalent endpoints. For this one case, the manuscript's Fontaine–Laffaille argument and the theory it relies on are formalized in Lean. The argument is the paragraph labelled `local:fl-zero` in [`galois_local_derivation.tex`](manuscript/sections/galois_local_derivation.tex). The formalized argument lies on the proof path of both public theorems. Its endpoint, [`KummerChart.dualDefect_eq_zero_of_two_mul_lt`](src/New/Congruences/FontaineLaffaille/ChartZeroAllowance.lean#L58), is applied when $2b<\ell$ at the start of the proof of the local lemma ([`CrystallineCocycles.lean`, line 521](src/New/Congruences/LocalLoss/CrystallineCocycles.lean#L521)). Its hypotheses are those of the local lemma at an unramified crystalline place, together with $2b<\ell$ ([statement and hypotheses](docs/FONTAINE_LAFFAILLE.md#2-what-the-lean-proof-does-at-this-case)). Accordingly, the formal-correspondence section of the manuscript (§ 23, [`formal_correspondence.tex`](manuscript/sections/formal_correspondence.tex#L87)) now reads: "The separate small-weight argument … uses a Fontaine–Laffaille extension; the formal proof of that case also does, and the other cases proceed through the Kummer chart."

| Local case | Manuscript | Lean formalization |
|---|---|---|
| $p\nmid MJ$ (the defect is zero) | Fontaine–Laffaille (also through the Kummer chart) | Fontaine–Laffaille: `New.Congruences.FontaineLaffaille.KummerChart.dualDefect_eq_zero_of_two_mul_lt`, applied when $2b<\ell$ in `New.Selmer.normLength_dualDefect_le_of_noMultipleNear` |
| $p>Q$, $1\le\lambda<H^3$ | Kummer chart | Kummer chart (unchanged) |
| $p>Q$, $\lambda\ge H^3$ | Kummer chart | Kummer chart (unchanged) |
| $p\nmid M$, $p\le Q$ | Kummer chart | Kummer chart (unchanged) |
| $p\mid M$ | tame Kummer chart | tame Kummer chart (unchanged) |

- The addition comprises 89 Lean files (119,805 physical lines, 105,878 lines of code) in [`src/New/Congruences/FontaineLaffaille/`](src/New/Congruences/FontaineLaffaille/) and thirteen added lines in one previously released proof, [`CrystallineCocycles.lean`](src/New/Congruences/LocalLoss/CrystallineCocycles.lean). The two public theorem statements are unchanged.
- The Kummer chart has not been removed from the formal proof. The four remaining cases use it in the manuscript itself, three of them to establish positive bounds rather than vanishing, and the modules carrying the chart estimates remain in the dependency closure of both theorem roots to the same extent as in v1.1.0.
- The Lean argument is not a transcription of the manuscript's paragraph. One step is proved by a different argument, and two results that the manuscript cites from the literature are proved within the library. [docs/FONTAINE_LAFFAILLE.md](docs/FONTAINE_LAFFAILLE.md) lists the steps, the differences and the modules.

#### Recorded Local Verification of the Integrated Source Tree (M3 Ultra, December 14, 2026)

| Verification stage | Result |
|---|---|
| Clean Lean build (`lake build GRH`, empty build directory) | Passed (10,386 jobs; 16,915 s wall time, measured while other jobs ran on the machine) |
| RH and Dirichlet GRH theorem statement checks | Passed; statements identical to v1.1.0 |
| Foundational axiom audit | Passed — standard three axioms only |
| Transitive dependency audit | 229,785 declarations (v1.1.0: 222,565); none of the v1.1.0 closure removed |
| Native kernel replay (leanchecker), three endpoint modules | Passed |
| Native kernel replay (leanchecker), all 89 Fontaine–Laffaille modules and the two modules using them | Passed |
| Independent kernel replay (con-ron --verified) | Passed — 226,313 declarations accepted from a 5,086,968,352-byte export |
| Complete verification pipeline (`bash ./verify.sh`) | Passed (exit code 0) |

Export SHA-256 of the integrated source tree:

```text
ca3842a5976bf929b6464f03b443b0d878d7e50cf24f9a4362de8c1c657367d1
```

#### Recorded External Verification of the Integrated Source Tree (December 21, 2026)

[Run `50703607467`](https://github.com/nllerpark/riemann-hypothesis-grh/actions/runs/50703607467), attempt 1, ran `.github/workflows/verify.yml` in full mode at commit `1ce27bc64eb177ef521241496175bc6197e80db8` (`ci/reproduction-fl-v2`). All full-mode jobs passed, with 1,339 project modules built from frozen source on GitHub-hosted Ubuntu 24.04 x86_64 runners and official precompiled Mathlib cache at the pinned revision. The two theorem statements, three-axiom closure of 229,785 constants, dependency graph hash, three sequential endpoint `leanchecker` replays, and two-root export were verified. `con-ron --verified` accepted 226,313 declarations from the same 5,086,968,352-byte export with the SHA-256 above. The final certification recorded `status: pass` and `mode: full-reproduction`.

This run used only same-run, same-attempt project build artifacts. The v1.1.0 runs above and the December 14 local measurements remain historical records of their respective executions. The additional all-Fontaine–Laffaille-module replay is recorded locally. External machine reproduction does not establish scholarly acceptance. [External evidence](verification/external/50703607467/) · [Verification guide](docs/VERIFICATION.md) · [Release manifest](RELEASE_MANIFEST.md)

#### Why did I undertake this seemingly expensive experiment?

The Fontaine–Laffaille directory is large: 105,878 lines of code. By the classification in the companion essay, 84.3% of that code formalizes classical theory that the library did not contain, and 9.5% is the argument specific to the manuscript's paragraph. The remaining 6.2% consists of bridges to the existing library, and tests. The essay states the classification's uncertainties and how the shares move under alternative assignments. When the formalization was first released, the Kummer-chart machinery (22 modules and 10,361 lines of code, counted by the same rule) already existed, because the four other cases need it. Using it for the case $p\nmid MJ$ as well therefore cost almost nothing. That was a decision about the cost of checking, not about which argument is the better mathematics.

The [companion essay](docs/Human_Readable_Mathematical_Proof.md) ([PDF](docs/Human_Readable_Mathematical_Proof.pdf)) is the author's reflection on that decision. It explains why the Fontaine–Laffaille route was the natural one to describe in the manuscript, and what formalizing it cost and produced. It also argues that relying on Alpöge's theta-chain structure and on classical theory, with exact attribution, is sound mathematical practice, and that lines of code are no measure of originality.

### Scope of Verification

The two principal Lean theorem statements have passed the recorded formal verification procedures:

- The Riemann Hypothesis (`OrbitalMasses.riemannHypothesis : RiemannHypothesis`).
- The Generalized Riemann Hypothesis for Dirichlet $L$-functions (`OrbitalMasses.generalizedRiemannHypothesis : DirichletLZerosOnLine`).

Both theorem roots have passed native and independent kernel verification without `sorryAx` or additional foundational axioms.

The 184-page manuscript presents the human-readable mathematical arguments and documents their intended correspondence with the formal library.

Supplementary arithmetic and sampling results extending beyond the two-root verification target are distinguished from the principal theorem closure.

Three aspects of the work should be distinguished:

1. Mathematical argument: The human-readable derivations, structural constructions, quantitative estimates, and concluding arguments presented in the manuscript.
2. Formal verification: The recorded statement checks, dependency audits, native kernel replay, and independent kernel replay of the exported Lean declarations.
3. Scholarly examination: Independent mathematical assessment of the manuscript, the interpretation of the formalized statements, their correspondence with the human-readable arguments, and the scope and originality of the structural contributions.

The formal verification results concern the exported Lean theorem statements and their audited dependencies.

The manuscript and its mathematical contributions are presented for independent scholarly examination. Computational verification is not represented as evidence of institutional endorsement or completed peer review.

---

## Reproducibility & Adversarial Verification

The verification methodology treats proposed mathematical arguments as objects of adversarial examination rather than presumptively correct outputs, with systematic attention to:

- Quantifier order, uniformity, and parameter dependence of constants.
- Exceptional primes, ramified cases, and simultaneous rather than individual specialization.
- Integrality, valuation losses, positivity, and nonvanishing assumptions.
- Dependency circularity, imported theorem applicability, explicit quantitative constants, and statement-level correspondence between the manuscript and the Lean formalization.
- Distinctions between newly developed structural arguments, inherited mathematical results, and reused formalization infrastructure.
- Explicit identification of open auxiliary problems and mathematical claims lying outside the verified theorem closure.

The intended standard is reproducibility of the mathematical argument, not reproducibility of the conversations through which it was developed.

Mathematical criticism, identification of gaps, examination of quantitative estimates, and independent reproduction of the recorded verification procedures are welcome.

---

## Citation & Structural Preprints

Machine-readable citation metadata is provided in [`CITATION.cff`](CITATION.cff).

### Principal Manuscript

- Park Junhu, *Orbital Masses, Integral Determinants and Nonvanishing of Dirichlet $L$-Functions*, manuscript, 175 pp., December 7, 2026, revised December 8, 2026 (`manuscript/main.pdf`, All Rights Reserved), `https://doi.org/10.5281/zenodo.24883549`.

The Zenodo record (175 pp.) is unchanged. The manuscript PDF in this repository (184 pp.) updates the title-page date and revises § 23 to reflect the direct Fontaine–Laffaille formalization and the contents of this distribution. It also writes out derivations that several proofs had left implicit, adds two lemmas with proofs (the vacuum constant, Lemma 3.3, and the properties of the cohomology realization used in § 15, Lemma 15.12; some structural steps of the latter are only indicated, and the Lean library proves them), changes no earlier statement or numbering, replaces some repeated passages by cross-references, makes some citations more precise, and completes the bibliography (the year of Fischer, 1908, and an entry for Koizumi).

### Related Structural Preprints (Unpublished Preprints on Zenodo)

- Park Junhu, *FINER: Filtered Infinitesimal Nets for Energetic Recovery: A Standard-Analytic Theory of Conditional Variational Limits*, Zenodo preprint, November 26, 2026, `https://doi.org/10.5281/zenodo.24563133`.
- Park Junhu, *SPADES: Selective Structural Preservation via Conditional Decomposition and Minimal Response Spaces*, Zenodo preprint, November 28, 2026, `https://doi.org/10.5281/zenodo.24625680`.
- Park Junhu, *Unified Analytical and Integral Hodge–Obstruction Decomposition*, Zenodo preprint, December 3, 2026, `https://doi.org/10.5281/zenodo.24770814`.

### Companion Essay

- Park Junhu, [What Do We Mean by a Human-Readable Mathematical Proof? Explainability, Mathematical Understanding, and the Value of Reusable Formal Mathematics](docs/Human_Readable_Mathematical_Proof.md), essay, December 13, 2026, revised December 14, 2026 ([PDF](docs/Human_Readable_Mathematical_Proof.pdf)).

### Selected Historical Literature & References

- A. Weil, *Sur la formule de Siegel dans la théorie des groupes classiques*, Acta Math. **113** (1965), 1–87.
- S. A. Stepanov (1969) and E. Bombieri (1973–1974), elementary polynomial-method proofs of the Riemann hypothesis for curves over finite fields; E. Bombieri and J. Vaaler, *On Siegel’s lemma*, Invent. Math. **73** (1983), 11–32.
- W. Kohnen and D. Zagier, *Values of $L$-series of modular forms at the center of the critical strip*, Invent. Math. **64** (1981), 175–198.
- S. S. Kudla, *Seesaw dual reductive pairs*, in *Automorphic Forms of Several Variables*, Progr. Math. 46, Birkhäuser, 1984, 244–268.
- D. Goldfeld and J. Hoffstein, *Eisenstein series of $1/2$-integral weight and the mean value of real Dirichlet $L$-series*, Invent. Math. **80** (1985), 185–208.
- S. Katok and P. Sarnak, *Heegner points, cycles and Maass forms*, Israel J. Math. **84** (1993), 193–227.
- D. R. Heath-Brown, *A mean value estimate for real character sums*, Acta Arith. **72** (1995), 235–275.
- J. B. Conrey and H. Iwaniec, *The cubic moment of central values of automorphic $L$-functions*, Ann. of Math. **151** (2000), 1175–1216.
- A. Ichino, *Pullbacks of Saito–Kurokawa lifts*, Invent. Math. **162** (2005), 551–647.
- V. Blomer, R. Khan, and M. Young, *Distribution of mass of holomorphic cusp forms*, Duke Math. J. **162** (2013), 2609–2644.
- S.-C. Liu and M. P. Young, *Growth and nonvanishing of restricted Siegel modular forms arising as Saito–Kurokawa lifts*, Amer. J. Math. **136** (2014), 165–201.
- V. Blomer, *On the size of Ikeda lifts*, Manuscripta Math. **148** (2015), 341–349.
- W. Duke, Ö. Imamoğlu, and Á. Tóth, *Geometric invariants for real quadratic fields*, Ann. of Math. **184** (2016), 949–990.
- V. Blomer, *Spectral summation formula for $\mathrm{GSp}(4)$ and moments of spinor $L$-functions*, J. Eur. Math. Soc. **21** (2019), 1751–1774.
- V. Blomer and A. Corbett, *A symplectic restriction problem*, Math. Ann. **382** (2022), 1323–1424, DOI: `10.1007/s00208-021-02268-6`.

### Licensing & Upstream Attribution

- **Formalization code:** The [LICENSE](LICENSE), [NOTICE](NOTICE), [readable-edition notice](licenses/READABLE-NOTICE.txt), and [file provenance manifest](FILE_PROVENANCE_MANIFEST.tsv) record the applicable notices. The readable edition carries an Apache-2.0 notice. Permission to redistribute all pre-existing shared source has yet to be established. Public redistribution of material requiring additional permission awaits that review. See [scope and outstanding permissions](RIGHTS.md).
- **Manuscript (`manuscript/`):** Copyright (c) 2026 Park Junhu, All Rights Reserved.

The attribution records distinguish inherited mathematical results, reused formalization infrastructure, modified upstream modules, and newly developed structural components.

The present manuscript does not claim authorship of inherited mathematical results or pre-existing formalization code.

---

## Transparency & Responsibility

Artificial intelligence tools and large language models assisted the author in exploring and developing mathematical arguments, examining proposed reductions, auditing quantitative estimates, reviewing existing mathematical results, conducting adversarial proof checks, implementing the companion Lean 4 formalization, and preparing the manuscript.

Their use formed part of a human-directed research and verification workflow. Mathematical proposals were subject to examination, revision, rejection, and, where applicable, formal verification.

Park Junhu is the sole author of the present manuscript and retains full responsibility for its mathematical content, proof architecture, attribution, formal statements, conclusions, and integrity.

The manuscript presents its conclusions for independent mathematical scrutiny. Neither the use of artificial intelligence nor successful formal compilation is offered as a substitute for such scrutiny.

The use of the term mathematical argument throughout this README reflects a distinction between presenting a mathematical result for examination and asserting that its scholarly assessment has been completed. It does not alter the underlying manuscript, the formal theorem statements, or the recorded kernel verification results.

---

The letter may now be forwarded.  
The Yang–Mills mass gap, however, remains on the author’s desk.
