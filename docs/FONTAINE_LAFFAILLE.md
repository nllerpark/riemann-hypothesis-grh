# The Fontaine–Laffaille case of the local estimate

The manuscript proves one case of its local estimate by Fontaine–Laffaille theory (it also proves that case through the Kummer chart). In the first release of the Lean library that case was proved by a different argument, through the Kummer chart, and the manuscript said so. In the current source tree the Lean proof of that case is the Fontaine–Laffaille argument. This document states exactly which case that is, which Lean theorems carry it, where the Lean argument is not a transcription of the manuscript's sentences, and which parts of the local estimate still go through the Kummer chart.

Neither public statement changes: `RiemannHypothesis` is Mathlib's definition and `DirichletLZerosOnLine` is the definition in [`src/Statements.lean`](../src/Statements.lean), as before.

## 1. The local estimate and its cases in the manuscript

The estimate is Lemma 15.10 of the [manuscript](../manuscript/main.pdf) ("Local defects in the denominator of a row", source [`local_defect_price.tex`](../manuscript/sections/local_defect_price.tex)). Its proof is in the same file, and the derivation of its local cases is the source file [`galois_local_derivation.tex`](../manuscript/sections/galois_local_derivation.tex). Write $M=p_0p_1$ for the product of the two level primes,

$$J=(2b)!\Bigl(\prod_{\max(0,\,b-30H^3)<n\le b+30H^3} n\Bigr)^{H^3},\qquad \lambda=v_p(J).$$

Every factor of $J$ is at most $2b$, so for a prime $p\nmid M$ (indeed for every prime) one has $p\nmid J$ exactly when $p>2b$.

| Primes | Method in the manuscript | Conclusion |
|---|---|---|
| $p\nmid MJ$, that is $p\nmid M$ and $p>2b$ | **Fontaine–Laffaille** (the paragraph on p. 95, label `local:fl-zero`); also the Kummer chart ("Integral cup products and the vanishing case", pp. 97–99, and the range $p>Q$, $\lambda<H^3$ in the proof of the lemma) | the defect is zero |
| $p>Q$, $1\le\lambda<H^3$ | Kummer chart with pole allowance $a_*=2(\lambda+1)$ | zero if $\lambda<\lfloor H/5\rfloor$ or the dual jumps are nonpositive; a positive bound otherwise |
| $p>Q$, $\lambda\ge H^3$ | Kummer chart, unramified, with cuts | a positive bound |
| $p\nmid M$, $p\le Q$ | Kummer chart, cuts and sparse thick letters | a positive bound |
| $p\mid M$ | tame Kummer chart | a positive bound |

The words "Fontaine–Laffaille" occur in the derivation only in the paragraph of the first row; the proof of the lemma refers once to that paragraph (p. 93). That paragraph proves that every tested cup product vanishes when $p\nmid MJ$, and it says of itself that it avoids the period-frame estimate at these primes; the text proves the same vanishing a second time with that estimate (pp. 98–99). The other four rows are Kummer-chart arguments in the manuscript itself. Fontaine–Laffaille theory, in the form the manuscript uses, needs an absolutely unramified base and Hodge–Tate weights in an interval of length at most $p-2$; the paragraph derives the weight bound from $p>2b$. In the other rows the manuscript does not apply it: there $p\le 2b$, or (for $p\mid M$) the classes are of tame type at a level prime rather than crystalline.

## 2. What the Lean proof does at this case

The endpoint is the theorem [`New.Congruences.FontaineLaffaille.KummerChart.dualDefect_eq_zero_of_two_mul_lt`](../src/New/Congruences/FontaineLaffaille/ChartZeroAllowance.lean):

```lean
theorem KummerChart.dualDefect_eq_zero_of_two_mul_lt
    {ℓ : ℕ} [ThePrime ℓ] [Γ : GroupOverGp ℓ] [TopologicalSpace Γ]
    {O : CoeffRing ℓ} {L : GalLattice O Γ}
    {Q m h μ G b δ η W : ℕ}
    {U U' : (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → Finset ℤ}
    (h_sizes : ShadowCrystallineSizes Q m h G b δ η W)
    {k : KummerChart Γ} (h_un : k.IsUnramified) (h_seven : 7 ≤ ℓ)
    (h_index : k.f = Γ.overGp.toGp.range.index) (ζ : k.LetterRoot O)
    (h_open : Topology.IsOpenEmbedding Γ.overGp.toGp) (hL : InClass ⊤ ⊥ U' L)
    {T : k.Letter → Prop} [hT : DecidablePred T] {s : k.Letter → ℤˣ}
    (hU : ∀ i : k.Letter,
      FitsWindows η (-s i) (if T i then b + δ else G + δ) W (k.letterJumps ζ U i))
    (hU' : ∀ i : k.Letter,
      FitsWindows η (s i) (if T i then b + δ else G + δ) W (k.letterJumps ζ U' i))
    (h_jumps : ShadowHasFewLowJumps L h μ η U U' ∨
      ∀ g : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ], U' g ⊆ Finset.Icc (-η : ℤ) 0)
    (h_loss : 2 * b < ℓ) :
    dualDefect (InClass ⊤ ⊥ U) L = 0
```

Its hypotheses are those the local lemma already had at an unramified crystalline place, together with `2 * b < ℓ`. The structures `ShadowCrystallineSizes` and `ShadowHasFewLowJumps` are field-for-field copies of `New.Selmer.CrystallineSizes` and `New.Selmer.HasFewLowJumps`, the size and low-jump hypotheses of the local lemma. They are restated in the Fontaine–Laffaille directory because the originals are defined in the module of the local lemma, which imports the endpoint; the call site converts one into the other field by field.

It is used in one place, at the start of the proof of [`New.Selmer.normLength_dualDefect_le_of_noMultipleNear`](../src/New/Congruences/LocalLoss/CrystallineCocycles.lean):

```lean
  by_cases h_small : 2 * b < ℓ
  · have h_vanish : dualDefect (InClass ⊤ ⊥ U) L = 0 :=
      New.Congruences.FontaineLaffaille.KummerChart.dualDefect_eq_zero_of_two_mul_lt
        ⟨h_sizes.bound_pos, h_sizes.sq_le, h_sizes.cube_le, h_sizes.mul_cube_le, h_sizes.log_lt,
          h_sizes.shift_lt, h_sizes.low_le⟩
        h_un h_seven h_index ζ h_open hL hU hU'
        (h_jumps.imp_left fun h_low ↦ ⟨h_low.two_mul_le, h_low.sum_jump_le⟩) h_small
    simp [h_vanish]
```

When `2 * b < ℓ` fails, the proof of that lemma continues as before, through the chart theorem `New.Lift.KummerChart.dualDefect_eq_zero_and_dualDefect_le`. This is the only change to a previously released proof. Both public theorems depend on the lemma through the chain

`New.Selmer.ribet_columns` → `eventually_exists_inClass_sum_dualDefect_le` → `summand_defect_le_at_place` → `normLength_dualDefect_le_of_isSummandClass` → `normLength_dualDefect_le_of_crystallineSizes` → `normLength_dualDefect_le_of_noMultipleNear`,

in which each theorem uses the next.

The Lean criterion `2 * b < ℓ` is the manuscript's condition $p\nmid J$ for $p\nmid M$. In Lean the loss is `crystallineLoss h b ℓ`, the $\ell$-adic valuation of $J$.

### The steps of the manuscript's paragraph and their Lean counterparts

| Step in the manuscript | Lean |
|---|---|
| $p>2b$ and $K_v$ absolutely unramified | hypotheses `k.IsUnramified`, `k.f = [G_ℓ : Γ]`; `KummerChart.mem_range_toGp_of_fixes_flatFq` |
| enlarge $O$ to contain the embeddings of $K_v$; read the letter from the roots of unity of order $p^{f_v}-1$ | `exists_coeffRing_ge_and_wittFq_algHom`, `exists_wittFqEmbAt_eq`, `dualDefect_eq_zero_of_letterWindows` |
| the lattices of the class and their Tate duals are crystalline | `extLatticeY`, `extLatticeXDual`, `tateDualStability_unramified` |
| the weight spread is at most $p-2$ | `shadow_weight_spread_le_sub_two` |
| a crystalline character with prescribed labelled weights | `exists_prescribed_weight_crystalline_char_wittFq` |
| the functor is exact | `TcrisHom.map_surjective_unram_level` |
| the functor is fully faithful, also modulo $p^n$ | `TcrisHom.unram_full_faithful_and_ext1Injective_level_finite` |
| its image is closed under subquotients | `TcrisHom.subquotient_closure_level_finite` |
| its image contains every stable lattice of a crystalline representation in the range | `exists_unramFL_realization_of_isCrystalline` |
| morphisms are strict; a faithful exact functor reflects exactness | `FLModule.Hom.isStrict_wittMod`, `TcrisHom.reflects_strictShortExact_unram_level` |
| the graded pieces are projective over $\mathcal{O}_{K_v}\otimes O/p^n$ | `LiftedUnramFLModule.gr_projective` |
| pull back along the coefficient action; filtered splitting; the Yoneda product is zero and equals the cup product | `liftCoeffActionToUnramFL`, `buildStrictShortExactUnram`, `isCupCoboundary_of_unramFLComparisonData_and_twist` |
| compose with a retraction of $O\subseteq O'$ | `CoeffRing.exists_retraction_of_le` |
| zero defect for every tested summand and every $n$ | `dualDefect_eq_zero_of_letterRoot`, `dualDefect_eq_zero_of_letterWindows`, `KummerChart.dualDefect_eq_zero_of_two_mul_lt` |

All names are in the namespace `New.Congruences.FontaineLaffaille`; a few are private to their module. The two data structures that earlier versions of the endpoint took as hypotheses are inhabited without further assumptions: `nonempty_unramFLPrescribedLatticeData` and `nonempty_unramFLIntegralComparisonData`.

## 3. Where the Lean argument is not the manuscript's sentence

A reader comparing the two should know the following.

1. **The essential image is proved, not quoted.** The manuscript takes from Fontaine–Laffaille theory that every Galois-stable lattice in a crystalline representation with weights in the range is in the image of the functor. Lean proves it (`exists_unramFL_realization_of_isCrystalline`): a strongly divisible lattice exists and realizes an initial lattice $L_0$ of full rank; after rescaling, $p^nL_0\subseteq T\subseteq L_0$; the image of $T$ in $L_0/p^n$ is cut out by a strict submodule, by the strict-image theorem at level $n$; its preimage is a Fontaine–Laffaille module with saturated filtration whose realization is $T$. The realization used is the contravariant $\mathrm{Hom}(M,A_{\mathrm{cris}})$, so the module is built from the dual representation.

2. **Projectivity of the graded pieces is proved at finite level.** The manuscript decomposes $\mathcal{O}_{K_v}\otimes O$ as a product of copies of $O$ and uses that a saturated integral filtration has free graded pieces. The Lean statement quantifies over an arbitrary lift of the coefficient action at level $m$, which comes with no integral $O'$-action, so that argument does not apply to it directly. The Lean proof works at level $m$: for $aa'=p^m$ in $O'$, the kernel of $a'$ on $T/p^m$ is $a(T/p^m)$ because $T$ is free over the domain $O'$; multiplication by a coefficient is a morphism of Fontaine–Laffaille modules, the realization is exact and faithful, and morphisms are strict, so the same holds on each graded piece; since divisibility is total in $O'$ this gives flatness, hence projectivity, over $O'/p^m$; averaging over the Teichmüller lifts of $k^\times$, a group of order prime to $p$, gives projectivity over $W_m(k)\otimes O'/p^m$.

3. **The character with prescribed labelled weights is constructed.** The manuscript cites Gee–Herzig–Savitt. Lean constructs the character from a Lubin–Tate formal group and its Coleman period.

4. **Hypotheses.** The residue field is $\mathbb{F}_{\ell^f}$, realized inside the tilt. The call site supplies $\ell\ge 7$; the comparison itself needs $p\ge 5$.

## 4. What still goes through the Kummer chart

The integration does not remove the Kummer chart from the formal proof, and no such claim is made.

* The four other rows of the table in §1 are Kummer-chart arguments in the manuscript, and the Lean proof follows them as before. Nothing in those branches was changed.
* In three of those rows the manuscript's conclusion is a positive bound, not vanishing, and the Fontaine–Laffaille paragraph is not applied there. A chart-free treatment of those rows would be mathematics that the manuscript does not contain.
* The Fontaine–Laffaille endpoint is stated at the hypotheses of the local lemma, and those hypotheses mention a chart `k : KummerChart Γ` and its jump sets `k.letterJumps`. The chart enters the Fontaine–Laffaille proof only through these definitions and through two facts that identify the image of $\Gamma$ with the stabilizer of the residue field. No estimate on the chart is used there.
* Consequently the five modules that carry the chart estimates and their existence theorem remain in the dependency closure of both public theorems, with the same numbers of constants reached as in v1.1.0:

| Module | Constants reached by the public theorems |
|---|---:|
| `Lib.PadicHodge.Crystalline.FixedRatios` | 32 |
| `Lib.PadicHodge.Crystalline.Regularity` | 42 |
| `Lib.PadicHodge.Kisin.KummerChartExistence` | 80 |
| `New.Congruences.Lifting.CupOrthogonalityBounds` | 74 |
| `New.Congruences.Lifting.CupProductBound` | 157 |

## 5. Size and verification of the addition

| Quantity | Value |
|---|---:|
| Lean source files in `src/New/Congruences/FontaineLaffaille/` | 89 |
| Physical lines in those files | 119,805 |
| Lines of code in those files (lines with text outside comments) | 105,878 |
| Constants of those modules reached by the public theorems | 7,059 |
| Modules among them contributing at least one such constant | 87 |
| Constants in the closure of the public theorems, current source tree / v1.1.0 | 229,785 / 222,565 |
| Constants of the previous closure no longer reached | 0 |
| Axioms of the endpoint theorem | `propext`, `Classical.choice`, `Quot.sound` |

Line counts are physical lines, including comments and blank lines; they measure how much supporting theory had to be written, not mathematical novelty. Every file of the directory is in the import closure of `GRH`, is compiled by `lake build GRH`, and is covered by the provenance and checksum manifests. The constants reached by the public theorems are replayed by the independent kernel together with the rest of the closure; all declarations of the directory, reached or not, were additionally replayed by `leanchecker`. See [VERIFICATION.md](VERIFICATION.md).

## 6. Guide to the modules

All modules are in [`src/New/Congruences/FontaineLaffaille/`](../src/New/Congruences/FontaineLaffaille/). Some file names carry the prefixes `O1`–`O6`; these are working labels from the development, in which the proof of the endpoint was organized in six parts (`O1` extensions and full faithfulness, `O2` irreducibility of cyclic simple objects, `O3` integral realization, `O4` the crystalline comparison, `O5` fixed ratios over an unramified base, `O6` the passage from the comparison to cup products). They have no mathematical meaning. The same holds for the module names `SemanticRepairs` and `ShadowReplacementTest` and for declaration names containing `unconditional` or `regression`: `SemanticRepairs` and `ShadowReplacementTest` contain definitions and theorems used by the endpoint, among them the copies of the hypotheses of the local lemma mentioned in §2, and a name such as `…_unconditional` does not mean that the theorem has no hypotheses; its hypotheses are those of its Lean statement. The comments of these files were revised for publication: development notes, progress claims and emphatic phrases were replaced by descriptions of what each module and theorem states, and the hypotheses and case restrictions stated in the comments were kept. Only comments were changed; every line of code is as it was before the revision. What is verified is each theorem as stated in Lean, and the hypotheses of the endpoint are those displayed in §2.

**The period ring $A_{\mathrm{cris}}$ and its divided Frobenius.** `Acris`, `AcrisDivFrob`, `AcrisFundamentalSeq`, `AcrisHigherFundSeq`, `AcrisSaturation`.

**Fontaine–Laffaille modules, strictness and the functor $T^*_{\mathrm{cris}}$.** `FilteredModules`, `StrictnessFL`, `StrictnessPn`, `StrictnessAndSplitting`, `TorsionRealization`, `TcrisExactness`, `TruncationLevelChange`, `GradedPieceExactness`, `FLPullback`, `ThreeStepExtension`.

**Full faithfulness, $\mathrm{Ext}^1$ and closure under subquotients.** `FLFullFaithfulness`, `FLFullFaithfulnessGeneral`, `GeneralUnramifiedFullFaithfulness`, `Ext1AndSubquotientClosure`, `SimpleObjectClassification`, `O1GeneralExt1`, `O1MixedWeightExt1`, `O1UnconditionalExt1`, `O2CyclicSimpleIrreducibility`, `PrimitiveCyclicFinite`, `FiniteSplittingExtension`, `FiniteStrictImage`, `FiniteLevelOneCupVanishing`, `CyclicCartierDual`, `CyclicCyclicExt`, `CyclicCyclicFinite`, `CyclicEigenSystem`, `CyclicExtensionSplitting`, `CyclicRankOneExt`, `CyclicResidueTrace`, `CyclicTameExt`, `CyclicTameObstruction`, `CyclicTamePeriods`, `CyclicTiltRatio`, `HigherTruncationExactness`, `HigherTruncationFullFaithfulness`, `HigherTruncationStrictImage`.

**Coefficients over an unramified base.** `UnramifiedFLComparison`, `CoefficientProjectivity`, `GradedProjectivity`, `WittCoefficientLabels`, `UnramifiedCarrierBridge`, `CoefficientDescentAndPairing`, `ComparisonDataReduction`.

**Existence of lattices and the essential image.** `FontaineWeakAdmissibility`, `LaffailleExistence`, `LaffailleBoundedness`, `StronglyDivisibleLattice`, `InitialIntegralRealization`, `IntegralFLRealization`, `PrescribedLatticeRealization`, `CrystallineEssentialImage`, `O3FiniteLevelRealization`, `O3UnramifiedRealization`, `HodgeFiltrationFromJumps`, `PrescribedLatticeFromCrystalline`, `PulledBackLattice`, `PrescribedLatticeLevelOne`, `PrescribedLatticeLevel`.

**The crystalline comparison over an unramified base.** `O4CrystallineComparison`, `O4UnramifiedComparison`, `O5ChartFreeFixedRatios`, `O5ChartFreeClosure`, `ChartFreeDescent`, `ChartFreeDual`, `ChartFreeRatio`, `ChartRatio`, `ResidueStabilizerIndex`.

**Lubin–Tate characters with prescribed weights.** `LubinTate`, `LubinTateFormalGroup`, `LubinTateCharacter`, `LubinTateColemanPeriod`.

**Cup products and the endpoint.** `CrystallineCocycleDescent`, `CrystallineCupBridge`, `ExplicitCochainVerification`, `YonedaVanishing`, `O6CrystallineBridge`, `O6GeneralCoeffCupVanishing`, `O6UnconditionalAssembly`, `SemanticRepairs`, `ShadowReplacementTest`, `ZeroAllowanceEndpoint`, `ChartZeroAllowance`, `LocalLossImport`.

`LocalLossImport` is the module the local lemma imports. Besides the endpoint it marks one cardinality lemma for the residue field as a simplification rule, so that the proofs downstream of the local lemma see the same normal form as before the import.

## 7. References

* J.-M. Fontaine and G. Laffaille, *Construction de représentations $p$-adiques*, Ann. Sci. École Norm. Sup. (4) **15** (1982), 547–608.
* G. Laffaille, *Groupes $p$-divisibles et modules filtrés: le cas peu ramifié*, Bull. Soc. Math. France **108** (1980), 187–206.
* T. Gee, F. Herzig and D. Savitt, *General Serre weight conjectures*, J. Eur. Math. Soc. **20** (2018), 2859–2949.

The manuscript's own bibliography is [`references.bib`](../manuscript/references.bib).
