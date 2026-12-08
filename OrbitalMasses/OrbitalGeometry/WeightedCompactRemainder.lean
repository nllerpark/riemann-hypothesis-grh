-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import New.Spanning.Unfolding.Moments

/-! The exact compact source model is cheap in the actual shallow incidence
budget. The remaining supplier is an explicitly weighted amplitude remainder. -/
noncomputable section
open scoped Classical
namespace New.Filling
open Matrix NumberField Fintype Finset Floors Module InnerProductSpace Real
attribute [local instance low] Fintype.ofFinite
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}

/-- Built-in parameter bounds alone make even a crude compact collision price
smaller than M/b^22. No compact-shell or second-moment remainder estimate enters. -/
theorem a32_compact_shallow_price [S.IsAdmissible] {l : ℕ} (hl : l ≤ 𝔰.ϱ) (j : Fin 2) :
    (S.levelPrime j : ℝ)^l * √((S.levelPrime j : ℝ)^𝔰.r) /
        S.levelPrime j * S.identitySecondMoment ≤ S.mainSecondMoment / S.b^22 := by
  let q : ℝ := S.levelPrime j
  have hq : 1 ≤ q := by
    change 1 ≤ (S.levelPrime j : ℝ)
    exact_mod_cast (S.levelPrime_prime_and_ne j).1.one_le
  have hb : 1 ≤ S.b := S.one_le_b
  have hI : 0 ≤ S.identitySecondMoment := identitySecondMoment_nonneg
  have he : l + 𝔰.r + 2 ≤ 𝔰.k * Core.numInfPlaces E := by
    have hk := S.thousand_mul_le_k
    have hf := S.k_le_f
    simp [Shape.r] at ⊢
    nlinarith
  have hc : q^l * √(q^𝔰.r) / q ≤ q^(l+𝔰.r) := by
    calc _ ≤ q^l * q^𝔰.r / q := by
          gcongr
          apply Real.sqrt_le_iff.mpr
          constructor
          · positivity
          · nlinarith [one_le_pow₀ hq (n := 𝔰.r)]
         _ ≤ q^l*q^𝔰.r := div_le_self (by positivity) hq
         _ = _ := (pow_add ..).symm
  have hpow : q^(l+𝔰.r) ≤ S.b^(11*(l+𝔰.r)) := by
    calc _ ≤ (S.b^11)^(l+𝔰.r) := pow_le_pow_left₀ (by positivity) (S.levelPrime_le j) _
         _ = _ := (pow_mul ..).symm
  apply (le_div_iff₀ (by positivity : 0 < S.b^22)).2
  calc
    _ ≤ (q^(l+𝔰.r)*S.identitySecondMoment)*S.b^22 := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hI) (by positivity)
    _ ≤ (S.b^(11*(l+𝔰.r))*S.identitySecondMoment)*S.b^22 := by gcongr
    _ = S.b^(11*(l+𝔰.r+2))*S.identitySecondMoment := by rw [pow_mul,pow_add]; ring
    _ ≤ S.b^(11*(𝔰.k*Core.numInfPlaces E))*S.identitySecondMoment := by
      gcongr
    _ ≤ S.mainSecondMoment := IsAdmissible.mul_identitySecondMoment_le

variable [S.IsAdmissible] [HasPrimitiveRoot5040 E]

/-- The compact model's exact squared norm, with zero extension off R. -/
theorem a32_besselTranslate_norm_sq (g : S.ResidueGL) :
    hilbertSchmidtNorm (S.besselTranslate g)^2 =
      if g ∈ S.reducedImage besselS then S.sourceDim else 0 := by
  split_ifs with hg
  · have hn := S.hilbertSchmidtNorm_besselTranslate_comp hg
      (1 : End ℂ (EuclideanSpace ℂ (S.Classes × S.BesselCoord)))
    change hilbertSchmidtNorm (S.besselTranslate g) =
      hilbertSchmidtNorm (1 : End ℂ (EuclideanSpace ℂ (S.Classes × S.BesselCoord))) at hn
    exact (congrArg (fun x : ℝ ↦ x^2) hn).trans
      S.hilbertSchmidtNorm_one_sq_eq_sourceDim
  · simp [besselTranslate_eq_zero hg,hilbertSchmidtNorm]

/-- Every restriction of the compact model costs at most the identity mass. -/
theorem a32_compact_restricted_sum_le (F : Finset S.ResidueGL) :
    ∑ g ∈ F, hilbertSchmidtNorm (S.besselTranslate g)^2 ≤ S.identitySecondMoment := by
  calc
    _ ≤ ∑ g : S.ResidueGL, hilbertSchmidtNorm (S.besselTranslate g)^2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)
    _ = S.identitySecondMoment := by
      simp [a32_besselTranslate_norm_sq,identitySecondMoment,
        ← Finset.sum_filter,← Fintype.card_subtype,Nat.card_eq_fintype_card,mul_comm]

omit [S.IsAdmissible] [HasPrimitiveRoot5040 E] in
/-- Pointwise Young splitting in the actual Hilbert--Schmidt geometry. The
rightmost term is the precise noncompact amplitude remainder, not an estimate
silently borrowed from the old second-moment supplier. -/
theorem a32_amplitude_model_remainder (P : End ℂ (EuclideanSpace ℂ (S.Classes × S.BesselCoord)))
    (g : S.ResidueGL) :
    hilbertSchmidtNorm P^2 ≤ 2*hilbertSchmidtNorm (S.besselTranslate g)^2 +
      2*hilbertSchmidtNorm (P-S.besselTranslate g)^2 := by
  have hn : hilbertSchmidtNorm P ≤ hilbertSchmidtNorm (S.besselTranslate g) +
      hilbertSchmidtNorm (P-S.besselTranslate g) := by
    simpa [hilbertSchmidtNorm,map_sub,norm_sub_rev] using
      norm_le_norm_add_norm_sub (hilbertSchmidtVector (S.besselTranslate g)) (hilbertSchmidtVector P)
  have hnon := hilbertSchmidtNorm_nonneg P
  have hb := hilbertSchmidtNorm_nonneg (S.besselTranslate g)
  have hd := hilbertSchmidtNorm_nonneg (P-S.besselTranslate g)
  nlinarith [sq_nonneg (hilbertSchmidtNorm (S.besselTranslate g)-
    hilbertSchmidtNorm (P-S.besselTranslate g))]

end New.Filling
