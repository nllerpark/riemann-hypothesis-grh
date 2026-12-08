-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.IntegralGeometry.StructuralFiniteOrders
import OrbitalMasses.Determinants.StructuralHookUniform

/-! Exact cancellation of the concrete finite group orders and the uniform
aligned central-energy scalar bound. Identification with an induced-character
endomorphism norm still requires the separate finite M1 theorem. -/
noncomputable section
namespace A32.StructuralCounting
open A32.StructuralHook

def mirabolicOrder (q : ℝ) (n : ℕ) : ℝ := q^(n*n+n)*pochhammer q⁻¹ n

def alignedGroupRatio (q : ℝ) (h k : ℕ) : ℝ :=
  (q^(h*(2*k+2*h+1)))^2 * mirabolicOrder q k / mirabolicOrder q (k+2*h)

theorem alignedGroupRatio_eq (q : ℝ) (hq : q ≠ 0) (h k : ℕ) :
    alignedGroupRatio q h k = pochhammer q⁻¹ k / pochhammer q⁻¹ (k+2*h) := by
  have he : (q^(h*(2*k+2*h+1)))^2*q^(k*k+k) =
      q^((k+2*h)*(k+2*h)+(k+2*h)) := by
    rw [← pow_mul,← pow_add]
    congr 1
    ring
  unfold alignedGroupRatio mirabolicOrder
  rw [← mul_assoc,he]
  exact mul_div_mul_left _ _ (pow_ne_zero _ hq)

/-- The complete uniform scalar budget needed after the M1 norm identity. -/
theorem mirabolic_ratio_error {t : ℝ} (ht : 0 ≤ t) (ht2 : t ≤ 1/2)
    {k : ℕ} (hk : 1 ≤ k) (L : ℕ) :
    pochhammer t k / pochhammer t (k+L) - 1 ≤ 4*t^(k+1) := by
  have ht1 : t < 1 := by linarith
  have hA := pochhammer_pos ht ht1 k
  have hB := pochhammer_pos ht ht1 (k+L)
  have hd : 0 < 1-t := sub_pos.mpr ht1
  have hp : 0 ≤ t^(k+1) := pow_nonneg ht _
  have hg : 0 ≤ t^(k+L+1)/(1-t) := div_nonneg (pow_nonneg ht _) hd.le
  have hδ : 0 ≤ t^(k+1)/(1-t) := div_nonneg hp hd.le
  have hδ2 : t^(k+1)/(1-t) ≤ 2*t^(k+1) := by
    apply (div_le_iff₀ hd).2
    nlinarith
  have hl := pochhammer_tail_lower ht ht1 k L
  have hh := pochhammer_tail_half ht ht2 hk L
  have hmul := mul_le_mul_of_nonneg_right hh hδ
  have hmul2 := mul_le_mul_of_nonneg_left hδ2 (by positivity : 0 ≤ 2*pochhammer t (k+L))
  have hmain : pochhammer t k ≤ (1+4*t^(k+1))*pochhammer t (k+L) := by
    nlinarith
  have hr := (div_le_iff₀ hB).2 hmain
  linarith

theorem alignedGroupRatio_error (q : ℝ) (hq : 2 ≤ q) (h : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    alignedGroupRatio q h k - 1 ≤ 4*(q⁻¹)^(k+1) := by
  have hq0 : 0 < q := by linarith
  rw [alignedGroupRatio_eq q (ne_of_gt hq0)]
  apply mirabolic_ratio_error (inv_nonneg.mpr hq0.le) _ hk
  simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) hq

/-- This is a bound on a ratio of orders of CONCRETE finite groups. The separate
M1 representation theorem must identify the compact character norm with it. -/
theorem concrete_bessel_group_ratio_error (𝔰 : New.Shape) (K : Type*) [Field K] [Fintype K] :
    ((Nat.card (New.unitriangular (New.BesselIndex.level (ϱ := 𝔰.ϱ)
        (μ := 𝔰.MiddleIndex)) K) : ℝ)^2 *
      Nat.card (A32.StructuralAffine.vectorMirabolic (K := K) (Z := Fin 𝔰.k → K)) /
      Nat.card (A32.StructuralAffine.vectorMirabolic (K := K) (Z := Fin (𝔰.k+2*𝔰.ϱ) → K))) - 1 ≤
      4*(Fintype.card K : ℝ)⁻¹^(𝔰.k+1) := by
  rw [card_bessel_unitriangular,Nat.cast_pow,Nat.card_eq_fintype_card,
    real_mirabolic_order,real_mirabolic_order]
  change alignedGroupRatio (Fintype.card K : ℝ) 𝔰.ϱ 𝔰.k - 1 ≤ _
  apply alignedGroupRatio_error
  · exact_mod_cast Fintype.one_lt_card (α := K)
  · exact Fintype.card_pos_iff.mpr ⟨𝔰.k₀⟩

end A32.StructuralCounting
