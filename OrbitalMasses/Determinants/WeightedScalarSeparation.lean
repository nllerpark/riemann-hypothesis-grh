-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import Lib.Shimura.HeckeTower.HeckeData
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

/-! A single residue place separates integral CM norm-one scalars if its
characteristic exceeds the absolute degree plus one. This uses the geometric
sum and cyclotomic degree, not the weaker exponential norm-defect bound. -/
noncomputable section
open scoped BigOperators
open NumberField Finset Module
namespace A32.WeightedScalarSeparation

/-- In an integral domain, a nonidentity finite-order element reducing to one
forces the residue characteristic to divide its order. -/
theorem char_dvd_order_of_reduce_one {R F : Type*} [CommRing R] [IsDomain R]
    [Field F] (p : ℕ) [CharP F p] (red : R →+* F) {z : R}
    (hz : IsOfFinOrder z) (hne : z ≠ 1) (hred : red z = 1) : p ∣ orderOf z := by
  have hpos : 0 < orderOf z := hz.orderOf_pos
  have horder : 1 < orderOf z := by
    have hno : orderOf z ≠ 1 := by simpa using hne
    omega
  have hsum := (IsPrimitiveRoot.orderOf z).geom_sum_eq_zero horder
  have hmap := congrArg red hsum
  simp only [map_sum, map_pow, hred, one_pow, sum_const, card_range, nsmul_eq_mul,
    mul_one, map_zero] at hmap
  exact (CharP.cast_eq_zero_iff F p (orderOf z)).mp hmap

/-- A residue field of characteristic p>[E:Q]+1 is injective on the torsion
units of the integers of E. -/
theorem torsion_eq_one_of_single_reduction {E F : Type} [Field E] [NumberField E]
    [Field F] (p : ℕ) [Fact p.Prime] [CharP F p] (red : 𝓞 E →+* F)
    {z : 𝓞 E} (hz : IsOfFinOrder z) (hred : red z = 1)
    (hdeg : Module.finrank ℚ E < p - 1) : z = 1 := by
  by_contra hne
  have hdvd := char_dvd_order_of_reduce_one p red hz hne hred
  have hprimO := (IsPrimitiveRoot.orderOf z).pow hz.orderOf_pos (Nat.div_mul_cancel hdvd).symm
  have hprimE := hprimO.map_of_injective RingOfIntegers.coe_injective
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hbound := New.totient_mul_totient_le_finrank p 1 (by simp)
    (IsPrimitiveRoot.one : IsPrimitiveRoot (1 : E) 1) hprimE
  simp only [Nat.totient_one, mul_one, Nat.totient_prime (Fact.out : p.Prime)] at hbound
  omega

/-- Integral CM norm-one scalars are separated at a single sufficiently large
residue characteristic. No assumption about the other places is required. -/
theorem cm_norm_one_eq_one_of_single_reduction {E F : Type} [Field E] [New.CMType E]
    [Field F] (p : ℕ) [Fact p.Prime] [CharP F p] (red : 𝓞 E →+* F)
    {z : 𝓞 E} (hz : (z : E) * star (z : E) = 1) (hred : red z = 1)
    (hdeg : Module.finrank ℚ E < p - 1) : z = 1 := by
  have hnorm (σ : E →+* ℂ) : ‖σ (z : E)‖ = 1 := by
    have hh := congrArg (fun x : E => ‖σ x‖) hz
    simp only [map_mul, New.map_star_complex σ, map_one, norm_mul, norm_star, norm_one] at hh
    nlinarith [norm_nonneg (σ (z : E))]
  obtain ⟨n, hn, hpow⟩ := NumberField.Embeddings.pow_eq_one_of_norm_eq_one E ℂ
    z.isIntegral_coe hnorm
  have hpowO : z ^ n = 1 := by
    apply RingOfIntegers.coe_injective
    simpa using hpow
  exact torsion_eq_one_of_single_reduction p red
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hpowO⟩) hred hdeg

end A32.WeightedScalarSeparation
