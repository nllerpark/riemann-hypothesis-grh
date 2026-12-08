-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.OrbitalGeometry.CompactFilling
import OrbitalMasses.Determinants.IndependentFiniteSource

noncomputable section
open scoped Classical BigOperators
namespace New.Filling
open NumberField Matrix Finset Fintype Floors Subgroup IntegralPlace MeasureTheory
attribute [local instance low] Fintype.ofFinite
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

/-- The two prime coordinates factor on and off the true reduced unipotent group. -/
theorem reducedChar_two_level_factors (s : S.ResidueGL) :
    S.reducedChar s = ∏ i, S.reducedChar (Pi.mulSingle i (s i)) := by
  classical
  have hprod : Pi.mulSingle 0 (s 0) * Pi.mulSingle 1 (s 1) = s := by
    funext i; fin_cases i <;> simp
  rw [Fin.prod_univ_two]
  by_cases hs : s ∈ S.reducedImage besselU
  · have hc (i : Fin 2) : Pi.mulSingle i (s i) ∈ S.reducedImage besselU :=
      (S.reducedChar_prime_mem i _).2 ((S.mem_reducedImage_besselU.mp hs) i)
    simpa only [hprod] using S.reducedChar_mul_on_unipotent (hc 0) (hc 1)
  · rw [S.reducedChar_off_unipotent hs,eq_comm,mul_eq_zero]
    by_cases ha : Pi.mulSingle 0 (s 0) ∈ S.reducedImage besselU
    · exact Or.inr (S.reducedChar_off_unipotent (fun hb ↦ hs (hprod ▸ mul_mem ha hb)))
    · exact Or.inl (S.reducedChar_off_unipotent ha)

private def primeAverage (i : Fin 2)
    (s : ∀ w : S.chosenPlaces i, GL 𝔰.BesselIndex (ResField w.val)) : ℂ :=
  𝔼 t : ∀ w : S.chosenPlaces i, GL 𝔰.BesselIndex (ResField w.val),
    S.reducedChar (Pi.mulSingle i (t*s*t⁻¹))

private lemma mean_product (s : S.ResidueGL) :
    S.reducedCharMean s = ∏ i, primeAverage S i (s i) := by
  classical
  simp only [reducedCharMean, primeAverage, Fintype.expect_eq_sum_div_card,
    Fintype.card_pi, Nat.cast_prod, Finset.prod_div_distrib]
  congr 1
  · rw [Finset.prod_univ_sum]
    exact sum_congr (by ext; simp) fun t _ ↦ S.reducedChar_two_level_factors (t*s*t⁻¹)
  · change ((Fintype.card (∀ i : Fin 2, ∀ w : S.chosenPlaces i,
      GL 𝔰.BesselIndex (ResField w.val)) : ℕ) : ℂ) = _
    simp only [← Nat.card_eq_fintype_card, Nat.card_pi, Nat.cast_prod]

/-- The complete conjugacy mean, squared and summed with counting measure, is
exactly the product of the two one-prime squared means. -/
theorem two_level_energy (S : Filling E 𝔰) :
    ∑ s : S.ResidueGL, ‖S.reducedCharMean s‖^2 =
      ∏ i : Fin 2, ∑ t, ‖S.reducedCharMean (Pi.mulSingle i t)‖^2 := by
  classical
  have hone (i : Fin 2) : primeAverage S i 1 = 1 := by
    simp [primeAverage,S.reducedChar_at_one]
  have single (i : Fin 2) (t : ∀ w : S.chosenPlaces i, GL 𝔰.BesselIndex (ResField w.val)) :
      S.reducedCharMean (Pi.mulSingle i t) = primeAverage S i t := by
    rw [mean_product,Fin.prod_univ_two]
    fin_cases i <;> simp [hone]
  simp_rw [single]
  rw [Finset.prod_univ_sum]
  exact sum_congr (by ext; simp) fun s _ ↦ by simp [mean_product, Finset.prod_pow]
end New.Filling

namespace New.Data
open NumberField Matrix Finset Fintype Floors Filling
attribute [local instance low] Fintype.ofFinite
variable {P : Parameters} (D : Data P)

end New.Data
