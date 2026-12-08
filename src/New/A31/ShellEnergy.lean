-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import New.A31.ShellLocal
import New.A31.CentralBudget

/-! Exact cost of a prime slice of the actual Bessel character. -/
noncomputable section
namespace New.Filling
open Matrix Complex Finset Fintype NumberField Floors
open scoped Classical BigOperators
attribute [local instance low] Fintype.ofFinite
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

def siteMean (i : Fin 2) (w : S.chosenPlaces i) (s : GL 𝔰.BesselIndex (ResField w.val)) : ℂ :=
  𝔼 g : GL 𝔰.BesselIndex (ResField w.val), S.reducedChar (Pi.mulSingle i (Pi.mulSingle w (g*s*g⁻¹)))

theorem reducedCharMean_prime_factor (i : Fin 2)
    (s : ∀ w : S.chosenPlaces i, GL 𝔰.BesselIndex (ResField w.val)) :
    S.reducedCharMean (Pi.mulSingle i s) = ∏ w, S.siteMean i w (s w) := by
  classical
  let G (j : Fin 2) := ∀ w : S.chosenPlaces j, GL 𝔰.BesselIndex (ResField w.val)
  let f (h : G i) := S.reducedChar (Pi.mulSingle i (h*s*h⁻¹))
  have hred (g : S.ResidueGL) :
      g*Pi.mulSingle i s*g⁻¹ = Pi.mulSingle i ((g i)*s*(g i)⁻¹) :=
    Function.eq_update_iff.2 (by simp +contextual)
  have hm : S.reducedCharMean (Pi.mulSingle i s) = 𝔼 h : G i, f h := by
    let R := ∀ j : {j : Fin 2 // j ≠ i}, G j.val
    have hprod : S.reducedCharMean (Pi.mulSingle i s) = 𝔼 t : G i × R, f t.1 :=
      Fintype.expect_equiv (Equiv.piSplitAt i G) _ _ fun g ↦ by
        change S.reducedChar (g*Pi.mulSingle i s*g⁻¹) = f (g i)
        rw [hred]
    rw [hprod]
    have hprod' : (univ : Finset (G i × R)) = univ ×ˢ univ := by ext; simp
    rw [hprod', expect_product]
    simp [Fintype.expect_const]
  rw [hm]
  unfold f siteMean
  simp only [Fintype.expect_eq_sum_div_card,
    Fintype.card_pi, Nat.cast_prod, Finset.prod_div_distrib]
  congr 1
  rw [Finset.prod_univ_sum]
  apply Finset.sum_congr rfl
  intro g _
  exact S.reducedChar_prime_factor i _
  dsimp [G]
  simp [Fintype.card_pi]

/-- On the actual split level group the squared character mass on a one-prime
slice is exactly a product, including the correct identity contribution. -/
theorem primeSlice_energy_factor (i : Fin 2) :
    ∑ s, ‖S.reducedCharMean (Pi.mulSingle i s)‖^2 =
    ∏ w : S.chosenPlaces i, ∑ t, ‖S.siteMean i w t‖^2 := by
  rw [Finset.prod_univ_sum]
  apply Finset.sum_congr rfl
  intro s _
  simp [S.reducedCharMean_prime_factor, Finset.prod_pow]

def siteOffEnergy (i : Fin 2) (w : S.chosenPlaces i) : ℝ :=
  ∑ s ∈ univ.erase 1, ‖S.siteMean i w s‖^2

lemma siteOffEnergy_nonneg (i : Fin 2) (w : S.chosenPlaces i) : 0 ≤ S.siteOffEnergy i w :=
  by unfold siteOffEnergy; positivity

lemma siteMean_one (i : Fin 2) (w : S.chosenPlaces i) : S.siteMean i w 1 = 1 := by
  simp [siteMean,S.reducedChar_at_one]

theorem primeSlice_energy_exact (i : Fin 2) :
    ∑ s, ‖S.reducedCharMean (Pi.mulSingle i s)‖^2 =
    ∏ w : S.chosenPlaces i, (1+S.siteOffEnergy i w) := by
  rw [S.primeSlice_energy_factor]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  have he := Finset.sum_erase_add (s:=univ) (f:=fun t ↦ ‖S.siteMean i w t‖^2) (mem_univ 1)
  simpa [siteOffEnergy,S.siteMean_one,add_comm] using he.symm


end New.Filling

namespace New.Data
open Finset Fintype
open scoped Classical
attribute [local instance low] Fintype.ofFinite
variable {P : Parameters} (D : Data P)

end New.Data
