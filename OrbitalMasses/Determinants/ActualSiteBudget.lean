-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import New.A31.ShellEnergy
import OrbitalMasses.OrbitalGeometry.MirabolicSourceBudget

/-! Actual residue-place aggregation from an explicit local mirabolic estimate.
The finite representation theorem supplying that estimate is separate. -/
noncomputable section
namespace New.Filling
open Matrix Complex Finset Fintype NumberField
open scoped Classical BigOperators
attribute [local instance low] Fintype.ofFinite
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

theorem a32_primeSlice_of_localMirabolic (i : Fin 2)
    (hlocal : ∀ w : S.chosenPlaces i, S.siteOffEnergy i w ≤
      4*((S.levelPrime i:ℝ)⁻¹)^(𝔰.k+1)) :
    (∑ s, ‖S.reducedCharMean (Pi.mulSingle i s)‖^2) - 1 ≤ (S.b^36)⁻¹ := by
  have hb : 0 < S.b := lt_of_lt_of_le (by norm_num : (0:ℝ)<1) S.one_le_b
  have ht : 0 ≤ S.b⁻¹ := inv_nonneg.mpr hb.le
  have ht1 : S.b⁻¹ ≤ 1/1000 := by
    rw [inv_eq_one_div]
    apply (div_le_iff₀ hb).2
    linarith [S.thousand_le_b]
  have hτ : 0 ≤ (S.levelPrime i:ℝ)⁻¹ := by positivity
  have hτt : (S.levelPrime i:ℝ)⁻¹ ≤ (S.b⁻¹)^10 := by
    simpa only [inv_pow] using inv_anti₀ (pow_pos hb 10) (S.le_levelPrime i)
  have hk : 3 ≤ 𝔰.k := by have h := S.thousand_mul_le_k; omega
  have hc : ((univ : Finset (S.chosenPlaces i)).card:ℝ)*S.b⁻¹ ≤ 2 := by
    rw [card_univ,S.card_chosenPlaces]
    apply (mul_inv_le_iff₀ hb).2
    have hf := S.numInfPlaces_le_div
    linarith
  have hp := A32.MirabolicSourceBudget.all_places_mirabolic_budget
    (univ : Finset (S.chosenPlaces i)) (S.siteOffEnergy i)
    (fun _ => (S.levelPrime i:ℝ)⁻¹) (fun _ => 𝔰.k) ht ht1
    (S.siteOffEnergy_nonneg i) (fun _ _ => hτ) (fun _ _ => hτt)
    (fun _ _ => hk) (fun w _ => hlocal w) hc
  rw [← S.primeSlice_energy_exact i] at hp
  simpa only [inv_pow] using hp
end New.Filling

namespace New.Data
open Matrix Complex Finset Fintype NumberField Filling
open scoped Classical
attribute [local instance low] Fintype.ofFinite
variable {P : Parameters} (D : Data P)

theorem a32_sliceEnergy_of_localMirabolic (i : Fin 2)
    (hlocal : ∀ w : D.filling.chosenPlaces i, D.filling.siteOffEnergy i w ≤
      4*((D.levelPrime i:ℝ)⁻¹)^(D.shape.k+1)) :
    D.sliceEnergy i ≤ (D.b^36)⁻¹ := by
  let G := ∀ w : D.filling.chosenPlaces i, GL D.RowIndex (ResField w.val)
  have hp := D.filling.a32_primeSlice_of_localMirabolic i hlocal
  have h := Finset.sum_erase_add (s:=univ) (f:=fun t : G =>
    ‖D.filling.reducedCharMean (Pi.mulSingle i t)‖^2) (mem_univ 1)
  have hμ : D.filling.reducedCharMean 1 = 1 := by
    simp [Filling.reducedCharMean,D.filling.reducedChar_at_one]
  simp only [Pi.mulSingle_one,hμ,norm_one,one_pow] at h
  change (∑ t ∈ univ.erase (1:G), ‖D.filling.reducedCharMean (Pi.mulSingle i t)‖^2) ≤ _
  change (∑ t:G, ‖D.filling.reducedCharMean (Pi.mulSingle i t)‖^2)-1 ≤ (D.b^36)⁻¹ at hp
  linarith

end New.Data
