import New.A31.CentralBudget
noncomputable section
open Finset Complex Fintype Matrix
open scoped Classical BigOperators
namespace New.Data
open Filling
variable {P : Parameters} (D : Data P)
attribute [local instance low] Fintype.ofFinite

/-- For any actual one-prime central projector, PETAL-calibrated replacements
on conjugators have exactly the original central trace. The array may be complex:
the equality is the calibration of its two real coordinates. -/
theorem trace_of_calibrated_conjugators (i : Fin 2)
    (e : MonoidAlgebra ℂ (∀ w : D.filling.chosenPlaces i, GL D.RowIndex (ResField w.val)))
    (he : IsCentralProj e)
    (B : (∀ w : D.filling.chosenPlaces i, GL D.RowIndex (ResField w.val)) → D.filling.ResidueGL → ℂ)
    (hB : ∀ t, (𝔼 g : D.filling.ResidueGL, B t g) = D.filling.reducedCharMean (Pi.mulSingle i t)) :
    D.singlePrimeBesselTrace i e = D.filling.sourceDim *
      (∑ t, e.coeff t * (𝔼 g : D.filling.ResidueGL, B t g)).re := by
  let G := ∀ w : D.filling.chosenPlaces i, GL D.RowIndex (ResField w.val)
  let φ : G →* D.filling.ResidueGL := MonoidHom.mulSingle (fun j : Fin 2 ↦
    ∀ w : D.filling.chosenPlaces j, GL D.RowIndex (ResField w.val)) i
  let μ := D.filling.reducedCharMean
  have hmean : ∑ s : G, e.coeff s * D.filling.reducedChar (φ s) = ∑ s : G, e.coeff s * μ (φ s) := by
    have hh (g : D.filling.ResidueGL) : ∑ s : G, e.coeff s * D.filling.reducedChar (g*φ s*g⁻¹) =
        ∑ s : G, e.coeff s * D.filling.reducedChar (φ s) := by
      refine Fintype.sum_equiv (MulAut.conj (g i)) _ _ fun s ↦ ?_
      have hs : g*φ s*g⁻¹ = φ (g i*s*(g i)⁻¹) := Function.eq_update_iff.2 (by simp +contextual [φ])
      rw [hs,EquivLike.coe_coe,MulAut.conj_apply,he.2]
    simp only [μ, Filling.reducedCharMean, mul_expect, ← expect_sum_comm, hh,
      Fintype.expect_const]


  rw [D.singlePrimeBesselTrace_eq_reducedChar i e]
  change (D.filling.sourceDim : ℝ) * (∑ t : G, e.coeff t * D.filling.reducedChar (φ t)).re = _
  rw [hmean]
  simp_rw [hB]
  rfl

end New.Data
