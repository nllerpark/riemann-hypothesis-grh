import Portfolio.ActualRawTerminalBudget

noncomputable section
namespace New.Data
open Submodule Module Finset Real
variable {P : Parameters} (D : Data P)

/-- An actual ramified integral family costing only O(log x) normalized translates.
The missing dimension share is at most x⁻⁶³. -/
theorem exists_logarithmic_family_of_raw [Fintype D.chosenGL]
    (hnear : IsNearIsometry ((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀ ∘ₗ D.scaledPoincare)
      ((D.x^63)⁻¹/4))
    (hraw : D.targetDim * ∑ g : D.chosenGL,
      hilbertSchmidtNorm (D.scaledPoincare.adjoint ∘ₗ D.principalRep (D.spaceY 0) g ∘ₗ
        D.scaledPoincare)^2 ≤ Fintype.card D.chosenGL * ((1+(D.x^63)⁻¹/4)*D.filling.sourceDim^2)) :
    ∃ t : Finset D.chosenGL,
      (#t * finrank ℂ D.ramifiedSourceForms : ℝ) ≤ D.targetDim * (66 * D.logX) ∧
      (1-(D.x^63)⁻¹)*D.targetDim ≤ finrank ℂ ↥(⨆ g ∈ t, (D.normalizedPoincare g).range) := by
  classical
  have : Nontrivial D.SourceForm := D.sourceFormCoords.nontrivial
  let v := (D.x^63)⁻¹
  have hp : 0 < v := by dsimp [v]; positivity
  have hv : v ≤ 1/1000 := D.le_of_hasLogBound
  have hspread : Portfolio.SPADESHS.IsCenteredSpread D.goodPoincare (v/4) :=
    D.isCenteredSpread_goodPoincare_of_budget (by positivity) (by linarith only [hv]) hnear hraw
  have htail := D.hasTerminalSpread_goodPoincare_of_budget hnear hraw
  obtain ⟨t,hcard,hr⟩ := hspread.select_mixed_quarter hp hv htail D.targetDim_pos
  have hlog : log v⁻¹ = 63 * D.logX := by rw [show v⁻¹ = _ from inv_inv _, log_pow]; simp [Data.x]
  have hx : 1000 ≤ D.logX := by
    linarith only [D.constantBound_le,D.mul_log_logB_le_logX,(le_constantBound (P:=P)).1]
  have hc : log v⁻¹/(397/400 : ℝ)+164 ≤ 66*D.logX := by rw [hlog]; linarith
  have hcount : (#t * finrank ℂ D.SourceForm : ℝ) ≤ D.targetDim * (66 * D.logX) := hcard.trans
    ((mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (mul_comm _ _))
  have hcodim : (finrank ℂ D.SourceForm - finrank ℂ D.ramifiedSourceForms : ℝ) ≤
      ((D.b:ℝ)^8)⁻¹ * finrank ℂ D.SourceForm := by
    have h0 := D.le_finrank_ramifiedSourceForms
    have h2 := mul_le_mul_of_nonneg_right D.f_div_N_sub_one_le (Nat.cast_nonneg (finrank ℂ D.SourceForm) (α:=ℝ))
    linarith
  have hsmall : ((D.b:ℝ)^8)⁻¹ *(66*D.logX) ≤ v/16 := by
    have hXL : 66*D.logX ≤ D.logB := by linarith only [D.logX_le_logX₁,D.logX₁_le_logB,hx]
    exact (mul_le_mul_of_nonneg_left hXL (by positivity)).trans
      (show ((D.b:ℝ)^8)⁻¹ * D.logB ≤ (D.x^63)⁻¹/16 from D.le_of_hasLogBound)
  have hscaled : #t * (finrank ℂ D.SourceForm - finrank ℂ D.ramifiedSourceForms : ℝ) ≤ (v/16) * D.targetDim := by
    calc _ ≤ #t * (((D.b:ℝ)^8)⁻¹ * finrank ℂ D.SourceForm) := by gcongr
         _ ≤ ((D.b:ℝ)^8)⁻¹ * (D.targetDim * (66 * D.logX)) := by grw [mul_left_comm,hcount]
         _ = ((((D.b:ℝ)^8)⁻¹) * (66 * D.logX)) * D.targetDim := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right hsmall (by positivity)
  refine ⟨t, by grw [D.ramifiedSourceForms.finrank_le,hcount], ?_⟩
  rw [iSup_congr fun g ↦ iSup_congr fun _ ↦ D.range_normalizedPoincare g]
  have hr' := finrank_biSup_range_le D.goodPoincare t D.ramifiedSourceForms
  change (1-v)*D.targetDim ≤ _
  linarith

/-- Closed specialization with the already constructed arithmetic moment estimates. -/
theorem exists_logarithmic_family :
    ∃ t : Finset D.chosenGL,
      (#t * finrank ℂ D.ramifiedSourceForms : ℝ) ≤ D.targetDim * (66 * D.logX) ∧
      (1-(D.x^63)⁻¹)*D.targetDim ≤ finrank ℂ ↥(⨆ g ∈ t, (D.normalizedPoincare g).range) := by
  classical
  let _ : Fintype D.chosenGL := Fintype.ofFinite _
  have he : 9 / D.b^4 ≤ (D.x^63)⁻¹/4 := D.le_of_hasLogBound
  refine D.exists_logarithmic_family_of_raw (D.isNearIsometry_e₀_comp_scaledPoincare.mono ?_) ?_
  · apply le_trans _ he
    rw [div_eq_mul_inv]; gcongr; norm_num
  · exact D.targetDim_mul_sum_hilbertSchmidtNorm_sq_le.trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) (by positivity))

end New.Data
