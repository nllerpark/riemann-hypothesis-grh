/-
Adapted material and project-specific additions.
Upstream proof: Levent Alpöge. Readable edition: Copyright 2026 Anthropic, PBC.
Modifications and original contributions: Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
Source details and retained third-party credits: FILE_PROVENANCE_MANIFEST.tsv and ATTRIBUTION.md.
-/
import OrbitalMasses.Determinants.BudgetSelection
import OrbitalMasses.Nonvanishing.ArithmeticEndpoints

noncomputable section
namespace TrackA37.Budget
open New
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 800000
open TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data
attribute [local instance 2000] TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.instIsAdmissibleEFilling
open Module Finset LinearMap Submodule Real Filling Fintype Function MonoidAlgebra Representation
open scoped Classical
variable {P : Parameters} (D : Data P)

/-- Uncentered terminal Cauchy estimate on the actual good Poincaré translates,
supplied by precisely the same source-error and global raw moment inequalities. -/
theorem actual_terminal [Fintype D.chosenGL] {loss excess : ℝ}
    (hnear : IsNearIsometry ((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀ ∘ₗ (scaledPoincare D)) loss)
    (hraw : D.targetDim * ∑ g : D.chosenGL,
      hilbertSchmidtNorm ((scaledPoincare D).adjoint ∘ₗ D.principalRep (D.spaceY 0) g ∘ₗ
          (scaledPoincare D))^2 ≤
      card D.chosenGL * ((1+excess)*D.filling.sourceDim^2)) :
    Portfolio.SPADESHS.HasTerminalSpread (Θ:=D.chosenGL) (V:=D.SourceForm) (W:=D.targetForms) (goodPoincare D) ((2*loss+excess)/3) := by
  let ρ : Representation ℂ D.chosenGL (D.principalForms (D.spaceY 0)) := D.principalRep (D.spaceY 0)
  have h_unitary (s : D.chosenGL) (x y : D.principalForms (D.spaceY 0)) :
      inner ℂ (ρ s x) (ρ s y) = inner ℂ x y := Space.inner_formRep ..
  have h_comm (s : D.chosenGL) : Commute (ρ.asAlgebraHom D.e₀) (ρ s) := by
    simpa using ((D.isCentralProj_e₀.2.commute (.single s 1)).map ρ.asAlgebraHom).symm
  have h_isom : ∀ U : Submodule ℂ (EuclideanSpace ℂ (D.filling.Classes × D.filling.BesselCoord)),
      (finrank ℂ U : ℝ) - loss *
        finrank ℂ (EuclideanSpace ℂ (D.filling.Classes × D.filling.BesselCoord)) ≤
      Portfolio.SPADESHS.hsNorm
        ((ρ.asAlgebraHom D.e₀ ∘ₗ (scaledPoincare D)) ∘ₗ U.starProjection.toLinearMap) ^ 2 := by
    intro U
    exact hnear U
  have h_moment : (finrank ℂ (ρ.asAlgebraHom D.e₀).range : ℝ) *
      ∑ s : D.chosenGL,
        Portfolio.SPADESHS.hsNorm ((scaledPoincare D).adjoint ∘ₗ ρ s ∘ₗ (scaledPoincare D)) ^ 2 ≤
      card D.chosenGL * ((1 + excess) *
        (finrank ℂ (EuclideanSpace ℂ (D.filling.Classes × D.filling.BesselCoord)) : ℝ) ^ 2) := by
    rw [New.Filling.finrank_source_eq_sourceDim]
    exact hraw
  intro F
  obtain ⟨s, hs⟩ := terminal_spread h_unitary
    (D.isCentralProj_e₀.isSymmetricProjection h_unitary) h_comm D.targetDim_pos (by
      have h := D.filling_fits.finrank_levelSpace_eq_sourceDim.2.2
      exact_mod_cast (show (0:ℝ) < finrank ℂ (EuclideanSpace ℂ (D.filling.Classes × D.filling.BesselCoord)) by rw [New.Filling.finrank_source_eq_sourceDim]; exact_mod_cast h)) h_isom h_moment F
  refine ⟨s, ?_⟩
  rwa [comap_scaledPoincare_eq_comap_goodPoincare D s F,
    (D.sourceFormCoords.symm.ofSubmodule' _).finrank_eq,
    ← D.sourceFormCoords.finrank_eq] at hs


/-- An actual ramified integral family costing only O(log x) normalized translates.
The missing dimension share is at most x⁻⁶³. -/
theorem family [Fintype D.chosenGL] {loss excess : ℝ}
    (hα : 0 ≤ loss) (hβ : 0 ≤ excess) (hcost : 2*loss+excess ≤ (37/40)*(D.x^63)⁻¹)
    (hnear : IsNearIsometry ((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀ ∘ₗ (scaledPoincare D))
      loss)
    (hraw : D.targetDim * ∑ g : D.chosenGL,
      hilbertSchmidtNorm ((scaledPoincare D).adjoint ∘ₗ D.principalRep (D.spaceY 0) g ∘ₗ
        (scaledPoincare D))^2 ≤ Fintype.card D.chosenGL * ((1+excess)*D.filling.sourceDim^2)) :
    ∃ t : Finset D.chosenGL,
      (#t * finrank ℂ D.ramifiedSourceForms : ℝ) ≤ D.targetDim * (66 * D.logX) ∧
      (1-(D.x^63)⁻¹)*D.targetDim ≤ finrank ℂ ↥(⨆ g ∈ t, (normalizedPoincare D g).range) := by
  classical
  have : Nontrivial D.SourceForm := D.sourceFormCoords.nontrivial
  let v := (D.x^63)⁻¹
  have hp : 0 < v := by dsimp [v]; positivity
  have hv : v ≤ 1/1000 := D.le_of_hasLogBound
  have hl : loss ≤ v := by change 2*loss+excess ≤ (37/40)*v at hcost; linarith
  have hb : excess ≤ v := by change 2*loss+excess ≤ (37/40)*v at hcost; linarith
  have hspread : Portfolio.SPADESHS.IsCenteredSpread (Θ:=D.chosenGL) (V:=D.SourceForm) (W:=D.targetForms) (goodPoincare D) v :=
    isCenteredSpread_goodPoincare_of_budget D hp.le (by linarith only [hv]) (hnear.mono hl)
      (hraw.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (add_le_add_right hb 1) (sq_nonneg _)) (by positivity)))
  have htail := actual_terminal D hnear hraw
  obtain ⟨t,hcard,hr⟩ := select_spreads hp hv hspread htail (by change 3*((2*loss+excess)/3) ≤ (37/40)*(D.x^63)⁻¹; linarith only [hcost]) D.targetDim_pos
  have hlog : log v⁻¹ = 63 * D.logX := by rw [show v⁻¹ = _ from inv_inv _, log_pow]; simp [Data.x]
  have hx : 1000 ≤ D.logX := by
    linarith only [D.constantBound_le,D.mul_log_logB_le_logX,(New.Data.le_constantBound (P:=P)).1]
  have hc : log v⁻¹/(397/400 : ℝ)+2104 ≤ 66*D.logX := by rw [hlog]; linarith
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
  rw [iSup_congr fun g ↦ iSup_congr fun _ ↦ range_normalizedPoincare D g]
  have hr' := finrank_biSup_range_le (V:=D.SourceForm) (W:=D.targetForms) (goodPoincare D) t D.ramifiedSourceForms
  change (1-v)*D.targetDim ≤ _
  linarith


theorem determinant [Fintype D.chosenGL] {loss excess : ℝ}
    (hα : 0 ≤ loss) (hβ : 0 ≤ excess) (hcost : 2*loss+excess ≤ (37/40)*(D.x^63)⁻¹)
    (hnear : IsNearIsometry ((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀ ∘ₗ scaledPoincare D) loss)
    (hraw : D.targetDim * ∑ g : D.chosenGL,
      hilbertSchmidtNorm ((scaledPoincare D).adjoint ∘ₗ D.principalRep (D.spaceY 0) g ∘ₗ
          scaledPoincare D)^2 ≤ Fintype.card D.chosenGL * ((1+excess)*D.filling.sourceDim^2)) :
    D.m * D.totalRemainder ≤ (2000001/1000000:ℝ)*(D.f*D.a*D.logB^4) :=
  TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.star_inequality_of_logarithmic_family D
    (family D hα hβ hcost hnear hraw)

end TrackA37.Budget
