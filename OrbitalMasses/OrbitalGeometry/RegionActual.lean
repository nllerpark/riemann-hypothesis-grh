/-
Adapted material and project-specific additions.
Upstream proof: Levent Alpöge. Readable edition: Copyright 2026 Anthropic, PBC.
Modifications and original contributions: Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
Source details and retained third-party credits: FILE_PROVENANCE_MANIFEST.tsv and ATTRIBUTION.md.
-/
import OrbitalMasses.OrbitalGeometry.RegionRoot
import OrbitalMasses.Nonvanishing.SharpEndpoint

noncomputable section
namespace TrackA38.Region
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
    (ha : 0≤loss) (ha1 : loss<1) (hm : 0≤excess)
    (hnear : IsNearIsometry ((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀ ∘ₗ (scaledPoincare D)) loss)
    (hraw : D.targetDim * ∑ g : D.chosenGL,
      hilbertSchmidtNorm ((scaledPoincare D).adjoint ∘ₗ D.principalRep (D.spaceY 0) g ∘ₗ
          (scaledPoincare D))^2 ≤
      card D.chosenGL * ((1+excess)*D.filling.sourceDim^2)) :
    Portfolio.SPADESHS.HasTerminalSpread (Θ:=D.chosenGL) (V:=D.SourceForm) (W:=D.targetForms) (goodPoincare D) (deficit loss excess/3) := by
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
  obtain ⟨s, hs⟩ := terminal h_unitary
    (D.isCentralProj_e₀.isSymmetricProjection h_unitary) h_comm ha ha1 hm D.targetDim_pos (by
      have h := D.filling_fits.finrank_levelSpace_eq_sourceDim.2.2
      exact_mod_cast (show (0:ℝ) < finrank ℂ (EuclideanSpace ℂ (D.filling.Classes × D.filling.BesselCoord)) by rw [New.Filling.finrank_source_eq_sourceDim]; exact_mod_cast h)) h_isom h_moment F
  refine ⟨s, ?_⟩
  rwa [comap_scaledPoincare_eq_comap_goodPoincare D s F,
    (D.sourceFormCoords.symm.ofSubmodule' _).finrank_eq,
    ← D.sourceFormCoords.finrank_eq] at hs



/-- Exact codimension fraction lost per translate on restricting to the ramified source. -/
def ramification : ℝ :=
  ((finrank ℂ D.SourceForm:ℝ)-finrank ℂ D.ramifiedSourceForms)/finrank ℂ D.SourceForm

theorem ramification_nonneg : 0≤ramification D :=
  div_nonneg (sub_nonneg.mpr (by exact_mod_cast D.ramifiedSourceForms.finrank_le)) (Nat.cast_nonneg _)

structure Feasible (a m : ℝ) : Prop where
  loss_nonneg : 0≤a
  loss_lt_one : a<1
  moment_nonneg : 0≤ m
  budget : deficit a m + (D.x^63)⁻¹*overshoot D.logX+66*D.logX*ramification D ≤ (D.x^63)⁻¹

theorem family [Fintype D.chosenGL] {a m : ℝ} (h : Feasible D a m)
    (hnear : IsNearIsometry ((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀ ∘ₗ scaledPoincare D) a)
    (hmoment : D.targetDim * ∑ g : D.chosenGL,
      hilbertSchmidtNorm ((scaledPoincare D).adjoint ∘ₗ D.principalRep (D.spaceY 0) g ∘ₗ scaledPoincare D)^2 ≤
      Fintype.card D.chosenGL*((1+m)*D.filling.sourceDim^2)) :
    ∃ t : Finset D.chosenGL,
      (#t*finrank ℂ D.ramifiedSourceForms:ℝ) ≤ D.targetDim*(66*D.logX) ∧
      (1-(D.x^63)⁻¹)*D.targetDim ≤ finrank ℂ ↥(⨆ g ∈ t,(normalizedPoincare D g).range) := by
  classical
  have : Nontrivial D.SourceForm := D.sourceFormCoords.nontrivial
  let v := (D.x^63)⁻¹
  have hv : 0<v := by dsimp [v]; positivity
  have hv1 : v≤1/1000 := D.le_of_hasLogBound
  have hL : 10^15≤D.logX := by
    linarith only [D.constantBound_le,D.mul_log_logB_le_logX,(New.Data.le_constantBound (P:=P)).1]
  have hL0 : 0<D.logX := by linarith
  have hvlog : log v = -(63*D.logX) := by dsimp [v]; rw [log_inv,log_pow]; simp [Data.x]
  have heq : exp (-(63*D.logX)) = v := hvlog ▸ exp_log hv
  have hram := ramification_nonneg D
  have hf : deficit a m≤v := by
    have H := h.budget
    change _+v*overshoot _+66*D.logX*ramification D≤v at H
    linarith only [H,mul_nonneg hv.le (show 0≤overshoot D.logX by unfold overshoot; positivity),mul_nonneg (show 0≤66*D.logX by positivity) hram]
  obtain ⟨hf0,ha,hm⟩ := component_bounds h.loss_nonneg h.loss_lt_one h.moment_nonneg (by linarith only [hv1]) hf
  have spread : Portfolio.SPADESHS.IsCenteredSpread (Θ:=D.chosenGL) (V:=D.SourceForm) (W:=D.targetForms)
      (goodPoincare D) (2*v) :=
    isCenteredSpread_goodPoincare_of_budget D (by positivity) (by linarith only [hv1]) (hnear.mono ha)
      (hmoment.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (add_le_add_right hm 1) (sq_nonneg _)) (by positivity)))
  have htail := actual_terminal D h.loss_nonneg h.loss_lt_one h.moment_nonneg hnear hmoment
  have hd : (0:ℝ)<finrank ℂ D.targetForms := by exact_mod_cast D.targetDim_pos
  have hu : (0:ℝ)<finrank ℂ D.SourceForm := by exact_mod_cast finrank_pos (R:=ℂ) (M:=D.SourceForm)
  have hq2 : (finrank ℂ D.SourceForm:ℝ)/finrank ℂ D.targetForms≤2 := by
    obtain ⟨g,hg⟩ := spread (⊥ : Submodule ℂ D.targetForms)
    simp only [finrank_bot,Nat.cast_zero,zero_div,mul_zero,zero_mul,sub_zero,sqrt_zero,add_zero,zero_add,one_mul] at hg
    have H : (finrank ℂ ↥((⊥ : Submodule ℂ D.targetForms) ⊔ (goodPoincare D g).range):ℝ)+
        finrank ℂ ((⊥ : Submodule ℂ D.targetForms).comap (goodPoincare D g)) = finrank ℂ D.SourceForm := by
      have Hi := Portfolio.SPADESHS.finrank_sup_range_add_finrank_comap (V:=D.SourceForm) (W:=D.targetForms)
        (goodPoincare D g) (⊥ : Submodule ℂ D.targetForms)
      simp only [finrank_bot,zero_add] at Hi
      exact_mod_cast Hi
    have hdim : (finrank ℂ ↥((⊥ : Submodule ℂ D.targetForms) ⊔ (goodPoincare D g).range):ℝ) ≤ finrank ℂ D.targetForms :=
      by exact_mod_cast Submodule.finrank_le _
    apply (div_le_iff₀ hd).2
    nlinarith only [hg,H,hdim,mul_le_mul_of_nonneg_right hv1 hu.le,hu]
  obtain ⟨t,hcard,hmiss⟩ := root_price (show 1≤D.logX by linarith) hf0 (by rw [heq]; exact spread) htail D.targetDim_pos hq2
  rw [heq] at hmiss
  have hcost : (#t*finrank ℂ D.SourceForm:ℝ) ≤ D.targetDim*(66*D.logX) := by
    simpa only [mul_comm (66*D.logX)] using hcard
  refine ⟨t,by grw [D.ramifiedSourceForms.finrank_le,hcost],?_⟩
  rw [iSup_congr fun g ↦ iSup_congr fun _ ↦ range_normalizedPoincare D g]
  have hr := finrank_biSup_range_le (V:=D.SourceForm) (W:=D.targetForms) (goodPoincare D) t D.ramifiedSourceForms
  have hcodim : (finrank ℂ D.SourceForm:ℝ)-finrank ℂ D.ramifiedSourceForms =
      (finrank ℂ D.SourceForm:ℝ)*ramification D := by
    dsimp [ramification]; field_simp
  have hr' : #t*((finrank ℂ D.SourceForm:ℝ)-finrank ℂ D.ramifiedSourceForms) ≤
      D.targetDim*(66*D.logX*ramification D) := by
    rw [hcodim,←mul_assoc]
    exact (mul_le_mul_of_nonneg_right hcost hram).trans_eq (mul_assoc ..)
  have H := mul_le_mul_of_nonneg_right h.budget (Nat.cast_nonneg D.targetDim (α:=ℝ))
  change (finrank ℂ D.targetForms:ℝ)-_ ≤ (deficit a m+v*overshoot D.logX)*D.targetDim at hmiss
  change (D.targetDim:ℝ)-_ ≤ _ at hmiss
  change (1-v)*D.targetDim ≤ _
  change (_+v*overshoot _+_)*D.targetDim ≤ v*D.targetDim at H
  linarith only [hmiss,hr,hr',H]

def Mixed : Prop :=
  letI := Fintype.ofFinite D.chosenGL
  ∃ a m : ℝ, Feasible D a m ∧
    IsNearIsometry ((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀ ∘ₗ scaledPoincare D) a ∧
    D.targetDim * ∑ g : D.chosenGL, hilbertSchmidtNorm
      ((scaledPoincare D).adjoint ∘ₗ D.principalRep (D.spaceY 0) g ∘ₗ scaledPoincare D)^2 ≤
      Fintype.card D.chosenGL*((1+m)*D.filling.sourceDim^2)

end TrackA38.Region
