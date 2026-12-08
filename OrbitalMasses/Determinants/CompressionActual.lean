import OrbitalMasses.Determinants.Compression
import OrbitalMasses.Nonvanishing.RegionEndpoint

noncomputable section
namespace TrackA39.Compression
open New TrackA38.Region Module Finset LinearMap Submodule Real Fintype
open TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data
open scoped Classical
attribute [local instance 2000] TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.instIsAdmissibleEFilling
set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.instances false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 800000
variable {P : Parameters} (D : Data P)
abbrev Euclid := EuclideanSpace ℂ (D.filling.Classes × D.filling.BesselCoord)
def retained : Submodule ℂ (Euclid D) := D.ramifiedSourceForms.map D.sourceFormCoords.toLinearMap
private abbrev rep := D.principalRep (D.spaceY 0)
private abbrev pr := (rep D).asAlgebraHom D.e₀
private abbrev seed := scaledPoincare D ∘ₗ orthoProj (retained D)
private abbrev translated (g : D.chosenGL) := (pr D).rangeRestrict ∘ₗ rep D g ∘ₗ seed D

theorem retained_rank : finrank ℂ (retained D) = finrank ℂ D.ramifiedSourceForms :=
  (D.sourceFormCoords.submoduleMap D.ramifiedSourceForms).finrank_eq.symm

/-- Restriction after transporting source coordinates selects exactly the original
ranges of the normalized ramified Poincaré maps. -/
theorem translated_range (g : D.chosenGL) : (translated D g).range = (normalizedPoincare D g).range := by
  have hp : (orthoProj (retained D)).range = retained D := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩; exact (retained D).starProjection_apply_mem z
    · intro hx; exact ⟨x,Submodule.starProjection_eq_self_iff.mpr hx⟩
  rw [range_normalizedPoincare D g]
  let B := (pr D).rangeRestrict ∘ₗ rep D g ∘ₗ scaledPoincare D
  change (B ∘ₗ orthoProj (retained D)).range = _
  rw [LinearMap.range_comp,hp]
  apply le_antisymm
  all_goals
    have eqn (F : Submodule ℂ D.targetForms) : (retained D).map B ≤ F ↔
        D.ramifiedSourceForms.map (goodPoincare D g) ≤ F := by
      simp only [Submodule.map_le_iff_le_comap,B,comap_scaledPoincare_eq_comap_goodPoincare D]
      constructor
      · intro h x hx
        have hx' : D.sourceFormCoords x ∈ retained D := ⟨x,hx,rfl⟩
        simpa only [Submodule.mem_comap,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply] using h hx'
      · rintro h x ⟨y,hy,rfl⟩
        simpa only [Submodule.mem_comap,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply] using h hy
  · exact (eqn _).2 le_rfl
  · exact (eqn _).1 le_rfl

structure Feasible (a m : ℝ) : Prop where
  loss_nonneg : 0≤a
  compressed_loss_lt_one : a+ramification D<1
  moment_nonneg : 0 ≤ m
  budget : deficit (a+ramification D) m + (D.x^63)⁻¹*overshoot D.logX ≤ (D.x^63)⁻¹

theorem family [Fintype D.chosenGL] {a m : ℝ} (h : Feasible D a m)
    (hnear : IsNearIsometry (pr D ∘ₗ scaledPoincare D) a)
    (hmoment : D.targetDim * ∑ g : D.chosenGL,
      hilbertSchmidtNorm ((scaledPoincare D).adjoint ∘ₗ rep D g ∘ₗ scaledPoincare D)^2 ≤
      Fintype.card D.chosenGL*((1+m)*D.filling.sourceDim^2)) :
    ∃ t : Finset D.chosenGL,
      (#t*finrank ℂ D.ramifiedSourceForms:ℝ) ≤ D.targetDim*(66*D.logX) ∧
      (1-(D.x^63)⁻¹)*D.targetDim ≤ finrank ℂ ↥(⨆ g ∈ t,(normalizedPoincare D g).range) := by
  classical
  let v := (D.x^63)⁻¹
  have hv : 0<v := by dsimp [v]; positivity
  have hv1 : v≤1/1000 := D.le_of_hasLogBound
  have hL : 10^15≤D.logX := by
    linarith only [D.constantBound_le,D.mul_log_logB_le_logX,(New.Data.le_constantBound (P:=P)).1]
  have hvlog : log v = -(63*D.logX) := by dsimp [v]; rw [log_inv,log_pow]; simp [Data.x]
  have heq : exp (-(63*D.logX)) = v := hvlog ▸ exp_log hv
  have hbudget := h.budget
  change _+v*overshoot _≤v at hbudget
  have hf : deficit (a+ramification D) m≤v := by
    linarith only [hbudget,mul_nonneg hv.le (show 0≤overshoot D.logX by unfold overshoot; positivity)]
  have ha0 := add_nonneg h.loss_nonneg (ramification_nonneg D)
  obtain ⟨hf0,ha,hm⟩ := component_bounds ha0 h.compressed_loss_lt_one h.moment_nonneg (by linarith only [hv1]) hf
  have hu : (0:ℝ)<finrank ℂ (Euclid D) := by
    dsimp only [Euclid]
    rw [New.Filling.finrank_source_eq_sourceDim]
    exact_mod_cast D.filling_fits.finrank_levelSpace_eq_sourceDim.2.2
  have huN : 0 < finrank ℂ (Euclid D) := by exact_mod_cast hu
  have heudim : finrank ℂ (Euclid D) = finrank ℂ D.SourceForm := D.sourceFormCoords.finrank_eq.symm
  have hnear' : IsNearIsometry (pr D ∘ₗ seed D) (a+ramification D) := by
    rw [← comp_assoc]
    apply compress_near _ _ _ hnear
    rw [retained_rank,heudim,ramification,div_mul_cancel₀]
    rw [←heudim]; exact hu.ne'
  have raw : (finrank ℂ (pr D).range:ℝ)*∑ g : D.chosenGL,
      Portfolio.SPADESHS.hsNorm ((seed D).adjoint ∘ₗ rep D g ∘ₗ seed D)^2 ≤
      Fintype.card D.chosenGL*((1+m)*(finrank ℂ (Euclid D):ℝ)^2) := by
    dsimp only [Euclid]
    rw [New.Filling.finrank_source_eq_sourceDim]
    exact (mul_le_mul_of_nonneg_left (sum_le_sum fun g _ ↦ compress_raw (retained D) (scaledPoincare D) (rep D g))
      (Nat.cast_nonneg D.targetDim)).trans hmoment
  have huni (g : D.chosenGL) (x y : D.principalForms (D.spaceY 0)) :
      inner ℂ (rep D g x) (rep D g y) = inner ℂ x y := Space.inner_formRep ..
  have hc (g : D.chosenGL) : Commute (pr D) (rep D g) := by
    simpa using ((D.isCentralProj_e₀.2.commute (.single g 1)).map (rep D).asAlgebraHom).symm
  have hp := D.isCentralProj_e₀.isSymmetricProjection huni
  have spread : Portfolio.SPADESHS.IsCenteredSpread (translated D) (2*v) :=
    Portfolio.SPADESHS.isCenteredSpread_of_second_moment huni hp hc (by positivity) (by linarith only [hv1])
      (hnear'.mono ha) (raw.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (add_le_add_right hm 1) (sq_nonneg _)) (by positivity)))
  have ht : Portfolio.SPADESHS.HasTerminalSpread (translated D) (deficit (a+ramification D) m/3) :=
    terminal huni hp hc ha0 h.compressed_loss_lt_one h.moment_nonneg D.targetDim_pos huN hnear' raw
  have hd : (0:ℝ)<finrank ℂ D.targetForms := by exact_mod_cast D.targetDim_pos
  have hq2 : (finrank ℂ (Euclid D):ℝ)/finrank ℂ D.targetForms≤2 := by
    obtain ⟨g,hg⟩ := spread (⊥ : Submodule ℂ D.targetForms)
    simp only [finrank_bot,Nat.cast_zero,zero_div,mul_zero,zero_mul,sub_zero,sqrt_zero,add_zero,zero_add,one_mul] at hg
    have H : (finrank ℂ ↥((⊥ : Submodule ℂ D.targetForms) ⊔ (translated D g).range):ℝ)+
        finrank ℂ ((⊥ : Submodule ℂ D.targetForms).comap (translated D g)) = finrank ℂ (Euclid D) := by
      have Hi := Portfolio.SPADESHS.finrank_sup_range_add_finrank_comap (translated D g) (⊥ : Submodule ℂ D.targetForms)
      simp only [finrank_bot,zero_add] at Hi
      exact_mod_cast Hi
    have hdim : (finrank ℂ ↥((⊥ : Submodule ℂ D.targetForms) ⊔ (translated D g).range):ℝ) ≤ finrank ℂ D.targetForms :=
      by exact_mod_cast Submodule.finrank_le _
    apply (div_le_iff₀ hd).2
    nlinarith only [hg,H,hdim,mul_le_mul_of_nonneg_right hv1 hu.le,hu]
  obtain ⟨t,hcard,hmiss⟩ := root_price (show 1≤D.logX by linarith) hf0 (by rw [heq]; exact spread) ht D.targetDim_pos hq2
  rw [heq] at hmiss
  have hcost : (#t*finrank ℂ (Euclid D):ℝ) ≤ D.targetDim*(66*D.logX) := by
    change (#t*finrank ℂ (Euclid D):ℝ) ≤ 66*D.logX*D.targetDim at hcard
    simpa only [mul_comm (66*D.logX)] using hcard
  rw [heudim] at hcost
  refine ⟨t,by grw [D.ramifiedSourceForms.finrank_le,hcost],?_⟩
  rw [iSup_congr fun g ↦ iSup_congr fun _ ↦ translated_range D g] at hmiss
  change (D.targetDim:ℝ)-_ ≤ _*D.targetDim at hmiss
  change (1-v)*D.targetDim ≤ _
  have H := hmiss.trans (mul_le_mul_of_nonneg_right hbudget (Nat.cast_nonneg D.targetDim (α:=ℝ)))
  rw [sub_mul,one_mul]
  exact sub_le_comm.mp H

def Mixed : Prop :=
  letI := Fintype.ofFinite D.chosenGL
  ∃ a m : ℝ, Feasible D a m ∧
    IsNearIsometry (pr D ∘ₗ scaledPoincare D) a ∧
    D.targetDim * ∑ g : D.chosenGL, hilbertSchmidtNorm
      ((scaledPoincare D).adjoint ∘ₗ rep D g ∘ₗ scaledPoincare D)^2 ≤
      Fintype.card D.chosenGL*((1+m)*D.filling.sourceDim^2)

theorem determinant [Fintype D.chosenGL] {a m : ℝ} (h : Feasible D a m)
    (hnear : IsNearIsometry (pr D ∘ₗ scaledPoincare D) a)
    (hmoment : D.targetDim * ∑ g : D.chosenGL,
      hilbertSchmidtNorm ((scaledPoincare D).adjoint ∘ₗ rep D g ∘ₗ scaledPoincare D)^2 ≤
      Fintype.card D.chosenGL*((1+m)*D.filling.sourceDim^2)) :
    D.m*D.totalRemainder ≤ (2+3/(1000000000000-1):ℝ)*(D.f*D.a*D.logB^4) :=
  TrackA38.RegionEndpoint.determinant_of_family D (family D h hnear hmoment)
end TrackA39.Compression
