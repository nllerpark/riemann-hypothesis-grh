-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.FourierAnalysis.EnergyPartner
import OrbitalMasses.FourierAnalysis.BesselTail
import OrbitalMasses.FourierAnalysis.BesselTrace

noncomputable section
open scoped Classical InnerProductSpace
open Finset Fintype New NumberField Matrix
namespace TrackA39.Normalizer
open TrackA36.FixerContrast A32.CenteredIdentity
open TrackA36.Histogram
open TrackA36.FixerPrice (actualVec)
open TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data
attribute [local instance 2000] TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.instIsAdmissibleEFilling
attribute [local instance low] Fintype.ofFinite
set_option synthInstance.maxHeartbeats 800000
variable {P : Parameters} (D : Data P)

theorem disagreement {s u u' : D.filling.ResidueGL}
    (hu : u∈D.filling.reducedImage Shape.Form.besselU)
    (hu' : u'∈D.filling.reducedImage Shape.Form.besselU) (hc : u*s=s*u')
    (hn : D.filling.reducedChar u≠D.filling.reducedChar u') : residueWeight D s=0 := by
  apply BesselTail.vanishes D
  intro ha
  obtain ⟨k,hk,rfl⟩ := hu
  obtain ⟨k',hk',rfl⟩ := hu'
  apply hn
  rw [D.filling.reducedChar_at_unipotent k hk,D.filling.reducedChar_at_unipotent k' hk']
  exact ha k k' hk hk' hc

/-- One site suffices even with completely arbitrary values in the other prime
and every other place. The reduced-image hypotheses already include actual
integral unipotent lifts of both local test elements. -/
theorem site_disagreement (i : Fin 2) (w : D.filling.chosenPlaces i) (s : D.filling.ResidueGL)
    (u u' : D.filling.besselSiteInducingGroup i w)
    (hc : u.val*(s i w)=(s i w)*u'.val)
    (hn : D.filling.besselSiteInducingChar i w u ≠ D.filling.besselSiteInducingChar i w u') :
    residueWeight D s=0 := by
  apply disagreement D u.prop u'.prop _ (fun e ↦ hn (Units.ext e))
  funext j v
  by_cases hj : j=i
  · subst j
    by_cases hv : v=w
    · subst v
      simpa [New.Filling.besselSiteEmbedding] using hc
    · simp [New.Filling.besselSiteEmbedding,Pi.mulSingle_eq_of_ne hv]
  · simp [New.Filling.besselSiteEmbedding,Pi.mulSingle_eq_of_ne hj]

variable {G : Type} [Group G] [Fintype G] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Averaging a stationary coefficient over a larger subgroup can only reduce
the squared norm of its invariant projection. -/
theorem mean_antitone (K H : Subgroup G) (hKH : K≤H) (F : G → V) (b : G → ℝ)
    (h : ∀ x y, ⟪F x,F y⟫_ℝ=b (x⁻¹*y)) : mean H b ≤ mean K b := by
  let X := mean K F
  let Y := mean H F
  have normM (A : Subgroup G) : ⟪mean A F,mean A F⟫_ℝ=mean A b :=
    (real_inner_self_eq_norm_sq _).trans (norm_avg_sq (fun a : A ↦ F a) (fun a : A ↦ b a) (fun a a' ↦ h a a'))
  have hrow (a : H) : ⟪F a,Y⟫_ℝ=mean H b := by
    dsimp [Y,mean,avg]
    simp only [real_inner_smul_right,inner_sum,h]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulLeft a⁻¹) _ _ (fun _ ↦ rfl)
  have hXY : ⟪X,Y⟫_ℝ=mean H b := by
    change ⟪avg (fun a : K ↦ F a),Y⟫_ℝ=_
    have hh (a : K) : ⟪F a,Y⟫_ℝ=mean H b := hrow ⟨a,hKH a.prop⟩
    simp [avg,real_inner_smul_left,sum_inner,hh,Fintype.card_ne_zero]
  have hYX : ⟪Y,X⟫_ℝ=mean H b := (real_inner_comm _ _).trans hXY
  have pp := sq_nonneg ‖X-Y‖
  rw [←real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,inner_sub_right,
    hXY,hYX] at pp
  linarith only [pp,normM K,normM H]

/-- Exact proportion of the possible normalizer elements in a sampled subgroup.
No equidistribution of the physical weight is used. -/
theorem mean_support (K H : Subgroup G) (hKH : K≤H) (F : G → V) (b : G → ℝ)
    (h : ∀ x y, ⟪F x,F y⟫_ℝ=b (x⁻¹*y)) (keep : K → Prop)
    (hz : ∀ k : K, ¬keep k → b k=0) :
    mean H b ≤ ((#(univ.filter keep):ℝ)/(card K:ℝ))*b 1 := by
  apply (mean_antitone K H hKH F b h).trans
  have hpeak (k : K) : b k ≤ b 1 := by
    have hh := real_inner_le_norm (F 1) (F k)
    have hn (g:G) : ‖F g‖^2 = b 1 := by simpa [real_inner_self_eq_norm_sq] using h g g
    have he : ‖F 1‖=‖F k‖ := by nlinarith only [hn 1,hn k,norm_nonneg (F 1),norm_nonneg (F k)]
    rw [h,he,←sq,hn] at hh; simpa using hh
  have hh : ∑ k : K,b k ≤ ∑ k : K,if keep k then b 1 else 0 := sum_le_sum fun k _ ↦ by
    by_cases hk : keep k
    · simpa [hk] using hpeak k
    · simp [hk,hz k hk]
  rw [←sum_filter] at hh
  simp only [sum_const,nsmul_eq_mul] at hh
  unfold mean avg
  simp only [smul_eq_mul]
  calc _ ≤ _ := mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr (Nat.cast_nonneg _))
       _ = _ := by ring

variable {G₀ G₁ : Type} [Group G₀] [Fintype G₀] [Group G₁] [Fintype G₁]
theorem mixed_support (U : Subgroup G₀) (K H : Subgroup G₁) (hKH : K≤H)
    (F : G₀ → G₁ → V) (β : G₀ → G₁ → ℝ) (h : ∀ x y x' y', ⟪F x y,F x' y'⟫_ℝ=β (x⁻¹*x') (y⁻¹*y'))
    (keep : K → Prop) (hz : ∀ k : K, ¬keep k → ∀ x, β x k=0) :
    A32.JointVariance.mixedVariance U H β ≤
      ((#(univ.filter keep):ℝ)/(card K:ℝ))*leftIdentity U β-leftMarginal U β := by
  let f := fun y ↦ contrast U (fun x ↦ F x y)
  let b := fun y ↦ contrast U (fun x ↦ β x y)
  have hb (k : K) (hk : ¬keep k) : b k=0 := by simp [b,contrast,mean,avg,hz k hk]
  have hm := mean_support K H hKH f b (fun y y' ↦ contrast_inner U _ _ _ (fun x x' ↦ h x y x' y')) keep hb
  have hn := sub_le_sub_right hm (avg b)
  change contrast H b ≤ _ at hn
  dsimp only [b] at hn
  rw [←contrast_swap,avg_contrast_swap] at hn
  exact hn

theorem actual_mixed_support (U : Subgroup (PrimeGroup D 0)) (K H : Subgroup (PrimeGroup D 1)) (hKH : K≤H)
    (keep : K → Prop) (hz : ∀ k : K, ¬keep k → ∀ x, pairWeight D x k=0) :
    A32.JointVariance.mixedVariance U H (pairWeight D) ≤
      ((#(univ.filter keep):ℝ)/(card K:ℝ))*leftIdentity U (pairWeight D)-leftMarginal U (pairWeight D) := by
  let _ := InnerProductSpace.complexToReal (G:=PiLp 2 fun _ : Fin
    (Module.finrank ℂ (D.principalForms (D.spaceY 0))) ↦ D.principalForms (D.spaceY 0))
  exact mixed_support U K H hKH (fun x y ↦ actualVec D ((split D).symm (x,y))) _
    (fun x y x' y' ↦ D.centered_actual_gram x x' y y') keep hz


/-- At every site the physical local phase must agree on the full intersection.
Each lifted root may be chosen independently of all other split places. -/
def compatible (i : Fin 2) (k : PrimeGroup D i) : Prop :=
  ∀ (w : D.filling.chosenPlaces i) (u u' : D.filling.besselSiteInducingGroup i w),
    u.val*(k w)=(k w)*u'.val →
      D.filling.besselSiteInducingChar i w u=D.filling.besselSiteInducingChar i w u'

theorem kill_right {k : PrimeGroup D 1} (hk : ¬compatible D 1 k) (x : PrimeGroup D 0) :
    pairWeight D x k=0 := by
  unfold compatible at hk
  push Not at hk
  obtain ⟨w,u,u',he,hn⟩ := hk
  exact site_disagreement D 1 w ((split D).symm (x,k)) u u' he hn

theorem kill_left {k : PrimeGroup D 0} (hk : ¬compatible D 0 k) (y : PrimeGroup D 1) :
    pairWeight D k y=0 := by
  unfold compatible at hk
  push Not at hk
  obtain ⟨w,u,u',he,hn⟩ := hk
  exact site_disagreement D 0 w ((split D).symm (k,y)) u u' he hn

def share (i : Fin 2) (K : Subgroup (PrimeGroup D i)) : ℝ :=
  (#(univ.filter fun k : K ↦ compatible D i k):ℝ)/card K

/-- Both independent normalizer samples are tested on the actual pair weight.
The two one-sided ratio bounds compete by a minimum. -/
theorem actual_two_sided (U₀ U : Subgroup (PrimeGroup D 0)) (H₀ H : Subgroup (PrimeGroup D 1))
    (hu : U₀≤U) (hh : H₀≤H) : A32.JointVariance.mixedVariance U H (pairWeight D) ≤
    min (share D 1 H₀*leftIdentity U (pairWeight D)-leftMarginal U (pairWeight D))
        (share D 0 U₀*rightIdentity H (pairWeight D)-rightMarginal H (pairWeight D)) := by
  refine le_min (actual_mixed_support D U H₀ H hh (fun k ↦ compatible D 1 k) (fun k hk x ↦ kill_right D hk x)) ?_
  let _ := InnerProductSpace.complexToReal (G:=PiLp 2 fun _ : Fin
    (Module.finrank ℂ (D.principalForms (D.spaceY 0))) ↦ D.principalForms (D.spaceY 0))
  have hm := mean_support U₀ U hu
    (fun x ↦ contrast H (fun y ↦ actualVec D ((split D).symm (x,y))))
    (fun x ↦ contrast H (pairWeight D x))
    (fun x x' ↦ contrast_inner H _ _ _ (fun y y' ↦ D.centered_actual_gram x x' y y'))
    (fun k ↦ compatible D 0 k)
    (fun k hk ↦ by simp [contrast,mean,avg,kill_left D hk])
  exact sub_le_sub_right hm _

end TrackA39.Normalizer
