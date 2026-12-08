import OrbitalMasses.OrbitalGeometry.Orbit

noncomputable section
open Finset Module New LinearMap
open scoped InnerProductSpace
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 800000
namespace TrackA36.FixerPrice
variable {G K : Type} [Group G] [Fintype G] [Group K] [Fintype K]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def mean {I : Type} [Fintype I] (v : I → H) := ((Fintype.card I:ℝ)⁻¹) • ∑ i,v i

private theorem inner_mean (v : G → H) (b : G → ℝ)
    (hv : ∀ s t,inner ℝ (v s) (v t)=b (s⁻¹*t)) (s : G) :
    inner ℝ (v s) (mean v)=(∑ g,b g)/(Fintype.card G:ℝ) := by
  classical
  rw [mean,real_inner_smul_right,inner_sum]
  simp_rw [hv]
  rw [Fintype.sum_equiv (Equiv.mulLeft s⁻¹) (fun t ↦ b (s⁻¹*t)) b (fun _ ↦ rfl)]
  ring

/-- Averaging the actual positive-type kernel over any stabilizer counts its
share of the whole-group moment plus the exact nonnegative excess for that orbit. -/
theorem subgroup_gap (v : G → H) (b : G → ℝ) (ι : K →* G)
    (hv : ∀ s t,inner ℝ (v s) (v t)=b (s⁻¹*t)) :
    (∑ h : K,b (ι h))/(Fintype.card K:ℝ) =
      (∑ g : G,b g)/(Fintype.card G:ℝ) + ‖mean (v ∘ ι)-mean v‖^2 := by
  classical
  let w := fun h : K ↦ v (ι h)
  have hr (s t : K) : inner ℝ (w s) (w t) = (b ∘ ι) (s⁻¹*t) := by simp [w,hv]
  have dot {I : Type} [Fintype I] [Nonempty I] (z : I → H) (y : H) (c : ℝ)
      (hh : ∀ i,inner ℝ (z i) y = c) : inner ℝ (mean z) y=c := by
    simp only [mean,real_inner_smul_left,sum_inner,hh,sum_const,card_univ,nsmul_eq_mul]
    rw [← mul_assoc,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]
  have hh := dot w (mean w) _ (inner_mean w (b ∘ ι) hr)
  have hg := dot v (mean v) _ (inner_mean v b hv)
  have hx := dot w (mean v) _ (fun i ↦ inner_mean v b hv (ι i))
  change (∑ h,(b ∘ ι) h)/_ = _ + ‖mean w-mean v‖^2
  rw [norm_sub_sq_real,←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq,hh,hg,hx]
  ring

open TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data
attribute [local instance 2000] TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.instIsAdmissibleEFilling
attribute [local instance low] Fintype.ofFinite
variable {P : Parameters} (D : Data P)
local instance : Fintype D.filling.ResidueGL := Fintype.ofFinite _

def actualVec (s : D.filling.ResidueGL) :=
  let A := D.levelRepresentation s ∘ₗ scaledPoincare D
  hilbertSchmidtVector (A ∘ₗ A.adjoint)

/-- The very residue weight used by the cumulative single-prime and joint incidence
formulas. A subgroup can impose both stabilizer conditions simultaneously. -/
theorem actual_gap (U : Subgroup D.filling.ResidueGL) [Fintype U] :
    (∑ h : U,residueWeight D h)/(Fintype.card U:ℝ) =
      (∑ s : D.filling.ResidueGL,residueWeight D s)/(Fintype.card D.filling.ResidueGL:ℝ) +
      ‖((Fintype.card U:ℝ)⁻¹) • (∑ h : U, actualVec D h) -
        ((Fintype.card D.filling.ResidueGL:ℝ)⁻¹) • ∑ s : D.filling.ResidueGL,actualVec D s‖^2 := by
  let _ := InnerProductSpace.complexToReal (G:=PiLp 2 fun _ : Fin
    (finrank ℂ (D.principalForms (D.spaceY 0))) ↦ D.principalForms (D.spaceY 0))
  apply subgroup_gap (actualVec D) (residueWeight D) U.subtype
  intro s t
  change (inner ℂ _ _).re=_
  rw [actualVec,actualVec,inner_hilbertSchmidtVector_translate D.inner_levelRepresentation]
  rfl

end TrackA36.FixerPrice
