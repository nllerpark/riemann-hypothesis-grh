import OrbitalMasses.FourierAnalysis.KrylovFourier
import OrbitalMasses.IntegralGeometry.AnalyticConjugacyTransfer

noncomputable section
namespace TrackA42.MatrixFourier
open Finset Matrix A32.StructuralFinite A32.AnalyticConjugacyTransfer
open scoped Classical
variable {K n : Type*} [Field K] [Fintype K] [Fintype n] [DecidableEq n]
variable (H : Subgroup (M n K)ˣ) [Fintype H]

def avg (f : M n K → ℂ) (X : M n K) : ℂ :=
  (Fintype.card H:ℂ)⁻¹ * ∑ g : H, f (ad g.val X)

/-- The nonnegative density includes the scalar |W| arising from the *unnormalized* Fourier transform. -/
def density (W : Submodule K (M n K)) (N Y : M n K) : ℝ :=
  (Fintype.card H:ℝ)⁻¹ * ∑ g : H, if cover W N (ad g.val Y) then (Nat.card W : ℝ) else 0

theorem avg_phase_transform (ψ : AddChar K ℂ) (hψ : ψ.IsPrimitive)
    (W : Submodule K (M n K)) (N Y : M n K) :
    ft ψ (avg H (phase ψ W N)) Y = (density H W N Y:ℂ) := by
  have h (f : M n K → ℂ) : ft ψ (avg H f) Y =
      (Fintype.card H:ℂ)⁻¹ * ∑ g : H, ft ψ f (ad g.val Y) := by
    calc _ = (Fintype.card H:ℂ)⁻¹ * ∑ g : H, ft ψ (fun X ↦ f (ad g.val X)) Y := by
            unfold ft avg
            simp only [mul_assoc,←mul_sum,sum_mul]
            rw [sum_comm]
         _ = _ := by simp_rw [ft_conjugate]
  rw [h]
  simp only [ft_phase ψ hψ,density,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast,
    Complex.ofReal_sum, apply_ite Complex.ofReal,Complex.ofReal_zero]

private theorem sum_on_units (f : M n K → ℝ) (hs : ∀ X, ¬ IsUnit (1+X) → f X = 0) :
    ∑ X, f X = ∑ g : (M n K)ˣ, f (g.val-1) := by
  classical
  let e (g : (M n K)ˣ) : M n K := g.val-1
  let T := univ.image e
  rw [←sum_subset (subset_univ T) (fun X _ hX ↦ hs X (by
    intro h
    apply hX
    exact mem_image.mpr ⟨h.unit,mem_univ _,by dsimp [e]; abel⟩))]
  apply sum_image
  intro g _ h _ hh
  exact Units.ext (sub_left_inj.mp hh)

/-- Physical squared energy of the given subgroup's conjugation mean equals
the normalized matrix-density collision. The input phase is checked only on GL;
the stated support property controls the remaining singular additive points. -/
theorem gl_collision (ψ : AddChar K ℂ) (hψ : ψ.IsPrimitive)
    (W : Submodule K (M n K)) (N : M n K) (f : (M n K)ˣ → ℂ)
    (hu : ∀ X ∈ W, IsUnit (1+X)) (hf : ∀ g : (M n K)ˣ, f g = phase ψ W N (g.val-1)) :
    countingEnergy (conjugacyAverage H f) =
       (∑ Y, density H W N Y ^ 2) / Fintype.card (M n K) := by
  classical
  have hsh (g x : (M n K)ˣ) : ad g (x.val-1) = (g*x*g⁻¹).val-1 := by
    simp [ad,mul_sub,sub_mul,mul_assoc]
  have hmean (x : (M n K)ˣ) : avg H (phase ψ W N) (x.val-1) = conjugacyAverage H f x := by
    unfold avg conjugacyAverage; simp_rw [hsh,←hf]
  have hzero (X : M n K) (hx : ¬IsUnit (1+X)) : avg H (phase ψ W N) X = 0 := by
    have zero_at (g : H) : phase ψ W N (ad g.val X) = 0 := by
      apply ite_eq_right
      intro hW
      obtain ⟨u,hu'⟩ := hu _ hW
      apply hx
      refine ⟨g.val⁻¹*u*g.val,?_⟩
      simp only [Units.val_mul,hu',ad,mul_add,add_mul,mul_one,one_mul,mul_assoc,
        Units.inv_mul,Units.inv_mul_cancel_left]
    simp [avg,zero_at]
  have hs := sum_on_units (fun X : M n K ↦ ‖avg H (phase ψ W N) X‖^2)
    (fun X hX ↦ by rw [hzero X hX]; simp)
  simp_rw [hmean] at hs
  have hp := parseval ψ hψ (avg H (phase ψ W N))
  simp_rw [avg_phase_transform H ψ hψ,Complex.norm_real,Real.norm_eq_abs,sq_abs] at hp
  rw [hs] at hp
  unfold countingEnergy
  apply (eq_div_iff (by exact_mod_cast Fintype.card_ne_zero (α:=M n K))).2
  rw [mul_comm]
  exact hp.symm

end TrackA42.MatrixFourier
