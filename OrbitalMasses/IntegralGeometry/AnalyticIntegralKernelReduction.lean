-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.IntegralGeometry.AnalyticFiniteKernelBound

/-! Concrete reduction modulo an ideal, retaining the integral Gram cokernel.
No saturation or freeness assertion about an adelic lattice is hidden here:
the matrices are explicit coordinates supplied by an actual basis. -/
noncomputable section
namespace A32.AnalyticFiniteKernel
open scoped Classical
variable {R : Type*} [CommRing R] (I : Ideal R)

/-- Coordinatewise quotient map on a finite free module. -/
def vectorReduction (r : ℕ) : (Fin r→R)→ₗ[R](Fin r→R⧸I) where
  toFun x i := Ideal.Quotient.mk I (x i)
  map_add' x y := by ext i;simp
  map_smul' c x := by ext i;simp [Algebra.smul_def]

theorem vectorReduction_surjective (r : ℕ) : Function.Surjective (vectorReduction I r) := by
  intro x
  choose y hy using fun i => Ideal.Quotient.mk_surjective (x i)
  exact ⟨y,funext hy⟩

/-- Literal compatibility of integral and reduced matrix multiplication. -/
theorem vectorReduction_comp (r : ℕ) (G : Matrix (Fin r) (Fin r) R) :
    (vectorReduction I r).comp G.mulVecLin =
      ((G.map (Ideal.Quotient.mk I)).mulVecLin.restrictScalars R).comp
        (vectorReduction I r) := by
  apply LinearMap.ext
  intro x
  funext i
  exact RingHom.map_mulVec (Ideal.Quotient.mk I) G x i

/-- Square Gram kernel modulo an ideal is bounded by the actual integral
cokernel. The finite cokernel hypothesis is explicit and can be supplied by
a determinant/index theorem over a DVR or the integral finite adeles. -/
theorem square_reduction_kernel_le (r : ℕ) (G : Matrix (Fin r) (Fin r) R)
    [Finite (R⧸I)] [Finite ((Fin r→R) ⧸ G.mulVecLin.range)] :
    Nat.card ((G.map (Ideal.Quotient.mk I)).mulVecLin.ker) ≤
      Nat.card ((Fin r→R) ⧸ G.mulVecLin.range) :=
  card_reduced_kernel_le G.mulVecLin
    ((G.map (Ideal.Quotient.mk I)).mulVecLin.restrictScalars R)
    (vectorReduction I r) (vectorReduction_comp I r G) (vectorReduction_surjective I r)

/-- Exact integral correction bound: modulo I, r constraints cost the
corank factor times the integral Gram-cokernel size. No saturation of the
column lattice of Y or unimodularity is assumed. -/
theorem correction_kernel_le {k r : ℕ} (A : Matrix (Fin r) (Fin k) R)
    (Y : Matrix (Fin k) (Fin r) R) (hr : r≤k) [Finite (R⧸I)]
    [Finite ((Fin r→R) ⧸ (A*Y).mulVecLin.range)] :
    Nat.card ((A.map (Ideal.Quotient.mk I)).mulVecLin.ker) ≤
      Nat.card (R⧸I)^(k-r) * Nat.card ((Fin r→R) ⧸ (A*Y).mulVecLin.range) := by
  have h := matrix_ker_le (A.map (Ideal.Quotient.mk I)) (Y.map (Ideal.Quotient.mk I)) hr
  have hm : (A*Y).map (Ideal.Quotient.mk I) =
      A.map (Ideal.Quotient.mk I)*Y.map (Ideal.Quotient.mk I) := Matrix.map_mul
  rw [← hm] at h
  exact h.trans (Nat.mul_le_mul_left _ (square_reduction_kernel_le I r (A*Y)))

end A32.AnalyticFiniteKernel
