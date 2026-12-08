-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.FourierAnalysis.StructuralActualHookPhase

/-! Exact nondegenerate middle pair and a splitting into its kernel and the
original terminal vector. This is algebraic normalization, not an estimate. -/
noncomputable section
namespace New.Filling
open NumberField Matrix Floors Finset
open scoped Classical BigOperators
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)
variable {K : Type} [Field K]

def a32MiddleFunctional : (𝔰.MiddleIndex → K) →ₗ[K] K where
  toFun x := ∑ t : 𝔰.MiddleIndex, x t * S.latticeMiddle K t (Sum.inr ())
  map_add' x y := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    ring

theorem a32MiddleFunctional_apply (x : 𝔰.MiddleIndex → K) :
    S.a32MiddleFunctional x = -x (Sum.inl 𝔰.k₀) - (S.N : K)*x (Sum.inr ()) := by
  simp [a32MiddleFunctional, latticeMiddle, latticeMiddleGram, Fintype.sum_sum_type,
    Matrix.fromBlocks, sub_eq_add_neg, mul_comm]

end New.Filling
