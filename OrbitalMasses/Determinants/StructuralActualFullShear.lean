-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Determinants.StructuralActualMiddle
import OrbitalMasses.OrbitalGeometry.AnalyticBlockNormalizer
import Mathlib.LinearAlgebra.Matrix.ElementaryRowOperations

/-! The actual middle normalization extended to the ENTIRE source GL group.
Full unitriangular support is preserved by a proved equal-level conjugation. -/
noncomputable section
namespace New.Filling
open NumberField Matrix Floors Finset
open scoped Classical BigOperators
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)
variable {K : Type} [Field K]

def a32FullMiddleShear : GL 𝔰.BesselIndex K :=
  Matrix.GeneralLinearGroup.transvection 𝔰.z (𝔰.indexX₀ 𝔰.k₀) (by simp [Shape.z,Shape.indexX₀])
    (-(S.N : K)⁻¹)

theorem a32FullMiddleShear_supported :
    A32.AnalyticBlockNormalizer.BlockSupported BesselIndex.level (S.a32FullMiddleShear (K := K)).val := by
  intro i j hij
  have hne : i ≠ j := by intro he; subst j; exact hij rfl
  change (1 + Matrix.single 𝔰.z (𝔰.indexX₀ 𝔰.k₀) (-(S.N : K)⁻¹)) i j = 0
  by_cases hi : i=𝔰.z
  · subst i
    by_cases hj : j=𝔰.indexX₀ 𝔰.k₀
    · subst j
      exact False.elim (hij rfl)
    · simp [Matrix.add_apply,hne,Ne.symm hj]
  · simp [Matrix.add_apply,hne,Ne.symm hi]

theorem a32FullMiddleShear_conjugate_mem_iff (s : GL 𝔰.BesselIndex K) :
    S.a32FullMiddleShear*s*(S.a32FullMiddleShear)⁻¹ ∈ unitriangular BesselIndex.level K ↔
      s ∈ unitriangular BesselIndex.level K :=
  A32.AnalyticBlockNormalizer.conjugate_mem_unitriangular_iff BesselIndex.level
    S.a32FullMiddleShear s S.a32FullMiddleShear_supported

theorem a32FullMiddleShear_conjugate_entry (s : GL 𝔰.BesselIndex K) (i j : 𝔰.BesselIndex)
    (hi : i ≠ 𝔰.z) (hj : j ≠ 𝔰.indexX₀ 𝔰.k₀) :
    (S.a32FullMiddleShear*s*(S.a32FullMiddleShear)⁻¹).val i j = s.val i j := by
  change (Matrix.transvection 𝔰.z (𝔰.indexX₀ 𝔰.k₀) (-(S.N : K)⁻¹) * s.val *
    Matrix.transvection 𝔰.z (𝔰.indexX₀ 𝔰.k₀) (-(-(S.N : K)⁻¹))) i j = _
  rw [Matrix.mul_transvection_apply_of_ne _ _ i j hj,
    Matrix.transvection_mul_apply_of_ne _ _ i j hi]

theorem a32FullMiddleShear_conjugate_terminal (s : GL 𝔰.BesselIndex K) (j : 𝔰.BesselIndex)
    (hj : j ≠ 𝔰.indexX₀ 𝔰.k₀) :
    (S.a32FullMiddleShear*s*(S.a32FullMiddleShear)⁻¹).val 𝔰.z j =
      s.val 𝔰.z j - (S.N : K)⁻¹*s.val (𝔰.indexX₀ 𝔰.k₀) j := by
  change (Matrix.transvection 𝔰.z (𝔰.indexX₀ 𝔰.k₀) (-(S.N : K)⁻¹) * s.val *
    Matrix.transvection 𝔰.z (𝔰.indexX₀ 𝔰.k₀) (-(-(S.N : K)⁻¹))) 𝔰.z j = _
  rw [Matrix.mul_transvection_apply_of_ne _ _ 𝔰.z j hj,Matrix.transvection_mul_apply_same]
  ring

end New.Filling
