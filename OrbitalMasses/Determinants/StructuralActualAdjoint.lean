-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Arithmetic.StructuralActualCharacter
import OrbitalMasses.IntegralGeometry.StructuralAdjacentInverse

/-! Actual inverse-adjoint entry identities.  These identify the right-hand
chain present in the original two-place additive phase. -/
noncomputable section
namespace New.Filling
open NumberField Matrix Floors IsHermitianUnit
open scoped Classical BigOperators
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)
variable {K : Type} [Field K]

theorem a32Gram_mul_invAdjoint (s : GL 𝔰.BesselIndex K) :
    (S.latticeMiddle K).splitGram * (S.invAdjoint s).val =
      (s⁻¹.val)ᵀ * (S.latticeMiddle K).splitGram := by
  let : StarRing K := starRingOfComm
  let j : GL 𝔰.BesselIndex K := (isUnit (J := (S.latticeMiddle K).splitGram)).unit
  have h : j * S.invAdjoint s = invTransposeGL s * j := by
    simp [invAdjoint, j, MulAut.mul_apply, mul_assoc]
  have hv := congrArg Units.val h
  simpa only [Units.val_mul, j, IsUnit.unit_spec, invTransposeGL_apply, transposeGL] using hv

theorem a32InvAdjoint_left_left (s : GL 𝔰.BesselIndex K) (a b : Fin 𝔰.ϱ) :
    S.invAdjoint s (Sum.inl a) (Sum.inl b) = s⁻¹ (eStar b) (eStar a) := by
  have h := congrArg (fun M : Matrix 𝔰.BesselIndex 𝔰.BesselIndex K =>
    M (eStar a) (Sum.inl b)) (S.a32Gram_mul_invAdjoint s)
  simpa [splitGram, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] using h

theorem a32InvAdjoint_left_middle (s : GL 𝔰.BesselIndex K)
    (a : Fin 𝔰.ϱ) (z : 𝔰.MiddleIndex) :
    S.invAdjoint s (Sum.inl a) (Sum.inr (Sum.inl z)) =
      ∑ t : 𝔰.MiddleIndex, s⁻¹ (Sum.inr (Sum.inl t)) (eStar a) * S.latticeMiddle K t z := by
  have h := congrArg (fun M : Matrix 𝔰.BesselIndex 𝔰.BesselIndex K =>
    M (eStar a) (Sum.inr (Sum.inl z))) (S.a32Gram_mul_invAdjoint s)
  simpa [splitGram, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] using h

/-- Adjacent entries of an actual block-unipotent matrix change sign on inversion. -/
theorem a32Unitriangular_inverse_adjacent (s : GL 𝔰.BesselIndex K)
    (hs : s ∈ unitriangular BesselIndex.level K) (a b : 𝔰.BesselIndex)
    (hab : BesselIndex.level b = BesselIndex.level a + 1) :
    s⁻¹ a b = -s a b := by
  apply A32.StructuralAdjacent.inverse_adjacent_entry BesselIndex.level s.val s⁻¹.val
    s.mul_inv
  · intro x y hxy
    simpa only [Matrix.one_apply] using hs x y hxy
  · intro x y hxy
    simpa only [Matrix.one_apply] using (inv_mem hs : s⁻¹ ∈ unitriangular BesselIndex.level K) x y hxy
  · exact hab

/-- The inverse-adjoint left chain becomes the negative right chain. -/
theorem a32InvAdjoint_adjacent_left (s : GL 𝔰.BesselIndex K)
    (hs : s ∈ unitriangular BesselIndex.level K) (a b : Fin 𝔰.ϱ)
    (hab : b.val = a.val+1) :
    S.invAdjoint s (Sum.inl a) (Sum.inl b) = -s (eStar b) (eStar a) := by
  rw [S.a32InvAdjoint_left_left]
  apply a32Unitriangular_inverse_adjacent s hs
  change 2*𝔰.ϱ-a.val = 2*𝔰.ϱ-b.val+1
  omega

/-- At the middle junction, the right chain has exactly the Gram-column
functional; there is no factor two or unspecified normalization. -/
theorem a32InvAdjoint_terminal (s : GL 𝔰.BesselIndex K)
    (hs : s ∈ unitriangular BesselIndex.level K) (a : Fin 𝔰.ϱ)
    (ha : a.val+1=𝔰.ϱ) (z : 𝔰.MiddleIndex) :
    S.invAdjoint s (Sum.inl a) (Sum.inr (Sum.inl z)) =
      -(∑ t : 𝔰.MiddleIndex, s (Sum.inr (Sum.inl t)) (eStar a) * S.latticeMiddle K t z) := by
  rw [S.a32InvAdjoint_left_middle, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro t _
  rw [a32Unitriangular_inverse_adjacent s hs]
  · ring
  · change 2*𝔰.ϱ-a.val = 𝔰.ϱ+1
    omega

end New.Filling
