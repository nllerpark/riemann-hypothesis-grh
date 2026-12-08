-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import New.Spanning.Unfolding.Climbing
import Mathlib.FieldTheory.Finiteness

/-! Canonical coordinate prefixes and exact counts of nonzero kernel vectors. -/
noncomputable section
namespace A32.StructuralPrefix
open Matrix New Finset
open scoped Classical
variable {K : Type*} [Field K]

def prefixEmbedding {l n : ℕ} (hl : l ≤ n) : (Fin l → K) →ₗ[K] (Fin n → K) :=
  (inclMatrix K (Fin.castLE hl)).mulVecLin

theorem prefixEmbedding_coord {l n : ℕ} (hl : l ≤ n) (v : Fin l → K) (a : Fin l) :
    prefixEmbedding hl v (Fin.castLE hl a) = v a := by
  simp [prefixEmbedding, inclMatrix, Matrix.mulVec, dotProduct, Matrix.one_apply]

theorem prefixEmbedding_injective {l n : ℕ} (hl : l ≤ n) :
    Function.Injective (prefixEmbedding (K := K) hl) := by
  intro a b h
  ext i
  have he := congrFun h (Fin.castLE hl i)
  simpa only [prefixEmbedding_coord] using he

theorem prefixEmbedding_ne_zero {l n : ℕ} (hl : l ≤ n) {v : Fin l → K} :
    prefixEmbedding hl v ≠ 0 ↔ v ≠ 0 :=
  map_ne_zero_iff _ (prefixEmbedding_injective hl)

section Count
variable [Fintype K] {l : ℕ} {V : Type*} [AddCommGroup V] [Module K V]

/-- The original nonzero coordinate vectors are in bijection with the nonzero
vectors of the actual kernel, without projectivizing or changing normalization. -/
def nonzeroKernelEquiv (F : (Fin l → K) →ₗ[K] V) :
    {v : Fin l → K // v ≠ 0 ∧ F v = 0} ≃ {v : LinearMap.ker F // v ≠ 0} where
  toFun v := ⟨⟨v.val,LinearMap.mem_ker.mpr v.property.2⟩,fun h =>
    v.property.1 (congrArg Subtype.val h)⟩
  invFun v := ⟨v.val.val,⟨fun h => v.property (Subtype.ext h),
    LinearMap.mem_ker.mp v.val.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_nonzero_kernel (F : (Fin l → K) →ₗ[K] V) :
    Nat.card {v : Fin l → K // v ≠ 0 ∧ F v = 0} =
      Fintype.card K ^ Module.finrank K (LinearMap.ker F) - 1 := by
  let : Fintype (LinearMap.ker F) := Fintype.ofFinite _
  rw [Nat.card_congr (nonzeroKernelEquiv F),Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl,Module.card_eq_pow_finrank (K := K)]
  simp

end Count
end A32.StructuralPrefix
