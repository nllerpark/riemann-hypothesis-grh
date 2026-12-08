-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.IntegralGeometry.StructuralBlockRecursion

/-! The actual vector-mirabolic group, its explicit parameterization, and exact
finite cardinality. No representation-theoretic dimension is assumed. -/
noncomputable section
namespace A32.StructuralAffine
variable {K Z : Type*} [Field K] [AddCommGroup Z] [Module K Z]

def vectorMirabolic : Subgroup ((K × Z) ≃ₗ[K] (K × Z)) where
  carrier := {d | d (1,0) = (1,0)}
  one_mem' := rfl
  mul_mem' {a b} ha hb := by change a (b (1,0)) = (1,0); rw [hb,ha]
  inv_mem' := symm_fixes_first _

/-- Exact parameterization by a row and an invertible tail matrix. -/
def vectorMirabolicEquiv : vectorMirabolic (K := K) (Z := Z) ≃
    (Z →ₗ[K] K) × (Z ≃ₗ[K] Z) where
  toFun d := (firstRow d.val, tailEquiv d.val d.property)
  invFun p := ⟨upperBlock p.1 p.2, by change upperBlock p.1 p.2 (1,0) = (1,0); simp⟩
  left_inv d := by
    apply Subtype.ext
    exact (upperBlock_reconstruct d.val d.property).symm
  right_inv p := by
    apply Prod.ext
    · apply LinearMap.ext
      intro z
      simp [firstRow]
    · apply LinearEquiv.ext
      intro z
      simp [tailEquiv, tailMap]

/-- The parameterization counts the concrete subgroup; it is not a formal
recurrence with the desired count assumed. -/
theorem card_vectorMirabolic [Finite K] [Finite Z] :
    Nat.card (vectorMirabolic (K := K) (Z := Z)) =
      Nat.card (Z →ₗ[K] K) * Nat.card (Z ≃ₗ[K] Z) := by
  rw [Nat.card_congr vectorMirabolicEquiv, Nat.card_prod]

theorem card_vectorMirabolic_rank [Fintype K] [Fintype Z] [FiniteDimensional K Z] :
    Nat.card (vectorMirabolic (K := K) (Z := Z)) =
      Fintype.card K ^ Module.finrank K Z * Nat.card (Z ≃ₗ[K] Z) := by
  let : Finite (Z →ₗ[K] K) := Finite.of_injective
    (fun f : Z →ₗ[K] K => (f : Z → K)) DFunLike.coe_injective
  let : Fintype (Z →ₗ[K] K) := Fintype.ofFinite _
  rw [card_vectorMirabolic, Nat.card_eq_fintype_card,
    Module.card_eq_pow_finrank (K := K), Module.finrank_linearMap_self]

end A32.StructuralAffine
