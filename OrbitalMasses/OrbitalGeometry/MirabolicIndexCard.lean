-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.OrbitalGeometry.StructuralMirabolicBudget
import OrbitalMasses.IntegralGeometry.AnalyticMatrixLittleGroup

/-! Exact finite group orders for arbitrary coordinate index types, including
the actual small endpoint and the original hook ambient rank. -/
noncomputable section
namespace A32.MirabolicIndexCard
open Matrix A32.StructuralAffine A32.StructuralCharacters A32.StructuralCounting
open A32.AnalyticMatrixLittleGroup A32.StructuralHook
open scoped Classical
variable {K I : Type*} [Field K] [Fintype K] [Fintype I]

theorem card_index_mirabolic :
    Nat.card (vectorMirabolic (K := K) (Z := I → K)) =
      Nat.card (vectorMirabolic (K := K) (Z := Fin (Fintype.card I) → K)) := by
  let e : (I → K) ≃ₗ[K] (Fin (Fintype.card I) → K) :=
    LinearEquiv.funCongrLeft K K (Fintype.equivFin I).symm
  have ha := Nat.card_congr (linearConjugation e).toEquiv
  rw [card_vectorMirabolic_rank,Module.finrank_fintype_fun_eq_card,
    card_vectorMirabolic_rank,Module.finrank_fintype_fun_eq_card,Fintype.card_fin,ha]

theorem real_index_mirabolic :
    (Nat.card (vectorMirabolic (K := K) (Z := I → K)) : ℝ) =
      mirabolicOrder (Fintype.card K : ℝ) (Fintype.card I) := by
  rw [card_index_mirabolic,real_mirabolic_order]
  rfl

theorem endpoint_card :
    Nat.card (vectorMirabolic (K := K) (Z := I ⊕ Fin 0 → K)) =
      Nat.card (vectorMirabolic (K := K) (Z := Fin (Fintype.card I) → K)) := by
  have h : (Nat.card (vectorMirabolic (K := K) (Z := I ⊕ Fin 0 → K)) : ℝ) =
      Nat.card (vectorMirabolic (K := K) (Z := Fin (Fintype.card I) → K)) := by
    rw [real_index_mirabolic,real_index_mirabolic]
    simp
  exact_mod_cast h


/-- Exact cardinal simplification for the entire actual hook row space. -/
theorem hook_row_card (𝔰 : New.Shape) (hh : 1 ≤ 𝔰.ϱ) :
    Fintype.card ((𝔰.κ ⊕ Fin (𝔰.ϱ+1)) ⊕ Fin (𝔰.ϱ-1)) = 𝔰.k+2*𝔰.ϱ := by
  simp only [Fintype.card_sum,Fintype.card_fin,New.Shape.k]
  omega

/-- Literal source-index version of the finite central-energy cardinal ratio.
This does not assume or supply the representation endomorphism count. -/
theorem actual_hook_ratio (𝔰 : New.Shape) (hh : 1 ≤ 𝔰.ϱ) :
    ((Nat.card (New.unitriangular (New.BesselIndex.level (ϱ := 𝔰.ϱ)
      (μ := 𝔰.MiddleIndex)) K) : ℝ)^2 *
      Nat.card (vectorMirabolic (K := K) (Z := 𝔰.κ ⊕ Fin 0 → K)) /
      Nat.card (vectorMirabolic (K := K)
        (Z := ((𝔰.κ ⊕ Fin (𝔰.ϱ+1)) ⊕ Fin (𝔰.ϱ-1)) → K))) - 1 ≤
      4*(Fintype.card K : ℝ)⁻¹^(𝔰.k+1) := by
  rw [endpoint_card,card_index_mirabolic (I := (𝔰.κ ⊕ Fin (𝔰.ϱ+1)) ⊕ Fin (𝔰.ϱ-1)),
    hook_row_card 𝔰 hh]
  exact concrete_bessel_group_ratio_error 𝔰 K

end A32.MirabolicIndexCard
