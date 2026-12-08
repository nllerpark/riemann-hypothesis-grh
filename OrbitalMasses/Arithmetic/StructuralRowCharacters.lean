-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import Mathlib

/-! Exact parametrization of ALL finite row characters by a primitive additive
phase, and exact restrictions to coordinate row subspaces. -/
noncomputable section
namespace A32.StructuralCharacters
open Finset Matrix
open scoped Classical BigOperators
variable {K I : Type*} [CommRing K] [Fintype I]

def dotChar (ψ : AddChar K ℂ) (v : I → K) : AddChar (I → K) ℂ where
  toFun x := ψ (∑ i, v i*x i)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by simp [mul_add,Finset.sum_add_distrib,AddChar.map_add_eq_mul]

theorem dotChar_single [DecidableEq I] (ψ : AddChar K ℂ) (v : I → K) (i : I) (a : K) :
    dotChar ψ v (Pi.single i a) = ψ (v i*a) := by
  simp [dotChar,Pi.single_apply,Finset.sum_ite_eq']

theorem dotChar_injective (ψ : AddChar K ℂ) (hψ : ψ.IsPrimitive) :
    Function.Injective (dotChar (I := I) ψ) := by
  intro v w h
  funext i
  apply AddChar.to_mulShift_inj_of_isPrimitive hψ
  ext a
  have he := congrArg (fun ω : AddChar (I → K) ℂ => ω (Pi.single i a)) h
  simpa only [dotChar_single,AddChar.mulShift_apply] using he

/-- Finite Pontryagin duality supplies equality of cardinalities; primitive
phase injectivity then proves SURJECTIVITY onto all actual additive characters. -/
theorem dotChar_bijective [Fintype K] (ψ : AddChar K ℂ) (hψ : ψ.IsPrimitive) :
    Function.Bijective (dotChar (I := I) ψ) := by
  exact (Fintype.bijective_iff_injective_and_card _).2
    ⟨dotChar_injective ψ hψ,AddChar.card_eq.symm⟩

/-- Character covariance is exactly the ordinary row/column matrix pairing.
No estimate or replacement of a matrix coefficient by a character is involved. -/
theorem dotChar_matrix_pairing [DecidableEq I] (ψ : AddChar K ℂ)
    (M : Matrix I I K) (v x : I → K) :
    dotChar ψ (M *ᵥ v) x = dotChar ψ v (x ᵥ* M) := by
  change ψ ((M *ᵥ v) ⬝ᵥ x) = ψ (v ⬝ᵥ (x ᵥ* M))
  congr 1
  rw [dotProduct_comm,Matrix.dotProduct_mulVec,dotProduct_comm]

end A32.StructuralCharacters
