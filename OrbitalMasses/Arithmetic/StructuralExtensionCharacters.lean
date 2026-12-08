-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Arithmetic.StructuralRowCharacters

/-! All additive characters extending a prescribed right-row character form
exactly the vector-parameterized affine set used by the M1 shear orbit. -/
noncomputable section
namespace A32.StructuralCharacters
open Finset
open scoped Classical BigOperators
variable {K I J : Type*} [CommRing K] [Fintype I] [Fintype J]

theorem dotChar_right_restriction (ψ : AddChar K ℂ) (v : I ⊕ J → K) (y : J → K) :
    dotChar ψ v (Sum.elim 0 y) = dotChar ψ (fun j => v (Sum.inr j)) y := by
  simp [dotChar,Fintype.sum_sum_type]

theorem extends_right_iff (ψ : AddChar K ℂ) (hψ : ψ.IsPrimitive)
    (c : J → K) (v : I ⊕ J → K) :
    (∀ y : J → K, dotChar ψ v (Sum.elim 0 y)=dotChar ψ c y) ↔
      ∀ j, v (Sum.inr j)=c j := by
  simp only [dotChar_right_restriction]
  constructor
  · intro h
    have he : dotChar ψ (fun j => v (Sum.inr j)) = dotChar ψ c := by ext y; exact h y
    exact fun j => congrFun (dotChar_injective ψ hψ he) j
  · intro h y
    rw [funext h]

/-- Every actual extending character has one and only one free W-coordinate
vector. This proves the missing surjectivity from vector labels to characters. -/
theorem existsUnique_extension_parameters [Fintype K] (ψ : AddChar K ℂ)
    (hψ : ψ.IsPrimitive) (c : J → K) (ω : AddChar (I ⊕ J → K) ℂ)
    (hω : ∀ y : J → K, ω (Sum.elim 0 y)=dotChar ψ c y) :
    ∃! a : I → K, ω=dotChar ψ (Sum.elim a c) := by
  obtain ⟨v,rfl⟩ := (dotChar_bijective ψ hψ).surjective ω
  have hv := (extends_right_iff ψ hψ c v).1 hω
  refine ⟨fun i => v (Sum.inl i), ?_, ?_⟩
  · congr 1
    funext j
    cases j with
    | inl i => rfl
    | inr j => exact hv j
  · intro a ha
    have he := dotChar_injective ψ hψ ha
    funext i
    exact (congrFun he (Sum.inl i)).symm

end A32.StructuralCharacters
