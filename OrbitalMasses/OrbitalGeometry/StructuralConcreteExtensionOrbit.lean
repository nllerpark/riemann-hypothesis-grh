-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Arithmetic.StructuralExtensionCharacters
import OrbitalMasses.IntegralGeometry.StructuralMatrixRowAction
import Lib.General.Groups.BesselGroups

/-! Actual GL shears prove transitivity on the COMPLETE additive-character
extension set. This closes the vector-versus-character quantifier bridge. -/
noncomputable section
namespace A32.StructuralCharacters
open Matrix Finset
open scoped Classical BigOperators
variable {K I J : Type*} [CommRing K] [Fintype I] [DecidableEq I]
variable [Fintype J] [DecidableEq J]

def columnBlock (j : J) (u : I → K) : Matrix I J K := fun i a => if a=j then u i else 0

def columnShearGL (j : J) (u : I → K) : GL (I ⊕ J) K :=
  ⟨Matrix.fromBlocks 1 (columnBlock j u) 0 1,
    Matrix.fromBlocks 1 (-columnBlock j u) 0 1,
    by simp [Matrix.fromBlocks_multiply],
    by simp [Matrix.fromBlocks_multiply]⟩

theorem columnShearGL_action (j : J) (u x : I → K) (c : K) :
    (columnShearGL j u).val *ᵥ Sum.elim x (Pi.single j c) =
      Sum.elim (x+c • u) (Pi.single j c) := by
  ext a
  cases a with
  | inl i =>
    simp [columnShearGL,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,columnBlock,
      Matrix.fromBlocks,Matrix.one_apply,ite_mul,Pi.smul_apply,mul_comm]
  | inr a =>
    simp [columnShearGL,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,
      Matrix.fromBlocks,Matrix.one_apply]

def rightBlockLevel {n : ℕ} : I ⊕ Fin n → ℕ := Sum.elim (fun _ => 0) (fun a => a.val+1)

theorem columnShearGL_mem {n : ℕ} (j : Fin n) (u : I → K) :
    columnShearGL j u ∈ New.unitriangular (rightBlockLevel (I := I)) K := by
  intro a b hab
  rcases a with a | a <;> rcases b with b | b
  · simp [columnShearGL,Matrix.fromBlocks,Matrix.one_apply]
  · change b.val+1 ≤ 0 at hab
    omega
  · simp [columnShearGL,Matrix.fromBlocks]
  · simp [columnShearGL,Matrix.fromBlocks,Matrix.one_apply]

/-- Every extending additive character is an actual GL-shear translate of the
reference character, inside the concrete upper-block unipotent complement. -/
theorem actual_extension_transitive {F : Type*} [Field F] [Fintype F]
    (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive) {n : ℕ} (j : Fin n)
    (c : F) (hc : c ≠ 0)
    (ω : AddChar (I ⊕ Fin n → F) ℂ)
    (hω : ∀ y : Fin n → F, ω (Sum.elim 0 y)=dotChar ψ (Pi.single j c) y) :
    ∃ b : New.unitriangular (rightBlockLevel (I := I) (n := n)) F,
      (dotChar ψ (Sum.elim 0 (Pi.single j c))).compAddMonoidHom
        (rowActionAdd b.val).symm.toAddMonoidHom = ω := by
  obtain ⟨a,ha,-⟩ := existsUnique_extension_parameters ψ hψ (Pi.single j c) ω hω
  let u : I → F := c⁻¹ • a
  refine ⟨⟨columnShearGL j u,columnShearGL_mem j u⟩, ?_⟩
  rw [matrixRow_transport,columnShearGL_action]
  have hu : (0 : I → F)+c • u=a := by simp [u,smul_smul,hc]
  rw [hu]
  exact ha.symm

end A32.StructuralCharacters
