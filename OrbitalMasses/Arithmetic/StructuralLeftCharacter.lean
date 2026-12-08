-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.IntegralGeometry.StructuralLeftGroup
import OrbitalMasses.IntegralGeometry.StructuralLeftEdgeExtension

/-! The exact full-row character at a minimum coordinate, and the actual
weighted-edge character pullback under the left subgroup equivalence. -/
set_option maxHeartbeats 800000
noncomputable section
namespace A32.StructuralCharacters
open Matrix A32.AnalyticFullRowCharacter A32.AnalyticFourierOrbit
open scoped Classical BigOperators
variable {K J : Type*} [Field K] [Fintype J] [DecidableEq J]

theorem minimalRow_invariant (ψ : AddChar K ℂ) (lev : J → ℕ)
    (j : J) (hj : lev j=0) (c : K) (g : New.unitriangular lev K) :
    transportCharacter (additiveAction matrixRowAction g.val) (dotChar ψ (Pi.single j c)) =
      dotChar ψ (Pi.single j c) := by
  rw [A32.AnalyticMatrixLittleGroup.transport_dotChar,unitriangular_minimal_vector lev g j hj]

def minimalFullRowCharacter (ψ : AddChar K ℂ) (lev : J → ℕ)
    (j : J) (hj : lev j=0) (c : K) (η : New.unitriangular lev K →* ℂˣ) :
    fullRowH (V := J → K) (L := GL J K) matrixRowAction (New.unitriangular lev K) →* ℂˣ :=
  fullRowCharacter (V := J → K) (L := GL J K) matrixRowAction (New.unitriangular lev K) (dotChar ψ (Pi.single j c))
    (minimalRow_invariant ψ lev j hj c) η

theorem minimalFullRowCharacter_apply (ψ : AddChar K ℂ) (lev : J → ℕ)
    (j : J) (hj : lev j=0) (c : K) (η : New.unitriangular lev K →* ℂˣ)
    (p : fullRowH (V := J → K) (L := GL J K) matrixRowAction (New.unitriangular lev K)) :
    (minimalFullRowCharacter ψ lev j hj c η p : ℂ) =
      ψ (c*p.val.left.toAdd j)*(η ⟨p.val.right,p.property⟩ : ℂ) := by
  rw [minimalFullRowCharacter,fullRowCharacter_apply]
  congr 1
  simp [dotChar,Pi.single_apply,ite_mul]

variable {I E : Type*} [Fintype I] [DecidableEq I] [Fintype E] {n : ℕ}

/-- Equality of genuine group characters, not only scalar phase expressions. -/
theorem leftExtendedCharacter_pullback (ψ : AddChar K ℂ)
    (base : I → ℕ) (s t : E → I ⊕ Fin n) (a : E → K)
    (h : ∀ e, leftBlockLevel base (t e)=leftBlockLevel base (s e)+1)
    (j : I ⊕ Fin n) (hj : leftBlockLevel base j=0) (c : K) :
    (edgeCharacter ψ (leftBlockLevel base) (leftEdgeSource s) (leftEdgeTarget t j)
      (Sum.elim a (fun _ => c)) (leftExtendedEdges_adjacent base s t h j hj)).comp
      (leftUnitriangularEquiv base).toMonoidHom =
    minimalFullRowCharacter ψ (leftBlockLevel base) j hj c (edgeCharacter ψ (leftBlockLevel base) s t a h) := by
  apply MonoidHom.ext
  intro p
  apply Units.ext
  rw [MonoidHom.comp_apply,minimalFullRowCharacter_apply]
  exact leftExtendedCharacter_reassembly ψ base s t a h j hj c p.val p.property

end A32.StructuralCharacters
