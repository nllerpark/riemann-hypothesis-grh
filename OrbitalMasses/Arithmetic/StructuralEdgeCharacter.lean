-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Arithmetic.StructuralRightChainCharacter

/-! Exact weighted adjacent-edge characters on arbitrary block-unitriangular
subgroups. Every coefficient and orientation is explicit. -/
noncomputable section
namespace A32.StructuralCharacters
open Matrix Finset
open scoped Classical BigOperators
variable {K J E : Type*} [Field K] [Fintype J] [DecidableEq J] [Fintype E]

/-- Any weighted family of adjacent block entries gives a genuine additive
phase homomorphism on the actual unitriangular group. -/
def edgeRoot (lev : J → ℕ) (s t : E → J) (c : E → K)
    (h : ∀ e, lev (t e)=lev (s e)+1) : New.unitriangular lev K →* Multiplicative K where
  toFun g := Multiplicative.ofAdd (∑ e, c e*g.val (s e) (t e))
  map_one' := by
    change (∑ e, c e*(1 : Matrix J J K) (s e) (t e)) = 0
    apply Finset.sum_eq_zero
    intro e _
    have he : s e ≠ t e := by intro hh; have := h e; rw [hh] at this; omega
    simp [he]
  map_mul' g h' := by
    change (∑ e, c e*(g*h').val (s e) (t e)) = _+_
    simp_rw [unitriangular_adjacent_mul lev g h' _ _ (h _),mul_add]
    exact Finset.sum_add_distrib

def edgeCharacter (ψ : AddChar K ℂ) (lev : J → ℕ) (s t : E → J) (c : E → K)
    (h : ∀ e, lev (t e)=lev (s e)+1) : New.unitriangular lev K →* ℂˣ :=
  ψ.toMonoidHom.toHomUnits.comp (edgeRoot lev s t c h)


end A32.StructuralCharacters
