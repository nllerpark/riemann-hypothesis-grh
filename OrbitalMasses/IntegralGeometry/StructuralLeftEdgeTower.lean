-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Arithmetic.StructuralLeftCharacter

/-! An explicit arbitrary-length weighted left-edge family. The character
recursion is proved from the actual edge construction, never postulated. -/
noncomputable section
namespace A32.StructuralCharacters
open Matrix
open scoped Classical
variable {K I E : Type*} [Field K] [Fintype I] [DecidableEq I] [Fintype E]

def leftHead (j : I) : (n : ℕ) → I ⊕ Fin n
  | 0 => Sum.inl j
  | _n+1 => Sum.inr 0

omit [Fintype I] [DecidableEq I] in
theorem leftHead_level (base : I → ℕ) (j : I) (hj : base j=0) (n : ℕ) :
    leftBlockLevel base (leftHead j n)=0 := by
  cases n with
  | zero => simpa [leftBlockLevel,leftHead] using hj
  | succ n => rfl

def leftTowerEdges (E : Type*) : ℕ → Type _
  | 0 => E
  | n+1 => leftTowerEdges E n ⊕ Unit

instance leftTowerEdges_fintype (n : ℕ) : Fintype (leftTowerEdges E n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype E)
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (Fintype (leftTowerEdges E n ⊕ Unit))

def leftTowerSource (s : E → I) : (n : ℕ) → leftTowerEdges E n → I ⊕ Fin n
  | 0 => fun e => Sum.inl (s e)
  | n+1 => leftEdgeSource (leftTowerSource s n)

def leftTowerTarget (t : E → I) (j : I) : (n : ℕ) → leftTowerEdges E n → I ⊕ Fin n
  | 0 => fun e => Sum.inl (t e)
  | n+1 => leftEdgeTarget (leftTowerTarget t j n) (leftHead j n)

def leftTowerWeight (a : E → K) (c : ℕ → K) : (n : ℕ) → leftTowerEdges E n → K
  | 0 => a
  | n+1 => Sum.elim (leftTowerWeight a c n) (fun _ => c n)

omit [Fintype I] [DecidableEq I] [Fintype E] in
theorem leftTower_adjacent (base : I → ℕ) (s t : E → I)
    (h : ∀ e, base (t e)=base (s e)+1) (j : I) (hj : base j=0) (n : ℕ) :
    ∀ e, leftBlockLevel base (leftTowerTarget t j n e) =
      leftBlockLevel base (leftTowerSource s n e)+1 := by
  induction n with
  | zero =>
    intro e
    simpa [leftBlockLevel,leftTowerTarget,leftTowerSource] using h e
  | succ n ih =>
    exact leftExtendedEdges_adjacent base (leftTowerSource s n) (leftTowerTarget t j n)
      ih (leftHead j n) (leftHead_level base j hj n)

def leftTowerCharacter (ψ : AddChar K ℂ) (base : I → ℕ) (s t : E → I) (a : E → K)
    (h : ∀ e, base (t e)=base (s e)+1) (j : I) (hj : base j=0) (c : ℕ → K) (n : ℕ) :
    New.unitriangular (leftBlockLevel (n := n) base) K →* ℂˣ :=
  edgeCharacter ψ (leftBlockLevel base) (leftTowerSource s n) (leftTowerTarget t j n)
    (leftTowerWeight a c n) (leftTower_adjacent base s t h j hj n)

/-- Actual arbitrary-length phase recursion, derived from the explicit
weighted edge family and the literal subgroup equivalence. -/
theorem leftTowerCharacter_pullback (ψ : AddChar K ℂ) (base : I → ℕ) (s t : E → I) (a : E → K)
    (h : ∀ e, base (t e)=base (s e)+1) (j : I) (hj : base j=0) (c : ℕ → K) (n : ℕ) :
    (leftTowerCharacter ψ base s t a h j hj c (n+1)).comp
      (leftUnitriangularEquiv base).toMonoidHom =
    minimalFullRowCharacter ψ (leftBlockLevel base) (leftHead j n) (leftHead_level base j hj n)
      (c n) (leftTowerCharacter ψ base s t a h j hj c n) := by
  exact leftExtendedCharacter_pullback ψ base (leftTowerSource s n) (leftTowerTarget t j n)
    (leftTowerWeight a c n) (leftTower_adjacent base s t h j hj n)
    (leftHead j n) (leftHead_level base j hj n) (c n)

end A32.StructuralCharacters
