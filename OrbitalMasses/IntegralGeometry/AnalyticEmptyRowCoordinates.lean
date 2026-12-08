-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.IntegralGeometry.AnalyticLastLeftStep
import OrbitalMasses.IntegralGeometry.StructuralLeftIteration

/-! Removal of the literal empty coordinate in the zero-left tower.
Matrices, normal rows, semidirect groups, inducing subgroups, and characters
are all transported explicitly before comparing actual endomorphism spaces. -/
noncomputable section
namespace A32.AnalyticEmptyRowCoordinates
open Matrix A32.StructuralCharacters
open A32.AnalyticFullRowCharacter A32.AnalyticCoinductionTransport
open A32.AnalyticFourierInducedSupport A32.AnalyticLittleGroupStep
open scoped Classical BigOperators
variable {K J : Type*} [Field K] [Fintype J] [DecidableEq J]

/-- Delete the empty index in actual invertible matrices. -/
def emptyGL : GL (J ⊕ Fin 0) K ≃* GL J K :=
  Units.mapEquiv (Matrix.reindexRingEquiv K (Equiv.sumEmpty J (Fin 0))).toMulEquiv

/-- Literal matrix entries under the exhibited group isomorphism. -/
theorem emptyGL_entry (g : GL (J ⊕ Fin 0) K) (i j : J) :
    (emptyGL g).val i j = g.val (Sum.inl i) (Sum.inl j) := rfl

/-- Delete the empty coordinate in the normal row group. -/
def emptyRowsAdd : (J ⊕ Fin 0 → K) ≃+ (J → K) where
  toFun x j := x (Sum.inl j)
  invFun x := Sum.elim x Fin.elim0
  left_inv x := by funext i; cases i with | inl i => rfl | inr i => exact Fin.elim0 i
  right_inv _ := rfl
  map_add' _ _ := rfl

def emptyRows : Multiplicative (J ⊕ Fin 0 → K) ≃* Multiplicative (J → K) :=
  AddEquiv.toMultiplicative emptyRowsAdd

/-- The actual contragredient row actions agree under the coordinate deletion. -/
theorem emptyRows_action (g : GL (J ⊕ Fin 0) K) :
    (matrixRowAction g).trans emptyRows = emptyRows.trans (matrixRowAction (emptyGL g)) := by
  apply MulEquiv.ext
  intro a
  change (fun j => (a.toAdd ᵥ* g⁻¹.val) (Sum.inl j)) =
    ((fun j => a.toAdd (Sum.inl j)) ᵥ* (emptyGL g)⁻¹.val)
  funext j
  rw [← map_inv emptyGL]
  change (∑ i : J ⊕ Fin 0, a.toAdd i*g⁻¹.val i (Sum.inl j)) =
    ∑ i : J, a.toAdd (Sum.inl i)*(emptyGL g⁻¹).val i j
  rw [Fintype.sum_sum_type]
  have hz : (∑ i : Fin 0, a.toAdd (Sum.inr i)*g⁻¹.val (Sum.inr i) (Sum.inl j)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    exact Fin.elim0 i
  rw [hz,add_zero]
  apply Finset.sum_congr rfl
  intro i _
  rw [emptyGL_entry]

/-- Actual semidirect group coordinates with the empty index removed. -/
def emptyAmbient :
    (Multiplicative (J ⊕ Fin 0 → K) ⋊[matrixRowAction] GL (J ⊕ Fin 0) K) ≃*
    (Multiplicative (J → K) ⋊[matrixRowAction] GL J K) :=
  SemidirectProduct.congr emptyRows emptyGL emptyRows_action

/-- Literal block-unipotent membership under the empty-coordinate isomorphism. -/
theorem emptyGL_unitriangular (lev : J → ℕ) (g : GL (J ⊕ Fin 0) K) :
    emptyGL g ∈ New.unitriangular lev K ↔
      g ∈ New.unitriangular (leftBlockLevel (n := 0) lev) K := by
  constructor
  · intro h i j hij
    cases i with
    | inr i => exact Fin.elim0 i
    | inl i =>
      cases j with
      | inr j => exact Fin.elim0 j
      | inl j =>
        have hh := h i j (by simpa [leftBlockLevel] using hij)
        simpa [emptyGL_entry,Matrix.one_apply] using hh
  · intro h i j hij
    have hh := h (Sum.inl i) (Sum.inl j) (by simpa [leftBlockLevel] using hij)
    simpa [emptyGL_entry,Matrix.one_apply] using hh

/-- Exact original block subgroup isomorphism after deleting the empty index. -/
def emptyUnitriangular (lev : J → ℕ) :
    New.unitriangular (leftBlockLevel (n := 0) lev) K ≃* New.unitriangular lev K where
  toFun g := ⟨emptyGL g.val,(emptyGL_unitriangular lev g.val).2 g.property⟩
  invFun g := ⟨emptyGL.symm g.val,by
    apply (emptyGL_unitriangular lev _).1
    rw [MulEquiv.apply_symm_apply]
    exact g.property⟩
  left_inv g := by apply Subtype.ext; exact MulEquiv.symm_apply_apply _ _
  right_inv g := by apply Subtype.ext; exact MulEquiv.apply_symm_apply _ _
  map_mul' g h := Subtype.ext (map_mul emptyGL g.val h.val)

/-- Exact full-row subgroup correspondence, not a dimension or abstract equivalence premise. -/
theorem emptyFullRow_mem (lev : J → ℕ)
    (p : Multiplicative (J ⊕ Fin 0 → K) ⋊[matrixRowAction] GL (J ⊕ Fin 0) K) :
    emptyAmbient p ∈ fullRowH matrixRowAction (New.unitriangular lev K) ↔
    p ∈ fullRowH matrixRowAction (New.unitriangular (leftBlockLevel (n := 0) lev) K) :=
  emptyGL_unitriangular lev p.right

/-- Explicit isomorphism of the actual full-row inducing subgroups. -/
def emptyFullRow (lev : J → ℕ) :
    fullRowH (V := J ⊕ Fin 0 → K) (L := GL (J ⊕ Fin 0) K) matrixRowAction
      (New.unitriangular (leftBlockLevel (n := 0) lev) K) ≃*
    fullRowH (V := J → K) (L := GL J K) matrixRowAction (New.unitriangular lev K) where
  toFun p := ⟨emptyAmbient p.val,(emptyFullRow_mem lev p.val).2 p.property⟩
  invFun p := ⟨emptyAmbient.symm p.val,by
    apply (emptyFullRow_mem lev _).1
    rw [MulEquiv.apply_symm_apply]
    exact p.property⟩
  left_inv p := by apply Subtype.ext; exact MulEquiv.symm_apply_apply _ _
  right_inv p := by apply Subtype.ext; exact MulEquiv.apply_symm_apply _ _
  map_mul' p q := Subtype.ext (map_mul emptyAmbient p.val q.val)

omit [Fintype J] [DecidableEq J] in
/-- Exact inherited zero-level condition at the same original head. -/
theorem emptyHead_level (lev : J → ℕ) (j : J) (hj : lev j=0) :
    leftBlockLevel (n := 0) lev (Sum.inl j)=0 := by simpa [leftBlockLevel] using hj

/-- The original full-row character is unchanged after deleting the empty index. -/
theorem emptyFullRow_character (ψ : AddChar K ℂ) (lev : J → ℕ) (j : J) (hj : lev j=0)
    (d : K) (η : New.unitriangular lev K →* ℂˣ) :
    (minimalFullRowCharacter ψ lev j hj d η).comp (emptyFullRow lev).toMonoidHom =
    minimalFullRowCharacter ψ (leftBlockLevel (n := 0) lev) (Sum.inl j)
      (emptyHead_level lev j hj) d (η.comp (emptyUnitriangular lev).toMonoidHom) := by
  apply MonoidHom.ext
  intro p
  apply Units.ext
  rw [MonoidHom.comp_apply,minimalFullRowCharacter_apply,minimalFullRowCharacter_apply]
  rfl

variable [Fintype K]

/-- Actual End equivalence for removing the empty index from any minimum-head full-row stage. -/
def emptyMinimalEndEquiv (ψ : AddChar K ℂ) (lev : J → ℕ) (j : J) (hj : lev j=0)
    (d : K) (η : New.unitriangular lev K →* ℂˣ) :
    (minimalRowRepresentation ψ (leftBlockLevel (n := 0) lev) (Sum.inl j)
      (emptyHead_level lev j hj) d (η.comp (emptyUnitriangular lev).toMonoidHom)).IntertwiningMap
      (minimalRowRepresentation ψ (leftBlockLevel (n := 0) lev) (Sum.inl j)
        (emptyHead_level lev j hj) d (η.comp (emptyUnitriangular lev).toMonoidHom)) ≃ₗ[ℂ]
    (minimalRowRepresentation ψ lev j hj d η).IntertwiningMap
      (minimalRowRepresentation ψ lev j hj d η) := by
  let f := coindEndEquiv (emptyFullRow (K := K) lev) (emptyAmbient (K := K) (J := J))
    (fullRowH (V := J ⊕ Fin 0 → K) (L := GL (J ⊕ Fin 0) K) matrixRowAction
      (New.unitriangular (leftBlockLevel (n := 0) lev) K)).subtype
    (fullRowH (V := J → K) (L := GL J K) matrixRowAction (New.unitriangular lev K)).subtype
    (fun _ => rfl) (minimalFullRowCharacter ψ lev j hj d η)
  rw [emptyFullRow_character] at f
  exact f.symm

variable {E : Type*} [Fintype E]

omit [Fintype K] in
/-- The literal zero-stage weighted character is exactly the original edge
character pulled back under the exhibited empty-index isomorphism. -/
theorem zeroTowerCharacter (ψ : AddChar K ℂ) (lev : J → ℕ)
    (s t : E → J) (a : E → K) (h : ∀ e, lev (t e)=lev (s e)+1)
    (j : J) (hj : lev j=0) (c : ℕ → K) :
    leftTowerCharacter ψ lev s t a h j hj c 0 =
      (edgeCharacter ψ lev s t a h).comp (emptyUnitriangular lev).toMonoidHom := by
  apply MonoidHom.ext
  intro g
  apply Units.ext
  rfl

/-- Actual zero-left tower End identification, including the original full
row and every weighted edge in the inherited complement character. -/
def zeroTowerEndEquiv (ψ : AddChar K ℂ) (lev : J → ℕ)
    (s t : E → J) (a : E → K) (h : ∀ e, lev (t e)=lev (s e)+1)
    (j : J) (hj : lev j=0) (c : ℕ → K) :
    (leftTowerRepresentation ψ lev s t a h j hj c 0).IntertwiningMap
      (leftTowerRepresentation ψ lev s t a h j hj c 0) ≃ₗ[ℂ]
    (minimalRowRepresentation ψ lev j hj (c 0) (edgeCharacter ψ lev s t a h)).IntertwiningMap
      (minimalRowRepresentation ψ lev j hj (c 0) (edgeCharacter ψ lev s t a h)) := by
  unfold leftTowerRepresentation
  rw [zeroTowerCharacter]
  exact emptyMinimalEndEquiv ψ lev j hj (c 0) (edgeCharacter ψ lev s t a h)

end A32.AnalyticEmptyRowCoordinates
