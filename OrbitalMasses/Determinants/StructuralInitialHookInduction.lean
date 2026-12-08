-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.IntegralGeometry.StructuralLeftIteration

/-! The initial first-left stabilizer and its literal hook subgroup. This
binds the finite coinduced model to an actual subgroup of the full GL group. -/
noncomputable section
namespace A32.StructuralCharacters
open Matrix A32.AnalyticFourierIntertwiners A32.AnalyticCoinductionTransport
open A32.AnalyticFourierInducedSupport A32.AnalyticLittleGroupStep
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I] {n : ℕ}

abbrev initialHookP (ψ : AddChar K ℂ) : Subgroup (GL (I ⊕ Fin (n+1)) K) :=
  littleGroup matrixRowAction (dotChar ψ (Pi.single (Sum.inr (0 : Fin (n+1))) 1 : I ⊕ Fin (n+1) → K))

abbrev initialHookU (base : I → ℕ) (ψ : AddChar K ℂ) : Subgroup (initialHookP (I := I) (n := n) ψ) :=
  (New.unitriangular (leftBlockLevel (n := n+1) base) K).comap (initialHookP ψ).subtype

def initialHookCharacter (base : I → ℕ) (ψ : AddChar K ℂ)
    (η : New.unitriangular (leftBlockLevel (n := n+1) base) K →* ℂˣ) :
    initialHookU (n := n) base ψ →* ℂˣ where
  toFun p := η ⟨p.val.val,p.property⟩
  map_one' := η.map_one
  map_mul' p q := η.map_mul ⟨p.val.val,p.property⟩ ⟨q.val.val,q.property⟩

def initialHookSubgroupEquiv (base : I → ℕ) (ψ : AddChar K ℂ) (hψ : ψ.IsPrimitive) :
    LeftRowH (K := K) (n := n) base ≃* initialHookU (n := n) base ψ :=
  leftIterationSubgroupEquiv base ψ hψ 1 one_ne_zero

theorem initialHookCharacter_pullback (base : I → ℕ) (ψ : AddChar K ℂ) (hψ : ψ.IsPrimitive)
    (η : New.unitriangular (leftBlockLevel (n := n+1) base) K →* ℂˣ) :
    (initialHookCharacter base ψ η).comp (initialHookSubgroupEquiv base ψ hψ).toMonoidHom =
      η.comp (leftUnitriangularEquiv base).toMonoidHom := by
  apply MonoidHom.ext
  intro p
  rfl

variable [Fintype K]

abbrev initialHookRepresentation (base : I → ℕ) (ψ : AddChar K ℂ)
    (η : New.unitriangular (leftBlockLevel (n := n+1) base) K →* ℂˣ) :=
  Representation.coind (initialHookU (n := n) base ψ).subtype (scalarRepresentation (initialHookCharacter base ψ η))

/-- Coordinate transport of the actual initial hook induction, before any
Fourier step. The character is the literal restriction of the original U
character to the same subgroup inside the first-vector stabilizer. -/
def initialHookEndEquiv (base : I → ℕ) (ψ : AddChar K ℂ) (hψ : ψ.IsPrimitive)
    (η : New.unitriangular (leftBlockLevel (n := n+1) base) K →* ℂˣ) :
    (initialHookRepresentation base ψ η).IntertwiningMap (initialHookRepresentation base ψ η) ≃ₗ[ℂ]
      (leftPulledRepresentation base η).IntertwiningMap (leftPulledRepresentation base η) := by
  let a := initialHookSubgroupEquiv (n := n) base ψ hψ
  let e := leftIterationAmbientEquiv (I := I) (n := n) ψ hψ 1 one_ne_zero
  let f := coindEndEquiv a e (LeftRowH (K := K) (n := n) base).subtype
    (initialHookU (n := n) base ψ).subtype (fun _ => rfl) (initialHookCharacter base ψ η)
  have hh : (initialHookCharacter base ψ η).comp a.toMonoidHom =
      η.comp (leftUnitriangularEquiv base).toMonoidHom := initialHookCharacter_pullback base ψ hψ η
  rw [hh] at f
  exact f

variable {E : Type*} [Fintype E]

omit [Fintype K] in
theorem initialTowerEnd_finrank (ψ : AddChar K ℂ) (hψ : ψ.IsPrimitive) (base : I → ℕ)
    (s t : E → I) (a : E → K) (h : ∀ e, base (t e)=base (s e)+1)
    (j : I) (hj : base j=0) (c : ℕ → K) (n : ℕ) :
    Module.finrank ℂ
      ((initialHookRepresentation base ψ (leftTowerCharacter ψ base s t a h j hj c (n+1))).IntertwiningMap
        (initialHookRepresentation base ψ (leftTowerCharacter ψ base s t a h j hj c (n+1)))) =
    Module.finrank ℂ ((leftTowerRepresentation ψ base s t a h j hj c n).IntertwiningMap
      (leftTowerRepresentation ψ base s t a h j hj c n)) := by
  have hh := (initialHookEndEquiv base ψ hψ (leftTowerCharacter ψ base s t a h j hj c (n+1))).finrank_eq
  let F : (LeftRowH (K := K) (n := n) base →* ℂˣ) → ℕ := fun χ =>
    Module.finrank ℂ ((fullInducedRepresentation (V := I ⊕ Fin n → K) (L := GL (I ⊕ Fin n) K)
      matrixRowAction (LeftRowH (K := K) (n := n) base) χ).IntertwiningMap
      (fullInducedRepresentation (V := I ⊕ Fin n → K) (L := GL (I ⊕ Fin n) K)
        matrixRowAction (LeftRowH (K := K) (n := n) base) χ))
  exact hh.trans (congrArg F (leftTowerCharacter_pullback ψ base s t a h j hj c n))

end A32.StructuralCharacters
