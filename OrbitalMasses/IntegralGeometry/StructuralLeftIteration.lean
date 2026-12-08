-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.IntegralGeometry.StructuralLeftRecursiveStep
import OrbitalMasses.IntegralGeometry.StructuralLeftEdgeTower

/-! Arbitrary-length actual left-chain End reduction. The character tower is
explicit, and its recurrence is derived from weighted matrix entries. -/
noncomputable section
namespace A32.StructuralCharacters
open Matrix
open scoped Classical
variable {K I E : Type*} [Field K] [Fintype K] [Fintype I] [DecidableEq I] [Fintype E]

abbrev leftTowerRepresentation (ψ : AddChar K ℂ) (base : I → ℕ)
    (s t : E → I) (a : E → K) (h : ∀ e, base (t e)=base (s e)+1)
    (j : I) (hj : base j=0) (c : ℕ → K) (n : ℕ) :=
  minimalRowRepresentation ψ (leftBlockLevel base) (leftHead j n) (leftHead_level base j hj n)
    (c n) (leftTowerCharacter ψ base s t a h j hj c n)

theorem leftTowerEnd_step (ψ : AddChar K ℂ) (hψ : ψ.IsPrimitive) (base : I → ℕ)
    (s t : E → I) (a : E → K) (h : ∀ e, base (t e)=base (s e)+1)
    (j : I) (hj : base j=0) (c : ℕ → K) (n : ℕ) (hc : c (n+1) ≠ 0) :
    Module.finrank ℂ ((leftTowerRepresentation ψ base s t a h j hj c (n+1)).IntertwiningMap
      (leftTowerRepresentation ψ base s t a h j hj c (n+1))) =
    Module.finrank ℂ ((leftTowerRepresentation ψ base s t a h j hj c n).IntertwiningMap
      (leftTowerRepresentation ψ base s t a h j hj c n)) := by
  have hh := leftStepEnd_finrank base ψ hψ (c (n+1)) hc
    (leftTowerCharacter ψ base s t a h j hj c (n+1))
  let F : (LeftRowH (K := K) (n := n) base →* ℂˣ) → ℕ := fun χ =>
    Module.finrank ℂ
      ((A32.AnalyticLittleGroupStep.fullInducedRepresentation
        (V := I ⊕ Fin n → K) (L := GL (I ⊕ Fin n) K)
        matrixRowAction (LeftRowH (K := K) (n := n) base) χ).IntertwiningMap
        (A32.AnalyticLittleGroupStep.fullInducedRepresentation
          (V := I ⊕ Fin n → K) (L := GL (I ⊕ Fin n) K)
          matrixRowAction (LeftRowH (K := K) (n := n) base) χ))
  have he := congrArg F (leftTowerCharacter_pullback ψ base s t a h j hj c n)
  exact hh.trans he

/-- Every actual left-chain stage reduces to the zero-left stage. The finite
nonzero hypotheses are exactly those used by the removed rows; c0 is retained
for the final middle transition and is not needed for these preceding steps. -/
theorem leftTowerEnd_finrank (ψ : AddChar K ℂ) (hψ : ψ.IsPrimitive) (base : I → ℕ)
    (s t : E → I) (a : E → K) (h : ∀ e, base (t e)=base (s e)+1)
    (j : I) (hj : base j=0) (c : ℕ → K) (n : ℕ)
    (hc : ∀ m, 1 ≤ m → m ≤ n → c m ≠ 0) :
    Module.finrank ℂ ((leftTowerRepresentation ψ base s t a h j hj c n).IntertwiningMap
      (leftTowerRepresentation ψ base s t a h j hj c n)) =
    Module.finrank ℂ ((leftTowerRepresentation ψ base s t a h j hj c 0).IntertwiningMap
      (leftTowerRepresentation ψ base s t a h j hj c 0)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (leftTowerEnd_step ψ hψ base s t a h j hj c n (hc (n+1) (by omega) le_rfl)).trans
      (ih (fun m hm hmn => hc m hm (by omega)))

end A32.StructuralCharacters
