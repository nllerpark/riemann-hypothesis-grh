-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import Mathlib

/-! Primitive coordinate characters descend from a perfect multiplication
pairing on a finite product ring. Used by the actual residue-model bridge. -/
namespace A32.StructuralResidue
variable {ι : Type*} [DecidableEq ι] {R : ι → Type*} [∀ i, CommRing (R i)]

noncomputable def coordinateChar (ψ : AddChar (∀ i, R i) ℂ) (i : ι) : AddChar (R i) ℂ :=
  ψ.compAddMonoidHom
    { toFun := Pi.single i
      map_zero' := by simp
      map_add' := by intro x y; exact Pi.single_add i x y }

theorem primitive_coordinate (ψ : AddChar (∀ i, R i) ℂ) (hψ : ψ.IsPrimitive) (i : ι) :
    (coordinateChar ψ i).IsPrimitive := by
  intro a ha hbad
  have hsingle : Pi.single i a ≠ (0 : ∀ i, R i) := by
    intro h
    apply ha
    simpa using congrFun h i
  apply hψ hsingle
  ext x
  have hmul : (Pi.single i a : ∀ i, R i) * x = Pi.single i (a*x i) := by
    ext j
    by_cases hj : j=i
    · subst j; simp
    · simp [Pi.single_eq_of_ne hj]
  have h := congrArg (fun φ : AddChar (R i) ℂ => φ (x i)) hbad
  simpa [AddChar.mulShift_apply, coordinateChar, hmul] using h

omit [DecidableEq ι] in
/-- The multiplication-annihilator condition is exactly the primitive-character
hypothesis, so no coordinate nontriviality is postulated separately. -/
theorem primitive_of_annihilator (ψ : AddChar (∀ i, R i) ℂ)
    (hn : ∀ a, (∀ x, ψ (a*x)=1) → a=0) : ψ.IsPrimitive := by
  intro a ha hbad
  apply ha
  apply hn a
  intro x
  have h := congrArg (fun φ : AddChar (∀ i, R i) ℂ => φ x) hbad
  simpa [AddChar.mulShift_apply] using h


end A32.StructuralResidue
