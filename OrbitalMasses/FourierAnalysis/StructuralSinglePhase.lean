-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.OrbitalGeometry.StructuralActualRootTuple

/-! One-place phase and its conjugate coordinate: the exact subtraction law. -/
noncomputable section
namespace New.Filling
open NumberField Matrix Finset
open scoped Classical BigOperators
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

theorem a32SwapResidue_single_false (p : Σ i : Fin 2, S.chosenPlaces i)
    (x : ResField p.2.val) :
    S.a32SwapResidue (Pi.single (p,false) x) = Pi.single (p,true) x := by
  funext z
  obtain ⟨q,b⟩ := z
  by_cases h : q=p
  · subst q
    cases b with
    | false => simp [a32SwapResidue]
    | true =>
      simp only [a32SwapResidue, Pi.single_eq_same]
      rw [Bool.not_true]
      exact Pi.single_eq_same _ _
  · cases b <;> simp [a32SwapResidue, h]

theorem a32Coordinate_true_eq_inv (Ψ : AddChar S.A32ResidueRing ℂ)
    (hpull : ∀ r : Ô E, Ψ (S.a32ResidueMap r) =
      S.selfDualChar (S.ideleM⁻¹.val * (r : 𝔸f E)))
    (p : Σ i : Fin 2, S.chosenPlaces i) (x : ResField p.2.val) :
    A32.StructuralResidue.coordinateChar Ψ (p,true) x =
      (A32.StructuralResidue.coordinateChar Ψ (p,false) x)⁻¹ := by
  have h := S.a32ResidueCharacter_swap Ψ hpull (Pi.single (p,false) x)
  rw [S.a32SwapResidue_single_false] at h
  exact h

theorem a32PairedPhase_subtraction (Ψ : AddChar S.A32ResidueRing ℂ)
    (hpull : ∀ r : Ô E, Ψ (S.a32ResidueMap r) =
      S.selfDualChar (S.ideleM⁻¹.val * (r : 𝔸f E)))
    (p : Σ i : Fin 2, S.chosenPlaces i) (x y : ResField p.2.val) :
    Ψ (Pi.single (p,false) x + Pi.single (p,true) y) =
      A32.StructuralResidue.coordinateChar Ψ (p,false) (x-y) := by
  rw [AddChar.map_add_eq_mul]
  change A32.StructuralResidue.coordinateChar Ψ (p,false) x *
    A32.StructuralResidue.coordinateChar Ψ (p,true) y = _
  rw [S.a32Coordinate_true_eq_inv Ψ hpull, AddChar.map_sub_eq_div, div_eq_mul_inv]

end New.Filling
