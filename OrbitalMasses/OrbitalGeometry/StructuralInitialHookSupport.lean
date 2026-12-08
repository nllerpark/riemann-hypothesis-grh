-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Determinants.StructuralInitialHookInduction
import OrbitalMasses.FourierAnalysis.AnalyticAmbientInducedEnergy

/-! Literal support and zero extension of the original hook subgroup inside
its first-left stabilizer, with no lost subgroup-volume factor. -/
noncomputable section
namespace A32.StructuralCharacters
open Matrix A32.AnalyticFourierOrbit A32.AnalyticFourierIntertwiners
open A32.AnalyticConjugacyTransfer A32.AnalyticCoinducedCharacter
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I] {n : ℕ}

theorem initialHookU_leP (base : I → ℕ) (ψ : AddChar K ℂ) :
    New.unitriangular (leftBlockLevel (n := n+1) base) K ≤ initialHookP (I := I) (n := n) ψ := by
  intro g hg
  exact minimalRow_invariant ψ (leftBlockLevel base) (Sum.inr 0) (leftBlockLevel_first base) 1 ⟨g,hg⟩

def initialHookUnitriangularEquiv (base : I → ℕ) (ψ : AddChar K ℂ) :
    New.unitriangular (leftBlockLevel (n := n+1) base) K ≃* initialHookU (n := n) base ψ where
  toFun g := ⟨⟨g.val,initialHookU_leP base ψ g.property⟩,g.property⟩
  invFun g := ⟨g.val.val,g.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

theorem initialHookU_card (base : I → ℕ) (ψ : AddChar K ℂ) :
    Nat.card (initialHookU (n := n) base ψ) =
      Nat.card (New.unitriangular (leftBlockLevel (n := n+1) base) K) :=
  Nat.card_congr (initialHookUnitriangularEquiv base ψ).symm.toEquiv

theorem initialHookP_card (ψ : AddChar K ℂ) (hψ : ψ.IsPrimitive) :
    Nat.card (initialHookP (I := I) (n := n) ψ) =
      Nat.card (A32.StructuralAffine.vectorMirabolic (K := K) (Z := I ⊕ Fin n → K)) :=
  Nat.card_congr (((leftIterationAmbientEquiv (I := I) (n := n) ψ hψ 1 one_ne_zero).symm).trans
    (matrixMirabolicSemidirectEquiv (K := K) (I := I ⊕ Fin n))).toEquiv

/-- The character zero-extended twice through the literal first-vector
stabilizer is exactly the ORIGINAL hook character zero-extended to full GL. -/
theorem initialHook_zeroExtension (base : I → ℕ) (ψ : AddChar K ℂ)
    (η : New.unitriangular (leftBlockLevel (n := n+1) base) K →* ℂˣ) :
    zeroExtension (initialHookP (I := I) (n := n) ψ)
      (characterZeroExtension (initialHookU (n := n) base ψ) (initialHookCharacter base ψ η)) =
    characterZeroExtension (New.unitriangular (leftBlockLevel (n := n+1) base) K) η := by
  funext g
  by_cases hg : g ∈ New.unitriangular (leftBlockLevel (n := n+1) base) K
  · have hp := initialHookU_leP base ψ hg
    have hu : (⟨g,hp⟩ : initialHookP (I := I) (n := n) ψ) ∈ initialHookU base ψ := hg
    simp only [zeroExtension,dite_eq_left hp,characterZeroExtension,dite_eq_left hu,dite_eq_left hg]
    rfl
  · by_cases hp : g ∈ initialHookP (I := I) (n := n) ψ
    · have hu : (⟨g,hp⟩ : initialHookP (I := I) (n := n) ψ) ∉ initialHookU base ψ := hg
      simp only [zeroExtension,dite_eq_left hp,characterZeroExtension,dite_eq_right hu,dite_eq_right hg]
    · simp only [zeroExtension,dite_eq_right hp,characterZeroExtension,dite_eq_right hg]

end A32.StructuralCharacters
