-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Arithmetic.AnalyticNormalizedHookEnd
import OrbitalMasses.OrbitalGeometry.StructuralInitialHookSupport

/-! Concrete full-GL central energy of the literal normalized hook character.
The original hook subgroup lies in its actual first-vector stabilizer; the
exact initial coordinate transport and full End recursion are composed here.
No source support or End dimension hypotheses remain in this finite theorem. -/
noncomputable section
namespace A32.AnalyticHookAmbientConsumer
open Matrix A32.StructuralCharacters A32.StructuralAffine
open A32.AnalyticConjugacyTransfer A32.AnalyticCoinducedCharacter
open A32.AnalyticAmbientInducedEnergy A32.AnalyticNormalizedHookEnd
open A32.AnalyticMiddleRightBridge A32.AnalyticLastLeftStep
open scoped Classical
variable {K I : Type*} [Field K] [Fintype K] [Fintype I] [DecidableEq I]

/-- Literal full-GL hook character on the actual block unitriangular group.
There are n+1 left vertices and r+1 right edges; every coefficient is retained. -/
abbrev wholeHookCharacter {r : ℕ} (ψ : AddChar K ℂ) (cRight : Fin (r+1) → K)
    (cLeft : ℕ → K) (n : ℕ) :=
  leftTowerCharacter ψ (middleLevel (I := I) (r+1))
    (fun a : Fin (r+1) => Sum.inr a.castSucc) (fun a => Sum.inr a.succ) cRight
    (fun _ => rfl) (Sum.inr 0) (middleLevel_first (I := I) (r+1)) cLeft (n+1)

/-- Complete actual initial-P induction count, before the full-GL energy bound. -/
theorem wholeHookEnd_finrank {r : ℕ} (ψ : AddChar K ℂ) (hψ : ψ.IsPrimitive)
    (cRight : Fin (r+1) → K) (hRight : ∀ a, cRight a ≠ 0)
    (cLeft : ℕ → K) (n : ℕ) (hLeft : ∀ m, m ≤ n → cLeft m ≠ 0) :
    Module.finrank ℂ
      ((initialHookRepresentation (middleLevel (I := I) (r+1)) ψ
        (wholeHookCharacter (I := I) ψ cRight cLeft n)).IntertwiningMap
        (initialHookRepresentation (middleLevel (I := I) (r+1)) ψ
          (wholeHookCharacter (I := I) ψ cRight cLeft n))) =
      Nat.card (vectorMirabolic (K := K) (Z := I ⊕ Fin 0 → K)) := by
  exact (initialTowerEnd_finrank ψ hψ (middleLevel (I := I) (r+1))
    (fun a : Fin (r+1) => Sum.inr a.castSucc) (fun a => Sum.inr a.succ) cRight
    (fun _ => rfl) (Sum.inr 0) (middleLevel_first (I := I) (r+1)) cLeft n).trans
      (normalizedHookEnd_finrank (I := I) ψ hψ cRight hRight cLeft n hLeft)

/-- Unconditional finite full-GL counting central-energy bound for the literal
weighted hook. The denominator is the actual first-vector stabilizer order,
not the full GL order. Every support and initial coordinate identity is proved. -/
theorem wholeHookCentralEnergy_le {r : ℕ} (ψ : AddChar K ℂ) (hψ : ψ.IsPrimitive)
    (cRight : Fin (r+1) → K) (hRight : ∀ a, cRight a ≠ 0)
    (cLeft : ℕ → K) (n : ℕ) (hLeft : ∀ m, m ≤ n → cLeft m ≠ 0) :
    countingEnergy (fullAverage (characterZeroExtension
      (New.unitriangular (leftBlockLevel (n := n+1) (middleLevel (I := I) (r+1))) K)
      (wholeHookCharacter (I := I) ψ cRight cLeft n))) ≤
      (Nat.card (New.unitriangular (leftBlockLevel (n := n+1)
        (middleLevel (I := I) (r+1))) K) : ℝ)^2 /
        (Nat.card (initialHookP (I := I ⊕ Fin (r+2)) (n := n) ψ) : ℝ) *
          (Nat.card (vectorMirabolic (K := K) (Z := I ⊕ Fin 0 → K)) : ℝ) := by
  have h := ambient_central_energy_le
    (initialHookP (I := I ⊕ Fin (r+2)) (n := n) ψ)
    (initialHookU (n := n) (middleLevel (I := I) (r+1)) ψ)
    (initialHookCharacter (middleLevel (I := I) (r+1)) ψ
      (wholeHookCharacter (I := I) ψ cRight cLeft n))
  rw [initialHook_zeroExtension] at h
  have hd := wholeHookEnd_finrank (I := I) ψ hψ cRight hRight cLeft n hLeft
  rw [hd] at h
  simpa only [← Nat.card_eq_fintype_card,initialHookU_card] using h

end A32.AnalyticHookAmbientConsumer
