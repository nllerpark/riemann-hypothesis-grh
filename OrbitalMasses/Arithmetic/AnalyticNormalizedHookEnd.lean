-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.IntegralGeometry.AnalyticEmptyRowCoordinates

/-! Exact End count for the normalized finite hook model, with arbitrary
nonzero coefficients and arbitrary lengths of the two chains. This composes
actual subgroup/character reductions; it assumes no dimension recurrence. -/
noncomputable section
namespace A32.AnalyticNormalizedHookEnd
open A32.StructuralCharacters A32.StructuralAffine
open A32.AnalyticEmptyRowCoordinates A32.AnalyticLastLeftStep
open A32.AnalyticMiddleRightBridge
open scoped Classical
variable {K I : Type*} [Field K] [Fintype K] [Fintype I] [DecidableEq I]

/-- Actual full-row induced representation of the normalized two-chain hook.
The right junction coefficient is included in cRight and may be any nonzero
field element; no scaling to one is assumed. -/
abbrev normalizedHookRepresentation {r : ℕ} (ψ : AddChar K ℂ)
    (cRight : Fin (r+1) → K) (cLeft : ℕ → K) (n : ℕ) :=
  leftTowerRepresentation ψ (middleLevel (I := I) (r+1))
    (fun a : Fin (r+1) => Sum.inr a.castSucc) (fun a => Sum.inr a.succ) cRight
    (fun _ => rfl) (Sum.inr 0) (middleLevel_first (I := I) (r+1)) cLeft n

/-- Exact endomorphism dimension after both actual Fourier recursions.
The endpoint is the regular representation of the concrete small mirabolic. -/
theorem normalizedHookEnd_finrank {r : ℕ} (ψ : AddChar K ℂ) (hψ : ψ.IsPrimitive)
    (cRight : Fin (r+1) → K) (hRight : ∀ a, cRight a ≠ 0)
    (cLeft : ℕ → K) (n : ℕ) (hLeft : ∀ m, m ≤ n → cLeft m ≠ 0) :
    Module.finrank ℂ ((normalizedHookRepresentation (I := I) ψ cRight cLeft n).IntertwiningMap
      (normalizedHookRepresentation (I := I) ψ cRight cLeft n)) =
    Nat.card (vectorMirabolic (K := K) (Z := I ⊕ Fin 0 → K)) := by
  have h1 := leftTowerEnd_finrank ψ hψ (middleLevel (I := I) (r+1))
    (fun a : Fin (r+1) => Sum.inr a.castSucc) (fun a => Sum.inr a.succ) cRight
    (fun _ => rfl) (Sum.inr 0) (middleLevel_first (I := I) (r+1)) cLeft n
    (fun m _ hmn => hLeft m hmn)
  have h2 := (zeroTowerEndEquiv ψ (middleLevel (I := I) (r+1))
    (fun a : Fin (r+1) => Sum.inr a.castSucc) (fun a => Sum.inr a.succ) cRight
    (fun _ => rfl) (Sum.inr 0) (middleLevel_first (I := I) (r+1)) cLeft).finrank_eq
  exact h1.trans (h2.trans (lastLeftEnd_finrank ψ hψ (cLeft 0)
    (hLeft 0 (Nat.zero_le n)) cRight hRight))

end A32.AnalyticNormalizedHookEnd
