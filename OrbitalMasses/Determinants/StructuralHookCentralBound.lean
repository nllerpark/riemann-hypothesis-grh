-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Determinants.AnalyticHookAmbientConsumer
import OrbitalMasses.Determinants.StructuralActualHookSubgroup

/-! Direct scalar bound for the entire ordered finite hook, at every positive length. -/
noncomputable section
namespace A32.StructuralCharacters
open Matrix A32.StructuralAffine A32.AnalyticHookAmbientConsumer
open A32.AnalyticConjugacyTransfer A32.AnalyticCoinducedCharacter
open scoped Classical
variable {K : Type*} {κ : Type} [Field K] [Fintype K] [Fintype κ] [DecidableEq κ]

theorem orderedHookCentralEnergy_le (h : ℕ) (hh : 1 ≤ h)
    (ψ : AddChar K ℂ) (hψ : ψ.IsPrimitive) (c : Fin h → K) (hc : ∀ a, c a ≠ 0) :
    countingEnergy (fullAverage (characterZeroExtension
      (New.unitriangular (leftBlockLevel (n := h) (hookBaseLevel (κ := κ) (h := h))) K)
      (leftTowerCharacter ψ hookBaseLevel
        (fun a : Fin h => Sum.inr a.castSucc) (fun a : Fin h => Sum.inr a.succ)
        c (fun _ => rfl) (Sum.inr (0 : Fin (h+1))) rfl (fun _ => 1) h))) ≤
      (Nat.card (New.unitriangular (New.BesselIndex.level (ϱ := h) (μ := κ ⊕ Unit)) K) : ℝ)^2 /
        Nat.card (vectorMirabolic (K := K) (Z := ((κ ⊕ Fin (h+1)) ⊕ Fin (h-1)) → K)) *
          (Nat.card (vectorMirabolic (K := K) (Z := κ ⊕ Fin 0 → K)) : ℝ) := by
  cases h with
  | zero => omega
  | succ n =>
    have hb := wholeHookCentralEnergy_le (I := κ) ψ hψ c hc (fun _ => 1) n
      (fun _ _ => one_ne_zero)
    rw [initialHookP_card ψ hψ] at hb
    change countingEnergy (fullAverage (characterZeroExtension
      (New.unitriangular (leftBlockLevel (n := n+1) (hookBaseLevel (κ := κ) (h := n+1))) K)
      (leftTowerCharacter ψ hookBaseLevel
        (fun a : Fin (n+1) => Sum.inr a.castSucc) (fun a : Fin (n+1) => Sum.inr a.succ)
        c (fun _ => rfl) (Sum.inr (0 : Fin (n+2))) rfl (fun _ => 1) (n+1)))) ≤
      (Nat.card (New.unitriangular (leftBlockLevel (n := n+1)
        (hookBaseLevel (κ := κ) (h := n+1))) K) : ℝ)^2 /
        Nat.card (vectorMirabolic (K := K) (Z := ((κ ⊕ Fin (n+2)) ⊕ Fin n) → K)) *
          (Nat.card (vectorMirabolic (K := K) (Z := κ ⊕ Fin 0 → K)) : ℝ) at hb
    rw [hookUnitriangular_card] at hb
    convert hb using 1
    congr 2

end A32.StructuralCharacters
