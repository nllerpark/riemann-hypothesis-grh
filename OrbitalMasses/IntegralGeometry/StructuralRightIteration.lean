-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.IntegralGeometry.StructuralRightRecursiveStep
import OrbitalMasses.Nonvanishing.StructuralRightEndpoint

/-! Complete finite right-chain recursion, including the actual regular endpoint.
This counts actual coinduced endomorphisms for arbitrary finite fields and every
nonzero coefficient, without a conjectural dimension recurrence. -/
noncomputable section
namespace A32.StructuralCharacters
open A32.StructuralAffine
open scoped Classical
variable {K I : Type*} [Field K] [Fintype K] [Fintype I] [DecidableEq I]

/-- Every right-chain stage has the same actual endomorphism dimension, namely
the order of the final vector-mirabolic group. All Fourier steps and coefficient
transports are constructed; the endpoint subgroup is proved trivial. -/
theorem rightStageEnd_finrank (ψ : AddChar K ℂ) (hψ : ψ.IsPrimitive)
    (n : ℕ) (c : Fin (n+1) → K) (hc : ∀ a, c a ≠ 0) :
    Module.finrank ℂ ((rightStageRepresentation (I := I) ψ c).IntertwiningMap
      (rightStageRepresentation (I := I) ψ c)) =
    Nat.card (vectorMirabolic (K := K) (Z := I ⊕ Fin 0 → K)) := by
  induction n with
  | zero =>
    exact rightBaseEnd_finrank ψ hψ (c 0) (hc 0)
      (rightChainCharacter ψ (fun a : Fin 0 => c a.succ))
  | succ n ih =>
    exact (rightRecursiveEnd_finrank ψ hψ c (hc 0)).trans
      (ih (fun a : Fin (n+1) => c a.succ) (fun a => hc a.succ))

end A32.StructuralCharacters
