-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.IntegralGeometry.StructuralLeftIterationGroup

/-! A complete actual left Fourier step with its exact inherited character.
The weighted-edge specialization discharges the next-character identity. -/
set_option maxHeartbeats 800000
noncomputable section
namespace A32.StructuralCharacters
open Matrix A32.AnalyticFullRowCharacter A32.AnalyticFourierOrbit
open A32.AnalyticInducedFourierFiber A32.AnalyticLittleGroupStep
open A32.AnalyticIntersectionStep A32.AnalyticCoinductionTransport
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I] {n : ℕ}

omit [Fintype I] [DecidableEq I] in
lemma leftBlockLevel_first (base : I → ℕ) :
    leftBlockLevel (n := n+1) base (Sum.inr 0) = 0 := rfl

theorem leftIteration_character (base : I → ℕ) (ψ : AddChar K ℂ) (hψ : ψ.IsPrimitive)
    (c : K) (hc : c ≠ 0) (η : New.unitriangular (leftBlockLevel (n := n+1) base) K →* ℂˣ) :
    (nextCharacter (V := I ⊕ Fin (n+1) → K) (L := GL (I ⊕ Fin (n+1)) K)
      matrixRowAction (LeftRowH (K := K) (n := n+1) base)
      (minimalFullRowCharacter ψ (leftBlockLevel base) (Sum.inr 0) (leftBlockLevel_first base) c η)
      (dotChar ψ (Pi.single (Sum.inr 0) c))).comp
      (leftIterationSubgroupEquiv base ψ hψ c hc).toMonoidHom =
    η.comp (leftUnitriangularEquiv base).toMonoidHom := by
  apply MonoidHom.ext
  intro p
  apply Units.ext
  change (minimalFullRowCharacter ψ (leftBlockLevel base) (Sum.inr 0) (leftBlockLevel_first base) c η
    ⟨SemidirectProduct.inr (leftUnitriangularEquiv base p).val,_⟩ : ℂ) = _
  rw [minimalFullRowCharacter_apply]
  change ψ (c*0)*(η (leftUnitriangularEquiv base p) : ℂ) = _
  simp

variable [Fintype K]

abbrev minimalRowRepresentation {J : Type*} [Fintype J] [DecidableEq J]
    (ψ : AddChar K ℂ) (lev : J → ℕ) (j : J) (hj : lev j=0) (c : K)
    (η : New.unitriangular lev K →* ℂˣ) :=
  fullInducedRepresentation (V := J → K) (L := GL J K) matrixRowAction
    (fullRowH (V := J → K) (L := GL J K) matrixRowAction (New.unitriangular lev K))
    (minimalFullRowCharacter ψ lev j hj c η)

abbrev leftPulledRepresentation (base : I → ℕ)
    (η : New.unitriangular (leftBlockLevel (n := n+1) base) K →* ℂˣ) :=
  fullInducedRepresentation (V := I ⊕ Fin n → K) (L := GL (I ⊕ Fin n) K)
    matrixRowAction (LeftRowH (K := K) (n := n) base)
    (η.comp (leftUnitriangularEquiv base).toMonoidHom)

/-- Complete actual left-row End equivalence, retaining the exact pullback of
an arbitrary inherited complement character. -/
def leftStepEndEquiv (base : I → ℕ) (ψ : AddChar K ℂ) (hψ : ψ.IsPrimitive)
    (c : K) (hc : c ≠ 0) (η : New.unitriangular (leftBlockLevel (n := n+1) base) K →* ℂˣ) :
    (minimalRowRepresentation ψ (leftBlockLevel base) (Sum.inr 0) (leftBlockLevel_first base) c η).IntertwiningMap
      (minimalRowRepresentation ψ (leftBlockLevel base) (Sum.inr 0) (leftBlockLevel_first base) c η) ≃ₗ[ℂ]
    (leftPulledRepresentation base η).IntertwiningMap (leftPulledRepresentation base η) := by
  let B := New.unitriangular (leftBlockLevel (n := n+1) base) K
  let H := LeftRowH (K := K) (n := n+1) base
  let ξ := dotChar ψ (Pi.single (Sum.inr (0 : Fin (n+1))) c : I ⊕ Fin (n+1) → K)
  let χ := minimalFullRowCharacter ψ (leftBlockLevel base) (Sum.inr 0) (leftBlockLevel_first base) c η
  let a := leftIterationSubgroupEquiv (n := n) base ψ hψ c hc
  let e := leftIterationAmbientEquiv (I := I) (n := n) ψ hψ c hc
  let f := coindEndEquiv a e (LeftRowH (K := K) (n := n) base).subtype
    (nextSubgroup (V := I ⊕ Fin (n+1) → K) (L := GL (I ⊕ Fin (n+1)) K)
      matrixRowAction H ξ).subtype (fun _ => rfl)
    (nextCharacter (V := I ⊕ Fin (n+1) → K) (L := GL (I ⊕ Fin (n+1)) K)
      matrixRowAction H χ ξ)
  have hh : (nextCharacter (V := I ⊕ Fin (n+1) → K) (L := GL (I ⊕ Fin (n+1)) K)
      matrixRowAction H χ ξ).comp a.toMonoidHom = η.comp (leftUnitriangularEquiv base).toMonoidHom :=
    leftIteration_character base ψ hψ c hc η
  rw [hh] at f
  exact (fullRowEndEquiv (V := I ⊕ Fin (n+1) → K) (L := GL (I ⊕ Fin (n+1)) K)
    matrixRowAction B ξ (minimalRow_invariant ψ (leftBlockLevel base) (Sum.inr 0) (leftBlockLevel_first base) c) η).trans f

/-- Exact dimension reduction with the original character kept visible. -/
theorem leftStepEnd_finrank (base : I → ℕ) (ψ : AddChar K ℂ) (hψ : ψ.IsPrimitive)
    (c : K) (hc : c ≠ 0) (η : New.unitriangular (leftBlockLevel (n := n+1) base) K →* ℂˣ) :
    Module.finrank ℂ ((minimalRowRepresentation ψ (leftBlockLevel base) (Sum.inr 0) (leftBlockLevel_first base) c η).IntertwiningMap
      (minimalRowRepresentation ψ (leftBlockLevel base) (Sum.inr 0) (leftBlockLevel_first base) c η)) =
    Module.finrank ℂ ((leftPulledRepresentation base η).IntertwiningMap (leftPulledRepresentation base η)) :=
  (leftStepEndEquiv base ψ hψ c hc η).finrank_eq

end A32.StructuralCharacters
