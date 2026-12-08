-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.IntegralGeometry.AnalyticMiddleRightBridge
import OrbitalMasses.IntegralGeometry.StructuralLeftRecursiveStep

/-! The final actual full-normal left row selects the distinguished middle
vector. Its little group and inherited subgroup/character are identified with
the literal middle representation, not left as an abstract Fourier fiber. -/
noncomputable section
namespace A32.AnalyticLastLeftStep
open Matrix A32.StructuralCharacters A32.StructuralAffine
open A32.AnalyticMatrixLittleGroup A32.AnalyticMiddleRightBridge
open A32.AnalyticFullRowCharacter A32.AnalyticFourierIntertwiners
open A32.AnalyticInducedFourierFiber A32.AnalyticLittleGroupStep
open A32.AnalyticIntersectionStep A32.AnalyticCoinductionTransport
open A32.AnalyticFourierInducedSupport
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
/-- The original distinguished middle vector lies in the zero level. -/
theorem middleLevel_first (r : ℕ) : middleLevel (I := I) r (Sum.inr 0) = 0 := rfl

/-- The exact last-left normal character in the original middle coordinates. -/
def lastReference (r : ℕ) (ψ : AddChar K ℂ) (d : K) : AddChar (I ⊕ Fin (r+1) → K) ℂ :=
  dotChar ψ (Pi.single (Sum.inr 0) d)

omit [Fintype I] in
/-- The actual reference column maps to the nonzero scalar first vector. -/
theorem lastReference_coordinates (r : ℕ) (d : K) :
    rightCoordinateEquiv (I := I) r (Pi.single (Sum.inr 0) d) = (d,0) := by
  apply Prod.ext
  · simp [rightCoordinateEquiv]
  · funext i
    cases i <;> simp [rightCoordinateEquiv]

/-- Actual middle mirabolic identified with the final left Fourier little group. -/
def lastAmbientEquiv (r : ℕ) (ψ : AddChar K ℂ) (hψ : ψ.IsPrimitive)
    (d : K) (hd : d ≠ 0) :
    vectorMirabolic (K := K) (Z := I ⊕ Fin r → K) ≃*
      littleGroup matrixRowAction (lastReference (I := I) r ψ d) :=
  (littleGroupMirabolicEquiv ψ hψ (rightCoordinateEquiv r)
    (Pi.single (Sum.inr 0) d) d hd (lastReference_coordinates r d)).symm


/-- Exact membership correspondence for the last-left inherited subgroup. -/
theorem lastSubgroup_mem_iff (r : ℕ) (ψ : AddChar K ℂ) (hψ : ψ.IsPrimitive)
    (d : K) (hd : d ≠ 0) (p : vectorMirabolic (K := K) (Z := I ⊕ Fin r → K)) :
    lastAmbientEquiv r ψ hψ d hd p ∈
      nextSubgroup (V := I ⊕ Fin (r+1) → K) (L := GL (I ⊕ Fin (r+1)) K)
        matrixRowAction (fullRowH (V := I ⊕ Fin (r+1) → K) (L := GL (I ⊕ Fin (r+1)) K) matrixRowAction (New.unitriangular (middleLevel (I := I) r) K))
        (lastReference (I := I) r ψ d) ↔ p ∈ middleSubgroup r := Iff.rfl

/-- The actual inherited subgroup, with both group-isomorphism directions proved. -/
def lastSubgroupEquiv (r : ℕ) (ψ : AddChar K ℂ) (hψ : ψ.IsPrimitive)
    (d : K) (hd : d ≠ 0) :
    middleSubgroup (K := K) (I := I) r ≃*
      nextSubgroup (V := I ⊕ Fin (r+1) → K) (L := GL (I ⊕ Fin (r+1)) K)
        matrixRowAction (fullRowH (V := I ⊕ Fin (r+1) → K) (L := GL (I ⊕ Fin (r+1)) K) matrixRowAction (New.unitriangular (middleLevel (I := I) r) K))
        (lastReference (I := I) r ψ d) where
  toFun p := ⟨lastAmbientEquiv r ψ hψ d hd p.val,(lastSubgroup_mem_iff r ψ hψ d hd p.val).2 p.property⟩
  invFun p := ⟨(lastAmbientEquiv r ψ hψ d hd).symm p.val,by
    apply (lastSubgroup_mem_iff r ψ hψ d hd _).1
    rw [MulEquiv.apply_symm_apply]
    exact p.property⟩
  left_inv p := by apply Subtype.ext; exact MulEquiv.symm_apply_apply _ _
  right_inv p := by apply Subtype.ext; exact MulEquiv.apply_symm_apply _ _
  map_mul' p q := Subtype.ext (map_mul (lastAmbientEquiv r ψ hψ d hd) p.val q.val)

/-- The exact original complement character survives, with no normal-row phase
on the zero-row section and no coefficient renormalization. -/
theorem lastSubgroup_character (r : ℕ) (ψ : AddChar K ℂ) (hψ : ψ.IsPrimitive)
    (d : K) (hd : d ≠ 0) (η : New.unitriangular (middleLevel (I := I) r) K →* ℂˣ) :
    (nextCharacter (V := I ⊕ Fin (r+1) → K) (L := GL (I ⊕ Fin (r+1)) K)
      matrixRowAction (fullRowH (V := I ⊕ Fin (r+1) → K) (L := GL (I ⊕ Fin (r+1)) K) matrixRowAction (New.unitriangular (middleLevel (I := I) r) K))
      (minimalFullRowCharacter ψ (middleLevel r) (Sum.inr 0) (middleLevel_first (I := I) r) d η)
      (lastReference (I := I) r ψ d)).comp (lastSubgroupEquiv (I := I) r ψ hψ d hd).toMonoidHom =
      η.comp (middleToUnitriangular r) := by
  apply MonoidHom.ext
  intro p
  apply Units.ext
  change (minimalFullRowCharacter ψ (middleLevel r) (Sum.inr 0) (middleLevel_first (I := I) r) d η
    ⟨SemidirectProduct.inr (middleToUnitriangular r p).val,_⟩ : ℂ) = _
  rw [minimalFullRowCharacter_apply]
  change ψ (d*0)*(η (middleToUnitriangular r p) : ℂ) = _
  simp

variable [Fintype K]

/-- Final full-normal left step ending at the literal middle subgroup, for an
arbitrary original complement character. -/
def lastLeftEndEquiv (r : ℕ) (ψ : AddChar K ℂ) (hψ : ψ.IsPrimitive)
    (d : K) (hd : d ≠ 0) (η : New.unitriangular (middleLevel (I := I) r) K →* ℂˣ) :
    (minimalRowRepresentation ψ (middleLevel r) (Sum.inr 0) (middleLevel_first (I := I) r) d η).IntertwiningMap
      (minimalRowRepresentation ψ (middleLevel r) (Sum.inr 0) (middleLevel_first (I := I) r) d η) ≃ₗ[ℂ]
    (Representation.coind (middleSubgroup (K := K) (I := I) r).subtype
      (scalarRepresentation (η.comp (middleToUnitriangular r)))).IntertwiningMap
      (Representation.coind (middleSubgroup (K := K) (I := I) r).subtype
        (scalarRepresentation (η.comp (middleToUnitriangular r)))) := by
  let H := fullRowH (V := I ⊕ Fin (r+1) → K) (L := GL (I ⊕ Fin (r+1)) K)
    matrixRowAction (New.unitriangular (middleLevel (I := I) r) K)
  let χ := minimalFullRowCharacter ψ (middleLevel r) (Sum.inr 0) (middleLevel_first (I := I) r) d η
  let ξ := lastReference (I := I) r ψ d
  let f := coindEndEquiv (lastSubgroupEquiv (I := I) r ψ hψ d hd)
    (lastAmbientEquiv (I := I) r ψ hψ d hd) (middleSubgroup (K := K) (I := I) r).subtype
    (nextSubgroup (V := I ⊕ Fin (r+1) → K) (L := GL (I ⊕ Fin (r+1)) K)
      matrixRowAction H ξ).subtype (fun _ => rfl)
    (nextCharacter (V := I ⊕ Fin (r+1) → K) (L := GL (I ⊕ Fin (r+1)) K) matrixRowAction H χ ξ)
  have hc : (nextCharacter (V := I ⊕ Fin (r+1) → K) (L := GL (I ⊕ Fin (r+1)) K)
      matrixRowAction H χ ξ).comp (lastSubgroupEquiv (I := I) r ψ hψ d hd).toMonoidHom =
      η.comp (middleToUnitriangular r) := lastSubgroup_character r ψ hψ d hd η
  rw [hc] at f
  exact (fullRowEndEquiv (V := I ⊕ Fin (r+1) → K) (L := GL (I ⊕ Fin (r+1)) K)
    matrixRowAction (New.unitriangular (middleLevel (I := I) r) K) ξ
      (minimalRow_invariant ψ (middleLevel r) (Sum.inr 0) (middleLevel_first (I := I) r) d) η).trans f

/-- Complete last-left plus right-chain endomorphism count with every original
left junction and right coefficient retained. -/
theorem lastLeftEnd_finrank {n : ℕ} (ψ : AddChar K ℂ) (hψ : ψ.IsPrimitive)
    (d : K) (hd : d ≠ 0) (c : Fin (n+1) → K) (hc : ∀ a, c a ≠ 0) :
    Module.finrank ℂ ((minimalRowRepresentation ψ (middleLevel (I := I) (n+1))
      (Sum.inr 0) (middleLevel_first (I := I) (n+1)) d (middleChainCharacter ψ c)).IntertwiningMap
      (minimalRowRepresentation ψ (middleLevel (I := I) (n+1))
        (Sum.inr 0) (middleLevel_first (I := I) (n+1)) d (middleChainCharacter ψ c))) =
    Nat.card (vectorMirabolic (K := K) (Z := I ⊕ Fin 0 → K)) :=
  (lastLeftEndEquiv (I := I) (n+1) ψ hψ d hd (middleChainCharacter ψ c)).finrank_eq.trans
    (middleEnd_finrank ψ hψ c hc)

end A32.AnalyticLastLeftStep
