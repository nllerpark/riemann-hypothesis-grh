-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Arithmetic.StructuralEdgeCharacter
import OrbitalMasses.IntegralGeometry.StructuralRightIteration

/-! Literal last-left-to-right bridge. The distinguished middle vector has
level zero, the SAME level as the other middle coordinates. Every right-chain
coefficient, including the actual -N junction, is retained. -/
noncomputable section
namespace A32.AnalyticMiddleRightBridge
open Matrix A32.StructuralCharacters A32.StructuralAffine
open A32.AnalyticMatrixLittleGroup A32.AnalyticCoinductionTransport
open A32.AnalyticFourierInducedSupport A32.AnalyticLittleGroupStep
open scoped Classical BigOperators
variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]

/-- Middle block I together with Fin0; the remaining chain has levels 1,...,r. -/
def middleLevel (r : ℕ) : I ⊕ Fin (r+1) → ℕ := Sum.elim (fun _ => 0) (fun j => j.val)

omit [Fintype I] [DecidableEq I] in
/-- Removing the distinguished middle coordinate gives exactly the right-block levels. -/
theorem middleLevel_embed (r : ℕ) (i : I ⊕ Fin r) :
    middleLevel r (rightEmbed i) = rightBlockLevel i := by cases i <;> rfl

/-- Actual subgroup identity at the last left step; no middle normal-row
entries are permitted, because the whole middle block has level zero. -/
theorem middleReassembly_mem_iff {n : ℕ} (p : RightStepAmbient (K := K) (I := I) (n := n)) :
    rightReassemblyGL p ∈ New.unitriangular (middleLevel (I := I) (n+1)) K ↔ p ∈ rightStepH := by
  constructor
  · intro hp
    have hd : p.right ∈ RightStepB (K := K) (I := I) (n := n) := by
      intro i j hij
      have h := hp (rightEmbed i) (rightEmbed j) (by simpa only [middleLevel_embed] using hij)
      rw [rightReassembly_tail_entry] at h
      simpa only [Matrix.one_apply,rightEmbed_injective.eq_iff] using h
    refine ⟨hd,fun i => ?_⟩
    have h := hp (Sum.inr 0) (Sum.inl i) (by rfl)
    have hr := rightReassembly_first_entry p (Sum.inl i)
    change (rightReassemblyGL p).val (Sum.inr 0) (Sum.inl i) = _ at hr
    rw [hr] at h
    have ha := rightBlock_row_left p.right⁻¹ (inv_mem hd) p.left.toAdd i
    change (p.left.toAdd ᵥ* (p.right⁻¹)⁻¹.val) (Sum.inl i) = p.left.toAdd (Sum.inl i) at ha
    rw [inv_inv] at ha
    rw [ha] at h
    simpa using h
  · rintro ⟨hd,ha⟩ i j hij
    rcases rightIndex_cases i with rfl | ⟨a,rfl⟩
    · rcases rightIndex_cases j with rfl | ⟨b,rfl⟩
      · exact rightReassembly_first_column p _
      · cases b with
        | inl b =>
          rw [rightReassembly_first_entry]
          have hr := rightBlock_row_left p.right⁻¹ (inv_mem hd) p.left.toAdd b
          change (p.left.toAdd ᵥ* (p.right⁻¹)⁻¹.val) (Sum.inl b) = p.left.toAdd (Sum.inl b) at hr
          rw [inv_inv] at hr
          rw [hr,ha b]
          rfl
        | inr b =>
          change b.val+1 ≤ 0 at hij
          omega
    · rcases rightIndex_cases j with rfl | ⟨b,rfl⟩
      · exact rightReassembly_first_column p _
      · rw [rightReassembly_tail_entry]
        have h := hd a b (by simpa only [middleLevel_embed] using hij)
        simpa only [Matrix.one_apply,rightEmbed_injective.eq_iff] using h

/-- The exact weighted phase on the literal middle-plus-right block subgroup. -/
def middleChainCharacter {r : ℕ} (ψ : AddChar K ℂ) (c : Fin r → K) :
    New.unitriangular (middleLevel (I := I) r) K →* ℂˣ :=
  edgeCharacter ψ (middleLevel r) (fun a => Sum.inr a.castSucc)
    (fun a => Sum.inr a.succ) c (fun _ => rfl)

/-- Concrete reassembly into the literal middle-block subgroup. -/
def middleReassemblyB {n : ℕ} : rightStepH (K := K) (I := I) (n := n) →*
    New.unitriangular (middleLevel (I := I) (n+1)) K where
  toFun p := ⟨rightReassemblyGL p.val,(middleReassembly_mem_iff p.val).2 p.property⟩
  map_one' := by apply Subtype.ext; simp [rightReassemblyGL]
  map_mul' p q := Subtype.ext (rightReassemblyGL_mul p.val q.val)

/-- The last-left phase becomes exactly the established right-stage character;
every coefficient and orientation survives unchanged. -/
theorem middleReassembly_character {n : ℕ} (ψ : AddChar K ℂ) (c : Fin (n+1) → K)
    (p : rightStepH (K := K) (I := I) (n := n)) :
    middleChainCharacter ψ c (middleReassemblyB p) = rightStageCharacter ψ c p := by
  calc
    _ = rightChainCharacter ψ c (rightReassemblyB p) := by apply Units.ext; rfl
    _ = _ := rightReassembly_character ψ c p

/-- Actual ambient coordinate map from the vector mirabolic to original matrices. -/
def middleAmbientToMatrix (r : ℕ) :
    vectorMirabolic (K := K) (Z := I ⊕ Fin r → K) →* GL (I ⊕ Fin (r+1)) K :=
  ((matrixCoordinateEquiv (K := K) (J := I ⊕ Fin (r+1)) (Z := I ⊕ Fin r → K)
    (rightCoordinateEquiv (K := K) (I := I) r)).symm).toMonoidHom.comp
      (vectorMirabolic (K := K) (Z := I ⊕ Fin r → K)).subtype

/-- Original middle subgroup inside its actual vector-mirabolic ambient group. -/
def middleSubgroup (r : ℕ) : Subgroup (vectorMirabolic (K := K) (Z := I ⊕ Fin r → K)) :=
  (New.unitriangular (middleLevel (I := I) r) K).comap (middleAmbientToMatrix r)

/-- The literal coordinate inclusion into the original matrix subgroup. -/
def middleToUnitriangular (r : ℕ) : middleSubgroup (K := K) (I := I) r →*
    New.unitriangular (middleLevel (I := I) r) K where
  toFun p := ⟨middleAmbientToMatrix r p.val,p.property⟩
  map_one' := by apply Subtype.ext; exact map_one (middleAmbientToMatrix r)
  map_mul' p q := by apply Subtype.ext; exact map_mul (middleAmbientToMatrix r) p.val q.val

/-- The actual inherited middle-chain character in the mirabolic coordinates. -/
def middleCharacter {r : ℕ} (ψ : AddChar K ℂ) (c : Fin r → K) :
    middleSubgroup (K := K) (I := I) r →* ℂˣ :=
  (middleChainCharacter ψ c).comp (middleToUnitriangular r)

/-- Exact subgroup correspondence under the genuine mirabolic semidirect isomorphism. -/
theorem middleAmbient_mem_iff {n : ℕ} (p : RightStepAmbient (K := K) (I := I) (n := n)) :
    matrixMirabolicSemidirectEquiv p ∈ middleSubgroup (K := K) (I := I) (n+1) ↔
      p ∈ rightStepH := middleReassembly_mem_iff p

/-- Actual subgroup isomorphism from the proved right family to the original middle stage. -/
def middleSubgroupEquiv (n : ℕ) : rightStepH (K := K) (I := I) (n := n) ≃*
    middleSubgroup (K := K) (I := I) (n+1) where
  toFun p := ⟨matrixMirabolicSemidirectEquiv p.val,(middleAmbient_mem_iff p.val).2 p.property⟩
  invFun p := ⟨matrixMirabolicSemidirectEquiv.symm p.val,by
    apply (middleAmbient_mem_iff _).1
    rw [MulEquiv.apply_symm_apply]
    exact p.property⟩
  left_inv p := by apply Subtype.ext; exact MulEquiv.symm_apply_apply _ _
  right_inv p := by apply Subtype.ext; exact MulEquiv.apply_symm_apply _ _
  map_mul' p q := Subtype.ext (map_mul matrixMirabolicSemidirectEquiv p.val q.val)

/-- Exact character equality on that subgroup isomorphism. -/
theorem middleSubgroup_character {n : ℕ} (ψ : AddChar K ℂ) (c : Fin (n+1) → K) :
    (middleCharacter (I := I) ψ c).comp (middleSubgroupEquiv n).toMonoidHom =
      rightStageCharacter (I := I) ψ c := by
  ext p
  exact congrArg (fun z : ℂˣ => (z : ℂ)) (middleReassembly_character ψ c p)

variable [Fintype K]

/-- Original middle-stage representation on the actual mirabolic subgroup model. -/
abbrev middleRepresentation {r : ℕ} (ψ : AddChar K ℂ) (c : Fin r → K) :=
  Representation.coind (middleSubgroup (K := K) (I := I) r).subtype
    (scalarRepresentation (middleCharacter ψ c))

/-- The literal last-left stage is the actual proved right family, with no
assumed subgroup, character, or representation identification. -/
def middleEndEquiv {n : ℕ} (ψ : AddChar K ℂ) (c : Fin (n+1) → K) :
    (middleRepresentation (I := I) ψ c).IntertwiningMap (middleRepresentation (I := I) ψ c) ≃ₗ[ℂ]
      (rightStageRepresentation (I := I) ψ c).IntertwiningMap (rightStageRepresentation (I := I) ψ c) := by
  let f := coindEndEquiv (middleSubgroupEquiv (K := K) (I := I) n)
    matrixMirabolicSemidirectEquiv (rightStepH (K := K) (I := I) (n := n)).subtype
    (middleSubgroup (K := K) (I := I) (n+1)).subtype (fun _ => rfl) (middleCharacter ψ c)
  rw [middleSubgroup_character] at f
  exact f

/-- Exact original middle-stage endomorphism count for every nonempty right chain. -/
theorem middleEnd_finrank {n : ℕ} (ψ : AddChar K ℂ) (hψ : ψ.IsPrimitive)
    (c : Fin (n+1) → K) (hc : ∀ a, c a≠0) :
    Module.finrank ℂ ((middleRepresentation (I := I) ψ c).IntertwiningMap
      (middleRepresentation (I := I) ψ c)) =
    Nat.card (vectorMirabolic (K := K) (Z := I ⊕ Fin 0 → K)) :=
  (middleEndEquiv ψ c).finrank_eq.trans (rightStageEnd_finrank ψ hψ n c hc)

end A32.AnalyticMiddleRightBridge
