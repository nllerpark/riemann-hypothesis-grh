-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.IntegralGeometry.AnalyticIntersectionStep
import OrbitalMasses.OrbitalGeometry.StructuralMatrixMirabolic

/-! Exact concrete little groups of primitive row characters.
The contragredient row action gives the ordinary column stabilizer. Explicit
coordinate conjugation turns the distinguished first-right coordinate into
the usual mirabolic first vector, including every nonzero scalar coefficient. -/
noncomputable section
namespace A32.AnalyticMatrixLittleGroup
open Matrix A32.StructuralCharacters A32.StructuralAffine
open A32.AnalyticFourierOrbit A32.AnalyticFourierIntertwiners
open scoped Classical

section Character
variable {K J : Type*} [Field K] [Fintype J] [DecidableEq J]

/-- The actual Fourier transport has the ordinary column action convention. -/
theorem transport_dotChar (ψ : AddChar K ℂ) (g : GL J K) (v : J → K) :
    transportCharacter (additiveAction matrixRowAction g) (dotChar ψ v) =
      dotChar ψ (g.val *ᵥ v) :=
  matrixRow_transport ψ g v

/-- The actual little group is exactly the vector stabilizer, with no inverse
or scalar quotient and no assumption of a character-ratio identity. -/
theorem mem_littleGroup_iff (ψ : AddChar K ℂ) (hψ : ψ.IsPrimitive)
    (v : J → K) (g : GL J K) :
    g ∈ littleGroup matrixRowAction (dotChar ψ v) ↔ g.val *ᵥ v = v := by
  change transportCharacter (additiveAction matrixRowAction g) (dotChar ψ v) = dotChar ψ v ↔ _
  rw [transport_dotChar]
  exact (dotChar_injective ψ hψ).eq_iff

end Character

section CoordinateConjugation
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- Actual conjugation of linear automorphisms by a given coordinate equivalence. -/
def linearConjugation (e : V ≃ₗ[K] W) : (V ≃ₗ[K] V) ≃* (W ≃ₗ[K] W) where
  toFun g := e.symm.trans (g.trans e)
  invFun g := e.trans (g.trans e.symm)
  left_inv g := by ext x; simp
  right_inv g := by ext x; simp
  map_mul' g h := by ext x; simp

end CoordinateConjugation

section Mirabolic
variable {K J Z : Type*} [Field K] [Fintype J] [DecidableEq J]
  [AddCommGroup Z] [Module K Z]

/-- Every nonzero scalar multiple of the first vector has the same exact stabilizer. -/
theorem fixes_scaled_first_iff (c : K) (hc : c ≠ 0)
    (g : (K × Z) ≃ₗ[K] (K × Z)) :
    g (c,0) = (c,0) ↔ g (1,0) = (1,0) := by
  have h : (c,(0 : Z)) = c • (1,(0 : Z)) := by simp
  rw [h,map_smul]
  exact (smul_right_injective _ hc).eq_iff

/-- The actual ambient group isomorphism under a chosen coordinate splitting. -/
def matrixCoordinateEquiv (e : (J → K) ≃ₗ[K] (K × Z)) :
    GL J K ≃* ((K × Z) ≃ₗ[K] (K × Z)) :=
  matrixColumnEquiv.trans (linearConjugation e)

/-- Exact stabilizer transport, allowing the actual nonzero chain coefficient. -/
theorem coordinate_mem_mirabolic_iff (e : (J → K) ≃ₗ[K] (K × Z))
    (v : J → K) (c : K) (hc : c ≠ 0) (he : e v = (c,0)) (g : GL J K) :
    matrixCoordinateEquiv e g ∈ vectorMirabolic ↔ g.val *ᵥ v = v := by
  change (matrixCoordinateEquiv e g) (1,0) = (1,0) ↔ _
  rw [← fixes_scaled_first_iff c hc]
  change e (matrixColumnEquiv g (e.symm (c,0))) = (c,0) ↔ _
  have hi : e.symm (c,0) = v := by rw [← he,e.symm_apply_apply]
  rw [hi,← he,e.injective.eq_iff]
  rfl

/-- The concrete little group is multiplicatively equivalent to the actual
mirabolic group, with the displayed ambient conjugation as the underlying map. -/
def littleGroupMirabolicEquiv (ψ : AddChar K ℂ) (hψ : ψ.IsPrimitive)
    (e : (J → K) ≃ₗ[K] (K × Z)) (v : J → K) (c : K) (hc : c ≠ 0)
    (he : e v = (c,0)) :
    littleGroup matrixRowAction (dotChar ψ v) ≃* vectorMirabolic (K := K) (Z := Z) where
  toFun g := ⟨matrixCoordinateEquiv e g.val,
    (coordinate_mem_mirabolic_iff e v c hc he g.val).2 ((mem_littleGroup_iff ψ hψ v g.val).1 g.property)⟩
  invFun g := ⟨(matrixCoordinateEquiv e).symm g.val,by
    apply (mem_littleGroup_iff ψ hψ v _).2
    apply (coordinate_mem_mirabolic_iff e v c hc he _).1
    rw [MulEquiv.apply_symm_apply]
    exact g.property⟩
  left_inv g := by apply Subtype.ext; simp
  right_inv g := by apply Subtype.ext; simp
  map_mul' g h := by apply Subtype.ext; exact map_mul (matrixCoordinateEquiv e) g.val h.val

end Mirabolic

section RightChain
variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I] (n : ℕ)

/-- Explicitly move the first right-chain coordinate to the distinguished first
factor; all middle coordinates and all remaining chain coordinates are retained. -/
def rightCoordinateEquiv : ((I ⊕ Fin (n+1)) → K) ≃ₗ[K] K × ((I ⊕ Fin n) → K) where
  toFun x := (x (Sum.inr 0),Sum.elim (fun i => x (Sum.inl i)) (fun j => x (Sum.inr j.succ)))
  invFun x := Sum.elim (fun i => x.2 (Sum.inl i)) (Fin.cases x.1 (fun j => x.2 (Sum.inr j)))
  left_inv x := by
    funext i
    cases i with
    | inl i => rfl
    | inr j => cases j using Fin.cases <;> rfl
  right_inv x := by
    apply Prod.ext
    · rfl
    · funext i; cases i <;> rfl
  map_add' x y := by
    apply Prod.ext
    · rfl
    · funext i; cases i <;> rfl
  map_smul' c x := by
    apply Prod.ext
    · rfl
    · funext i; cases i <;> rfl

omit [Fintype I] in
/-- The actual right-step reference vector maps to its nonzero scalar first coordinate. -/
theorem rightCoordinate_reference (c : K) :
    rightCoordinateEquiv (K := K) (I := I) n
      (Sum.elim 0 (Pi.single (0 : Fin (n+1)) c)) = (c,0) := by
  apply Prod.ext
  · simp [rightCoordinateEquiv]
  · funext i
    cases i with
    | inl i => rfl
    | inr j => simp [rightCoordinateEquiv]

/-- Actual right-step little group, in the exact coordinates of the next mirabolic. -/
def rightLittleGroupEquiv (ψ : AddChar K ℂ) (hψ : ψ.IsPrimitive) (c : K) (hc : c ≠ 0) :
    littleGroup matrixRowAction
      (dotChar ψ (Sum.elim (0 : I → K) (Pi.single (0 : Fin (n+1)) c))) ≃*
      vectorMirabolic (K := K) (Z := (I ⊕ Fin n) → K) :=
  littleGroupMirabolicEquiv ψ hψ (rightCoordinateEquiv n) _ c hc (rightCoordinate_reference n c)

end RightChain
end A32.AnalyticMatrixLittleGroup
