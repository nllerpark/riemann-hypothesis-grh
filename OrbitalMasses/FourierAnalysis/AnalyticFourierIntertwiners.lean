-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.FourierAnalysis.AnalyticFourierOrbit

/-! Concrete restriction of intertwiners to a Fourier fiber.
The little group, its representation on the actual weight space, and the
restriction map are constructed. Single-orbit support makes restriction
injective by explicit Fourier reconstruction. -/
namespace A32.AnalyticFourierIntertwiners
open scoped BigOperators
open A32.AnalyticFourierWeights A32.AnalyticFourierOrbit
attribute [local instance] Classical.propDecidable

section CharacterAction
variable {V L : Type*} [AddCommGroup V] [Group L]
  (φ : L →* MulAut (Multiplicative V))

theorem character_one (ψ : AddChar V ℂ) :
    transportCharacter (additiveAction φ 1) ψ = ψ := by
  ext v
  change ψ (((φ 1)⁻¹) (Multiplicative.ofAdd v)).toAdd = ψ v
  simp

theorem character_mul (l m : L) (ψ : AddChar V ℂ) :
    transportCharacter (additiveAction φ (l*m)) ψ =
      transportCharacter (additiveAction φ l)
        (transportCharacter (additiveAction φ m) ψ) := by
  ext v
  change ψ (((φ (l*m))⁻¹) (Multiplicative.ofAdd v)).toAdd =
    ψ (((φ m)⁻¹) (((φ l)⁻¹) (Multiplicative.ofAdd v))).toAdd
  simp only [map_mul, mul_inv_rev, MulAut.mul_apply]

/-- The actual stabilizer of the normal character under conjugation. -/
def littleGroup (ψ : AddChar V ℂ) : Subgroup L where
  carrier := {l | transportCharacter (additiveAction φ l) ψ = ψ}
  one_mem' := character_one φ ψ
  mul_mem' := by
    intro l m hl hm
    change transportCharacter (additiveAction φ (l*m)) ψ = ψ
    rw [character_mul, hm, hl]
  inv_mem' := by
    intro l hl
    have h := character_mul φ l⁻¹ l ψ
    rw [inv_mul_cancel, character_one, hl] at h
    exact h.symm

end CharacterAction

section Intertwiners
variable {V L E F : Type*} [AddCommGroup V] [Group L]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  (φ : L →* MulAut (Multiplicative V))
  (ρ : Representation ℂ ((Multiplicative V) ⋊[φ] L) E)
  (σ : Representation ℂ ((Multiplicative V) ⋊[φ] L) F)

/-- Intertwining maps preserve every actual character eigenspace. -/
theorem intertwiner_mem_weight (A : ρ.IntertwiningMap σ) (ψ : AddChar V ℂ)
    {x : E} (hx : x ∈ weightSpace (normalRepresentation φ ρ) ψ) :
    A x ∈ weightSpace (normalRepresentation φ σ) ψ := by
  intro v
  change σ (SemidirectProduct.inl (Multiplicative.ofAdd v)) (A x) = ψ v • A x
  rw [← A.isIntertwining]
  change A (normalRepresentation φ ρ (Multiplicative.ofAdd v) x) = ψ v • A x
  rw [hx v, map_smul]

/-- The little group acts by restriction of the actual complement operators. -/
noncomputable def fiberRepresentation (ψ : AddChar V ℂ) :
    Representation ℂ (littleGroup φ ψ) (weightSpace (normalRepresentation φ ρ) ψ) where
  toFun l := (ρ (SemidirectProduct.inr l.val)).restrict (by
    intro x hx
    have h := (semidirectWeightTransport φ ρ l.val ψ ⟨x,hx⟩).property
    change ρ (SemidirectProduct.inr l.val) x ∈
      weightSpace (normalRepresentation φ ρ)
        (transportCharacter (additiveAction φ l.val) ψ) at h
    rw [l.property] at h
    exact h)
  map_one' := by
    ext x
    change ρ (SemidirectProduct.inr (1 : L)) (x : E) = (x : E)
    simp
  map_mul' l m := by
    ext x
    change ρ (SemidirectProduct.inr (l.val*m.val)) (x : E) =
      ρ (SemidirectProduct.inr l.val) (ρ (SemidirectProduct.inr m.val) (x : E))
    rw [map_mul, map_mul]
    rfl

/-- Concrete restriction into the genuine little-group intertwining space. -/
noncomputable def restrictIntertwiner (ψ : AddChar V ℂ) (A : ρ.IntertwiningMap σ) :
    (fiberRepresentation φ ρ ψ).IntertwiningMap (fiberRepresentation φ σ ψ) where
  toFun x := ⟨A x, intertwiner_mem_weight φ ρ σ A ψ x.property⟩
  map_add' x y := by apply Subtype.ext; exact map_add A (x : E) (y : E)
  map_smul' c x := by apply Subtype.ext; exact map_smul A c (x : E)
  isIntertwining' l := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change A (ρ (SemidirectProduct.inr l.val) (x : E)) =
      σ (SemidirectProduct.inr l.val) (A (x : E))
    exact congrArg (fun M : E →ₗ[ℂ] F => M (x : E))
      (A.isIntertwining' (SemidirectProduct.inr l.val))

/-- On a single actual weight orbit, agreement on one fiber determines a whole
intertwining map. This derives faithfulness from Fourier completeness and
actual group operators, not from an assumed category equivalence. -/
theorem intertwiner_eq_of_eq_on_fiber [Fintype V] [Fintype L]
    (ψ : AddChar V ℂ)
    (hsupport : ∀ ω : AddChar V ℂ, ω ∉ characterOrbit φ ψ →
      weightSpace (normalRepresentation φ ρ) ω = ⊥)
    (A B : ρ.IntertwiningMap σ)
    (hbase : ∀ x : weightSpace (normalRepresentation φ ρ) ψ, A x = B x) : A = B := by
  have hweight (ω : AddChar V ℂ) (x : E)
      (hx : x ∈ weightSpace (normalRepresentation φ ρ) ω) : A x = B x := by
    by_cases hω : ω ∈ characterOrbit φ ψ
    · obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hω
      let T := semidirectWeightTransport φ ρ l ψ
      let y := T.symm ⟨x,hx⟩
      have hy : ρ (SemidirectProduct.inr l) (y : E) = x :=
        congrArg Subtype.val (T.apply_symm_apply ⟨x,hx⟩)
      rw [← hy, A.isIntertwining, B.isIntertwining, hbase y]
    · rw [hsupport ω hω] at hx
      have hx0 : x = 0 := hx
      simp [hx0]
  apply Representation.IntertwiningMap.ext
  ext x
  change A x = B x
  rw [← sum_weightProjector (normalRepresentation φ ρ) x]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro ω _
  exact hweight ω _ (weightProjector_mem (normalRepresentation φ ρ) ω x)

/-- The explicitly defined restriction is injective on a single-orbit category. -/
theorem restrictIntertwiner_injective [Fintype V] [Fintype L]
    (ψ : AddChar V ℂ)
    (hsupport : ∀ ω : AddChar V ℂ, ω ∉ characterOrbit φ ψ →
      weightSpace (normalRepresentation φ ρ) ω = ⊥) :
    Function.Injective (restrictIntertwiner φ ρ σ ψ) := by
  intro A B h
  apply intertwiner_eq_of_eq_on_fiber φ ρ σ ψ hsupport A B
  intro x
  exact congrArg (fun T => (T x).val) h

end Intertwiners
end A32.AnalyticFourierIntertwiners
