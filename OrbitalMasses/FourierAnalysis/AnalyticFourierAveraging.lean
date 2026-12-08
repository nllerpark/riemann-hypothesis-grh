-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.FourierAnalysis.AnalyticFourierIntertwiners

/-! Reconstruction of little-group intertwiners by finite conjugation averaging.
The averaging formula is explicit; no category equivalence is assumed. -/
namespace A32.AnalyticFourierAveraging
open scoped BigOperators
open A32.AnalyticFourierWeights A32.AnalyticFourierOrbit
open A32.AnalyticFourierIntertwiners
attribute [local instance] Classical.propDecidable

section Covariance
variable {V E : Type*} [AddCommGroup V] [Fintype V]
  [AddCommGroup E] [Module ℂ E]
  (ρ : Representation ℂ (Multiplicative V) E)

/-- Fourier projectors transform covariantly under a concrete normalizing map. -/
theorem weightProjector_covariant (α : V ≃+ V) (T : E ≃ₗ[ℂ] E)
    (hT : ∀ (v : V) (x : E), T (ρ (Multiplicative.ofAdd v) x) =
      ρ (Multiplicative.ofAdd (α v)) (T x)) (ψ : AddChar V ℂ) (x : E) :
    weightProjector ρ (transportCharacter α ψ) (T x) = T (weightProjector ρ ψ x) := by
  simp only [weightProjector_apply, map_smul, map_sum]
  congr 1
  symm
  refine Fintype.sum_equiv α.toEquiv _ _ ?_
  intro v
  simp [transportCharacter, hT]

end Covariance

section Reconstruction
variable {V L E F : Type*} [AddCommGroup V] [Fintype V] [Group L] [Fintype L]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  (φ : L →* MulAut (Multiplicative V))
  (ρ : Representation ℂ ((Multiplicative V) ⋊[φ] L) E)
  (σ : Representation ℂ ((Multiplicative V) ⋊[φ] L) F)
  (ψ : AddChar V ℂ)

/-- The actual Fourier projection with its range restricted to the weight space. -/
noncomputable def fiberProjection : E →ₗ[ℂ] weightSpace (normalRepresentation φ ρ) ψ :=
  (weightProjector (normalRepresentation φ ρ) ψ).codRestrict _
    (weightProjector_mem (normalRepresentation φ ρ) ψ)

/-- Extend a map of fibers to the ambient vector spaces using the explicit projector. -/
noncomputable def liftFiber
    (T : (fiberRepresentation φ ρ ψ).IntertwiningMap (fiberRepresentation φ σ ψ)) : E →ₗ[ℂ] F :=
  (weightSpace (normalRepresentation φ σ) ψ).subtype ∘ₗ
    T.toLinearMap ∘ₗ fiberProjection φ ρ ψ

omit [Fintype L] in
/-- Normal-subgroup covariance of the extended fiber map is an exact eigenvalue calculation. -/
theorem liftFiber_normal
    (T : (fiberRepresentation φ ρ ψ).IntertwiningMap (fiberRepresentation φ σ ψ))
    (v : V) (x : E) :
    liftFiber φ ρ σ ψ T (ρ (SemidirectProduct.inl (Multiplicative.ofAdd v)) x) =
      σ (SemidirectProduct.inl (Multiplicative.ofAdd v)) (liftFiber φ ρ σ ψ T x) := by
  have hq : fiberProjection φ ρ ψ (ρ (SemidirectProduct.inl (Multiplicative.ofAdd v)) x) =
      ψ v • fiberProjection φ ρ ψ x := by
    apply Subtype.ext
    change weightProjector (normalRepresentation φ ρ) ψ
      (normalRepresentation φ ρ (Multiplicative.ofAdd v) x) =
        ψ v • weightProjector (normalRepresentation φ ρ) ψ x
    rw [weightProjector_commute]
    exact weightProjector_mem (normalRepresentation φ ρ) ψ x v
  change (T (fiberProjection φ ρ ψ (ρ (SemidirectProduct.inl (Multiplicative.ofAdd v)) x)) : F) = _
  rw [hq, map_smul]
  exact ((T (fiberProjection φ ρ ψ x)).property v).symm

omit [Fintype L] in
/-- The projector commutes with the actual little-group action. -/
theorem fiberProjection_little (l : littleGroup φ ψ) (x : E) :
    fiberProjection φ ρ ψ (ρ (SemidirectProduct.inr l.val) x) =
      fiberRepresentation φ ρ ψ l (fiberProjection φ ρ ψ x) := by
  apply Subtype.ext
  have h := weightProjector_covariant (normalRepresentation φ ρ)
    (additiveAction φ l.val) (complementOperator (φ := φ) ρ l.val)
    (complement_covariance φ ρ l.val) ψ x
  rw [l.property] at h
  exact h

omit [Fintype L] in
/-- The lifted map retains the genuine little-group covariance. -/
theorem liftFiber_little
    (T : (fiberRepresentation φ ρ ψ).IntertwiningMap (fiberRepresentation φ σ ψ))
    (l : littleGroup φ ψ) (x : E) :
    liftFiber φ ρ σ ψ T (ρ (SemidirectProduct.inr l.val) x) =
      σ (SemidirectProduct.inr l.val) (liftFiber φ ρ σ ψ T x) := by
  change (T (fiberProjection φ ρ ψ (ρ (SemidirectProduct.inr l.val) x)) : F) = _
  rw [fiberProjection_little]
  have h := congrArg (fun M : weightSpace (normalRepresentation φ ρ) ψ →ₗ[ℂ]
      weightSpace (normalRepresentation φ σ) ψ => M (fiberProjection φ ρ ψ x))
    (T.isIntertwining' l)
  exact congrArg Subtype.val h

/-- The unnormalized average of conjugates over the complement group. -/
noncomputable def sumLift
    (T : (fiberRepresentation φ ρ ψ).IntertwiningMap (fiberRepresentation φ σ ψ)) : E →ₗ[ℂ] F :=
  (Representation.linHom (ρ.comp SemidirectProduct.inr)
    (σ.comp SemidirectProduct.inr)).norm (liftFiber φ ρ σ ψ T)

theorem sumLift_apply
    (T : (fiberRepresentation φ ρ ψ).IntertwiningMap (fiberRepresentation φ σ ψ)) (x : E) :
    sumLift φ ρ σ ψ T x = ∑ l : L,
      σ (SemidirectProduct.inr l)
        (liftFiber φ ρ σ ψ T (ρ (SemidirectProduct.inr l⁻¹) x)) := by
  simp [sumLift, Representation.norm, Representation.linHom_apply]

/-- Reindexing the finite sum makes the lifted average complement-equivariant. -/
theorem sumLift_complement
    (T : (fiberRepresentation φ ρ ψ).IntertwiningMap (fiberRepresentation φ σ ψ))
    (l : L) (x : E) :
    sumLift φ ρ σ ψ T (ρ (SemidirectProduct.inr l) x) =
      σ (SemidirectProduct.inr l) (sumLift φ ρ σ ψ T x) := by
  have hi : sumLift φ ρ σ ψ T ∈
      (Representation.linHom (ρ.comp SemidirectProduct.inr)
        (σ.comp SemidirectProduct.inr)).invariants := by
    intro m
    exact Representation.self_norm_apply _ m (liftFiber φ ρ σ ψ T)
  exact (Representation.mem_linHom_invariants_iff_isIntertwining _).mp hi |>.isIntertwining l x

omit [Fintype V] [Fintype L] in
/-- The concrete normal-complement commutation relation in a representation. -/
theorem normal_complement_relation (l : L) (v : V) (x : E) :
    ρ (SemidirectProduct.inr l) (ρ (SemidirectProduct.inl (Multiplicative.ofAdd v)) x) =
      ρ (SemidirectProduct.inl (φ l (Multiplicative.ofAdd v))) (ρ (SemidirectProduct.inr l) x) :=
  complement_covariance φ ρ l v x

/-- Every averaged conjugate remains normal-subgroup equivariant. -/
theorem sumLift_normal
    (T : (fiberRepresentation φ ρ ψ).IntertwiningMap (fiberRepresentation φ σ ψ))
    (v : V) (x : E) :
    sumLift φ ρ σ ψ T (ρ (SemidirectProduct.inl (Multiplicative.ofAdd v)) x) =
      σ (SemidirectProduct.inl (Multiplicative.ofAdd v)) (sumLift φ ρ σ ψ T x) := by
  rw [sumLift_apply, sumLift_apply, map_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [normal_complement_relation]
  have hnormal := liftFiber_normal φ ρ σ ψ T
    ((φ l⁻¹ (Multiplicative.ofAdd v)).toAdd) (ρ (SemidirectProduct.inr l⁻¹) x)
  simp only [ofAdd_toAdd] at hnormal
  rw [hnormal]
  have h := normal_complement_relation φ σ l
    ((φ l⁻¹ (Multiplicative.ofAdd v)).toAdd)
    (liftFiber φ ρ σ ψ T (ρ (SemidirectProduct.inr l⁻¹) x))
  simpa only [ofAdd_toAdd, map_inv, MulAut.apply_inv_self] using h

/-- A reconstructed map is an actual full semidirect-product intertwiner. -/
noncomputable def sumLiftIntertwiner
    (T : (fiberRepresentation φ ρ ψ).IntertwiningMap (fiberRepresentation φ σ ψ)) :
    ρ.IntertwiningMap σ where
  toLinearMap := sumLift φ ρ σ ψ T
  isIntertwining' g := by
    ext x
    change sumLift φ ρ σ ψ T (ρ g x) = σ g (sumLift φ ρ σ ψ T x)
    rw [← SemidirectProduct.inl_left_mul_inr_right g, map_mul, map_mul]
    change sumLift φ ρ σ ψ T (ρ (SemidirectProduct.inl g.left)
      (ρ (SemidirectProduct.inr g.right) x)) =
      σ (SemidirectProduct.inl g.left)
        (σ (SemidirectProduct.inr g.right) (sumLift φ ρ σ ψ T x))
    have hn := sumLift_normal φ ρ σ ψ T g.left.toAdd (ρ (SemidirectProduct.inr g.right) x)
    simp only [ofAdd_toAdd] at hn
    rw [hn, sumLift_complement]

end Reconstruction
end A32.AnalyticFourierAveraging
