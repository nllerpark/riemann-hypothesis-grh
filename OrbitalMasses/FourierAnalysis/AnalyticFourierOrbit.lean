-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.FourierAnalysis.AnalyticFourierWeights

/-! The common dimension multiplier in finite little-group recursion.
The weight spaces and their decomposition are constructed by Fourier sums.
The transport maps are actual semidirect-product representation operators.
Only the stated single-orbit support condition remains an input; no dimension
equality or induction-fiber equivalence is assumed. -/
namespace A32.AnalyticFourierOrbit
open scoped BigOperators
open A32.AnalyticFourierWeights
attribute [local instance] Classical.propDecidable

section Transport
variable {V E : Type*} [AddCommGroup V]
  [AddCommGroup E] [Module ℂ E]
  (ρ : Representation ℂ (Multiplicative V) E)

/-- The usual contragredient transport of a character. -/
def transportCharacter (α : V ≃+ V) (ψ : AddChar V ℂ) : AddChar V ℂ :=
  ψ.compAddMonoidHom α.symm.toAddMonoidHom

/-- A concrete covariant linear automorphism identifies the actual eigenspaces. -/
noncomputable def weightTransport (α : V ≃+ V) (T : E ≃ₗ[ℂ] E)
    (hT : ∀ (v : V) (x : E), T (ρ (Multiplicative.ofAdd v) x) =
      ρ (Multiplicative.ofAdd (α v)) (T x)) (ψ : AddChar V ℂ) :
    weightSpace ρ ψ ≃ₗ[ℂ] weightSpace ρ (transportCharacter α ψ) where
  toFun x := ⟨T x, by
    intro v
    have h := hT (α.symm v) x
    rw [α.apply_symm_apply] at h
    rw [← h, x.property (α.symm v), map_smul]
    rfl⟩
  invFun y := ⟨T.symm y, by
    intro v
    apply T.injective
    rw [hT, map_smul, T.apply_symm_apply]
    have h := y.property (α v)
    simpa [transportCharacter] using h⟩
  left_inv x := by apply Subtype.ext; exact T.symm_apply_apply x
  right_inv y := by apply Subtype.ext; exact T.apply_symm_apply y
  map_add' x y := by apply Subtype.ext; exact T.map_add x y
  map_smul' c x := by apply Subtype.ext; exact T.map_smul c x

end Transport

section Semidirect
variable {V L E : Type*} [AddCommGroup V]
  [Group L] [AddCommGroup E] [Module ℂ E]
  (φ : L →* MulAut (Multiplicative V))
  (ρ : Representation ℂ ((Multiplicative V) ⋊[φ] L) E)

/-- Restriction to the genuine abelian normal subgroup. -/
abbrev normalRepresentation : Representation ℂ (Multiplicative V) E :=
  ρ.comp SemidirectProduct.inl

/-- The additive automorphism underlying the semidirect-product action. -/
def additiveAction (l : L) : V ≃+ V := AddEquiv.toMultiplicative.symm (φ l)

/-- The actual invertible representation operator attached to l. -/
noncomputable def complementOperator (l : L) : E ≃ₗ[ℂ] E :=
  LinearMap.GeneralLinearGroup.toLinearEquiv (ρ.asGroupHom (SemidirectProduct.inr l))

/-- Covariance follows from multiplication in the concrete semidirect product. -/
theorem complement_covariance (l : L) (v : V) (x : E) :
    complementOperator (φ := φ) ρ l (normalRepresentation φ ρ (Multiplicative.ofAdd v) x) =
      normalRepresentation φ ρ (Multiplicative.ofAdd (additiveAction φ l v))
        (complementOperator (φ := φ) ρ l x) := by
  change ρ (SemidirectProduct.inr l) (ρ (SemidirectProduct.inl (Multiplicative.ofAdd v)) x) =
    ρ (SemidirectProduct.inl (φ l (Multiplicative.ofAdd v))) (ρ (SemidirectProduct.inr l) x)
  simp only [← Module.End.mul_apply, ← map_mul]
  congr 2
  rw [SemidirectProduct.inl_aut, map_inv]
  group

/-- The fiber equivalence is induced by the actual group operator, not postulated. -/
noncomputable def semidirectWeightTransport (l : L) (ψ : AddChar V ℂ) :
    weightSpace (normalRepresentation φ ρ) ψ ≃ₗ[ℂ]
      weightSpace (normalRepresentation φ ρ) (transportCharacter (additiveAction φ l) ψ) :=
  weightTransport (normalRepresentation φ ρ) (additiveAction φ l)
    (complementOperator (φ := φ) ρ l) (complement_covariance φ ρ l) ψ

/-- The explicit character orbit, as a finite set with duplicates removed. -/
noncomputable def characterOrbit [Fintype L] (ψ : AddChar V ℂ) : Finset (AddChar V ℂ) :=
  Finset.univ.image (fun l : L => transportCharacter (additiveAction φ l) ψ)

end Semidirect
end A32.AnalyticFourierOrbit
