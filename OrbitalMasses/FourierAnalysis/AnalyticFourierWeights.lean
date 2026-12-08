-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import Mathlib

/-! Concrete finite Fourier decomposition of a complex representation.
The projectors are explicit sums of actual representation operators. Their
range, orthogonality and completeness are proved, not supplied as hypotheses.
This is the spectral component of the finite little-group recursion; no
induction-fiber equivalence or arithmetic estimate is assumed here. -/
namespace A32.AnalyticFourierWeights
open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {V E : Type*} [AddCommGroup V] [Fintype V]
  [AddCommGroup E] [Module ℂ E]
  (ρ : Representation ℂ (Multiplicative V) E)

/-- The genuine character eigenspace for restriction to the abelian group. -/
def weightSpace (ψ : AddChar V ℂ) : Submodule ℂ E where
  carrier := {x | ∀ v : V, ρ (Multiplicative.ofAdd v) x = ψ v • x}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy v
    simp [hx v, hy v, smul_add]
  smul_mem' := by
    intro c x hx v
    rw [map_smul, hx v, smul_comm]

/-- The exact character projector, normalized by the finite group cardinality. -/
noncomputable def weightProjector (ψ : AddChar V ℂ) : E →ₗ[ℂ] E :=
  (Fintype.card V : ℂ)⁻¹ • ∑ v : V, ψ (-v) • ρ (Multiplicative.ofAdd v)

theorem weightProjector_apply (ψ : AddChar V ℂ) (x : E) :
    weightProjector ρ ψ x = (Fintype.card V : ℂ)⁻¹ •
      ∑ v : V, ψ (-v) • ρ (Multiplicative.ofAdd v) x := by
  simp [weightProjector]

omit [Fintype V] in
theorem representation_add (u v : V) (x : E) :
    ρ (Multiplicative.ofAdd (u+v)) x =
      ρ (Multiplicative.ofAdd u) (ρ (Multiplicative.ofAdd v) x) := by
  exact congrArg (fun T : Module.End ℂ E => T x)
    (ρ.map_mul (Multiplicative.ofAdd u) (Multiplicative.ofAdd v))

/-- Applying the explicit Fourier projector produces the claimed eigenspace. -/
theorem weightProjector_mem (ψ : AddChar V ℂ) (x : E) :
    weightProjector ρ ψ x ∈ weightSpace ρ ψ := by
  intro u
  rw [weightProjector_apply]
  simp only [map_smul, map_sum]
  simp_rw [← representation_add]
  rw [smul_comm (ψ u) ((Fintype.card V : ℂ)⁻¹)
    (∑ v : V, ψ (-v) • ρ (Multiplicative.ofAdd v) x)]
  congr 1
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.addLeft u) _ _ ?_
  intro v
  change ψ (-v) • ρ (Multiplicative.ofAdd (u+v)) x =
    ψ u • (ψ (-(u+v)) • ρ (Multiplicative.ofAdd (u+v)) x)
  rw [smul_smul, ← ψ.map_add_eq_mul]
  congr 2
  abel

/-- The explicit projector is the identity on its own weight space. -/
theorem weightProjector_eq_self (ψ : AddChar V ℂ) {x : E}
    (hx : x ∈ weightSpace ρ ψ) : weightProjector ρ ψ x = x := by
  have hc : (Fintype.card V : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [weightProjector_apply]
  have hs (v : V) : ψ (-v) • ρ (Multiplicative.ofAdd v) x = x := by
    rw [hx v, smul_smul, ← ψ.map_add_eq_mul]
    simp
  simp_rw [hs]
  simp [← Nat.cast_smul_eq_nsmul ℂ, hc]

/-- Distinct character eigenspaces have zero intersection. -/
theorem weightSpace_intersection_eq_zero {ψ χ : AddChar V ℂ} (hne : ψ ≠ χ)
    {x : E} (hψ : x ∈ weightSpace ρ ψ) (hχ : x ∈ weightSpace ρ χ) : x = 0 := by
  have hex : ∃ v : V, ψ v ≠ χ v := by
    by_contra! hh
    exact hne (DFunLike.ext _ _ hh)
  obtain ⟨v,hv⟩ := hex
  have hz : (ψ v-χ v) • x = 0 := by rw [sub_smul, ← hψ v, ← hχ v, sub_self]
  exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hv)

/-- Every Fourier projector commutes with every abelian representation operator. -/
theorem weightProjector_commute (ψ : AddChar V ℂ) (u : V) (x : E) :
    weightProjector ρ ψ (ρ (Multiplicative.ofAdd u) x) =
      ρ (Multiplicative.ofAdd u) (weightProjector ρ ψ x) := by
  simp only [weightProjector_apply, map_smul, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  congr 1
  rw [← representation_add, ← representation_add, add_comm]

/-- A projector annihilates all other actual eigenspaces. -/
theorem weightProjector_eq_zero {ψ χ : AddChar V ℂ} (hne : ψ ≠ χ)
    {x : E} (hx : x ∈ weightSpace ρ χ) : weightProjector ρ ψ x = 0 := by
  apply weightSpace_intersection_eq_zero ρ hne (weightProjector_mem ρ ψ x)
  intro v
  rw [← weightProjector_commute, hx v, map_smul]

/-- Completeness is derived from finite Pontryagin duality, not assumed. -/
theorem sum_weightProjector (x : E) :
    ∑ ψ : AddChar V ℂ, weightProjector ρ ψ x = x := by
  classical
  have hc : (Fintype.card V : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [weightProjector_apply]
  rw [← Finset.smul_sum, Finset.sum_comm]
  simp_rw [← Finset.sum_smul, AddChar.sum_apply_eq_ite]
  simp [hc]

end A32.AnalyticFourierWeights
