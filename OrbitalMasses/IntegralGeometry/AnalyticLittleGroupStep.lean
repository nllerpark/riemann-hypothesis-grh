-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.FourierAnalysis.AnalyticInducedFourierFiber

/-! A concrete one-step finite little-group endomorphism reduction.
All Fourier decomposition, Hom preservation and induced-fiber identification
are constructed. Inputs are only subgroup splitting, an extending character,
and transitivity of the actual extension set under the actual complement. -/
namespace A32.AnalyticLittleGroupStep
open scoped BigOperators
open A32.AnalyticFourierWeights A32.AnalyticFourierOrbit
open A32.AnalyticFourierInducedSupport A32.AnalyticFourierIntertwiners
open A32.AnalyticFourierHomEquiv A32.AnalyticInductionRestriction
open A32.AnalyticInducedFourierFiber
attribute [local instance] Classical.propDecidable

section CharacterOrbit
variable {V L : Type*} [AddCommGroup V] [Group L]
  (φ : L →* MulAut (Multiplicative V))
  (H : Subgroup ((Multiplicative V) ⋊[φ] L)) (χ : H →* ℂˣ)

/-- Literal extension of the inducing character from the normal intersection. -/
def ExtendsNormal (ω : AddChar V ℂ) : Prop := ∀ (v : V)
    (hv : SemidirectProduct.inl (Multiplicative.ofAdd v) ∈ H),
  (χ ⟨SemidirectProduct.inl (Multiplicative.ofAdd v),hv⟩ : ℂ) = ω v

/-- Admissibility is precisely extension by the conjugate character. -/
theorem admissible_iff_extends (ψ : AddChar V ℂ) (l : L) :
    admissible φ H χ ψ l ↔
      ExtendsNormal φ H χ (transportCharacter (additiveAction φ l) ψ) := by
  simp [admissible,ExtendsNormal,transportCharacter,additiveAction,map_inv]

/-- The actual complement preserves the actual extension set by subgroup
conjugation and the one-dimensional inducing character. -/
theorem extends_transport (ψ : AddChar V ℂ) (hψ : ExtendsNormal φ H χ ψ)
    (b : inducingComplement φ H) :
    ExtendsNormal φ H χ (transportCharacter (additiveAction φ b.val) ψ) := by
  intro v hv
  let u : V := (φ b.val⁻¹ (Multiplicative.ofAdd v)).toAdd
  let c : H := (complementToH φ H b)⁻¹ *
    ⟨SemidirectProduct.inl (Multiplicative.ofAdd v),hv⟩ * complementToH φ H b
  have he : c.val = SemidirectProduct.inl (Multiplicative.ofAdd u) := by
    change (SemidirectProduct.inr b.val)⁻¹ * SemidirectProduct.inl (Multiplicative.ofAdd v) *
      SemidirectProduct.inr b.val = SemidirectProduct.inl (φ b.val⁻¹ (Multiplicative.ofAdd v))
    rw [SemidirectProduct.inl_aut, map_inv, inv_inv]
  have hu : SemidirectProduct.inl (Multiplicative.ofAdd u) ∈ H := he ▸ c.property
  have hc : χ ⟨SemidirectProduct.inl (Multiplicative.ofAdd u),hu⟩ =
      χ ⟨SemidirectProduct.inl (Multiplicative.ofAdd v),hv⟩ := by
    have heH : (⟨SemidirectProduct.inl (Multiplicative.ofAdd u),hu⟩ : H) = c :=
      Subtype.ext he.symm
    rw [heH]
    simp [c,mul_comm,mul_left_comm]
  calc
    _ = (χ ⟨SemidirectProduct.inl (Multiplicative.ofAdd u),hu⟩ : ℂ) :=
      congrArg (fun z : ℂˣ => (z : ℂ)) hc.symm
    _ = ψ u := hψ u hu
    _ = _ := by simp [transportCharacter,additiveAction,u,map_inv]

/-- B-transitivity of the literal extension set implies exactly the B*Lψ
support condition required by the explicit induced Fourier-fiber construction. -/
theorem orbitCondition_of_transitive (ψ : AddChar V ℂ)
    (hψ : ExtendsNormal φ H χ ψ)
    (htrans : ∀ ω : AddChar V ℂ, ExtendsNormal φ H χ ω →
      ∃ b : inducingComplement φ H, transportCharacter (additiveAction φ b.val) ψ = ω) :
    OrbitCondition φ H χ ψ := by
  intro l
  constructor
  · intro hl
    obtain ⟨b,hb⟩ := htrans _ ((admissible_iff_extends φ H χ ψ l).mp hl)
    have hk : b.val⁻¹*l ∈ littleGroup φ ψ := by
      change transportCharacter (additiveAction φ (b.val⁻¹*l)) ψ = ψ
      rw [character_mul,← hb,← character_mul,inv_mul_cancel,character_one]
    exact ⟨b,⟨b.val⁻¹*l,hk⟩,by simp⟩
  · rintro ⟨b,k,rfl⟩
    apply (admissible_iff_extends φ H χ ψ _).mpr
    rw [character_mul,k.property]
    exact extends_transport φ H χ ψ hψ b

end CharacterOrbit

section Reduction
variable {V L : Type*} [AddCommGroup V] [Fintype V] [Group L] [Fintype L]
  (φ : L →* MulAut (Multiplicative V))
  (H : Subgroup ((Multiplicative V) ⋊[φ] L)) (χ : H →* ℂˣ)
  (ψ : AddChar V ℂ)

/-- The orbit support needed for Hom preservation follows from actual
induced-function equations and B-transitivity, not an assumed support axiom. -/
theorem induced_single_orbit_support
    (htrans : ∀ ω : AddChar V ℂ, ExtendsNormal φ H χ ω →
      ∃ b : inducingComplement φ H, transportCharacter (additiveAction φ b.val) ψ = ω)
    (ω : AddChar V ℂ) (hω : ω ∉ characterOrbit φ ψ) :
    weightSpace (normalInducedRepresentation φ H χ) ω = ⊥ := by
  apply induced_weightSpace_eq_bot φ H χ ω
  intro p
  by_contra! hc
  have ha : admissible φ H χ ω p.right := hc
  obtain ⟨b,hb⟩ := htrans _ ((admissible_iff_extends φ H χ ω p.right).mp ha)
  have ht := congrArg (fun ξ : AddChar V ℂ =>
    transportCharacter (additiveAction φ p.right⁻¹) ξ) hb
  rw [← character_mul,← character_mul,inv_mul_cancel,character_one] at ht
  apply hω
  exact Finset.mem_image.mpr ⟨p.right⁻¹*b.val,Finset.mem_univ _,ht⟩

noncomputable abbrev fullInducedRepresentation :=
  Representation.coind H.subtype (scalarRepresentation χ)

noncomputable abbrev smallInducedRepresentation :=
  Representation.coind
    (intersectionToK (inducingComplement φ H) (littleGroup φ ψ))
    (scalarRepresentation ((complementCharacter φ H χ).comp
      (intersection (inducingComplement φ H) (littleGroup φ ψ)).subtype))

end Reduction

section Conjugation
variable {G E F : Type*} [Group G] [AddCommGroup E] [Module ℂ E]
  [AddCommGroup F] [Module ℂ F]
  {ρ : Representation ℂ G E} {σ : Representation ℂ G F}

/-- Conjugation by an actual representation equivalence identifies endomorphisms. -/
noncomputable def endCongr (e : ρ.Equiv σ) :
    ρ.IntertwiningMap ρ ≃ₗ[ℂ] σ.IntertwiningMap σ where
  toFun T := e.toIntertwiningMap.comp (T.comp e.symm.toIntertwiningMap)
  invFun T := e.symm.toIntertwiningMap.comp (T.comp e.toIntertwiningMap)
  left_inv T := by
    ext x
    change e.symm (e (T (e.symm (e x)))) = T x
    simp
  right_inv T := by
    ext x
    change e (e.symm (T (e (e.symm x)))) = T x
    simp
  map_add' T S := by
    ext x
    change e (T (e.symm x)+S (e.symm x)) = e (T (e.symm x))+e (S (e.symm x))
    exact map_add e _ _
  map_smul' c T := by
    ext x
    change e (c • T (e.symm x)) = c • e (T (e.symm x))
    exact map_smul e c _

end Conjugation

section OneStep
variable {V L : Type*} [AddCommGroup V] [Fintype V] [Group L] [Fintype L]
  (φ : L →* MulAut (Multiplicative V))
  (H : Subgroup ((Multiplicative V) ⋊[φ] L)) (χ : H →* ℂˣ)
  (ψ : AddChar V ℂ)

set_option backward.isDefEq.respectTransparency false in
/-- The complete one-step endomorphism reduction underlying M1. Its inputs
are literal split-subgroup and extension-orbit data; all representation
identifications and Hom preservation are proved by explicit constructions. -/
noncomputable def oneStepEndEquiv
    (hS : SplitCondition φ H) (hψ : ExtendsNormal φ H χ ψ)
    (htrans : ∀ ω : AddChar V ℂ, ExtendsNormal φ H χ ω →
      ∃ b : inducingComplement φ H, transportCharacter (additiveAction φ b.val) ψ = ω) :
    (fullInducedRepresentation φ H χ).IntertwiningMap (fullInducedRepresentation φ H χ) ≃ₗ[ℂ]
      (smallInducedRepresentation φ H χ ψ).IntertwiningMap (smallInducedRepresentation φ H χ ψ) := by
  let e := inducedFiberEquiv φ H χ ψ hS
    (orbitCondition_of_transitive φ H χ ψ hψ htrans)
  let f := intertwinerEquiv φ (fullInducedRepresentation φ H χ)
    (fullInducedRepresentation φ H χ) ψ (induced_single_orbit_support φ H χ ψ htrans)
  have he : (fiberRepresentation φ (fullInducedRepresentation φ H χ) ψ).Equiv
      (smallInducedRepresentation φ H χ ψ) := e
  exact f.trans (endCongr (G := littleGroup φ ψ)
    (E := weightSpace (normalInducedRepresentation φ H χ) ψ)
    (F := smallSpace (inducingComplement φ H) (littleGroup φ ψ) (complementCharacter φ H χ)) he)


end OneStep
end A32.AnalyticLittleGroupStep
