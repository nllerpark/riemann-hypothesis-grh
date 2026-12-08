-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.IntegralGeometry.AnalyticInductionRestriction
import OrbitalMasses.FourierAnalysis.AnalyticFourierHomEquiv

/-! Concrete induced Fourier-fiber identification by restriction and phase reconstruction.
The subgroup splitting and admissible-character orbit condition are explicit
algebraic hypotheses. No representation/fiber equivalence is assumed. -/
namespace A32.AnalyticInducedFourierFiber
open A32.AnalyticFourierWeights A32.AnalyticFourierOrbit
open A32.AnalyticFourierInducedSupport A32.AnalyticFourierIntertwiners
open A32.AnalyticInductionRestriction
attribute [local instance] Classical.propDecidable

variable {V L : Type*} [AddCommGroup V] [Fintype V] [Group L] [Fintype L]
  (φ : L →* MulAut (Multiplicative V))
  (H : Subgroup ((Multiplicative V) ⋊[φ] L)) (χ : H →* ℂˣ)
  (ψ : AddChar V ℂ)

/-- The actual complement subgroup contained in the inducing group. -/
def inducingComplement : Subgroup L := H.comap SemidirectProduct.inr

def complementToH : inducingComplement φ H →* H where
  toFun b := ⟨SemidirectProduct.inr b.val,b.property⟩
  map_one' := by apply Subtype.ext; exact map_one _
  map_mul' _ _ := by apply Subtype.ext; exact map_mul _ _ _

def complementCharacter : inducingComplement φ H →* ℂˣ := χ.comp (complementToH φ H)

/-- The literal normal-character restriction condition at a complement element. -/
def admissible (l : L) : Prop := ∀ (v : V)
    (hv : SemidirectProduct.inl (Multiplicative.ofAdd v) ∈ H),
  (χ ⟨SemidirectProduct.inl (Multiplicative.ofAdd v),hv⟩ : ℂ) =
    ψ ((φ l⁻¹ (Multiplicative.ofAdd v)).toAdd)

/-- The exact phase forced by right-normal-character covariance. -/
noncomputable def phase (p : (Multiplicative V) ⋊[φ] L) : ℂ :=
  ψ.toMonoidHom (φ p.right⁻¹ p.left)

omit [Fintype V] [Fintype L] in
theorem phase_inr (l : L) : phase φ ψ (SemidirectProduct.inr l) = 1 := by
  simp [phase]

omit [Fintype V] [Fintype L] in
theorem phase_left_inr (l : L) (p : (Multiplicative V) ⋊[φ] L) :
    phase φ ψ (SemidirectProduct.inr l * p) = phase φ ψ p := by
  simp [phase, mul_inv_rev, map_mul, MulAut.mul_apply, map_inv]

omit [Fintype V] [Fintype L] in
theorem phase_left_normal (v : V) (p : (Multiplicative V) ⋊[φ] L) :
    phase φ ψ (SemidirectProduct.inl (Multiplicative.ofAdd v) * p) =
      ψ ((φ p.right⁻¹ (Multiplicative.ofAdd v)).toAdd) * phase φ ψ p := by
  simp [phase, map_mul]

omit [Fintype V] [Fintype L] in
theorem phase_right_normal (v : V) (p : (Multiplicative V) ⋊[φ] L) :
    phase φ ψ (p * SemidirectProduct.inl (Multiplicative.ofAdd v)) =
      phase φ ψ p * ψ v := by
  simp [phase, map_mul, map_inv]

omit [Fintype V] [Fintype L] in
/-- An actual induced Fourier-fiber function is determined by its complement values. -/
theorem weight_function_phase
    (f : weightSpace (normalInducedRepresentation φ H χ) ψ)
    (p : (Multiplicative V) ⋊[φ] L) :
    f.val.val p = phase φ ψ p * f.val.val (SemidirectProduct.inr p.right) := by
  have h := induced_weight_right φ H χ ψ f
    ((φ p.right⁻¹ p.left).toAdd) (SemidirectProduct.inr p.right)
  simp only [ofAdd_toAdd] at h
  have he : SemidirectProduct.inr p.right * SemidirectProduct.inl (φ p.right⁻¹ p.left) = p := by
    ext <;> simp [map_inv]
  rw [he] at h
  exact h

/-- The only support input: exact normal-character admissibility is the product B*Lψ. -/
def OrbitCondition : Prop := ∀ l : L, admissible φ H χ ψ l ↔
  productSupport (inducingComplement φ H) (littleGroup φ ψ) l

/-- Restriction of a Fourier-fiber function to complement elements. -/
noncomputable def restrictFiber (hO : OrbitCondition φ H χ ψ)
    (f : weightSpace (normalInducedRepresentation φ H χ) ψ) :
    supportedSpace (inducingComplement φ H) (littleGroup φ ψ) (complementCharacter φ H χ) :=
  ⟨⟨fun l => f.val.val (SemidirectProduct.inr l), by
    intro b l
    change f.val.val (SemidirectProduct.inr (b.val*l)) =
      (χ (complementToH φ H b) : ℂ)*f.val.val (SemidirectProduct.inr l)
    rw [map_mul]
    exact f.val.property (complementToH φ H b) (SemidirectProduct.inr l)⟩, by
    intro l hl
    by_contra hn
    apply hl
    apply (hO l).mp
    intro v hv
    exact induced_weight_character_match φ H χ ψ f (SemidirectProduct.inr l) hn v hv⟩

/-- Reconstruction before verifying the inducing covariance. -/
noncomputable def restoreFunction
    (a : supportedSpace (inducingComplement φ H) (littleGroup φ ψ) (complementCharacter φ H χ))
    (p : (Multiplicative V) ⋊[φ] L) : ℂ := phase φ ψ p * a.val.val p.right

/-- The concrete split-subgroup hypothesis: the complement part of every h lies in H. -/
def SplitCondition : Prop := ∀ h : H, SemidirectProduct.inr h.val.right ∈ H

omit [Fintype V] [Fintype L] in
/-- The restored function satisfies actual H-character covariance. -/
theorem restore_covariance (hS : SplitCondition φ H) (hO : OrbitCondition φ H χ ψ)
    (a : supportedSpace (inducingComplement φ H) (littleGroup φ ψ) (complementCharacter φ H χ))
    (h : H) (p : (Multiplicative V) ⋊[φ] L) :
    restoreFunction φ H χ ψ a (h.val*p) = (χ h : ℂ)*restoreFunction φ H χ ψ a p := by
  let b : inducingComplement φ H := ⟨h.val.right,hS h⟩
  let u : V := (φ h.val.right⁻¹ h.val.left).toAdd
  have he : SemidirectProduct.inr b.val * SemidirectProduct.inl (Multiplicative.ofAdd u) = h.val := by
    ext <;> simp [b,u,map_inv]
  have hu : SemidirectProduct.inl (Multiplicative.ofAdd u) ∈ H := by
    have hh := H.mul_mem (H.inv_mem (hS h)) h.property
    have he' : (SemidirectProduct.inr b.val)⁻¹*h.val =
        SemidirectProduct.inl (Multiplicative.ofAdd u) := by rw [← he]; group
    rwa [he'] at hh
  have ha := a.val.property b p.right
  change a.val.val (h.val.right*p.right) =
    (complementCharacter φ H χ b : ℂ)*a.val.val p.right at ha
  unfold restoreFunction
  change phase φ ψ (h.val*p)*a.val.val (h.val.right*p.right) =
    (χ h : ℂ)*(phase φ ψ p*a.val.val p.right)
  rw [ha]
  by_cases haz : a.val.val p.right = 0
  · simp [haz]
  have hl : productSupport (inducingComplement φ H) (littleGroup φ ψ) p.right := by
    by_contra hn
    exact haz (a.property p.right hn)
  have hm := (hO p.right).mpr hl u hu
  have hp : phase φ ψ (h.val*p) = (χ ⟨SemidirectProduct.inl (Multiplicative.ofAdd u),hu⟩ : ℂ)*phase φ ψ p := by
    rw [← he, mul_assoc, phase_left_inr, phase_left_normal, ← hm]
  have hch : (χ h : ℂ) = (complementCharacter φ H χ b : ℂ)*
      (χ ⟨SemidirectProduct.inl (Multiplicative.ofAdd u),hu⟩ : ℂ) := by
    have heH : complementToH φ H b * ⟨SemidirectProduct.inl (Multiplicative.ofAdd u),hu⟩ = h :=
      Subtype.ext he
    have hc := congrArg (fun z : ℂˣ => (z : ℂ))
      (χ.map_mul (complementToH φ H b) ⟨SemidirectProduct.inl (Multiplicative.ofAdd u),hu⟩)
    rw [heH] at hc
    exact hc
  rw [hp,hch]
  ring

/-- Reconstruction is a genuine element of the actual induced Fourier fiber. -/
noncomputable def restoreFiber (hS : SplitCondition φ H) (hO : OrbitCondition φ H χ ψ)
    (a : supportedSpace (inducingComplement φ H) (littleGroup φ ψ) (complementCharacter φ H χ)) :
    weightSpace (normalInducedRepresentation φ H χ) ψ :=
  ⟨⟨restoreFunction φ H χ ψ a,by
    intro h p
    exact restore_covariance φ H χ ψ hS hO a h p⟩,by
    intro v
    apply Subtype.ext
    funext p
    change phase φ ψ (p*SemidirectProduct.inl (Multiplicative.ofAdd v))*
      a.val.val (p*SemidirectProduct.inl (Multiplicative.ofAdd v)).right =
        ψ v*(phase φ ψ p*a.val.val p.right)
    simp only [SemidirectProduct.mul_right,SemidirectProduct.right_inl,mul_one]
    rw [phase_right_normal]
    ring⟩

/-- Explicit phase restriction/reconstruction linear equivalence. -/
noncomputable def phaseEquiv (hS : SplitCondition φ H) (hO : OrbitCondition φ H χ ψ) :
    weightSpace (normalInducedRepresentation φ H χ) ψ ≃ₗ[ℂ]
      supportedSpace (inducingComplement φ H) (littleGroup φ ψ) (complementCharacter φ H χ) where
  toFun := restrictFiber φ H χ ψ hO
  invFun := restoreFiber φ H χ ψ hS hO
  left_inv f := by
    apply Subtype.ext
    apply Subtype.ext
    funext p
    exact (weight_function_phase φ H χ ψ f p).symm
  right_inv a := by
    apply Subtype.ext
    apply Subtype.ext
    funext l
    change phase φ ψ (SemidirectProduct.inr l)*a.val.val l = a.val.val l
    rw [phase_inr,one_mul]
  map_add' f g := by apply Subtype.ext; apply Subtype.ext; rfl
  map_smul' c f := by apply Subtype.ext; apply Subtype.ext; rfl

/-- The phase equivalence preserves the actual right little-group action. -/
noncomputable def phaseRepresentationEquiv
    (hS : SplitCondition φ H) (hO : OrbitCondition φ H χ ψ) :
    (fiberRepresentation φ (Representation.coind H.subtype (scalarRepresentation χ)) ψ).Equiv
      (supportedRepresentation (inducingComplement φ H) (littleGroup φ ψ) (complementCharacter φ H χ)) :=
  .mk (phaseEquiv φ H χ ψ hS hO) (fun k => by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    apply Subtype.ext
    funext l
    change f.val.val (SemidirectProduct.inr l * SemidirectProduct.inr k.val) =
      f.val.val (SemidirectProduct.inr (l*k.val))
    rw [map_mul])

/-- The actual induced Fourier-fiber identification (H3), with concrete
subgroup splitting and literal character-orbit hypotheses. -/
noncomputable def inducedFiberEquiv (hS : SplitCondition φ H) (hO : OrbitCondition φ H χ ψ) :
    (fiberRepresentation φ (Representation.coind H.subtype (scalarRepresentation χ)) ψ).Equiv
      (Representation.coind
        (intersectionToK (inducingComplement φ H) (littleGroup φ ψ))
        (scalarRepresentation ((complementCharacter φ H χ).comp
          (intersection (inducingComplement φ H) (littleGroup φ ψ)).subtype))) :=
  (phaseRepresentationEquiv φ H χ ψ hS hO).trans
    (restrictionRepresentationEquiv (inducingComplement φ H) (littleGroup φ ψ) (complementCharacter φ H χ))

end A32.AnalyticInducedFourierFiber
