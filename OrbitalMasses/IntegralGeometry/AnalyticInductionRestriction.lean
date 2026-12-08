-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.FourierAnalysis.AnalyticFourierInducedSupport

/-! A concrete single-double-coset induction restriction equivalence.
Functions on G with left B-character covariance and support B*K restrict to
induced functions on K from B∩K. Extension is an explicit finite average.
This is the function-space component of the remaining M1 Fourier-fiber step. -/
namespace A32.AnalyticInductionRestriction
open scoped BigOperators
open A32.AnalyticFourierInducedSupport
attribute [local instance] Classical.propDecidable

variable {G : Type*} [Group G] [Fintype G]
  (B K : Subgroup G) (η : B →* ℂˣ)

/-- Intersection, viewed inside the left covariance group B. -/
def intersection : Subgroup B := K.comap B.subtype

/-- The actual inclusion of B∩K into K. -/
def intersectionToK : intersection B K →* K where
  toFun j := ⟨j.val.val,j.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The smaller induced-function model on K. -/
noncomputable abbrev smallSpace :=
  Representation.coindV (intersectionToK B K)
    (scalarRepresentation (η.comp (intersection B K).subtype))

/-- The ambient left-covariant functions on G. -/
noncomputable abbrev largeSpace := Representation.coindV B.subtype (scalarRepresentation η)

/-- Membership in the one double coset B*1*K. -/
def productSupport (g : G) : Prop := ∃ (b : B) (k : K), b.val*k.val=g

/-- The concrete support subspace of the ambient induced-function model. -/
def supportedSpace : Submodule ℂ (largeSpace B η) where
  carrier := {F | ∀ g, ¬ productSupport B K g → F.val g=0}
  zero_mem' := by simp
  add_mem' := by intro F H hF hH g hg; exact by simp [hF g hg,hH g hg]
  smul_mem' := by intro c F hF g hg; exact by simp [hF g hg]

/-- Zero extension off K, without a choice of coset representatives. -/
noncomputable def zeroExtension (f : K → ℂ) (g : G) : ℂ :=
  if hg : g ∈ K then f ⟨g,hg⟩ else 0

/-- Explicit extension from the smaller induced model. -/
noncomputable def extension (f : smallSpace B K η) (g : G) : ℂ :=
  (Fintype.card (intersection B K) : ℂ)⁻¹ *
    ∑ b : B, (η b : ℂ) * zeroExtension K f.val (b.val⁻¹*g)

/-- Finite averaging enforces the exact left B-character covariance. -/
theorem extension_covariance (f : smallSpace B K η) (a : B) (g : G) :
    extension B K η f (a.val*g) = (η a : ℂ)*extension B K η f g := by
  unfold extension
  rw [mul_left_comm (η a : ℂ)]
  congr 1
  rw [Finset.mul_sum]
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft a) _ _ ?_
  intro b
  simp [map_mul, mul_assoc]

/-- The averaged extension is supported on the actual product B*K. -/
theorem extension_zero_off (f : smallSpace B K η) (g : G)
    (hg : ¬ productSupport B K g) : extension B K η f g = 0 := by
  have hz (b : B) : b.val⁻¹*g ∉ K := by
    intro hk
    apply hg
    refine ⟨b,⟨b.val⁻¹*g,hk⟩,?_⟩
    simp
  simp [extension,zeroExtension,hz]

omit [Fintype G] in
/-- A summand at k∈K is f(k) exactly when b lies in B∩K. -/
theorem extension_term_at_K (f : smallSpace B K η) (b : B) (k : K) :
    (η b : ℂ)*zeroExtension K f.val (b.val⁻¹*k.val) =
      if b.val ∈ K then f.val k else 0 := by
  by_cases hb : b.val ∈ K
  · have hbk : b.val⁻¹*k.val ∈ K := K.mul_mem (K.inv_mem hb) k.property
    rw [zeroExtension, dite_eq_left hbk, ite_eq_left hb]
    let j : intersection B K := ⟨b,hb⟩
    have he : (⟨b.val⁻¹*k.val,hbk⟩ : K) = intersectionToK B K j⁻¹ * k := rfl
    rw [he,f.property]
    change (η b : ℂ)*((η b⁻¹ : ℂ)*f.val k)=f.val k
    simp
  · have hbk : b.val⁻¹*k.val ∉ K := by
      intro hh
      apply hb
      have h := K.mul_mem k.property (K.inv_mem hh)
      convert h using 1
      group
    simp [zeroExtension,hbk,hb]

/-- Restriction after the explicit extension is exactly the original function. -/
theorem extension_at_K (f : smallSpace B K η) (k : K) :
    extension B K η f k.val = f.val k := by
  have hc : (Fintype.card (intersection B K) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  unfold extension
  simp_rw [extension_term_at_K]
  have hs : (∑ b : B, if b.val ∈ K then f.val k else 0) =
      (Fintype.card (intersection B K) : ℂ) * f.val k := by
    have hcard : Fintype.card (intersection B K) =
        (Finset.univ.filter (fun b : B => b.val ∈ K)).card :=
      Fintype.card_subtype (fun b : B => b.val ∈ K)
    rw [hcard]
    simp [Finset.sum_ite]
  rw [hs]
  field_simp

/-- Actual restriction of a supported ambient induced function to K. -/
noncomputable def restriction (F : supportedSpace B K η) : smallSpace B K η :=
  ⟨fun k => F.val.val k.val, by
    intro j k
    exact F.val.property j.val k.val⟩

/-- The extension as an element of the supported ambient coinduced space. -/
noncomputable def extensionSupported (f : smallSpace B K η) : supportedSpace B K η :=
  ⟨⟨extension B K η f, by
      intro b g
      exact extension_covariance B K η f b g⟩,
    extension_zero_off B K η f⟩

/-- The inverse identity follows by B-covariance and actual B*K support. -/
theorem extension_restriction (F : supportedSpace B K η) :
    extensionSupported B K η (restriction B K η F) = F := by
  apply Subtype.ext
  apply Subtype.ext
  funext g
  by_cases hg : productSupport B K g
  · obtain ⟨b,k,rfl⟩ := hg
    change extension B K η (restriction B K η F) (b.val*k.val) = F.val.val (b.val*k.val)
    rw [extension_covariance,extension_at_K]
    exact (F.val.property b k.val).symm
  · exact (extension_zero_off B K η (restriction B K η F) g hg).trans (F.property g hg).symm

/-- A concrete linear equivalence, with an explicit average as inverse. -/
noncomputable def restrictionEquiv : supportedSpace B K η ≃ₗ[ℂ] smallSpace B K η where
  toFun := restriction B K η
  invFun := extensionSupported B K η
  left_inv := extension_restriction B K η
  right_inv f := by
    apply Subtype.ext
    funext k
    exact extension_at_K B K η f k
  map_add' F H := by apply Subtype.ext; rfl
  map_smul' c F := by apply Subtype.ext; rfl

omit [Fintype G] in
/-- The support B*K is stable under the actual right K action. -/
theorem productSupport_mul_right_iff (g : G) (k : K) :
    productSupport B K (g*k.val) ↔ productSupport B K g := by
  constructor
  · rintro ⟨b,k',h⟩
    refine ⟨b,k'*k⁻¹,?_⟩
    simpa [mul_assoc] using congrArg (fun x : G => x*k.val⁻¹) h
  · rintro ⟨b,k',rfl⟩
    exact ⟨b,k'*k,by simp [mul_assoc]⟩

/-- The actual right K representation on supported ambient induced functions. -/
noncomputable def supportedRepresentation : Representation ℂ K (supportedSpace B K η) :=
  Representation.subrepresentation
    ((Representation.coind B.subtype (scalarRepresentation η)).comp K.subtype)
    (supportedSpace B K η) (by
      intro k F hF g hg
      change F.val (g*k.val)=0
      apply hF
      intro h
      exact hg ((productSupport_mul_right_iff B K g k).mp h))

/-- Restriction is an equivalence of actual representations, not just vector spaces. -/
noncomputable def restrictionRepresentationEquiv :
    (supportedRepresentation B K η).Equiv
      (Representation.coind (intersectionToK B K)
        (scalarRepresentation (η.comp (intersection B K).subtype))) :=
  .mk (restrictionEquiv B K η) (fun k => by
    apply LinearMap.ext
    intro F
    apply Subtype.ext
    funext j
    rfl)

end A32.AnalyticInductionRestriction
