-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.IntegralGeometry.AnalyticLittleGroupStep

/-! The actual regular endpoint of M1.
Right-regular endomorphisms are identified with functionals by evaluation at
1, with an explicit inverse. The actual coinduced representation from the
trivial subgroup is then identified with that right-regular representation.
No regular-character formula or expected endomorphism count is assumed. -/
namespace A32.AnalyticRegularEndpoint
open A32.AnalyticFourierInducedSupport A32.AnalyticLittleGroupStep
attribute [local instance] Classical.propDecidable

variable (G : Type*) [Group G]

/-- The actual right-translation representation on all complex functions. -/
def rightRegular : Representation ℂ G (G → ℂ) where
  toFun g := LinearMap.funLeft ℂ ℂ (fun x : G => x*g)
  map_one' := by ext f x; simp
  map_mul' g h := by ext f x; simp [mul_assoc]

/-- Evaluation of a regular endomorphism at the identity is a functional. -/
noncomputable def evaluateEnd
    (A : (rightRegular G).IntertwiningMap (rightRegular G)) : Module.Dual ℂ (G → ℂ) :=
  (LinearMap.proj (1 : G)).comp A.toLinearMap

/-- A functional reconstructs an actual regular intertwiner by translating its input. -/
noncomputable def extendFunctional (ℓ : Module.Dual ℂ (G → ℂ)) :
    (rightRegular G).IntertwiningMap (rightRegular G) where
  toFun f x := ℓ (rightRegular G x f)
  map_add' f h := by funext x; simp
  map_smul' c f := by funext x; simp
  isIntertwining' g := by
    apply LinearMap.ext
    intro f
    funext x
    change ℓ (rightRegular G x (rightRegular G g f)) = ℓ (rightRegular G (x*g) f)
    rw [← Module.End.mul_apply,← map_mul]

/-- Evaluation and reconstruction are exact inverses on actual endomorphisms. -/
noncomputable def regularEndEquivDual :
    (rightRegular G).IntertwiningMap (rightRegular G) ≃ₗ[ℂ] Module.Dual ℂ (G → ℂ) where
  toFun := evaluateEnd G
  invFun := extendFunctional G
  left_inv A := by
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro f
    funext x
    change (A (rightRegular G x f)) 1 = (A f) x
    have h := congrArg (fun M : (G → ℂ) →ₗ[ℂ] (G → ℂ) => M f)
      (A.isIntertwining' x)
    have h' := congrArg (fun F : G → ℂ => F 1) h
    simpa [rightRegular] using h'
  right_inv ℓ := by
    apply LinearMap.ext
    intro f
    change ℓ (rightRegular G 1 f) = ℓ f
    rw [map_one]
    rfl
  map_add' A B := by ext f; rfl
  map_smul' c A := by ext f; rfl


/-- The actual induced-function representation from the trivial subgroup. -/
noncomputable abbrev bottomInduced :=
  Representation.coind (⊥ : Subgroup G).subtype
    (scalarRepresentation (1 : (⊥ : Subgroup G) →* ℂˣ))

/-- No covariance restrictions remain when the inducing subgroup is trivial. -/
noncomputable def bottomFunctionEquiv :
    Representation.coindV (⊥ : Subgroup G).subtype
      (scalarRepresentation (1 : (⊥ : Subgroup G) →* ℂˣ)) ≃ₗ[ℂ] (G → ℂ) where
  toFun f := f.val
  invFun f := ⟨f,by
    intro b g
    have hb : b.val = 1 := b.property
    change f (b.val*g) = (1 : ℂ)*f g
    simp [hb]⟩
  left_inv f := by apply Subtype.ext; rfl
  right_inv f := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The endpoint identification preserves the actual right G action. -/
noncomputable def bottomRegularEquiv : (bottomInduced G).Equiv (rightRegular G) :=
  .mk (bottomFunctionEquiv G) (fun g => by
    apply LinearMap.ext
    intro f
    funext x
    rfl)

/-- The actual coinduced endpoint, connected to a concrete functional space. -/
noncomputable def bottomEndEquivDual :
    (bottomInduced G).IntertwiningMap (bottomInduced G) ≃ₗ[ℂ] Module.Dual ℂ (G → ℂ) :=
  (endCongr (G := G)
    (E := Representation.coindV (⊥ : Subgroup G).subtype
      (scalarRepresentation (1 : (⊥ : Subgroup G) →* ℂˣ)))
    (F := G → ℂ) (bottomRegularEquiv G)).trans (regularEndEquivDual G)

/-- The regular endpoint count used by M1, on its actual induced-function model. -/
theorem bottomEnd_finrank [Fintype G] :
    Module.finrank ℂ ((bottomInduced G).IntertwiningMap (bottomInduced G)) = Fintype.card G := by
  rw [(bottomEndEquivDual G).finrank_eq,Subspace.dual_finrank_eq,Module.finrank_fintype_fun_eq_card]

/-- Every character of the actual trivial subgroup is the trivial character. -/
theorem bottomCharacter_eq_one (χ : (⊥ : Subgroup G) →* ℂˣ) : χ = 1 := by
  ext b
  have hb : b = 1 := Subsingleton.elim _ _
  simp [hb]

/-- Endpoint count with the character retained explicitly, avoiding a hidden
normalization premise when the recursive construction reaches the trivial subgroup. -/
theorem regularEndpoint_finrank [Fintype G] (χ : (⊥ : Subgroup G) →* ℂˣ) :
    Module.finrank ℂ ((Representation.coind (⊥ : Subgroup G).subtype (scalarRepresentation χ)).IntertwiningMap
      (Representation.coind (⊥ : Subgroup G).subtype (scalarRepresentation χ))) = Fintype.card G := by
  rw [bottomCharacter_eq_one G χ]
  exact bottomEnd_finrank G

end A32.AnalyticRegularEndpoint
