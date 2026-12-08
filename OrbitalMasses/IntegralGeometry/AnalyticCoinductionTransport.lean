-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Nonvanishing.AnalyticRegularEndpoint

/-! Concrete change of groups for actual coinduced function spaces.
Reindexing functions along group isomorphisms preserves the covariance
relations, right actions, and actual intertwiner spaces. -/
namespace A32.AnalyticCoinductionTransport
open A32.AnalyticFourierInducedSupport A32.AnalyticLittleGroupStep

section EndRestriction
variable {G G' E : Type*} [Group G] [Group G'] [AddCommGroup E] [Module ℂ E]
  (e : G ≃* G') (ρ : Representation ℂ G' E)

/-- Restriction along a group equivalence preserves the actual endomorphisms. -/
def endRestrictEquiv : ρ.IntertwiningMap ρ ≃ₗ[ℂ]
    Representation.IntertwiningMap (ρ.comp e.toMonoidHom) (ρ.comp e.toMonoidHom) where
  toFun A := ⟨A.toLinearMap,fun g => A.isIntertwining' (e g)⟩
  invFun A := ⟨A.toLinearMap,fun g => by
    simpa using A.isIntertwining' (e.symm g)⟩
  left_inv A := by rfl
  right_inv A := by rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end EndRestriction

section Diagram
variable {A A' G G' : Type*} [Group A] [Group A'] [Group G] [Group G']
  (a : A ≃* A') (e : G ≃* G') (ι : A →* G) (ι' : A' →* G')
  (hι : ∀ x : A, e (ι x) = ι' (a x)) (χ : A' →* ℂˣ)

/-- An actual commuting diagram of group maps gives explicit reindexing of
coinduced functions. The inverse reindexes by the inverse ambient equivalence. -/
noncomputable def coindFunctionEquiv :
    Representation.coindV ι' (scalarRepresentation χ) ≃ₗ[ℂ]
      Representation.coindV ι (scalarRepresentation (χ.comp a.toMonoidHom)) where
  toFun f := ⟨fun g => f.val (e g),by
    intro x g
    change f.val (e (ι x*g)) = (χ (a x) : ℂ)*f.val (e g)
    rw [map_mul,hι]
    exact f.property (a x) (e g)⟩
  invFun f := ⟨fun g => f.val (e.symm g),by
    intro x g
    change f.val (e.symm (ι' x*g)) = (χ x : ℂ)*f.val (e.symm g)
    have hi : e.symm (ι' x) = ι (a.symm x) := by
      apply e.injective
      simpa using (hι (a.symm x)).symm
    rw [map_mul,hi]
    simpa [scalarRepresentation] using f.property (a.symm x) (e.symm g)⟩
  left_inv f := by apply Subtype.ext; funext g; simp
  right_inv f := by apply Subtype.ext; funext g; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Reindexing preserves the actual right translation action. -/
noncomputable def coindRepresentationEquiv :
    Representation.Equiv ((Representation.coind ι' (scalarRepresentation χ)).comp e.toMonoidHom)
      (Representation.coind ι (scalarRepresentation (χ.comp a.toMonoidHom))) :=
  .mk (coindFunctionEquiv a e ι ι' hι χ) (fun g => by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext x
    change f.val (e x*e g) = f.val (e (x*g))
    rw [map_mul])

set_option backward.isDefEq.respectTransparency false in
/-- Actual endomorphism spaces are identified across a commuting diagram,
with no assumed representation-equivalence or dimension equality. -/
noncomputable def coindEndEquiv :
    (Representation.coind ι' (scalarRepresentation χ)).IntertwiningMap
      (Representation.coind ι' (scalarRepresentation χ)) ≃ₗ[ℂ]
    (Representation.coind ι (scalarRepresentation (χ.comp a.toMonoidHom))).IntertwiningMap
      (Representation.coind ι (scalarRepresentation (χ.comp a.toMonoidHom))) :=
  (endRestrictEquiv e (Representation.coind ι' (scalarRepresentation χ))).trans
    (endCongr (E := Representation.coindV ι' (scalarRepresentation χ))
      (F := Representation.coindV ι (scalarRepresentation (χ.comp a.toMonoidHom)))
      (coindRepresentationEquiv a e ι ι' hι χ))

include e hι in
/-- Dimension transport follows from the constructed actual linear equivalence. -/
theorem coindEnd_finrank :
    Module.finrank ℂ ((Representation.coind ι' (scalarRepresentation χ)).IntertwiningMap
      (Representation.coind ι' (scalarRepresentation χ))) =
    Module.finrank ℂ ((Representation.coind ι (scalarRepresentation (χ.comp a.toMonoidHom))).IntertwiningMap
      (Representation.coind ι (scalarRepresentation (χ.comp a.toMonoidHom)))) :=
  (coindEndEquiv a e ι ι' hι χ).finrank_eq

end Diagram

section Subgroup
variable {G G' : Type*} [Group G] [Group G'] (e : G ≃* G') (H : Subgroup G')

/-- The actual subgroup pulled back by an ambient group equivalence. -/
def pullbackSubgroupEquiv : H.comap e.toMonoidHom ≃* H where
  toFun x := ⟨e x.val,x.property⟩
  invFun x := ⟨e.symm x.val,by
    change e (e.symm x.val) ∈ H
    rw [e.apply_symm_apply]
    exact x.property⟩
  left_inv x := by apply Subtype.ext; simp
  right_inv x := by apply Subtype.ext; simp
  map_mul' x y := by apply Subtype.ext; exact map_mul e x.val y.val

/-- Pullback retains the original character explicitly. -/
def pullbackCharacter (χ : H →* ℂˣ) : H.comap e.toMonoidHom →* ℂˣ :=
  χ.comp (pullbackSubgroupEquiv e H).toMonoidHom

end Subgroup
end A32.AnalyticCoinductionTransport
