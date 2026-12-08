-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Nonvanishing.AnalyticRegularEndpoint

/-! Actual induced-character formula from the covariance projection.
Every trace is taken on the concrete function space or its actual coinduced
submodule; no induced-character formula is assumed. -/
noncomputable section
namespace A32.AnalyticCoinducedCharacter
open A32.AnalyticFourierInducedSupport A32.AnalyticRegularEndpoint
open scoped BigOperators Classical
variable {G : Type*} [Group G] [Fintype G] (U : Subgroup G) (χ : U →* ℂˣ)

/-- The actual finite covariance projection on all functions on G. -/
def covarianceProjector : (G → ℂ) →ₗ[ℂ] (G → ℂ) :=
  (Fintype.card U : ℂ)⁻¹ • ∑ u : U, (χ u⁻¹ : ℂ) •
    LinearMap.funLeft ℂ ℂ (fun x : G => u.val*x)

theorem covarianceProjector_apply (f : G → ℂ) (x : G) :
    covarianceProjector U χ f x =
      (Fintype.card U : ℂ)⁻¹ * ∑ u : U, (χ u⁻¹ : ℂ)*f (u.val*x) := by
  simp [covarianceProjector]

/-- The projected function satisfies the exact original χ covariance. -/
theorem covarianceProjector_mem (f : G → ℂ) :
    covarianceProjector U χ f ∈ Representation.coindV U.subtype (scalarRepresentation χ) := by
  intro a x
  change covarianceProjector U χ f (a.val*x) = (χ a : ℂ)*covarianceProjector U χ f x
  rw [covarianceProjector_apply,covarianceProjector_apply,mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight a) _ _ ?_
  intro u
  change (χ u⁻¹ : ℂ)*f (u.val*(a.val*x)) =
    (χ a : ℂ)*((χ (u*a)⁻¹ : ℂ)*f ((u*a).val*x))
  simp [mul_inv_rev,map_mul,Units.val_mul,← mul_assoc]

/-- On actual coinduced functions the projection is the identity. -/
theorem covarianceProjector_fixed
    (f : Representation.coindV U.subtype (scalarRepresentation χ)) :
    covarianceProjector U χ f.val = f.val := by
  funext x
  rw [covarianceProjector_apply]
  have hp (u : U) : f.val (u.val*x) = (χ u : ℂ)*f.val x := f.property u x
  simp_rw [hp]
  have hc : (Fintype.card U : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [map_inv,Units.val_inv_eq_inv_val,hc]

/-- Covariance projection with its actual coinduced codomain. -/
def covarianceRetraction : (G → ℂ) →ₗ[ℂ]
    Representation.coindV U.subtype (scalarRepresentation χ) :=
  (covarianceProjector U χ).codRestrict _ (covarianceProjector_mem U χ)

omit [Group G] in
/-- The finite function-space trace is the sum of its actual delta-function diagonal. -/
theorem trace_functions (T : (G → ℂ) →ₗ[ℂ] (G → ℂ)) :
    LinearMap.trace ℂ (G → ℂ) T = ∑ x : G, T (Pi.single x 1) x := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ G)]
  simp [Matrix.trace]

/-- The actual coinduced character is the trace of the ambient covariance
projection followed by right translation, with no quotient-basis convention. -/
theorem coind_character_trace (g : G) :
    (Representation.coind U.subtype (scalarRepresentation χ)).character g =
      LinearMap.trace ℂ (G → ℂ) ((covarianceProjector U χ).comp (rightRegular G g)) := by
  let S := Representation.coindV U.subtype (scalarRepresentation χ)
  let i : S →ₗ[ℂ] (G → ℂ) := S.subtype
  let p := covarianceRetraction U χ
  have he : (Representation.coind U.subtype (scalarRepresentation χ)) g =
      (p.comp (rightRegular G g)).comp i := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    change ((Representation.coind U.subtype (scalarRepresentation χ)) g f).val =
      covarianceProjector U χ (((Representation.coind U.subtype (scalarRepresentation χ)) g f).val)
    exact (covarianceProjector_fixed U χ _).symm
  unfold Representation.character
  rw [he,LinearMap.trace_comp_comm']
  rfl

/-- Zero extension of the original one-dimensional character. -/
def characterZeroExtension (x : G) : ℂ := if hx : x ∈ U then χ ⟨x,hx⟩ else 0


/-- The delta-function diagonal selects exactly the conjugated subgroup element. -/
theorem covariance_diagonal (g x : G) :
    (∑ u : U, (χ u⁻¹ : ℂ) * (Pi.single x 1 : G → ℂ) (u.val*x*g)) =
      characterZeroExtension U χ (x*g*x⁻¹) := by
  by_cases hx : x*g*x⁻¹ ∈ U
  · let a : U := ⟨x*g*x⁻¹,hx⟩
    rw [Finset.sum_eq_single a⁻¹]
    · have hd : (a⁻¹).val*x*g=x := by dsimp [a]; group
      rw [hd]
      simp [characterZeroExtension,hx,a]
    · intro u _ hu
      have hd : u.val*x*g ≠ x := by
        intro he
        apply hu
        apply Subtype.ext
        change u.val = (x*g*x⁻¹)⁻¹
        calc
          _ = (u.val*x*g)*g⁻¹*x⁻¹ := by group
          _ = _ := by rw [he]; group
      simp [Pi.single_eq_of_ne hd]
    · simp
  · have hz (u : U) : (Pi.single x 1 : G → ℂ) (u.val*x*g)=0 := by
      apply Pi.single_eq_of_ne
      intro he
      apply hx
      have hu : x*g*x⁻¹=u.val⁻¹ := by
        calc
          _ = u.val⁻¹*(u.val*x*g)*x⁻¹ := by group
          _ = _ := by rw [he]; group
      rw [hu]
      exact U.inv_mem u.property
    simp [hz,characterZeroExtension,hx]

/-- Exact induced-character formula, derived from the concrete covariance
projection and its trace on the actual coinduced submodule. -/
theorem coind_character_formula (g : G) :
    (Representation.coind U.subtype (scalarRepresentation χ)).character g =
      (Fintype.card U : ℂ)⁻¹ * ∑ x : G, characterZeroExtension U χ (x*g*x⁻¹) := by
  rw [coind_character_trace,trace_functions,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  change covarianceProjector U χ (rightRegular G g (Pi.single x 1)) x = _
  rw [covarianceProjector_apply]
  congr 1
  exact covariance_diagonal U χ g x

end A32.AnalyticCoinducedCharacter
