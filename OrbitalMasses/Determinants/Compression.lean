import OrbitalMasses.OrbitalGeometry.Region

noncomputable section
namespace TrackA39.Compression
open New Module Submodule Finset LinearMap
open scoped Classical
variable {S T : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
  [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]

private lemma nested {U V : Submodule ℂ S} (h : U ≤ V) :
    orthoProj V ∘ₗ orthoProj U = orthoProj U := by
  ext x
  exact Submodule.starProjection_eq_self_iff.mpr (h (U.starProjection_apply_mem x))

/-- Compressing the source loses just its codimension in each test, irrespective
of the relative angle of the test space and the retained source. -/
theorem compress_near (R : Submodule ℂ S) (A : S →ₗ[ℂ] T) {a ρ : ℝ}
    (hr : (finrank ℂ S:ℝ)-finrank ℂ R=ρ*finrank ℂ S) (hA : IsNearIsometry A a) :
    IsNearIsometry (A ∘ₗ orthoProj R) (a+ρ) := by
  intro U
  have hd := Submodule.finrank_sup_add_finrank_inf_eq U R
  have hu := (U ⊔ R).finrank_le
  have hd' : (finrank ℂ U:ℝ)+finrank ℂ R ≤ finrank ℂ S+finrank ℂ ↥(U ⊓ R) := by
    exact_mod_cast (show finrank ℂ U+finrank ℂ R ≤ finrank ℂ S+finrank ℂ ↥(U ⊓ R) by omega)
  let B := (A ∘ₗ orthoProj R) ∘ₗ orthoProj U
  have he : B ∘ₗ orthoProj (U ⊓ R) = A ∘ₗ orthoProj (U ⊓ R) := by
    simp only [B,comp_assoc,nested (show U ⊓ R ≤ U from inf_le_left),
      nested (show U ⊓ R ≤ R from inf_le_right)]
  have hh := pow_le_pow_left₀ (hilbertSchmidtNorm_nonneg _)
    (hilbertSchmidtNorm_comp_orthoProj_le B (U ⊓ R)) 2
  rw [he] at hh
  exact (show (finrank ℂ U:ℝ)-(a+ρ)*finrank ℂ S ≤ finrank ℂ ↥(U ⊓ R)-a*finrank ℂ S by
    linarith only [hd',hr]).trans ((hA _).trans hh)

/-- Compression on both sides of the actual raw matrix coefficient is contractive. -/
theorem compress_raw (R : Submodule ℂ S) (A : S →ₗ[ℂ] T) (g : T →ₗ[ℂ] T) :
    hilbertSchmidtNorm ((A ∘ₗ orthoProj R).adjoint ∘ₗ g ∘ₗ (A ∘ₗ orthoProj R))^2 ≤
      hilbertSchmidtNorm (A.adjoint ∘ₗ g ∘ₗ A)^2 := by
  let M := A.adjoint ∘ₗ g ∘ₗ A
  have h₁ := hilbertSchmidtNorm_le_of_norm_le (A:=(orthoProj R) ∘ₗ M ∘ₗ orthoProj R)
    (B:=M ∘ₗ orthoProj R) (fun x ↦ R.norm_starProjection_apply_le _)
  have h₂ := hilbertSchmidtNorm_comp_orthoProj_le M R
  rw [adjoint_comp,adjoint_orthoProj]
  apply pow_le_pow_left₀ (hilbertSchmidtNorm_nonneg _) _ 2
  simpa only [M,comp_assoc] using h₁.trans h₂

end TrackA39.Compression
