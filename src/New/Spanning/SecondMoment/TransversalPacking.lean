import New.Spanning.SecondMoment.SpanningTheorem

/-! Block-column estimates for a transversal varying a single level prime. -/
noncomputable section
namespace New.Filling

open Matrix Complex Module InnerProductSpace EuclideanSpace Finset Fintype
attribute [local instance low] Fintype.ofFinite

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰} [S.IsAdmissible]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {ρ : Representation ℂ S.ResidueGL V}
  {P : EuclideanSpace ℂ (S.Classes × S.BesselCoord) →ₗ[ℂ] V}

open scoped Classical in
/-- On any list of distinct Bessel cosets with one common level coordinate, every
column of the actual matrix-coefficient Gramian has total squared block error
at most sourceDim / b¹². This uses the one-prime neighborhood estimate. -/
theorem HasAmplitudeBlocks.transversal_column_energy [HasPrimitiveRoot5040 E]
    (hP : S.HasAmplitudeBlocks ρ P)
    (hρ : ∀ (g : S.ResidueGL) (v w : V), ⟪ρ g v, ρ g w⟫_ℂ = ⟪v,w⟫_ℂ)
    {ι : Type*} [Fintype ι] (g : ι → S.ResidueGL) (i : Fin 2)
    (hsame : ∀ a b, g a (i+1) = g b (i+1))
    (hsep : ∀ a b, (g a)⁻¹ * g b ∈ S.reducedImage besselS → a=b) (j : ι) :
    ∑ k, hilbertSchmidtNorm (P.adjoint ∘ₗ ρ ((g k)⁻¹ * g j) ∘ₗ P
      - S.besselTranslate ((g k)⁻¹ * g j))^2 ≤ S.sourceDim / S.b^12 := by
  classical
  let R := S.reducedImage besselS
  let E₀ (s : S.ResidueGL) := P.adjoint ∘ₗ ρ s ∘ₗ P - S.besselTranslate s
  let f (s : S.ResidueGL) : ℝ := hilbertSchmidtNorm (E₀ s)^2
  let t (k : ι) := (g k)⁻¹ * g j
  let a (p : R × ι) : S.ResidueGL := p.1.val * t p.2
  have ha : Function.Injective a := by
    rintro ⟨r,k⟩ ⟨s,l⟩ h
    change (r:S.ResidueGL)*((g k)⁻¹*g j)=(s:S.ResidueGL)*((g l)⁻¹*g j) at h
    have h' : (r:S.ResidueGL)*(g k)⁻¹=(s:S.ResidueGL)*(g l)⁻¹ := by
      apply mul_right_cancel (b:=g j); simpa only [mul_assoc] using h
    have eqg : (g l)⁻¹*g k=(s:S.ResidueGL)⁻¹*r := by
      have h'' := congrArg (fun u : S.ResidueGL ↦ (s:S.ResidueGL)⁻¹*u*g k) h'
      simpa [mul_assoc] using h''.symm
    have hk := hsep l k (eqg ▸ R.mul_mem (R.inv_mem s.prop) r.prop)
    subst l
    have hrs : r=s := Subtype.ext (mul_right_cancel h')
    subst s
    rfl
  let emb : (R × ι) ↪ S.ResidueGL := ⟨a,ha⟩
  let Ω : Finset S.ResidueGL := univ.filter (fun s ↦ ∃ r ∈ R, s (i+1)=r (i+1))
  have hsub : univ.map emb ⊆ Ω := by
    intro s hs
    obtain ⟨⟨r,k⟩, -, rfl⟩ := mem_map.mp hs
    apply mem_filter.mpr
    refine ⟨mem_univ _,r.val,r.prop,?_⟩
    change r.val (i+1) * ((g k (i+1))⁻¹ * g j (i+1)) = r.val (i+1)
    rw [hsame k j, inv_mul_cancel, mul_one]
  have hinv (r : R) (s : S.ResidueGL) : f (r.val*s) = f s := by
    dsimp [f,E₀]
    rw [hP.adjoint_comp_rep_mul_left hρ _ r.prop,
      besselTranslate_mul_left r.prop, End.mul_eq_comp, ← LinearMap.comp_sub,
      hilbertSchmidtNorm_besselTranslate_comp r.prop]
  have hmass : (Fintype.card R : ℝ) * (∑ k, f (t k)) ≤
      (S.b^12)⁻¹*S.identitySecondMoment := by
    calc _ = ∑ x : R × ι, f (a x) := by
              rw [Fintype.sum_prod_type]; simp [a,hinv]
         _ = ∑ s ∈ univ.map emb, f s := by simp [emb]
         _ ≤ ∑ s ∈ Ω, f s := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ sq_nonneg _)
         _ ≤ _ := hP.sum_hilbertSchmidtNorm_sub_besselTranslate_sq_le i
  change (∑ k, f (t k)) ≤ _
  have hcard : 0 < (Fintype.card R : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  apply le_of_mul_le_mul_left (a:=(Fintype.card R:ℝ)) _ hcard
  rw [identitySecondMoment, Nat.card_eq_fintype_card] at hmass
  convert hmass using 1; ring

end New.Filling

namespace New.Data
open Finset InnerProductSpace
open scoped Classical in
/-- Column estimate on the scaled Poincaré maps of the admissible datum. -/
theorem scaledPoincare_transversal_energy {P : Parameters} (D : Data P)
    {ι : Type*} [Fintype ι] (g : ι → D.filling.ResidueGL) (i : Fin 2)
    (hsame : ∀ a b, g a (i+1) = g b (i+1))
    (hsep : ∀ a b, (g a)⁻¹ * g b ∈ D.filling.reducedImage besselS → a=b) (j : ι) :
    ∑ k, hilbertSchmidtNorm (D.scaledPoincare.adjoint ∘ₗ
      D.levelRepresentation ((g k)⁻¹ * g j) ∘ₗ D.scaledPoincare -
      D.filling.besselTranslate ((g k)⁻¹ * g j))^2 ≤ D.filling.sourceDim / D.filling.b^12 :=
  D.hasAmplitudeBlocks_scaledPoincare.transversal_column_energy D.inner_levelRepresentation
    g i hsame hsep j

end New.Data
