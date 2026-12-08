/-
Adapted material and project-specific additions.
Upstream proof: Levent Alpöge. Readable edition: Copyright 2026 Anthropic, PBC.
Modifications and original contributions: Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
Source details and retained third-party credits: FILE_PROVENANCE_MANIFEST.tsv and ATTRIBUTION.md.
-/
import New.A30.LocalTracePrice
import New.A30.SourceIdentity

noncomputable section
namespace New.Filling
open Matrix Complex Module InnerProductSpace EuclideanSpace LinearMap Finset Fintype
open scoped Classical
attribute [local instance low] Fintype.ofFinite
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰} [S.IsAdmissible]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {ρ : Representation ℂ S.ResidueGL V} {P : EuclideanSpace ℂ (S.Classes × S.BesselCoord) →ₗ[ℂ] V}

open scoped Classical in
lemma HasAmplitudeBlocks.localProjector_energy_share [HasPrimitiveRoot5040 E]
    (hP : S.HasAmplitudeBlocks ρ P)
    (hρ : ∀ (s : S.ResidueGL) (v v' : V), ⟪ρ s v, ρ s v'⟫_ℂ = ⟪v, v'⟫_ℂ) (i : Fin 2)
    {x : MonoidAlgebra ℂ (∀ w : S.chosenPlaces i, GL 𝔰.BesselIndex (ResField w.val))}
    (hx : IsCentralProj x) {d : ℝ} (hd : 0 ≤ d)
    (hx_mass : (∑ s, x.coeff s * LinearMap.trace ℂ _
      (S.besselTranslate (Pi.mulSingle i s))).re ≤ d * S.sourceDim) :
    hilbertSchmidtNorm
        (Representation.asAlgebraHom (ρ.comp (MonoidHom.mulSingle
          (fun j : Fin 2 ↦ ∀ w : S.chosenPlaces j, GL 𝔰.BesselIndex (ResField w.val)) i)) x ∘ₗ
          P) ^ 2 ≤
      (d + (2/S.b^15)*Real.sqrt d) * S.sourceDim := by
  set e : End ℂ V := Representation.asAlgebraHom (ρ.comp (.mulSingle _ i)) x with he_def
  have he : e.IsSymmetricProjection :=
    hx.isSymmetricProjection (ρ := ρ.comp (.mulSingle _ i)) fun _ ↦ hρ _
  set P' : End ℂ (EuclideanSpace ℂ (S.Classes × S.BesselCoord)) := ∑ t, x.coeff t •
    (P.adjoint ∘ₗ ρ (Pi.mulSingle i t) ∘ₗ P - S.besselTranslate (Pi.mulSingle i t)) with hP'
  -- `‖x P‖² = tr (P* x P) = tr r_ψ(x) + tr P'_x`, with `r_ψ(x) = ∑ x(t) r_ψ(t)`, `P'_x = P'`.
  have h_trace : hilbertSchmidtNorm (e ∘ₗ P) ^ 2 =
      (∑ t, x.coeff t * LinearMap.trace ℂ _ (S.besselTranslate (Pi.mulSingle i t))).re +
        (LinearMap.trace ℂ _ P').re := by
    have h_proj : (e ∘ₗ P).adjoint ∘ₗ e ∘ₗ P = P.adjoint ∘ₗ e ∘ₗ P := by
      rw [LinearMap.adjoint_comp, he.isSymmetric.adjoint_eq, LinearMap.comp_assoc,
        ← LinearMap.comp_assoc P e e, ← End.mul_eq_comp, he.isIdempotentElem.eq]
    have h_sum : P.adjoint ∘ₗ e ∘ₗ P =
        ∑ t, x.coeff t • (P.adjoint ∘ₗ ρ (Pi.mulSingle i t) ∘ₗ P) := by
      ext1 v
      simp [he_def, asAlgebraHom_eq_sum]
    rw [← ofReal_re (_ ^ 2), hilbertSchmidtNorm_sq_eq_trace, h_proj, h_sum, ← add_re, hP']
    simp [mul_sub]
  have hb : 0 < S.b := zero_lt_one.trans_le S.one_le_b
  have h_rest : (LinearMap.trace ℂ _ P').re ≤ ((2/S.b^15) * Real.sqrt d) * S.sourceDim := by
    apply (re_le_norm _).trans
    apply (abs_le_of_sq_le_sq' _ (by positivity)).2
    have ht : LinearMap.trace ℂ _ P' = ∑ t, x.coeff t * LinearMap.trace ℂ _
       (P.adjoint ∘ₗ ρ (Pi.mulSingle i t) ∘ₗ P - S.besselTranslate (Pi.mulSingle i t)) := by
      simp [hP']
    rw [ht]
    calc _ ≤ _ := hP.localTrace_error_price hρ i hx
         _ ≤ (d*S.sourceDim) * ((4/S.b^30)*S.sourceDim) :=
           mul_le_mul_of_nonneg_right hx_mass (by positivity)
         _ = _ := by rw [mul_pow, mul_pow, Real.sq_sqrt hd]; ring
  rw [h_trace, add_mul]
  exact add_le_add hx_mass h_rest

variable {g : ∀ i : Fin 2,
  MonoidAlgebra ℂ (∀ w : S.chosenPlaces i, GL 𝔰.BesselIndex (ResField w.val))}

open scoped Classical in
theorem HasAmplitudeBlocks.localProjector_bad_share [HasPrimitiveRoot5040 E]
    (hP : S.HasAmplitudeBlocks ρ P) (hρ : ∀ (s : S.ResidueGL) (x y : V), ⟪ρ s x, ρ s y⟫_ℂ = ⟪x,
      y⟫_ℂ)
    (hg : ∀ i : Fin 2, IsCentralProj (g i))
    {d : ℝ} (hd : 0 ≤ d)
    (hm : ∀ i : Fin 2, (∑ s, (1-g i).coeff s * LinearMap.trace ℂ _
      (S.besselTranslate (Pi.mulSingle i s))).re ≤ d * S.sourceDim) :
    hilbertSchmidtNorm ((1 - ρ.asAlgebraHom (piTensorElem g)) ∘ₗ P) ^ 2 ≤
      (2 * (d + (2/S.b^15)*Real.sqrt d)) * S.sourceDim := by
  let e (i : Fin 2) : End ℂ V := Representation.asAlgebraHom (ρ.comp (.mulSingle _ i)) (g i)
  have h_factor : ρ.asAlgebraHom (piTensorElem g) = e 0 * e 1 := by
    have h_split : g = Pi.mulSingle 0 (g 0) * Pi.mulSingle 1 (g 1) := by
      ext i : 1
      fin_cases i <;> simp
    rw [h_split, map_mul, map_mul, asAlgebraHom_piTensorElem_mulSingle,
      asAlgebraHom_piTensorElem_mulSingle]
  have h_proj : (e 0).IsSymmetricProjection :=
    (hg 0).isSymmetricProjection (ρ := ρ.comp (.mulSingle _ 0)) fun _ ↦ hρ _
  have h_prime (i : Fin 2) : hilbertSchmidtNorm ((1 - e i) ∘ₗ P) ^ 2 ≤ (d + (2/S.b^15)*Real.sqrt d) *
    S.sourceDim := by
    simpa [e] using hP.localProjector_energy_share hρ i (hg i).one_sub hd (hm i)
  rw [h_factor]
  calc hilbertSchmidtNorm ((1 - e 0 * e 1) ∘ₗ P) ^ 2
      ≤ hilbertSchmidtNorm ((1 - e 0) ∘ₗ P) ^ 2 + hilbertSchmidtNorm ((1 - e 1) ∘ₗ P) ^ 2 :=
        hilbertSchmidtNorm_one_sub_mul_comp_sq_le h_proj (e 1) P
    _ ≤ (2 * (d + (2/S.b^15)*Real.sqrt d)) * S.sourceDim := by linarith [h_prime 0, h_prime 1]


end New.Filling
namespace New.Data
open Matrix Complex Module InnerProductSpace EuclideanSpace Finset Fintype
attribute [local instance low] Fintype.ofFinite

/-- Concrete transfer with the full paired-strip precision at each prime. -/
theorem projectedSource_share_of_localTrace {P : Parameters} (D : Data P) {δ : ℝ} (hδ : 0 ≤ δ)
    (hm : ∀ i : Fin 2, (∑ s, (1-D.goodIdempotentAbove i).coeff s * LinearMap.trace ℂ _
      (D.filling.besselTranslate (Pi.mulSingle i s))).re ≤ δ * D.filling.sourceDim) :
    IsNearIsometry ((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀ ∘ₗ D.scaledPoincare)
      (2*δ + (2 + 4*Real.sqrt δ)/D.b^15) := by
  have hmass := D.hasAmplitudeBlocks_scaledPoincare.localProjector_bad_share
    D.inner_levelRepresentation D.isCentralProj_goodIdempotentAbove (d:=δ) hδ (fun i ↦ by
      convert hm i using 1
      congr 3
      exact Subsingleton.elim _ _)
  have h' := D.scaledPoincare_unprojectedNear_sharp.proj_comp
    ((IsCentralProj.piTensorElem D.isCentralProj_goodIdempotentAbove).isSymmetricProjection
      D.inner_levelRepresentation) (by
      rw [Filling.finrank_source_eq_sourceDim]
      exact hmass)
  rw [← D.levelRepresentation_goodIdempotentAbove_eq]
  exact h'.mono (le_of_eq (by change 2/D.b^15 + 2*(δ+2/D.b^15*Real.sqrt δ) = _; ring))
end New.Data
