-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
/-
Adapted material and project-specific additions.
Upstream proof: Levent Alpöge. Readable edition: Copyright 2026 Anthropic, PBC.
Modifications and original contributions: Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
Source details and retained third-party credits: FILE_PROVENANCE_MANIFEST.tsv and ATTRIBUTION.md.
-/
import New.A30.Mixed

/-! Full paired places at either prime already give the sharp single-column
Gram estimate on the actual Poincaré map. -/
noncomputable section
namespace New.Data
open Matrix Complex Module InnerProductSpace EuclideanSpace Finset Fintype
attribute [local instance low] Fintype.ofFinite

/-- The original, unprojected arithmetic map has mean-square Gram error at
most four over the thirtieth power of the weight. -/
theorem scaledPoincare_identityGram_sharp {P : Parameters} (D : Data P) :
    hilbertSchmidtNorm (D.scaledPoincare.adjoint ∘ₗ D.scaledPoincare - 1)^2 ≤
      (4/D.b^30) * D.filling.sourceDim := by
  classical
  have h := D.hasAmplitudeBlocks_scaledPoincare.pairedFrame_column_energy_tight
    D.inner_levelRepresentation (fun _ : Unit ↦ 1) 0
    (fun _ ↦ (D.filling.pairedFrameFixer 0).one_mem)
    (fun _ _ _ ↦ Subsingleton.elim _ _) ()
  have hb : D.filling.b = D.b := rfl
  simpa [Filling.besselTranslate_one, End.one_eq_id,hb] using h

/-- The original, unprojected map preserves the mean square from below on
every full-source subspace, with explicit loss two over weight to the 15. -/
theorem scaledPoincare_unprojectedNear_sharp {P : Parameters} (D : Data P) :
    IsNearIsometry D.scaledPoincare (2 / D.b^15) := by
  have h := D.scaledPoincare_identityGram_sharp
  apply isNearIsometry_of_hilbertSchmidtNorm_le (by positivity)
  rw [Filling.finrank_source_eq_sourceDim]
  convert h using 1
  ring
end New.Data

namespace New.Filling
open Matrix Complex Module InnerProductSpace EuclideanSpace Finset Fintype
attribute [local instance low] Fintype.ofFinite
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰} [S.IsAdmissible]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {ρ : Representation ℂ S.ResidueGL V} {P : EuclideanSpace ℂ (S.Classes × S.BesselCoord) →ₗ[ℂ] V}

open scoped Classical in
lemma HasAmplitudeBlocks.localProjector_remainder_sharp
    [HasPrimitiveRoot5040 E] {ρ : Representation ℂ S.ResidueGL V}
    {P : EuclideanSpace ℂ (S.Classes × S.BesselCoord) →ₗ[ℂ] V} (hP : S.HasAmplitudeBlocks ρ P)
    (hρ : ∀ (s : S.ResidueGL) (v v' : V), ⟪ρ s v, ρ s v'⟫_ℂ = ⟪v, v'⟫_ℂ) (i : Fin 2)
    {x : MonoidAlgebra ℂ (∀ w : S.chosenPlaces i, GL 𝔰.BesselIndex (ResField w.val))}
    (hx : IsCentralProj x) :
    hilbertSchmidtNorm (∑ t : ∀ w : S.chosenPlaces i, GL 𝔰.BesselIndex (ResField w.val),
        x.coeff t •
          (P.adjoint ∘ₗ ρ (Pi.mulSingle i t) ∘ₗ P - S.besselTranslate (Pi.mulSingle i t))) ^ 2 ≤
      (4/S.b^30)*S.sourceDim := by
  -- Put `P'_s = P_s - r_ψ(s)` and `P'_x = ∑ x(t) P'_t`. The map `f ↦ ∑ x(t) f(· t)` is a
  -- contraction on functions on the group. Apply it to `P'` cut down to `Ω = R̄₀ G_i`, where `R̄₀`
  -- is the image of the Bessel subgroup; the value at `s ∈ R̄₀` is `r_ψ(s) P'_x`, which has the
  -- norm of `P'_x`.
  let G (j : Fin 2) : Type := ∀ w : S.chosenPlaces j, GL 𝔰.BesselIndex (ResField w.val)
  let φ : G i →* S.ResidueGL := MonoidHom.mulSingle G i
  let P' (s : S.ResidueGL) : End ℂ (EuclideanSpace ℂ (S.Classes × S.BesselCoord)) :=
    P.adjoint ∘ₗ ρ s ∘ₗ P - S.besselTranslate s
  let Ω : Set S.ResidueGL := {s | ∃ r ∈ S.reducedImage besselS, s (i + 1) = r (i + 1)}
  -- `f` is `P'` cut down to `Ω`, with values in the Hilbert space of operators.
  let f (s : S.ResidueGL) :
      PiLp 2 fun _ : Fin (finrank ℂ (EuclideanSpace ℂ (S.Classes × S.BesselCoord))) ↦
        EuclideanSpace ℂ (S.Classes × S.BesselCoord) :=
    if s ∈ Ω then hilbertSchmidtVector (P' s) else 0
  have h_left {s : S.ResidueGL} (hs : s ∈ S.reducedImage besselS) (u : S.ResidueGL) :
      P' (s * u) = S.besselTranslate s ∘ₗ P' u := by
    simp only [P', hP.adjoint_comp_rep_mul_left hρ u hs, besselTranslate_mul_left hs,
      LinearMap.comp_sub, End.mul_eq_comp]
  have h_value {s : S.ResidueGL} (hs : s ∈ S.reducedImage besselS) :
      ‖∑ t : G i, x.coeff t • f (s * φ t)‖ = hilbertSchmidtNorm
        (∑ t : G i, x.coeff t • P' (φ t)) := by
    -- `φ t` is trivial above the other prime, so `s * φ t` lies in `Ω`.
    have h_mem (t : G i) : s * φ t ∈ Ω := ⟨s, hs, by simp [φ]⟩
    have h_sum : ∑ t : G i, x.coeff t • f (s * φ t) =
        hilbertSchmidtVector (S.besselTranslate s ∘ₗ ∑ t : G i, x.coeff t • P' (φ t)) := by
      simp only [f, h_mem, ite_true, h_left hs, ← End.mul_eq_comp, mul_sum, mul_smul_comm, map_sum,
        map_smul]
    rw [h_sum, ← hilbertSchmidtNorm, hilbertSchmidtNorm_besselTranslate_comp hs]
  have h_conv : ∑ s : S.ResidueGL, ‖∑ t : G i, x.coeff t • f (s * φ t)‖ ^ 2 ≤
      ∑ s : S.ResidueGL, ‖f s‖ ^ 2 := by
    calc ∑ s : S.ResidueGL, ‖∑ t : G i, x.coeff t • f (s * φ t)‖ ^ 2
      _ = ∑ s : S.ResidueGL, ‖∑ t : G i, x.coeff t • f ((φ t)⁻¹ * s)⁻¹‖ ^ 2 := by
        rw [← Equiv.sum_comp (Equiv.inv S.ResidueGL)]
        simp
      _ ≤ ∑ s : S.ResidueGL, ‖f s⁻¹‖ ^ 2 := hx.sum_norm_sq_conv_le φ fun s ↦ f s⁻¹
      _ = ∑ s : S.ResidueGL, ‖f s‖ ^ 2 := Equiv.sum_comp (Equiv.inv S.ResidueGL) fun s ↦ ‖f s‖ ^ 2
  have hcancel {y : ℝ} (hh : #{s : S.ResidueGL | s ∈ S.reducedImage besselS} • y ≤
        (4/S.b^30)*S.identitySecondMoment) : y ≤ (4/S.b^30)*S.sourceDim := by
    rw [identitySecondMoment, nsmul_eq_mul, ← Fintype.card_subtype, card_eq_nat_card,
      mul_left_comm] at hh
    exact le_of_mul_le_mul_left hh (Nat.cast_pos.2 Nat.card_pos)
  refine hcancel ?_
  calc #{s : S.ResidueGL | s ∈ S.reducedImage besselS} • hilbertSchmidtNorm
         (∑ t : G i, x.coeff t • P' (φ t)) ^ 2
    _ ≤ ∑ s : S.ResidueGL with s ∈ S.reducedImage besselS, ‖∑ t : G i,
      x.coeff t • f (s * φ t)‖ ^ 2 :=
      card_nsmul_le_sum _ _ _ fun s hs ↦ by rw [h_value (mem_filter.1 hs).2]
    _ ≤ ∑ s : S.ResidueGL, ‖∑ t : G i, x.coeff t • f (s * φ t)‖ ^ 2 := by grw [← subset_univ]
    _ ≤ ∑ s : S.ResidueGL, ‖f s‖ ^ 2 := h_conv
    _ = ∑ s : S.ResidueGL with s ∈ Ω, hilbertSchmidtNorm (P' s) ^ 2 := by
      simp [f, sum_filter, apply_ite (‖·‖), ite_pow, hilbertSchmidtNorm]
    _ ≤ ∑ s : S.ResidueGL with s ∈ S.pairedFrameFixer (i+1), hilbertSchmidtNorm (P' s)^2 := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ ↦ sq_nonneg _)
      apply monotone_filter_right
      rintro s _ ⟨r,hr,hs⟩
      apply mem_pairedFrameFixer.mpr
      intro w c
      have hh := mem_pairedFrameFixer.mp (reducedImage_le_pairedFrameFixer (i+1) hr) w c
      cases c <;> simp only [mem_vectorFixer_false, mem_vectorFixer_true, hs] at *
      all_goals exact hh
    _ ≤ (4/S.b^30)*S.identitySecondMoment := by
      simp only [P', hP.hilbertSchmidtNorm_sub_besselTranslate_sq]
      exact (secondMoment_eq_sum_secondMoment_singleton _ (S.pairedFrameFixer (i+1) :
        Set S.ResidueGL)).symm.trans_le (secondMoment_compl_pairedFrameFixer_tight (i+1))

open scoped Classical in
lemma HasAmplitudeBlocks.localProjector_energy_sharp [HasPrimitiveRoot5040 E]
    (hP : S.HasAmplitudeBlocks ρ P)
    (hρ : ∀ (s : S.ResidueGL) (v v' : V), ⟪ρ s v, ρ s v'⟫_ℂ = ⟪v, v'⟫_ℂ) (i : Fin 2)
    {x : MonoidAlgebra ℂ (∀ w : S.chosenPlaces i, GL 𝔰.BesselIndex (ResField w.val))}
    (hx : IsCentralProj x) {d : ℝ}
    (hx_mass : (∑ s, x.coeff s * LinearMap.trace ℂ _
      (S.besselTranslate (Pi.mulSingle i s))).re ≤ d * S.sourceDim) :
    hilbertSchmidtNorm
        (Representation.asAlgebraHom (ρ.comp (MonoidHom.mulSingle
          (fun j : Fin 2 ↦ ∀ w : S.chosenPlaces j, GL 𝔰.BesselIndex (ResField w.val)) i)) x ∘ₗ
          P) ^ 2 ≤
      (d + (2/S.b^15)) * S.sourceDim := by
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
  -- `|tr P'_x| ≤ ‖1‖ ‖P'_x‖`
  have hb : 0 < S.b := zero_lt_one.trans_le S.one_le_b
  have h_rest : (LinearMap.trace ℂ _ P').re ≤ (2/S.b^15) * S.sourceDim := by
    have h_inner : LinearMap.trace ℂ _ P' = ⟪hilbertSchmidtVector 1,
      hilbertSchmidtVector P'⟫_ℂ := by
      rw [inner_hilbertSchmidtVector, End.one_eq_id, LinearMap.adjoint_id, LinearMap.id_comp]
    rw [h_inner]
    refine (re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    suffices h_sq : (‖hilbertSchmidtVector
      (1 : End ℂ (EuclideanSpace ℂ (S.Classes × S.BesselCoord)))‖ *
        ‖hilbertSchmidtVector P'‖) ^ 2 ≤ ((2/S.b^15) * S.sourceDim) ^ 2 from
      (abs_le_of_sq_le_sq' h_sq (by positivity)).2
    calc
      _ = S.sourceDim * hilbertSchmidtNorm P' ^ 2 := by
        rw [mul_pow, ← hilbertSchmidtNorm_one_sq_eq_sourceDim, hilbertSchmidtNorm,
          hilbertSchmidtNorm]
      _ ≤ S.sourceDim * ((4/S.b^30)*S.sourceDim) := by
        grw [hP.localProjector_remainder_sharp hρ i hx]

      _ = ((2/S.b^15) * S.sourceDim) ^ 2 := by ring
  rw [h_trace, add_mul]
  exact add_le_add hx_mass h_rest

variable {g : ∀ i : Fin 2,
  MonoidAlgebra ℂ (∀ w : S.chosenPlaces i, GL 𝔰.BesselIndex (ResField w.val))}

open scoped Classical in
theorem HasAmplitudeBlocks.localProjector_bad_sharp [HasPrimitiveRoot5040 E]
    (hP : S.HasAmplitudeBlocks ρ P) (hρ : ∀ (s : S.ResidueGL) (x y : V), ⟪ρ s x, ρ s y⟫_ℂ = ⟪x,
      y⟫_ℂ)
    (hg : ∀ i : Fin 2, IsCentralProj (g i))
    {d : ℝ}
    (hm : ∀ i : Fin 2, (∑ s, (1-g i).coeff s * LinearMap.trace ℂ _
      (S.besselTranslate (Pi.mulSingle i s))).re ≤ d * S.sourceDim) :
    hilbertSchmidtNorm ((1 - ρ.asAlgebraHom (piTensorElem g)) ∘ₗ P) ^ 2 ≤
      (2 * (d + (2/S.b^15))) * S.sourceDim := by
  let e (i : Fin 2) : End ℂ V := Representation.asAlgebraHom (ρ.comp (.mulSingle _ i)) (g i)
  have h_factor : ρ.asAlgebraHom (piTensorElem g) = e 0 * e 1 := by
    have h_split : g = Pi.mulSingle 0 (g 0) * Pi.mulSingle 1 (g 1) := by
      ext i : 1
      fin_cases i <;> simp
    rw [h_split, map_mul, map_mul, asAlgebraHom_piTensorElem_mulSingle,
      asAlgebraHom_piTensorElem_mulSingle]
  have h_proj : (e 0).IsSymmetricProjection :=
    (hg 0).isSymmetricProjection (ρ := ρ.comp (.mulSingle _ 0)) fun _ ↦ hρ _
  have h_prime (i : Fin 2) : hilbertSchmidtNorm ((1 - e i) ∘ₗ P) ^ 2 ≤ (d + (2/S.b^15)) *
    S.sourceDim := by
    simpa [e] using hP.localProjector_energy_sharp hρ i (hg i).one_sub (hm i)
  rw [h_factor]
  calc hilbertSchmidtNorm ((1 - e 0 * e 1) ∘ₗ P) ^ 2
      ≤ hilbertSchmidtNorm ((1 - e 0) ∘ₗ P) ^ 2 + hilbertSchmidtNorm ((1 - e 1) ∘ₗ P) ^ 2 :=
        hilbertSchmidtNorm_one_sub_mul_comp_sq_le h_proj (e 1) P
    _ ≤ (2 * (d + (2/S.b^15))) * S.sourceDim := by linarith [h_prime 0, h_prime 1]


end New.Filling
namespace New.Data
open Matrix Complex Module InnerProductSpace EuclideanSpace Finset Fintype
attribute [local instance low] Fintype.ofFinite

end New.Data
