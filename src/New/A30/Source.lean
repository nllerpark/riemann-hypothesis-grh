-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
/-
Adapted material and project-specific additions.
Upstream proof: Levent Alpöge. Readable edition: Copyright 2026 Anthropic, PBC.
Modifications and original contributions: Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
Source details and retained third-party credits: FILE_PROVENANCE_MANIFEST.tsv and ATTRIBUTION.md.
-/
import New.Spanning.SecondMoment.SpanningTheorem

/-! A local induced-character input for the first half of the arithmetic supply.
The trace expansion below is taken from Spanning/Unfolding/Moments, with the
mass treated as a separate scalar input and the strip exponent retained. -/
noncomputable section
namespace New.Filling
open Matrix Complex Module InnerProductSpace EuclideanSpace Finset Fintype
attribute [local instance low] Fintype.ofFinite
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰} [S.IsAdmissible]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {ρ : Representation ℂ S.ResidueGL V} {P : EuclideanSpace ℂ (S.Classes × S.BesselCoord) →ₗ[ℂ] V}

open scoped Classical in
lemma HasAmplitudeBlocks.projectedEnergy_of_localTrace [HasPrimitiveRoot5040 E]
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
      (d + (S.b ^ 6)⁻¹) * S.sourceDim := by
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
  have h_rest : (LinearMap.trace ℂ _ P').re ≤ (S.b ^ 6)⁻¹ * S.sourceDim := by
    have h_inner : LinearMap.trace ℂ _ P' = ⟪hilbertSchmidtVector 1,
      hilbertSchmidtVector P'⟫_ℂ := by
      rw [inner_hilbertSchmidtVector, End.one_eq_id, LinearMap.adjoint_id, LinearMap.id_comp]
    rw [h_inner]
    refine (re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    suffices h_sq : (‖hilbertSchmidtVector
      (1 : End ℂ (EuclideanSpace ℂ (S.Classes × S.BesselCoord)))‖ *
        ‖hilbertSchmidtVector P'‖) ^ 2 ≤ ((S.b ^ 6)⁻¹ * S.sourceDim) ^ 2 from
      (abs_le_of_sq_le_sq' h_sq (by positivity)).2
    calc
      _ = S.sourceDim * hilbertSchmidtNorm P' ^ 2 := by
        rw [mul_pow, ← hilbertSchmidtNorm_one_sq_eq_sourceDim, hilbertSchmidtNorm,
          hilbertSchmidtNorm]
      _ ≤ S.sourceDim * (S.sourceDim / S.b ^ 12) := by
        grw [hP.hilbertSchmidtNorm_sum_smul_sub_besselTranslate_sq_le hρ i hx]

      _ = ((S.b ^ 6)⁻¹ * S.sourceDim) ^ 2 := by ring
  rw [h_trace, add_mul]
  exact add_le_add hx_mass h_rest

variable {g : ∀ i : Fin 2,
  MonoidAlgebra ℂ (∀ w : S.chosenPlaces i, GL 𝔰.BesselIndex (ResField w.val))}

open scoped Classical in
theorem HasAmplitudeBlocks.badEnergy_of_localTrace [HasPrimitiveRoot5040 E]
    (hP : S.HasAmplitudeBlocks ρ P) (hρ : ∀ (s : S.ResidueGL) (x y : V), ⟪ρ s x, ρ s y⟫_ℂ = ⟪x,
      y⟫_ℂ)
    (hg : ∀ i : Fin 2, IsCentralProj (g i))
    {d : ℝ}
    (hm : ∀ i : Fin 2, (∑ s, (1-g i).coeff s * LinearMap.trace ℂ _
      (S.besselTranslate (Pi.mulSingle i s))).re ≤ d * S.sourceDim) :
    hilbertSchmidtNorm ((1 - ρ.asAlgebraHom (piTensorElem g)) ∘ₗ P) ^ 2 ≤
      (2 * (d + (S.b ^ 6)⁻¹)) * S.sourceDim := by
  let e (i : Fin 2) : End ℂ V := Representation.asAlgebraHom (ρ.comp (.mulSingle _ i)) (g i)
  have h_factor : ρ.asAlgebraHom (piTensorElem g) = e 0 * e 1 := by
    have h_split : g = Pi.mulSingle 0 (g 0) * Pi.mulSingle 1 (g 1) := by
      ext i : 1
      fin_cases i <;> simp
    rw [h_split, map_mul, map_mul, asAlgebraHom_piTensorElem_mulSingle,
      asAlgebraHom_piTensorElem_mulSingle]
  have h_proj : (e 0).IsSymmetricProjection :=
    (hg 0).isSymmetricProjection (ρ := ρ.comp (.mulSingle _ 0)) fun _ ↦ hρ _
  have h_prime (i : Fin 2) : hilbertSchmidtNorm ((1 - e i) ∘ₗ P) ^ 2 ≤ (d + (S.b ^ 6)⁻¹) *
    S.sourceDim := by
    simpa [e] using hP.projectedEnergy_of_localTrace hρ i (hg i).one_sub (hm i)
  rw [h_factor]
  calc hilbertSchmidtNorm ((1 - e 0 * e 1) ∘ₗ P) ^ 2
      ≤ hilbertSchmidtNorm ((1 - e 0) ∘ₗ P) ^ 2 + hilbertSchmidtNorm ((1 - e 1) ∘ₗ P) ^ 2 :=
        hilbertSchmidtNorm_one_sub_mul_comp_sq_le h_proj (e 1) P
    _ ≤ (2 * (d + (S.b ^ 6)⁻¹)) * S.sourceDim := by linarith [h_prime 0, h_prime 1]

open scoped Classical in
theorem HasAmplitudeBlocks.near_of_localTrace [HasPrimitiveRoot5040 E]
    (hP : S.HasAmplitudeBlocks ρ P)
    (hρ : ∀ (s : S.ResidueGL) (x y : V), ⟪ρ s x, ρ s y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hg : ∀ i : Fin 2, IsCentralProj (g i))
    {d : ℝ}
    (hm : ∀ i : Fin 2, (∑ s, (1-g i).coeff s * LinearMap.trace ℂ _
      (S.besselTranslate (Pi.mulSingle i s))).re ≤ d * S.sourceDim) :
    IsNearIsometry (ρ.asAlgebraHom (piTensorElem g) ∘ₗ P) (2*d + 3*(S.b ^ 6)⁻¹) := by
  -- `P` itself is almost an isometry, as `‖P* P - 1‖² ≤ b⁻¹² D_X`.
  have h_isom : IsNearIsometry P (S.b ^ 6)⁻¹ := by
    refine isNearIsometry_of_hilbertSchmidtNorm_le (by positivity)
      (hP.hilbertSchmidtNorm_sub_one_sq_le.trans ?_)
    rw [finrank_source_eq_sourceDim, inv_pow, ← pow_mul, ← div_eq_inv_mul]
  have h_bad : hilbertSchmidtNorm ((1 - ρ.asAlgebraHom (piTensorElem g)) ∘ₗ P) ^ 2 ≤
      (2 * (d + (S.b ^ 6)⁻¹)) * finrank ℂ (EuclideanSpace ℂ (S.Classes × S.BesselCoord)) := by
    rw [finrank_source_eq_sourceDim]
    exact hP.badEnergy_of_localTrace hρ hg hm
  have h_proj : (ρ.asAlgebraHom (piTensorElem g)).IsSymmetricProjection :=
    (IsCentralProj.piTensorElem hg).isSymmetricProjection hρ
  exact (h_isom.proj_comp h_proj h_bad).mono (le_of_eq (by ring))

end New.Filling

namespace New.Data
open Matrix Complex Module InnerProductSpace EuclideanSpace Finset Fintype
attribute [local instance low] Fintype.ofFinite


end New.Data

namespace New
open Finset Fintype Real Polynomial

/-- Lower bound for the weighted number of good tuples, independently of the
measure in which this weight will be used. The elementary count is extracted
from the finite label count in Spanning/MainTerm/BadTypes. -/
theorem goodTupleWeight_lower {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ι → Type*} [∀ w, Field (k w)] [∀ w, Finite (k w)]
    {q M r f : ℕ} [NeZero M] (ε L : ℝ)
    (hq : ∀ w, Nat.card (k w) = q) (hf : Fintype.card ι = f)
    (hr_one_lt : 1 < r) (hrq : r < q) (hε_le : ε ≤ 1)
    (hε_ge : (1 + M + 2*r)/q ≤ ε)
    (hL : 2*r*(2*(r*Real.log q)+1)*L ≤ f) :
    1 - f*ε - exp (-L) ≤ (#(goodTuples (k:=k) M r) : ℝ) *
      ((1-(r:ℝ)/q)/q^r)^f := by
  classical
  let u : ℝ := 1 / (2 * r * (2 * (r * Real.log q) + 1))
  let m : ℝ := (1 - r / q) / q ^ r
  let allowed (w : ι) : Finset (k w)[X] := {c ∈ monicsOfDegree (k w) r | IsAllowedPolynomial M r c}
  let nonPrim (w : ι) : Finset (k w)[X] := {c ∈ monicsOfDegree (k w) r | ¬IsPrimitivePolynomial r c}
  set good : Finset (∀ w : ι, (k w)[X]) := goodTuples M r
  have m_nonneg : 0 ≤ m := by bound [(mod_cast hrq.le : (r : ℝ) ≤ q)]
  have nonPrim_le (w : ι) : #(nonPrim w) * m ≤ exp (-u) :=
    card_not_primitive_mul_le (k w) (hq w) hr_one_lt hrq
  have cover : piFinset allowed \ piFinset nonPrim ⊆ good := by
    intro c hc
    simp only [mem_sdiff, mem_piFinset, allowed, nonPrim, mem_filter] at hc
    grind [mem_goodTuples]
  have pow_le_sum : (1 - ε) ^ f ≤ (#good : ℝ) * m^f + exp (-(f * u)) := calc
    _ = ∏ _ : ι, (1 - ε) := by simp [hf]
    _ ≤ ∏ w, #(allowed w) * m := prod_le_prod₀ (by bound) fun w _ ↦
      one_sub_le_card_allowed_mul (k w) (hq w) hr_one_lt hrq hε_ge
    _ = #(piFinset allowed) * ∏ _ : ι, m := by simp [prod_mul_distrib]
    _ ≤ (#good + #(piFinset nonPrim)) * ∏ _ : ι, m := by
      grw [card_le_card_sdiff_add_card, card_le_card cover, Nat.cast_add]
    _ = #good • ∏ _ : ι, m + ∏ w, #(nonPrim w) * m := by simp [add_mul, prod_mul_distrib]
    _ ≤ (#good : ℝ) * m^f + exp (-(f * u)) := by
      grw [nonPrim_le]
      simp [hf, ← exp_nsmul, nsmul_eq_mul]
  have bernoulli : 1 - f * ε ≤ (1 - ε) ^ f := by
    simpa [sub_eq_add_neg] using one_add_mul_le_pow (show -2 ≤ -ε by linarith) f
  have hex : exp (-(f*u)) ≤ exp (-L) := by
    gcongr
    rwa [mul_one_div, le_div_iff₀' (by positivity)]
  change 1-f*ε-exp (-L) ≤ (#good : ℝ) * m^f
  linarith only [bernoulli,pow_le_sum,hex]
end New
