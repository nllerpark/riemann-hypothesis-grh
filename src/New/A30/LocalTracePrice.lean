/-
Adapted material and project-specific additions.
Upstream proof: Levent Alpöge. Readable edition: Copyright 2026 Anthropic, PBC.
Modifications and original contributions: Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
Source details and retained third-party credits: FILE_PROVENANCE_MANIFEST.tsv and ATTRIBUTION.md.
-/
import New.A30.ConvolutionTrace

noncomputable section
namespace New.Filling
open Matrix Complex Module InnerProductSpace EuclideanSpace LinearMap Finset Fintype
open scoped Classical
attribute [local instance low] Fintype.ofFinite
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰} [S.IsAdmissible]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {ρ : Representation ℂ S.ResidueGL V} {P : EuclideanSpace ℂ (S.Classes × S.BesselCoord) →ₗ[ℂ] V}

/-- Trace error on an actual one-prime Poincaré strip, with the model mass
of the central cut retained in the squared budget. -/
theorem HasAmplitudeBlocks.localTrace_error_price [HasPrimitiveRoot5040 E]
    (hP : S.HasAmplitudeBlocks ρ P)
    (hρ : ∀ s : S.ResidueGL, ∀ v v' : V, ⟪ρ s v, ρ s v'⟫_ℂ = ⟪v, v'⟫_ℂ)
    (i : Fin 2)
    {x : MonoidAlgebra ℂ (∀ w : S.chosenPlaces i, GL 𝔰.BesselIndex (ResField w.val))}
    (hx : IsCentralProj x) :
    ‖∑ t, x.coeff t * trace ℂ _ (P.adjoint ∘ₗ ρ (Pi.mulSingle i t) ∘ₗ P -
          S.besselTranslate (Pi.mulSingle i t))‖^2 ≤
      ((∑ t, x.coeff t * trace ℂ _ (S.besselTranslate (Pi.mulSingle i t))).re *
         ((4/S.b^30)*S.sourceDim)) := by
  let G (j : Fin 2) := ∀ w : S.chosenPlaces j, GL 𝔰.BesselIndex (ResField w.val)
  let φ : G i →* S.ResidueGL := MonoidHom.mulSingle G i
  let B := S.reducedImage besselS
  let Ω : Set S.ResidueGL := {s | ∃ r ∈ B, s (i+1) = r (i+1)}
  let r := S.besselTranslate
  let P' (s : S.ResidueGL) := P.adjoint ∘ₗ ρ s ∘ₗ P - S.besselTranslate s
  let f (s : S.ResidueGL) := if s ∈ Ω then P' s else 0
  have hleft {s : S.ResidueGL} (hs : s ∈ B) (u : S.ResidueGL) :
      P' (s*u) = r s ∘ₗ P' u := by
    simp only [P', r, hP.adjoint_comp_rep_mul_left hρ u hs, besselTranslate_mul_left hs,
      LinearMap.comp_sub, End.mul_eq_comp]
  have hpoint (t : G i) : φ t ∈ Ω := ⟨1, B.one_mem, by simp [φ]⟩
  have hff (s : S.ResidueGL) (hs : s ∈ B) (t : G i) : f (s * φ t) = r s ∘ₗ f (φ t) := by
    have hm : s * φ t ∈ Ω := ⟨s, hs, by simp [φ]⟩
    simp only [f, hm, hpoint, ite_true, hleft hs]
  have hr0 (s : S.ResidueGL) (hs : s ∉ B) : r s = 0 := besselTranslate_eq_zero hs
  have hunit (s : S.ResidueGL) (hs : s ∈ B) : (r s).adjoint ∘ₗ r s = 1 := by
    rw [show (r s).adjoint = r s⁻¹ from adjoint_besselTranslate s, ← End.mul_eq_comp,
      ← besselTranslate_mul (inv_mem hs) hs, inv_mul_cancel, besselTranslate_one]
  have hr (s : S.ResidueGL) (hs : s ∈ B) (t : G i) : r (s * φ t) = r s ∘ₗ r (φ t) :=
    besselTranslate_mul_left hs _
  have henergy : ∑ s, hilbertSchmidtNorm (f s)^2 ≤ (4/S.b^30)*S.identitySecondMoment := by
    calc _ = ∑ s : S.ResidueGL with s ∈ Ω, hilbertSchmidtNorm (P' s)^2 := by
           rw [sum_filter]
           apply Finset.sum_congr rfl
           intro s _
           by_cases hs : s ∈ Ω <;> simp [f, hs, hilbertSchmidtNorm]
         _ ≤ ∑ s : S.ResidueGL with s ∈ S.pairedFrameFixer (i+1), hilbertSchmidtNorm (P' s)^2 := by
           apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ ↦ sq_nonneg _)
           apply monotone_filter_right
           rintro s _ ⟨r',hr',hs⟩
           apply mem_pairedFrameFixer.mpr
           intro w c
           have hh := mem_pairedFrameFixer.mp (reducedImage_le_pairedFrameFixer (i+1) hr') w c
           cases c <;> simp only [mem_vectorFixer_false, mem_vectorFixer_true, hs] at *
           all_goals exact hh
         _ ≤ _ := by
           simp only [P', hP.hilbertSchmidtNorm_sub_besselTranslate_sq]
           exact (secondMoment_eq_sum_secondMoment_singleton _ (S.pairedFrameFixer (i+1) :
             Set S.ResidueGL)).symm.trans_le (secondMoment_compl_pairedFrameFixer_tight (i+1))
  let d := (∑ t, x.coeff t * trace ℂ _ (r (φ t))).re
  have h := traceCut_error_sq_le φ B r f hr0 hunit hr hff x hx
  have hd : 0 ≤ d := by
    have h' := traceCut_error_sq_le φ B r r hr0 hunit hr hr x hx
    by_contra! hd'
    have hc : (∑ t, x.coeff t * trace ℂ _ (r (φ t))) ≠ 0 := by
      intro hzero
      have hc := congrArg Complex.re hzero
      change d = 0 at hc
      linarith
    have hp : 0 < (Nat.card B : ℝ) * ‖∑ t, x.coeff t * trace ℂ _ (r (φ t))‖^2 :=
      mul_pos (Nat.cast_pos.mpr Nat.card_pos) (sq_pos_of_pos (norm_pos_iff.mpr hc))
    have hh : d * (∑ s, hilbertSchmidtNorm (r s)^2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hd'.le (sum_nonneg fun _ _ ↦ sq_nonneg _)
    exact (not_lt_of_ge (le_trans h' hh)) hp
  have hn : (0 : ℝ) < Nat.card B := Nat.cast_pos.mpr Nat.card_pos
  apply le_of_mul_le_mul_left (a := (Nat.card B : ℝ)) _ hn
  have hz := le_trans h (mul_le_mul_of_nonneg_left henergy hd)
  simp only [f,hpoint,ite_true] at hz
  convert hz using 1
  · rfl
  · change _ = d * ((4/S.b^30) * ((Nat.card B : ℝ) * S.sourceDim))
    change (Nat.card B : ℝ) * (d * ((4/S.b^30)*S.sourceDim)) = _
    ring
end New.Filling
