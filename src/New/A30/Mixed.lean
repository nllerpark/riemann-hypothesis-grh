-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
/-
Adapted material and project-specific additions.
Upstream proof: Levent Alpöge. Readable edition: Copyright 2026 Anthropic, PBC.
Modifications and original contributions: Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
Source details and retained third-party credits: FILE_PROVENANCE_MANIFEST.tsv and ATTRIBUTION.md.
-/
import New.Spanning.SecondMoment.TransversalPacking

/-! A mixed carrier for the two-prime Poincaré map. The deep-link and
square-cut estimates used below are the upstream restricted unfolding.
The transversal counting argument is that of A29, with a larger subgroup. -/
noncomputable section
namespace New.Filling
open Matrix Complex Module InnerProductSpace EuclideanSpace Finset Fintype
attribute [local instance low] Fintype.ofFinite
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰} [S.IsAdmissible]

open Classical in
/-- At one prime fix only the first isotropic vector on both split sides. -/
def pairedFrameFixer (S : Filling E 𝔰) (i : Fin 2) : Subgroup S.ResidueGL :=
  ⨅ (w : S.chosenPlaces i) (c : Bool), S.vectorFixer w (c, ⟨Pi.single 0 1, by simp⟩)

omit [S.IsAdmissible] in
lemma mem_pairedFrameFixer {s : S.ResidueGL} {i : Fin 2} :
    s ∈ S.pairedFrameFixer i ↔ ∀ (w : S.chosenPlaces i) (c : Bool),
      s ∈ S.vectorFixer w (c, ⟨Pi.single 0 1, by simp⟩) := by
  simp [pairedFrameFixer]

omit [S.IsAdmissible] in
lemma reducedImage_le_pairedFrameFixer (i : Fin 2) :
    S.reducedImage besselS ≤ S.pairedFrameFixer i := by
  rintro s ⟨k, hk, rfl⟩
  apply mem_pairedFrameFixer.mpr
  intro w c
  rw [mem_vectorFixer, mulVec_frameImage_one_mulVec, actionAt_reduction]
  ext j
  have h_col : (k : S.GFin).val j (𝔰.besselFrame 0) = if j = 𝔰.besselFrame 0 then 1 else 0 := by
    rw [apply_besselFrame_zero_of_mem_besselS hk j, Matrix.one_apply]
  simp only [Matrix.mulVec_single_one]
  obtain rfl | hj := eq_or_ne j (𝔰.besselFrame 0)
  · simp [h_col, ← Submonoid.one_def, Matrix.one_apply]
  · simp [hj, h_col, ← ZeroMemClass.zero_def]

lemma pairedFrameFixer_avoidsScalarCosets [HasPrimitiveRoot5040 E] (i : Fin 2) :
    S.AvoidsScalarCosets (S.pairedFrameFixer i : Set S.ResidueGL) := by
  rintro ζ h_int hζ hne s hs ⟨t, ht, heq⟩
  refine hne (S.eq_one_of_reduceAt_scalar_eq_one hζ h_int i fun w ↦ ?_)
  have h := mem_vectorFixer_false.mp ((mem_pairedFrameFixer.mp hs) w false)
  rw [mulVec_frameImage_one_mulVec, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at h
  have he := congrFun h (𝔰.besselFrame 0)
  change (s i w).val (𝔰.besselFrame 0) (𝔰.besselFrame 0) =
    (1 : Matrix _ _ _) (𝔰.besselFrame 0) (𝔰.besselFrame 0) at he
  simpa [heq i w, apply_besselFrame_zero_of_mem_reducedImage ht] using he

open scoped Classical in
/-- The localized square expansion controls this entire mixed subgroup. -/
theorem secondMoment_compl_pairedFrameFixer_tight [HasPrimitiveRoot5040 E] (i : Fin 2) :
    secondMoment (S.amplitudeSum .full (S.ratMiddle E).besselSᶜ)
      (S.pairedFrameFixer i : Set S.ResidueGL) ≤ (4 / S.b ^ 30) * S.identitySecondMoment := by
  classical
  have hb : 1000 ≤ S.b := S.thousand_le_b
  have h_main_nonneg : 0 ≤ S.mainSecondMoment := mainSecondMoment_nonneg
  have h_id_nonneg : 0 ≤ S.identitySecondMoment := identitySecondMoment_nonneg
  set Ω : Set S.ResidueGL := (S.pairedFrameFixer i : Set S.ResidueGL)
  set meetBound : ℕ := ∏ _ : S.chosenPlaces i × Bool, S.levelPrime i with h_meetBound_def
  have h_meetBound_ne : meetBound ≠ 0 :=
    prod_ne_zero_iff.2 fun _ _ ↦ (S.levelPrime_prime_and_ne i).1.ne_zero
  have h_meet (s : S.ResidueGL) (hs : s ∈ Ω) : meetBound ≤ S.meetNorm s := by
    let φ (p : S.chosenPlaces i × Bool) : (Σ j, S.chosenPlaces j) × Bool := (⟨i, p.1⟩, p.2)
    have hφ : φ.Injective := fun p p' h ↦ by simpa [φ, Prod.ext_iff] using h
    have hm : ∀ p ∈ univ.image φ, S.MeetsAt s p := by
      refine forall_mem_image.2 (fun p _ ↦ ?_)
      exact meetsAt_of_mem_vectorFixer (S := S) (i := i) (w := p.1)
        (d := (p.2, ⟨Pi.single 0 1, by simp⟩)) ((mem_pairedFrameFixer.mp hs) p.1 p.2)
    exact (prod_image hφ.injOn).symm.trans_le (prod_le_meetNorm hm)
  have h_links : (S.b ^ (2 * Core.numInfPlaces E) / meetBound) ^ 𝔰.k * S.mainSecondMoment ≤
      (S.b ^ 30)⁻¹ * S.identitySecondMoment := by
    have hM : (0 : ℝ) < S.M := Nat.cast_pos.2 (two_pos.trans_le two_le_M)
    have h_meetBound_ge : (S.M / S.b) ^ Core.numInfPlaces E ≤ meetBound := by
      grw [h_meetBound_def, prod_const, card_univ, Fintype.card_prod, S.card_chosenPlaces,
          Fintype.card_bool,
        Nat.cast_pow, pow_mul', M_div_b_le_levelPrime_sq]
    have h_exp : 30 ≤ 3 * (𝔰.k * Core.numInfPlaces E) := by
      linarith [S.forty_le_k_mul_numInfPlaces]
    calc _ ≤ (S.b ^ (2 * Core.numInfPlaces E) / (S.M / S.b) ^ Core.numInfPlaces E) ^ 𝔰.k *
          ((S.M / S.b ^ 6) ^ (𝔰.k * Core.numInfPlaces E) * S.identitySecondMoment) := by
          grw [(inferInstance : S.IsAdmissible).mainSecondMoment_le, ← h_meetBound_ge]
      _ = (S.b ^ (3 * (𝔰.k * Core.numInfPlaces E)))⁻¹ * S.identitySecondMoment := by
        simp only [div_pow]
        field
      _ ≤ (S.b ^ 30)⁻¹ * S.identitySecondMoment := by grw [pow_le_pow_right₀ S.one_le_b h_exp]
  have h_sqrt : √(secondMoment (S.amplitudeSum .full (S.ratMiddle E).besselSᶜ) Ω) ≤
      2 * (S.b ^ 15)⁻¹ * √S.identitySecondMoment :=
    calc _ ≤ √((S.b ^ (2 * Core.numInfPlaces E) / meetBound) ^ 𝔰.k * S.mainSecondMoment) +
          (S.b ^ 15)⁻¹ * √S.identitySecondMoment :=
          sqrt_secondMoment_compl_besselS_le (pairedFrameFixer_avoidsScalarCosets i)
            (by positivity)
            (linkSecondMoment_le_of_le_meetNorm h_meetBound_ne h_meet)
      _ ≤ √((S.b ^ 30)⁻¹ * S.identitySecondMoment) + (S.b ^ 15)⁻¹ * √S.identitySecondMoment := by
        grw [h_links]
      _ = 2 * (S.b ^ 15)⁻¹ * √S.identitySecondMoment := by
        rw [Real.sqrt_mul' _ h_id_nonneg, Real.sqrt_inv, pow_mul _ 15 2,
          Real.sqrt_sq (by positivity)]
        ring
  have h' := (Real.sqrt_le_iff.mp h_sqrt).2
  rw [mul_pow, mul_pow, Real.sq_sqrt h_id_nonneg, inv_pow, ← pow_mul] at h'
  convert h' using 1 <;> ring

open scoped Classical in
theorem secondMoment_compl_pairedFrameFixer_le [HasPrimitiveRoot5040 E] (i : Fin 2) :
    secondMoment (S.amplitudeSum .full (S.ratMiddle E).besselSᶜ)
      (S.pairedFrameFixer i : Set S.ResidueGL) ≤ (S.b ^ 12)⁻¹ * S.identitySecondMoment := by
  apply (secondMoment_compl_pairedFrameFixer_tight i).trans
  apply mul_le_mul_of_nonneg_right _ identitySecondMoment_nonneg
  have hb : 0 < S.b := zero_lt_one.trans_le S.one_le_b
  have h4 : 4 ≤ S.b^18 := (by linarith [S.thousand_le_b] : (4:ℝ) ≤ S.b).trans
    (le_self_pow₀ S.one_le_b (by decide))
  rw [← one_div]
  rw [div_le_div_iff₀ (pow_pos hb _) (pow_pos hb _)]
  calc (4:ℝ) * S.b^12 ≤ S.b^18 * S.b^12 :=
         mul_le_mul_of_nonneg_right h4 (pow_nonneg hb.le _)
       _ = 1 * S.b^30 := by ring

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {ρ : Representation ℂ S.ResidueGL V}
  {P : EuclideanSpace ℂ (S.Classes × S.BesselCoord) →ₗ[ℂ] V}

open scoped Classical in
/-- Transversal counting transports an arithmetic off-Bessel mass bound on any containing subgroup. -/
theorem HasAmplitudeBlocks.subgroup_column_energy [HasPrimitiveRoot5040 E]
    (hP : S.HasAmplitudeBlocks ρ P)
    (hρ : ∀ (g : S.ResidueGL) (v w : V), ⟪ρ g v, ρ g w⟫_ℂ = ⟪v,w⟫_ℂ)
    {ι : Type*} [Fintype ι] (g : ι → S.ResidueGL) (K : Subgroup S.ResidueGL)
    (hR : S.reducedImage besselS ≤ K) {δ : ℝ}
    (hbound : secondMoment (S.amplitudeSum .full (S.ratMiddle E).besselSᶜ)
      (K : Set S.ResidueGL) ≤ δ * S.identitySecondMoment)
    (hmem : ∀ a, g a ∈ K)
    (hsep : ∀ a b, (g a)⁻¹ * g b ∈ S.reducedImage besselS → a=b) (j : ι) :
    ∑ k, hilbertSchmidtNorm (P.adjoint ∘ₗ ρ ((g k)⁻¹ * g j) ∘ₗ P
      - S.besselTranslate ((g k)⁻¹ * g j))^2 ≤ δ * S.sourceDim := by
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
  let Ω : Finset S.ResidueGL := univ.filter (fun s ↦ s ∈ K)
  have hsub : univ.map emb ⊆ Ω := by
    intro s hs
    obtain ⟨⟨r,k⟩, -, rfl⟩ := mem_map.mp hs
    apply mem_filter.mpr
    exact ⟨mem_univ _, (K).mul_mem
      (hR r.prop) ((K).mul_mem
      ((K).inv_mem (hmem k)) (hmem j))⟩
  have hinv (r : R) (s : S.ResidueGL) : f (r.val*s) = f s := by
    dsimp [f,E₀]
    rw [hP.adjoint_comp_rep_mul_left hρ _ r.prop,
      besselTranslate_mul_left r.prop, End.mul_eq_comp, ← LinearMap.comp_sub,
      hilbertSchmidtNorm_besselTranslate_comp r.prop]
  have hmass : (Fintype.card R : ℝ) * (∑ k, f (t k)) ≤
      δ * S.identitySecondMoment := by
    calc _ = ∑ x : R × ι, f (a x) := by
              rw [Fintype.sum_prod_type]; simp [a,hinv]
         _ = ∑ s ∈ univ.map emb, f s := by simp [emb]
         _ ≤ ∑ s ∈ Ω, f s := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ sq_nonneg _)
         _ ≤ _ := by
           dsimp [Ω,f,E₀]
           simp only [hP.hilbertSchmidtNorm_sub_besselTranslate_sq]
           exact (secondMoment_eq_sum_secondMoment_singleton _
             (K : Set S.ResidueGL)).symm.trans_le
             hbound
  change (∑ k, f (t k)) ≤ _
  have hcard : 0 < (Fintype.card R : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  apply le_of_mul_le_mul_left (a:=(Fintype.card R:ℝ)) _ hcard
  rw [identitySecondMoment, Nat.card_eq_fintype_card] at hmass
  convert hmass using 1; ring

open scoped Classical in
/-- Each actual Gram column over the larger mixed subgroup has small squared error. -/
theorem HasAmplitudeBlocks.pairedFrame_column_energy [HasPrimitiveRoot5040 E]
    (hP : S.HasAmplitudeBlocks ρ P)
    (hρ : ∀ (g : S.ResidueGL) (v w : V), ⟪ρ g v, ρ g w⟫_ℂ = ⟪v,w⟫_ℂ)
    {ι : Type*} [Fintype ι] (g : ι → S.ResidueGL) (i : Fin 2)
    (hmem : ∀ a, g a ∈ S.pairedFrameFixer i)
    (hsep : ∀ a b, (g a)⁻¹ * g b ∈ S.reducedImage besselS → a=b) (j : ι) :
    ∑ k, hilbertSchmidtNorm (P.adjoint ∘ₗ ρ ((g k)⁻¹ * g j) ∘ₗ P
      - S.besselTranslate ((g k)⁻¹ * g j))^2 ≤ S.sourceDim / S.b^12 := by
  rw [div_eq_inv_mul]
  exact hP.subgroup_column_energy hρ g (S.pairedFrameFixer i)
    (reducedImage_le_pairedFrameFixer i) (secondMoment_compl_pairedFrameFixer_le i) hmem hsep j

open scoped Classical in
/-- Each actual Gram column over the larger mixed subgroup has small squared error. -/
theorem HasAmplitudeBlocks.pairedFrame_column_energy_tight [HasPrimitiveRoot5040 E]
    (hP : S.HasAmplitudeBlocks ρ P)
    (hρ : ∀ (g : S.ResidueGL) (v w : V), ⟪ρ g v, ρ g w⟫_ℂ = ⟪v,w⟫_ℂ)
    {ι : Type*} [Fintype ι] (g : ι → S.ResidueGL) (i : Fin 2)
    (hmem : ∀ a, g a ∈ S.pairedFrameFixer i)
    (hsep : ∀ a b, (g a)⁻¹ * g b ∈ S.reducedImage besselS → a=b) (j : ι) :
    ∑ k, hilbertSchmidtNorm (P.adjoint ∘ₗ ρ ((g k)⁻¹ * g j) ∘ₗ P
      - S.besselTranslate ((g k)⁻¹ * g j))^2 ≤ (4 / S.b^30) * S.sourceDim := by
  exact hP.subgroup_column_energy hρ g (S.pairedFrameFixer i)
    (reducedImage_le_pairedFrameFixer i) (secondMoment_compl_pairedFrameFixer_tight i) hmem hsep j

end New.Filling

namespace New.Data
open Finset InnerProductSpace
open scoped Classical in
/-- Column estimate on the scaled Poincaré maps of the admissible datum. -/
theorem scaledPoincare_pairedFrame_energy {P : Parameters} (D : Data P)
    {ι : Type*} [Fintype ι] (g : ι → D.filling.ResidueGL) (i : Fin 2)
    (hmem : ∀ a, g a ∈ D.filling.pairedFrameFixer i)
    (hsep : ∀ a b, (g a)⁻¹ * g b ∈ D.filling.reducedImage besselS → a=b) (j : ι) :
    ∑ k, hilbertSchmidtNorm (D.scaledPoincare.adjoint ∘ₗ
      D.levelRepresentation ((g k)⁻¹ * g j) ∘ₗ D.scaledPoincare -
      D.filling.besselTranslate ((g k)⁻¹ * g j))^2 ≤ D.filling.sourceDim / D.filling.b^12 :=
  D.hasAmplitudeBlocks_scaledPoincare.pairedFrame_column_energy D.inner_levelRepresentation
    g i hmem hsep j

end New.Data
namespace New.Filling
open Matrix Complex Module InnerProductSpace EuclideanSpace Finset Fintype
attribute [local instance low] Fintype.ofFinite
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰} [S.IsAdmissible]

open Classical in
/-- The primal first vector is fixed at all places of the distinguished prime.
Only the places in J also fix its split-Gram covector. -/
def partialPairedFrameFixer (S : Filling E 𝔰) (i : Fin 2) (J : Finset (S.chosenPlaces i)) :
    Subgroup S.ResidueGL :=
  (⨅ (w : S.chosenPlaces i), S.vectorFixer w (false, ⟨Pi.single 0 1, by simp⟩)) ⊓
    (⨅ (w : J), S.vectorFixer w.val (true, ⟨Pi.single 0 1, by simp⟩))

omit [S.IsAdmissible] in
lemma mem_partialPairedFrameFixer {s : S.ResidueGL} {i : Fin 2} {J : Finset (S.chosenPlaces i)} :
    s ∈ S.partialPairedFrameFixer i J ↔
      (∀ w : S.chosenPlaces i, s ∈ S.vectorFixer w (false, ⟨Pi.single 0 1, by simp⟩)) ∧
      (∀ w : J, s ∈ S.vectorFixer w.val (true, ⟨Pi.single 0 1, by simp⟩)) := by
  simp only [partialPairedFrameFixer, Subgroup.mem_inf, Subgroup.mem_iInf]

omit [S.IsAdmissible] in
lemma pairedFrameFixer_le_partial (i : Fin 2) (J : Finset (S.chosenPlaces i)) :
    S.pairedFrameFixer i ≤ S.partialPairedFrameFixer i J := fun _ hs ↦
  mem_partialPairedFrameFixer.mpr ⟨fun w ↦ (mem_pairedFrameFixer.mp hs) w false,
    fun w ↦ (mem_pairedFrameFixer.mp hs) w.val true⟩

lemma partialPairedFrameFixer_avoidsScalarCosets [HasPrimitiveRoot5040 E] (i : Fin 2)
    (J : Finset (S.chosenPlaces i)) :
    S.AvoidsScalarCosets (S.partialPairedFrameFixer i J : Set S.ResidueGL) := by
  rintro ζ h_int hζ hne s hs ⟨t, ht, heq⟩
  refine hne (S.eq_one_of_reduceAt_scalar_eq_one hζ h_int i fun w ↦ ?_)
  have h := mem_vectorFixer_false.mp ((mem_partialPairedFrameFixer.mp hs).1 w)
  rw [mulVec_frameImage_one_mulVec, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at h
  have he := congrFun h (𝔰.besselFrame 0)
  change (s i w).val (𝔰.besselFrame 0) (𝔰.besselFrame 0) =
    (1 : Matrix _ _ _) (𝔰.besselFrame 0) (𝔰.besselFrame 0) at he
  simpa [heq i w, apply_besselFrame_zero_of_mem_reducedImage ht] using he

omit [S.IsAdmissible] in
open scoped Classical in
/-- The exact depth is the number of primal observations plus the number of
dual observations. -/
lemma partialPairedFrameFixer_le_meetNorm {i : Fin 2} {J : Finset (S.chosenPlaces i)}
    {s : S.ResidueGL} (hs : s ∈ S.partialPairedFrameFixer i J) :
    S.levelPrime i ^ (Core.numInfPlaces E + #J) ≤ S.meetNorm s := by
  classical
  let φ : S.chosenPlaces i ⊕ J → (Σ j, S.chosenPlaces j) × Bool :=
    Sum.elim (fun w ↦ (⟨i, w⟩, false)) (fun w ↦ (⟨i, w.val⟩, true))
  have hφ : φ.Injective := by
    intro x y h
    cases x <;> cases y <;> simpa [φ, Prod.ext_iff] using h
  have hm : ∀ p ∈ univ.image φ, S.MeetsAt s p := by
    refine forall_mem_image.2 (fun p _ ↦ ?_)
    cases p with
    | inl w =>
      exact meetsAt_of_mem_vectorFixer (S := S) (i := i) (w := w)
        (d := (false, ⟨Pi.single 0 1, by simp⟩)) ((mem_partialPairedFrameFixer.mp hs).1 w)
    | inr w =>
      exact meetsAt_of_mem_vectorFixer (S := S) (i := i) (w := w.val)
        (d := (true, ⟨Pi.single 0 1, by simp⟩)) ((mem_partialPairedFrameFixer.mp hs).2 w)
  have h := (prod_image hφ.injOn).symm.trans_le (prod_le_meetNorm hm)
  simpa [φ, Fintype.prod_sum_type, S.card_chosenPlaces, pow_add] using h

open scoped Classical in
/-- Uniform arithmetic estimate for any selected set of dual sites. -/
theorem sqrt_secondMoment_partialPairedFrameFixer_le [HasPrimitiveRoot5040 E]
    (i : Fin 2) (J : Finset (S.chosenPlaces i)) :
    √(secondMoment (S.amplitudeSum .full (S.ratMiddle E).besselSᶜ)
      (S.partialPairedFrameFixer i J : Set S.ResidueGL)) ≤
    √((S.b ^ (2 * Core.numInfPlaces E) / (S.levelPrime i : ℝ) ^ (Core.numInfPlaces E + #J)) ^
      𝔰.k * S.mainSecondMoment) + (S.b ^ 15)⁻¹ * √S.identitySecondMoment := by
  have hb : 0 ≤ S.b := zero_le_one.trans S.one_le_b
  have hm : 0 ≤ S.mainSecondMoment := mainSecondMoment_nonneg
  apply sqrt_secondMoment_compl_besselS_le (partialPairedFrameFixer_avoidsScalarCosets i J)
    (by positivity)
  simpa only [Nat.cast_pow] using linkSecondMoment_le_of_le_meetNorm
    (pow_ne_zero (Core.numInfPlaces E + #J) (S.levelPrime_prime_and_ne i).1.ne_zero)
    (fun _ hs ↦ partialPairedFrameFixer_le_meetNorm hs)

end New.Filling

namespace New.Filling
open Matrix Complex Module InnerProductSpace EuclideanSpace Finset Fintype
attribute [local instance low] Fintype.ofFinite
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰} [S.IsAdmissible]
open scoped Classical in
/-- Convert a numerical meet-depth certificate to the sharper localized mass budget. -/
theorem partialPairedFrameFixer_mass_of_price [HasPrimitiveRoot5040 E]
    (i : Fin 2) (J : Finset (S.chosenPlaces i))
    (hprice : (S.b ^ (2 * Core.numInfPlaces E) /
      (S.levelPrime i : ℝ) ^ (Core.numInfPlaces E + #J)) ^ 𝔰.k * S.mainSecondMoment ≤
      (S.b ^ 30)⁻¹ * S.identitySecondMoment) :
    secondMoment (S.amplitudeSum .full (S.ratMiddle E).besselSᶜ)
      (S.partialPairedFrameFixer i J : Set S.ResidueGL) ≤ (4 / S.b ^ 30) * S.identitySecondMoment := by
  have hb : 0 ≤ S.b := zero_le_one.trans S.one_le_b
  have hId : 0 ≤ S.identitySecondMoment := identitySecondMoment_nonneg
  have h := (sqrt_secondMoment_partialPairedFrameFixer_le i J).trans
    (add_le_add_left (Real.sqrt_le_sqrt hprice) _)
  rw [Real.sqrt_mul' _ hId, Real.sqrt_inv, pow_mul _ 15 2, Real.sqrt_sq (by positivity)] at h
  have h' := (Real.sqrt_le_iff.mp h).2
  rw [← two_mul, mul_pow, mul_pow, Real.sq_sqrt hId, inv_pow, ← pow_mul] at h'
  convert h' using 1 <;> ring

end New.Filling

namespace New.Data
open Finset InnerProductSpace
open scoped Classical in
/-- Actual scaled Poincaré column on any partial mixed carrier meeting the numerical price. -/
theorem scaledPoincare_partialPairedFrame_energy {P : Parameters} (D : Data P)
    {ι : Type*} [Fintype ι] (g : ι → D.filling.ResidueGL) (i : Fin 2)
    (J : Finset (D.filling.chosenPlaces i))
    (hprice : (D.filling.b ^ (2 * Core.numInfPlaces D.E) /
      (D.filling.levelPrime i : ℝ) ^ (Core.numInfPlaces D.E + #J)) ^ D.shape.k *
      D.filling.mainSecondMoment ≤ (D.filling.b ^ 30)⁻¹ * D.filling.identitySecondMoment)
    (hmem : ∀ a, g a ∈ D.filling.partialPairedFrameFixer i J)
    (hsep : ∀ a b, (g a)⁻¹ * g b ∈ D.filling.reducedImage besselS → a=b) (j : ι) :
    ∑ k, hilbertSchmidtNorm (D.scaledPoincare.adjoint ∘ₗ
      D.levelRepresentation ((g k)⁻¹ * g j) ∘ₗ D.scaledPoincare -
      D.filling.besselTranslate ((g k)⁻¹ * g j))^2 ≤ (4 / D.filling.b^30) * D.filling.sourceDim :=
  D.hasAmplitudeBlocks_scaledPoincare.subgroup_column_energy D.inner_levelRepresentation g
    (D.filling.partialPairedFrameFixer i J) ((Filling.reducedImage_le_pairedFrameFixer i).trans
      (Filling.pairedFrameFixer_le_partial i J)) (Filling.partialPairedFrameFixer_mass_of_price i J hprice)
    hmem hsep j
end New.Data

namespace New
open Module LinearMap
variable {X V : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- Every null direction contributes one to squared Hilbert--Schmidt Gram error. -/
theorem finrank_ker_le_gram_error (Y : X →ₗ[ℂ] V) :
    (finrank ℂ Y.ker : ℝ) ≤ hilbertSchmidtNorm (Y.adjoint ∘ₗ Y - 1)^2 := by
  let Q := orthoProj Y.ker
  have hzero (x : X) : Y (Q x) = 0 := Y.ker.starProjection_apply_mem x
  have heq : (Y.adjoint ∘ₗ Y - 1) ∘ₗ Q = -Q := by
    ext x
    simp [LinearMap.comp_apply, hzero]
  have h := hilbertSchmidtNorm_comp_orthoProj_le (Y.adjoint ∘ₗ Y - 1) Y.ker
  change hilbertSchmidtNorm (_ ∘ₗ Q) ≤ _ at h
  rw [heq] at h
  have hneg : hilbertSchmidtNorm (-Q) = hilbertSchmidtNorm Q := by
    simp [hilbertSchmidtNorm, map_neg]
  rw [hneg] at h
  simpa [Q, hilbertSchmidtNorm_orthoProj_sq] using
    pow_le_pow_left₀ (hilbertSchmidtNorm_nonneg _) h 2

end New

namespace New
open Matrix Complex Module InnerProductSpace EuclideanSpace Finset Fintype LinearMap
variable {X V : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The full synthesis operator, with one orthonormal copy of the source per label. -/
noncomputable def translateSynthesis (A : ι → X →ₗ[ℂ] V) (b : OrthonormalBasis κ ℂ X) :
    EuclideanSpace ℂ (ι × κ) →ₗ[ℂ] V :=
  (basisFun (ι × κ) ℂ).toBasis.constr ℂ fun p ↦ A p.1 (b p.2)

lemma translateSynthesis_apply_basis (A : ι → X →ₗ[ℂ] V) (b : OrthonormalBasis κ ℂ X)
    (p : ι × κ) : translateSynthesis A b (basisFun (ι × κ) ℂ p) = A p.1 (b p.2) :=
  (basisFun (ι × κ) ℂ).toBasis.constr_basis ℂ _ p

open scoped Classical in
theorem translateSynthesis_gram_error (A : ι → X →ₗ[ℂ] V) (b : OrthonormalBasis κ ℂ X) :
    hilbertSchmidtNorm ((translateSynthesis A b).adjoint ∘ₗ translateSynthesis A b - 1)^2 =
      ∑ k, ∑ j, hilbertSchmidtNorm ((A k).adjoint ∘ₗ A j - (if k=j then 1 else 0))^2 := by
  classical
  let B := basisFun (ι × κ) ℂ
  rw [hilbertSchmidtNorm_sq_eq_sum_entries B B]
  simp_rw [Fintype.sum_prod_type, hilbertSchmidtNorm_sq_eq_sum_entries b b]
  refine sum_congr rfl (fun k _ ↦ ?_)
  rw [sum_comm]
  refine sum_congr rfl (fun j _ ↦ sum_congr rfl (fun y _ ↦ sum_congr rfl (fun x _ ↦ ?_)))
  simp only [B, LinearMap.sub_apply, Module.End.one_apply, inner_sub_left, LinearMap.comp_apply,
    adjoint_inner_left, translateSynthesis_apply_basis]
  rw [orthonormal_iff_ite.mp (basisFun (ι × κ) ℂ).orthonormal]
  by_cases hk : k=j
  · subst j
    simp [orthonormal_iff_ite.mp b.orthonormal]
  · simp [hk, Ne.symm hk]

end New

namespace New
open LinearMap Module InnerProductSpace Finset Fintype
variable {G X V ι κ : Type} [Group G] [Fintype ι] [Fintype κ]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

open scoped Classical in
theorem finrank_ker_translates_of_column_energy (ρ : Representation ℂ G V)
    (hρ : ∀ (g : G) (x y : V), ⟪ρ g x, ρ g y⟫_ℂ = ⟪x,y⟫_ℂ)
    (P : X →ₗ[ℂ] V) (b : OrthonormalBasis κ ℂ X) (g : ι → G)
    (B : G → X →ₗ[ℂ] X) {e : ℝ}
    (hB : ∀ k j, B ((g k)⁻¹ * g j) = if k=j then 1 else 0)
    (hcol : ∀ j, ∑ k, hilbertSchmidtNorm (P.adjoint ∘ₗ ρ ((g k)⁻¹*g j) ∘ₗ P -
       B ((g k)⁻¹*g j))^2 ≤ e) :
    (finrank ℂ (translateSynthesis (fun a ↦ ρ (g a) ∘ₗ P) b).ker : ℝ) ≤ Fintype.card ι * e := by
  classical
  apply (finrank_ker_le_gram_error (translateSynthesis (fun a ↦ ρ (g a) ∘ₗ P) b)).trans
  rw [translateSynthesis_gram_error, sum_comm]
  have hA (k j : ι) : (ρ (g k) ∘ₗ P).adjoint ∘ₗ (ρ (g j) ∘ₗ P) =
      P.adjoint ∘ₗ ρ ((g k)⁻¹ * g j) ∘ₗ P := by
    simp only [adjoint_comp, adjoint_rep_of_unitary hρ, map_mul, End.mul_eq_comp, comp_assoc]
  calc _ = ∑ j : ι, ∑ k : ι, hilbertSchmidtNorm (P.adjoint ∘ₗ
         ρ ((g k)⁻¹ * g j) ∘ₗ P - B ((g k)⁻¹ * g j))^2 := by
           apply Finset.sum_congr rfl
           intro j _
           apply Finset.sum_congr rfl
           intro k _
           rw [hA k j,hB k j]
       _ ≤ _ := (sum_le_sum (fun j _ ↦ hcol j)).trans_eq (by simp)
end New

namespace New.Filling
open scoped Classical in
theorem besselTranslate_transversal {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}
    [S.IsAdmissible] [HasPrimitiveRoot5040 E] {ι : Type} (g : ι → S.ResidueGL)
    (hsep : ∀ a b, (g a)⁻¹ * g b ∈ S.reducedImage besselS → a=b) (k j : ι) :
    S.besselTranslate ((g k)⁻¹ * g j) = if k=j then 1 else 0 := by
  classical
  by_cases h : k=j
  · subst j; rw [inv_mul_cancel,if_pos rfl,besselTranslate_one]
  · rw [if_neg h,besselTranslate_eq_zero (fun hs ↦ h (hsep _ _ hs))]
end New.Filling

namespace New.Data
open Finset Fintype EuclideanSpace InnerProductSpace Module LinearMap

open scoped Classical in
/-- The kernel of the actual mixed, unprojected Poincaré synthesis has size at
most the summed squared defect of its arithmetic columns. -/
theorem finrank_ker_scaledPoincare_partialPairedFrame {P : Parameters} (D : Data P)
    {ι : Type} [Fintype ι] (g : ι → D.filling.ResidueGL) (i : Fin 2)
    (J : Finset (D.filling.chosenPlaces i))
    (hprice : (D.filling.b ^ (2 * Core.numInfPlaces D.E) /
      (D.filling.levelPrime i : ℝ) ^ (Core.numInfPlaces D.E + #J)) ^ D.shape.k *
      D.filling.mainSecondMoment ≤ (D.filling.b ^ 30)⁻¹ * D.filling.identitySecondMoment)
    (hmem : ∀ a, g a ∈ D.filling.partialPairedFrameFixer i J)
    (hsep : ∀ a b, (g a)⁻¹ * g b ∈ D.filling.reducedImage besselS → a=b) :
    (finrank ℂ (translateSynthesis (fun a ↦ D.levelRepresentation (g a) ∘ₗ D.scaledPoincare)
      (basisFun _ ℂ)).ker : ℝ) ≤ Fintype.card ι * ((4 / D.filling.b^30) * D.filling.sourceDim) :=
  finrank_ker_translates_of_column_energy D.levelRepresentation D.inner_levelRepresentation
    D.scaledPoincare (basisFun _ ℂ) g D.filling.besselTranslate
    (Filling.besselTranslate_transversal g hsep)
    (D.scaledPoincare_partialPairedFrame_energy g i J hprice hmem hsep)

end New.Data

namespace New.Filling
open Matrix Complex Module InnerProductSpace EuclideanSpace Finset Fintype
attribute [local instance low] Fintype.ofFinite
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰} [hS : S.IsAdmissible]


end New.Filling
