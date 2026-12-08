-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
/-
Adapted material and project-specific additions.
Upstream proof: Levent Alpöge. Readable edition: Copyright 2026 Anthropic, PBC.
Modifications and original contributions: Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
Source details and retained third-party credits: FILE_PROVENANCE_MANIFEST.tsv and ATTRIBUTION.md.
-/
import New.A31.FlagArithmetic
/-! The original regular-cell sieve in MainTerm/EnergyEstimate builds a product of
sixth-power errors before rounding to the fourth power. The constant calculation,
coset-to-link transfer and rational minor test below retain that upstream
mathematics with its original normalizations. Only the error propagation changes. -/
noncomputable section
open MeasureTheory Real Finset Matrix Filter Fintype RingHom Complex

namespace New.Filling
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}

lemma sixthProduct {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1/1000) :
    (1+t^6)*((1+t^9)*(1+t^9)*(1+t^6)+t^10) ≤ 1+(20000001/10000000:ℝ)*t^6 := by
  let a := t^6
  let v := t^9
  let w := t^10
  have ht : t ≤ 1 := by linarith
  have hpow (i : ℕ) (hi : 1 ≤ i) : t^i ≤ t := by
    simpa using pow_le_pow_of_le_one h0 ht hi
  have ha0 : 0 ≤ a := by positivity
  have hv0 : 0 ≤ v := by positivity
  have hw0 : 0 ≤ w := by positivity
  have hc : t^3 ≤ 1/1000000000 := by
    calc _ ≤ (1/1000:ℝ)^3 := pow_le_pow_left₀ h0 h1 _
         _ = _ := by norm_num
  have ha : a ≤ 1/1000000000 := (pow_le_pow_of_le_one h0 ht (by decide : 3 ≤ 6)).trans hc
  have hv : v ≤ a/1000000000 := by
    change t^9 ≤ t^6/1000000000
    rw [show t^9 = t^6*t^3 by ring]
    linarith only [mul_le_mul_of_nonneg_left hc (pow_nonneg h0 6)]
  have hw : w ≤ a/1000000000 := (pow_le_pow_of_le_one h0 ht (by decide : 9 ≤ 10)).trans hv
  have hvsq : (1+v)^2 ≤ 1+3*v := by
    nlinarith only [mul_le_mul_of_nonneg_right (show v ≤ 1 by linarith) hv0]
  have hasq : (1+a)^2 ≤ 1+(2000000001/1000000000:ℝ)*a := by
    nlinarith only [mul_le_mul_of_nonneg_right ha ha0]
  have hfour : (1+a)^2 ≤ 4 := by linarith
  change (1+a)*((1+v)*(1+v)*(1+a)+w) ≤ 1+(20000001/10000000:ℝ)*a
  calc _ = (1+a)^2*(1+v)^2+(1+a)*w := by ring
       _ ≤ (1+a)^2*(1+3*v)+(1+a)*w := by gcongr
       _ = (1+a)^2+(1+a)^2*(3*v)+(1+a)*w := by ring
       _ ≤ (1+(2000000001/1000000000:ℝ)*a)+4*(3*v)+2*w := add_le_add
             (add_le_add hasq (mul_le_mul_of_nonneg_right hfour (by positivity)))
             (mul_le_mul_of_nonneg_right (by linarith) hw0)
       _ ≤ _ := by linarith only [hv,hw,ha0]

lemma sieve_constant_sixth [S.IsAdmissible] {kPred numSieved : ℕ} (hk : 𝔰.k = kPred + 1)
    (h_numSieved : numSieved ≤ Core.numInfPlaces E) :
    (1 + S.b⁻¹ ^ 6) * S.scaledSiegelConst *
        ((∏ i ∈ Finset.range 𝔰.n, S.poissonConst i) *
          ((∏ v : NumberField.InfinitePlace E, (1 + S.b⁻¹ ^ 10) / (S.besselSystem v).deg) *
              ((1 + S.b⁻¹ ^ 6) / (S.b ^ (6 * 𝔰.k)) ^ numSieved) +
            S.b ^ (2403 * 𝔰.n ^ 9 * Core.numInfPlaces E) * S.decayConst)) ≤
      S.normalizingConst kPred ^ 2 *
        ((1 + (20000001/10000000:ℝ)*(S.b ^ 6)⁻¹) * (S.b ^ (6 * 𝔰.k))⁻¹ ^ numSieved * S.mainSecondMoment *
          S.unipotentCovolume ^ 2) := by
  have hb : 1 ≤ S.b := S.one_le_b
  have h_main : 0 ≤ S.mainSecondMoment := mainSecondMoment_nonneg
  have h_id : 0 ≤ S.identitySecondMoment := identitySecondMoment_nonneg
  have h_deg : 0 < S.besselDegree := S.besselDegree_pos
  have h_cell : 0 < 𝔰.openCellConst := 𝔰.openCellConst_pos
  rw [prod_poissonConst_eq hk]
  set f : ℕ := Core.numInfPlaces E
  set r : ℝ := S.normalizingConst kPred
  set w : ℝ := volÔ E ^ 𝔰.n * (card S.BesselCoord / S.frameScaleProd) ^ 2 / 𝔰.openCellConst ^ f
  set y : ℝ := (S.b ^ (6 * 𝔰.k))⁻¹ ^ numSieved * S.mainSecondMoment * S.unipotentCovolume ^ 2
  -- The masses: the constants make up the main second moment.
  have h_const : S.scaledSiegelConst * w ≤
      (1 + S.b⁻¹ ^ 9) * S.mainSecondMoment * S.besselDegree * S.unipotentCovolume ^ 2 := by
    have h_scale : 0 < S.frameScaleProd :=
      prod_pos fun v _ ↦ prod_pos fun a _ ↦ pow_pos (S.frameScaleSq_pos v a) _
    grw [IsAdmissible.scaledSiegelConst_le]
    refine le_of_eq ?_
    simp only [w, f]
    field_simp [volÔ_ne_zero (E := E)]
  have h_mass : S.scaledSiegelConst * w * ((∏ v, (1 + S.b⁻¹ ^ 10) / (S.besselSystem v).deg) *
      ((1 + S.b⁻¹ ^ 6) / (S.b ^ (6 * 𝔰.k)) ^ numSieved)) ≤
        (1 + S.b⁻¹ ^ 9) * (1 + S.b⁻¹ ^ 9) * (1 + S.b⁻¹ ^ 6) * y := by
    grw [prod_div_distrib, prod_const, card_univ, ← besselDegree, h_const,
      one_add_inv_pow_ten_pow_le]
    refine le_of_eq ?_
    simp only [y, inv_pow (S.b ^ (6 * 𝔰.k))]
    field_simp
  -- The errors: they are at most `b ^ (O(n⁹ f))` times `dim` times the identity second moment,
  -- which is at most `b ^ (-11 𝔰.k f)` times the main second moment.
  have h_error : S.scaledSiegelConst * w * (S.b ^ (2403 * 𝔰.n ^ 9 * f) * S.decayConst) ≤
      S.b⁻¹ ^ 10 * y := by
    have h_exp : 2403 * 𝔰.n ^ 9 * f + 𝔰.n ^ 9 * f + 2 * 𝔰.k * f + (10 + 6 * 𝔰.k * numSieved) ≤
        11 * (𝔰.k * f) := by
      have h_rank : 512000 * 𝔰.n ^ 9 ≤ 𝔰.k := S.pow_le_k.trans_eq' (by ring)
      linarith [Nat.mul_le_mul_right f h_rank, Nat.mul_le_mul_left 𝔰.k h_numSieved,
        show 0 < 𝔰.n ^ 9 * f from Nat.mul_pos (by positivity) Fintype.card_pos]
    calc
      _ = S.b ^ (2403 * 𝔰.n ^ 9 * f) * (S.scaledSiegelConst * w * S.decayConst) := by ring
      _ ≤ S.b ^ (2403 * 𝔰.n ^ 9 * f) * (S.b ^ (𝔰.n ^ 9 * f) *
          (S.b ^ (2 * 𝔰.k * f) * S.identitySecondMoment * S.unipotentCovolume ^ 2)) := by
        grw [scaledSiegelConst_mul_decayConst_le, IsAdmissible.card_besselCoord_le]
      _ = S.b ^ (2403 * 𝔰.n ^ 9 * f + 𝔰.n ^ 9 * f + 2 * 𝔰.k * f + (10 + 6 * 𝔰.k * numSieved)) *
          S.identitySecondMoment *
          (S.b⁻¹ ^ 10 * (S.b ^ (6 * 𝔰.k))⁻¹ ^ numSieved * S.unipotentCovolume ^ 2) := by
        simp only [pow_add, inv_pow, ← pow_mul]
        field_simp
      _ ≤ S.mainSecondMoment *
          (S.b⁻¹ ^ 10 * (S.b ^ (6 * 𝔰.k))⁻¹ ^ numSieved * S.unipotentCovolume ^ 2) := by
        grw [h_exp, IsAdmissible.mul_identitySecondMoment_le]
      _ = _ := by ring
  calc
    _ = r ^ 2 * ((1 + S.b⁻¹ ^ 6) *
        (S.scaledSiegelConst * w * ((∏ v, (1 + S.b⁻¹ ^ 10) / (S.besselSystem v).deg) *
          ((1 + S.b⁻¹ ^ 6) / (S.b ^ (6 * 𝔰.k)) ^ numSieved)) +
        S.scaledSiegelConst * w * (S.b ^ (2403 * 𝔰.n ^ 9 * f) * S.decayConst))) := by ring
    _ ≤ r ^ 2 * ((1 + S.b⁻¹ ^ 6) *
        ((1 + S.b⁻¹ ^ 9) * (1 + S.b⁻¹ ^ 9) * (1 + S.b⁻¹ ^ 6) + S.b⁻¹ ^ 10) * y) := by
      grw [h_mass, h_error]
      exact le_of_eq (by ring)
    _ ≤ r ^ 2 * ((1 + (20000001/10000000:ℝ)*S.b⁻¹ ^ 6) * y) := by
      grw [sixthProduct (by positivity)
        (by simpa using inv_anti₀ (by simp) S.thousand_le_b)]
    _ = _ := by ring


variable [WeilData E]
lemma sum_norm_sum_cosetAmplitude_sq_sixth [S.IsAdmissible] (Sg : Finset (S.chosenPlaces 0))
    (D : ∀ w : S.chosenPlaces 0, S.FrameVector w) {ι : Type} [Fintype ι] {c c' : ι → S.Classes}
    {σ : ι → S.G E} {n : ι → S.latticeStabilizer} {t : ι → Eˣ}
    (h_inj : (fun i : ι ↦ (c i, c' i, S.reduction (n i), σ i)).Injective)
    (hσ : ∀ i : ι, σ i ∈ Shape.Form.floorGroup 𝔰.ϱ)
    (h_tail : ∀ i : ι, S.frameProducts (σ i) 𝔰.top 𝔰.top = t i)
    (h_large : ∀ (i : ι) (v : NumberField.InfinitePlace E), S.N ^ 2 < ‖Φ v (t i).val‖ ^ 2)
    (hn_fix : ∀ i : ι, S.reduction (n i) ∈ S.fixer Sg D)
    {T₀ : Finset Eˣ} (ht : ∀ i : ι, t i ∈ T₀) {T : Finset (FinPlace E)} [T.StarStable]
    (hT₀ : ∀ x ∈ T₀, x.val ∈ ratIntegralOff T ∧ x⁻¹.val ∈ ratIntegralOff T)
    [hT_M : Fact (S.ideleM⁻¹.val ∈ integralOff T)]
    (hT_basis : S.latticeBasis ∈ intGL 𝔰.BesselIndex (integralOff T))
    (hT_N : (S.N : E)⁻¹ ∈ ratIntegralOff T)
    (h_off : ∀ i : ι, S.IsIntegralOff T (S.translateByClassReps (c i) (c' i) (σ i))) :
    ∑ i : ι, ‖∑ p : Fin 𝔰.ϱ → T₀, S.cosetAmplitude .cut (c i) (S.reduction (n i)) (c' i)
        (Floors.FloorGroups.weylElem 𝔰.ϱ (padTuple (fun a : Fin 𝔰.ϱ ↦ (p a).val) (t i)) *
          σ i)‖ ^ 2 ≤
      (1 + (20000001/10000000:ℝ)*(S.b ^ 6)⁻¹) * (S.b ^ (6 * 𝔰.k))⁻¹ ^ #Sg * S.mainSecondMoment *
        S.unipotentCovolume ^ 2 := by
  classical
  -- Siegel's step bounds the sum by the top densities, `sieve` bounds these, and
  -- `sieve_constant_sixth` evaluates the constant.
  obtain ⟨kPred, hk⟩ : ∃ kPred : ℕ, 𝔰.k = kPred + 1 := ⟨𝔰.k - 1, by grind [S.thousand_mul_le_k]⟩
  -- at `T`: a filling datum `G`, and a group `Y` that contains the components of the `n i` and
  -- whose normalised forms are a system for the sieve, with the density at the last entry as top
  -- form
  obtain ⟨P, G, hG⟩ := S.exists_isFillingData T
  obtain ⟨Y, hY_mem, hY_sys⟩ := hG.exists_intermediateGroup_sieveSystem Sg D
  -- the heads at the infinite place `v` and at `T`, and the weighted sum of the top densities
  let x (v : NumberField.InfinitePlace E) (p : Fin 𝔰.ϱ → T₀) (t : Eˣ) (a : ℕ) : ℂˣ :=
    unitOrOne (S.frameScaleSq v a * Φ v (padTuple (fun b ↦ (p b).val) t a).val)
  let y (p : Fin 𝔰.ϱ → T₀) (t : Eˣ) : ℕ → (LocProd T)ˣ :=
    Units.map (ratToPlaces T) ∘ padTuple (fun a ↦ (p a).val) t
  let topSum : ℝ := (∑ t' ∈ univ.image t, ∑ p : Fin 𝔰.ϱ → T₀, ∑ q : Fin 𝔰.ϱ → T₀,
    (∏ v, (S.besselSystem v).bandLimit 𝔰.n (x v p t') (x v q t')) *
      (G.lastEntryDensity (S.piNAt T) Y (y p t') (y q t') / Y.massRatio.toReal)).re
  have h_siegel : S.normalizingConst kPred ^ 2 * ∑ i : ι, ‖∑ p : Fin 𝔰.ϱ → T₀,
      S.cosetAmplitude .cut (c i) (S.reduction (n i)) (c' i)
        (Floors.FloorGroups.weylElem 𝔰.ϱ (padTuple (fun a ↦ (p a).val) (t i)) * σ i)‖ ^ 2 ≤
      (1 + S.b⁻¹ ^ 6) * S.scaledSiegelConst * topSum :=
    hG.mul_sum_norm_sum_cosetAmplitude_sq_le Y hk h_inj hσ h_tail h_large
      (fun i ↦ hY_mem (n i) (hn_fix i)) hT₀ hT_basis hT_N h_off
  have h_sieve : topSum ≤ (∏ i ∈ range 𝔰.n, S.poissonConst i) *
      ((∏ v, (1 + S.b⁻¹ ^ 10) / (S.besselSystem v).deg) *
          ((1 + S.b⁻¹ ^ 6) / (S.b ^ (6 * 𝔰.k)) ^ #Sg) +
        S.b ^ (2403 * 𝔰.n ^ 9 * Core.numInfPlaces E) * S.decayConst) := by
    have h_top_index : ¬𝔰.n ≤ 𝔰.ϱ := Nat.not_succ_le_self 𝔰.ϱ
    simpa only [ite_eq_right h_top_index] using
      S.sieve T hT₀ hT_M.out hY_sys (U := univ.image t) (image_subset_iff.2 fun i _ ↦ ht i)
  have h_coeff : 0 ≤ (1 + S.b⁻¹ ^ 6) * S.scaledSiegelConst := by
    unfold scaledSiegelConst siegelConst
    positivity
  have hSg : #Sg ≤ Core.numInfPlaces E := Sg.card_le_univ.trans_eq (S.card_chosenPlaces 0)
  refine le_of_mul_le_mul_left (h_siegel.trans ?_) (normalizingConst_sq_pos kPred)
  exact (mul_le_mul_of_nonneg_left h_sieve h_coeff).trans (sieve_constant_sixth hk hSg)

theorem linkSecondMoment_jointMinorWitness_sixth [S.IsAdmissible] (Sg : Finset (S.chosenPlaces 0))
    (D : ∀ w : S.chosenPlaces 0, S.FrameVector w) :
    linkSecondMoment {γ : S.G E | S.termDisc γ ≠ 0}
      {s : S.ResidueGL | s ∈ S.fixer Sg D ∧ S.JointMinorWitness s} ≤
      .ofReal ((1 + (20000001/10000000:ℝ)*(S.b ^ 6)⁻¹) * (S.b ^ (6 * 𝔰.k))⁻¹ ^ #Sg * S.mainSecondMoment *
        S.unipotentCovolume ^ 2) := by
  -- The left side is a sum of squared norms of blocks. It suffices to bound finite sums `F` of
  -- nonzero blocks; each is a finite sum of double coset sums over the tuples `p` of entries in
  -- `S.entrySet`. These entries are units off the set `T` of places, and the inverses of the level
  -- and of `N` are integral there.
  obtain ⟨T, _, hT₀, hT_M, hT_basis, hT_N⟩ := S.exists_places_integralOff S.entrySet
  simp_rw [linkSecondMoment, ← ENNReal.tsum_prod]
  refine (tsum_subtype_support _).ge.trans (ENNReal.summable.tsum_le_of_sum_le fun F ↦ ?_)
  -- a block `j` has two classes, a reduction and a link
  let block (j : F) : S.Classes × S.Classes × {s | s ∈ S.fixer Sg D ∧ S.JointMinorWitness s} ×
      Submodule E (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → E) := j.val.val
  let c (j : F) : S.Classes := (block j).fst
  let c' (j : F) : S.Classes := (block j).snd.fst
  let s (j : F) : S.ResidueGL := (block j).snd.snd.fst
  let Λ (j : F) : Submodule E (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → E) := (block j).snd.snd.snd
  let classSum (j : F) : EuclideanSpace ℂ (S.BesselCoord × S.BesselCoord) :=
    S.amplitudeSum .cut (S.termsOfLink (Λ j)) (c j) (s j) (c' j)
  have hs (j : F) : s j ∈ S.fixer Sg D ∧ S.JointMinorWitness (s j) := (block j).snd.snd.fst.prop
  have h_ne (j : F) : classSum j ≠ 0 := by simpa using show ‖classSum j‖ₑ ^ 2 ≠ 0 from j.val.prop
  have h_class (j : F) : ∃ (t : Eˣ) (σ : S.G E) (n : S.latticeStabilizer),
      S.NamesLink T (c j) (s j) (c' j) (Λ j) t σ n ∧
      classSum j = ∑ p : Fin 𝔰.ϱ → S.entrySet, S.cosetAmplitude .cut (c j) (s j) (c' j)
        (Floors.FloorGroups.weylElem 𝔰.ϱ (padTuple (fun a ↦ (p a).1) t) * σ) :=
    exists_amplitudeSum_eq_sum_cosetAmplitude hT₀ (h_ne j)
      fun _ ↦ (hs j).right.rational_minor
  choose t σ n h_names h_sum using h_class
  have h_red (j : F) : S.reduction (n j) = s j := (h_names j).reduction_eq
  -- distinct blocks give distinct tuples `(c j, c' j, S.reduction (n j), σ j)`: `S.reduction (n j)`
  -- is the reduction of `j` and `σ j` determines its link
  have h_inj : (fun j ↦ (c j, c' j, S.reduction (n j), σ j)).Injective := by
    intro i j h
    obtain ⟨hc, hc', h_s, h_eq⟩ : c i = c j ∧ c' i = c' j ∧ s i = s j ∧ σ i = σ j := by
      simpa [h_red] using h
    have hΛ : Λ i = Λ j := by rw [(h_names i).link_eq, (h_names j).link_eq, h_eq]
    exact Subtype.ext (Subtype.ext (Prod.ext hc (Prod.ext hc' (Prod.ext (Subtype.ext h_s) hΛ))))
  have h_bound : ∑ j : F, ‖classSum j‖ ^ 2 ≤
      (1 + (20000001/10000000:ℝ)*(S.b ^ 6)⁻¹) * (S.b ^ (6 * 𝔰.k))⁻¹ ^ #Sg * S.mainSecondMoment *
        S.unipotentCovolume ^ 2 := by
    simpa only [h_sum, ← h_red] using sum_norm_sum_cosetAmplitude_sq_sixth Sg D h_inj
      (fun j ↦ (h_names j).mem_floorGroup)
      (fun j ↦ (h_names j).frameProducts_top_top) (fun j ↦ (h_names j).sq_lt_norm_sq)
      (by simpa only [h_red] using fun j ↦ (hs j).left)
      (fun j ↦ (h_names j).mem_entrySet) hT₀ hT_basis hT_N fun j ↦ (h_names j).isIntegralOff
  refine le_of_eq_of_le ?_ (ENNReal.ofReal_le_ofReal h_bound)
  simp only [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ sq_nonneg ‖classSum j‖,
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  exact (F.sum_coe_sort _).symm

theorem regular_fixer_sixth [S.IsAdmissible] (J : Finset (S.chosenPlaces 0))
    (v : ∀ w : S.chosenPlaces 0, S.FrameVector w) :
    secondMoment (S.amplitudeSum .full Set.univ)
      {s : S.ResidueGL | s ∈ S.fixer J v ∧ S.JointMinorWitness s} ≤
      (1 + ((20000001/10000000:ℝ)*(S.b^6)⁻¹) + 4*(S.b^15)⁻¹) * ((S.b^(6*𝔰.k))⁻¹^#J*S.mainSecondMoment) := by
  let K := (S.b^(6*𝔰.k))⁻¹^#J*S.mainSecondMoment
  let Ω := {s : S.ResidueGL | s ∈ S.fixer J v ∧ S.JointMinorWitness s}
  have hb := S.one_le_b
  have hb0 := zero_lt_one.trans_le hb
  have hI : S.identitySecondMoment ≤ K := (le_mul_of_one_le_left identitySecondMoment_nonneg
    (one_le_pow₀ hb)).trans (pow_mul_identitySecondMoment_le_mul_mainSecondMoment J)
  have hK := identitySecondMoment_nonneg.trans hI
  have hav : S.AvoidsScalarCosets Ω := fun ζ hζ _ _ s hs h ↦
    (InScalarCoset.not_jointMinorWitness (S:=S) (ζ:=⟨ζ,hζ⟩) h) hs.2
  have h_off : ∀ s ∈ Ω, s ∉ S.reducedImage besselS := fun s hs h ↦
    (inScalarCoset_one h).not_jointMinorWitness hs.2
  have hx : 0 ≤ ((20000001/10000000:ℝ)*(S.b^6)⁻¹) := by positivity
  have hx1 : ((20000001/10000000:ℝ)*(S.b^6)⁻¹) ≤ 1 := by
    have h6 : 3 ≤ S.b^6 := (show (3:ℝ) ≤ S.b by linarith [S.thousand_le_b]).trans (le_self_pow₀ hb (by decide : 6 ≠ 0))
    rw [← div_eq_mul_inv,div_le_one (by positivity)]; linarith only [h6]
  have hy : 0 ≤ (S.b^15)⁻¹ := by positivity
  have hy1 : (S.b^15)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hb)
  have hsqrt : √(1+((20000001/10000000:ℝ)*(S.b^6)⁻¹)) ≤ 3/2 := by
    apply (Real.sqrt_le_iff).2
    exact ⟨by norm_num,by linarith⟩
  have hsq : (√(1+((20000001/10000000:ℝ)*(S.b^6)⁻¹))+(S.b^15)⁻¹)^2 ≤ 1+((20000001/10000000:ℝ)*(S.b^6)⁻¹)+4*(S.b^15)⁻¹ := by
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ 1+((20000001/10000000:ℝ)*(S.b^6)⁻¹)),
      mul_le_mul_of_nonneg_right hsqrt hy, mul_le_mul_of_nonneg_right hy1 hy]
  have hM : √(secondMoment (S.amplitudeSum .full (S.ratMiddle E).besselSᶜ) Ω) ≤
      (√(1+((20000001/10000000:ℝ)*(S.b^6)⁻¹))+(S.b^15)⁻¹)*√K := by
    calc _ ≤ √((1+((20000001/10000000:ℝ)*(S.b^6)⁻¹))*K)+(S.b^15)⁻¹*√S.identitySecondMoment := by
               apply sqrt_secondMoment_compl_besselS_le hav (mul_nonneg (by positivity) hK)
               dsimp only [K]
               rw [← mul_assoc]
               exact S.linkSecondMoment_jointMinorWitness_sixth J v
         _ ≤ _ := by
               rw [Real.sqrt_mul (by positivity), add_mul]
               grw [hI]
  change secondMoment _ Ω ≤ _*K
  rw [secondMoment_univ_eq_secondMoment_compl_besselS h_off]
  calc _ ≤ ((√(1+((20000001/10000000:ℝ)*(S.b^6)⁻¹))+(S.b^15)⁻¹)*√K)^2 := (Real.sqrt_le_iff.mp hM).2
       _ = (√(1+((20000001/10000000:ℝ)*(S.b^6)⁻¹))+(S.b^15)⁻¹)^2*K := by rw [mul_pow, Real.sq_sqrt hK]
       _ ≤ _ := mul_le_mul_of_nonneg_right hsq hK
end New.Filling
