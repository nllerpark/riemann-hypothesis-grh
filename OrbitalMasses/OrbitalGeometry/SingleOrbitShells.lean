-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
/-
Adapted material and project-specific additions.
Upstream proof: Levent Alpöge. Readable edition: Copyright 2026 Anthropic, PBC.
Modifications and original contributions: Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
Source details and retained third-party credits: FILE_PROVENANCE_MANIFEST.tsv and ATTRIBUTION.md.
-/
import OrbitalMasses.OrbitalGeometry.AuxiliaryFactors
import OrbitalMasses.OrbitalGeometry.SignedShell

noncomputable section
namespace OrbitalMasses.SingleOrbit
open New New.Filling New.Floors New.Floors.IntegralPlace
open New.Floors.IntegralPlace.IsLatticeData New.Floors.IntegralPlace.IsLargeLatticeData
open MeasureTheory NumberField Finset Fintype Valued SemilocalField PlaceData Size
open scoped Classical ENNReal
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1600000

section ElementaryBound

private theorem succ_le_two_pow_of_pos {t : ℕ} (ht : 1 ≤ t) : t + 1 ≤ 2 ^ t := by
  induction t with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => decide
    | succ m =>
      have hk : 1 ≤ m + 1 := by omega
      have h1 := ih hk
      have h2 : 2 ^ (m + 1 + 1) = 2 * 2 ^ (m + 1) := by ring
      omega

private theorem sq_succ_le_two_mul_pow_nine {t n : ℕ} (hn : 1 ≤ n) :
    (t + 1) ^ 2 ≤ 2 * (2 ^ t) ^ (9 * n) := by
  have hbase : (t + 1) ^ 2 ≤ 2 * (2 ^ t) ^ 2 := by
    cases t with
    | zero => decide
    | succ k =>
      have h1 : k + 1 + 1 ≤ 2 ^ (k + 1) := succ_le_two_pow_of_pos (by omega)
      have hsq : (k + 1 + 1) ^ 2 ≤ (2 ^ (k + 1)) ^ 2 := Nat.pow_le_pow_left h1 2
      omega
  have hexp : (2 ^ t) ^ 2 ≤ (2 ^ t) ^ (9 * n) :=
    Nat.pow_le_pow_right (Nat.one_le_pow t 2 (by decide)) (by omega)
  exact hbase.trans (Nat.mul_le_mul_left 2 hexp)

end ElementaryBound

section OrbitVolumeAndShells

/-- On a single CM star orbit `U = {w, star w}`, the non-units of `O_U` have
additive Haar volume at most `2 / w.q`. -/
theorem orbit_nonunits_volume {E : Type} [Field E] [CMType E] {w : FinPlace E}
    {U : Finset (FinPlace E)} [U.StarStable] [P₀ : IntegralPlace (LocProd U)]
    (hU : U = TrackA43.Auxiliary.orbitKey w) (hq4 : 4096 ≤ w.q) :
    2 ≤ ENNReal.ofReal ((w.q : ℝ) / 2) ∧
    volume (P₀.integers \ P₀.intUnits : Set (LocProd U)) ≤
      (ENNReal.ofReal ((w.q : ℝ) / 2))⁻¹ := by
  classical
  have hq_real : (4096 : ℝ) ≤ w.q := by exact_mod_cast hq4
  constructor
  · have h2 : (2 : ℝ) ≤ (w.q : ℝ) / 2 := by linarith
    simpa using ENNReal.ofReal_le_ofReal h2
  let c (u : U) : (LocProd U)ˣ :=
    MulEquiv.piUnits.symm (Pi.mulSingle u (uniformizer (u : FinPlace E)))
  have h_sub : (P₀.integers \ P₀.intUnits : Set (LocProd U)) ≤ᵐ[volume]
      ⋃ u : U, {x : LocProd U | (c u)⁻¹.val * x ∈ P₀.integers} := by
    filter_upwards [P₀.ae_isUnit]
    rintro _ ⟨y, rfl⟩ ⟨hy_int, hy_nonunit⟩
    obtain ⟨j, hj⟩ : ∃ j : U, v (y.val j) < 1 := by
      by_contra! h_one_le
      refine hy_nonunit ⟨hy_int, y, mem_O_locProd.2 fun j ↦ ?_, rfl⟩
      have h_inv : y⁻¹.val j = (y.val j)⁻¹ := by simp
      rw [h_inv, map_inv₀]
      exact inv_le_one_of_one_le₀ (h_one_le j)
    refine Set.mem_iUnion.2 ⟨j, mem_O_locProd.2 fun i ↦ ?_⟩
    obtain rfl | hij : i = j ∨ i ≠ j := eq_or_ne i j
    · have h_comp : ((c i)⁻¹.val * y.val) i = (uniformizer (i : FinPlace E)).val⁻¹ * y.val i := by
        simp [c]
      rw [h_comp]
      exact v_uniformizer_inv_mul_le_one_iff.2 hj
    · have h_comp : ((c j)⁻¹.val * y.val) i = y.val i := by simp [c, hij]
      rw [h_comp]
      exact mem_O_locProd.1 hy_int i
  have u_q (u : U) : (u : FinPlace E).q = w.q := by
    have hu : (u : FinPlace E) ∈ TrackA43.Auxiliary.orbitKey w := hU ▸ u.prop
    rcases (by simpa [TrackA43.Auxiliary.orbitKey] using hu : (u : FinPlace E) = w ∨ (u : FinPlace E) = star w) with h | h
    · rw [h]
    · rw [h, q_star]
  have h_vol (u : U) :
      volume {x : LocProd U | (c u)⁻¹.val * x ∈ P₀.integers} = ENNReal.ofReal ((w.q : ℝ)⁻¹) := by
    rw [volume_setOf_mul_mem, modulus_eq_inv_genIndex, genIndex_eq_inv_prod_norm,
      Fintype.prod_eq_single u]
    · simp [c, norm_locField_eq_q_zpow, u_q u]
    · intro i hi
      simp [c, hi]
  have h_card : (#U : ℝ) ≤ 2 := by
    have hc : #U ≤ 2 := by
      rw [hU, TrackA43.Auxiliary.orbitKey]
      exact (Finset.card_insert_le w {star w}).trans (by simp)
    exact_mod_cast hc
  calc volume (P₀.integers \ P₀.intUnits : Set (LocProd U))
    _ ≤ ∑ u : U, volume {x : LocProd U | (c u)⁻¹.val * x ∈ P₀.integers} :=
      (measure_mono_ae h_sub).trans (measure_iUnion_fintype_le _ _)
    _ = ∑ _ : U, ENNReal.ofReal ((w.q : ℝ)⁻¹) := sum_congr rfl fun u _ ↦ h_vol u
    _ = ENNReal.ofReal (#U * (w.q : ℝ)⁻¹) := by
      rw [sum_const, card_univ, card_coe, ← ENNReal.ofReal_nsmul, nsmul_eq_mul]
    _ ≤ ENNReal.ofReal (2 * (w.q : ℝ)⁻¹) := by gcongr
    _ = (ENNReal.ofReal ((w.q : ℝ) / 2))⁻¹ := by
      rw [← ENNReal.ofReal_inv_of_pos (by linarith)]
      congr 1
      field_simp

/-- Nonempty denominator-ideal shell of dyadic height `2 ^ t` on a single star orbit. -/
def orbitActiveShell {A : Type} [SemilocalField A] [StarRing A] [P : IntegralPlace A]
    {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} {𝔰 : Shape}
    {T : 𝔰.Form A} [IsHermitianUnit T.splitGram]
    (F : PlaceData ι T (m + 1)) (t : ℕ) : Set T.G :=
  ⋃ J ∈ {J : Ideal P.integers |
      (F.idealShell J).Nonempty ∧ J.cardQuot ≠ 0 ∧ Nat.clog 2 J.cardQuot = t},
    F.idealShell J

/-- Zeta-free ideal-count and shell certification on a single CM star orbit `U = {w, star w}`.
Replaces `idealZeta` / `zeta_le_and_le_card` by the injective local valuation-exponent tuple
into `U → Fin (t + 1)`, which has cardinality `(t + 1) ^ #U ≤ (t + 1) ^ 2`. -/
theorem isShell_orbitActiveShell {E : Type} [Field E] [CMType E] {w : FinPlace E}
    {U : Finset (FinPlace E)} [U.StarStable] [P₀ : IntegralPlace (LocProd U)]
    {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} {𝔰 : Shape}
    {T : 𝔰.Form (LocProd U)} [IsHermitianUnit T.splitGram]
    {F₀ : PlaceData ι T (m + 1)} (Z : F₀.IntermediateGroup) [h : IsLargeLatticeData F₀]
    (hU : U = TrackA43.Auxiliary.orbitKey w) (hq4 : 4096 ≤ w.q) (hn1 : 1 ≤ 𝔰.n)
    {j : ℕ} {p q : ℕ → (LocProd U)ˣ} {Γ : Gauge F₀} (hj : j ≤ 𝔰.ϱ)
    {α : (LocProd U)ˣ} {hα : α.val ∈ P₀.integers} {hα_star : star α.val = α.val}
    (hΓ : Γ = h.gauge α hα hα_star)
    (hp_head : Γ.IsHead j p) (hq_head : Γ.IsHead j q)
    (hg_size : j ≠ 0 → F₀.levelUnit⁻¹.val ∈ Γ.ofSize 1) (t : ℕ) :
    Γ.IsShell j p q Z.besselVector (orbitActiveShell F₀ t) (2 ^ t) := by
  classical
  have h_one_le : (1 : ℝ≥0∞) ≤ 2 ^ t := one_le_pow₀ one_le_two
  refine ⟨h_one_le, by finiteness, ?few_gauges, fun x hx σ hσ_lt hσ ↦ ?deep_vector⟩
  case few_gauges =>
    let Active := {J : Ideal P₀.integers //
      (F₀.idealShell J).Nonempty ∧ J.cardQuot ≠ 0 ∧ J.cardQuot ≤ 2 ^ t}
    have hex (J : Active) :=
      exists_generator_of_mem_idealShell (Classical.choose_spec J.prop.1)
    let gen (J : Active) : (LocProd U)ˣ := Classical.choose (hex J)
    have hc (J : Active) : (gen J).val ∈ P₀.integers := (Classical.choose_spec (hex J)).1
    have hcard (J : Active) : (J.val.cardQuot : ℝ≥0∞) = (P₀.modulus (gen J).val)⁻¹ :=
      (Classical.choose_spec (hex J)).2.1
    have himg (J : Active) :
        P₀.integers.subtype '' (J.val : Set P₀.integers) =
          {ε : LocProd U | (gen J)⁻¹.val * ε ∈ P₀.integers} :=
      (Classical.choose_spec (hex J)).2.2
    have hcu_mul (J : Active) (u : U) : (gen J)⁻¹.val u * (gen J).val u = 1 :=
      congr_fun (gen J).inv_mul u
    have hcu_ne (J : Active) (u : U) : (gen J).val u ≠ 0 :=
      right_ne_zero_of_mul_eq_one (hcu_mul J u)
    have hcu_inv (J : Active) (u : U) : (gen J)⁻¹.val u = ((gen J).val u)⁻¹ :=
      eq_inv_of_mul_eq_one_left (hcu_mul J u)
    let k (J : Active) (u : U) : ℕ := (-WithZero.log (v ((gen J).val u))).toNat
    have hlog_eq (J : Active) (u : U) :
        WithZero.log (v ((gen J).val u)) = -(k J u : ℤ) := by
      have hv_ne : v ((gen J).val u) ≠ 0 := by simp [hcu_ne J u]
      have hexp : WithZero.exp (WithZero.log (v ((gen J).val u))) = v ((gen J).val u) :=
        WithZero.exp_log hv_ne
      have hv_le : v ((gen J).val u) ≤ 1 := mem_O_locProd.1 (hc J) u
      have hlog_le : WithZero.log (v ((gen J).val u)) ≤ 0 :=
        WithZero.exp_le_exp.1 (by rwa [hexp, WithZero.exp_zero])
      have hk_int : (k J u : ℤ) = -WithZero.log (v ((gen J).val u)) :=
        Int.toNat_of_nonneg (neg_nonneg.2 hlog_le)
      omega
    have hv_eq (J : Active) (u : U) :
        v ((gen J).val u) = WithZero.exp (-(k J u : ℤ)) := by
      have hv_ne : v ((gen J).val u) ≠ 0 := by simp [hcu_ne J u]
      rw [← hlog_eq J u, WithZero.exp_log hv_ne]
    have hcard_nat (J : Active) : J.val.cardQuot = ∏ u : U, u.val.q ^ k J u := by
      have hnorm (u : U) : ‖(gen J).val u‖ = ((u.val.q : ℝ) ^ k J u)⁻¹ := by
        rw [norm_locField_eq_q_zpow (hcu_ne J u), hlog_eq J u, zpow_neg, zpow_natCast]
      have h1 : (J.val.cardQuot : ℝ≥0∞) = ((∏ u : U, u.val.q ^ k J u : ℕ) : ℝ≥0∞) := by
        rw [hcard J, modulus_eq_inv_genIndex, inv_inv, genIndex_eq_inv_prod_norm]
        simp_rw [hnorm, Finset.prod_inv_distrib, inv_inv]
        rw [← ENNReal.ofReal_natCast]
        congr 1
        push_cast
        rfl
      exact_mod_cast h1
    have u_q (u : U) : u.val.q = w.q := by
      have hu : (u : FinPlace E) ∈ TrackA43.Auxiliary.orbitKey w := hU ▸ u.prop
      rcases (by simpa [TrackA43.Auxiliary.orbitKey] using hu :
        (u : FinPlace E) = w ∨ (u : FinPlace E) = star w) with hw | hw
      · rw [hw]
      · rw [hw, q_star]
    have hk_lt (J : Active) (u : U) : k J u < t + 1 := by
      have hq2 : 2 ≤ u.val.q := by rw [u_q u]; omega
      have h2pow : 2 ^ k J u ≤ u.val.q ^ k J u := Nat.pow_le_pow_left hq2 (k J u)
      have hprod : u.val.q ^ k J u ≤ ∏ u' : U, u'.val.q ^ k J u' :=
        Finset.single_le_prod (fun u' _ ↦ Nat.one_le_pow (k J u') u'.val.q (by rw [u_q u']; omega))
          (Finset.mem_univ u)
      have hle_pow : 2 ^ k J u ≤ 2 ^ t :=
        (h2pow.trans hprod).trans (hcard_nat J ▸ J.prop.2.2)
      have hle : k J u ≤ t := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).1 hle_pow
      omega
    let φ (J : Active) : U → Fin (t + 1) := fun u ↦ ⟨k J u, hk_lt J u⟩
    have hφ_inj : Function.Injective φ := by
      intro J₁ J₂ hφ
      have hk_same (u : U) : k J₁ u = k J₂ u := Fin.ext_iff.1 (congr_fun hφ u)
      have hv_same (u : U) : v ((gen J₁).val u) = v ((gen J₂).val u) := by
        rw [hv_eq J₁ u, hv_eq J₂ u, hk_same u]
      have hset : {ε : LocProd U | (gen J₁)⁻¹.val * ε ∈ P₀.integers} =
          {ε : LocProd U | (gen J₂)⁻¹.val * ε ∈ P₀.integers} := by
        ext ε
        simp only [Set.mem_ofPred_eq, mem_O_locProd, Pi.mul_apply, hcu_inv, map_mul, map_inv₀, hv_same]
      have himg_eq : P₀.integers.subtype '' (J₁.val : Set P₀.integers) =
          P₀.integers.subtype '' (J₂.val : Set P₀.integers) :=
        (himg J₁).trans (hset.trans (himg J₂).symm)
      exact Subtype.ext (SetLike.coe_injective (P₀.integers.subtype_injective.image_injective himg_eq))
    let ftActive : Fintype Active := Fintype.ofInjective φ hφ_inj
    let S_act : Finset Active := @Finset.univ Active ftActive
    have hU_card : #U ≤ 2 := by
      rw [hU, TrackA43.Auxiliary.orbitKey]
      exact (Finset.card_insert_le w {star w}).trans (by simp)
    have hS_card_nat : S_act.card ≤ 2 * (2 ^ t) ^ (9 * 𝔰.n) := by
      have h1 : S_act.card ≤ Fintype.card (U → Fin (t + 1)) := by
        simpa [S_act] using @Fintype.card_le_of_injective Active (U → Fin (t + 1)) ftActive _ φ hφ_inj
      have h2 : Fintype.card (U → Fin (t + 1)) = (t + 1) ^ #U := by
        simp [Fintype.card_fin]
      have h3 : (t + 1) ^ #U ≤ (t + 1) ^ 2 := Nat.pow_le_pow_right (by omega) hU_card
      exact (h1.trans (h2 ▸ h3)).trans (sq_succ_le_two_mul_pow_nine hn1)
    have h_gauge (J : Active) :
        ∃ Γ' : Gauge F₀, F₀.idealShell J.val ⊆ Γ'.positionsOfSize ∧
          Γ'.loss ≤ Γ.loss * J.val.cardQuot ^ 2 :=
      exists_gauge_idealShell_subset Γ J.prop.2.1
    choose G hG_subset hG_scale using h_gauge
    refine ⟨S_act.image G, ?_, ?_, ?_⟩
    · calc (#(S_act.image G) : ℝ≥0∞)
          ≤ (S_act.card : ℝ≥0∞) := Nat.cast_le.2 card_image_le
        _ ≤ ((2 * (2 ^ t) ^ (9 * 𝔰.n) : ℕ) : ℝ≥0∞) := Nat.cast_le.2 hS_card_nat
        _ = 2 * (2 ^ t) ^ (9 * 𝔰.n) := by push_cast; rfl
    · intro x hx
      obtain ⟨J, ⟨hJ_nonempty, hJ_ne, rfl⟩, hxJ⟩ := Set.mem_iUnion₂.1 hx
      have h_le : J.cardQuot ≤ 2 ^ Nat.clog 2 J.cardQuot := Nat.le_pow_clog one_lt_two _
      let Ja : Active := ⟨J, hJ_nonempty, hJ_ne, h_le⟩
      have hJa_mem : Ja ∈ S_act := @Finset.mem_univ Active ftActive Ja
      exact Set.mem_biUnion (mem_image_of_mem G hJa_mem) (hG_subset Ja hxJ)
    · intro Γ' hΓ'
      obtain ⟨Ja, _, rfl⟩ := mem_image.1 hΓ'
      have h_le : (Ja.val.cardQuot : ℝ≥0∞) ≤ 2 ^ t := by exact_mod_cast Ja.prop.2.2
      grw [hG_scale Ja, h_le]
  case deep_vector =>
    obtain ⟨J, ⟨_, hJ, rfl⟩, hxJ⟩ := Set.mem_iUnion₂.1 hx
    have h_half : (2 : ℝ≥0∞) ^ Nat.clog 2 J.cardQuot ≤ 2 * J.cardQuot := by
      exact_mod_cast two_pow_clog_le_two_mul hJ
    have h_double : 2 * Γ.loss ^ (10 * 𝔰.n * (99 * 𝔰.n)) ≤ 2 * (σ ^ (400 * 𝔰.n ^ 2) * J.cardQuot) :=
      calc _ ≤ Γ.loss ^ (10 * 𝔰.n * (99 * 𝔰.n) + 1) := by grw [Γ.two_le_loss, pow_succ']
        _ ≤ Γ.loss ^ (1200 * 𝔰.n ^ 2) := pow_le_pow_right₀ Γ.one_le_loss (by lia)
        _ ≤ 2 * (σ ^ (400 * 𝔰.n ^ 2) * J.cardQuot) := by grw [hσ, h_half, mul_left_comm]
    have h_large : Γ.loss ^ (10 * 𝔰.n * (99 * 𝔰.n)) ≤ σ ^ (400 * 𝔰.n ^ 2) * J.cardQuot := by
      rwa [ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top] at h_double
    exact hasDeepVector_of_mem_idealShell Z hj hΓ hp_head hq_head hg_size hxJ hσ_lt h_large

/-- Single-orbit shell summation without `lintegral_shells_le`, `isShell_dyadicShell`, or `zeta_le_and_le_card`. -/
theorem lintegral_orbitShells_le {E : Type} [Field E] [CMType E] {w : FinPlace E}
    {U : Finset (FinPlace E)} [U.StarStable] [P₀ : IntegralPlace (LocProd U)]
    {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} {𝔰 : Shape}
    {T : 𝔰.Form (LocProd U)} [IsHermitianUnit T.splitGram]
    {F₀ : PlaceData ι T (m + 1)} (Z : F₀.IntermediateGroup) [h : IsLargeLatticeData F₀]
    (hU : U = TrackA43.Auxiliary.orbitKey w) (hq4 : 4096 ≤ w.q)
    (hm : m < 9 * 𝔰.n)
    {j : ℕ} (r : ℕ) {p q : ℕ → (LocProd U)ˣ} {Γ : Gauge F₀} (hj : j ≤ 𝔰.ϱ)
    (hr : r + 10 ^ 8 * 𝔰.n ^ 4 ≤ 𝔰.k)
    {α : (LocProd U)ˣ} {hα : α.val ∈ P₀.integers} {hα_star : star α.val = α.val}
    (hΓ : Γ = h.gauge α hα hα_star)
    (hp_head : Γ.IsHead j p) (hq_head : Γ.IsHead j q)
    (hg_size : j ≠ 0 → F₀.levelUnit⁻¹.val ∈ Γ.ofSize 1) {f : T.G → ℝ≥0∞} {e : ℝ≥0∞}
    (hf : ∀ {x : T.G}, f x ≤ F₀.formMajorant j p q Z.besselVector x)
    (he : e < 1 → ∀ x ∈ F₀.positions,
      f x ^ 2 ≤ (e ^ F₀.volumeExponent) ^ 2 * Γ.weightedSquareProduct j p q Z.besselVector x) :
    F₀.headDensity j p q * ∫⁻ x : T.G, f x ∂F₀.groupMeasure ≤
      min 1 e ^ r * Z.massRatio * Γ.loss ^ (10 ^ 9 * 𝔰.n ^ 4) := by
  have hn1 : 1 ≤ 𝔰.n := by omega
  have h_exp : 9 * 10 ^ 7 * 𝔰.n ^ 4 + r ≤ F₀.volumeExponent := by
    have h_card : 𝔰.k + 1 = Fintype.card ι + 2 * (m + 1) + 2 := F₀.card_eq
    have h_free : Fintype.card F₀.FreeIndex = Fintype.card ι - 2 * F₀.blockRank := Fintype.card_fin _
    have hn4 : 𝔰.n ≤ 𝔰.n ^ 4 := Nat.le_self_pow (by decide) 𝔰.n
    simp only [volumeExponent]
    lia
  have h_cover : f.support ⊆ ⋃ t : ℕ, orbitActiveShell F₀ t := by
    intro x hx
    obtain ⟨_, J, -, hJ_finite, -, -, h_den⟩ := exists_denominator_ideal (F := F₀) x
    have h_pos : x ∈ F₀.positions :=
      mem_positions_of_formMajorant_ne_zero Z (ne_bot_of_le_ne_bot hx hf)
    have hxJ : x ∈ F₀.idealShell J := ⟨h_pos, h_den⟩
    exact Set.mem_iUnion.2 ⟨Nat.clog 2 J.cardQuot,
      Set.mem_iUnion₂.2 ⟨J, ⟨⟨x, hxJ⟩, hJ_finite, rfl⟩, hxJ⟩⟩
  have h_mass : F₀.FloorMassLe j (2 ^ (99 * (𝔰.n * 13))) 1 := by
    simpa [SemilocalField.volume_O, mul_assoc] using
      h.gauge.floorMassLe_one ⟨j, by lia⟩
  have one_le_mass : (1 : ℝ≥0∞) ≤ 2 ^ (99 * (𝔰.n * 13)) := one_le_pow₀ one_le_two
  have h_gain (he_lt : e < 1) (x : T.G) (hx : x ∈ F₀.positions) : f x ^ 2 ≤
      (2 ^ (99 * (𝔰.n * 13)) * e ^ F₀.volumeExponent) ^ 2 *
        Γ.weightedSquareProduct j p q Z.besselVector x := by
    grw [he he_lt x hx, ← one_le_mass, one_mul]
  have h_unit : F₀.shellNormalization Z.besselVector ≤ Z.massRatio := by
    simpa [shellNormalization, data_normalised, mul_comm] using pairingNormSq_mul_le_massRatio Z
  calc F₀.headDensity j p q * ∫⁻ x : T.G, f x ∂F₀.groupMeasure
      ≤ 2 ^ (99 * (𝔰.n * 13)) * min 1 e ^ r * Γ.loss ^ (4 * 10 ^ 8 * 𝔰.n ^ 4) *
          F₀.shellNormalization Z.besselVector :=
        Γ.lintegral_le_of_shells
          (isShell_orbitActiveShell Z hU hq4 hn1 hj hΓ hp_head hq_head hg_size)
          h_cover (isCut_besselVector Z) hj hp_head hq_head h_mass one_le_mass (fun _ ↦ hf) h_gain h_exp
    _ ≤ min 1 e ^ r * Z.massRatio * Γ.loss ^ (99 * (𝔰.n * 13) + 4 * 10 ^ 8 * 𝔰.n ^ 4) := by
        grw [h_unit, Γ.two_le_loss]
        exact le_of_eq (by ring)
    _ ≤ min 1 e ^ r * Z.massRatio * Γ.loss ^ (10 ^ 9 * 𝔰.n ^ 4) := by
        gcongr
        · exact Γ.one_le_loss
        · lia

/-- Single-orbit congruence-complement integral bound without `setLIntegral_compl_congruenceSubgroup_le`. -/
theorem compl_congruenceSubgroup_le {E : Type} [Field E] [CMType E] {w : FinPlace E}
    {U : Finset (FinPlace E)} [U.StarStable] [P₀ : IntegralPlace (LocProd U)]
    {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} {𝔰 : Shape}
    {T : 𝔰.Form (LocProd U)} [IsHermitianUnit T.splitGram]
    {F₀ : PlaceData ι T (m + 1)} (Z : F₀.IntermediateGroup) [h : IsLargeLatticeData F₀]
    (hU : U = TrackA43.Auxiliary.orbitKey w) (hq4 : 4096 ≤ w.q)
    (hm : m < 9 * 𝔰.n)
    {Q : ℝ≥0∞} {t : ℕ} (hQ_two : 2 ≤ Q)
    (hQ : ∀ c : (LocProd U)ˣ, c.val ∈ P₀.integers → c⁻¹.val ∉ P₀.integers → P₀.modulus c.val ≤ Q⁻¹)
    (ht : t + 2 * 10 ^ 9 * 𝔰.n ^ 4 ≤ 𝔰.k) :
    ∫⁻ x : T.G in (F₀.congruenceSubgroup : Set T.G)ᶜ,
        F₀.formMajorant 0 1 1 Z.besselVector x ∂F₀.groupMeasure ≤
      Q⁻¹ ^ t * Z.massRatio := by
  let N : ℕ := 10 ^ 9 * 𝔰.n ^ 4
  let Γ : Gauge F₀ := h.gauge 1 (one_mem P₀.integers) (star_one (LocProd U))
  let f : T.G → ℝ≥0∞ :=
    (F₀.congruenceSubgroup : Set T.G)ᶜ.indicator (F₀.formMajorant 0 1 1 Z.besselVector)
  have h_head : Γ.IsHead 0 1 := by simp [Size.IsHead, Γ]
  have h_gain (_ : Q⁻¹ < 1) (x : T.G) (hx : x ∈ F₀.positions) :
      f x ^ 2 ≤ ((Q⁻¹) ^ F₀.volumeExponent) ^ 2 * Γ.weightedSquareProduct 0 1 1 Z.besselVector x := by
    by_cases hx_level : x ∈ F₀.congruenceSubgroup
    · simp [f, hx_level]
    · simpa [f, hx_level] using Γ.formMajorant_zero_sq_le_of_hasDeepVector (isCut_besselVector Z)
        hx (hasDeepVector_of_notMem_congruenceSubgroup Z hQ hx_level)
  have h_major {x : T.G} : f x ≤ F₀.formMajorant 0 1 1 Z.besselVector x :=
    Set.indicator_le_self _ _ x
  have h_shell_raw : ∫⁻ x : T.G, f x ∂F₀.groupMeasure ≤
      min 1 Q⁻¹ ^ (t + N) * Z.massRatio * 2 ^ N := by
    have hraw := lintegral_orbitShells_le Z hU hq4 hm (t + N) (Nat.zero_le 𝔰.ϱ) (by lia)
      (Γ := Γ) rfl h_head h_head (fun h_ne ↦ absurd rfl h_ne) h_major h_gain
    have hd : F₀.headDensity 0 1 1 = 1 := by simp [headDensity]
    have hloss : Γ.loss = 2 := by simp [Γ]
    rw [hd, one_mul, hloss] at hraw
    exact hraw
  have h_meas : MeasurableSet (F₀.congruenceSubgroup : Set T.G) := measurableSet_unitaryLevel
  rw [lintegral_indicator h_meas.compl] at h_shell_raw
  have h_two : Q⁻¹ * 2 ≤ 1 := by grw [hQ_two, ENNReal.inv_mul_le_one]
  calc ∫⁻ x : T.G in (F₀.congruenceSubgroup : Set T.G)ᶜ,
          F₀.formMajorant 0 1 1 Z.besselVector x ∂F₀.groupMeasure
      ≤ Q⁻¹ ^ (t + N) * Z.massRatio * 2 ^ N := by grw [h_shell_raw, min_le_right]
    _ = Q⁻¹ ^ t * Z.massRatio * (Q⁻¹ * 2) ^ N := by
      rw [pow_add, mul_pow, mul_right_comm (Q⁻¹ ^ t), mul_assoc]
    _ ≤ Q⁻¹ ^ t * Z.massRatio := by grw [h_two, one_pow, mul_one]

end OrbitVolumeAndShells

section GeneralFilling
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰) [WeilData E]

/-- Single unselected star-orbit bound on any admissible filling `S` with `S.b ^ 10 ≤ 2 ^ 𝔰.ϱ`,
proved without `setLIntegral_compl_congruenceSubgroup_le` or `lintegral_shells_le`. -/
theorem measured_orbit_general (hr_pow : S.b ^ 10 ≤ (2 : ℝ) ^ 𝔰.ϱ)
    (w : FinPlace E) {U : Finset (FinPlace E)} [hStar : U.StarStable] [P₀ : IntegralPlace (LocProd U)]
    {F₀ : PlaceData (Fin (𝔰.k - (6 * 𝔰.ϱ + 13))) (S.latticeMiddle (LocProd U)) (𝔰.ϱ + 1 + 2 * 𝔰.ϱ + 5)}
    (hU : U = TrackA43.Auxiliary.orbitKey w)
    (h_unsel : ∀ (i : Fin 2) (v : S.chosenPlaces i), v.val ∉ U)
    (hF₀ : S.IsFillingData U F₀) :
    let K := S.integralGroupAt U
    F₀.massIntegral K ≤
      (∫⁻ x in (K : Set _), TrackA43.Auxiliary.integrand F₀ K x ∂F₀.groupMeasure) *
        ENNReal.ofReal (1 + S.b⁻¹ ^ 101 * ((w.q.minFac : ℝ) ^ 2)⁻¹) := by
  intro K
  have away : ∀ u ∈ U, u ∉ S.chosenPlacesAndConj := by
    intro u hu hc
    obtain ⟨i, v, hv, hvu⟩ := mem_chosenPlacesAndConj.1 hc
    rcases hvu with rfl | rfl
    · exact h_unsel i ⟨u, hv⟩ hu
    · have hs : v ∈ U := by simpa using hStar.out (star v) hu
      exact h_unsel i ⟨v, hv⟩ hs
  have h_cong : F₀.congruenceSubgroup = K := TrackA44.Shell.away_level S hF₀ away
  have hq4 : 4096 ≤ w.q := TrackA42.Orbital.cm_residue_minimum w
  have hq_real : (4096 : ℝ) ≤ w.q := by exact_mod_cast hq4
  let Q : ℝ≥0∞ := ENNReal.ofReal ((w.q : ℝ) / 2)
  have hQ_vol := orbit_nonunits_volume (P₀ := P₀) hU hq4
  let Z : F₀.IntermediateGroup := ⟨K, unitaryLevel_le_unitaryLevel_one, le_rfl⟩
  have h_compact : (∫⁻ x in (K : Set _), TrackA43.Auxiliary.integrand F₀ K x ∂F₀.groupMeasure) =
      F₀.groupMeasure K ^ 2 * F₀.groupMeasure F₀.congruenceSubgroup := by
    have hsq := hF₀.setLIntegral_congruenceSubgroup_integral_sq Z
    simpa only [TrackA43.Auxiliary.integrand, h_cong, Z] using hsq
  have h_ker : F₀.IsPairingKernel 0 (frameCorrelation Z.besselVector 1) 1 :=
    hF₀.gauge.isPairingKernel_frameCorrelation_one (hF₀.isCut_besselVector Z) 0
  have h_meas : MeasurableSet (F₀.congruenceSubgroup : Set (S.latticeMiddle (LocProd U)).G) :=
    measurableSet_unitaryLevel
  have h_integrand (x : (S.latticeMiddle (LocProd U)).G) :
      TrackA43.Auxiliary.integrand F₀ K x ≤
        F₀.formMajorant 0 1 1 Z.besselVector x * F₀.unipotentMass ^ 2 := by
    rw [formMajorant_zero_eq]
    change ‖∫ y in (Z.val : Set _), extendedBesselChar F₀.levelUnit (y * x * y⁻¹) ∂F₀.groupMeasure‖ₑ ^ 2 ≤ _
    grw [(hF₀.enorm_integral_extendedBesselChar_eq_enorm_mul Z).le, h_ker.enorm_partialCorrelation_le,
      mul_pow]
  have h_cancel : Z.massRatio * F₀.unipotentMass ^ 2 =
      F₀.groupMeasure K * F₀.groupMeasure F₀.congruenceSubgroup := by
    change Z.massRatio * F₀.unipotentMass ^ 2 = F₀.groupMeasure Z.val * F₀.groupMeasure F₀.congruenceSubgroup
    rw [IntermediateGroup.massRatio, ENNReal.div_mul_cancel (by simp) (by simp)]
  obtain ⟨pow_four_le, half_pow_le, pow_seven_le⟩ := S.pow_chain
  let t : ℕ := 𝔰.n + (11 * 𝔰.ϱ + 2)
  have ht : t + 2 * 10 ^ 9 * 𝔰.n ^ 4 ≤ 𝔰.k := by
    have hn4 : 𝔰.n ≤ 𝔰.n ^ 4 := Nat.le_self_pow (by decide) 𝔰.n
    have h_t_le : t ≤ 14 * 𝔰.n ^ 4 := by
      have ht1 : t ≤ 14 * 𝔰.n := by dsimp [t]; unfold Shape.n; omega
      exact ht1.trans (Nat.mul_le_mul_left 14 hn4)
    have h_step1 : t + 2 * 10 ^ 9 * 𝔰.n ^ 4 ≤ 10 ^ 10 * 𝔰.n ^ 4 := by omega
    have h_n6_le_n7 : 𝔰.n ^ 6 ≤ 3 * 𝔰.n ^ 6 + 12 := by omega
    exact h_step1.trans (pow_four_le.trans (h_n6_le_n7.trans (half_pow_le.trans pow_seven_le)))
  have h_mod (c : (LocProd U)ˣ) (hc : c.val ∈ P₀.integers) (hci : c⁻¹.val ∉ P₀.integers) :
      P₀.modulus c ≤ Q⁻¹ :=
    (IsLargeLatticeData.modulus_le_volume_nonunits c hc hci).trans hQ_vol.2
  have h_compl : (∫⁻ x in (F₀.congruenceSubgroup : Set _)ᶜ, TrackA43.Auxiliary.integrand F₀ K x ∂F₀.groupMeasure) ≤
      Q⁻¹ ^ t * (F₀.groupMeasure K * F₀.groupMeasure F₀.congruenceSubgroup) := by
    calc _ ≤ (∫⁻ x in (F₀.congruenceSubgroup : Set _)ᶜ, F₀.formMajorant 0 1 1 Z.besselVector x ∂F₀.groupMeasure) *
              F₀.unipotentMass ^ 2 := by
           grw [setLIntegral_mono' h_meas.compl fun x _ ↦ h_integrand x]
           rw [lintegral_mul_const' _ _ (by simp)]
         _ ≤ Q⁻¹ ^ t * (Z.massRatio * F₀.unipotentMass ^ 2) := by
           grw [compl_congruenceSubgroup_le Z hU hq4 (by unfold Shape.n; omega) hQ_vol.1 h_mod ht, mul_assoc]
         _ = _ := by rw [h_cancel]
  have hK_low : (2 : ℝ≥0∞)⁻¹ ^ 𝔰.n ≤ F₀.groupMeasure K := hF₀.inv_two_pow_le_groupMeasure hQ_vol
  have hb1000 : 1000 ≤ S.b := S.thousand_le_b
  have hb0 : 0 < S.b := by linarith
  let δ : ℝ := S.b⁻¹ ^ 101 * ((w.q.minFac : ℝ) ^ 2)⁻¹
  have hδ_nonneg : 0 ≤ δ := by dsimp [δ]; positivity
  have h_tail_real : ((w.q : ℝ) / 2)⁻¹ ^ (11 * 𝔰.ϱ + 2) ≤ δ := by
    have hq_min : (w.q.minFac : ℝ) ≤ w.q := by exact_mod_cast Nat.minFac_le w.q_pos
    have hmf_pos : 0 < (w.q.minFac : ℝ) := by exact_mod_cast w.q.minFac_pos
    have h_half : ((w.q : ℝ) / 2)⁻¹ ≤ (2 : ℝ)⁻¹ := by
      rw [inv_le_inv₀ (by linarith) (by norm_num)]; linarith
    have h11 : ((w.q : ℝ) / 2)⁻¹ ^ (11 * 𝔰.ϱ) ≤ (1 / 4 : ℝ) * S.b⁻¹ ^ 101 := by
      have h2_pow : (4 : ℝ) * S.b ^ 101 ≤ (2 : ℝ) ^ (11 * 𝔰.ϱ) := by
        have hb9 : (4 : ℝ) ≤ S.b ^ 9 := by
          calc (4 : ℝ) ≤ 1000 := by norm_num
               _ ≤ S.b := hb1000
               _ = S.b ^ 1 := (pow_one S.b).symm
               _ ≤ S.b ^ 9 := pow_le_pow_right₀ (by linarith) (by decide)
        calc (4 : ℝ) * S.b ^ 101 ≤ S.b ^ 9 * S.b ^ 101 := by gcongr
             _ = (S.b ^ 10) ^ 11 := by ring
             _ ≤ ((2 : ℝ) ^ 𝔰.ϱ) ^ 11 := by gcongr
             _ = (2 : ℝ) ^ (11 * 𝔰.ϱ) := by rw [← pow_mul, mul_comm]
      calc ((w.q : ℝ) / 2)⁻¹ ^ (11 * 𝔰.ϱ) ≤ (2 : ℝ)⁻¹ ^ (11 * 𝔰.ϱ) :=
             pow_le_pow_left₀ (by positivity) h_half _
           _ = ((2 : ℝ) ^ (11 * 𝔰.ϱ))⁻¹ := inv_pow 2 _
           _ ≤ ((4 : ℝ) * S.b ^ 101)⁻¹ := inv_anti₀ (by positivity) h2_pow
           _ = (1 / 4 : ℝ) * S.b⁻¹ ^ 101 := by rw [_root_.mul_inv_rev, inv_pow]; ring
    have h_sq : ((w.q : ℝ) / 2)⁻¹ ^ 2 ≤ 4 * ((w.q.minFac : ℝ) ^ 2)⁻¹ := by
      have h_eq : ((w.q : ℝ) / 2)⁻¹ ^ 2 = 4 * ((w.q : ℝ) ^ 2)⁻¹ := by field_simp; ring
      rw [h_eq]; gcongr
    rw [pow_add]
    calc ((w.q : ℝ) / 2)⁻¹ ^ (11 * 𝔰.ϱ) * ((w.q : ℝ) / 2)⁻¹ ^ 2
        ≤ ((1 / 4 : ℝ) * S.b⁻¹ ^ 101) * (4 * ((w.q.minFac : ℝ) ^ 2)⁻¹) :=
          mul_le_mul h11 h_sq (by positivity) (by positivity)
      _ = δ := by dsimp [δ]; ring
  have hQ_inv_two : Q⁻¹ ≤ (2 : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.inv_le_inv]; exact hQ_vol.1
  have hQ_tail : Q⁻¹ ^ t ≤ F₀.groupMeasure K * ENNReal.ofReal δ := by
    have hQ_eq : Q⁻¹ ^ (11 * 𝔰.ϱ + 2) = ENNReal.ofReal (((w.q : ℝ) / 2)⁻¹ ^ (11 * 𝔰.ϱ + 2)) := by
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by linarith)]
    change Q⁻¹ ^ (𝔰.n + (11 * 𝔰.ϱ + 2)) ≤ _
    rw [pow_add]
    calc Q⁻¹ ^ 𝔰.n * Q⁻¹ ^ (11 * 𝔰.ϱ + 2)
        ≤ (2 : ℝ≥0∞)⁻¹ ^ 𝔰.n * ENNReal.ofReal δ := by
          rw [hQ_eq]
          have hp1 : Q⁻¹ ^ 𝔰.n ≤ (2 : ℝ≥0∞)⁻¹ ^ 𝔰.n := pow_le_pow_left' hQ_inv_two 𝔰.n
          have hp2 : ENNReal.ofReal (((w.q : ℝ) / 2)⁻¹ ^ (11 * 𝔰.ϱ + 2)) ≤ ENNReal.ofReal δ :=
            ENNReal.ofReal_le_ofReal h_tail_real
          gcongr
      _ ≤ F₀.groupMeasure K * ENNReal.ofReal δ := by gcongr
  calc F₀.massIntegral K
      = (∫⁻ x in (F₀.congruenceSubgroup : Set _), TrackA43.Auxiliary.integrand F₀ K x ∂F₀.groupMeasure) +
          (∫⁻ x in (F₀.congruenceSubgroup : Set _)ᶜ, TrackA43.Auxiliary.integrand F₀ K x ∂F₀.groupMeasure) :=
        (lintegral_add_compl _ h_meas).symm
    _ ≤ F₀.groupMeasure K ^ 2 * F₀.groupMeasure F₀.congruenceSubgroup +
          (F₀.groupMeasure K * ENNReal.ofReal δ) *
            (F₀.groupMeasure K * F₀.groupMeasure F₀.congruenceSubgroup) := by
        have h1 : (∫⁻ x in (F₀.congruenceSubgroup : Set _), TrackA43.Auxiliary.integrand F₀ K x ∂F₀.groupMeasure) =
            F₀.groupMeasure K ^ 2 * F₀.groupMeasure F₀.congruenceSubgroup := by
          nth_rw 1 [h_cong]; exact h_compact
        have h2 : (∫⁻ x in (F₀.congruenceSubgroup : Set _)ᶜ, TrackA43.Auxiliary.integrand F₀ K x ∂F₀.groupMeasure) ≤
            (F₀.groupMeasure K * ENNReal.ofReal δ) *
              (F₀.groupMeasure K * F₀.groupMeasure F₀.congruenceSubgroup) := by
          refine h_compl.trans ?_
          gcongr
        rw [h1]
        gcongr
    _ = (F₀.groupMeasure K ^ 2 * F₀.groupMeasure F₀.congruenceSubgroup) *
          (1 + ENNReal.ofReal δ) := by ring
    _ = (∫⁻ x in (K : Set _), TrackA43.Auxiliary.integrand F₀ K x ∂F₀.groupMeasure) *
          ENNReal.ofReal (1 + δ) := by
        rw [h_compact, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hδ_nonneg]

end GeneralFilling

/-- Auxiliary orbit scalar: `1 + b⁻¹ ^ 101 * (minFac q)⁻²`. -/
def auxPrice {P : Parameters} (D : Data P) (w : FinPlace D.E) : ℝ :=
  1 + D.b⁻¹ ^ 101 * ((w.q.minFac : ℝ) ^ 2)⁻¹

theorem auxPrice_ge_one {P : Parameters} (D : Data P) (w : FinPlace D.E) :
    1 ≤ auxPrice D w := by
  unfold auxPrice
  have hb1 : 1 ≤ D.b := D.le_of_hasLogBound
  have hb : 0 ≤ D.b := by linarith
  exact le_add_of_nonneg_right (by positivity)

theorem auxPrice_log_prod {P : Parameters} (D : Data P) (s : Finset (FinPlace D.E))
    (c : FinPlace D.E → ℝ) (h : ∀ w ∈ s, 1 ≤ c w ∧ c w ≤ auxPrice D w) :
    Real.log (∏ w ∈ s, c w) ≤ 1 / (1000 * D.b ^ 100) := by
  have hf : (D.f : ℝ) * 1000 ≤ D.b := D.le_of_hasLogBound
  have hb1 : 1 ≤ D.b := D.le_of_hasLogBound
  have hb : 0 < D.b := by linarith
  have hr : (Module.finrank ℚ D.E : ℝ) / 2 = (D.f : ℝ) := by
    rw [finrank_eq_two_mul_card_infinitePlace D.E]
    change (↑(2 * D.f) : ℝ) / 2 = D.f
    push_cast; ring
  rw [Real.log_prod (fun w hw ↦ ne_of_gt (lt_of_lt_of_le zero_lt_one (h w hw).1))]
  calc _ ≤ ∑ w ∈ s, D.b⁻¹ ^ 101 * ((w.q.minFac : ℝ) ^ 2)⁻¹ := by
         apply sum_le_sum; intro w hw
         have hsub : auxPrice D w - 1 = D.b⁻¹ ^ 101 * ((w.q.minFac : ℝ) ^ 2)⁻¹ := by
           unfold auxPrice; ring
         exact (Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one (h w hw).1)).trans
           ((sub_le_sub_right (h w hw).2 1).trans hsub.le)
       _ = D.b⁻¹ ^ 101 * ∑ w ∈ s, ((w.q.minFac : ℝ) ^ 2)⁻¹ := (mul_sum ..).symm
       _ ≤ D.b⁻¹ ^ 101 * ((Module.finrank ℚ D.E : ℝ) / 2) :=
         mul_le_mul_of_nonneg_left (New.a32_sum_inv_minFac_sq_le_half_degree s) (by positivity)
       _ ≤ _ := by
         rw [hr, inv_pow, inv_mul_eq_div]
         apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
         simpa only [one_mul, pow_succ D.b 100] using
           (show (D.f : ℝ) * (1000 * D.b ^ 100) ≤ D.b ^ 101 by
             calc _ = (D.f * 1000) * D.b ^ 100 := by ring
                  _ ≤ D.b * D.b ^ 100 := by gcongr
                  _ = _ := by ring)

theorem measured_aux {P : Parameters} (D : Data P) [D.filling.IsAdmissible]
    (w : FinPlace D.E) {U : Finset (FinPlace D.E)} (hU : U = TrackA43.Auxiliary.orbitKey w)
    (h_unsel : ∀ (i : Fin 2) (v : D.filling.chosenPlaces i), v.val ∉ U) :
    TrackA43.Factors.Measured D.filling U (auxPrice D w) := by
  intro _ _ F₀ hF₀
  have hr_pow : D.filling.b ^ 10 ≤ (2 : ℝ) ^ D.ϱ := by
    have h : Real.exp (10 * D.logB) ≤ (2 : ℝ) ^ D.ϱ := D.hasLogLower_iff.1 inferInstance
    change (Real.exp D.logB) ^ 10 ≤ _
    rwa [← Real.exp_nat_mul]
  exact measured_orbit_general D.filling hr_pow w hU h_unsel hF₀

/-- Local supply for every admissible datum without any external orbital premise. -/
theorem local_supply {P : Parameters} (D : Data P) [D.filling.IsAdmissible] :
    TrackA43.Auxiliary.LocalSupply D.filling := by
  classical
  intro T _ _
  let I := T.image TrackA43.Auxiliary.orbitKey
  have ex (j : I) : ∃ w ∈ T, TrackA43.Auxiliary.orbitKey w = j.val := mem_image.mp j.prop
  let rep (j : I) := (ex j).choose
  have key (j : I) : TrackA43.Auxiliary.orbitKey (rep j) = j.val := (ex j).choose_spec.2
  have inj : Function.Injective rep := by
    intro i j hij
    exact Subtype.ext ((key i).symm.trans ((congrArg TrackA43.Auxiliary.orbitKey hij).trans (key j)))
  let sel (U : Finset (FinPlace D.E)) := ∃ (i : Fin 2) (w : D.filling.chosenPlaces i), w.val ∈ U
  let c (U : Finset (FinPlace D.E)) := if h : U ∈ I then if sel U then 1 else auxPrice D (rep ⟨U, h⟩) else 1
  have cle (j : I) : 1 ≤ c j.val ∧ c j.val ≤ auxPrice D (rep j) := by
    simp only [c, dite_eq_left j.prop]; split
    · exact ⟨le_rfl, auxPrice_ge_one D (rep j)⟩
    · exact ⟨auxPrice_ge_one D (rep j), le_rfl⟩
  refine ⟨c, fun U h ↦ (cle ⟨U, h⟩).1, fun U h hs ↦ by simp [c, show sel U from hs], ?_, ?_⟩
  · let s := Finset.univ.image rep
    have prod_eq : ∏ w ∈ s, c (TrackA43.Auxiliary.orbitKey w) = ∏ U ∈ I, c U := by
      change ∏ w ∈ Finset.univ.image rep, c (TrackA43.Auxiliary.orbitKey w) = _
      rw [Finset.prod_image (fun _ _ _ _ he ↦ inj he)]
      simpa only [key] using (Finset.prod_coe_sort I c)
    have hb : 1 ≤ D.b := D.le_of_hasLogBound
    have bp : 0 < D.b := by linarith
    have tiny := auxPrice_log_prod D s (fun w ↦ c (TrackA43.Auxiliary.orbitKey w)) (by
      intro w hw
      obtain ⟨j, _, rfl⟩ := mem_image.mp hw
      simpa only [key] using cle j)
    rw [prod_eq] at tiny
    apply tiny.trans
    change 1 / (1000 * D.b ^ 100) ≤ 3 / 1000 * D.b⁻¹ ^ 11 + 1 / 400 * D.b⁻¹ ^ 23
    have pow : D.b ^ 11 ≤ D.b ^ 100 := pow_le_pow_right₀ hb (by decide)
    rw [inv_pow, inv_pow]
    calc _ ≤ 1 / (1000 * D.b ^ 11) := by gcongr
         _ ≤ _ := by
           rw [one_div, _root_.mul_inv_rev]
           nlinarith [inv_pos.mpr (pow_pos bp 11), inv_pos.mpr (pow_pos bp 23)]
  · intro U _ _ F₀ hU hsel data
    obtain ⟨v, hv, hv'⟩ := hU
    have hi : U ∈ I := mem_image.mpr ⟨v, hv, hv'.symm⟩
    have ns : ¬ sel U := fun ⟨i, v, hv⟩ ↦ hsel i v hv
    simpa only [c, dite_eq_left hi, ite_eq_right ns] using
      (measured_aux D (rep ⟨U, hi⟩) (key ⟨U, hi⟩).symm hsel) data


end OrbitalMasses.SingleOrbit
