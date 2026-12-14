/-
Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
-/
import New.Congruences.FontaineLaffaille.CyclicCyclicExt

/-!
# Leading norms in `A_cris / p` and the tame same-character obstruction

For a kernel of period `d₂ > 1` the components of a period system are eigenvectors for a tame
character of level `d₂`. This file proves the obstruction that such a component meets along one
diagonal of the product of the two cycles, as a statement about elements of `A_cris / p`.

* `tiltNorm` is the norm of the untilt, the multiplicative valuation of the tilt, with the
  basic calculus needed here.
* `not_exists_same_character_norm_ratio_of_smul_sub_le_finite` is the Ax obstruction for two
  elements of `ℂ_p` with one common eigen-scalar, in a form that only constrains the ratio of
  their norms.
* `exists_unit_constantCoeff_divFrob_congr` reads the divided Frobenius of `A_cris / p` in the
  tilt: `u ^ r * B₀ ^ p ≡ W₀` modulo `ξ₀ ^ p`.
* `AcrisMod.LeadingNormEq r s η t` says that `η` and `t` have presentations in weights `r` and
  `s` whose leading coefficients have the same norm. It holds at the tail of a defect edge with
  a bad head (`AcrisMod.leadingNormEq_of_divFrob_defect`), propagates backwards through nodes
  of equal weights (`AcrisMod.leadingNormEq_of_divFrob_of_leadingNormEq`) and is contradictory
  at a node of unequal weights at most `p - 3` when `η` and `t` carry one common character
  (`AcrisMod.false_of_leadingNormEq_of_same_character`).
* `AcrisMod.false_of_divFrob_chain_of_same_character` combines the three steps along a chain.
* `TcrisHom.cyclic_apply_single_not_mem_fil_succ` shows that the periods of a cyclic kernel
  satisfy the nondegeneracy hypothesis of the chain obstruction.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

namespace New.Congruences.FontaineLaffaille

open New New.Period New.Variety Ideal Submodule Module Nat Polynomial

variable {p : ℕ} [hp : ThePrime p]

/-! ### The norm of the tilt -/

/-- The norm of the untilt of an element of the tilt. It is the multiplicative valuation of
`O_C^♭`. -/
def tiltNorm (x : OFlat (p := p)) : ℝ := ‖((x.untilt : OC (p := p)) : ℂ_[p])‖

lemma tiltNorm_nonneg (x : OFlat (p := p)) : 0 ≤ tiltNorm x := norm_nonneg _

lemma tiltNorm_le_one (x : OFlat (p := p)) : tiltNorm x ≤ 1 := mem_valRingCp.mp x.untilt.2

lemma tiltNorm_mul (x y : OFlat (p := p)) : tiltNorm (x * y) = tiltNorm x * tiltNorm y := by
  have : Fact p.Prime := ⟨hp.out⟩
  unfold tiltNorm
  rw [map_mul]
  have hcast : (((x.untilt * y.untilt : OC (p := p)) : ℂ_[p])) =
      ((x.untilt : OC (p := p)) : ℂ_[p]) * ((y.untilt : OC (p := p)) : ℂ_[p]) := by
    push_cast; rfl
  rw [hcast, norm_mul]

lemma tiltNorm_of_isUnit {x : OFlat (p := p)} (hx : IsUnit x) : tiltNorm x = 1 :=
  norm_untilt_eq_one_of_isUnit hx

lemma tiltNorm_one : tiltNorm (1 : OFlat (p := p)) = 1 := tiltNorm_of_isUnit isUnit_one

lemma tiltNorm_pow (x : OFlat (p := p)) (n : ℕ) : tiltNorm (x ^ n) = tiltNorm x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, tiltNorm_one]
  | succ n ih => rw [pow_succ, pow_succ, tiltNorm_mul, ih]

lemma tiltNorm_xi :
    tiltNorm (WittVector.constantCoeff (xi (p := p))) = ‖(p : ℂ_[p])‖ :=
  norm_untilt_constantCoeff_xi

/-- Divisibility in the tilt is the order of norms. -/
lemma tiltNorm_le_iff_dvd {x y : OFlat (p := p)} : tiltNorm y ≤ tiltNorm x ↔ x ∣ y := by
  have : Fact p.Prime := ⟨hp.out⟩
  exact (valRingCp.dvd_iff_norm_le _ _).symm.trans untilt_dvd_iff

lemma tiltNorm_neg (x : OFlat (p := p)) : tiltNorm (-x) = tiltNorm x := by
  rw [neg_eq_neg_one_mul, tiltNorm_mul, tiltNorm_of_isUnit isUnit_one.neg, one_mul]

lemma tiltNorm_add_le_max (x y : OFlat (p := p)) :
    tiltNorm (x + y) ≤ max (tiltNorm x) (tiltNorm y) := by
  rcases le_total (tiltNorm x) (tiltNorm y) with h | h
  · rw [max_eq_right h]
    exact tiltNorm_le_iff_dvd.mpr (dvd_add (tiltNorm_le_iff_dvd.mp h) dvd_rfl)
  · rw [max_eq_left h]
    exact tiltNorm_le_iff_dvd.mpr (dvd_add dvd_rfl (tiltNorm_le_iff_dvd.mp h))

lemma tiltNorm_add_eq_right_of_lt {x y : OFlat (p := p)} (h : tiltNorm x < tiltNorm y) :
    tiltNorm (x + y) = tiltNorm y := by
  refine le_antisymm ((tiltNorm_add_le_max x y).trans (max_le h.le le_rfl)) ?_
  have hy : y = (x + y) + (-x) := by ring
  have h1 : tiltNorm y ≤ max (tiltNorm (x + y)) (tiltNorm (-x)) := by
    conv_lhs => rw [hy]
    exact tiltNorm_add_le_max _ _
  rw [tiltNorm_neg] at h1
  rcases le_max_iff.mp h1 with h2 | h2
  · exact h2
  · exact absurd h2 (not_le.mpr h)

lemma tiltNorm_eq_of_sub_lt {x y : OFlat (p := p)} (h : tiltNorm (x - y) < tiltNorm y) :
    tiltNorm x = tiltNorm y := by
  have hx : x = (x - y) + y := by ring
  rw [hx]
  exact tiltNorm_add_eq_right_of_lt h

lemma tiltNorm_pow_eq_of_xi_pow_dvd {u X Y : OFlat (p := p)} {r : ℕ} (hu : IsUnit u)
    (hdvd : (WittVector.constantCoeff (xi (p := p))) ^ p ∣ u ^ r * X ^ p - Y)
    (hY : ‖(p : ℂ_[p])‖ ^ p < tiltNorm Y) :
    tiltNorm X ^ p = tiltNorm Y := by
  have h1 : tiltNorm (u ^ r * X ^ p - Y) ≤ ‖(p : ℂ_[p])‖ ^ p := by
    have h := tiltNorm_le_iff_dvd.mpr hdvd
    rwa [tiltNorm_pow, tiltNorm_xi] at h
  have h2 := tiltNorm_eq_of_sub_lt (lt_of_le_of_lt h1 hY)
  rwa [tiltNorm_mul, tiltNorm_pow, tiltNorm_of_isUnit hu, one_pow, one_mul, tiltNorm_pow] at h2

/-- The first root coordinate has the `p`-th root of the norm of the tilt. -/
lemma norm_untiltRoot_one_pow (x : OFlat (p := p)) :
    ‖((x.untiltRoot 1 : OC (p := p)) : ℂ_[p])‖ ^ p = tiltNorm x := by
  have : Fact p.Prime := ⟨hp.out⟩
  have h : (x.untiltRoot 1 : OC (p := p)) ^ p = x.untilt := by
    change (PreTilt.untilt ((frobeniusEquiv (PreTilt (OC (p := p)) p) p).symm x)) ^ p =
      PreTilt.untilt x
    rw [← map_pow]; congr 1
    exact (frobeniusEquiv (PreTilt (OC (p := p)) p) p).apply_symm_apply x
  have h2 := congrArg (fun z : OC (p := p) => ‖(z : ℂ_[p])‖) h
  simpa [tiltNorm, norm_pow] using h2

private lemma norm_p_Cp_eq_inv_to : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  have : Fact p.Prime := ⟨hp.out⟩
  have h1 : ‖(p : ℚ_[p])‖ = ‖(p : ℂ_[p])‖ := by
    simpa using (norm_algebraMap' ℂ_[p] (p : ℚ_[p])).symm
  rw [← h1, Padic.norm_p]

private lemma norm_sub_le_max_Cp_to (x y : ℂ_[p]) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg]
  simpa [norm_neg] using IsUltrametricDist.norm_add_le_max x (-y)

/-- **Same-character Ax obstruction, ratio form.** Let `z` and `zt` be elements of `ℂ_p` such
that every Galois element fixing `ι k` multiplies both, up to errors `δ` and `δt`, by one common
scalar. If both errors are small against the norms by the Ax constant, then the valuation of
`z / zt` is an integer: there are no `N`, `K₁`, `K₂` with
`‖z‖ ^ N * ‖p‖ ^ K₂ = ‖zt‖ ^ N * ‖p‖ ^ K₁` and `N ∤ K₁ + (N - 1) * K₂`. The norm of `zt` itself
is not assumed to be a rational power of `‖p‖`. -/
theorem not_exists_same_character_norm_ratio_of_smul_sub_le_finite
    {k : Type*} [Field k] [CharP k p] [Fintype k] (ι : k →+* OFlat (p := p))
    {N K₁ K₂ : ℕ} (hN : 0 < N) (hnd : ¬ (N ∣ K₁ + (N - 1) * K₂))
    {δ δt : ℝ} (hδ_pos : 0 < δ) (hδt_pos : 0 < δt)
    (z zt : ℂ_[p])
    (hratio : ‖z‖ ^ N * ‖(p : ℂ_[p])‖ ^ K₂ = ‖zt‖ ^ N * ‖(p : ℂ_[p])‖ ^ K₁)
    (hδ_bound : (p : ℝ) ^ ((p : ℝ) / ((p : ℝ) - 1) ^ 2) * δ ≤ ‖z‖)
    (hδt_bound : (p : ℝ) ^ ((p : ℝ) / ((p : ℝ) - 1) ^ 2) * δt ≤ ‖zt‖)
    (hgal : ∀ g : Gp p, (∀ x : k, g • ι x = ι x) →
      ∃ c : ℂ_[p], ‖g • z - c * z‖ ≤ δ ∧ ‖g • zt - c * zt‖ ≤ δt) : False := by
  classical
  have : Fact p.Prime := ⟨hp.out⟩
  set C : ℝ := (p : ℝ) ^ ((p : ℝ) / ((p : ℝ) - 1) ^ 2) with hC
  have hC_pos : 0 < C := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp.out.pos) _
  have hzt_pos : 0 < ‖zt‖ := lt_of_lt_of_le (mul_pos hC_pos hδt_pos) hδt_bound
  have hzt_ne' : ‖zt‖ ≠ 0 := hzt_pos.ne'
  have hp_pos : 0 < ‖(p : ℂ_[p])‖ := by
    rw [norm_p_Cp_eq_inv_to]
    exact inv_pos.mpr (Nat.cast_pos.mpr hp.out.pos)
  let R : ℂ_[p] := z * zt⁻¹ * (p : ℂ_[p]) ^ K₂
  let m : ℝ := max (δ * ‖zt‖) (‖z‖ * δt)
  let δ' : ℝ := ‖(p : ℂ_[p])‖ ^ K₂ * (‖zt‖⁻¹ * ‖zt‖⁻¹) * m
  have hm_pos : 0 < m := lt_max_of_lt_left (mul_pos hδ_pos hzt_pos)
  have hfac_pos : 0 < ‖(p : ℂ_[p])‖ ^ K₂ * (‖zt‖⁻¹ * ‖zt‖⁻¹) :=
    mul_pos (pow_pos hp_pos _) (mul_pos (inv_pos.mpr hzt_pos) (inv_pos.mpr hzt_pos))
  have hδ'_pos : 0 < δ' := mul_pos hfac_pos hm_pos
  have hR : ‖R‖ = ‖z‖ * ‖zt‖⁻¹ * ‖(p : ℂ_[p])‖ ^ K₂ := by
    simp only [R, norm_mul, norm_inv, norm_pow]
  have hnormR : ‖R‖ ^ N = ‖(p : ℂ_[p])‖ ^ (K₁ + (N - 1) * K₂) := by
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    have hb : ‖zt‖ ^ (n + 1) ≠ 0 := pow_ne_zero _ hzt_ne'
    have e1 : ‖R‖ ^ (n + 1) = (‖z‖ ^ (n + 1) * ‖(p : ℂ_[p])‖ ^ K₂) * (‖zt‖ ^ (n + 1))⁻¹ *
        (‖(p : ℂ_[p])‖ ^ K₂) ^ n := by
      rw [hR, mul_pow, mul_pow, inv_pow, pow_succ (‖(p : ℂ_[p])‖ ^ K₂) n]; ring
    have e2 : ‖(p : ℂ_[p])‖ ^ (K₁ + n * K₂) =
        ‖(p : ℂ_[p])‖ ^ K₁ * (‖(p : ℂ_[p])‖ ^ K₂) ^ n := by
      rw [pow_add, pow_mul']
    rw [e1, hratio, Nat.add_sub_cancel, e2]
    field_simp
  have hgalR : ∀ g : Gp p, (∀ x : k, g • ι x = ι x) → ‖g • R - R‖ ≤ δ' := by
    intro g hg
    obtain ⟨c, hcz, hczt⟩ := hgal g hg
    have hgzt_norm : ‖g • zt‖ = ‖zt‖ := norm_smul_Cp g zt
    have hzt_ne : zt ≠ 0 := norm_pos_iff.mp hzt_pos
    have hgzt_ne : g • zt ≠ 0 := norm_pos_iff.mp (hgzt_norm.symm ▸ hzt_pos)
    have hgp : g • ((p : ℂ_[p]) ^ K₂) = (p : ℂ_[p]) ^ K₂ := by
      rw [smul_pow']
      congr 1
      exact map_natCast (MulSemiringAction.toRingHom (Gp p) ℂ_[p] g) p
    have hgR : g • R = (g • z) * (g • zt)⁻¹ * (p : ℂ_[p]) ^ K₂ := by
      simp only [R]
      rw [smul_mul', smul_mul', smul_inv'', hgp]
    have hdiff : g • R - R = (p : ℂ_[p]) ^ K₂ * ((g • zt)⁻¹ * zt⁻¹) *
        ((g • z - c * z) * zt - z * (g • zt - c * zt)) := by
      rw [hgR]
      simp only [R]
      field_simp
      ring
    rw [hdiff, norm_mul, norm_mul, norm_mul, norm_pow, norm_inv, norm_inv, hgzt_norm]
    refine mul_le_mul_of_nonneg_left ?_ hfac_pos.le
    refine le_trans (norm_sub_le_max_Cp_to _ _) (max_le_max ?_ ?_)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hcz (norm_nonneg _)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left hczt (norm_nonneg _)
  have hCm : C * m ≤ ‖z‖ * ‖zt‖ := by
    simp only [m]
    rw [mul_max_of_nonneg _ _ hC_pos.le]
    refine max_le ?_ ?_
    · calc C * (δ * ‖zt‖) = (C * δ) * ‖zt‖ := by ring
        _ ≤ ‖z‖ * ‖zt‖ := mul_le_mul_of_nonneg_right hδ_bound (norm_nonneg _)
    · calc C * (‖z‖ * δt) = ‖z‖ * (C * δt) := by ring
        _ ≤ ‖z‖ * ‖zt‖ := mul_le_mul_of_nonneg_left hδt_bound (norm_nonneg _)
  have hbound : C * δ' ≤ ‖R‖ := by
    calc C * δ' = ‖(p : ℂ_[p])‖ ^ K₂ * (‖zt‖⁻¹ * ‖zt‖⁻¹) * (C * m) := by
          simp only [δ']; ring
      _ ≤ ‖(p : ℂ_[p])‖ ^ K₂ * (‖zt‖⁻¹ * ‖zt‖⁻¹) * (‖z‖ * ‖zt‖) :=
          mul_le_mul_of_nonneg_left hCm hfac_pos.le
      _ = ‖R‖ := by
          rw [hR]
          field_simp
  exact not_exists_norm_pow_eq_p_pow_of_smul_sub_le_delta_finite ι hN hnd hδ'_pos R hnormR
    hbound hgalR

/-! ### The divided Frobenius in the tilt -/

lemma ofAinf_xi_pow_mul_mem_pdFil (r : ℕ) (B : Ainf (p := p)) :
    Acris.ofAinf (xi (p := p) ^ r * B) ∈ Acris.pdFil (p := p) r := by
  rw [map_mul, map_pow]
  have hxi : (Acris.ofAinf (xi (p := p))) ^ r ∈ Acris.pdFil (p := p) r := by
    rw [← Acris.factorial_mul_pd r (Acris.ofAinf (xi (p := p))) Acris.ofAinf_xi_mem_pdIdeal]
    exact Ideal.mul_mem_left _ _ (Acris.pd_xi_mem_pdFil r)
  exact Ideal.mul_mem_right _ _ hxi

/-- **The divided Frobenius in the tilt.** There is a unit `u` of the tilt such that, whenever
the divided Frobenius of weight `r < p - 1` maps the class of `ofAinf (ξ ^ r * B) + y` to the
class of `ofAinf W + z` in `A_cris / p`, with `y` and `z` in the `p`-th divided power step, the
constant coefficients satisfy `u ^ r * B₀ ^ p ≡ W₀` modulo `ξ₀ ^ p`. -/
theorem exists_unit_constantCoeff_divFrob_congr :
    ∃ u : OFlat (p := p), IsUnit u ∧
      ∀ (r : ℕ) (hr : r < p - 1) (B W : Ainf (p := p)) (y z : Acris (p := p))
        (_hy : y ∈ Acris.pdFil (p := p) p) (_hz : z ∈ Acris.pdFil (p := p) p)
        (hη : AcrisMod.mk (p := p) 1 (Acris.ofAinf (xi (p := p) ^ r * B) + y) ∈
          AcrisMod.fil (p := p) 1 r),
        AcrisMod.divFrob (p := p) 1 r (Nat.le_of_lt hr) ⟨_, hη⟩ =
            AcrisMod.mk 1 (Acris.ofAinf W + z) →
        (WittVector.constantCoeff (xi (p := p))) ^ p ∣
          u ^ r * (WittVector.constantCoeff B) ^ p - WittVector.constantCoeff W := by
  have : Fact p.Prime := ⟨hp.out⟩
  obtain ⟨u₀, -, hpres⟩ := exists_unit_acrisMod_divFrob_presentation (p := p)
  refine ⟨WittVector.constantCoeff u₀.val, u₀.isUnit.map _, ?_⟩
  intro r hr B W y z hy hz hη hdiv
  have hx : Acris.ofAinf (xi (p := p) ^ r * B) + y ∈ Acris.pdFil (p := p) r :=
    Submodule.add_mem _ (ofAinf_xi_pow_mul_mem_pdFil r B)
      (Acris.pdFil_antitone (by omega) hy)
  obtain ⟨z', hz', hmk⟩ := hpres r hr B y hy hx
  have h1 : AcrisMod.divFrob (p := p) 1 r (Nat.le_of_lt hr) ⟨_, hη⟩ =
      AcrisMod.mk 1 (Acris.divFrob r (Nat.le_of_lt hr) ⟨_, hx⟩) :=
    AcrisMod.divFrob_mk 1 r (Nat.le_of_lt hr) ⟨_, hx⟩
  have h2 := acrisMod_constantCoeff_sub_of_mk_eq hz' hz (hmk.symm.trans (h1.symm.trans hdiv))
  rwa [map_mul, map_pow, constantCoeff_frobEnd] at h2

/-! ### Leading norms of presentations -/

private lemma norm_p_Cp_pos_to : 0 < ‖(p : ℂ_[p])‖ := by
  rw [norm_p_Cp_eq_inv_to]
  exact inv_pos.mpr (Nat.cast_pos.mpr hp.out.pos)

private lemma norm_p_Cp_lt_one_to : ‖(p : ℂ_[p])‖ < 1 := by
  rw [norm_p_Cp_eq_inv_to]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)

private lemma constantCoeff_teichmuller_to (x : OFlat (p := p)) :
    haveI : Fact p.Prime := ⟨hp.out⟩
    WittVector.constantCoeff (WittVector.teichmuller p x) = x := by
  have : Fact p.Prime := ⟨hp.out⟩
  rw [WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]

/-- The Teichmüller representative in `A_cris / p` of an element of the tilt. -/
def AcrisMod.teich (x : OFlat (p := p)) : AcrisMod (p := p) 1 :=
  haveI : Fact p.Prime := ⟨hp.out⟩
  AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p x))

/-- Every element of the `r`-th filtration step of `A_cris / p`, `r < p - 1`, is the class of
`ofAinf (ξ ^ r * B) + y` with `y` in the `p`-th divided power step. -/
lemma AcrisMod.exists_presentation_of_mem_fil {r : ℕ} (hr : r < p - 1)
    {η : AcrisMod (p := p) 1} (hη : η ∈ AcrisMod.fil (p := p) 1 r) :
    ∃ (B : Ainf (p := p)) (y : Acris (p := p)), y ∈ Acris.pdFil (p := p) p ∧
      η = AcrisMod.mk 1 (Acris.ofAinf (xi (p := p) ^ r * B) + y) := by
  obtain ⟨xL, hxL, rfl⟩ := (AcrisMod.mem_fil_iff (p := p) 1 r η).mp hη
  obtain ⟨B, y, hy, rfl⟩ := acris_pdFil_decomp_xi_pow_o1 (p := p) hr hxL
  exact ⟨B, y, hy, rfl⟩

/-- A presentation `ofAinf (ξ ^ s * b) + y` whose class is not in the next filtration step has
a leading coefficient of norm larger than `‖p‖`. -/
lemma tiltNorm_constantCoeff_gt_of_not_mem_fil_succ {s : ℕ} (hs : s + 1 ≤ p)
    {b : Ainf (p := p)} {y : Acris (p := p)} (hy : y ∈ Acris.pdFil (p := p) p)
    (hnd : AcrisMod.mk (p := p) 1 (Acris.ofAinf (xi (p := p) ^ s * b) + y) ∉
      AcrisMod.fil (p := p) 1 (s + 1)) :
    ‖(p : ℂ_[p])‖ < tiltNorm (WittVector.constantCoeff b) := by
  have : Fact p.Prime := ⟨hp.out⟩
  by_contra hle
  rw [not_lt, ← tiltNorm_xi] at hle
  obtain ⟨w, hw⟩ := tiltNorm_le_iff_dvd.mp hle
  have hp_dvd : (p : Ainf (p := p)) ∣ b - xi (p := p) * WittVector.teichmuller p w := by
    rw [Witt.p_dvd_iff, map_sub, map_mul, constantCoeff_teichmuller_to, hw, sub_self]
  obtain ⟨b₂, hb₂⟩ := hp_dvd
  apply hnd
  have hb : b = xi (p := p) * WittVector.teichmuller p w + (p : Ainf (p := p)) * b₂ := by
    rw [← hb₂]; ring
  have heq : AcrisMod.mk (p := p) 1 (Acris.ofAinf (xi (p := p) ^ s * b) + y) =
      AcrisMod.mk 1 (Acris.ofAinf (xi (p := p) ^ (s + 1) * WittVector.teichmuller p w) + y) := by
    rw [← sub_eq_zero, ← map_sub]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [pow_one, Ideal.mem_span_singleton]
    refine ⟨Acris.ofAinf (xi (p := p) ^ s * b₂), ?_⟩
    rw [hb]
    simp only [map_mul, map_add, map_pow, map_natCast]
    ring
  rw [heq]
  exact Ideal.mem_map_of_mem _ (Submodule.add_mem _ (ofAinf_xi_pow_mul_mem_pdFil (s + 1) _)
    (Acris.pdFil_antitone hs hy))

/-- `η` and `t` have presentations in weights `r` and `s` whose leading coefficients have the
same norm in the tilt, larger than `‖p‖`. -/
def AcrisMod.LeadingNormEq (r s : ℕ) (η t : AcrisMod (p := p) 1) : Prop :=
  ∃ (B b : Ainf (p := p)) (y y' : Acris (p := p)),
    y ∈ Acris.pdFil (p := p) p ∧ y' ∈ Acris.pdFil (p := p) p ∧
    η = AcrisMod.mk 1 (Acris.ofAinf (xi (p := p) ^ r * B) + y) ∧
    t = AcrisMod.mk 1 (Acris.ofAinf (xi (p := p) ^ s * b) + y') ∧
    tiltNorm (WittVector.constantCoeff B) = tiltNorm (WittVector.constantCoeff b) ∧
    ‖(p : ℂ_[p])‖ < tiltNorm (WittVector.constantCoeff b)

private lemma teich_mul_mk_to (q : OFlat (p := p)) (a : Ainf (p := p)) (y : Acris (p := p)) :
    haveI : Fact p.Prime := ⟨hp.out⟩
    AcrisMod.teich q * AcrisMod.mk 1 (Acris.ofAinf a + y) =
      AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p q * a) +
        Acris.ofAinf (WittVector.teichmuller p q) * y) := by
  have : Fact p.Prime := ⟨hp.out⟩
  unfold AcrisMod.teich
  rw [← map_mul, map_mul Acris.ofAinf, mul_add]

/-- **Leading norms at a defect edge with a bad head.** Suppose the divided Frobenius of `η`
is `[q] η' + [c] t'` and that of `t` is `[q'] t'`, with `c` and `q'` units, where the weight
`s'` of `t'` is smaller than the weight `r'` of `η'` and `t'` is not in the next filtration
step. Then `η` and `t` have leading coefficients of the same norm. -/
theorem AcrisMod.leadingNormEq_of_divFrob_defect
    {r s r' s' : ℕ} (hr : r < p - 1) (hs : s < p - 1) (hr' : r' < p - 1) (hbad : s' < r')
    {η t η' t' : AcrisMod (p := p) 1}
    (hη : η ∈ AcrisMod.fil (p := p) 1 r) (ht : t ∈ AcrisMod.fil (p := p) 1 s)
    (hη' : η' ∈ AcrisMod.fil (p := p) 1 r') (ht' : t' ∈ AcrisMod.fil (p := p) 1 s')
    (ht'_nd : t' ∉ AcrisMod.fil (p := p) 1 (s' + 1))
    {q c q' : OFlat (p := p)} (hc : IsUnit c) (hq' : IsUnit q')
    (hdivη : AcrisMod.divFrob (p := p) 1 r (Nat.le_of_lt hr) ⟨η, hη⟩ =
      AcrisMod.teich q * η' + AcrisMod.teich c * t')
    (hdivt : AcrisMod.divFrob (p := p) 1 s (Nat.le_of_lt hs) ⟨t, ht⟩ = AcrisMod.teich q' * t') :
    AcrisMod.LeadingNormEq r s η t := by
  have : Fact p.Prime := ⟨hp.out⟩
  obtain ⟨u, hu, hcongr⟩ := exists_unit_constantCoeff_divFrob_congr (p := p)
  have hs' : s' < p - 1 := by omega
  obtain ⟨B, y, hy, rfl⟩ := AcrisMod.exists_presentation_of_mem_fil hr hη
  obtain ⟨b, yt, hyt, rfl⟩ := AcrisMod.exists_presentation_of_mem_fil hs ht
  obtain ⟨B', y', hy', rfl⟩ := AcrisMod.exists_presentation_of_mem_fil hr' hη'
  obtain ⟨b', yt', hyt', rfl⟩ := AcrisMod.exists_presentation_of_mem_fil hs' ht'
  have hb'_gt := tiltNorm_constantCoeff_gt_of_not_mem_fil_succ (by omega) hyt' ht'_nd
  have hπ_pos := norm_p_Cp_pos_to (p := p)
  have hπ_lt := norm_p_Cp_lt_one_to (p := p)
  set π : ℝ := ‖(p : ℂ_[p])‖ with hπ
  set ξ₀ : OFlat (p := p) := WittVector.constantCoeff (xi (p := p)) with hξ₀
  -- the two congruences in the tilt
  have hW : AcrisMod.teich q * AcrisMod.mk 1 (Acris.ofAinf (xi (p := p) ^ r' * B') + y') +
      AcrisMod.teich c * AcrisMod.mk 1 (Acris.ofAinf (xi (p := p) ^ s' * b') + yt') =
      AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p q * (xi (p := p) ^ r' * B') +
          WittVector.teichmuller p c * (xi (p := p) ^ s' * b')) +
        (Acris.ofAinf (WittVector.teichmuller p q) * y' +
          Acris.ofAinf (WittVector.teichmuller p c) * yt')) := by
    rw [teich_mul_mk_to, teich_mul_mk_to, ← map_add]
    congr 1
    rw [map_add]; ring
  have h1 := hcongr r hr B _ y _ hy
    (Submodule.add_mem _ (Ideal.mul_mem_left _ _ hy') (Ideal.mul_mem_left _ _ hyt')) hη
    (hdivη.trans hW)
  have h2 := hcongr s hs b _ yt _ hyt (Ideal.mul_mem_left _ _ hyt') ht
    (hdivt.trans (teich_mul_mk_to q' _ yt'))
  simp only [map_add, map_mul, map_pow, constantCoeff_teichmuller_to] at h1 h2
  -- norms
  have hY : tiltNorm (c * (ξ₀ ^ s' * WittVector.constantCoeff b')) =
      π ^ s' * tiltNorm (WittVector.constantCoeff b') := by
    rw [tiltNorm_mul, tiltNorm_mul, tiltNorm_pow, tiltNorm_of_isUnit hc, one_mul, tiltNorm_xi]
  have hY2 : tiltNorm (q' * (ξ₀ ^ s' * WittVector.constantCoeff b')) =
      π ^ s' * tiltNorm (WittVector.constantCoeff b') := by
    rw [tiltNorm_mul, tiltNorm_mul, tiltNorm_pow, tiltNorm_of_isUnit hq', one_mul, tiltNorm_xi]
  have hgt : π ^ (s' + 1) < π ^ s' * tiltNorm (WittVector.constantCoeff b') := by
    rw [pow_succ]
    exact mul_lt_mul_of_pos_left hb'_gt (pow_pos hπ_pos _)
  have hpp : π ^ p ≤ π ^ (s' + 1) := pow_le_pow_of_le_one hπ_pos.le hπ_lt.le (by omega)
  have hE : tiltNorm (q * (ξ₀ ^ r' * WittVector.constantCoeff B')) ≤ π ^ (s' + 1) := by
    rw [tiltNorm_mul, tiltNorm_mul, tiltNorm_pow, tiltNorm_xi]
    calc tiltNorm q * (π ^ r' * tiltNorm (WittVector.constantCoeff B'))
        ≤ 1 * (π ^ r' * 1) :=
          mul_le_mul (tiltNorm_le_one _) (mul_le_mul_of_nonneg_left (tiltNorm_le_one _)
            (pow_nonneg hπ_pos.le _)) (mul_nonneg (pow_nonneg hπ_pos.le _) (tiltNorm_nonneg _))
            zero_le_one
      _ = π ^ r' := by ring
      _ ≤ π ^ (s' + 1) := pow_le_pow_of_le_one hπ_pos.le hπ_lt.le (by omega)
  have hsum : tiltNorm (q * (ξ₀ ^ r' * WittVector.constantCoeff B') +
      c * (ξ₀ ^ s' * WittVector.constantCoeff b')) =
      π ^ s' * tiltNorm (WittVector.constantCoeff b') := by
    rw [tiltNorm_add_eq_right_of_lt (by rw [hY]; exact lt_of_le_of_lt hE hgt), hY]
  have hB := tiltNorm_pow_eq_of_xi_pow_dvd hu h1 (by rw [hsum]; exact lt_of_le_of_lt hpp hgt)
  have hb := tiltNorm_pow_eq_of_xi_pow_dvd hu h2 (by rw [hY2]; exact lt_of_le_of_lt hpp hgt)
  rw [hsum] at hB
  rw [hY2] at hb
  refine ⟨B, b, y, yt, hy, hyt, rfl, rfl, ?_, ?_⟩
  · exact (pow_left_inj₀ (tiltNorm_nonneg _) (tiltNorm_nonneg _) hp.out.ne_zero).mp
      (hB.trans hb.symm)
  · refine lt_of_pow_lt_pow_left₀ p (tiltNorm_nonneg _) ?_
    rw [hb]
    exact lt_of_le_of_lt hpp hgt

/-- **Leading norms propagate backwards along an edge without defect whose head has equal
weights.** If the divided Frobenius of `η` is `[q] η'` and that of `t` is `[q'] t'`, with `q`
and `q'` units, and `η'`, `t'` have leading coefficients of the same norm in one common weight
`r'`, then so do `η` and `t` in their weights. -/
theorem AcrisMod.leadingNormEq_of_divFrob_of_leadingNormEq
    {r s r' : ℕ} (hr : r < p - 1) (hs : s < p - 1) (hr' : r' < p - 1)
    {η t η' t' : AcrisMod (p := p) 1}
    (hη : η ∈ AcrisMod.fil (p := p) 1 r) (ht : t ∈ AcrisMod.fil (p := p) 1 s)
    {q q' : OFlat (p := p)} (hq : IsUnit q) (hq' : IsUnit q')
    (hdivη : AcrisMod.divFrob (p := p) 1 r (Nat.le_of_lt hr) ⟨η, hη⟩ = AcrisMod.teich q * η')
    (hdivt : AcrisMod.divFrob (p := p) 1 s (Nat.le_of_lt hs) ⟨t, ht⟩ = AcrisMod.teich q' * t')
    (hnext : AcrisMod.LeadingNormEq r' r' η' t') :
    AcrisMod.LeadingNormEq r s η t := by
  have : Fact p.Prime := ⟨hp.out⟩
  obtain ⟨u, hu, hcongr⟩ := exists_unit_constantCoeff_divFrob_congr (p := p)
  obtain ⟨B', b', y', yt', hy', hyt', rfl, rfl, heq', hgt'⟩ := hnext
  obtain ⟨B, y, hy, rfl⟩ := AcrisMod.exists_presentation_of_mem_fil hr hη
  obtain ⟨b, yt, hyt, rfl⟩ := AcrisMod.exists_presentation_of_mem_fil hs ht
  have hπ_pos := norm_p_Cp_pos_to (p := p)
  have hπ_lt := norm_p_Cp_lt_one_to (p := p)
  set π : ℝ := ‖(p : ℂ_[p])‖ with hπ
  set ξ₀ : OFlat (p := p) := WittVector.constantCoeff (xi (p := p)) with hξ₀
  have h1 := hcongr r hr B _ y _ hy (Ideal.mul_mem_left _ _ hy') hη
    (hdivη.trans (teich_mul_mk_to q _ y'))
  have h2 := hcongr s hs b _ yt _ hyt (Ideal.mul_mem_left _ _ hyt') ht
    (hdivt.trans (teich_mul_mk_to q' _ yt'))
  simp only [map_mul, map_pow, constantCoeff_teichmuller_to] at h1 h2
  have hY : tiltNorm (q * (ξ₀ ^ r' * WittVector.constantCoeff B')) =
      π ^ r' * tiltNorm (WittVector.constantCoeff b') := by
    rw [tiltNorm_mul, tiltNorm_mul, tiltNorm_pow, tiltNorm_of_isUnit hq, one_mul, tiltNorm_xi,
      heq']
  have hY2 : tiltNorm (q' * (ξ₀ ^ r' * WittVector.constantCoeff b')) =
      π ^ r' * tiltNorm (WittVector.constantCoeff b') := by
    rw [tiltNorm_mul, tiltNorm_mul, tiltNorm_pow, tiltNorm_of_isUnit hq', one_mul, tiltNorm_xi]
  have hgt : π ^ (r' + 1) < π ^ r' * tiltNorm (WittVector.constantCoeff b') := by
    rw [pow_succ]
    exact mul_lt_mul_of_pos_left hgt' (pow_pos hπ_pos _)
  have hpp : π ^ p ≤ π ^ (r' + 1) := pow_le_pow_of_le_one hπ_pos.le hπ_lt.le (by omega)
  have hB := tiltNorm_pow_eq_of_xi_pow_dvd hu h1 (by rw [hY]; exact lt_of_le_of_lt hpp hgt)
  have hb := tiltNorm_pow_eq_of_xi_pow_dvd hu h2 (by rw [hY2]; exact lt_of_le_of_lt hpp hgt)
  rw [hY] at hB
  rw [hY2] at hb
  refine ⟨B, b, y, yt, hy, hyt, rfl, rfl, ?_, ?_⟩
  · exact (pow_left_inj₀ (tiltNorm_nonneg _) (tiltNorm_nonneg _) hp.out.ne_zero).mp
      (hB.trans hb.symm)
  · refine lt_of_pow_lt_pow_left₀ p (tiltNorm_nonneg _) ?_
    rw [hb]
    exact lt_of_le_of_lt hpp hgt

/-! ### The contradiction at a node with unequal weights -/

private lemma ax_const_mul_norm_p_pow_le (hp5 : 5 ≤ p) :
    ((p : ℝ) ^ ((p : ℝ) / ((p : ℝ) - 1) ^ 2) * ‖(p : ℂ_[p])‖) ^ p ≤
      ‖(p : ℂ_[p])‖ ^ (p - 2) := by
  have hpR : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hexp : (p : ℝ) / ((p : ℝ) - 1) ^ 2 * (p : ℝ) ≤ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by nlinarith)]
    nlinarith
  have h1 : (p : ℝ) ^ ((p : ℝ) / ((p : ℝ) - 1) ^ 2 * (p : ℝ)) ≤ (p : ℝ) ^ (2 : ℕ) := by
    have h := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ (p : ℝ)) hexp
    rwa [Real.rpow_two] at h
  have h2 : ((p : ℝ)⁻¹) ^ p = ((p : ℝ)⁻¹) ^ (p - 2) * ((p : ℝ)⁻¹) ^ 2 := by
    rw [← pow_add]; congr 1; omega
  have hC : ((p : ℝ) ^ ((p : ℝ) / ((p : ℝ) - 1) ^ 2)) ^ p =
      (p : ℝ) ^ ((p : ℝ) / ((p : ℝ) - 1) ^ 2 * (p : ℝ)) := by
    rw [Real.rpow_mul hp0.le, Real.rpow_natCast]
  rw [norm_p_Cp_eq_inv_to, mul_pow, hC, h2]
  have hinv : 0 ≤ ((p : ℝ)⁻¹) ^ (p - 2) := pow_nonneg (inv_nonneg.mpr hp0.le) _
  calc (p : ℝ) ^ ((p : ℝ) / ((p : ℝ) - 1) ^ 2 * (p : ℝ)) *
        (((p : ℝ)⁻¹) ^ (p - 2) * ((p : ℝ)⁻¹) ^ 2)
      = ((p : ℝ)⁻¹) ^ (p - 2) *
          ((p : ℝ) ^ ((p : ℝ) / ((p : ℝ) - 1) ^ 2 * (p : ℝ)) * ((p : ℝ)⁻¹) ^ 2) := by ring
    _ ≤ ((p : ℝ)⁻¹) ^ (p - 2) * ((p : ℝ) ^ (2 : ℕ) * ((p : ℝ)⁻¹) ^ 2) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right h1 (pow_nonneg (inv_nonneg.mpr hp0.le) _)) hinv
    _ = ((p : ℝ)⁻¹) ^ (p - 2) := by
        have hne : (p : ℝ) ≠ 0 := hp0.ne'
        field_simp

/-- **The tame same-character obstruction at a node with unequal weights.** Let `η` and `t`
have leading coefficients of the same norm in weights `r ≠ s`, both at most `p - 3`. Then it is
impossible that every Galois element fixing the residue field multiplies `η` and `t` by one
common Teichmüller scalar. -/
theorem AcrisMod.false_of_leadingNormEq_of_same_character (hp5 : 5 ≤ p)
    {k : Type*} [Field k] [CharP k p] [Fintype k] (ι : k →+* OFlat (p := p))
    {r s : ℕ} (hr : r + 2 < p) (hs : s + 2 < p) (hne : r ≠ s)
    {η t : AcrisMod (p := p) 1} (hlead : AcrisMod.LeadingNormEq r s η t)
    (hgal : ∀ g : Gp p, (∀ x : k, g • ι x = ι x) →
      ∃ ω : OFlat (p := p), AcrisMod.galAct (p := p) 1 g η = AcrisMod.teich ω * η ∧
        AcrisMod.galAct (p := p) 1 g t = AcrisMod.teich ω * t) : False := by
  have : Fact p.Prime := ⟨hp.out⟩
  obtain ⟨B, b, y, yt, hy, hyt, rfl, rfl, heq, hgt⟩ := hlead
  have hπ_pos := norm_p_Cp_pos_to (p := p)
  have hπ_lt := norm_p_Cp_lt_one_to (p := p)
  set π : ℝ := ‖(p : ℂ_[p])‖ with hπ
  set z : ℂ_[p] := (((WittVector.constantCoeff (xi (p := p) ^ r * B)).untiltRoot 1 :
    OC (p := p)) : ℂ_[p]) with hz_def
  set zt : ℂ_[p] := (((WittVector.constantCoeff (xi (p := p) ^ s * b)).untiltRoot 1 :
    OC (p := p)) : ℂ_[p]) with hzt_def
  have hz : ‖z‖ ^ p = π ^ r * tiltNorm (WittVector.constantCoeff B) := by
    rw [hz_def, norm_untiltRoot_one_pow, map_mul, map_pow, tiltNorm_mul, tiltNorm_pow,
      tiltNorm_xi]
  have hzt : ‖zt‖ ^ p = π ^ s * tiltNorm (WittVector.constantCoeff b) := by
    rw [hzt_def, norm_untiltRoot_one_pow, map_mul, map_pow, tiltNorm_mul, tiltNorm_pow,
      tiltNorm_xi]
  have hratio : ‖z‖ ^ p * π ^ s = ‖zt‖ ^ p * π ^ r := by
    rw [hz, hzt, heq]; ring
  have hnd : ¬ (p ∣ r + (p - 1) * s) := by
    intro hdvd
    have h2 : (p : ℤ) ∣ ((r + (p - 1) * s : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hdvd
    have h3 : ((r + (p - 1) * s : ℕ) : ℤ) = ((r : ℤ) - s) + (p : ℤ) * s := by
      have hp1 : 1 ≤ p := hp.out.pos
      push_cast [Nat.cast_sub hp1]; ring
    rw [h3] at h2
    have h1 : (p : ℤ) ∣ (r : ℤ) - s := (dvd_add_left (dvd_mul_right _ _)).mp h2
    have h4 : (r : ℤ) - s = 0 :=
      Int.eq_zero_of_abs_lt_dvd h1 (by rw [abs_lt]; constructor <;> omega)
    exact hne (by omega)
  have hC_pos : 0 < (p : ℝ) ^ ((p : ℝ) / ((p : ℝ) - 1) ^ 2) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp.out.pos) _
  have hbound : ∀ (m : ℕ) (x : ℂ_[p]) (ν : ℝ), m + 2 < p → π < ν → ‖x‖ ^ p = π ^ m * ν →
      (p : ℝ) ^ ((p : ℝ) / ((p : ℝ) - 1) ^ 2) * π ≤ ‖x‖ := by
    intro m x ν hm hν hx
    have h1 : ((p : ℝ) ^ ((p : ℝ) / ((p : ℝ) - 1) ^ 2) * π) ^ p ≤ ‖x‖ ^ p := by
      refine (ax_const_mul_norm_p_pow_le hp5).trans ?_
      rw [hx]
      calc π ^ (p - 2) ≤ π ^ (m + 1) := pow_le_pow_of_le_one hπ_pos.le hπ_lt.le (by omega)
        _ = π ^ m * π := pow_succ _ _
        _ ≤ π ^ m * ν := mul_le_mul_of_nonneg_left hν.le (pow_nonneg hπ_pos.le _)
    exact (pow_le_pow_iff_left₀ (mul_nonneg hC_pos.le hπ_pos.le) (norm_nonneg _)
      hp.out.ne_zero).mp h1
  refine not_exists_same_character_norm_ratio_of_smul_sub_le_finite ι hp.out.pos hnd
    hπ_pos hπ_pos z zt hratio (hbound r z _ hr (heq ▸ hgt) hz) (hbound s zt _ hs hgt hzt) ?_
  intro g hg
  obtain ⟨ω, h1, h2⟩ := hgal g hg
  exact ⟨((ω.untiltRoot 1 : OC (p := p)) : ℂ_[p]),
    norm_smul_untiltRoot_sub_teichmuller_mul_le_p_of_acrisMod_galAct g ω hy h1,
    norm_smul_untiltRoot_sub_teichmuller_mul_le_p_of_acrisMod_galAct g ω hyt h2⟩

/-! ### The obstruction along a chain -/

/-- **The tame same-character obstruction along a chain.** Let `(η m, t m)`, `0 ≤ m ≤ n + 1`,
be elements of the filtration steps `r m` and `s m` of `A_cris / p` such that

* the divided Frobenius maps `t m` to a unit Teichmüller multiple of `t (m + 1)` for `m ≤ n`;
* the divided Frobenius maps `η m` to a unit Teichmüller multiple of `η (m + 1)` for `m < n`,
  and `η n` to `[q n] η (n + 1) + [c] t (n + 1)` with `c` a unit;
* the weights agree at the intermediate nodes `1 ≤ m ≤ n`, the last node is bad,
  `s (n + 1) < r (n + 1)`, and `t (n + 1)` is not in the next filtration step;
* the weights at the first node are different and at most `p - 3`.

Then it is impossible that every Galois element fixing the residue field multiplies `η 0` and
`t 0` by one common Teichmüller scalar. -/
theorem AcrisMod.false_of_divFrob_chain_of_same_character (hp5 : 5 ≤ p)
    {k : Type*} [Field k] [CharP k p] [Fintype k] (ι : k →+* OFlat (p := p))
    (n : ℕ) (r s : ℕ → ℕ) (hr : ∀ m, r m < p - 1) (hs : ∀ m, s m < p - 1)
    (η t : ℕ → AcrisMod (p := p) 1)
    (hη : ∀ m, η m ∈ AcrisMod.fil (p := p) 1 (r m))
    (ht : ∀ m, t m ∈ AcrisMod.fil (p := p) 1 (s m))
    (q q' : ℕ → OFlat (p := p)) (c : OFlat (p := p))
    (hq : ∀ m, m < n → IsUnit (q m)) (hq' : ∀ m, m ≤ n → IsUnit (q' m)) (hc : IsUnit c)
    (hdivη : ∀ m, m < n →
      AcrisMod.divFrob (p := p) 1 (r m) (Nat.le_of_lt (hr m)) ⟨η m, hη m⟩ =
        AcrisMod.teich (q m) * η (m + 1))
    (hdivη_n : AcrisMod.divFrob (p := p) 1 (r n) (Nat.le_of_lt (hr n)) ⟨η n, hη n⟩ =
      AcrisMod.teich (q n) * η (n + 1) + AcrisMod.teich c * t (n + 1))
    (hdivt : ∀ m, m ≤ n →
      AcrisMod.divFrob (p := p) 1 (s m) (Nat.le_of_lt (hs m)) ⟨t m, ht m⟩ =
        AcrisMod.teich (q' m) * t (m + 1))
    (heq : ∀ m, 1 ≤ m → m ≤ n → r m = s m)
    (hbad : s (n + 1) < r (n + 1))
    (hnd : t (n + 1) ∉ AcrisMod.fil (p := p) 1 (s (n + 1) + 1))
    (hne : r 0 ≠ s 0) (hr0 : r 0 + 2 < p) (hs0 : s 0 + 2 < p)
    (hgal : ∀ g : Gp p, (∀ x : k, g • ι x = ι x) →
      ∃ ω : OFlat (p := p), AcrisMod.galAct (p := p) 1 g (η 0) = AcrisMod.teich ω * η 0 ∧
        AcrisMod.galAct (p := p) 1 g (t 0) = AcrisMod.teich ω * t 0) : False := by
  have hlead : ∀ j, j ≤ n →
      AcrisMod.LeadingNormEq (r (n - j)) (s (n - j)) (η (n - j)) (t (n - j)) := by
    intro j
    induction j with
    | zero =>
      intro _
      exact AcrisMod.leadingNormEq_of_divFrob_defect (hr n) (hs n) (hr (n + 1)) hbad (hη n)
        (ht n) (hη (n + 1)) (ht (n + 1)) hnd hc (hq' n le_rfl) hdivη_n (hdivt n le_rfl)
    | succ j ih =>
      intro hj
      have ih' := ih (by omega)
      have hm1 : n - j = (n - (j + 1)) + 1 := by omega
      rw [hm1] at ih'
      have hw : r (n - (j + 1) + 1) = s (n - (j + 1) + 1) := heq _ (by omega) (by omega)
      rw [← hw] at ih'
      exact AcrisMod.leadingNormEq_of_divFrob_of_leadingNormEq (hr _) (hs _) (hr _) (hη _)
        (ht _) (hq _ (by omega)) (hq' _ (by omega)) (hdivη _ (by omega)) (hdivt _ (by omega))
        ih'
  have h0 := hlead n le_rfl
  rw [Nat.sub_self] at h0
  exact AcrisMod.false_of_leadingNormEq_of_same_character hp5 ι hr0 hs0 hne h0 hgal

/-! ### Periods of a cyclic kernel are nondegenerate -/

/-- Induction along the cyclic order of `Fin d`. -/
lemma fin_cyclic_induction {d : ℕ} (hd : 0 < d) (Q : Fin d → Prop) (j₀ : Fin d) (h0 : Q j₀)
    (hstep : ∀ m, Q m → Q (finNext hd m)) : ∀ m, Q m := by
  have hit : ∀ n : ℕ, Q ((finNext hd)^[n] j₀) := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hstep _ ih
  intro m
  have hm : (finNext hd)^[m.val + d - j₀.val] j₀ = m := by
    apply Fin.ext
    rw [finNext_iterate_val]
    have h1 : j₀.val + (m.val + d - j₀.val) = m.val + d := by
      have := j₀.isLt
      omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt m.isLt]
  rw [← hm]
  exact hit _

/-- **Periods of a cyclic object are nondegenerate.** If a crystalline period `t` of a cyclic
object maps one basis vector `e_l` into the filtration step `s l + 1`, one above its weight,
then `t` vanishes on every basis vector. -/
theorem TcrisHom.cyclic_apply_single_eq_zero_of_mem_fil_succ
    {k : Type*} [Field k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    {d : ℕ} (hd : 0 < d) (s : Fin d → ℕ) (hs : ∀ l, s l < p - 1) (v : kˣ)
    {Γ : Type*} [Group Γ]
    (P : FLPeriodTarget (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p Γ)
    (t : TcrisHom (FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd s hs v) P)
    (l : Fin d)
    (hmem : t.toLinearMap (Pi.single l (1 : k)) ∈ P.fil (s l + 1)) :
    ∀ m : Fin d, t.toLinearMap (Pi.single m (1 : k)) = 0 := by
  classical
  have : Fact p.Prime := ⟨hp.out⟩
  let M := FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd s hs v
  let eW := WittMod.equivModOne p hperf
  let q (j : Fin d) := eW.symm (if (finNext hd j).val = 0 then v.val else 1)
  let e (j : Fin d) : M.Carrier := Pi.single j (1 : k)
  have he (j : Fin d) : e j ∈ M.fil (s j) :=
    fun m hm => Pi.single_eq_of_ne (fun h => by subst h; omega) 1
  have hφ (j : Fin d) : M.divFrob (s j) ⟨e j, he j⟩ = q j • e (finNext hd j) := by
    change (FLModule.cyclicSimple (p := p) k d hd s hs v).divFrob (s j) _ =
      eW (eW.symm _) • _
    rw [eW.apply_symm_apply]
    exact FLModule.cyclicSimple_divFrob_single (p := p) k d hd s hs v j
  have hq_unit (j : Fin d) : IsUnit (q j) := by
    have hu : IsUnit (if (finNext hd j).val = 0 then v.val else (1 : k)) := by
      split_ifs
      · exact v.isUnit
      · exact isUnit_one
    exact hu.map eW.symm
  have hstep : ∀ j : Fin d, t.toLinearMap (e j) = 0 → t.toLinearMap (e (finNext hd j)) = 0 := by
    intro j h0
    have h1 := t.comm_divFrob (s j) (Nat.le_of_lt (hs j)) ⟨e j, he j⟩
    rw [hφ j, map_smul] at h1
    have h2 : P.divFrob (s j) (Nat.le_of_lt (hs j))
        ⟨t.toLinearMap (e j), t.map_fil (s j) (Nat.le_of_lt (hs j)) ⟨e j, he j, rfl⟩⟩ = 0 := by
      have hz : (⟨t.toLinearMap (e j), t.map_fil (s j) (Nat.le_of_lt (hs j)) ⟨e j, he j, rfl⟩⟩ :
          P.fil (s j)) = 0 := Subtype.ext h0
      rw [hz, map_zero]
    exact (hq_unit j).smul_eq_zero.mp (h1.trans h2)
  have hp0 : ∀ x : P.Carrier, p • x = 0 := by
    intro x
    have hpW : ((p : ℕ) : WittMod p k 1) = 0 := by
      apply eW.injective
      rw [map_natCast, map_zero]
      exact CharP.cast_eq_zero k p
    rw [← Nat.cast_smul_eq_nsmul (WittMod p k 1), hpW, zero_smul]
  have hnext : t.toLinearMap (e (finNext hd l)) = 0 := by
    have h1 := t.comm_divFrob (s l) (Nat.le_of_lt (hs l)) ⟨e l, he l⟩
    rw [hφ l, map_smul] at h1
    have hsucc := P.divFrob_succ (s l) (by have := hs l; omega) ⟨t.toLinearMap (e l), hmem⟩
    rw [hp0] at hsucc
    exact (hq_unit l).smul_eq_zero.mp (h1.trans hsucc)
  exact fin_cyclic_induction hd (fun m => t.toLinearMap (e m) = 0) (finNext hd l) hnext hstep

/-- A nonzero crystalline period of a cyclic object maps no basis vector `e_l` into the
filtration step `s l + 1`. -/
theorem TcrisHom.cyclic_apply_single_not_mem_fil_succ
    {k : Type*} [Field k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    {d : ℕ} (hd : 0 < d) (s : Fin d → ℕ) (hs : ∀ l, s l < p - 1) (v : kˣ)
    {Γ : Type*} [Group Γ]
    (P : FLPeriodTarget (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p Γ)
    (t : TcrisHom (FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd s hs v) P)
    (ht : t ≠ 0) (l : Fin d) :
    t.toLinearMap (Pi.single l (1 : k)) ∉ P.fil (s l + 1) := by
  classical
  have : Fact p.Prime := ⟨hp.out⟩
  intro hmem
  have hall := TcrisHom.cyclic_apply_single_eq_zero_of_mem_fil_succ hperf hd s hs v P t l hmem
  apply ht
  let M := FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd s hs v
  let eW := WittMod.equivModOne p hperf
  let e (j : Fin d) : M.Carrier := Pi.single j (1 : k)
  have hdecomp : ∀ x : M.Carrier, x = ∑ j : Fin d, eW.symm (x j) • e j := by
    intro x
    funext m
    have hsum : ∀ S : Finset (Fin d),
        ((∑ j ∈ S, eW.symm (x j) • e j : M.Carrier) : Fin d → k) m =
        ∑ j ∈ S, x j * (if m = j then 1 else 0) := by
      intro S
      induction S using Finset.cons_induction with
      | empty => rfl
      | cons a S ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        change ((eW.symm (x a) • e a : M.Carrier) : Fin d → k) m +
          ((∑ j ∈ S, eW.symm (x j) • e j : M.Carrier) : Fin d → k) m = _
        rw [ih]; congr 1
        change eW (eW.symm (x a)) * (Pi.single a (1 : k) : Fin d → k) m = _
        rw [eW.apply_symm_apply, Pi.single_apply]
    rw [hsum]
    simp only [mul_ite, mul_one, mul_zero]
    exact ((Finset.sum_ite_eq Finset.univ m x).trans (by simp)).symm
  apply TcrisHom.ext
  intro x
  rw [hdecomp x, map_sum]
  refine (Finset.sum_eq_zero fun j _ => ?_).trans rfl
  rw [map_smul, hall j, smul_zero]

end New.Congruences.FontaineLaffaille
