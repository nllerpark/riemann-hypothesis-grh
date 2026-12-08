import Lib.Analytic.DirichletTheta

noncomputable section
open Complex MeasureTheory Set Real Finset New
namespace TrackA43.Gaussian

private theorem head_sum (j : Fin 2) {c : ℕ → ℂ} {L : ℕ}
    (cut : ∀ n, L < n → c n = 0) (u : ℝ) :
    gaussianTheta j c u = ∑ n ∈ Finset.Icc 1 L, c n * gaussianMonomial j (n*u) := by
  classical
  let a (n : ℕ) : ℂ := if n = 0 then 0 else c n * gaussianMonomial j (n*u)
  calc gaussianTheta j c u = ∑' n : ℕ+, a n := tsum_congr fun n => by simp [a, n.ne_zero]
       _ = ∑' n : ℕ, a n := tsum_pnat_eq_tsum_of_eq_zero (by simp [a])
       _ = ∑ n ∈ Finset.Icc 1 L, a n := tsum_eq_sum fun n hn => by
         by_cases hn0 : n = 0
         · simp [a, hn0]
         · have hnL : L < n := by simpa [Nat.one_le_iff_ne_zero, hn0] using hn
           simp [a, cut _ hnL]
       _ = _ := Finset.sum_congr rfl fun n hn => by simp [a, (Nat.one_le_iff_ne_zero.1 (Finset.mem_Icc.mp hn).1)]

/-- Mellin transform of a finite Dirichlet polynomial's Gaussian lift on the entire open
right half-plane. -/
theorem finite_mellin (j : Fin 2) {c : ℕ → ℂ} {L : ℕ} {s : ℂ}
    (cut : ∀ n, L < n → c n = 0) (hs : 0 < s.re) :
    HasMellin (thetaSeries j c) (s - 2⁻¹)
      (gaussianMellin j s * ∑ n ∈ Finset.Icc 1 L, c n / (n:ℂ)^s) := by
  let w : ℝ → ℂ := fun x => gaussianMonomial j x
  have hbound (t : ℝ) (ht : 0<t) : ‖w t‖ ≤ 3*Real.exp (-t) := by
    dsimp only [w]
    grw [norm_real, norm_gaussianMonomial_le ht.le,
      pow_le_of_le_one (exp_nonneg _) (exp_le_one_iff.2 (neg_nonpos.2 ht.le)) two_ne_zero]
  have hw : MellinConvergent w s := (mellinConvergent_and_differentiableAt hbound
    (by dsimp [w]; fun_prop [gaussianMonomial]) hs).1
  let f (n : ℕ) (x : ℝ) : ℂ := c n * w (n*x)
  have hterm (n : ℕ) (hn : n ∈ Finset.Icc 1 L) :
      HasMellin (f n) s (gaussianMellin j s * (c n / (n:ℂ)^s)) := by
    have hp : 0 < (n:ℝ) := Nat.cast_pos.2 (Finset.mem_Icc.mp hn).1
    have h := hasMellin_const_smul ((MellinConvergent.comp_mul_left hp).2 hw) (c n)
    refine ⟨h.1, h.2.trans ?_⟩
    rw [mellin_comp_mul_left w s hp, Complex.cpow_neg]
    simp only [smul_eq_mul, div_eq_mul_inv, Complex.ofReal_natCast, w, gaussianMellin]
    ring
  have hfn : gaussianTheta j c = fun x ↦ ∑ n ∈ Finset.Icc 1 L, f n x :=
    funext fun x => head_sum j cut x
  have hcon : MellinConvergent (gaussianTheta j c) s := by
    rw [hfn, MellinConvergent]
    simp only [Finset.smul_sum]
    exact integrable_finsetSum _ fun n hn => (hterm n hn).1
  constructor
  · refine (integrableOn_congr_fun (s:=Set.Ioi 0) (fun t ht => cpow_smul_thetaSeries s ht)
        measurableSet_Ioi).mpr hcon
  · rw [mellin_thetaSeries_sub_half, hfn, mellin]
    simp only [Finset.smul_sum]
    rw [integral_finsetSum _ (fun n hn => (hterm n hn).1), Finset.mul_sum]
    exact Finset.sum_congr rfl fun n hn => (hterm n hn).2

private theorem norm_head (j : Fin 2) {c : ℕ → ℂ} {L : ℕ} (hc : ∀ n, ‖c n‖ ≤ 1)
    (cut : ∀ n, L < n → c n = 0) {u : ℝ} (hu : 0 < u) :
    ‖gaussianTheta j c u‖ ≤ 3*(L:ℝ) := by
  rw [head_sum j cut]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ n ∈ Finset.Icc 1 L, ‖c n * (gaussianMonomial j (n*u) : ℂ)‖ ≤
      ∑ _ ∈ Finset.Icc 1 L, (3:ℝ) := by
        gcongr with n
        grw [norm_mul, hc, norm_real, norm_gaussianMonomial_le (by positivity)]
        have h : Real.exp (-(n*u)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (Nat.cast_nonneg n) hu.le))
        grw [h]
        norm_num
    _ = _ := by simp [Nat.card_Icc, mul_comm]

private theorem low_majorant (j : Fin 2) {c : ℕ → ℂ} {L : ℕ} (hc : ∀ n, ‖c n‖ ≤ 1)
    (cut : ∀ n, L < n → c n = 0) {u : ℝ} (hu : 0 < u) :
    ‖thetaSeries j c u‖/u ≤ (3*L)*u^(-(1/2):ℝ) := by
  grw [norm_thetaSeries, norm_head j hc cut hu]
  rw [Real.rpow_neg hu.le, ← Real.sqrt_eq_rpow]
  have hs := Real.sq_sqrt hu.le
  field_simp
  nlinarith only [hs, mul_nonneg (Nat.cast_nonneg L (α:=ℝ)) (by positivity : 0≤u)]

/-- Low-end L¹ mass of a finite head with unit-bounded coefficients. -/
theorem low_head (j : Fin 2) {c : ℕ → ℂ} {L : ℕ} {T : ℝ} (hT : 0<T)
    (hc : ∀ n, ‖c n‖ ≤ 1) (cut : ∀ n, L<n → c n=0) :
    ∫ u in Set.Ioc 0 T⁻¹, ‖thetaSeries j c u‖/u ≤ 6*(L:ℝ)/√T := by
  have ht := inv_pos.2 hT
  have hi := (intervalIntegral.intervalIntegrable_rpow' (a:=0) (b:=T⁻¹)
    (by norm_num : (-1:ℝ)< -(1/2:ℝ))).1
  calc _ ≤ ∫ u in Set.Ioc 0 T⁻¹, (3*(L:ℝ))*u^(-(1/2):ℝ) :=
      integral_mono_of_nonneg (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => by
        exact div_nonneg (norm_nonneg _) hu.1.le) (hi.const_mul _)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => low_majorant j hc cut hu.1)
    _ = _ := by
      rw [integral_const_mul, ← intervalIntegral.integral_of_le ht.le, integral_rpow (Or.inl (by norm_num))]
      norm_num
      rw [← Real.sqrt_eq_rpow, Real.sqrt_inv]
      ring

private theorem gaussian_cut (j : Fin 2) {c : ℕ → ℂ} {U : ℕ} (hU : 0<U)
    (hc : ∀ n, ‖c n‖ ≤ 1) (cut : ∀ n, 1≤n → n≤U → c n=0) {u : ℝ} (hu : 0<u) :
    ‖gaussianTheta j c u‖ ≤ 18/((U:ℝ)^3*u^4) := by
  let r := Real.exp (-u)
  have hr : |r| < 1 := by simp [r,hu]
  have hg : HasSum (fun n : ℕ+ => r^(n:ℕ)) ((1-r)⁻¹-1) :=
    (hasSum_pnat_iff_hasSum_succ (f:=fun n : ℕ => r^n)).2 <| by
      simpa using (hasSum_nat_add_iff' 1).2 (hasSum_geometric_of_abs_lt_one hr)
  have hsum : (1-r)⁻¹-1 ≤ 1/u := by
    have hr' : r < 1 := (le_abs_self r).trans_lt hr
    have hprod : Real.exp u * r = 1 := by simp [r, ← Real.exp_add]
    have hrpos : 0 < r := exp_pos _
    have haux := mul_le_mul_of_nonneg_right (Real.add_one_le_exp u) hrpos.le
    rw [hprod] at haux
    rw [le_div_iff₀ hu]
    field_simp
    nlinarith
  let B := 18/((U:ℝ)*u)^3
  have hterm (n : ℕ+) : ‖c n * (gaussianMonomial j (n*u) : ℂ)‖ ≤ B*r^(n:ℕ) := by
    have hn : (0:ℝ) < (n:ℝ) := by positivity
    by_cases h : (n:ℕ) ≤ U
    · rw [cut _ n.pos h, zero_mul, norm_zero]
      dsimp [B,r]
      positivity
    have hnU : (U:ℝ) ≤ (n:ℝ) := by exact_mod_cast (le_of_not_ge h)
    have hx : 0 < (U:ℝ)*u := mul_pos (Nat.cast_pos.2 hU) hu
    have hfac := Real.pow_div_factorial_le_exp _ hx.le 3
    norm_num at hfac
    have he := hfac.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hnU hu.le))
    have hpow : Real.exp (-(n*u)) ≤ 6/((U:ℝ)*u)^3 := by
      rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
      linarith
    have hrn : r^(n:ℕ) = Real.exp (-(n*u)) := by simp [r, ← Real.exp_nat_mul]
    grw [norm_mul, hc, norm_real, norm_gaussianMonomial_le (by positivity)]
    rw [hrn, sq]
    dsimp [B]
    convert! mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow
      (Real.exp_pos (-(n*u))).le) (by norm_num : (0:ℝ) ≤ 3) using 1 <;> ring
  calc _ ≤ B*((1-r)⁻¹-1) := tsum_of_norm_bounded (hg.mul_left B) hterm
    _ ≤ B*(1/u) := mul_le_mul_of_nonneg_left hsum (by dsimp [B]; positivity)
    _ = _ := by dsimp [B]; ring

/-- Uniform high-end Mellin tail after the coefficients through U vanish. -/
theorem high_mellin (j : Fin 2) {c : ℕ → ℂ} {U : ℕ} {s : ℂ}
    (hU : 0<U) (hc : ∀ n, ‖c n‖ ≤ 1) (cut : ∀ n, 1≤n → n≤U → c n=0)
    (hs : s.re ∈ Set.Icc (1/2:ℝ) 1) :
    ∫ u in Set.Ioi (√(U:ℝ))⁻¹, ‖(u:ℂ)^(s-2⁻¹-1) • thetaSeries j c u‖ ≤ 6/(U:ℝ) := by
  let r := (√(U:ℝ))⁻¹
  have hU' : (0:ℝ)<U := Nat.cast_pos.2 hU
  have hr : 0<r := inv_pos.2 (sqrt_pos.2 hU')
  have hr1 : r ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by exact_mod_cast hU))
  let B := r⁻¹*(18/(U:ℝ)^3)
  have major (u : ℝ) (hu : r<u) : ‖(u:ℂ)^(s-2⁻¹-1) • thetaSeries j c u‖ ≤ B*u^(-4:ℝ) := by
    have hp := hr.trans hu
    have hweight : u^(s.re-1) ≤ r⁻¹ := by
      rcases le_total u 1 with h|h
      · calc _ ≤ u^(-1:ℝ) := Real.rpow_le_rpow_of_exponent_ge hp h (by linarith [hs.1])
             _ ≤ _ := by rw [Real.rpow_neg_one]; exact inv_anti₀ hr hu.le
      · calc _ ≤ u^(0:ℝ) := Real.rpow_le_rpow_of_exponent_le h (by linarith [hs.2])
             _ ≤ _ := by rw [Real.rpow_zero]; exact one_le_inv_iff₀.mpr ⟨hr,hr1⟩
    rw [cpow_smul_thetaSeries s hp,norm_smul,Complex.norm_cpow_eq_rpow_re_of_pos hp,
      Complex.sub_re,Complex.one_re]
    grw [hweight, gaussian_cut j hU hc cut hp]
    dsimp [B]
    rw [Real.rpow_neg hp.le, show (4:ℝ)=(4:ℕ) by norm_num, Real.rpow_natCast]
    exact le_of_eq (by ring)
  have hI := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-4:ℝ)< -1) hr).const_mul B
  calc _ ≤ ∫ u in Set.Ioi r, B*u^(-4:ℝ) :=
      integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) hI
        (ae_restrict_of_forall_mem measurableSet_Ioi major)
    _ = _ := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hr]
      norm_num
      dsimp [B,r]
      have hsq := Real.sq_sqrt hU'.le
      field_simp
      nlinarith only [hsq, congrArg (fun x : ℝ => x^2) hsq]

end TrackA43.Gaussian
