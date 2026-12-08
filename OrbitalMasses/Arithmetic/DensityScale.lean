import OrbitalMasses.Arithmetic.DensitySieve
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section
namespace TrackA36.Density
open Real Finset Nat Filter
open scoped Topology

/-- The sharp finite sieve price on a single shell, after removing factors
that are constant in the shell index. -/
theorem power_shell_bound {D J a e : ℝ} (hD : 1 ≤ D) (hJ : 0 < J)
    (ha : 0 < a) (ha' : a < 1) (he : 0 < e)
    (hlo : D^a/2 ≤ J) (hhi : J ≤ D^(1+a)) :
    J^(-1-a)*(2*J)^(1+e)*(D+2*J)*(2*J)^(2*e)*D^e ≤
      (4*(2:ℝ)^(1+3*e))*D^(1-a^2+7*e) := by
  have hD0 : 0 < D := by linarith
  have hfac : J^(-1-a)*(2*J)^(1+e)*(D+2*J)*(2*J)^(2*e)*D^e =
      (2:ℝ)^(1+3*e)*J^(3*e)*D^e*(D*J^(-a)+2*J^(1-a)) := by
    rw [Real.mul_rpow (by norm_num) hJ.le, Real.mul_rpow (by norm_num) hJ.le]
    have h1 : (2:ℝ)^(1+e)*2^(2*e)=2^(1+3*e) := by rw [← Real.rpow_add (by norm_num)];congr 1;ring
    have h2 : J^(-1-a)*J^(1+e)*J^(2*e) = J^(3*e)*J^(-a) := by
      rw [← Real.rpow_add hJ,← Real.rpow_add hJ,← Real.rpow_add hJ]; congr 1; ring
    have h3 : J^(1-a)=J*J^(-a) := by rw [mul_comm J,← Real.rpow_add_one hJ.ne' (-a)];congr 1;ring
    rw [h3,← h1]
    calc _ = ((2:ℝ)^(1+e)*2^(2*e))*(J^(-1-a)*J^(1+e)*J^(2*e))*D^e*(D+2*J) := by ring
         _ = _ := by rw [h2]; ring
  have hbase : J^(3*e) ≤ D^(6*e) := calc
    _ ≤ (D^(1+a))^(3*e) := Real.rpow_le_rpow hJ.le hhi (by positivity)
    _ = D^((1+a)*(3*e)) := (Real.rpow_mul hD0.le _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hD (by nlinarith [mul_pos he (sub_pos.mpr ha')])
  have hlo' : J^(-a) ≤ 2*D^(-a^2) := calc
    _ ≤ (D^a/2)^(-a) := Real.rpow_le_rpow_of_nonpos (by positivity) hlo (by linarith)
    _ = (2:ℝ)^a*D^(-a^2) := by
      rw [Real.div_rpow (by positivity) (by norm_num),Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
        div_inv_eq_mul,← Real.rpow_mul hD0.le]
      rw [show a*(-a) = -a^2 by ring]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by
      simpa using (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) ha'.le)) (by positivity)
  have hhi' : J^(1-a) ≤ D^(1-a^2) := calc
    _ ≤ (D^(1+a))^(1-a) := Real.rpow_le_rpow hJ.le hhi (by linarith)
    _ = D^(1-a^2) := by rw [← Real.rpow_mul hD0.le]; congr 1; ring
  have hdprod : D*D^(-a^2) = D^(1-a^2) := by rw [mul_comm,← Real.rpow_add_one hD0.ne']; congr 1;ring
  have hp : D*J^(-a)+2*J^(1-a) ≤ 4*D^(1-a^2) := by
    nlinarith [mul_le_mul_of_nonneg_left hlo' hD0.le, hhi',hdprod]
  rw [hfac]
  calc _ ≤ (2:ℝ)^(1+3*e)*D^(6*e)*D^e*(4*D^(1-a^2)) := by gcongr
       _ = _ := by
         rw [show 1-a^2+7*e = (6*e+e)+(1-a^2) by ring, Real.rpow_add hD0,Real.rpow_add hD0]
         ring

/-- Uniform rounding control for the dyadic depth and the sharp cutoff X. -/
theorem dyadic_scales {D : ℕ} (hD : 1 ≤ D) {a e : ℝ}
    (ha : 0 < a) (ha' : a < 1) (he : 0 < e) :
    let X := ⌊(D:ℝ)^a⌋₊
    let k := Nat.log 2 D + 1
    1 ≤ X ∧ X ≤ D ∧ D ≤ 2^k ∧
    (k:ℝ) ≤ (1+1/(e*Real.log 2))*(D:ℝ)^e ∧
    ∀ j ∈ range k, (D:ℝ)^a/2 ≤ (X*2^j:ℕ) ∧ (X*2^j:ℕ) ≤ (D:ℝ)^(1+a) := by
  dsimp only
  have hD' : (1:ℝ) ≤ D := by exact_mod_cast hD
  have hp : 0 < (D:ℝ) := by linarith
  have hA : 1 ≤ (D:ℝ)^a := Real.one_le_rpow hD' ha.le
  have hX : 1 ≤ ⌊(D:ℝ)^a⌋₊ := Nat.le_floor (by simpa using hA)
  have hfloor := Nat.floor_le (Real.rpow_nonneg hp.le a)
  have hDpow := Nat.pow_log_le_self 2 (by omega : D ≠ 0)
  have hcast : (2:ℝ)^(Nat.log 2 D) ≤ (D:ℝ) := by exact_mod_cast hDpow
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : (Nat.log 2 D : ℝ)*Real.log 2 ≤ Real.log D := by
    simpa only [Real.log_pow] using Real.log_le_log (by positivity) hcast
  have hlog' : e*Real.log D ≤ (D:ℝ)^e := by
    have hh := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hp e)
    rw [Real.log_rpow hp] at hh; linarith
  refine ⟨hX,?_,(Nat.lt_pow_succ_log_self (by decide : 1<2) D).le,?_,?_⟩
  · apply Nat.floor_le_of_le
    simpa using Real.rpow_le_rpow_of_exponent_le hD' ha'.le
  · push_cast
    have hdiv : (Nat.log 2 D:ℝ) ≤ (D:ℝ)^e/(e*Real.log 2) := by
      apply (le_div_iff₀ (mul_pos he hl2)).mpr
      nlinarith [mul_le_mul_of_nonneg_left hlog he.le]
    rw [div_eq_mul_inv] at hdiv
    rw [one_div]; nlinarith [Real.one_le_rpow hD' he.le]
  · intro j hj
    have hj' : j ≤ Nat.log 2 D := by simpa using mem_range.mp hj
    have hfj : ⌊(D:ℝ)^a⌋₊ ≤ ⌊(D:ℝ)^a⌋₊*2^j := Nat.le_mul_of_pos_right _ (by positivity)
    constructor
    · have hh := Nat.lt_floor_add_one ((D:ℝ)^a)
      have hh' : (1:ℝ) ≤ ⌊(D:ℝ)^a⌋₊ := by exact_mod_cast hX
      exact (by linarith : (D:ℝ)^a/2 ≤ ⌊(D:ℝ)^a⌋₊).trans (by exact_mod_cast hfj)
    · push_cast
      rw [Real.rpow_add hp,Real.rpow_one,mul_comm (D:ℝ)]
      exact mul_le_mul hfloor ((pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hj').trans hcast)
        (by positivity) (by positivity)

/-- At the balanced full-strip scale the numerical sharp PV cutoff holds eventually,
uniformly over all primes of conductor at most D and all zeros in the rectangle. -/
theorem eventual_price (q : ℕ) [NeZero q] {σ H : ℝ} (hσ : 1/2 < σ) (h₁ : σ < 1)
    (hH : 0 ≤ H) :
    ∀ᶠ D : ℕ in atTop, ((1+H)*(4*Real.sqrt ((q:ℝ)*D)*(1+Real.log ((q:ℝ)*D))) *
        (D:ℝ)^(-σ)/σ)*((⌊(D:ℝ)^(2*σ-1)⌋₊:ℝ)^(1-σ)/(1-σ)) ≤ 1/2 := by
  let a := 2*σ-1
  let e := a^2/4
  have ha : 0 < a := by dsimp [a]; linarith
  have he : 0 < e := by dsimp [e]; positivity
  have hq : (1:ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  let K := ((1+H)*(4*Real.sqrt q*(1+Real.log q+1/e))/σ)/(1-σ)
  have hn : Tendsto (fun D : ℕ ↦ (D:ℝ)^(-e)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop he).comp tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun D : ℕ ↦ K*(D:ℝ)^(-e)) atTop (𝓝 0) := by
    simpa using hn.const_mul K
  filter_upwards [eventually_ge_atTop 1, hs.eventually_le_const (by norm_num : (0:ℝ)<1/2)] with D hd hsmall
  have hD : (1:ℝ) ≤ D := by exact_mod_cast hd
  have hp : 0 < (D:ℝ) := by linarith
  have hlq := Real.log_nonneg hq
  have hld := Real.log_nonneg hD
  have hl : 1+Real.log ((q:ℝ)*D) ≤ (1+Real.log q+1/e)*(D:ℝ)^e := by
    rw [Real.log_mul (by linarith) hp.ne']
    have hh := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hp e)
    rw [Real.log_rpow hp] at hh
    have hh' : Real.log D ≤ (D:ℝ)^e/e := (le_div_iff₀ he).mpr (by linarith)
    rw [div_eq_mul_inv] at hh'
    rw [one_div]
    nlinarith [mul_le_mul_of_nonneg_left (Real.one_le_rpow hD he.le) (show 0 ≤ 1+Real.log q by linarith)]
  have hpoly : (⌊(D:ℝ)^a⌋₊:ℝ)^(1-σ) ≤ (D:ℝ)^(a*(1-σ)) := by
    rw [Real.rpow_mul hp.le]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) (by linarith)
  have hsigma : 0 < σ := by linarith
  have h1s : 0 < 1-σ := by linarith
  have hlogs : 0 ≤ 1+Real.log ((q:ℝ)*D) := by rw [Real.log_mul (by linarith) hp.ne']; linarith
  have hpows : (D:ℝ)^(1/2:ℝ)*(D:ℝ)^e*(D:ℝ)^(-σ)*(D:ℝ)^(a*(1-σ)) = (D:ℝ)^(-e) := by
    rw [← Real.rpow_add hp,← Real.rpow_add hp,← Real.rpow_add hp]
    congr 1; dsimp [e,a];ring
  rw [Real.sqrt_mul (Nat.cast_nonneg _),Real.sqrt_eq_rpow (D:ℝ)]
  apply le_trans _ hsmall
  change _ ≤ K*(D:ℝ)^(-e)
  rw [← hpows]
  calc _ ≤ ((1+H)*(4*Real.sqrt q*(D:ℝ)^(1/2:ℝ)*((1+Real.log q+1/e)*(D:ℝ)^e))*
        (D:ℝ)^(-σ)/σ)*((D:ℝ)^(a*(1-σ))/(1-σ)) := by
          rw [mul_assoc 4 (Real.sqrt _) _]
          gcongr
       _ = _ := by dsimp [K]; ring

end TrackA36.Density
