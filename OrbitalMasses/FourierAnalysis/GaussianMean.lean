/-
Adapted material and project-specific additions.
Upstream proof: Levent Alpöge. Readable edition: Copyright 2026 Anthropic, PBC.
Modifications and original contributions: Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
Source details and retained third-party credits: FILE_PROVENANCE_MANIFEST.tsv and ATTRIBUTION.md.
-/
import OrbitalMasses.Arithmetic.FiniteJacobiMean
import Mathlib.Data.PNat.Interval

noncomputable section
open MeasureTheory Set Real Finset New Nat NumberTheorySymbols jacobiSym
open scoped Classical
namespace TrackA43.GaussianMean

private theorem expNeg {x a : ℝ} (hx : 0<x) (ha : 0<a) :
    Real.exp (-x) ≤ a^a * x^(-a) := by
  have h : (x/a)^a ≤ Real.exp x := by
    calc _ ≤ (Real.exp (x/a))^a := by
              gcongr
              exact (Real.add_one_le_exp _).trans' (by linarith)
         _ = _ := by rw [← Real.exp_mul, div_mul_cancel₀ x ha.ne']
  rw [Real.exp_neg, Real.rpow_neg hx.le]
  calc _ ≤ ((x/a)^a)⁻¹ := inv_anti₀ (Real.rpow_pos_of_pos (div_pos hx ha) _) h
       _ = _ := by rw [Real.div_rpow hx.le ha.le]; field

/-- The omitted part beyond N costs exponentially little in its first possible argument. -/
private theorem tail {j : Fin 2} {b : ℕ→ℂ} {u R : ℝ} (hu : 0<u)
    (hb : ∀ n, ‖b n‖≤1) (cut : ∀ n : ℕ+, b n ≠ 0 → R ≤ (n:ℝ)*u) :
    ‖thetaSeries j b u‖ ≤ 3*Real.exp (-R)/√u := by
  let r := Real.exp (-u)
  have hr : |r|<1 := by simp [r,hu]
  have hg : HasSum (fun n : ℕ+ => r^(n:ℕ)) ((1-r)⁻¹-1) :=
    (hasSum_pnat_iff_hasSum_succ (f:=fun n : ℕ => r^n)).2 <| by
      simpa using (hasSum_nat_add_iff' 1).2 (hasSum_geometric_of_abs_lt_one hr)
  have hsum : (1-r)⁻¹-1 ≤ 1/u := by
    have hr' : r < 1 := (le_abs_self r).trans_lt hr
    have hp : Real.exp u*r=1 := by simp [r,←Real.exp_add]
    have haux := mul_le_mul_of_nonneg_right (Real.add_one_le_exp u) (Real.exp_pos (-u)).le
    change (u+1)*r ≤ Real.exp u*r at haux
    rw [hp] at haux
    rw [le_div_iff₀ hu]
    field_simp
    nlinarith
  have hterm (n : ℕ+) : ‖b n*(gaussianMonomial j (n*u):ℂ)‖ ≤
      (3*Real.exp (-R))*r^(n:ℕ) := by
    by_cases h : b n=0
    · simp [h,r]
      positivity
    have hR := Real.exp_le_exp.mpr (neg_le_neg (cut n h))
    have hrn : r^(n:ℕ) = Real.exp (-(n*u)) := by simp [r,←Real.exp_nat_mul]
    grw [norm_mul,hb,Complex.norm_real,norm_gaussianMonomial_le (by positivity)]
    rw [hrn,sq,one_mul,←mul_assoc]
    gcongr
  rw [norm_thetaSeries]
  calc _ ≤ √u*((3*Real.exp (-R))*((1-r)⁻¹-1)) :=
            mul_le_mul_of_nonneg_left (tsum_of_norm_bounded (hg.mul_left _) hterm) (sqrt_nonneg _)
       _ ≤ √u*((3*Real.exp (-R))*(1/u)) := by gcongr
       _ = _ := by
          field_simp
          exact Real.sq_sqrt hu.le

private theorem small_scales {δ e u T : ℝ} {N : ℕ} (he : 0<e) (he' : 4*e+e^2 ≤ 2*δ)
    (hu : 0<u) (hu1 : u≤1) (hT : 0<T) (hTu : T⁻¹≤u)
    (hN : (N:ℝ)≤u^(-(1+e))) :
    u*(N:ℝ)^(1+e) ≤ u^(-2*δ) ∧
    u*(N:ℝ)^(3+e) ≤ T^2*u^(-2*δ) := by
  have hpow (k : ℝ) (hk : 0≤k) : u*(N:ℝ)^k ≤ u^(1-(1+e)*k) := by
    calc _ ≤ u*(u^(-(1+e)))^k := by gcongr
         _ = _ := by rw [← Real.rpow_mul hu.le, show 1-(1+e)*k=1+(-(1+e)*k) by ring,
                           Real.rpow_add hu, Real.rpow_one]
  constructor
  · exact (hpow _ (by positivity)).trans (Real.rpow_le_rpow_of_exponent_ge hu hu1 (by nlinarith))
  · have hf := (hpow (3+e) (by positivity)).trans (Real.rpow_le_rpow_of_exponent_ge hu hu1
        (by nlinarith : -2+(-2*δ) ≤ 1-(1+e)*(3+e)))
    rw [Real.rpow_add hu] at hf
    have ht : u^(-2:ℝ) ≤ T^2 := by
      grw [Real.rpow_neg hu.le,Real.rpow_two,← hTu,inv_pow,inv_inv]
    exact hf.trans (mul_le_mul_of_nonneg_right ht (Real.rpow_nonneg hu.le _))

private theorem multiplier_bound {u e : ℝ} (hu : 0<u) (he : 0<e) :
    Real.exp (-(u^(-e)))/√u ≤ ((2*e)⁻¹:ℝ)^((2*e)⁻¹:ℝ) := by
  let a := (2*e)⁻¹
  have ha : 0<a := by dsimp [a]; positivity
  have h := expNeg (Real.rpow_pos_of_pos hu (-e)) ha
  have hpow : (u^(-e))^(-a) = √u := by
    rw [←Real.rpow_mul hu.le, Real.sqrt_eq_rpow]
    congr 1
    dsimp [a]
    field_simp
  rw [hpow] at h
  exact (div_le_iff₀ (sqrt_pos.2 hu)).mpr h

private def kernel (v n : ℕ) : ℂ := J(-v | ordCompl[2] n)

private theorem bounded_rows (j : Fin 2) {δ e C : ℝ} (he : 0<e)
    (he' : 4*e+e^2 ≤ 2*δ) (hC : 0 ≤ C)
    (finiteMoment : ∀ (X N : ℕ) (I : Finset ℕ+) (a : ℕ+→ℂ) (A : ℝ),
      0<N → 0≤A → (∀ n ∈ I, n.val≤N ∧ ‖a n‖≤A) →
      ∑ v ∈ Ioc 0 X, ‖∑ n ∈ I, a n*(J(-v | ordCompl[2] (n:ℕ)):ℂ)‖^2 ≤
       A^2*(C*X*(N:ℝ)^(1+e)+2*(1+2/e)*(N:ℝ)^(3+e)))
    {T u : ℝ} (hT : 0<T) (hTu : T⁻¹≤u) (hu1 : u≤1)
    {α : ℕ→ℂ} (hα : ∀ n, ‖α n‖≤1) :
    ∑ v ∈ Ioc 0 ⌊T^2⌋₊, ‖thetaSeries j (fun n : ℕ => α n*kernel v n) u‖^2 ≤
      (18*(C+2*(1+2/e))+2*(3*((2*e)⁻¹:ℝ)^((2*e)⁻¹:ℝ))^2)*(T^2*u^(-2*δ)) := by
  have hu : 0<u := (inv_pos.2 hT).trans_le hTu
  let N := ⌊u^(-(1+e))⌋₊
  have hNpos : 0<N := Nat.floor_pos.mpr (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu hu1 (by linarith))
  have hNle : (N:ℝ) ≤ u^(-(1+e)) := Nat.floor_le (Real.rpow_nonneg hu.le _)
  let I : Finset ℕ+ := Finset.Icc 1 ⟨N,hNpos⟩
  have hI (n : ℕ+) : n∈I ↔ n.val≤N  := by
    refine (Finset.mem_Icc (a:=(1:ℕ+)) (b:=(⟨N,hNpos⟩:ℕ+)) (x:=n)).trans ?_
    exact ⟨And.right, fun h => ⟨show 1≤n from n.pos, h⟩⟩
  let a (n : ℕ+) : ℂ := (√u:ℂ)*(α n*gaussianMonomial j (n*u))
  let H (v : ℕ) := ∑ n ∈ I, a n*kernel v n
  let b (v n : ℕ) := if n≤N then (0:ℂ) else α n*kernel v n
  let E (v : ℕ) := thetaSeries j (b v) u
  have ab (n : ℕ+) : ‖a n‖ ≤ √u*3 := by
    dsimp [a]
    grw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _), hα,
      Complex.norm_real,norm_gaussianMonomial_le (by positivity)]
    simp only [one_mul]
    have h := Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (by positivity : (0:ℝ) ≤ n) hu.le))
    grw [h]
    norm_num
  have hhead := finiteMoment ⌊T^2⌋₊ N I a (√u*3) hNpos (by positivity) (fun n hn => ⟨(hI n).mp hn,ab n⟩)
  have ha := small_scales he he' hu hu1 hT hTu hNle
  have hH : ∑ v ∈ Ioc 0 ⌊T^2⌋₊, ‖H v‖^2 ≤ 9*(C+2*(1+2/e))*(T^2*u^(-2*δ)) := by
    refine hhead.trans ?_
    rw [mul_pow, Real.sq_sqrt hu.le]
    have hfl := Nat.floor_le (by positivity : 0 ≤ T^2)
    have h1 := mul_le_mul_of_nonneg_left ha.1 (mul_nonneg hC (sq_nonneg T))
    have h2 := mul_le_mul_of_nonneg_left ha.2 (by positivity : 0 ≤ 2*(1+2/e))
    have h3 := mul_le_mul_of_nonneg_right hfl (by positivity : 0≤ u*C*(N:ℝ)^(1+e))
    nlinarith only [h1,h2,h3]
  have hsplit (v : ℕ) : thetaSeries j (fun n => α n * kernel v n) u = H v+E v := by
    let F (n : ℕ+) := a n*kernel v n
    have hF : Summable F := ((summable_and_norm_gaussianTheta_le (j:=j)
      (norm_mul_jacobiSym_le_one hα v) hu).1.mul_left (√u:ℂ)).congr fun n => by
        dsimp [F,a,kernel]; ring
    have hg : thetaSeries j (fun n => α n*kernel v n) u = ∑' n, F n := by
      rw [thetaSeries,gaussianTheta,←tsum_mul_left]
      apply tsum_congr
      intro n
      dsimp [F,a]
      ring
    have hE : E v = ∑' n : ℕ+, if n∈I then 0 else F n := by
      simp only [E,thetaSeries,gaussianTheta,←tsum_mul_left]
      apply tsum_congr
      intro n
      by_cases h : n.val≤N
      · simp [b,h,(hI n).mpr h]
      · simp [b,h,mt (hI n).mp h,F,a];ring
    rw [hg,hE]
    have hs := hF.sum_add_tsum_subtype_compl I
    rw [← hs]
    congr 1
    refine (_root_.tsum_subtype {n : ℕ+ | n ∉ I} F).trans ?_
    apply tsum_congr
    intro n
    by_cases h : n∈I <;> simp [Set.indicator,h]
  have hE (v : ℕ) : ‖E v‖ ≤ 3*((2*e)⁻¹:ℝ)^((2*e)⁻¹:ℝ) := by
    have hb (n : ℕ) : ‖b v n‖≤1 := by
      dsimp [b];split
      · simp
      · exact norm_mul_jacobiSym_le_one hα v n
    have cut (n : ℕ+) (hn : b v n ≠ 0) : u^(-e) ≤ (n:ℝ)*u := by
      have hnN : N<n.val := by contrapose! hn; simp [b,hn]
      have yy : u^(-(1+e)) < (n:ℝ) := (Nat.floor_lt (Real.rpow_nonneg hu.le _)).mp hnN
      calc _ = u^(-(1+e))*u := by rw [← Real.rpow_add_one hu.ne']; congr 1; ring
           _ ≤ _ := mul_le_mul_of_nonneg_right yy.le hu.le
    calc _ ≤ 3*Real.exp (-(u^(-e)))/√u := tail hu hb cut
         _ ≤ _ := by rw [mul_div_assoc]; gcongr; exact multiplier_bound hu he
  let K := 3*((2*e)⁻¹:ℝ)^((2*e)⁻¹:ℝ)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hδ : 0<δ := by nlinarith [sq_nonneg e]
  have hrpow : 1 ≤ u^(-2*δ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu hu1 (by linarith)
  have hEK : ∑ v ∈ Ioc 0 ⌊T^2⌋₊, ‖E v‖^2 ≤ T^2*u^(-2*δ)*K^2 := by
    calc _ ≤ ∑ _v ∈ Ioc 0 ⌊T^2⌋₊, K^2 := by gcongr with v; exact hE v
         _ ≤ _ := by
           simp only [sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul]
           gcongr
           exact (Nat.floor_le (sq_nonneg T)).trans (le_mul_of_one_le_right (sq_nonneg T) hrpow)
  calc _ ≤ ∑ v ∈ Ioc 0 ⌊T^2⌋₊, (2*‖H v‖^2+2*‖E v‖^2) := by
            apply sum_le_sum
            intro v _
            rw [hsplit]
            calc _ ≤ (‖H v‖+‖E v‖)^2 := by gcongr; exact norm_add_le ..
                 _ ≤ _ := by nlinarith [sq_nonneg (‖H v‖-‖E v‖)]
       _ ≤ _ := by
         rw [sum_add_distrib,←mul_sum,←mul_sum]
         dsimp [K] at hEK
         linarith only [hH,hEK]

/-- The ordinary Gaussian family second moment, obtained by cutting off at
floor(u^(-1-e)) and applying the finite Jacobi polynomial moment to the occupied head. -/
theorem second_moment (j : Fin 2) {δ : ℝ} (hδ : 0<δ) :
    ∃ C : ℝ, ∀ T > (0:ℝ), ∀ u ≥ T⁻¹, ∀ α : ℕ→ℂ, (∀ n : ℕ, ‖α n‖≤1) →
      ∑ v ∈ Ioc 0 ⌊T^2⌋₊, ‖thetaSeries j (fun n : ℕ => α n*J(-v | ordCompl[2] n)) u‖^2 ≤
        C*(T^2*u^(-2*δ)) := by
  let e := min δ 1 / 4
  have he : 0<e := by dsimp [e]; positivity
  have he1 : e ≤ 1 := by dsimp [e]; linarith [min_le_right δ 1]
  have heδ : 4*e ≤ δ := by dsimp [e]; linarith [min_le_left δ 1]
  have he' : 4*e+e^2 ≤ 2*δ := by nlinarith [mul_nonneg he.le (sub_nonneg.2 he1)]
  obtain ⟨C,hC,hm⟩ := TrackA43.FiniteJacobi.dyadic he
  let D := 18*(C+2*(1+2/e))+2*(3*((2*e)⁻¹:ℝ)^((2*e)⁻¹:ℝ))^2
  let A := 3*δ^δ
  refine ⟨max D (A^2),fun T hT u hTu α hα => ?_⟩
  have hu := (inv_pos.2 hT).trans_le hTu
  rcases le_total u 1 with h|h
  · exact (bounded_rows j he he' hC hm hT hTu h hα).trans
      (mul_le_mul_of_nonneg_right (le_max_left D _) (by positivity))
  · have hrow (v : ℕ) : ‖thetaSeries j (fun n : ℕ => α n*J(-v | ordCompl[2] n)) u‖ ≤ A*u^(-δ) := by
      calc _ ≤ 3*Real.exp (-u)/√u := norm_thetaSeries_le (norm_mul_jacobiSym_le_one hα v) hu
           _ ≤ 3*Real.exp (-u) := div_le_self (by positivity) (Real.one_le_sqrt.2 h)
           _ ≤ _ := by dsimp [A]; rw [mul_assoc]; gcongr; exact expNeg hu hδ
    calc _ ≤ ∑ _v ∈ Ioc 0 ⌊T^2⌋₊, (A*u^(-δ))^2 := by gcongr with v; exact hrow v
         _ ≤ _ := by
           simp only [sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul, mul_pow]
           rw [←Real.rpow_mul_natCast hu.le,show -δ*(2:ℕ)= -2*δ by ring]
           calc _ ≤ T^2*(A^2*u^(-2*δ)) := by gcongr; exact Nat.floor_le (sq_nonneg T)
                _ ≤ _ := by rw [mul_left_comm]; gcongr; exact le_max_right ..

/-- Uniform integrated ordinary Gaussian mean for all T>0 and both parities. -/
theorem integral (j : Fin 2) {δ : ℝ} (hδ : 0<δ) :
    ∃ C : ℝ, ∀ T > (0:ℝ), ∀ α : ℕ→ℂ, (∀ n : ℕ, ‖α n‖≤1) →
      ∑ v ∈ Ioc 0 ⌊T^2⌋₊,
        ∫ u in Set.Ioi T⁻¹, ‖thetaSeries j (fun n : ℕ => α n*J(-v | ordCompl[2] n)) u‖/u ≤
          C*T^(2+δ) := by
  obtain ⟨C,hC⟩ := second_moment j hδ
  refine ⟨√C/δ, fun T hT α hα => ?_⟩
  let f (v : ℕ) (u : ℝ) := ‖thetaSeries j (fun n : ℕ => α n*J(-v | ordCompl[2] n)) u‖
  have hi (v : ℕ) : IntegrableOn (fun u => f v u / u) (Set.Ioi T⁻¹) :=
    integrableOn_norm_thetaSeries_div (norm_mul_jacobiSym_le_one hα v) (inv_pos.2 hT)
  have hav (u : ℝ) (hu : T⁻¹<u) : ∑ v ∈ Ioc 0 ⌊T^2⌋₊, f v u ≤ √C*T^2*u^(-δ) := by
    have hu' := (inv_pos.2 hT).trans hu
    calc _ ≤ √(T^2*(C*(T^2*u^(-2*δ)))) := by
          grw [le_sqrt_of_sq_le sq_sum_le_card_mul_sum_sq, Nat.card_Ioc, Nat.sub_zero,
            Nat.floor_le (sq_nonneg T), hC T hT u hu.le α hα]
         _ = _ := by
           rw [mul_left_comm, sqrt_mul' _ (by positivity),mul_assoc]
           rw [show T^2*(T^2*u^(-2*δ))=(T^2*u^(-δ))^2 by
             simp [field,mul_pow,←rpow_mul_natCast hu'.le,mul_comm δ], sqrt_sq (by positivity)]
  calc _ = ∫ u in Set.Ioi T⁻¹, ∑ v ∈ Ioc 0 ⌊T^2⌋₊, f v u/u :=
             (integral_finsetSum _ fun v _ => hi v).symm
       _ ≤ ∫ u in Set.Ioi T⁻¹, √C*T^2*u^(-δ-1) := by
             refine setIntegral_mono_on (integrable_finsetSum _ fun v _ => hi v)
               ((integrableOn_Ioi_rpow_of_lt (by linarith) (inv_pos.2 hT)).const_mul _)
               measurableSet_Ioi (fun u hu => ?_)
             rw [←sum_div,Real.rpow_sub_one ((inv_pos.2 hT).trans hu).ne',←mul_div_assoc]
             exact div_le_div_of_nonneg_right (hav u hu) ((inv_pos.2 hT).trans hu).le
       _ = _ := by
             rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) (inv_pos.2 hT)]
             simp [field,inv_rpow hT.le,rpow_neg hT.le,rpow_add hT]

end TrackA43.GaussianMean
