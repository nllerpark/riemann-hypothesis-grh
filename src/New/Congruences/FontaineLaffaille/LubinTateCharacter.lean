/-
Copyright (c) 2026 Park Junhu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Park Junhu
-/
import New.Congruences.FontaineLaffaille.LubinTateFormalGroup
import Lib.PadicHodge.Crystalline.Basic
import Lib.PadicHodge.Crystalline.HodgeTateForms
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Lubin–Tate Characters, Formal Group Evaluation, and Crystalline Weight Existence

Constructs:
1. Analytic evaluation of univariate (`evalSeries`) and bivariate (`evalMvSeries2`) formal
   power series over a contractive ring `ι : R →+* ℂ_[p]` (`‖ι r‖ ≤ 1`) on the open unit ball
   `OpenUnitBall p = {x : ℂ_[p] // ‖x‖ < 1}`, with convergence, ultrametric norm bounds,
   ring hom properties, composition (`evalSeries_subst`), and `Gp p`-equivariance.
2. Evaluation of the Lubin–Tate formal group law `ltFGL` and endomorphisms `ltEndo` on
   `OpenUnitBall p` and `LTTateModule p f`, yielding the `R`-action on `LTTateModule p f`,
   its `G_K`-equivariance, and the Lubin–Tate character `ltChar : G_K →* Rˣ`.
3. Crystalline period algebra for 1-dimensional characters (`charRep`, `HasCrystallineUnitPeriod`,
   `HasHTWeightAt`, `HasHTWeightAt.hasJumps`), closure under products/inverses/integer powers,
   and prescribed-weight crystalline character existence (`exists_prescribed_weight_crystalline_char`,
   `[ghsweights, Lemma 5.1.6(i)]`), together with the `ℤ_[p]` instantiation
   `exists_prescribed_weight_crystalline_char_Zp` via `exists_tPeriod`.
-/

noncomputable section

namespace New.Congruences.FontaineLaffaille

open New New.Period MvPowerSeries PowerSeries Finsupp Topology Filter TensorProduct

/-! ### Section 1: Analytic evaluation of power series on `𝔪_{ℂ_p}` -/

section AnalyticEvaluation

variable {p : ℕ} [hp : ThePrime p]

/-- The open unit ball `𝔪_{ℂ_p} = {x : ℂ_[p] // ‖x‖ < 1}`. -/
def OpenUnitBall (p : ℕ) [ThePrime p] : Type := {x : ℂ_[p] // ‖x‖ < 1}

variable {R : Type*} [CommRing R]

/-- Evaluation of a univariate power series `g ∈ R⟦X⟧` at `x ∈ ℂ_[p]` along `ι : R →+* ℂ_[p]`. -/
def evalSeries (ι : R →+* ℂ_[p]) (g : PowerSeries R) (x : ℂ_[p]) : ℂ_[p] :=
  ∑' n : ℕ, ι (g.coeff n) * x ^ n

/-- Evaluation of a bivariate power series `F ∈ R⟦X, Y⟧` at `(x, y) ∈ ℂ_[p]²`. -/
def evalMvSeries2 (ι : R →+* ℂ_[p]) (F : MvPowerSeries (Fin 2) R) (x y : ℂ_[p]) : ℂ_[p] :=
  ∑' d : ℕ × ℕ, ι (F.coeff (Finsupp.single 0 d.1 + Finsupp.single 1 d.2)) * x ^ d.1 * y ^ d.2

lemma summable_norm_evalSeries (ι : R →+* ℂ_[p]) (hι : ∀ r : R, ‖ι r‖ ≤ 1)
    (g : PowerSeries R) {x : ℂ_[p]} (hx : ‖x‖ < 1) :
    Summable (fun n : ℕ => ‖ι (g.coeff n) * x ^ n‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    (summable_geometric_of_lt_one (norm_nonneg x) hx)
  rw [norm_mul, norm_pow]
  calc ‖ι (g.coeff n)‖ * ‖x‖ ^ n ≤ 1 * ‖x‖ ^ n :=
        mul_le_mul_of_nonneg_right (hι _) (pow_nonneg (norm_nonneg x) n)
    _ = ‖x‖ ^ n := one_mul _

lemma summable_evalSeries (ι : R →+* ℂ_[p]) (hι : ∀ r : R, ‖ι r‖ ≤ 1)
    (g : PowerSeries R) {x : ℂ_[p]} (hx : ‖x‖ < 1) :
    Summable (fun n : ℕ => ι (g.coeff n) * x ^ n) :=
  (summable_norm_evalSeries ι hι g hx).of_norm

/-- Ultrametric norm bound for a finite sum in `ℂ_[p]`. -/
private lemma norm_finset_sum_le_of_forall_le {α : Type*} [DecidableEq α] {s : Finset α}
    {f : α → ℂ_[p]} {C : ℝ} (hC : 0 ≤ C) (hb : ∀ a ∈ s, ‖f a‖ ≤ C) :
    ‖∑ a ∈ s, f a‖ ≤ C := by
  induction s using Finset.induction_on with
  | empty => simpa using hC
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact hb a (Finset.mem_insert_self a s)
    · exact ih fun b hbs => hb b (Finset.mem_insert_of_mem hbs)

/-- Ultrametric norm bound for a convergent series in `ℂ_[p]`. -/
lemma norm_tsum_le_of_forall_le {α : Type*} {f : α → ℂ_[p]} {C : ℝ} (hC : 0 ≤ C)
    (hf : Summable f) (hb : ∀ a : α, ‖f a‖ ≤ C) : ‖∑' a, f a‖ ≤ C := by
  classical
  have hhasSum : HasSum f (∑' a, f a) := hf.hasSum
  have hclosed : IsClosed (Metric.closedBall (0 : ℂ_[p]) C) := Metric.isClosed_closedBall
  have hmem : ∑' a, f a ∈ Metric.closedBall (0 : ℂ_[p]) C := by
    refine hclosed.mem_of_tendsto hhasSum (Eventually.of_forall fun s => ?_)
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_finset_sum_le_of_forall_le hC (fun a _ => hb a)
  simpa [Metric.mem_closedBall, dist_zero_right] using hmem

/-- If `g.constantCoeff = 0` and `‖x‖ < 1`, then `‖evalSeries ι g x‖ ≤ ‖x‖`. -/
lemma norm_evalSeries_le (ι : R →+* ℂ_[p]) (hι : ∀ r : R, ‖ι r‖ ≤ 1)
    {g : PowerSeries R} (hg0 : g.constantCoeff = 0) {x : ℂ_[p]} (hx : ‖x‖ < 1) :
    ‖evalSeries ι g x‖ ≤ ‖x‖ := by
  refine norm_tsum_le_of_forall_le (norm_nonneg x) (summable_evalSeries ι hι g hx) fun n => ?_
  cases n with
  | zero =>
    simp [PowerSeries.coeff_zero_eq_constantCoeff, hg0]
  | succ n' =>
    rw [norm_mul, norm_pow]
    calc ‖ι (g.coeff (n' + 1))‖ * ‖x‖ ^ (n' + 1)
        ≤ 1 * ‖x‖ ^ (n' + 1) :=
          mul_le_mul_of_nonneg_right (hι _) (pow_nonneg (norm_nonneg x) _)
      _ = ‖x‖ ^ (n' + 1) := one_mul _
      _ ≤ ‖x‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg x) hx.le (by omega)
      _ = ‖x‖ := pow_one _

lemma norm_evalSeries_lt_one (ι : R →+* ℂ_[p]) (hι : ∀ r : R, ‖ι r‖ ≤ 1)
    {g : PowerSeries R} (hg0 : g.constantCoeff = 0) {x : ℂ_[p]} (hx : ‖x‖ < 1) :
    ‖evalSeries ι g x‖ < 1 :=
  lt_of_le_of_lt (norm_evalSeries_le ι hι hg0 hx) hx

@[simp]
lemma evalSeries_zero (ι : R →+* ℂ_[p]) (x : ℂ_[p]) : evalSeries ι 0 x = 0 := by
  simp [evalSeries]

@[simp]
lemma evalSeries_X (ι : R →+* ℂ_[p]) (x : ℂ_[p]) : evalSeries ι PowerSeries.X x = x := by
  rw [evalSeries, tsum_eq_single 1]
  · simp
  · intro n hn
    simp [PowerSeries.coeff_X, hn]

@[simp]
lemma evalSeries_C (ι : R →+* ℂ_[p]) (r : R) (x : ℂ_[p]) :
    evalSeries ι (PowerSeries.C r) x = ι r := by
  rw [evalSeries, tsum_eq_single 0]
  · simp
  · intro n hn
    simp [PowerSeries.coeff_C, hn]

lemma evalSeries_add (ι : R →+* ℂ_[p]) (hι : ∀ r : R, ‖ι r‖ ≤ 1)
    (g h : PowerSeries R) {x : ℂ_[p]} (hx : ‖x‖ < 1) :
    evalSeries ι (g + h) x = evalSeries ι g x + evalSeries ι h x := by
  simp only [evalSeries, map_add, add_mul]
  exact (summable_evalSeries ι hι g hx).tsum_add (summable_evalSeries ι hι h hx)

lemma evalSeries_mul (ι : R →+* ℂ_[p]) (hι : ∀ r : R, ‖ι r‖ ≤ 1)
    (g h : PowerSeries R) {x : ℂ_[p]} (hx : ‖x‖ < 1) :
    evalSeries ι (g * h) x = evalSeries ι g x * evalSeries ι h x := by
  have hg := summable_norm_evalSeries ι hι g hx
  have hh := summable_norm_evalSeries ι hι h hx
  rw [evalSeries, evalSeries, evalSeries, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hg hh]
  congr 1; funext n
  rw [PowerSeries.coeff_mul, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hadd : k.1 + k.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hk
  rw [map_mul, ← hadd, pow_add]
  ring

lemma evalSeries_pow (ι : R →+* ℂ_[p]) (hι : ∀ r : R, ‖ι r‖ ≤ 1)
    (g : PowerSeries R) {x : ℂ_[p]} (hx : ‖x‖ < 1) (k : ℕ) :
    evalSeries ι (g ^ k) x = (evalSeries ι g x) ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, show (1 : PowerSeries R) = PowerSeries.C 1 from rfl,
      evalSeries_C, map_one]
  | succ k ih =>
    rw [pow_succ, pow_succ, evalSeries_mul ι hι _ _ hx, ih]

lemma evalSeries_ltSeries (ι : R →+* ℂ_[p]) (hι : ∀ r : R, ‖ι r‖ ≤ 1)
    (π : R) (q : ℕ) {x : ℂ_[p]} (hx : ‖x‖ < 1) :
    evalSeries ι (ltSeries R π q) x = ι π * x + x ^ q := by
  rw [ltSeries, evalSeries_add ι hι _ _ hx, evalSeries_mul ι hι _ _ hx,
    evalSeries_C, evalSeries_X, evalSeries_pow ι hι _ hx, evalSeries_X]

/-- Composition of univariate power series under analytic evaluation on `𝔪_{ℂ_p}`:
`evalSeries ι (g.subst h) x = evalSeries ι g (evalSeries ι h x)`. -/
theorem evalSeries_subst (ι : R →+* ℂ_[p]) (hι : ∀ r : R, ‖ι r‖ ≤ 1)
    (g : PowerSeries R) {h : PowerSeries R} (hh0 : h.constantCoeff = 0)
    {x : ℂ_[p]} (hx : ‖x‖ < 1) :
    evalSeries ι (g.subst h) x = evalSeries ι g (evalSeries ι h x) := by
  have hsub : PowerSeries.HasSubst h := PowerSeries.HasSubst.of_constantCoeff_zero' hh0
  -- Double family F(k, n) = ι(g.coeff k) * ι((h^k).coeff n) * x^n is norm-summable on ℕ × ℕ
  let F : ℕ × ℕ → ℂ_[p] := fun kn => ι (g.coeff kn.1) * ι ((h ^ kn.1).coeff kn.2) * x ^ kn.2
  have hF_zero : ∀ k n : ℕ, n < k → F (k, n) = 0 := by
    intro k n hnk
    have hord : (k : ENat) ≤ PowerSeries.order (h ^ k) :=
      PowerSeries.le_order_pow_of_constantCoeff_eq_zero k hh0
    have hc0 : (h ^ k).coeff n = 0 :=
      PowerSeries.coeff_of_lt_order _ (lt_of_lt_of_le (Nat.cast_lt.mpr hnk) hord)
    simp [F, hc0]
  have hF_norm_summable : Summable (fun kn : ℕ × ℕ => ‖F kn‖) := by
    have hgeom : Summable (fun n : ℕ => ‖x‖ ^ n) :=
      summable_geometric_of_lt_one (norm_nonneg x) hx
    have hsum_rows : ∀ k : ℕ, Summable (fun n : ℕ => ‖F (k, n)‖) := by
      intro k
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hgeom
      simp only [F, norm_mul, norm_pow]
      calc ‖ι (g.coeff k)‖ * ‖ι ((h ^ k).coeff n)‖ * ‖x‖ ^ n
          ≤ 1 * 1 * ‖x‖ ^ n := by
            gcongr
            · exact hι _
            · exact hι _
        _ = ‖x‖ ^ n := by ring
    have hrow_le : ∀ k : ℕ, ∑' n : ℕ, ‖F (k, n)‖ ≤ (∑' m : ℕ, ‖x‖ ^ m) * ‖x‖ ^ k := by
      intro k
      have hshift : (∑' n : ℕ, ‖F (k, n)‖) = ∑' m : ℕ, ‖F (k, m + k)‖ := by
        refine tsum_eq_tsum_of_ne_zero_bij (fun m => m.1 + k)
          (fun _ _ h => Subtype.ext (add_right_cancel h)) (fun n hn => ?_) (fun _ => rfl)
        rw [Function.mem_support] at hn
        have hge : k ≤ n := by
          by_contra hlt
          have hlt' : n < k := Nat.lt_of_not_ge hlt
          exact hn (by rw [hF_zero k n hlt', norm_zero])
        refine ⟨⟨n - k, ?_⟩, Nat.sub_add_cancel hge⟩
        rw [Function.mem_support, Nat.sub_add_cancel hge]
        exact hn
      rw [hshift, ← tsum_mul_right]
      refine Summable.tsum_le_tsum (fun m => ?_)
        ((hsum_rows k).comp_injective (add_left_injective k))
        (hgeom.mul_right _)
      simp only [F, norm_mul, norm_pow, pow_add]
      calc ‖ι (g.coeff k)‖ * ‖ι ((h ^ k).coeff (m + k))‖ * (‖x‖ ^ m * ‖x‖ ^ k)
          ≤ 1 * 1 * (‖x‖ ^ m * ‖x‖ ^ k) := by
            gcongr
            · exact hι _
            · exact hι _
        _ = ‖x‖ ^ m * ‖x‖ ^ k := by ring
    refine summable_prod_of_nonneg (fun _ => norm_nonneg _) |>.mpr ⟨hsum_rows, ?_⟩
    exact Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _) hrow_le
      (hgeom.mul_left _)
  have hF_summable : Summable F := hF_norm_summable.of_norm
  have hcomm : (∑' n : ℕ, ∑' k : ℕ, F (k, n)) = ∑' k : ℕ, ∑' n : ℕ, F (k, n) :=
    Summable.tsum_comm (f := fun k n => F (k, n)) hF_summable
  -- LHS = ∑' n, ∑' k, F(k, n)
  have hLHS : evalSeries ι (g.subst h) x = ∑' n : ℕ, ∑' k : ℕ, F (k, n) := by
    rw [evalSeries]
    congr 1; funext n
    rw [PowerSeries.coeff_subst' hsub g n]
    have hfin : (Function.support fun d => g.coeff d • (h ^ d).coeff n).Finite :=
      PowerSeries.coeff_subst_finite' hsub g n
    rw [finsum_eq_sum _ hfin, map_sum, Finset.sum_mul]
    rw [tsum_eq_sum (s := hfin.toFinset)]
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp [F, smul_eq_mul, map_mul]
    · intro k hk
      rw [hfin.mem_toFinset, Function.mem_support, not_not] at hk
      have h0 : g.coeff k * (h ^ k).coeff n = 0 := by simpa [smul_eq_mul] using hk
      simp [F, ← map_mul, h0]
  -- RHS = ∑' k, ∑' n, F(k, n)
  have hRHS : evalSeries ι g (evalSeries ι h x) = ∑' k : ℕ, ∑' n : ℕ, F (k, n) := by
    rw [evalSeries]
    congr 1; funext k
    rw [← evalSeries_pow ι hι h hx k, evalSeries, ← tsum_mul_left]
    congr 1; funext n
    simp [F, mul_assoc]
  rw [hLHS, hcomm, ← hRHS]

/-- `Gp p`-equivariance of `evalSeries` when `g` fixes `ι(R)`. -/
lemma gal_evalSeries (ι : R →+* ℂ_[p]) (hι : ∀ r : R, ‖ι r‖ ≤ 1)
    (g : Gp p) (hg : ∀ r : R, g • ι r = ι r)
    (f : PowerSeries R) {x : ℂ_[p]} (hx : ‖x‖ < 1) :
    g • evalSeries ι f x = evalSeries ι f (g • x) := by
  let φ : ℂ_[p] →+ ℂ_[p] := (MulSemiringAction.toRingHom (Gp p) ℂ_[p] g).toAddMonoidHom
  have hcont : Continuous φ := continuous_const_smul g
  have hsum := summable_evalSeries ι hι f hx
  change φ (∑' n : ℕ, ι (f.coeff n) * x ^ n) = ∑' n : ℕ, ι (f.coeff n) * (g • x) ^ n
  rw [hsum.map_tsum φ hcont]
  congr 1; funext n
  change g • (ι (f.coeff n) * x ^ n) = ι (f.coeff n) * (g • x) ^ n
  rw [smul_mul', hg, smul_pow']

/-! ### Bivariate power series evaluation on `𝔪_{ℂ_p} × 𝔪_{ℂ_p}` -/

lemma summable_norm_evalMvSeries2 (ι : R →+* ℂ_[p]) (hι : ∀ r : R, ‖ι r‖ ≤ 1)
    (F : MvPowerSeries (Fin 2) R) {x y : ℂ_[p]} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    Summable (fun d : ℕ × ℕ =>
      ‖ι (F.coeff (Finsupp.single 0 d.1 + Finsupp.single 1 d.2)) * x ^ d.1 * y ^ d.2‖) := by
  have hgx := summable_geometric_of_lt_one (norm_nonneg x) hx
  have hgy := summable_geometric_of_lt_one (norm_nonneg y) hy
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun d => ?_)
    (hgx.mul_of_nonneg hgy (fun _ => pow_nonneg (norm_nonneg x) _)
      (fun _ => pow_nonneg (norm_nonneg y) _))
  rw [norm_mul, norm_mul, norm_pow, norm_pow]
  calc ‖ι (F.coeff (Finsupp.single 0 d.1 + Finsupp.single 1 d.2))‖ * ‖x‖ ^ d.1 * ‖y‖ ^ d.2
      ≤ 1 * ‖x‖ ^ d.1 * ‖y‖ ^ d.2 := by gcongr; exact hι _
    _ = ‖x‖ ^ d.1 * ‖y‖ ^ d.2 := by ring

lemma summable_evalMvSeries2 (ι : R →+* ℂ_[p]) (hι : ∀ r : R, ‖ι r‖ ≤ 1)
    (F : MvPowerSeries (Fin 2) R) {x y : ℂ_[p]} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    Summable (fun d : ℕ × ℕ =>
      ι (F.coeff (Finsupp.single 0 d.1 + Finsupp.single 1 d.2)) * x ^ d.1 * y ^ d.2) :=
  (summable_norm_evalMvSeries2 ι hι F hx hy).of_norm

lemma norm_evalMvSeries2_le (ι : R →+* ℂ_[p]) (hι : ∀ r : R, ‖ι r‖ ≤ 1)
    {F : MvPowerSeries (Fin 2) R} (hF0 : F.constantCoeff = 0)
    {x y : ℂ_[p]} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    ‖evalMvSeries2 ι F x y‖ ≤ max ‖x‖ ‖y‖ := by
  have hmax0 : 0 ≤ max ‖x‖ ‖y‖ := le_trans (norm_nonneg x) (le_max_left _ _)
  refine norm_tsum_le_of_forall_le hmax0 (summable_evalMvSeries2 ι hι F hx hy) fun d => ?_
  rcases d with ⟨m, n⟩
  by_cases h0 : m = 0 ∧ n = 0
  · rcases h0 with ⟨rfl, rfl⟩
    simp [MvPowerSeries.coeff_zero_eq_constantCoeff, hF0, hmax0]
  · rw [norm_mul, norm_mul, norm_pow, norm_pow]
    have h1 : ‖ι (F.coeff (Finsupp.single 0 m + Finsupp.single 1 n))‖ * ‖x‖ ^ m * ‖y‖ ^ n ≤
        ‖x‖ ^ m * ‖y‖ ^ n := by
      calc _ ≤ 1 * ‖x‖ ^ m * ‖y‖ ^ n := by gcongr; exact hι _
        _ = ‖x‖ ^ m * ‖y‖ ^ n := by ring
    refine h1.trans ?_
    by_cases hm : 0 < m
    · calc ‖x‖ ^ m * ‖y‖ ^ n ≤ ‖x‖ ^ 1 * 1 :=
            mul_le_mul (pow_le_pow_of_le_one (norm_nonneg x) hx.le hm)
              (pow_le_one₀ (norm_nonneg y) hy.le) (pow_nonneg (norm_nonneg y) n)
              (pow_nonneg (norm_nonneg x) 1)
        _ = ‖x‖ := by ring
        _ ≤ max ‖x‖ ‖y‖ := le_max_left _ _
    · have hn : 0 < n := by omega
      calc ‖x‖ ^ m * ‖y‖ ^ n ≤ 1 * ‖y‖ ^ 1 :=
            mul_le_mul (pow_le_one₀ (norm_nonneg x) hx.le)
              (pow_le_pow_of_le_one (norm_nonneg y) hy.le hn) (pow_nonneg (norm_nonneg y) n)
              zero_le_one
        _ = ‖y‖ := by ring
        _ ≤ max ‖x‖ ‖y‖ := le_max_right _ _

lemma norm_evalMvSeries2_lt_one (ι : R →+* ℂ_[p]) (hι : ∀ r : R, ‖ι r‖ ≤ 1)
    {F : MvPowerSeries (Fin 2) R} (hF0 : F.constantCoeff = 0)
    {x y : ℂ_[p]} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    ‖evalMvSeries2 ι F x y‖ < 1 :=
  lt_of_le_of_lt (norm_evalMvSeries2_le ι hι hF0 hx hy) (max_lt hx hy)

/-- `Gp p`-equivariance of `evalMvSeries2` when `g` fixes `ι(R)`. -/
lemma gal_evalMvSeries2 (ι : R →+* ℂ_[p]) (hι : ∀ r : R, ‖ι r‖ ≤ 1)
    (g : Gp p) (hg : ∀ r : R, g • ι r = ι r)
    (F : MvPowerSeries (Fin 2) R) {x y : ℂ_[p]} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    g • evalMvSeries2 ι F x y = evalMvSeries2 ι F (g • x) (g • y) := by
  let φ : ℂ_[p] →+ ℂ_[p] := (MulSemiringAction.toRingHom (Gp p) ℂ_[p] g).toAddMonoidHom
  have hcont : Continuous φ := continuous_const_smul g
  have hsum := summable_evalMvSeries2 ι hι F hx hy
  change φ (∑' d : ℕ × ℕ, _) = _
  rw [hsum.map_tsum φ hcont]
  congr 1; funext d
  change g • (ι (F.coeff (Finsupp.single 0 d.1 + Finsupp.single 1 d.2)) * x ^ d.1 * y ^ d.2) = _
  rw [smul_mul', smul_mul', hg, smul_pow', smul_pow']

/-- Evaluation of `F.subst ![g₀, g₁]` (for univariate `g₀, g₁` with zero constant term)
at `x ∈ 𝔪_{ℂ_p}` equals `evalMvSeries2 ι F (evalSeries ι g₀ x) (evalSeries ι g₁ x)`. -/
theorem evalSeries_mvSubst2 (ι : R →+* ℂ_[p]) (hι : ∀ r : R, ‖ι r‖ ≤ 1)
    (F : MvPowerSeries (Fin 2) R)
    {g₀ g₁ : PowerSeries R} (hg₀ : g₀.constantCoeff = 0) (hg₁ : g₁.constantCoeff = 0)
    {x : ℂ_[p]} (hx : ‖x‖ < 1) :
    evalSeries ι (F.subst ![g₀, g₁]) x =
      evalMvSeries2 ι F (evalSeries ι g₀ x) (evalSeries ι g₁ x) := by
  let g : Fin 2 → PowerSeries R := ![g₀, g₁]
  have hg_sub : MvPowerSeries.HasSubst g :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun j => by
      fin_cases j
      · exact hg₀
      · exact hg₁
  -- Triple family T((m, k), n) = ι(F.coeff (single 0 m + single 1 k)) * ι((g₀^m * g₁^k).coeff n) * x^n
  let T : (ℕ × ℕ) × ℕ → ℂ_[p] := fun d =>
    ι (F.coeff (Finsupp.single 0 d.1.1 + Finsupp.single 1 d.1.2)) *
      ι ((g₀ ^ d.1.1 * g₁ ^ d.1.2).coeff d.2) * x ^ d.2
  have hT_zero : ∀ m k n : ℕ, n < m + k → T ((m, k), n) = 0 := by
    intro m k n hlt
    have hord0 : (m : ENat) ≤ PowerSeries.order (g₀ ^ m) :=
      PowerSeries.le_order_pow_of_constantCoeff_eq_zero m hg₀
    have hord1 : (k : ENat) ≤ PowerSeries.order (g₁ ^ k) :=
      PowerSeries.le_order_pow_of_constantCoeff_eq_zero k hg₁
    have hord : ((m + k : ℕ) : ENat) ≤ PowerSeries.order (g₀ ^ m * g₁ ^ k) := by
      rw [Nat.cast_add]
      exact (add_le_add hord0 hord1).trans (PowerSeries.le_order_mul _ _)
    have hc0 : (g₀ ^ m * g₁ ^ k).coeff n = 0 :=
      PowerSeries.coeff_of_lt_order _ (lt_of_lt_of_le (Nat.cast_lt.mpr hlt) hord)
    simp [T, hc0]
  have hgeom : Summable (fun n : ℕ => ‖x‖ ^ n) :=
    summable_geometric_of_lt_one (norm_nonneg x) hx
  have hT_rows : ∀ mk : ℕ × ℕ, Summable (fun n : ℕ => ‖T (mk, n)‖) := by
    intro mk
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hgeom
    simp only [T, norm_mul, norm_pow]
    calc ‖ι (F.coeff (Finsupp.single 0 mk.1 + Finsupp.single 1 mk.2))‖ *
          ‖ι ((g₀ ^ mk.1 * g₁ ^ mk.2).coeff n)‖ * ‖x‖ ^ n
        ≤ 1 * 1 * ‖x‖ ^ n := by gcongr <;> exact hι _
      _ = ‖x‖ ^ n := by ring
  have hT_row_le : ∀ mk : ℕ × ℕ,
      ∑' n : ℕ, ‖T (mk, n)‖ ≤ (∑' r : ℕ, ‖x‖ ^ r) * (‖x‖ ^ mk.1 * ‖x‖ ^ mk.2) := by
    intro ⟨m, k⟩
    have hshift : (∑' n : ℕ, ‖T ((m, k), n)‖) = ∑' r : ℕ, ‖T ((m, k), r + (m + k))‖ := by
      refine tsum_eq_tsum_of_ne_zero_bij (fun r => r.1 + (m + k))
        (fun _ _ h => Subtype.ext (add_right_cancel h)) (fun n hn => ?_) (fun _ => rfl)
      rw [Function.mem_support] at hn
      have hge : m + k ≤ n := by
        by_contra hlt
        have hlt' : n < m + k := Nat.lt_of_not_ge hlt
        exact hn (by rw [hT_zero m k n hlt', norm_zero])
      refine ⟨⟨n - (m + k), ?_⟩, Nat.sub_add_cancel hge⟩
      rw [Function.mem_support, Nat.sub_add_cancel hge]
      exact hn
    rw [hshift, ← tsum_mul_right]
    refine Summable.tsum_le_tsum (fun r => ?_)
      ((hT_rows (m, k)).comp_injective (add_left_injective (m + k)))
      (hgeom.mul_right _)
    simp only [T, norm_mul, norm_pow, pow_add]
    calc _ ≤ 1 * 1 * (‖x‖ ^ r * (‖x‖ ^ m * ‖x‖ ^ k)) := by gcongr <;> exact hι _
      _ = ‖x‖ ^ r * (‖x‖ ^ m * ‖x‖ ^ k) := by ring
  have hT_norm_summable : Summable (fun d : (ℕ × ℕ) × ℕ => ‖T d‖) := by
    refine summable_prod_of_nonneg (fun _ => norm_nonneg _) |>.mpr ⟨hT_rows, ?_⟩
    exact Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _) hT_row_le
      ((hgeom.mul_of_nonneg hgeom (fun _ => pow_nonneg (norm_nonneg x) _)
        (fun _ => pow_nonneg (norm_nonneg x) _)).mul_left _)
  have hT_summable : Summable T := hT_norm_summable.of_norm
  have hcomm : (∑' n : ℕ, ∑' mk : ℕ × ℕ, T (mk, n)) = ∑' mk : ℕ × ℕ, ∑' n : ℕ, T (mk, n) :=
    Summable.tsum_comm (f := fun mk n => T (mk, n)) hT_summable
  -- Equivalence (ℕ × ℕ) ≃ (Fin 2 →₀ ℕ)
  let eFin2 : ℕ × ℕ ≃ (Fin 2 →₀ ℕ) :=
    { toFun := fun mk => Finsupp.single 0 mk.1 + Finsupp.single 1 mk.2
      invFun := fun d => (d 0, d 1)
      left_inv := fun ⟨m, k⟩ => by simp
      right_inv := fun d => by ext j; fin_cases j <;> simp }
  have hprod_eq : ∀ mk : ℕ × ℕ,
      ((eFin2 mk).prod fun j e => g j ^ e) = g₀ ^ mk.1 * g₁ ^ mk.2 := by
    intro ⟨m, k⟩
    simp only [eFin2, Equiv.coe_fn_mk]
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (h := fun j e => g j ^ e) (pow_zero _),
      Finsupp.prod_single_index (h := fun j e => g j ^ e) (pow_zero _)]
    rfl
  have hLHS : evalSeries ι (F.subst g) x = ∑' n : ℕ, ∑' mk : ℕ × ℕ, T (mk, n) := by
    rw [evalSeries]
    congr 1; funext n
    change ι ((MvPowerSeries.coeff (Finsupp.single () n)) (F.subst g)) * x ^ n = _
    rw [MvPowerSeries.coeff_subst hg_sub F (Finsupp.single () n)]
    have hfin : (Function.support fun d =>
        F.coeff d • (MvPowerSeries.coeff (Finsupp.single () n)) (d.prod fun s e => g s ^ e)).Finite :=
      MvPowerSeries.coeff_subst_finite hg_sub F (Finsupp.single () n)
    rw [finsum_eq_sum _ hfin, map_sum, Finset.sum_mul]
    rw [← Equiv.tsum_eq eFin2.symm (fun mk => T (mk, n))]
    rw [tsum_eq_sum (s := hfin.toFinset)]
    · refine Finset.sum_congr rfl fun d _ => ?_
      have hde : eFin2 (eFin2.symm d) = d := eFin2.apply_symm_apply d
      have hpe : (d.prod fun j e => g j ^ e) = g₀ ^ d 0 * g₁ ^ d 1 := by
        have h := hprod_eq (eFin2.symm d)
        rwa [hde] at h
      simp only [T, eFin2, Equiv.coe_fn_symm_mk, smul_eq_mul, map_mul]
      rw [show Finsupp.single (0 : Fin 2) (d 0) + Finsupp.single 1 (d 1) = d from hde, ← hpe]
      rfl
    · intro d hd
      rw [hfin.mem_toFinset, Function.mem_support, not_not] at hd
      have hde : eFin2 (eFin2.symm d) = d := eFin2.apply_symm_apply d
      have hpe : (d.prod fun j e => g j ^ e) = g₀ ^ d 0 * g₁ ^ d 1 := by
        have h := hprod_eq (eFin2.symm d)
        rwa [hde] at h
      have h0 : F.coeff d * (g₀ ^ d 0 * g₁ ^ d 1).coeff n = 0 := by
        simpa [smul_eq_mul, ← hpe, PowerSeries.coeff] using hd
      simp only [T, eFin2, Equiv.coe_fn_symm_mk]
      rw [show Finsupp.single (0 : Fin 2) (d 0) + Finsupp.single 1 (d 1) = d from hde,
        ← map_mul, h0, map_zero, zero_mul]
  have hRHS : evalMvSeries2 ι F (evalSeries ι g₀ x) (evalSeries ι g₁ x) =
      ∑' mk : ℕ × ℕ, ∑' n : ℕ, T (mk, n) := by
    rw [evalMvSeries2]
    congr 1; funext ⟨m, k⟩
    rw [← evalSeries_pow ι hι g₀ hx m, ← evalSeries_pow ι hι g₁ hx k,
      mul_assoc, ← evalSeries_mul ι hι _ _ hx, evalSeries, ← tsum_mul_left]
    congr 1; funext n
    simp [T, mul_assoc]
  rw [hLHS, hcomm, ← hRHS]

/-- Symmetry of `evalMvSeries2`: `evalMvSeries2 ι (F.subst ![X 1, X 0]) x y = evalMvSeries2 ι F y x`. -/
lemma evalMvSeries2_swap (ι : R →+* ℂ_[p]) (F : MvPowerSeries (Fin 2) R) (x y : ℂ_[p]) :
    evalMvSeries2 ι (F.subst ![MvPowerSeries.X (R := R) (1 : Fin 2), MvPowerSeries.X 0]) x y =
      evalMvSeries2 ι F y x := by
  have hcoeff : ∀ m n : ℕ,
      (F.subst ![MvPowerSeries.X (R := R) (1 : Fin 2), MvPowerSeries.X 0]).coeff
          (Finsupp.single 0 m + Finsupp.single 1 n) =
        F.coeff (Finsupp.single 0 n + Finsupp.single 1 m) := by
    intro m n
    rw [MvPowerSeries.coeff_subst .X_X]
    rw [finsum_eq_single _ (Finsupp.single 0 n + Finsupp.single 1 m)]
    · have hp : ((Finsupp.single (0 : Fin 2) n + Finsupp.single 1 m).prod
          fun j e => (![MvPowerSeries.X (R := R) (1 : Fin 2), MvPowerSeries.X 0] j) ^ e) =
          MvPowerSeries.X (1 : Fin 2) ^ n * MvPowerSeries.X 0 ^ m := by
        rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
          Finsupp.prod_single_index (h := fun j e =>
            (![MvPowerSeries.X (R := R) (1 : Fin 2), MvPowerSeries.X 0] j) ^ e) (pow_zero _),
          Finsupp.prod_single_index (h := fun j e =>
            (![MvPowerSeries.X (R := R) (1 : Fin 2), MvPowerSeries.X 0] j) ^ e) (pow_zero _)]
        rfl
      rw [hp, mul_comm]
      have hmon : MvPowerSeries.X (R := R) (0 : Fin 2) ^ m * MvPowerSeries.X 1 ^ n =
          MvPowerSeries.monomial (Finsupp.single 0 m + Finsupp.single 1 n) 1 := by
        rw [MvPowerSeries.X, MvPowerSeries.X, MvPowerSeries.monomial_pow, MvPowerSeries.monomial_pow,
          MvPowerSeries.monomial_mul_monomial, one_pow, one_pow, mul_one,
          Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
      rw [hmon, MvPowerSeries.coeff_monomial, ite_eq_left rfl, smul_eq_mul, mul_one]
    · intro d hd
      have hp : (d.prod fun j e =>
          (![MvPowerSeries.X (R := R) (1 : Fin 2), MvPowerSeries.X 0] j) ^ e) =
          MvPowerSeries.monomial (Finsupp.single 0 (d 1) + Finsupp.single 1 (d 0)) 1 := by
        have hd_eq : d = Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) := by
          ext j; fin_cases j <;> simp
        conv_lhs => rw [hd_eq]
        rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
          Finsupp.prod_single_index (h := fun j e =>
            (![MvPowerSeries.X (R := R) (1 : Fin 2), MvPowerSeries.X 0] j) ^ e) (pow_zero _),
          Finsupp.prod_single_index (h := fun j e =>
            (![MvPowerSeries.X (R := R) (1 : Fin 2), MvPowerSeries.X 0] j) ^ e) (pow_zero _)]
        dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [mul_comm, MvPowerSeries.X, MvPowerSeries.X, MvPowerSeries.monomial_pow,
          MvPowerSeries.monomial_pow, MvPowerSeries.monomial_mul_monomial, one_pow, one_pow,
          mul_one, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul,
          mul_one, mul_one]
      rw [hp, MvPowerSeries.coeff_monomial, ite_eq_right, smul_zero]
      intro hEq
      apply hd
      ext j; fin_cases j
      · have := Finsupp.ext_iff.mp hEq 1; simpa using this.symm
      · have := Finsupp.ext_iff.mp hEq 0; simpa using this.symm
  rw [evalMvSeries2, evalMvSeries2, ← Equiv.tsum_eq (Equiv.prodComm ℕ ℕ)]
  congr 1; funext ⟨m, n⟩
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, hcoeff n m]
  ring

end AnalyticEvaluation

/-! ### Section 2: Formal group action on `OpenUnitBall p` and `LTTateModule p f`, and `ltChar` -/

section LubinTateModuleAction

variable {p : ℕ} [hp : ThePrime p]
variable {R : Type*} [CommRing R] {π : R} {q : ℕ} [LubinTateBase R π q]

/-- Formal group addition on `OpenUnitBall p` via `ltFGL R π q`. -/
def ltBallAdd (ι : R →+* ℂ_[p]) (hι : ∀ r : R, ‖ι r‖ ≤ 1)
    (x y : OpenUnitBall p) : OpenUnitBall p :=
  ⟨evalMvSeries2 ι (ltFGL R π q) x.1 y.1,
    norm_evalMvSeries2_lt_one ι hι (ltFGL_constantCoeff (R := R) (π := π) (q := q)) x.2 y.2⟩

/-- Formal group scalar multiplication on `OpenUnitBall p` via `ltEndo R π q a`. -/
def ltBallSmul (ι : R →+* ℂ_[p]) (hι : ∀ r : R, ‖ι r‖ ≤ 1)
    (a : R) (x : OpenUnitBall p) : OpenUnitBall p :=
  ⟨evalSeries ι (ltEndo R π q a) x.1,
    norm_evalSeries_lt_one ι hι (ltEndo_constantCoeff (R := R) (π := π) (q := q) a) x.2⟩

lemma ltBallAdd_comm (ι : R →+* ℂ_[p]) (hι : ∀ r : R, ‖ι r‖ ≤ 1) (x y : OpenUnitBall p) :
    ltBallAdd (π := π) (q := q) ι hι x y = ltBallAdd (π := π) (q := q) ι hι y x := by
  apply Subtype.ext
  change evalMvSeries2 ι (ltFGL R π q) x.1 y.1 = evalMvSeries2 ι (ltFGL R π q) y.1 x.1
  conv_lhs => rw [ltFGL_comm (R := R) (π := π) (q := q)]
  exact evalMvSeries2_swap ι (ltFGL R π q) x.1 y.1

lemma ltBallSmul_zero (ι : R →+* ℂ_[p]) (hι : ∀ r : R, ‖ι r‖ ≤ 1) (x : OpenUnitBall p) :
    (ltBallSmul (π := π) (q := q) ι hι 0 x).1 = 0 := by
  simp [ltBallSmul]

lemma ltBallSmul_one (ι : R →+* ℂ_[p]) (hι : ∀ r : R, ‖ι r‖ ≤ 1) (x : OpenUnitBall p) :
    ltBallSmul (π := π) (q := q) ι hι 1 x = x := by
  apply Subtype.ext
  simp [ltBallSmul]

lemma ltBallSmul_pi (ι : R →+* ℂ_[p]) (hι : ∀ r : R, ‖ι r‖ ≤ 1) (x : OpenUnitBall p) :
    (ltBallSmul (π := π) (q := q) ι hι π x).1 = ι π * x.1 + x.1 ^ q := by
  simp only [ltBallSmul, ltEndo_pi]
  exact evalSeries_ltSeries ι hι π q x.2

lemma ltBallSmul_mul (ι : R →+* ℂ_[p]) (hι : ∀ r : R, ‖ι r‖ ≤ 1)
    (a b : R) (x : OpenUnitBall p) :
    ltBallSmul (π := π) (q := q) ι hι (a * b) x =
      ltBallSmul (π := π) (q := q) ι hι a (ltBallSmul (π := π) (q := q) ι hι b x) := by
  apply Subtype.ext
  simp only [ltBallSmul, ltEndo_mul]
  exact evalSeries_subst ι hι (ltEndo R π q a) (ltEndo_constantCoeff b) x.2

lemma ltBallSmul_add (ι : R →+* ℂ_[p]) (hι : ∀ r : R, ‖ι r‖ ≤ 1)
    (a b : R) (x : OpenUnitBall p) :
    ltBallSmul (π := π) (q := q) ι hι (a + b) x =
      ltBallAdd (π := π) (q := q) ι hι
        (ltBallSmul (π := π) (q := q) ι hι a x) (ltBallSmul (π := π) (q := q) ι hι b x) := by
  apply Subtype.ext
  simp only [ltBallSmul, ltBallAdd, ltEndo_add]
  exact evalSeries_mvSubst2 ι hι (ltFGL R π q) (ltEndo_constantCoeff a) (ltEndo_constantCoeff b) x.2

/-- Every entry `t.seq n` of `t : LTTateModule p f` lies in `OpenUnitBall p` (for `f ≥ 1`). -/
lemma LTTateModule.norm_seq_lt_one {f : ℕ} (hf : 1 ≤ f) (t : LTTateModule p f) (n : ℕ) :
    ‖t.seq n‖ < 1 := by
  have hq : 2 ≤ p ^ f := by
    calc 2 ≤ p := hp.out.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ f := Nat.pow_le_pow_right hp.out.pos hf
  exact norm_lt_one_of_ltIter_eval_eq_zero hq n (t.eval_ltIter_eq_zero n)

/-- Scalar action of `R` on `LTTateModule p f` via `ltEndo R π (p^f) a`, when `ι π = p`. -/
def ltTateSmul {f : ℕ} (hf : 1 ≤ f) [LubinTateBase R π (p ^ f)]
    (ι : R →+* ℂ_[p]) (hι : ∀ r : R, ‖ι r‖ ≤ 1) (hπ : ι π = (p : ℂ_[p]))
    (a : R) (t : LTTateModule p f) : LTTateModule p f where
  seq n := evalSeries ι (ltEndo R π (p ^ f) a) (t.seq n)
  seq_zero := by
    rw [t.seq_zero, evalSeries, tsum_eq_single 0]
    · simp [PowerSeries.coeff_zero_eq_constantCoeff, ltEndo_constantCoeff]
    · intro n hn
      simp [zero_pow hn]
  seq_compat n := by
    have hxn : ‖t.seq (n + 1)‖ < 1 := t.norm_seq_lt_one hf (n + 1)
    have hLHS : (p : ℂ_[p]) * evalSeries ι (ltEndo R π (p ^ f) a) (t.seq (n + 1)) +
        (evalSeries ι (ltEndo R π (p ^ f) a) (t.seq (n + 1))) ^ (p ^ f) =
        evalSeries ι (ltSeries R π (p ^ f))
          (evalSeries ι (ltEndo R π (p ^ f) a) (t.seq (n + 1))) := by
      rw [evalSeries_ltSeries ι hι π (p ^ f)
        (norm_evalSeries_lt_one ι hι (ltEndo_constantCoeff a) hxn), hπ]
    rw [hLHS, ← evalSeries_subst ι hι (ltSeries R π (p ^ f)) (ltEndo_constantCoeff a) hxn,
      ltEndo_commute a, evalSeries_subst ι hι (ltEndo R π (p ^ f) a)
        (ltSeries_constantCoeff (Nat.one_le_pow f p hp.out.pos)) hxn,
      evalSeries_ltSeries ι hι π (p ^ f) hxn, hπ, t.seq_compat n]

lemma ltTateSmul_one {f : ℕ} (hf : 1 ≤ f) [LubinTateBase R π (p ^ f)]
    (ι : R →+* ℂ_[p]) (hι : ∀ r : R, ‖ι r‖ ≤ 1) (hπ : ι π = (p : ℂ_[p]))
    (t : LTTateModule p f) :
    ltTateSmul (π := π) hf ι hι hπ 1 t = t := by
  cases t
  simp [ltTateSmul]

lemma ltTateSmul_mul {f : ℕ} (hf : 1 ≤ f) [LubinTateBase R π (p ^ f)]
    (ι : R →+* ℂ_[p]) (hι : ∀ r : R, ‖ι r‖ ≤ 1) (hπ : ι π = (p : ℂ_[p]))
    (a b : R) (t : LTTateModule p f) :
    ltTateSmul (π := π) hf ι hι hπ (a * b) t =
      ltTateSmul (π := π) hf ι hι hπ a (ltTateSmul (π := π) hf ι hι hπ b t) := by
  cases t with
  | mk seq h0 hcompat =>
    have hnorm : ∀ n, ‖seq n‖ < 1 :=
      LTTateModule.norm_seq_lt_one hf ⟨seq, h0, hcompat⟩
    simp only [ltTateSmul, ltEndo_mul, LTTateModule.mk.injEq]
    funext n
    exact evalSeries_subst ι hι (ltEndo R π (p ^ f) a) (ltEndo_constantCoeff b) (hnorm n)

/-- `G_K`-equivariance of `ltTateSmul`: if `g ∈ Gp p` fixes `ι(R)`, then `g` commutes with
`ltTateSmul a`. -/
lemma galAct_ltTateSmul {f : ℕ} (hf : 1 ≤ f) [LubinTateBase R π (p ^ f)]
    (ι : R →+* ℂ_[p]) (hι : ∀ r : R, ‖ι r‖ ≤ 1) (hπ : ι π = (p : ℂ_[p]))
    (g : Gp p) (hg : ∀ r : R, g • ι r = ι r) (a : R) (t : LTTateModule p f) :
    (ltTateSmul (π := π) hf ι hι hπ a t).galAct g =
      ltTateSmul (π := π) hf ι hι hπ a (t.galAct g) := by
  have hnorm : ∀ n, ‖t.seq n‖ < 1 := t.norm_seq_lt_one hf
  cases t
  simp only [ltTateSmul, LTTateModule.galAct, LTTateModule.mk.injEq]
  funext n
  exact gal_evalSeries ι hι g hg (ltEndo R π (p ^ f) a) (hnorm n)

/-- The Lubin–Tate character `χ_LT : Γ →* Rˣ` associated to a rank-1 generator `t` of
`LTTateModule p f` under a group `Γ` mapping to the stabilizer of `ι(R)` in `Gp p`. -/
def ltChar {Γ : Type*} [Group Γ] (j : Γ →* Gp p)
    {f : ℕ} (hf : 1 ≤ f) [LubinTateBase R π (p ^ f)]
    (ι : R →+* ℂ_[p]) (hι : ∀ r : R, ‖ι r‖ ≤ 1) (hπ : ι π = (p : ℂ_[p]))
    (hj : ∀ (g : Γ) (r : R), j g • ι r = ι r)
    (t : LTTateModule p f)
    (hgen : Function.Bijective (fun a : R => ltTateSmul (π := π) hf ι hι hπ a t)) :
    Γ →* Rˣ := by
  let e : R ≃ LTTateModule p f := Equiv.ofBijective _ hgen
  let χfun : Γ → R := fun g => e.symm (t.galAct (j g))
  have hspec : ∀ g : Γ, ltTateSmul (π := π) hf ι hι hπ (χfun g) t = t.galAct (j g) :=
    fun g => e.apply_symm_apply (t.galAct (j g))
  have hone : χfun 1 = 1 := by
    apply hgen.1
    dsimp only
    rw [hspec 1, ltTateSmul_one, map_one]
    cases t; simp [LTTateModule.galAct]
  have hmul : ∀ g₁ g₂ : Γ, χfun (g₁ * g₂) = χfun g₁ * χfun g₂ := by
    intro g₁ g₂
    apply hgen.1
    dsimp only
    rw [mul_comm (χfun g₁) (χfun g₂), hspec (g₁ * g₂), ltTateSmul_mul, hspec g₁,
      ← galAct_ltTateSmul hf ι hι hπ (j g₁) (hj g₁), hspec g₂, map_mul]
    cases t; simp [LTTateModule.galAct, mul_smul]
  exact
    { toFun := fun g =>
        { val := χfun g
          inv := χfun g⁻¹
          val_inv := by rw [← hmul, mul_inv_cancel, hone]
          inv_val := by rw [← hmul, inv_mul_cancel, hone] }
      map_one' := by ext; exact hone
      map_mul' := fun g₁ g₂ => by ext; exact hmul g₁ g₂ }

lemma ltChar_spec {Γ : Type*} [Group Γ] (j : Γ →* Gp p)
    {f : ℕ} (hf : 1 ≤ f) [LubinTateBase R π (p ^ f)]
    (ι : R →+* ℂ_[p]) (hι : ∀ r : R, ‖ι r‖ ≤ 1) (hπ : ι π = (p : ℂ_[p]))
    (hj : ∀ (g : Γ) (r : R), j g • ι r = ι r)
    (t : LTTateModule p f)
    (hgen : Function.Bijective (fun a : R => ltTateSmul (π := π) hf ι hι hπ a t))
    (g : Γ) :
    ltTateSmul (π := π) hf ι hι hπ (ltChar j hf ι hι hπ hj t hgen g : R) t =
      t.galAct (j g) :=
  (Equiv.ofBijective _ hgen).apply_symm_apply (t.galAct (j g))

end LubinTateModuleAction

/-! ### Section 3: Crystalline Characters, Labelled Hodge–Tate Weights, and `[ghsweights, Lemma 5.1.6(i)]` -/

section CrystallineCharacters

variable {p : ℕ} [hp : ThePrime p]
variable {Γ R : Type*} [Group Γ] [CommRing R] [Algebra ℤ_[p] R] [𝒥 : OverGp Γ p]

/-- The 1-dimensional `R`-representation of `Γ` attached to a character `ψ : Γ →* Rˣ`. -/
def charRep (ψ : Γ →* Rˣ) : Representation R Γ R where
  toFun g := (ψ g : R) • LinearMap.id
  map_one' := by ext; simp
  map_mul' g₁ g₂ := by ext; simp [mul_comm]

@[simp]
lemma charRep_apply (ψ : Γ →* Rˣ) (g : Γ) (x : R) : charRep ψ g x = (ψ g : R) * x := rfl

/-- `ψ : Γ →* Rˣ` admits a unit crystalline period in `(Bmax ⊗[ℤ_[p]] R)ˣ` fixed by
`toGp g ⊗ ψ g` for all `g : Γ`. -/
def HasCrystallineUnitPeriod (ψ : Γ →* Rˣ) : Prop :=
  ∃ u : (Bmax ⊗[ℤ_[p]] R)ˣ,
    ∀ g : Γ, tensorAction Bmax (toGp g) (charRep ψ g) (u : Bmax ⊗[ℤ_[p]] R) = (u : Bmax ⊗[ℤ_[p]] R)

/-- Helper: `tensorAction` for characters is multiplicative in the algebra `Bmax ⊗[ℤ_[p]] R`. -/
private lemma tensorAction_charRep_mul (ψ₁ ψ₂ : Γ →* Rˣ) (g : Γ)
    (x y : Bmax ⊗[ℤ_[p]] R) :
    tensorAction Bmax (toGp g) (charRep (ψ₁ * ψ₂) g) (x * y) =
      tensorAction Bmax (toGp g) (charRep ψ₁ g) x *
        tensorAction Bmax (toGp g) (charRep ψ₂ g) y := by
  induction x with
  | add x₁ x₂ hx₁ hx₂ => simp only [add_mul, map_add, hx₁, hx₂]
  | tmul b₁ r₁ =>
    induction y with
    | add y₁ y₂ hy₁ hy₂ => simp only [mul_add, map_add, hy₁, hy₂]
    | tmul b₂ r₂ =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, tensorAction, TensorProduct.map_tmul,
        DistribSMul.toLinearMap_apply, LinearMap.restrictScalars_apply, charRep_apply,
        MonoidHom.mul_apply, Units.val_mul, smul_mul']
      congr 1
      ring

/-- Helper: multiplying a fixed period by `1 ⊗ r` preserves being fixed. -/
private lemma tensorAction_charRep_mul_one_tmul (ψ : Γ →* Rˣ) (g : Γ)
    (x : Bmax ⊗[ℤ_[p]] R) (r : R) :
    tensorAction Bmax (toGp g) (charRep ψ g) (x * ((1 : Bmax) ⊗ₜ[ℤ_[p]] r)) =
      tensorAction Bmax (toGp g) (charRep ψ g) x * ((1 : Bmax) ⊗ₜ[ℤ_[p]] r) := by
  induction x with
  | add x₁ x₂ hx₁ hx₂ => simp only [add_mul, map_add, hx₁, hx₂]
  | tmul b s =>
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, tensorAction, TensorProduct.map_tmul,
      DistribSMul.toLinearMap_apply, LinearMap.restrictScalars_apply, charRep_apply]
    congr 1
    ring

/-- A character with a unit crystalline period in `(Bmax ⊗[ℤ_[p]] R)ˣ` is crystalline. -/
theorem HasCrystallineUnitPeriod.isCrystalline {ψ : Γ →* Rˣ}
    (h : HasCrystallineUnitPeriod ψ) : IsCrystalline (charRep ψ) := by
  obtain ⟨u, hu⟩ := h
  refine isAdmissible_of_one_tmul_mem_span fun r => ?_
  have hsmul_mul : ∀ (z : Bmax ⊗[ℤ_[p]] R) (b : Bmax) (s : R),
      z * (b ⊗ₜ[ℤ_[p]] s) = b • (z * ((1 : Bmax) ⊗ₜ[ℤ_[p]] s)) := by
    intro z b s
    induction z with
    | add z₁ z₂ hz₁ hz₂ => simp only [add_mul, smul_add, hz₁, hz₂]
    | tmul c t =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, TensorProduct.smul_tmul',
        smul_eq_mul, mul_comm b c]
  have hmem_mul : ∀ y : Bmax ⊗[ℤ_[p]] R,
      (u : Bmax ⊗[ℤ_[p]] R) * y ∈ Submodule.span Bmax (fixedPeriods (charRep ψ) Bmax ⊤) := by
    intro y
    induction y with
    | add y₁ y₂ hy₁ hy₂ => rw [mul_add]; exact Submodule.add_mem _ hy₁ hy₂
    | tmul b s =>
      rw [hsmul_mul]
      refine Submodule.smul_mem _ b (Submodule.subset_span ?_)
      rw [mem_fixedPeriods_iff]
      refine Eventually.of_forall fun g => ?_
      rw [tensorAction_charRep_mul_one_tmul, hu g]
  have heq : ((1 : Bmax) ⊗ₜ[ℤ_[p]] r) =
      (u : Bmax ⊗[ℤ_[p]] R) * ((u⁻¹ : (Bmax ⊗[ℤ_[p]] R)ˣ) * ((1 : Bmax) ⊗ₜ[ℤ_[p]] r)) := by
    rw [← mul_assoc, Units.mul_inv, one_mul]
  rw [heq]
  exact hmem_mul _

lemma HasCrystallineUnitPeriod.one : HasCrystallineUnitPeriod (1 : Γ →* Rˣ) :=
  ⟨1, fun g => by
    rw [Units.val_one, Algebra.TensorProduct.one_def]
    simp [tensorAction, charRep_apply]⟩

lemma HasCrystallineUnitPeriod.mul {ψ₁ ψ₂ : Γ →* Rˣ}
    (h₁ : HasCrystallineUnitPeriod ψ₁) (h₂ : HasCrystallineUnitPeriod ψ₂) :
    HasCrystallineUnitPeriod (ψ₁ * ψ₂) := by
  obtain ⟨u₁, hu₁⟩ := h₁
  obtain ⟨u₂, hu₂⟩ := h₂
  refine ⟨u₁ * u₂, fun g => ?_⟩
  rw [Units.val_mul, tensorAction_charRep_mul, hu₁ g, hu₂ g]

lemma HasCrystallineUnitPeriod.inv {ψ : Γ →* Rˣ}
    (h : HasCrystallineUnitPeriod ψ) : HasCrystallineUnitPeriod ψ⁻¹ := by
  obtain ⟨u, hu⟩ := h
  refine ⟨u⁻¹, fun g => ?_⟩
  have h1 : tensorAction Bmax (toGp g) (charRep (ψ * ψ⁻¹) g)
      ((u : Bmax ⊗[ℤ_[p]] R) * (u⁻¹ : (Bmax ⊗[ℤ_[p]] R)ˣ)) = 1 := by
    have hψ1 : ψ * ψ⁻¹ = 1 := by ext x; simp
    rw [hψ1, Units.mul_inv, Algebra.TensorProduct.one_def]
    simp [tensorAction, charRep_apply]
  rw [tensorAction_charRep_mul, hu g] at h1
  have h2 := congrArg (fun z : Bmax ⊗[ℤ_[p]] R => ((u⁻¹ : (Bmax ⊗[ℤ_[p]] R)ˣ) : Bmax ⊗[ℤ_[p]] R) * z) h1
  simpa [← mul_assoc] using h2

lemma HasCrystallineUnitPeriod.zpow {ψ : Γ →* Rˣ}
    (h : HasCrystallineUnitPeriod ψ) (k : ℤ) : HasCrystallineUnitPeriod (ψ ^ k) := by
  induction k using Int.induction_on with
  | zero =>
    have h0 : ψ ^ (0 : ℤ) = 1 := by ext g; simp
    rw [h0]
    exact HasCrystallineUnitPeriod.one
  | succ n ih =>
    have hs : ψ ^ ((n : ℤ) + 1) = ψ ^ (n : ℤ) * ψ := by ext g; simp [zpow_add_one]
    rw [hs]
    exact ih.mul h
  | pred n ih =>
    have hp' : ψ ^ (-(n : ℤ) - 1) = ψ ^ (-(n : ℤ)) * ψ⁻¹ := by ext g; simp [zpow_sub_one]
    rw [hp']
    exact ih.mul h.inv

lemma HasCrystallineUnitPeriod.finset_prod {ι : Type*} (s : Finset ι)
    (ψ : ι → Γ →* Rˣ) (h : ∀ i ∈ s, HasCrystallineUnitPeriod (ψ i)) :
    HasCrystallineUnitPeriod (∏ i ∈ s, ψ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HasCrystallineUnitPeriod.one (Γ := Γ) (R := R)
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-! ### Labelled Hodge–Tate weights for 1-dimensional characters -/

/-- A character `ψ : Γ →* Rˣ` has Hodge–Tate weight `w : ℤ` at `γ : R →ₐ[ℤ_[p]] ℂ_[p]`
witnessed by a nonzero `c ∈ ℂ_[p]` with `γ(ψ g) * c = χ(g)^(-w) • (toGp g • c)` near `1`
(together with `γ` being fixed by `toGp g` near `1`, automatic when `R` is algebraic over `ℤ_[p]`). -/
def HasHTWeightAt (ψ : Γ →* Rˣ) (γ : R →ₐ[ℤ_[p]] ℂ_[p]) (w : ℤ) : Prop :=
  (∀ x : R, ∀ᶠ g : Γ in nearOne Γ, toGp g • γ x = γ x) ∧
  ∃ c : ℂ_[p], c ≠ 0 ∧
    ∀ᶠ g : Γ in nearOne Γ,
      γ (ψ g : R) * c = ((χ g ^ (-w) : ℤ_[p]ˣ) : ℤ_[p]) • (toGp g • c)

/-- `HasHTWeightAt ψ γ w` implies `New.Period.HasJumps (charRep ψ) γ {w}`. -/
theorem HasHTWeightAt.hasJumps {ψ : Γ →* Rˣ} {γ : R →ₐ[ℤ_[p]] ℂ_[p]} {w : ℤ}
    (h : HasHTWeightAt ψ γ w) :
    HasJumps (charRep ψ) γ {w} := by
  rcases h with ⟨hfix, c, hc0, hc⟩
  let f₀ : R →ₛₗ[RingHomClass.toRingHom γ] ℂ_[p] :=
    { toFun := fun x => c * γ x
      map_add' := fun x y => by rw [map_add, mul_add]
      map_smul' := fun r x => by
        change c * γ (r * x) = γ r * (c * γ x)
        rw [map_mul]
        ring }
  let basisEquiv : (R →ₛₗ[RingHomClass.toRingHom γ] ℂ_[p]) ≃ₗ[ℂ_[p]] (Unit → ℂ_[p]) :=
    { toFun := fun f _ => c⁻¹ * f 1
      invFun := fun v => v () • f₀
      map_add' := fun f₁ f₂ => by ext ⟨⟩; simp [LinearMap.add_apply, mul_add]
      map_smul' := fun a f => by
        ext ⟨⟩
        simp only [LinearMap.smul_apply, smul_eq_mul, Pi.smul_apply, RingHom.id_apply]
        ring
      left_inv := fun f => by
        apply LinearMap.ext; intro x
        have hfx : f x = γ x * f 1 := by
          have := f.map_smul' x (1 : R)
          simpa [smul_eq_mul] using this
        change (c⁻¹ * f 1) * (c * γ x) = f x
        rw [hfx]
        field_simp [hc0]
      right_inv := fun v => by
        ext ⟨⟩
        change c⁻¹ * (v () * (c * γ 1)) = v ()
        rw [map_one, mul_one]
        field_simp [hc0] }
  let b : Module.Basis Unit ℂ_[p] (R →ₛₗ[RingHomClass.toRingHom γ] ℂ_[p]) :=
    Module.Basis.ofEquivFun basisEquiv
  have hb_apply : b () = f₀ := by
    apply basisEquiv.injective
    ext ⟨⟩
    have h1 : basisEquiv (b ()) () = 1 := by
      simp [b]
    rw [h1]
    change (1 : ℂ_[p]) = c⁻¹ * (c * γ 1)
    rw [map_one, mul_one, inv_mul_cancel₀ hc0]
  have hf₀_mem : f₀ ∈ hodgeTateMaps (charRep ψ) γ w := by
    intro x
    filter_upwards [hc, hfix x] with g hcg hgx
    change c * γ ((ψ g : R) * x) = ((χ g ^ (-w) : ℤ_[p]ˣ) : ℤ_[p]) • (toGp g • (c * γ x))
    rw [map_mul, smul_mul', hgx]
    calc c * (γ (ψ g : R) * γ x) = (γ (ψ g : R) * c) * γ x := by ring
      _ = (((χ g ^ (-w) : ℤ_[p]ˣ) : ℤ_[p]) • (toGp g • c)) * γ x := by rw [hcg]
      _ = ((χ g ^ (-w) : ℤ_[p]ˣ) : ℤ_[p]) • (toGp g • c * γ x) := by rw [smul_mul_assoc]
  have hj := hasJumps_of_basis (ρ := charRep ψ) (γ := γ) (u := fun _ : Unit => w) (b := b)
    (fun u => by cases u; rw [hb_apply]; exact hf₀_mem)
  simpa using hj

lemma HasHTWeightAt.one {γ : R →ₐ[ℤ_[p]] ℂ_[p]}
    (hfix : ∀ x : R, ∀ᶠ g : Γ in nearOne Γ, toGp g • γ x = γ x) :
    HasHTWeightAt (1 : Γ →* Rˣ) γ 0 :=
  ⟨hfix, 1, one_ne_zero, Eventually.of_forall fun g => by simp⟩

lemma HasHTWeightAt.mul {ψ₁ ψ₂ : Γ →* Rˣ} {γ : R →ₐ[ℤ_[p]] ℂ_[p]} {w₁ w₂ : ℤ}
    (h₁ : HasHTWeightAt ψ₁ γ w₁) (h₂ : HasHTWeightAt ψ₂ γ w₂) :
    HasHTWeightAt (ψ₁ * ψ₂) γ (w₁ + w₂) := by
  rcases h₁ with ⟨hfix, c₁, hc₁0, hc₁⟩
  rcases h₂ with ⟨_, c₂, hc₂0, hc₂⟩
  refine ⟨hfix, c₁ * c₂, mul_ne_zero hc₁0 hc₂0, ?_⟩
  filter_upwards [hc₁, hc₂] with g hg₁ hg₂
  simp only [MonoidHom.mul_apply, Units.val_mul, map_mul, smul_mul', neg_add, zpow_add]
  calc γ (ψ₁ g : R) * γ (ψ₂ g : R) * (c₁ * c₂)
      = (γ (ψ₁ g : R) * c₁) * (γ (ψ₂ g : R) * c₂) := by ring
    _ = (((χ g ^ (-w₁) : ℤ_[p]ˣ) : ℤ_[p]) • (toGp g • c₁)) *
        (((χ g ^ (-w₂) : ℤ_[p]ˣ) : ℤ_[p]) • (toGp g • c₂)) := by rw [hg₁, hg₂]
    _ = (((χ g ^ (-w₁) * χ g ^ (-w₂) : ℤ_[p]ˣ) : ℤ_[p])) • (toGp g • c₁ * toGp g • c₂) := by
        simp [Algebra.smul_def, mul_assoc, mul_left_comm]

lemma HasHTWeightAt.inv {ψ : Γ →* Rˣ} {γ : R →ₐ[ℤ_[p]] ℂ_[p]} {w : ℤ}
    (h : HasHTWeightAt ψ γ w) : HasHTWeightAt ψ⁻¹ γ (-w) := by
  rcases h with ⟨hfix, c, hc0, hc⟩
  refine ⟨hfix, c⁻¹, inv_ne_zero hc0, ?_⟩
  filter_upwards [hc] with g hg
  have hgc0 : toGp g • c ≠ 0 := by
    intro h0
    have := congrArg (fun z => (toGp g)⁻¹ • z) h0
    simp [hc0] at this
  have hγu : γ (ψ g : R) * γ ((ψ g)⁻¹ : Rˣ) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have hχu : ((χ g ^ (-w) : ℤ_[p]ˣ) : ℤ_[p]) • ((χ g ^ w : ℤ_[p]ˣ) : ℤ_[p]) • (toGp g • c) =
      toGp g • c := by
    rw [← mul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, one_smul]
  have hinv_smul : toGp g • c⁻¹ = (toGp g • c)⁻¹ := by
    have hmul1 : (toGp g • c) * (toGp g • c⁻¹) = 1 := by
      rw [← smul_mul', mul_inv_cancel₀ hc0, smul_one]
    exact eq_inv_of_mul_eq_one_right hmul1
  rw [MonoidHom.inv_apply, neg_neg, hinv_smul]
  -- Multiply both sides by γ(ψ g) * (toGp g • c) * c
  have hγ0 : γ (ψ g : R) ≠ 0 := left_ne_zero_of_mul_eq_one hγu
  apply mul_left_cancel₀ hγ0
  apply mul_right_cancel₀ hc0
  apply mul_right_cancel₀ hgc0
  have hL : γ (ψ g : R) * (γ ((ψ g)⁻¹ : Rˣ) * c⁻¹) * c * (toGp g • c) = toGp g • c := by
    calc γ (ψ g : R) * (γ ((ψ g)⁻¹ : Rˣ) * c⁻¹) * c * (toGp g • c)
        = (γ (ψ g : R) * γ ((ψ g)⁻¹ : Rˣ)) * (c⁻¹ * c) * (toGp g • c) := by ring
      _ = 1 * 1 * (toGp g • c) := by rw [hγu, inv_mul_cancel₀ hc0]
      _ = toGp g • c := by ring
  have hR : γ (ψ g : R) * (((χ g ^ w : ℤ_[p]ˣ) : ℤ_[p]) • (toGp g • c)⁻¹) * c * (toGp g • c) =
      toGp g • c := by
    calc γ (ψ g : R) * (((χ g ^ w : ℤ_[p]ˣ) : ℤ_[p]) • (toGp g • c)⁻¹) * c * (toGp g • c)
        = ((χ g ^ w : ℤ_[p]ˣ) : ℤ_[p]) • ((γ (ψ g : R) * c) * ((toGp g • c)⁻¹ * (toGp g • c))) := by
          simp [Algebra.smul_def]; ring
      _ = ((χ g ^ w : ℤ_[p]ˣ) : ℤ_[p]) •
          ((((χ g ^ (-w) : ℤ_[p]ˣ) : ℤ_[p]) • (toGp g • c)) * 1) := by
          rw [hg, inv_mul_cancel₀ hgc0]
      _ = toGp g • c := by
          rw [mul_one, ← mul_smul, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero,
            Units.val_one, one_smul]
  rw [hL, hR]

lemma HasHTWeightAt.zpow {ψ : Γ →* Rˣ} {γ : R →ₐ[ℤ_[p]] ℂ_[p]} {w : ℤ}
    (h : HasHTWeightAt ψ γ w) (k : ℤ) : HasHTWeightAt (ψ ^ k) γ (k * w) := by
  induction k using Int.induction_on with
  | zero =>
    have h0 : ψ ^ (0 : ℤ) = 1 := by ext g; simp
    rw [h0, zero_mul]
    exact HasHTWeightAt.one h.1
  | succ n ih =>
    have hs : ψ ^ ((n : ℤ) + 1) = ψ ^ (n : ℤ) * ψ := by ext g; simp [zpow_add_one]
    rw [hs, add_mul, one_mul]
    exact ih.mul h
  | pred n ih =>
    have hp' : ψ ^ (-(n : ℤ) - 1) = ψ ^ (-(n : ℤ)) * ψ⁻¹ := by ext g; simp [zpow_sub_one]
    rw [hp', sub_mul, one_mul, sub_eq_add_neg]
    exact ih.mul h.inv

lemma HasHTWeightAt.finset_prod {ι : Type*} (s : Finset ι)
    (ψ : ι → Γ →* Rˣ) {γ : R →ₐ[ℤ_[p]] ℂ_[p]}
    (hfix : ∀ x : R, ∀ᶠ g : Γ in nearOne Γ, toGp g • γ x = γ x)
    (w : ι → ℤ) (h : ∀ i ∈ s, HasHTWeightAt (ψ i) γ (w i)) :
    HasHTWeightAt (∏ i ∈ s, ψ i) γ (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HasHTWeightAt.one hfix
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-! ### Prescribed-weight crystalline character existence (`[ghsweights, Lemma 5.1.6(i)]`) -/

/-- **Prescribed-weight crystalline character existence** (`[ghsweights, Lemma 5.1.6(i)]`):
Given a finite family of embeddings `emb : ι → (R →ₐ[ℤ_[p]] ℂ_[p])` and basis Lubin–Tate
crystalline characters `ψ_basis : ι → Γ →* Rˣ` such that each `ψ_basis i` admits a unit
crystalline period and has labelled Hodge–Tate weights `1` at `emb i` and `0` at `emb j` (`j ≠ i`),
then for any prescribed integer weights `a : ι → ℤ`, there exists a crystalline character
`ψ : Γ →* Rˣ` (`ψ = ∏ i, ψ_basis i ^ a i`) with labelled Hodge–Tate jumps `{a j}` at every `emb j`. -/
theorem exists_prescribed_weight_crystalline_char
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (emb : ι → (R →ₐ[ℤ_[p]] ℂ_[p]))
    (hfix : ∀ (j : ι) (x : R), ∀ᶠ g : Γ in nearOne Γ, toGp g • emb j x = emb j x)
    (ψ_basis : ι → Γ →* Rˣ)
    (hperiod : ∀ i : ι, HasCrystallineUnitPeriod (ψ_basis i))
    (hweights : ∀ i j : ι, HasHTWeightAt (ψ_basis i) (emb j) (if i = j then 1 else 0))
    (a : ι → ℤ) :
    ∃ ψ : Γ →* Rˣ,
      IsCrystalline (charRep ψ) ∧
      ∀ j : ι, HasJumps (charRep ψ) (emb j) {a j} := by
  refine ⟨∏ i : ι, ψ_basis i ^ a i, ?_, fun j => ?_⟩
  · exact (HasCrystallineUnitPeriod.finset_prod Finset.univ (fun i => ψ_basis i ^ a i)
      (fun i _ => (hperiod i).zpow (a i))).isCrystalline
  · have hwt := HasHTWeightAt.finset_prod Finset.univ (fun i => ψ_basis i ^ a i)
      (hfix j) (fun i => a i * if i = j then 1 else 0)
      (fun i _ => (hweights i j).zpow (a i))
    have hsum : (∑ i : ι, a i * if i = j then (1 : ℤ) else 0) = a j := by
      simp [Finset.sum_ite_eq']
    rw [hsum] at hwt
    exact hwt.hasJumps

/-- **`ℤ_[p]` instantiation** of `[ghsweights, Lemma 5.1.6(i)]`:
Over `ℤ_[p]`, for any prescribed integer weight `w : ℤ`, the character `χ ^ (-w) : Γ →* ℤ_[p]ˣ`
is crystalline (`IsCrystalline`) and has Hodge–Tate jump `{w}` (`HasJumps`). -/
theorem exists_prescribed_weight_crystalline_char_Zp (w : ℤ) :
    ∃ ψ : Γ →* ℤ_[p]ˣ,
      IsCrystalline (charRep ψ) ∧
      HasJumps (charRep ψ) (Algebra.ofId ℤ_[p] ℂ_[p]) {w} := by
  -- Use `χ ^ (-1)` as the weight-1 basis character, with unit crystalline period from `exists_tPeriod`.
  have hperiod_base : HasCrystallineUnitPeriod ((χ (Γ := Γ))⁻¹) := by
    obtain ⟨τ, h_assoc, _, h_gal⟩ := exists_tPeriod (p := p)
    have h_mu_unit : IsUnit (algebraMap Ainf Bmax mu) := by
      simpa only [one_smul] using isUnit_smul_of_dvd_mu (1 : FrobGal) (dvd_refl mu)
    obtain ⟨u, hu⟩ : IsUnit (algebraMap Amax Bmax τ) := by
      refine (h_assoc.map (algebraMap Amax Bmax)).isUnit ?_
      rw [map_mul, map_natCast, ← IsScalarTower.algebraMap_apply, ← Bmax.coe_pUnit]
      exact h_mu_unit.mul Bmax.pUnit.isUnit
    let e : Bmax ≃ₐ[Bmax] Bmax ⊗[ℤ_[p]] ℤ_[p] :=
      (Algebra.TensorProduct.rid ℤ_[p] Bmax Bmax).symm
    let uT : (Bmax ⊗[ℤ_[p]] ℤ_[p])ˣ := Units.map e.toRingHom.toMonoidHom u
    refine ⟨uT, fun g => ?_⟩
    have hgu : toGp g • (u : Bmax) = (χ g : ℤ_[p]) • (u : Bmax) := by
      rw [hu]
      have h1 := congrArg (algebraMap Amax Bmax) (h_gal (toGp g))
      have h2 : toGp g • algebraMap Amax Bmax τ = algebraMap Amax Bmax (toGp g • τ) := by
        rw [Algebra.algebraMap_eq_smul_one, smul_distrib_smul, smul_one,
          ← Algebra.algebraMap_eq_smul_one]
      rw [h2, h1, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, ← Algebra.smul_def]
      rfl
    change tensorAction Bmax (toGp g) (charRep (χ (Γ := Γ))⁻¹ g) ((u : Bmax) ⊗ₜ[ℤ_[p]] (1 : ℤ_[p])) =
      (u : Bmax) ⊗ₜ[ℤ_[p]] (1 : ℤ_[p])
    simp only [tensorAction, TensorProduct.map_tmul, DistribSMul.toLinearMap_apply,
      LinearMap.restrictScalars_apply, charRep_apply, MonoidHom.inv_apply, mul_one, hgu,
      TensorProduct.smul_tmul, smul_eq_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hwt_base : HasHTWeightAt ((χ (Γ := Γ))⁻¹) (Algebra.ofId ℤ_[p] ℂ_[p]) 1 := by
    refine ⟨fun x => Eventually.of_forall fun g => ?_, 1, one_ne_zero, Eventually.of_forall fun g => ?_⟩
    · simp [Algebra.ofId_apply]
    · simp only [MonoidHom.inv_apply, mul_one, smul_one, zpow_neg_one, Algebra.ofId_apply,
        Algebra.smul_def]
  have hres := exists_prescribed_weight_crystalline_char (Γ := Γ) (R := ℤ_[p]) (ι := Unit)
    (fun _ => Algebra.ofId ℤ_[p] ℂ_[p])
    (fun _ x => Eventually.of_forall fun g => by simp [Algebra.ofId_apply])
    (fun _ => (χ (Γ := Γ))⁻¹)
    (fun _ => hperiod_base)
    (fun _ _ => by simpa using hwt_base)
    (fun _ => w)
  obtain ⟨ψ, hcrys, hj⟩ := hres
  exact ⟨ψ, hcrys, hj ()⟩

end CrystallineCharacters

end New.Congruences.FontaineLaffaille
