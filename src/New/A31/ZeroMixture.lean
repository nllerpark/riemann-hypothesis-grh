-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import New.A30.SharpBudget

/-! Positive portfolios of the actual prime remainder. All cutoffs are
taken after fixing the finite portfolio. -/
noncomputable section
namespace TrackA31
open New Complex Filter Finset MeasureTheory Topology
open scoped Classical

/-- The two Poincaré inequalities on each original datum. -/
def RawFive := ∀ (P : Parameters) (D : Data P), D.RawSupply (5/D.b^4)

private lemma polar_add {E F : ℝ → ℝ} {r t : ℂ → ℂ}
    (h : IsPolar E r) (k : IsPolar F t) :
    IsPolar (fun v ↦ E v + F v) (fun s ↦ r s + t s) := by
  obtain ⟨he,C,A,ha,hec,hA,hra⟩ := h
  obtain ⟨hf,D,B,hb,hfd,hB,hrb⟩ := k
  refine ⟨he.add hf,C+D,fun s ↦ A s+B s,ha.add hb,?_,?_,?_⟩
  · intro v hv
    grw [abs_add_le,hec v hv,hfd v hv,add_mul]
  · intro s hs
    dsimp only
    rw [hA s hs,hB s hs,← integral_add (integrableOn_laplace_of_abs_le he hec hs)
                                          (integrableOn_laplace_of_abs_le hf hfd hs)]
    simp [add_mul]
  · intro s hs
    simpa only [mul_add] using (hra s hs).add (hrb s hs)

private lemma polar_mul {E : ℝ → ℝ} {r : ℂ → ℂ} (a : ℝ) (h : IsPolar E r) :
    IsPolar (fun v ↦ a*E v) (fun s ↦ (a:ℂ)*r s) := by
  obtain ⟨he,C,A,ha,hec,hA,hra⟩ := h
  refine ⟨measurable_const.mul he,|a| * C,fun s ↦ (a:ℂ)*A s,(by fun_prop : Meromorphic (fun _ : ℂ ↦ (a:ℂ))).mul ha,?_,?_,?_⟩
  · intro v hv
    rw [abs_mul,mul_assoc]
    gcongr
    exact hec v hv
  · intro s hs
    dsimp only
    rw [hA s hs,← integral_const_mul]
    simp [mul_assoc]
  · intro s hs
    convert (hra s hs).const_mul (a:ℂ) using 2 with z
    ring

private lemma polar_zero : IsPolar (fun _ ↦ 0) (fun _ ↦ 0) := by
  exact ⟨measurable_const,0,fun _ ↦ 0,by fun_prop,by simp,by simp,by simp⟩

lemma polar_weighted_sum {ι : Type*} (I : Finset ι) (w : ι → ℝ)
    {E : ι → ℝ → ℝ} {r : ι → ℂ → ℂ} (h : ∀ i ∈ I, IsPolar (E i) (r i)) :
    IsPolar (fun v ↦ ∑ i ∈ I, w i*E i v) (fun s ↦ ∑ i ∈ I, (w i:ℂ)*r i s) := by
  induction I using Finset.induction_on with
  | empty => simpa using polar_zero
  | @insert i I hi ih =>
    simp only [forall_mem_insert, sum_insert hi] at h ⊢
    exact polar_add (polar_mul _ h.1) (ih h.2)

/-- Sum of analytic zero orders of the entire Dirichlet functions at the base level. -/
def baseOrders (q : ℕ) [NeZero q] (s : ℂ) : ℝ :=
  ∑ χ : DirichletCharacter ℂ q, (analyticOrderNatAt (entireL χ) s : ℝ)

/-- The identical count after twisting each base character by this prime. -/
def twistedOrders (q : ℕ) [NeZero q] (d : Nat.Primes) (s : ℂ) : ℝ :=
  ∑ χ : DirichletCharacter ℂ q, (analyticOrderNatAt (entireL (quadTwist χ d)) s : ℝ)

lemma polar_orderDifference (q : ℕ) [NeZero q] (d : Nat.Primes) (hd : d.val % 8 = 7)
    (hcop : q.Coprime d.val) :
    IsPolar (fun v ↦ primeRemainder d.val q v.exp)
      (fun s ↦ ((baseOrders q s - twistedOrders q d s:ℝ):ℂ) / q.totient / (s*(1-s))) := by
  simpa [baseOrders,twistedOrders, sum_sub_distrib] using isPolar_primeRemainder hd hcop

lemma baseOrders_zero_of_one_le (q : ℕ) [NeZero q] {s : ℂ} (hs : 1 ≤ s.re) :
    baseOrders q s = 0 := by
  apply sum_eq_zero; intro χ _
  simp [(analyticOrderNatAt_entireL_eq_zero_iff χ s).2 (entireL_ne_zero χ hs)]

lemma twistedOrders_zero_of_one_le (q : ℕ) [NeZero q] (d : Nat.Primes) {s : ℂ} (hs : 1 ≤ s.re) :
    twistedOrders q d s = 0 := by
  apply sum_eq_zero; intro χ _
  simp [(analyticOrderNatAt_entireL_eq_zero_iff _ s).2 (entireL_ne_zero _ hs)]

/-- The coefficient may be absorbed separately for each fixed prime. There
is no uniform starting scale over an infinite prime family. -/
lemma sharp_prime_exp_bound_of_raw (raw : RawFive) {q : ℕ} [NeZero q] (hq : 18480 ∣ q) (d : Nat.Primes)
    (hd : d.val ≡ q/2-1 [MOD q]) {β : ℝ} (hβ : 1/2 < β) :
    ∀ᶠ v : ℝ in atTop, primeRemainder d.val q v.exp ≤ Real.exp ((β-1)*v) := by
  let P : Parameters :=
    { q₀ := q, d := d.val, dvd_q₀ := hq, d_prime := d.property,
      q₀_dvd_and_not_dvd := dvd_two_mul_succ_and_not_dvd_succ (NeZero.pos q) (by omega) hd }
  let a := min ((β-1/2)/6) (1/200:ℝ)
  have ha : 0 < a := lt_min (by linarith) (by norm_num)
  have haa : a < 1/100 := (min_le_right _ _).trans_lt (by norm_num)
  have hex : 6*a ≤ β-1/2 := by linarith only [min_le_left ((β-1/2)/6) (1/200:ℝ)]
  have h := TrackA30.Sharp.primeRemainder_of_five raw P ha le_rfl haa
  have hc : ∀ᶠ y : ℝ in atTop, (401/200:ℝ)*q.totient ≤ y^a :=
    (tendsto_rpow_atTop ha).eventually_ge_atTop _
  have hb : ∀ᶠ y : ℝ in atTop, primeRemainder d.val q y ≤ y^(β-1) := by
    filter_upwards [h,hc,eventually_ge_atTop (1:ℝ)] with y hy hcy hy1
    have hpos : 0 < y := zero_lt_one.trans_le hy1
    calc _ ≤ ((401/200:ℝ)*q.totient)*y^(-1/2+4*a+a) := hy
         _ ≤ y^a*y^(-1/2+4*a+a) := mul_le_mul_of_nonneg_right hcy (Real.rpow_nonneg hpos.le _)
         _ = y^(a+(-1/2+4*a+a)) := (Real.rpow_add hpos _ _).symm
         _ ≤ y^(β-1) := Real.rpow_le_rpow_of_exponent_le hy1 (by linarith)
  filter_upwards [Real.tendsto_exp_atTop.eventually hb] with v hv
  simpa only [Real.exp_mul, mul_comm (β-1) v] using hv

/-- A convex portfolio with a nonnegative residual order at every real
ordinate forces equality of the twisted and untwisted orders throughout
the half-plane. Twists may share zeros with the base. -/
theorem primePortfolio_order_rigidity_of_raw (raw : RawFive) {q : ℕ} [NeZero q] (hq : 18480 ∣ q)
    (I : Finset Nat.Primes) (w : Nat.Primes → ℝ)
    (hc : ∀ d ∈ I, d.val ≡ q/2-1 [MOD q])
    (hmod : ∀ d ∈ I, d.val % 8 = 7 ∧ q.Coprime d.val)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hone : ∑ d ∈ I, w d = 1)
    {β : ℝ} (hβ : 1/2 < β)
    (hreal : ∀ x : ℝ, β < x → x < 1 →
      ∑ d ∈ I, w d * twistedOrders q d x ≤ baseOrders q x)
    {ρ : ℂ} (hρ : β < ρ.re) :
    ∑ d ∈ I, w d * twistedOrders q d ρ = baseOrders q ρ := by
  let mass (s : ℂ) : ℝ := baseOrders q s - ∑ d ∈ I, w d * twistedOrders q d s
  let E (v : ℝ) : ℝ := ∑ d ∈ I, w d * primeRemainder d.val q v.exp
  let r (s : ℂ) : ℂ := (mass s : ℂ) / q.totient / (s*(1-s))
  have hp : IsPolar E r := by
    have hp' := polar_weighted_sum I w fun d hd ↦ polar_orderDifference q d
      (hmod d hd).1 (hmod d hd).2
    convert hp' using 1
    funext s
    simp only [r, mass, Complex.ofReal_sub,Complex.ofReal_sum,Complex.ofReal_mul]
    simp_rw [← mul_div_assoc, mul_sub]
    rw [← sum_div, ← sum_div, sum_sub_distrib, ← sum_mul]
    have hc1 : ∑ d ∈ I, (w d:ℂ) = 1 := by exact_mod_cast hone
    rw [hc1,one_mul]
  have hE : ∀ᶠ v : ℝ in atTop, E v ≤ Real.exp ((β-1)*v) := by
    have hEv := (Filter.eventually_all_finset I).2 (fun d hd ↦ sharp_prime_exp_bound_of_raw raw hq d (hc d hd) hβ)
    filter_upwards [hEv] with v hv
    calc E v ≤ ∑ d ∈ I, w d * Real.exp ((β-1)*v) :=
                sum_le_sum fun d hd ↦ mul_le_mul_of_nonneg_left (hv d hd) (hw d hd)
         _ = _ := by rw [← sum_mul, hone, one_mul]
  have hreal' (x : ℝ) (hx : β < x) : 0 ≤ (r x).re := by
    have hval : r x = ((mass x / q.totient / (x * (1-x)) : ℝ):ℂ) := by simp [r]
    rw [hval,Complex.ofReal_re]
    by_cases hx1 : x < 1
    · have hpos : 0 < x := by linarith
      have hm : 0 ≤ mass x := sub_nonneg.2 (hreal x hx hx1)
      have hh : 0 ≤ 1-x := by linarith
      positivity
    · have h1 : 1 ≤ (x:ℂ).re := le_of_not_gt hx1
      simp [mass, baseOrders_zero_of_one_le q h1, fun d ↦ twistedOrders_zero_of_one_le q d h1]
  by_cases h1 : ρ = 1
  · subst ρ
    simp [baseOrders_zero_of_one_le q (s:=1) (by simp),
          fun d ↦ twistedOrders_zero_of_one_le q d (s:=1) (by simp)]
  have hzero := hp.landau (by linarith) hreal' hE hρ
  have hρ0 : ρ ≠ 0 := ne_zero_of_re_pos (by linarith)
  have hm : (mass ρ:ℂ) = 0 := by
    simpa [r,hρ0,sub_ne_zero.2 (Ne.symm h1),NeZero.ne] using hzero
  exact (sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hm)).symm


end TrackA31
