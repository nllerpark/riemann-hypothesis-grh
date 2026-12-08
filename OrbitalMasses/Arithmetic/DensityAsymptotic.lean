import OrbitalMasses.Arithmetic.DensityScale

noncomputable section
namespace TrackA36.Density
open Real Finset Nat Filter Asymptotics TrackA34
open scoped Topology Asymptotics Classical

/-- Exact arithmetic hypotheses for the prime subset of the full initial interval. -/
private theorem candidate_arithmetic {q : ℕ} [NeZero q] (hq : 18480 ∣ q)
    (D : ℕ) (d : Nat.Primes) (hd : d ∈ candidates (q:=q) (q/2-1 : ℕ) (Icc 1 D)) :
    d.val ≤ D ∧ d.val ≠ 2 ∧ q.Coprime d.val := by
  have hmem : d.val ∈ Icc 1 D ∧ (d.val : ZMod q) = (q/2-1 : ℕ) := by
    obtain ⟨v,hp⟩ := d
    change (⟨v,hp⟩ : {u : ℕ // u.Prime}) ∈ ((Icc 1 D).subtype Nat.Prime).filter
      (fun p ↦ (p.val:ZMod q) = (q/2-1:ℕ)) at hd
    simpa only [mem_filter,mem_subtype] using hd
  let a := q/2-1
  have hqpos := NeZero.pos q
  obtain ⟨m,hm⟩ := hq
  have ha : a+1 = 9240*m := by dsimp [a];omega
  have hcop : a.Coprime q := by
    have ht : a.Coprime 2 := (Nat.odd_iff.2 (by omega)).coprime_two_right
    rw [show q = 2*(a+1) by omega]
    exact ht.mul_right (by simp)
  have heq := (ZMod.natCast_eq_natCast_iff d.val a q).mp hmem.2
  have h8 : d.val % 8 = a % 8 := heq.of_dvd (by omega : 8 ∣ q)
  exact ⟨(mem_Icc.mp hmem.1).2,by omega,Nat.Coprime.symm (heq.gcd_eq.trans hcop)⟩

/-- Heath-Brown Corollary 3 is needed only in the prime-conductor subfamily. Given
that single published input, this theorem supplies the actual full-strip A34 asymptotic
discard bound with explicit exponent 1-(2σ-1)^2+ε. No density premise occurs. -/
theorem discard_power (sieve : ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧ primeQuadraticSieve e C)
    (q : ℕ) [NeZero q] (hq : 18480 ∣ q) {σ H : ℝ}
    (hσ : 1/2 < σ) (h₁ : σ < 1) (hH : 0 ≤ H) {ε : ℝ} (hε : 0 < ε) :
    (fun D : ℕ ↦ ((∑ n ∈ Icc 1 D, discarded q (q/2-1 : ℕ) σ H n:ℕ):ℝ))
      =O[atTop] fun D ↦ (D:ℝ)^(1-(2*σ-1)^2+ε) := by
  let a := 2*σ-1
  let e := ε/9
  have ha : 0 < a := by dsimp [a];linarith
  have ha' : a < 1 := by dsimp [a];linarith
  have he : 0 < e := by dsimp [e];positivity
  obtain ⟨C,hC,hS⟩ := sieve e he
  let b := divisorConstant e
  let F := 2*(1+(1+H)^2)*C*b^2*(4*(2:ℝ)^(1+3*e))
  let K := 1+1/(e*Real.log 2)
  have hK : 0 ≤ K := by dsimp [K];positivity
  have hF : 0 ≤ F := by dsimp [F];positivity
  let m := (Fintype.card (DirichletCharacter ℂ q) : ℝ)
  apply IsBigO.of_bound (m*4*K^2*F)
  filter_upwards [eventually_ge_atTop 1, eventual_price q hσ h₁ hH] with D hd hpv
  let X := ⌊(D:ℝ)^a⌋₊
  let k := Nat.log 2 D+1
  let J := fun j : ℕ ↦ X*2^j
  have hD : (1:ℝ) ≤ D := by exact_mod_cast hd
  have hd0 : 0 < (D:ℝ) := by linarith
  obtain ⟨hX,hXL,hL,hk,hJs⟩ := dyadic_scales hd ha ha' he
  let S (j : ℕ) := 2*(1+(1+H)^2)*(J j:ℝ)^(-2*σ)*
    (C*(D:ℝ)^e*(2*J j:ℕ)^(1+e)*(D+2*J j:ℕ)*(divisorConstant e*(2*J j:ℕ)^e)^2)
  have hsum : ((∑ n ∈ Icc 1 D, discarded q (q/2-1:ℕ) σ H n:ℕ):ℝ) ≤ m*(4*k*∑ j ∈ range k,S j) :=
    sieve_progression_discard hS he _ _ hd hX hXL hL (by linarith) h₁
      (candidate_arithmetic hq D) hpv
  have hmax (j : ℕ) (hj : j ∈ range k) : S j ≤ F*(D:ℝ)^(1-a^2+7*e) := by
    let R := (J j:ℝ)
    have hJ : 0 < R := by
      dsimp [R,J,X]
      exact_mod_cast Nat.mul_pos hX (by positivity : 0 < 2^j)
    have hx := power_shell_bound hD hJ ha ha' he (hJs j hj).1 (hJs j hj).2
    have hA : 0 ≤ 2*(1+(1+H)^2)*C*b^2 := by positivity
    apply le_trans _ (show 2*(1+(1+H)^2)*C*b^2 * (4*(2:ℝ)^(1+3*e)*(D:ℝ)^(1-a^2+7*e))
      ≤ F*(D:ℝ)^(1-a^2+7*e) by dsimp [F];exact le_of_eq (by ring))
    apply le_trans _ (mul_le_mul_of_nonneg_left hx hA)
    dsimp only [S]
    push_cast
    change _ ≤ _*(R^(-1-a)*(2*R)^(1+e)*((D:ℝ)+2*R)*(2*R)^(2*e)*(D:ℝ)^e)
    rw [show -1-a = -2*σ by dsimp [a];ring,show (2*R)^(2*e) = ((2*R)^e)^2 by
      rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ 2*R)];congr 1;push_cast;ring]
    dsimp only [b,R]
    exact le_of_eq (by ring)
  have hupper := sum_le_sum hmax
  have heq : (D:ℝ)^e*(D:ℝ)^e*(D:ℝ)^(1-a^2+7*e) = (D:ℝ)^(1-a^2+ε) := by
    rw [← Real.rpow_add hd0,← Real.rpow_add hd0];congr 1;dsimp [e];ring
  simp only [sum_const,card_range,nsmul_eq_mul] at hupper
  rw [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _),Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  apply hsum.trans
  calc m*(4*k*∑ j ∈ range k,S j) ≤ m*(4*(K*(D:ℝ)^e)*((K*(D:ℝ)^e)*(F*(D:ℝ)^(1-a^2+7*e)))) := by
         have hh : (k:ℝ) ≤ K*(D:ℝ)^e := hk
         gcongr
         exact hupper.trans (mul_le_mul_of_nonneg_right hh (by positivity))
       _ = _ := by rw [← heq];ring

/-- On choosing half the available quadratic saving, the exponent is below one. -/
theorem discard_asymptotic (sieve : ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧ primeQuadraticSieve e C)
    (q : ℕ) [NeZero q] (hq : 18480 ∣ q) {σ H : ℝ}
    (hσ : 1/2 < σ) (h₁ : σ < 1) (hH : 0 ≤ H) :
    (fun D : ℕ ↦ ((∑ n ∈ Icc 1 D, discarded q (q/2-1 : ℕ) σ H n:ℕ):ℝ))
      =O[atTop] fun D ↦ (D:ℝ)^(1-(2*σ-1)^2/2) := by
  have ht : 0 < 2*σ-1 := by linarith
  have hx : 0 < (2*σ-1)^2/2 := by positivity
  simpa only [show 1-(2*σ-1)^2+(2*σ-1)^2/2 = 1-(2*σ-1)^2/2 by ring] using
    discard_power sieve q hq hσ h₁ hH hx

/-- Formal replacement of the full A34 analytic selector input from the ordinary sieve. -/
theorem fixedDensity_of_sieve
    (sieve : ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧ primeQuadraticSieve e C) : FixedDensity := by
  intro q _ hq σ H hσ h₁ hH
  refine ⟨1-(2*σ-1)^2/2,?_,?_,discard_asymptotic sieve q hq hσ h₁ hH⟩
  · nlinarith [mul_nonneg (show 0 ≤ 2*σ-1 by linarith) (show 0 ≤ 1-(2*σ-1) by linarith)]
  · nlinarith [sq_pos_of_pos (show 0 < 2*σ-1 by linarith)]

/-- The actual arithmetic portfolio without any separate fixed-density assumption. -/
theorem portfolio_of_sieve
    (sieve : ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧ primeQuadraticSieve e C)
    (q : ℕ) [NeZero q] (hq : 18480 ∣ q) {β : ℝ} {ρ : ℂ} (hβ : 1/2 < β) (hρ : β < ρ.re) :
    TrackA31.HasSeparatingPortfolio q β ρ := by
  obtain ⟨σ,hσ,hs⟩ := exists_between (lt_min hβ (by norm_num : (1/2:ℝ)<1))
  obtain ⟨θ,hθ₀,hθ,hcnt⟩ := fixedDensity_of_sieve sieve q hq σ |ρ.im| hσ
    (lt_min_iff.mp hs).2 (abs_nonneg _)
  exact portfolio_of_sublinear_discard hq (lt_min_iff.mp hs).1.le hρ le_rfl hθ₀ hθ hcnt

end TrackA36.Density
