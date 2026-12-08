-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Arithmetic.TwistFamily
import OrbitalMasses.Determinants.ElementaryDetector
import OrbitalMasses.Arithmetic.Twist

noncomputable section
namespace TrackA36.Density
open Finset Nat Real New TrackA34 TrackA35
open scoped Classical

/-- Powers of two starting exactly at the mollifier cutoff partition the sharp tail. -/
theorem dyadic_sum {M : Type*} [AddCommMonoid M] (f : ℕ → M) (X k : ℕ) :
    ∑ n ∈ Ioc X (X*2^k), f n =
      ∑ j ∈ range k, ∑ i ∈ range (X*2^j), f (X*2^j+1+i) := by
  induction k with
  | zero => simp [Finset.Ioc_self]
  | succ k ih =>
    rw [sum_range_succ, ← ih]
    let J := X*2^k
    have hX : X ≤ J := Nat.le_mul_of_pos_right _ (by positivity)
    change ∑ n ∈ Ioc X (X*2^(k+1)), f n = (∑ n ∈ Ioc X J, f n) +
      ∑ i ∈ range J, f (J+1+i)
    rw [show X*2^(k+1) = J+J by dsimp [J]; rw [pow_succ]; ring,
      ← Ico_add_one_add_one_eq_Ioc, ← Ico_add_one_add_one_eq_Ioc]
    rw [← sum_Ico_consecutive f (by omega : X+1 ≤ J+1) (by omega : J+1 ≤ J+J+1)]
    congr 1
    rw [sum_Ico_eq_sum_range, show J+J+1-(J+1)=J by omega]

/-- A first zero per bad prime supplies a half-unit in the actual twisted polynomial.
The zero may vary with the prime, on the full closed rectangle used by the selector. -/
theorem count_from_shells {q L X k : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q)
    (D : Finset Nat.Primes) (s : Nat.Primes → ℂ) {σ H : ℝ}
    (hX : 1 ≤ X) (hXL : X ≤ L) (hL : L ≤ 2^k) (hσ : 0 < σ) (hσ' : σ < 1)
    (hD : ∀ d ∈ D, d.val ≠ 2 ∧ q.Coprime d.val)
    (hs : ∀ d ∈ D, s d ∈ twistRectangle σ H ∧ entireL (quadTwist ξ d) (s d) = 0)
    (hprice : ∀ d ∈ D, (‖s d‖*(4*Real.sqrt ((q:ℝ)*d.val)*(1+Real.log ((q:ℝ)*d.val))) *
      (L:ℝ)^(-(s d).re)/(s d).re)*((X:ℝ)^(1-σ)/(1-σ)) ≤ 1/2)
    (P : ℕ → ℝ)
    (hP : ∀ j ∈ range k, let J := X*2^j
      (∑ d ∈ D, ‖∑ i ∈ range J, ((J+1+i:ℕ):ℂ)^(-s d) *
        (detectorCoeff L X (J+1+i) * ξ (J+1+i:ℕ) *
          (legendreSym d.val (J+1+i:ℕ) : ℂ))‖^2) ≤ P j) :
    (D.card:ℝ) ≤ 4*k * ∑ j ∈ range k, P j := by
  let F (d : Nat.Primes) (n : ℕ) : ℂ := (quadTwist ξ d) n * detectorCoeff L X n / (n:ℂ)^(s d)
  let B (d : Nat.Primes) (j : ℕ) := ∑ i ∈ range (X*2^j), F d (X*2^j+1+i)
  have hbig (d) (hd : d ∈ D) : (1/2:ℝ) ≤ ‖∑ j ∈ range k, B d j‖ := by
    rw [show (∑ j ∈ range k, B d j) = ∑ n ∈ Ioc X (X*2^k), F d n from (dyadic_sum _ _ _).symm]
    have hle : L*X ≤ X*2^k := by simpa [mul_comm] using Nat.mul_le_mul_left X hL
    have hsub : Ioc X (L*X) ⊆ Ioc X (X*2^k) :=
      fun _ hn ↦ mem_Ioc.mpr ⟨(mem_Ioc.mp hn).1,(mem_Ioc.mp hn).2.trans hle⟩
    have he := Finset.sum_subset (f:=F d) hsub (fun n hn hn' ↦ by
      have hin := (mem_Ioc.mp hn).1
      have hu : L*X < n := by by_contra! hh; exact hn' (mem_Ioc.mpr ⟨hin,hh⟩)
      simp [F, detectorCoeff_high hu])
    rw [← he]
    exact detector_at_zero _ (quadTwist_ne_one ξ d (hD d hd).1 (hD d hd).2) hX hXL hσ hσ'
      (hs d hd).1.1.1 (hs d hd).2 (by simpa only [Nat.cast_mul] using hprice d hd)
  have hterm (d : Nat.Primes) (n : ℕ) : F d n = (n:ℂ)^(-s d) *
      (detectorCoeff L X n * ξ n * (legendreSym d.val n : ℂ)) := by
    have hv := quadTwist_apply ξ d (n:ℤ)
    push_cast at hv
    dsimp only [F]
    rw [hv, Complex.cpow_neg]
    ring
  have hcost (j : ℕ) (hj : j ∈ range k) : ∑ d ∈ D, ‖B d j‖^2 ≤ P j := by
    refine le_trans (le_of_eq ?_) (hP j hj)
    apply sum_congr rfl
    intro d _
    dsimp only [B]
    congr 2
    apply sum_congr rfl
    intro i _
    exact hterm _ _
  have hmajor d (hd : d ∈ D) : (1/2:ℝ)^2 ≤ k * ∑ j ∈ range k, ‖B d j‖^2 := by
    calc (1/2:ℝ)^2 ≤ (∑ j ∈ range k, ‖B d j‖)^2 :=
           pow_le_pow_left₀ (by norm_num) ((hbig d hd).trans (norm_sum_le ..)) _
         _ ≤ _ := by simpa using (sq_sum_le_card_mul_sum_sq (s:=range k) (f:=fun j ↦ ‖B d j‖))
  have hb := sum_le_sum hmajor
  simp only [sum_const, nsmul_eq_mul, ← mul_sum] at hb
  rw [sum_comm] at hb
  have he : (∑ j ∈ range k, ∑ d ∈ D, ‖B d j‖^2) ≤ ∑ j ∈ range k, P j := sum_le_sum hcost
  nlinarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg k)]

/-- Finite set that counts one discarded admissible prime per fixed base character. -/
def badPrimes {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q) (D : Finset Nat.Primes)
    (σ H : ℝ) : Finset Nat.Primes :=
  D.filter fun d ↦ ∃ z ∈ twistRectangle σ H, entireL (quadTwist ξ d) z = 0

/-- The prime-independent PV cutoff majorizes every witness in the compact rectangle. -/
theorem cutoff_price {q dmax L : ℕ} [NeZero q] {d : Nat.Primes} {σ H : ℝ} {z : ℂ}
    (hd : d.val ≤ dmax) (hL : 1 ≤ L) (hσ : 0 < σ) (hz : z ∈ twistRectangle σ H) :
    ‖z‖*(4*Real.sqrt ((q:ℝ)*d.val)*(1+Real.log ((q:ℝ)*d.val))) *
      (L:ℝ)^(-z.re)/z.re ≤
    (1+H)*(4*Real.sqrt ((q:ℝ)*dmax)*(1+Real.log ((q:ℝ)*dmax))) *
      (L:ℝ)^(-σ)/σ := by
  have hr := hz.1
  have hi := abs_le.mpr hz.2
  have hq : (1:ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hd1 : (1:ℝ) ≤ d.val := by exact_mod_cast d.property.pos
  have hqd : 1 ≤ (q:ℝ)*d.val := one_le_mul_of_one_le_of_one_le hq hd1
  have hle : (q:ℝ)*d.val ≤ (q:ℝ)*dmax := by gcongr
  have hlog := Real.log_nonneg hqd
  have hn : ‖z‖ ≤ 1+H := (Complex.norm_le_abs_re_add_abs_im z).trans (by
    rw [abs_of_nonneg (hσ.le.trans hr.1)]; linarith [hr.2])
  have hH : 0 ≤ H := (abs_nonneg _).trans hi
  have hul := Real.log_nonneg (hqd.trans hle)
  apply div_le_div₀ (by positivity) _ hσ hr.1
  apply mul_le_mul _ (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hL) (neg_le_neg hr.1))
    (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
  gcongr


/-- A nonzero actual multiplicity count is equivalent to a zero of the original
mixed character on the rectangle, including its boundary. -/
theorem incidence_positive_iff {q : ℕ} [NeZero q] (d : Nat.Primes) (σ H : ℝ) :
    0 < rectangleIncidences q σ H d ↔ ∃ ξ : DirichletCharacter ℂ q,
      ∃ z ∈ twistRectangle σ H, entireL (quadTwist ξ d) z = 0 := by
  constructor
  · contrapose!
    intro h
    apply Nat.le_zero.mpr
    unfold rectangleIncidences
    apply sum_eq_zero
    intro ξ _
    unfold compactZeroCount
    apply sum_eq_zero
    intro z hz
    simp only [Set.Finite.mem_toFinset] at hz
    exact False.elim ((h ξ z hz.1) hz.2)
  · rintro ⟨ξ,z,hz,hzero⟩
    have ho : 0 < analyticOrderNatAt (entireL (quadTwist ξ d)) z := by
      apply Nat.pos_of_ne_zero
      exact fun hh ↦ (analyticOrderNatAt_entireL_eq_zero_iff _ _).mp hh hzero
    have hc : IsCompact (twistRectangle σ H) := isCompact_Icc.reProdIm isCompact_Icc
    unfold rectangleIncidences
    exact lt_of_lt_of_le ho ((point_order_le_compact_count _ hc hz).trans
      (single_le_sum (f:=fun ψ : DirichletCharacter ℂ q ↦ compactZeroCount (quadTwist ψ d) hc)
        (fun _ _ ↦ Nat.zero_le _) (mem_univ ξ)))

/-- One-witness counts for fixed characters suffice for the actual multiplicity-based
discard diagnostic, uniformly over an arbitrary finite set of primes. -/
theorem union_bad_prime_count {q : ℕ} [NeZero q] (D : Finset Nat.Primes) (σ H : ℝ) :
    (D.filter fun d ↦ 0 < rectangleIncidences q σ H d).card ≤
      ∑ ξ : DirichletCharacter ℂ q, (badPrimes ξ D σ H).card := by
  have hsub : (D.filter fun d ↦ 0 < rectangleIncidences q σ H d) ⊆
      univ.biUnion (fun ξ : DirichletCharacter ℂ q ↦ badPrimes ξ D σ H) := by
    intro d hd
    obtain ⟨ξ,hz⟩ := (incidence_positive_iff d σ H).mp (mem_filter.mp hd).2
    exact mem_biUnion.mpr ⟨ξ,mem_univ _,mem_filter.mpr ⟨(mem_filter.mp hd).1,hz⟩⟩
  exact (card_le_card hsub).trans card_biUnion_le

end TrackA36.Density
