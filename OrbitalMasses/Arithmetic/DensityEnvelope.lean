import OrbitalMasses.Arithmetic.Density2
import Mathlib.NumberTheory.ArithmeticFunction.Misc

noncomputable section
namespace TrackA36.Density
open Finset Nat Real TrackA35
open scoped Classical

/-- An explicit elementary coefficient constant. The number of exceptional primes has
been rounded up to the number of integers below the cutoff. -/
def divisorConstant (δ : ℝ) : ℝ :=
  (1+1/((2:ℝ)^δ-1))^⌈(2:ℝ)^δ⁻¹⌉₊

private theorem product_rpow {ι : Type*} (S : Finset ι) (f : ι → ℕ) (δ : ℝ) :
    (∏ i ∈ S, (f i:ℝ)^δ) = ((∏ i ∈ S, f i : ℕ):ℝ)^δ := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons i S hi ih => rw [prod_cons,prod_cons,Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),ih]

theorem divisor_subpower {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    (n.divisors.card:ℝ) ≤ divisorConstant δ * (n:ℝ)^δ := by
  by_cases hz : n = 0
  · simp [hz,Real.zero_rpow hδ.ne']
  let t := (2:ℝ)^δ-1
  let B := 1+1/t
  let K := ⌈(2:ℝ)^δ⁻¹⌉₊
  have ht : 0 < t := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hδ)
  have hB : 1 ≤ B := by dsimp [B]; linarith [one_div_pos.mpr ht]
  have small (u : ℕ) : (u:ℝ)+1 ≤ B*((2:ℝ)^δ)^u := by
    have hb := one_add_mul_le_pow (by linarith : -2 ≤ t) u
    have hprod : (1/t)*t = 1 := by field_simp
    have ht' : 1+t = (2:ℝ)^δ := by dsimp [t]; ring
    rw [ht'] at hb
    calc
      (u:ℝ)+1 ≤ B*(1+u*t) := by
        dsimp [B]
        have he : (1/t)*(u*t) = u := by field_simp
        nlinarith [mul_nonneg (Nat.cast_nonneg u) ht.le, one_div_pos.mpr ht]
      _ ≤ _ := mul_le_mul_of_nonneg_left hb (by linarith)
  let m := fun p : ℕ ↦ if p < K then B else 1
  have hlocal (p : ℕ) (hp : p ∈ n.primeFactors) :
      (n.factorization p+1:ℕ) ≤ m p*((p:ℝ)^δ)^(n.factorization p) := by
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    push_cast
    by_cases hpK : p < K
    · rw [show m p = B by simp [m,hpK]]
      exact (small _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow (by norm_num) hp2 hδ.le) _) (by linarith))
    · have hpow : 2 ≤ (p:ℝ)^δ := by
        apply (Real.rpow_inv_le_iff_of_pos (by norm_num) (Nat.cast_nonneg _) hδ).mp
        exact (Nat.le_ceil _).trans (by exact_mod_cast (le_of_not_gt hpK : K ≤ p))
      rw [show m p = 1 by simp [m,hpK],one_mul]
      have hg := one_add_mul_le_pow (a:=(1:ℝ)) (by norm_num) (n.factorization p)
      norm_num at hg
      exact (by simpa [add_comm] using hg : (n.factorization p:ℝ)+1 ≤ (2:ℝ)^(n.factorization p)).trans
        (pow_le_pow_left₀ (by norm_num) hpow _)
  have hmult : (∏ p ∈ n.primeFactors, m p) ≤ B^K := by
    rw [show (∏ p ∈ n.primeFactors, m p) = B^((n.primeFactors.filter (· < K)).card) by
      simp [m,← prod_filter]]
    apply pow_le_pow_right₀ hB
    simpa using card_le_card (show n.primeFactors.filter (· < K) ⊆ range K from
      fun _ hx ↦ mem_range.mpr (mem_filter.mp hx).2)
  have hbase : (∏ p ∈ n.primeFactors, ((p:ℝ)^δ)^(n.factorization p)) = (n:ℝ)^δ := by
    have hh : ∀ p : ℕ, ((p:ℝ)^δ)^(n.factorization p) = ((p^n.factorization p:ℕ):ℝ)^δ := by
      intro p
      push_cast
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _),mul_comm δ,Real.rpow_natCast_mul (Nat.cast_nonneg _)]
    simp_rw [hh]
    rw [product_rpow,← Nat.prod_primeFactors_pow_factorization hz]
  rw [Nat.card_divisors hz, Nat.cast_prod]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, m p*((p:ℝ)^δ)^(n.factorization p) :=
        prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) hlocal
    _ = (∏ p ∈ n.primeFactors, m p) * (n:ℝ)^δ := by rw [prod_mul_distrib,hbase]
    _ ≤ _ := mul_le_mul_of_nonneg_right hmult (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem detector_shell_subpower {δ : ℝ} (hδ : 0 < δ) (J : ℕ) :
    ((((Ioc J (2*J)).sup (fun n : ℕ ↦ n.divisors.card)) : ℕ) : ℝ) ≤
      divisorConstant δ*(2*J:ℕ)^δ := by
  have ht : 0 < (2:ℝ)^δ-1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hδ)
  obtain h|h := (Ioc J (2*J)).eq_empty_or_nonempty
  · rw [h]; simp only [sup_empty, Nat.bot_eq_zero,Nat.cast_zero]
    dsimp [divisorConstant]
    positivity
  · obtain ⟨n,hn,he⟩ := exists_mem_eq_sup _ h (fun n : ℕ ↦ n.divisors.card)
    rw [he]
    apply (divisor_subpower hδ n).trans
    apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (mem_Ioc.mp hn).2) hδ.le)
    dsimp [divisorConstant]
    positivity

end TrackA36.Density
