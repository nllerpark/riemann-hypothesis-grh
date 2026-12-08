-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import Mathlib

/-! Elementary uniform cap for the entire shallow-weight sum. This cap is
used only to price the already established full-to-cut error, not as the
arithmetic supplier for the main remainder. -/
noncomputable section
open scoped BigOperators
namespace A32.WeightedShallowCap
open Finset

 theorem total_shallow_weight_le {J : Type*} [Fintype J]
    {b : ℝ} {k h r : ℕ} (hb : 1 ≤ b)
    (hr : r = k + 2*h + 1) (hk : 44*h+15 ≤ k)
    (hcard : (Fintype.card J : ℝ) ≤ b^2)
    (q : J → ℝ) (d e : J → ℕ)
    (hq : ∀ j, 1 ≤ q j) (hqb : ∀ j, q j ≤ b^11)
    (hd : ∀ j, d j ≤ h) (he : ∀ j, e j ≤ h) :
    (∑ j, (Real.sqrt ((q j)^r)/(q j))*
      (((q j)^(d j)+(q j)^(e j)-2)/2)) ≤ b^(6*k) := by
  have hb0 : 0 ≤ b := le_trans (by norm_num) hb
  have hloc (j : J) : (Real.sqrt ((q j)^r)/(q j))*
      (((q j)^(d j)+(q j)^(e j)-2)/2) ≤
        Real.sqrt (b^(11*r))*b^(11*h) := by
    have hq0 : 0 ≤ q j := le_trans (by norm_num) (hq j)
    have hqpos : 0 < q j := lt_of_lt_of_le (by norm_num) (hq j)
    have hs : ((q j)^(d j)+(q j)^(e j)-2)/2 ≤ (q j)^h := by
      have h1 := pow_le_pow_right₀ (hq j) (hd j)
      have h2 := pow_le_pow_right₀ (hq j) (he j)
      linarith
    have hroot : Real.sqrt ((q j)^r)/(q j) ≤ Real.sqrt (b^(11*r)) := by
      calc
        _ ≤ Real.sqrt ((q j)^r) := div_le_self (Real.sqrt_nonneg _) (hq j)
        _ ≤ _ := Real.sqrt_le_sqrt (by simpa [pow_mul] using pow_le_pow_left₀ (by linarith [hq j]) (hqb j) r)
    have hpow : (q j)^h ≤ b^(11*h) := by
      simpa [pow_mul] using pow_le_pow_left₀ (by linarith [hq j]) (hqb j) h
    exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans
      (mul_le_mul hroot hpow (by positivity) (by positivity))
  have hexp : 4 + 11*r + 22*h ≤ 12*k := by omega
  have hbig : b^2 * (Real.sqrt (b^(11*r))*b^(11*h)) ≤ b^(6*k) := by
    have hsqrt := Real.sq_sqrt (show 0 ≤ b^(11*r) by positivity)
    have hexp' : b^(4+11*r+22*h) ≤ b^(12*k) := pow_le_pow_right₀ hb hexp
    have hsq : (b^2 * (Real.sqrt (b^(11*r))*b^(11*h)))^2 ≤ (b^(6*k))^2 := by
      calc
        _ = b^(4+11*r+22*h) := by rw [mul_pow, mul_pow, hsqrt]; ring
        _ ≤ b^(12*k) := hexp'
        _ = _ := by ring
    nlinarith [show 0 ≤ b^2*(Real.sqrt (b^(11*r))*b^(11*h)) by positivity,
      show 0 ≤ b^(6*k) by positivity]
  calc
    _ ≤ ∑ _j : J, Real.sqrt (b^(11*r))*b^(11*h) := sum_le_sum (fun j _ => hloc j)
    _ = (Fintype.card J : ℝ)*(Real.sqrt (b^(11*r))*b^(11*h)) := by simp
    _ ≤ b^2*(Real.sqrt (b^(11*r))*b^(11*h)) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ ≤ _ := hbig

end A32.WeightedShallowCap
