-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import Mathlib

noncomputable section
namespace TrackA42.Krylov

/-- Exponents are real, so k/10 is never rounded. -/
def price (q : ℝ) (k h d m : ℕ) (α : ℝ) : ℝ :=
  q^((d:ℝ)+α) * (1+4/q^(k+1)) / (q^(k+2*h+1)-1) +
    16*q^((d:ℝ)*(m:ℝ)^2-α*m) + 8/q^(k+1)

theorem price_twenty {q : ℝ} {k h d : ℕ} (hq : 4 ≤ q)
    (hk : 2000*(h+1) ≤ k) (hd : d ≤ h) :
    price q k h d 20 ((k:ℝ)/10) ≤ 28*q^(-(9:ℝ)*k/10) := by
  let α := (k:ℝ)/10
  let r := k+2*h+1
  let z := -(9:ℝ)*k/10
  have h1 : 1 ≤ q := by linarith
  have h0 : 0 < q := by linarith
  have hrc : (r:ℝ) = (k:ℝ)+2*h+1 := by dsimp [r]; push_cast; ring
  have hdc : (d:ℝ) ≤ h := by exact_mod_cast hd
  have hkc : 2000*((h:ℝ)+1) ≤ k := by exact_mod_cast hk
  have h4 : 4 ≤ q^(k+1) := hq.trans (le_self_pow₀ h1 (by omega))
  have h2 : 2 ≤ q^r := (by linarith : (2:ℝ) ≤ q).trans (le_self_pow₀ h1 (by dsimp [r]; omega))
  have hnum : 1+4/q^(k+1) ≤ 2 := by linarith [(div_le_one (pow_pos h0 _)).2 h4]
  have ratio : q^((d:ℝ)+α)/q^r ≤ q^z := by
    rw [←Real.rpow_natCast q r, ←Real.rpow_sub h0]
    apply Real.rpow_le_rpow_of_exponent_le h1
    dsimp [z,α]; linarith
  have first : q^((d:ℝ)+α)*(1+4/q^(k+1))/(q^r-1) ≤ 4*q^z := by
    calc _ ≤ q^((d:ℝ)+α)*2/(q^r/2) := by
           apply div_le_div₀ (by positivity) _ (by positivity) (by linarith)
           gcongr
         _ = 4*(q^((d:ℝ)+α)/q^r) := by ring
         _ ≤ _ := by gcongr
  have mid : q^((d:ℝ)*(20:ℝ)^2-α*20) ≤ q^z := by
    apply Real.rpow_le_rpow_of_exponent_le h1
    dsimp [α,z]; linarith
  have last : 1/q^(k+1) ≤ q^z := by
    rw [one_div,←Real.rpow_natCast, ←Real.rpow_neg h0.le]
    apply Real.rpow_le_rpow_of_exponent_le h1
    dsimp [z]; push_cast; linarith
  change q^((d:ℝ)+α)*(1+4/q^(k+1))/(q^r-1) + 16*q^((d:ℝ)*((20:ℕ):ℝ)^2-α*20) + 8/q^(k+1) ≤ 28*q^z
  norm_num only [Nat.cast_ofNat] at mid ⊢
  simp only [div_eq_mul_inv] at first last ⊢
  linarith only [first,mid,last]

end TrackA42.Krylov
