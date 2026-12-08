-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import Lib.Adelic.Adeles.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic

noncomputable section

namespace TrackA42.Orbital
open New NumberField Polynomial
attribute [local instance low] Fintype.ofFinite

/-- Every prime-to-characteristic cyclotomic divisor of 5040 survives at an
actual finite place of the CM field, including the places above 2, 3, 5 and 7. -/
theorem cyclotomic_residue {E : Type*} [Field E] [NumberField E] [IsCMField E]
    [HasPrimitiveRoot5040 E] (w : FinPlace E) {m : ℕ} (hm : m ∣ 5040)
    (hc : ¬ ringChar (ResField w) ∣ m) : m ∣ w.q - 1 := by
  classical
  obtain ⟨y,hy⟩ := HasPrimitiveRoot5040.exists_isPrimitiveRoot_of_dvd (E:=E) hm
  have hmpos : 0 < m := Nat.pos_of_dvd_of_pos hm (by decide)
  let φ := algebraMap (𝓞 E) (ResField w)
  have : NeZero (m : ResField w) := ⟨fun h ↦ hc ((ringChar.spec (ResField w) m).mp h)⟩
  have hroot : IsPrimitiveRoot (φ y) m := by
    apply isRoot_cyclotomic_iff.mp
    change eval (φ y) (cyclotomic m (ResField w)) = 0
    rw [cyclotomic.eval_apply y m φ, hy.isRoot_cyclotomic hmpos, map_zero]
  have hpow := FiniteField.pow_card_sub_one_eq_one (φ y) (hroot.isUnit hmpos.ne').ne_zero
  rw [← Nat.card_eq_fintype_card, card_ResField] at hpow
  exact hroot.dvd_of_pow_eq_one _ hpow

/-- The cardinal of any CM residue field is at least 4096. The absolute
minimum permitted by the prime-to-characteristic cyclotomic test is above 2. -/
theorem cm_residue_minimum {E : Type*} [Field E] [NumberField E] [IsCMField E]
    [HasPrimitiveRoot5040 E] (w : FinPlace E) : 4096 ≤ w.q := by
  classical
  let p := ringChar (ResField w)
  obtain ⟨d,hp,he⟩ := FiniteField.card (ResField w) p
  rw [← Nat.card_eq_fintype_card, card_ResField] at he
  by_contra! ht
  have hd : (d : ℕ) < 12 := by
    by_contra! hb
    have hs : 4096 ≤ p ^ (d : ℕ) := calc
      (4096:ℕ) = 2^12 := by decide
      _ ≤ p^12 := Nat.pow_le_pow_left hp.two_le _
      _ ≤ p^(d:ℕ) := Nat.pow_le_pow_right hp.pos hb
    omega
  have hpdiv : p ∣ 5040 := by
    by_contra hn
    have hx := cyclotomic_residue w (m:=5040) (dvd_refl _) hn
    have hq := w.one_lt_q
    have := Nat.le_of_dvd (show 0 < w.q-1 by omega) hx
    omega
  have hmem : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
    have hfac : p ∣ 2*2*2*2*3*3*5*7 := hpdiv
    simp only [hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5),
      Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)] at hfac
    tauto
  have pos : 0 < (d:ℕ) := d.2
  generalize hn : (d:ℕ) = n at *
  rcases hmem with h|h|h|h <;> first
    | have hq := cyclotomic_residue w (m:=315) (by decide) (show ¬p∣315 by rw [h]; decide)
      rw [he,h] at hq; interval_cases n <;> norm_num at hq
    | have hq := cyclotomic_residue w (m:=560) (by decide) (show ¬p∣560 by rw [h]; decide)
      rw [he,h] at hq; interval_cases n <;> norm_num at hq
    | have hq := cyclotomic_residue w (m:=1008) (by decide) (show ¬p∣1008 by rw [h]; decide)
      rw [he,h] at hq; interval_cases n <;> norm_num at hq
    | have hq := cyclotomic_residue w (m:=720) (by decide) (show ¬p∣720 by rw [h]; decide)
      rw [he,h] at hq; interval_cases n <;> norm_num at hq

end TrackA42.Orbital
