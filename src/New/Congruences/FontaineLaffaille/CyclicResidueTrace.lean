/-
Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
-/
import New.Congruences.FontaineLaffaille.O1MixedWeightExt1
import Mathlib.FieldTheory.Finite.Trace

namespace New.Congruences.FontaineLaffaille
open New New.Period
variable {p : ℕ} [hp : ThePrime p]

private theorem residue_trace_multiplier {q : ℕ} [hq : Fact q.Prime]
    {k : Type*} [Field k] [Fintype k] [CharP k q] {d : ℕ}
    (hc : Nat.card k = q ^ d) (a : k) (ha : a ≠ 0) :
    ∃ b : k, ∑ j : Fin d, (a * b) ^ (q ^ j.val) ≠ 0 := by
  classical
  let := ZMod.algebra k q
  have hdim : Module.finrank (ZMod q) k = d := by
    apply Nat.pow_right_injective hq.out.one_lt
    change q ^ Module.finrank (ZMod q) k = q ^ d
    rw [← hc, Nat.card_eq_fintype_card]
    simpa only [ZMod.card] using (Module.card_eq_pow_finrank (K := ZMod q) (V := k)).symm
  have ex : ∃ b : k, Algebra.trace (ZMod q) k (a * b) ≠ 0 := by
    by_contra! h
    exact ha ((traceForm_nondegenerate (ZMod q) k).1 a h)
  obtain ⟨b,hb⟩ := ex
  refine ⟨b, fun he => hb ((algebraMap (ZMod q) k).injective ?_)⟩
  rw [map_zero, FiniteField.algebraMap_trace_eq_sum_pow, hdim, Nat.card_eq_fintype_card, ZMod.card,
    Finset.sum_range]
  exact he

/-- Every nonzero residue leading coefficient admits a multiplier detected by
the raw Frobenius trace in the Cartier-dual cyclic pairing. -/
theorem exists_resSubfield_trace_mul_ne_zero {d : ℕ} (hd : 0 < d)
    (a : resSubfield p d) (ha : a ≠ 0) :
    ∃ b : resSubfield p d, ∑ j : Fin d, (a.val * b.val) ^ (p ^ j.val) ≠ 0 := by
  let : Fact p.Prime := ⟨hp.out⟩
  obtain ⟨hft,hcard⟩ := resSubfield_card (p := p) hd
  let := hft
  obtain ⟨b,hb⟩ := residue_trace_multiplier hcard a ha
  refine ⟨b, fun h => hb ((resSubfield p d).subtype.injective ?_)⟩
  simp only [map_sum,map_mul,map_pow,map_zero]
  change (∑ j : Fin d, (a.val * b.val) ^ (p ^ j.val)) = 0
  exact h

theorem exists_resSubfield_trace_ne_zero {d : ℕ} (hd : 0 < d) :
    ∃ b : resSubfield p d, ∑ j : Fin d, b.val ^ (p ^ j.val) ≠ 0 := by
  let : Fact p.Prime := ⟨hp.out⟩
  obtain ⟨b,hb⟩ := exists_resSubfield_trace_mul_ne_zero (p := p) hd 1 (one_ne_zero : (1 : resSubfield p d) ≠ 0)
  exact ⟨b, by simpa only [OneMemClass.coe_one,one_mul] using hb⟩

end New.Congruences.FontaineLaffaille
