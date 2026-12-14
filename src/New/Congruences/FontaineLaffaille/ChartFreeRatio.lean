/-
Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
-/
import New.Congruences.FontaineLaffaille.O5ChartFreeFixedRatios

/-! Fixed fractions for unramified local fields. All group invariance in this file
is pointwise on the indicated group. -/

noncomputable section

namespace New.Congruences.FontaineLaffaille.O5ChartFree

open New New.Period New.Lift Algebra algebraMap

variable {p : ℕ} [ThePrime p] {Γ : Type*} [Group Γ] [OverGp Γ p]

/-- The quotient of two periods whose ratio is fixed by the entire group can be
taken inside the fixed period ring when the base field is unramified. -/
theorem exists_fixed_factor_of_ratio (hK : IsUnramifiedBaseCF (p := p) Γ)
    {a b : Bmax (p := p)} (hb : b ≠ 0)
    (h : ∀ g : Γ, b * toGp g • a = toGp g • b * a) :
    ∃ c : BmaxFixedCF (p := p) Γ, a = c.1 * b := by
  let q : BdR (p := p) := (a : BdR) / b
  have hd : (b : BdR (p := p)) ≠ 0 := by simpa using hb
  have hq (g : Γ) : toGp g • q - q ∈ (⊥ : Submodule BdRPlus BdR) := by
    rw [Submodule.mem_bot, sub_eq_zero]
    change toGp g • ((a : BdR) / b) = (a : BdR) / b
    rw [smul_div₀', div_eq_div_iff _ hd]
    · simpa [smul_algebraMap_eq_algebraMap_smul, mul_comm] using
        congrArg (algebraMap Bmax BdR) (h g)
    · exact (smul_ne_zero_iff_ne _).mpr hd
  obtain ⟨z, hz⟩ := BdR.exists_sub_mem_of_smul_sub_mem Γ ⊥ hq
  rw [Submodule.mem_bot, sub_eq_zero] at hz
  obtain ⟨c, hc⟩ := hK z z.property
  refine ⟨c, (algebraMap.coe_inj _ BdR).mp ?_⟩
  change algebraMap Bmax BdR a = algebraMap Bmax BdR (c.val * b)
  rw [map_mul]
  exact (div_eq_iff hd).mp (hz.trans hc.symm)

/-- An arbitrary denominator may be cleared once the fraction is fixed by an
unramified group. The residual Witt degree and the power of p are existential. -/
theorem exists_witt_ratio_of_unramifiedBase (hK : IsUnramifiedBaseCF (p := p) Γ)
    {a b : Bmax (p := p)} (hb : b ≠ 0)
    (h : ∀ g : Γ, b * toGp g • a = toGp g • b * a) :
    ∃ (f : ℕ+) (n : ℕ) (w : WittFq f), (p : Bmax) ^ n * a = (w : Ainf) * b := by
  obtain ⟨c, rfl⟩ :=
    exists_fixed_factor_of_ratio hK hb h
  obtain ⟨f, n, w, hw⟩ := BmaxFixedCF.exists_witt_chartFree c
  exact ⟨f, n, w, (mul_assoc _ _ _).symm.trans (congrArg (· * b) hw)⟩

/-- Every finite unramified degree, with the full stabilizer of the unramified
field and with no further comparison hypothesis. -/
theorem exists_witt_ratio_unramifiedSubgroup (f : ℕ+) {a b : Bmax (p := p)} (hb : b ≠ 0)
    (h : ∀ g : unramifiedSubgroup p f, b * (g : Gp p) • a = (g : Gp p) • b * a) :
    ∃ (d : ℕ+) (n : ℕ) (w : WittFq d), (p : Bmax) ^ n * a = (w : Ainf) * b :=
  exists_witt_ratio_of_unramifiedBase (isUnramifiedBaseCF_unramifiedSubgroup f) hb h

/-- Whole-group Fontaine regularity for a finitely supported vector over an
unramified base. Each coordinate of its fixed quotient belongs to the fixed
ring, and the quotient is supported on the original vector. -/
theorem regularity_unramified {ι : Type*} (hK : IsUnramifiedBaseCF (p := p) Γ)
    (w : ι →₀ Bmax (p := p)) {b : Bmax} (hb : b ≠ 0)
    (h : ∀ g : Γ, b • toGp g • w = (toGp g • b) • w) :
    ∃ u : ι →₀ Bmax, w = b • u ∧ ∀ g : Γ, toGp g • u = u := by
  classical
  have coord (i : ι) : ∃ c : BmaxFixedCF (p := p) Γ, w i = c.1 * b :=
    exists_fixed_factor_of_ratio hK hb fun g => DFunLike.congr_fun (h g) i
  choose c hc using coord
  let u : ι →₀ Bmax := Finsupp.onFinset w.support (fun i => (c i).1) (by
    intro i hi
    exact Finsupp.mem_support_iff.mpr (by rw [hc]; exact mul_ne_zero hi hb))
  exact ⟨u, Finsupp.ext fun i => (hc i).trans (mul_comm _ _),
    fun g => Finsupp.ext fun i => (c i).property g⟩

end New.Congruences.FontaineLaffaille.O5ChartFree
