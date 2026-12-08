-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
/-
Adapted material and project-specific additions.
Upstream proof: Levent Alpöge. Readable edition: Copyright 2026 Anthropic, PBC.
Modifications and original contributions: Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
Source details and retained third-party credits: FILE_PROVENANCE_MANIFEST.tsv and ATTRIBUTION.md.
-/
import OrbitalMasses.Arithmetic.WeightedEulerNearOne
import Lib.SiegelWeil.Mass

/-! New numerical ideal-zeta estimate, one exponent stronger than the recovered
bound. Standard finite-index ideal contraction and the Dedekind Euler-series
identity are retained; the quantitative prime bound is newly proved. -/
noncomputable section
open NumberField Complex Finset Ideal Module Set Real ENNReal AddSubgroup Nat Function
namespace New
variable {E : Type} [Field E] [NumberField E]

lemma a32_idealZeta_intAdeles_pow_le_three (u : ℕ) {v n : ℕ} (h_le : n * Module.finrank ℚ E ≤ 2 ^ v) :
    idealZeta (Ô E) (u + v + 3) ^ n ≤ ENNReal.ofReal (1 + 2⁻¹ ^ u) := by
  -- Contraction to `𝓞 E` is injective on ideals of finite index and keeps the index, so `idealZeta`
  -- is at most the Dedekind zeta value, an Euler product whose logarithm is small.
  have index_mem (I : Ideal (Ô E)) : ↑I.cardQuot ∈ I.under (𝓞 E) := by
    simpa [Ideal.mem_comap, Submodule.cardQuot] using nsmul_index_mem I.toAddSubgroup 1
  set σ : ℕ := u + v + 3
  let term (J : Ideal (𝓞 E)) : ℝ := (J.absNorm : ℝ)⁻¹ ^ σ
  let P : ℂ := eulerProd (K := E) (fun _ ↦ 1) σ
  have euler : HasSum term P.re :=
    (hasSum_re (hasSum_eulerProd (s := σ) 1 (by simp) (mod_cast by lia))).congr_fun fun J ↦
      (ofReal_re (term J)).symm.trans (by simp [term, cpow_neg])
  let contract (I : {I : Ideal (Ô E) // I.cardQuot ≠ 0}) : Ideal (𝓞 E) := I.val.under (𝓞 E)
  have inj : contract.Injective :=
    (LeftInvOn.injOn fun I hI ↦ map_under_Ô (by simpa) (index_mem I)).injective
  have same_index (I) : absNorm (contract I) = I.val.cardQuot :=
    card_eq_of_bijective _ (bijective_quot_Ô (by aesop) rfl (index_mem I))
  have zeta_le_euler : idealZeta (Ô E) σ ≤ ENNReal.ofReal P.re := calc
      _ = ∑' I, ENNReal.ofReal (term (contract I)) := tsum_congr fun I ↦ by
        simp [term, same_index, ofReal_inv_of_pos, I.2.pos, ENNReal.inv_pow]
      _ ≤ ∑' J, ENNReal.ofReal (term J) :=
        tsum_comp_le_tsum_of_injective inj fun J ↦ ENNReal.ofReal (term J)
      _ = _ := by rw [← ofReal_tsum_of_nonneg (by simp [term]) euler.summable, euler.tsum_eq]
  have log_le : ‖P‖.log ≤ Module.finrank ℚ E * 2 ^ (2 - σ : ℝ) :=
    le_of_abs_le (a32_eulerProd_ne_zero_and_abs_log_norm_le (by simp) (by grind) le_rfl).2
  -- With `x = 2⁻¹ ^ u`: `n` times the bound is at most `2 x / (x + 2) ≤ log (1 + x)`.
  have exponent_le : n * (Module.finrank ℚ E * 2 ^ (2 - σ : ℝ)) ≤ (1 + 2⁻¹ ^ u : ℝ).log := by
    have cleared : n * Module.finrank ℚ E * 2 * (1 + 2 * 2 ^ u) ≤ 2 ^ σ := by
      grw [h_le, u.one_le_two_pow]
      lia
    -- The bound `n · [E : ℚ] · 2 ^ (2 - σ) ≤ 2 x / (x + 2)` is `cleared` without denominators.
    grw [← le_log_one_add_of_nonneg (by positivity)]
    simpa [Real.rpow_sub, field] using mod_cast cleared
  calc
    idealZeta (Ô E) σ ^ n ≤ ENNReal.ofReal ‖P‖ ^ n := by grw [zeta_le_euler, re_le_norm]
    _ ≤ ENNReal.ofReal (Real.exp (n * (Module.finrank ℚ E * 2 ^ (2 - σ : ℝ)))) := by
      grw [le_exp_log ‖P‖, log_le, ← ENNReal.ofReal_pow (by positivity), ← Real.exp_nat_mul]
    _ ≤ ENNReal.ofReal (1 + 2⁻¹ ^ u) := by grw [exponent_le, Real.exp_log (by positivity)]

lemma a32_idealZeta_intAdeles_pow_le_four (u : ℕ) {v n : ℕ}
    (h_le : n * Module.finrank ℚ E ≤ 2 ^ v) :
    idealZeta (Ô E) (u + v + 4) ^ n ≤ ENNReal.ofReal (1 + 2⁻¹ ^ u) := by
  have hh : n * Module.finrank ℚ E ≤ 2 ^ (v+1) :=
    h_le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ v))
  simpa [Nat.add_assoc] using a32_idealZeta_intAdeles_pow_le_three u hh

end New
