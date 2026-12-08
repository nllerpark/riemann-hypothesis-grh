-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
/-
Adapted material and project-specific additions.
Upstream proof: Levent Alpöge. Readable edition: Copyright 2026 Anthropic, PBC.
Modifications and original contributions: Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
Source details and retained third-party credits: FILE_PROVENANCE_MANIFEST.tsv and ATTRIBUTION.md.
-/
import New.Spanning.RemainingTerms.Discriminants
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Fixed-exponent ideal and sublattice zeta bounds.
The exponent 4 is independent of the hyperbolic rank and field degree. -/
noncomputable section
namespace New
open Ideal Nat Real Complex ENNReal NumberField Module AddSubgroup
open scoped BigOperators
variable {E : Type} [Field E] [CMType E]

theorem a32_idealZeta_four_le : idealZeta (Ô E) 4 ≤ (3 : ℝ≥0∞)^Core.numInfPlaces E := by
  classical
  have index_mem (I : Ideal (Ô E)) : ↑I.cardQuot ∈ I.under (𝓞 E) := by
    simpa [Ideal.mem_comap, Submodule.cardQuot] using nsmul_index_mem I.toAddSubgroup 1
  let term (J : Ideal (𝓞 E)) : ℝ := (J.absNorm : ℝ)⁻¹ ^ 4
  let P : ℂ := eulerProd (K := E) (fun _ ↦ 1) 4
  have euler : HasSum term P.re :=
    (hasSum_re (hasSum_eulerProd (s := (4:ℝ)) 1 (by simp) (by norm_num))).congr_fun fun J ↦
      (ofReal_re (term J)).symm.trans (by simp [term, cpow_neg])
  let contract (I : {I : Ideal (Ô E) // I.cardQuot ≠ 0}) : Ideal (𝓞 E) := I.val.under (𝓞 E)
  have inj : contract.Injective :=
    (Set.LeftInvOn.injOn fun I hI ↦ map_under_Ô (by simpa) (index_mem I)).injective
  have same_index (I) : absNorm (contract I) = I.val.cardQuot :=
    card_eq_of_bijective _ (bijective_quot_Ô (by aesop) rfl (index_mem I))
  have zeta_le_euler : idealZeta (Ô E) 4 ≤ ENNReal.ofReal P.re := calc
    _ = ∑' I, ENNReal.ofReal (term (contract I)) := tsum_congr fun I ↦ by
      simp [term, same_index, ofReal_inv_of_pos, I.2.pos, ENNReal.inv_pow]
    _ ≤ ∑' J, ENNReal.ofReal (term J) :=
      tsum_comp_le_tsum_of_injective inj fun J ↦ ENNReal.ofReal (term J)
    _ = _ := by rw [← ofReal_tsum_of_nonneg (by simp [term]) euler.summable, euler.tsum_eq]
  have hlog : Real.log ‖P‖ ≤ Core.numInfPlaces E := by
    have h := le_of_abs_le (eulerProd_ne_zero_and_abs_log_norm_le
      (K:=E) (a:=fun _ ↦ (1:ℂ)) (s:=4) (σ:=4) (by simp) (by norm_num) le_rfl).2
    rw [finrank_eq_two_mul_card_infinitePlace] at h
    norm_num [Real.rpow_neg, Real.rpow_natCast] at h
    dsimp [P]
    linarith
  have hexp : Real.exp (Core.numInfPlaces E : ℝ) ≤ (3:ℝ)^Core.numInfPlaces E := by
    rw [← mul_one (Core.numInfPlaces E : ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  calc _ ≤ ENNReal.ofReal ‖P‖ := zeta_le_euler.trans (ofReal_le_ofReal (re_le_norm P))
    _ ≤ ENNReal.ofReal (Real.exp (Core.numInfPlaces E : ℝ)) :=
      ofReal_le_ofReal ((le_exp_log ‖P‖).trans (Real.exp_le_exp.mpr hlog))
    _ ≤ ENNReal.ofReal ((3:ℝ)^Core.numInfPlaces E) := ofReal_le_ofReal hexp
    _ = _ := by simp

namespace Filling
variable [HasPrimitiveRoot5040 E]
variable {κ : Type} [Fintype κ] {r : ℕ}
theorem a32_lattice_index_zeta_four_le {L : Submodule (Ô E) (κ → 𝔸f E)}
    (hL : IsLatticeOfRank r L) :
    ∑' M : {M : Submodule (Ô E) (κ → 𝔸f E) // M ≤ L ∧ submoduleIndex M L ≠ 0},
      (submoduleIndex M.val L : ℝ≥0∞)⁻¹^(r+4) ≤
      (3:ℝ≥0∞)^(Core.numInfPlaces E*r) := by
  calc _ ≤ idealZeta (Ô E) 4 ^ r := hL.tsum_submoduleIndex_inv_pow_le 4
    _ ≤ ((3:ℝ≥0∞)^Core.numInfPlaces E)^r :=
      pow_le_pow_left₀ (by positivity) a32_idealZeta_four_le r
    _ = _ := by rw [pow_mul]
end Filling
end New
