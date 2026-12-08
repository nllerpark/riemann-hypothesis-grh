-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
/-
Modified from the readable-edition source.
Upstream proof: Levent Alpöge. Readable edition: Copyright 2026 Anthropic, PBC.
Modifications and original contributions: Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
Source details and retained third-party credits: FILE_PROVENANCE_MANIFEST.tsv and ATTRIBUTION.md.
-/
import New.Determinant.Twist.LongForms
import Portfolio.ActualRawTerminalBudget
import Mathlib.Tactic

/-!
# Retaining the occupied rank in the covolume comparison

The arithmetic short-form and index bounds, spanning theorem, long-form lower bound and
covolume comparison are adapted from the upstream proof by Alpöge and collaborators.
A21 retained the actual occupied rank. A28 uses this comparison with its sharper logarithmic translate bound.
-/

namespace New

open Real Finset Data Module Submodule

/-- Exact joint collision for a selected family. The additive index,
completion and main-amount credit remain visible and can depend on the datum. -/
theorem exists_rank_collision {P : Parameters} (D : Data P) (K η : ℝ)
    (hsel : ∃ t : Finset D.chosenGL,
      (#t * finrank ℂ D.ramifiedSourceForms : ℝ) ≤ D.targetDim * K ∧
      (1-η) * D.targetDim ≤ finrank ℂ ↥(⨆ g ∈ t, (D.normalizedPoincare g).range)) :
    ∃ r : ℝ, 1-η ≤ r ∧ r ≤ 1 ∧
      D.mainAmount - D.f * D.a * D.logB^4 - D.b ≤
        r * (D.mainAmount - D.m*D.totalRemainder + D.f*D.a*D.logB^4) +
        4*K*D.errorUnit + (1-r)*D.completionHeight := by
  obtain ⟨t,ht_card,h_fill⟩ := hsel
  let loss : ℝ := D.f * D.a * D.logB ^ 4
  let logNormSq : ℝ := D.mainAmount - D.m * D.totalRemainder + loss
  let indexPerDim : ℝ := 2 * K * D.errorUnit
  let short : Set D.ramifiedSourceForms :=
    {φ ∈ D.integralRamified | ∀ (g : D.chosenGL) (σ : ℂ ≃+* ℂ),
      (D.Θ 1 (D.normalizedPoincare g φ)).normSqAt σ ≤ exp logNormSq}
  have h_span : span ℂ short = ⊤ := D.span_short_integralRamified_eq_top
  -- The family: among the forms `D.normalizedPoincare g φ` with `g ∈ t` and `φ` short, a basis of
  -- their span.
  obtain ⟨n, y, h_indep, h_many, hy⟩ : ∃ (n : ℕ) (y : Fin n → D.targetForms),
      LinearIndependent ℂ y ∧ (1 - η) * D.targetDim ≤ n ∧
      ∀ i : Fin n, ∃ g ∈ t, y i ∈ D.normalizedPoincare g '' short := by
    let images : Set D.targetForms := ⋃ g ∈ t, D.normalizedPoincare g '' short
    have span_eq : span ℂ images = ⨆ g ∈ t, (D.normalizedPoincare g).range := by
      simp only [images, span_iUnion₂, span_image, h_span, Submodule.map_top]
    obtain ⟨y, hy_mem, -, h_indep⟩ := exists_fun_fin_finrank_span_eq ℂ images
    refine ⟨finrank ℂ (span ℂ images), y, h_indep, by rwa [span_eq], fun i ↦ ?_⟩
    simpa only [images, Set.mem_iUnion, exists_prop] using hy_mem i
  have hn_le : (n : ℝ) ≤ D.targetDim := by simpa using h_indep.fintype_card_le_finrank
  -- Covolume: each form has squared length at most `exp logNormSq`.
  have h_cov : D.targetLattice.CovolumeLe y (n * logNormSq) := by
    refine TwistedLattice.covolumeLe_of_normSqAt_le fun i σ ↦ ?_
    obtain ⟨g, -, φ, ⟨-, hφ_short⟩, hφ_eq⟩ := hy i
    rw [normSqAt_targetLattice, ← hφ_eq]
    exact hφ_short g σ
  -- Index: each translate in `t` contributes `2 · errorUnit` per dimension of the source.
  have h_index : D.targetLattice.IndexLe y (D.targetDim * indexPerDim) := by
    have h_errorUnit_nonneg : 0 ≤ D.errorUnit := (HasLogBound.pos D).le
    have hy_int (i : Fin n) : ∃ g ∈ t, y i ∈ D.normalizedPoincare g '' D.integralRamified := by
      obtain ⟨g, hg, φ, ⟨hφ_int, -⟩, hφ_eq⟩ := hy i
      exact ⟨g, hg, φ, hφ_int, hφ_eq⟩
    refine (D.indexLe_normalizedPoincare t hy_int).mono ?_
    calc #t * finrank ℂ D.ramifiedSourceForms * (2 * D.errorUnit)
        ≤ D.targetDim * K * (2 * D.errorUnit) := by grw [ht_card]
      _ = D.targetDim * indexPerDim := by ring

  have hlong := integral_forms_long_cost h_indep h_index h_cov
  have hd : (0:ℝ) < D.targetDim := by exact_mod_cast D.targetDim_pos
  let r : ℝ := n / (D.targetDim:ℝ)
  refine ⟨r, (le_div_iff₀ hd).2 h_many,(div_le_iff₀ hd).2 (by simpa using hn_le),?_⟩
  apply le_of_mul_le_mul_left (a := (D.targetDim : ℝ)) _ hd
  refine hlong.trans_eq ?_
  dsimp only [logNormSq,indexPerDim,loss,r]
  field_simp
  ring

end New
