-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
/-
Adapted material and project-specific additions.
Upstream proof: Levent Alpöge. Readable edition: Copyright 2026 Anthropic, PBC.
Modifications and original contributions: Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
Source details and retained third-party credits: FILE_PROVENANCE_MANIFEST.tsv and ATTRIBUTION.md.
-/
import OrbitalMasses.Determinants.WeightedIdealZetaTwo
import Lib.SiegelWeil.OneVector.SiegelClassSum

/-! Sharper transport of the recovered Gauss-integral and Siegel mass identities:
use exponent u+v+2, save four rank dimensions, and retain the exact 3/2
logarithm factor instead of enlarging it to 4. These are NOT claimed to replace
the underlying Gauss/Siegel mechanisms. The old numerical zeta root is not used. -/
noncomputable section
open NumberField Real MeasureTheory Set New stdLattice Matrix

lemma New.a32_norm_sub_one_le_of_normDensity_eq_rank_eight {E n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] {u : ℕ} (hu : 8 * Core.numInfPlaces E ≤ 2 ^ u) (hn : 4 * u + 8 ≤ Fintype.card n)
    {x : ℂ} (x_ne : x ≠ 0)
    (hx : normDensity ((stdLattice E n : Set (n → 𝔸f E)).indicator 1) 1 =
      x * volÔ E ^ Fintype.card n) :
    ‖x - 1‖ ≤ (2 ^ (u + 1))⁻¹ := by
  -- The density is `∫ F`, where `F z` is the Gauss sum of `L` at `z`.
  let F (z : selfAdjoint (𝔸f E)) : ℂ := ∫ y in (stdLattice E n : Set (n → 𝔸f E)),
    (ψf E ((2⁻¹ : E) * (z.1 * (star y ⬝ᵥ y - 1))) : ℂ)
  have h_integral : ∫ z, F z = x * volÔ E ^ Fintype.card n := by
    rw [← hx, normDensity]
    have h_density : (fun y : n → 𝔸f E ↦
        (((stdLattice E n : Set (n → 𝔸f E)).indicator 1 y : NNReal) : ENNReal)) =
        (stdLattice E n : Set (n → 𝔸f E)).indicator 1 :=
      funext (ENNReal.coe_indicator _ _)
    rw [h_density, withDensity_indicator_one isOpen_stdLattice.measurableSet]
  have F_int : Integrable F := .of_integral_ne_zero (by simp [h_integral, x_ne])
  let C : Set (selfAdjoint (𝔸f E)) := selfAdjointCodifferent E 1
  have meas : MeasurableSet C := (isOpen_selfAdjointCodifferent E 1).measurableSet
  -- The Gauss sum bound `∫ ‖F‖ ≤ ζ(2u + 3) vol L`, where `ζ(2u + 3) ≤ 1 + 2⁻¹ ^ (u + 1)` by `hu`.
  have zeta : idealZeta (Ô E) (u + 1 + u + 2) ^ 1 ≤ .ofReal (1 + 2⁻¹ ^ (u + 1)) :=
    a32_idealZeta_intAdeles_pow_le_two (u + 1) (by grind [finrank_eq_two_mul_card_infinitePlace])
  have gauss : ∫⁻ z, ‖F z‖ₑ ≤ idealZeta (Ô E) (u + 1 + u + 2) * volÔ E ^ Fintype.card n :=
    lintegral_gauss_sum_le_idealZeta (le_two_of_pow_le_ofReal zeta) (by omega) 1
  -- On `C`, of measure `1`, the character is trivial on `L`, so `F = vol L` there:
  -- `y* y - 1 = t + t̄` with `t = (y* y - 1) * traceOneAdele` integral, and
  -- `ψf E ((w + w̄) / 2) = ψf E w` (`ψf_inv_two_mul_add_star`) for `w = z t`.
  have main : ∫ z in C, F z = volÔ E ^ Fintype.card n := by
    have F_eq (z : selfAdjoint (𝔸f E)) (hz : z ∈ C) :
        F z = ∫ _ in (stdLattice E n : Set (n → 𝔸f E)), ((1 : Circle) : ℂ) := by
      refine setIntegral_congr_fun isOpen_stdLattice.measurableSet fun y hy ↦ congrArg _ ?_
      have ht : (star y ⬝ᵥ y - 1) * traceOneAdele ∈ Ô E :=
        mul_mem (sub_mem (star_dotProduct_mem hy hy) (one_mem _)) traceOneAdele_mem
      simpa [← mul_add, ← star_dotProduct] using (ψf_inv_two_mul_add_star _).trans (hz _ ht)
    simpa [C, coe_stdLattice, volume_pi_pi, Measure.real] using
      setIntegral_congr_fun (μ := volume) meas F_eq
  -- The part of `∫ F` off `C` is `(x - 1) vol L`; in `gauss` the part on `C` uses up `vol L`.
  have h_compl : ∫ z in Cᶜ, F z = (x - 1) * volÔ E ^ Fintype.card n := by
    rw [setIntegral_compl meas F_int, h_integral, main, sub_one_mul]
  have h_bound : ‖∫ z in C, F z‖ₑ + ‖∫ z in Cᶜ, F z‖ₑ ≤
      .ofReal (1 + 2⁻¹ ^ (u + 1)) * volÔ E ^ Fintype.card n :=
    calc ‖∫ z in C, F z‖ₑ + ‖∫ z in Cᶜ, F z‖ₑ ≤ (∫⁻ z in C, ‖F z‖ₑ) + ∫⁻ z in Cᶜ, ‖F z‖ₑ :=
        add_le_add (enorm_integral_le_lintegral_enorm _) (enorm_integral_le_lintegral_enorm _)
      _ = ∫⁻ z, ‖F z‖ₑ := lintegral_add_compl _ meas
      _ ≤ .ofReal (1 + 2⁻¹ ^ (u + 1)) * volÔ E ^ Fintype.card n := by
        grw [gauss, ← zeta, pow_one]
  rw [main, h_compl] at h_bound
  have rd_pos : 0 < rootDiscr E := rootDiscr_pos E
  simpa (disch := finiteness) [rd_pos, abs_of_pos, volÔ_eq, ← ENNReal.toReal_le_toReal,
    ENNReal.toReal_add, add_mul] using h_bound

/-- **Masses.** The logarithm of `mass_{j+1} / mass_j`, the ratio of the masses of the genera of
`O_E^(j+1)` and `O_E^j`, is `f log (rd_E^(j+1/2) j! / (2π)^(j+1))` up to `3 / (4 * 2^u)`, for
`j ≥ 4 u + 8` and `8 f ≤ 2^u`. Here `f` is the number of infinite places and `rd_E` the root
discriminant. This is an approximate form of the mass formula for unitary groups (Shimura 1997). -/
lemma New.a32_abs_log_mass_ratio_sub_le_three_quarters (E : Type) [Field E] [CMType E] [WeilData E] (j u : ℕ)
    (hu : 8 * Core.numInfPlaces E ≤ 2 ^ u) (hj : 4 * u + 8 ≤ j) :
    |log (mass E (j + 1)) - log (mass E j) - Core.numInfPlaces E *
      ((j + 1 / 2) * log (rootDiscr E) + log j.factorial - (j + 1) * log (2 * π))| ≤
      3 / (4 * 2 ^ u) := by
  have rd_pos : 0 < rootDiscr E := rootDiscr_pos E
  have mass_succ : 0 < mass E (j + 1) := mass_pos E (j + 1)
  -- Write the density as `x · vol L`; it is not zero, as `mass E j ≠ 0`.
  obtain ⟨x, hx⟩ : ∃ x : ℂ, x * volÔ E ^ Fintype.card (Fin j ⊕ Unit) =
      normDensity ((stdLattice E (Fin j ⊕ Unit) : Set (Fin j ⊕ Unit → 𝔸f E)).indicator 1) 1 :=
    mul_right_surjective₀ (by simp) _
  have siegel : (mass E j : ℂ) = mass E (j + 1) * √√((rootDiscr E ^ Core.numInfPlaces E) ^ 2) *
      (π ^ (j + 1) / j.factorial) ^ Core.numInfPlaces E *
      (x * volÔ E ^ Fintype.card (Fin j ⊕ Unit)) := by
    rw [hx, mass_eq_mass_succ_mul_normDensity E (by omega : 2 ≤ j)]
  have x_ne : x ≠ 0 := fun h ↦ (mass_pos E j).ne' (by simpa [h] using siegel)
  have near : ‖x - 1‖ ≤ (2 ^ (u + 1))⁻¹ :=
    a32_norm_sub_one_le_of_normDensity_eq_rank_eight hu (by simpa using hj.trans j.le_succ) x_ne hx.symm
  -- Take logarithms in Siegel's formula, with `vol L = ((rootDiscr E / 2) ^ f)⁻¹ ^ (j + 1)`: the
  -- difference in the claim is `-log ‖x‖`.
  have h_diff : log (mass E (j + 1)) - log (mass E j) - Core.numInfPlaces E *
      ((j + 1 / 2) * log (rootDiscr E) + log j.factorial - (j + 1) * log (2 * π)) = -log ‖x‖ := by
    have h_log : log ‖(mass E j : ℂ)‖ = log ‖(mass E (j + 1) : ℂ) *
        √√((rootDiscr E ^ Core.numInfPlaces E) ^ 2) *
        (π ^ (j + 1) / j.factorial) ^ Core.numInfPlaces E *
        (x * volÔ E ^ Fintype.card (Fin j ⊕ Unit))‖ := by
      rw [← siegel]
    simp (disch := positivity) [volÔ_eq, abs_of_pos, log_mul, log_div, log_sqrt] at h_log ⊢
    linarith
  -- Finally `|log ‖x‖| ≤ 3 / 2 * ‖x - 1‖`, as `‖x - 1‖ ≤ 1 / 2`.
  have half : ‖x - 1‖ ≤ 1 / 2 := near.trans (by simp [field, pow_succ, one_le_pow₀])
  rw [h_diff, abs_neg]
  calc |log ‖x‖| = |(Complex.log (1 + (x - 1))).re| := by rw [add_sub_cancel, Complex.log_re]
    _ ≤ 3 / 2 * ‖x - 1‖ :=
      (Complex.abs_re_le_norm _).trans (Complex.norm_log_one_add_half_le_self half)
    _ ≤ (3 / 2) * (2 ^ (u + 1))⁻¹ := mul_le_mul_of_nonneg_left near (by norm_num)
    _ = 3 / (4 * 2 ^ u) := by ring
