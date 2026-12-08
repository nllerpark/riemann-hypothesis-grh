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

/-! Independent numerical mass bounds with separately chosen degree and decay
parameters. The exact rank condition is retained. Gauss/Siegel identities are
explicit recovered inputs; no legacy numerical density/mass bound is used. -/
noncomputable section
open NumberField Real MeasureTheory Set New stdLattice Matrix

lemma New.a32_normDensity_decoupled_le {E n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] {u v : ℕ} (hv : Module.finrank ℚ E ≤ 2 ^ v)
    (hn : 2 * (u + v + 3) ≤ Fintype.card n)
    {x : ℂ} (x_ne : x ≠ 0)
    (hx : normDensity ((stdLattice E n : Set (n → 𝔸f E)).indicator 1) 1 =
      x * volÔ E ^ Fintype.card n) :
    ‖x - 1‖ ≤ (2 ^ u)⁻¹ := by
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
  -- Independent Euler price at u+v+2; the degree parameter is fixed.
  have zeta : idealZeta (Ô E) (u + v + 2) ^ 1 ≤ .ofReal (1 + 2⁻¹ ^ u) :=
    a32_idealZeta_intAdeles_pow_le_two u (by simpa using hv)
  have gauss : ∫⁻ z, ‖F z‖ₑ ≤ idealZeta (Ô E) (u + v + 2) * volÔ E ^ Fintype.card n :=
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
      .ofReal (1 + 2⁻¹ ^ u) * volÔ E ^ Fintype.card n :=
    calc ‖∫ z in C, F z‖ₑ + ‖∫ z in Cᶜ, F z‖ₑ ≤ (∫⁻ z in C, ‖F z‖ₑ) + ∫⁻ z in Cᶜ, ‖F z‖ₑ :=
        add_le_add (enorm_integral_le_lintegral_enorm _) (enorm_integral_le_lintegral_enorm _)
      _ = ∫⁻ z, ‖F z‖ₑ := lintegral_add_compl _ meas
      _ ≤ .ofReal (1 + 2⁻¹ ^ u) * volÔ E ^ Fintype.card n := by
        grw [gauss, ← zeta, pow_one]
  rw [main, h_compl] at h_bound
  have rd_pos : 0 < rootDiscr E := rootDiscr_pos E
  simpa (disch := finiteness) [rd_pos, abs_of_pos, volÔ_eq, ← ENNReal.toReal_le_toReal,
    ENNReal.toReal_add, add_mul] using h_bound

/-- Consecutive mass-log error. The field degree parameter v stays fixed while
u may increase with j, with exact condition 2(u+v+3)<=j+1. -/
lemma New.a32_mass_error_decoupled_le (E : Type) [Field E] [CMType E] [WeilData E] (j u v : ℕ)
    (hu : 1 ≤ u) (hv : Module.finrank ℚ E ≤ 2 ^ v)
    (hj : 2 * (u + v + 3) ≤ j + 1) :
    |log (mass E (j + 1)) - log (mass E j) - Core.numInfPlaces E *
      ((j + 1 / 2) * log (rootDiscr E) + log j.factorial - (j + 1) * log (2 * π))| ≤
      3 / (2 * 2 ^ u) := by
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
  have near : ‖x - 1‖ ≤ (2 ^ u)⁻¹ :=
    a32_normDensity_decoupled_le hv (by simpa using hj) x_ne hx.symm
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
  have hp : (2:ℝ) ≤ 2 ^ u := by
    simpa using (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hu)
  have half : ‖x - 1‖ ≤ 1 / 2 := near.trans (by
    simpa using inv_anti₀ (by norm_num : (0:ℝ)<2) hp)
  rw [h_diff, abs_neg]
  calc |log ‖x‖| = |(Complex.log (1 + (x - 1))).re| := by rw [add_sub_cancel, Complex.log_re]
    _ ≤ 3 / 2 * ‖x - 1‖ :=
      (Complex.abs_re_le_norm _).trans (Complex.norm_log_one_add_half_le_self half)
    _ ≤ (3 / 2) * (2 ^ u)⁻¹ := mul_le_mul_of_nonneg_left near (by norm_num)
    _ = 3 / (2 * 2 ^ u) := by ring
