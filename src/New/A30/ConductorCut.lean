/-
Adapted material and project-specific additions.
Upstream proof: Levent Alpöge. Readable edition: Copyright 2026 Anthropic, PBC.
Modifications and original contributions: Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
Source details and retained third-party credits: FILE_PROVENANCE_MANIFEST.tsv and ATTRIBUTION.md.
-/
import New.A30.ConductorShell
import New.A30.LabelMass

/-! The identity contribution to the actual one-prime Bessel trace and the
off-identity contribution have different prices. -/
noncomputable section
open Finset Complex Fintype Matrix
open scoped Classical
namespace New.Data
open Filling
variable {P : Parameters} (D : Data P)
attribute [local instance low] Fintype.ofFinite

lemma re_coeff_one_sub_goodIdempotentAbove_quarter (i : Fin 2) :
    ((1 - D.goodIdempotentAbove i).coeff 1).re ≤ (D.b ^ 8)⁻¹ / 4 := by
  classical
  -- The share of the bad types is at most `f ε + b⁻⁹`, with `ε = (1 + q₂ + 2 r) / p_i`.
  have h_small : D.f * ((1 + P.q₂ D.towerExp + 2 * card D.RowIndex) / D.levelPrime i) +
      Real.exp (-(9 * D.logB)) ≤ (D.b ^ 8)⁻¹ / 4 := D.le_of_hasLogBound
  have h_one_lt_card : 1 < card D.RowIndex := D.nat_lt_of_hasLogBound
  have h_card_lt_prime : card D.RowIndex < D.levelPrime i := D.nat_lt_of_hasLogBound
  have h_ratio_le_one : (1 + P.q₂ D.towerExp + 2 * card D.RowIndex : ℝ) / D.levelPrime i ≤ 1 :=
    D.le_of_hasLogBound
  have h_le_f : 2 * card D.RowIndex *
      (2 * (card D.RowIndex * Real.log (D.levelPrime i)) + 1) * (9 * D.logB) ≤ (D.f : ℝ) :=
    D.le_of_hasLogBound
  exact (re_coeff_one_sub_sum_tupleIdem_le (q := D.levelPrime i) _ (9 * D.logB)
    (card_resField_eq_levelPrime _ i) rfl
    (card_chosenPlaces _ i) h_one_lt_card h_card_lt_prime h_ratio_le_one le_rfl h_le_f).trans
    h_small


/-- The actual local bad trace has loss at most half the inverse eighth
power, using the shared conductor-sensitive shell and the finite-field
count of the omitted Green labels. -/
theorem conductorShell_localTracePrice : D.LocalTracePrice := by
  intro i
  let G := ∀ w : D.filling.chosenPlaces i, GL D.RowIndex (ResField w.val)
  let e := 1-D.goodIdempotentAbove i
  let φ : G →* D.filling.ResidueGL := MonoidHom.mulSingle (fun j : Fin 2 ↦ ∀ w : D.filling.chosenPlaces j, GL D.RowIndex (ResField w.val)) i
  let μ := D.filling.reducedCharMean
  have he : IsCentralProj e := (D.isCentralProj_goodIdempotentAbove i).one_sub
  let a := (D.b^8)⁻¹/4
  have hb : 1000 ≤ D.b := D.le_of_hasLogBound
  have hb0 : 0 < D.b := by linarith
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hC : (e.coeff 1).re ≤ a := D.re_coeff_one_sub_goodIdempotentAbove_quarter i
  have hu : (D.filling.sourceDim : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr D.filling_fits.finrank_levelSpace_eq_sourceDim.2.2.ne'
  have hc1 : D.filling.reducedChar 1 = 1 := by
    apply mul_left_cancel₀ hu
    have h := D.filling.trace_besselTranslate_eq_mul_reducedChar (s:=1) (j:=0) (by simp)
    simpa [Filling.besselTranslate_one, LinearMap.trace_one, Filling.sourceDim] using h.symm
  have hμ1 : μ 1 = 1 := by simp [μ,Filling.reducedCharMean,hc1]
  have hβ : (2/D.b^9)^(D.shape.n) ≤ a := by
    have h2 : 2/D.b^9 ≤ a := by dsimp [a]; field_simp; nlinarith [mul_le_mul_of_nonneg_right hb (pow_nonneg hb0.le 8)]
    have h1 : 2/D.b^9 ≤ 1 := by rw [div_le_one (by positivity)]; linarith [le_self_pow₀ (by linarith : 1≤D.b) (by decide : 9≠0)]
    exact (pow_le_of_le_one (by positivity) h1 (show D.shape.n ≠ 0 from Nat.succ_ne_zero _)).trans h2
  have hτ : ∑ t : G, ‖μ (φ t)‖^2 ≤ 1+a := by
    apply le_trans _ ((D.filling.sum_norm_reducedCharMean_sq_conductor).trans (add_le_add_right hβ 1))
    have hφ : Function.Injective φ := by
      intro x y hxy
      simpa [φ] using congrArg (fun g : D.filling.ResidueGL ↦ g i) hxy
    rw [← sum_image (f:= fun g ↦ ‖μ g‖^2) hφ.injOn]
    exact sum_le_univ_sum_of_nonneg (fun _ ↦ sq_nonneg _)
  let A : Finset G := univ.erase 1
  have htail : ∑ t ∈ A, ‖μ (φ t)‖^2 ≤ a := by
    have ht := Finset.sum_erase_add (s:=univ) (f:=fun t : G ↦ ‖μ (φ t)‖^2) (mem_univ 1)
    simp only [map_one, hμ1, norm_one, one_pow] at ht
    dsimp [A]
    linarith
  have hcoeff : ∑ t ∈ A, ‖e.coeff t‖^2 ≤ a := by
    apply le_trans (sum_le_univ_sum_of_nonneg (fun _ ↦ sq_nonneg _)) _
    exact (Filling.sum_norm_sq_coeff_of_isCentralProj he).le.trans hC
  have herr : ‖∑ t ∈ A, e.coeff t * μ (φ t)‖ ≤ a := by
    apply (abs_le_of_sq_le_sq' _ ha).2
    calc _ ≤ (∑ t ∈ A, ‖e.coeff t‖ * ‖μ (φ t)‖)^2 := by grw [norm_sum_le, norm_mul_le]
         _ ≤ _ := sum_mul_sq_le_sq_mul_sq _ _ _
         _ ≤ a^2 := by rw [sq]; gcongr
  have hmean : ∑ s : G, e.coeff s * D.filling.reducedChar (φ s) = ∑ s : G, e.coeff s * μ (φ s) := by
    have hh (g : D.filling.ResidueGL) : ∑ s : G, e.coeff s * D.filling.reducedChar (g*φ s*g⁻¹) =
        ∑ s : G, e.coeff s * D.filling.reducedChar (φ s) := by
      refine Fintype.sum_equiv (MulAut.conj (g i)) _ _ fun s ↦ ?_
      have hs : g*φ s*g⁻¹ = φ (g i*s*(g i)⁻¹) := Function.eq_update_iff.2 (by simp +contextual [φ])
      rw [hs,EquivLike.coe_coe,MulAut.conj_apply,he.2]
    simp only [μ, Filling.reducedCharMean, mul_expect, ← expect_sum_comm, hh,
      Fintype.expect_const]
  have htotal : (∑ s : G, e.coeff s * μ (φ s)).re ≤ a+a := by
    have ht := Finset.sum_erase_add (s:=univ) (f:=fun s : G ↦ e.coeff s * μ (φ s)) (mem_univ 1)
    rw [← ht, φ.map_one, hμ1, mul_one, add_re]
    exact add_le_add ((re_le_norm _).trans herr) hC
  have ht := D.singlePrimeBesselTrace_eq_reducedChar i e
  change D.singlePrimeBesselTrace i e ≤ _
  rw [ht]
  change (D.filling.sourceDim:ℝ) * (∑ s : G, e.coeff s * D.filling.reducedChar (φ s)).re ≤ _
  rw [hmean]
  calc _ ≤ (D.filling.sourceDim:ℝ) * (a+a) := mul_le_mul_of_nonneg_left htotal (by positivity)
       _ = _ := by dsimp [a]; ring
/-- On every datum, the conductor-sensitive local argument gives the
projected-source estimate without a local-trace premise. -/
theorem projectedSource_conductorShell :
    IsNearIsometry ((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀ ∘ₗ D.scaledPoincare)
      ((D.b^8)⁻¹ + (2 + 4*Real.sqrt ((D.b^8)⁻¹/2))/D.b^15) := by
  have hδ : 0 ≤ (D.b^8)⁻¹/2 := by positivity
  have h := D.projectedSource_share_of_localTrace hδ (fun i ↦ by
    convert D.conductorShell_localTracePrice i using 1
    congr 3
    exact Subsingleton.elim _ _)
  exact h.mono (le_of_eq (by ring))
end New.Data
