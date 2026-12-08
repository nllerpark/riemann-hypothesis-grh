/-
Adapted material and project-specific additions.
Upstream proof: Levent Alpöge. Readable edition: Copyright 2026 Anthropic, PBC.
Modifications and original contributions: Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
Source details and retained third-party credits: FILE_PROVENANCE_MANIFEST.tsv and ATTRIBUTION.md.
-/
import Portfolio.MixedPhaseSelection
import New.Reduction.RamifiedPoincare

noncomputable section
namespace New.Data
open Module Finset LinearMap Submodule Real Filling Fintype Function MonoidAlgebra Representation
open scoped Classical
variable {P : Parameters} (D : Data P)

/-- Uncentered terminal Cauchy estimate on the actual good Poincaré translates,
supplied by precisely the same source-error and global raw moment inequalities. -/
theorem hasTerminalSpread_goodPoincare_of_budget [Fintype D.chosenGL] {ε : ℝ}
    (hnear : IsNearIsometry ((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀ ∘ₗ D.scaledPoincare) ε)
    (hraw : D.targetDim * ∑ g : D.chosenGL,
      hilbertSchmidtNorm (D.scaledPoincare.adjoint ∘ₗ D.principalRep (D.spaceY 0) g ∘ₗ
          D.scaledPoincare)^2 ≤
      card D.chosenGL * ((1+ε)*D.filling.sourceDim^2)) :
    Portfolio.SPADESHS.HasTerminalSpread D.goodPoincare ε := by
  let ρ : Representation ℂ D.chosenGL (D.principalForms (D.spaceY 0)) := D.principalRep (D.spaceY 0)
  have h_unitary (s : D.chosenGL) (x y : D.principalForms (D.spaceY 0)) :
      inner ℂ (ρ s x) (ρ s y) = inner ℂ x y := Space.inner_formRep ..
  have h_comm (s : D.chosenGL) : Commute (ρ.asAlgebraHom D.e₀) (ρ s) := by
    simpa using ((D.isCentralProj_e₀.2.commute (.single s 1)).map ρ.asAlgebraHom).symm
  have h_isom : ∀ U : Submodule ℂ (EuclideanSpace ℂ (D.filling.Classes × D.filling.BesselCoord)),
      (finrank ℂ U : ℝ) - ε *
        finrank ℂ (EuclideanSpace ℂ (D.filling.Classes × D.filling.BesselCoord)) ≤
      Portfolio.SPADESHS.hsNorm
        ((ρ.asAlgebraHom D.e₀ ∘ₗ D.scaledPoincare) ∘ₗ U.starProjection.toLinearMap) ^ 2 := by
    intro U
    exact hnear U
  have h_moment : (finrank ℂ (ρ.asAlgebraHom D.e₀).range : ℝ) *
      ∑ s : D.chosenGL,
        Portfolio.SPADESHS.hsNorm (D.scaledPoincare.adjoint ∘ₗ ρ s ∘ₗ D.scaledPoincare) ^ 2 ≤
      card D.chosenGL * ((1 + ε) *
        (finrank ℂ (EuclideanSpace ℂ (D.filling.Classes × D.filling.BesselCoord)) : ℝ) ^ 2) := by
    rw [finrank_source_eq_sourceDim]
    exact hraw
  intro F
  obtain ⟨s, hs⟩ := Portfolio.SPADESHS.terminal_spread_of_moment h_unitary
    (D.isCentralProj_e₀.isSymmetricProjection h_unitary) h_comm D.targetDim_pos (by
      have h := D.filling_fits.finrank_levelSpace_eq_sourceDim.2.2
      exact_mod_cast (show (0:ℝ) < finrank ℂ (EuclideanSpace ℂ (D.filling.Classes × D.filling.BesselCoord)) by rw [finrank_source_eq_sourceDim]; exact_mod_cast h)) h_isom h_moment F
  refine ⟨s, ?_⟩
  rwa [D.comap_scaledPoincare_eq_comap_goodPoincare s F,
    (D.sourceFormCoords.symm.ofSubmodule' _).finrank_eq,
    ← D.sourceFormCoords.finrank_eq] at hs

end New.Data
