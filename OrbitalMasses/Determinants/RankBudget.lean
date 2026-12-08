/-
Park Junhu adapted the construction of proof terms from inherited declarations.
Upstream proof: Levent Alpöge. Readable edition: Copyright 2026 Anthropic, PBC.
Modifications and original contributions: Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
Source details and retained third-party credits: FILE_PROVENANCE_MANIFEST.tsv and ATTRIBUTION.md.
-/
import OrbitalMasses.Determinants.HistoricalPrice

noncomputable section

namespace TrackA35.Rank
open New Module Finset Filter Real Lean Meta Elab Command

/-- The actual joint raw input at the quarter of the final missing-rank price. -/
def QuarterSupply : Prop :=
  ∀ (P : Parameters) (D : Data P), TrackA34.Repriced.New.Data.RawSupply D ((D.x^63)⁻¹/4)

theorem quarter_of_sixth {P : Parameters} (D : Data P)
    (h : TrackA34.Repriced.New.Data.RawSupply D ((2000001/1000000:ℝ)/D.b^6)) :
    TrackA34.Repriced.New.Data.RawSupply D ((D.x^63)⁻¹/4) := by
  classical
  let := Fintype.ofFinite D.chosenGL
  have he : (2000001/1000000:ℝ)/D.b^6 ≤ (D.x^63)⁻¹/4 := D.le_of_hasLogBound
  exact ⟨h.1.mono he,h.2.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (add_le_add_right he 1) (sq_nonneg _)) (by positivity))⟩

theorem closed_quarter : QuarterSupply := fun _ D ↦
  quarter_of_sixth D (TrackA35.Final.Rebuilt.TrackA34.Repriced.TrackA34.rawSixth D)

theorem orbital_quarter (p : TrackA35.ActualOrbitalPrices) : QuarterSupply := fun P D ↦
  quarter_of_sixth D (TrackA35.Final.Rebuilt.TrackA35.Orbital.TrackA34.rawSixth D (p P D))

theorem family {P : Parameters} (D : Data P)
    (h : TrackA34.Repriced.New.Data.RawSupply D ((D.x^63)⁻¹/4)) :
    ∃ t : Finset D.chosenGL,
      (#t * finrank ℂ D.ramifiedSourceForms : ℝ) ≤ D.targetDim * (66*D.logX) ∧
      (1-(D.x^63)⁻¹)*D.targetDim ≤
        finrank ℂ ↥(⨆ g ∈ t, (TrackA34.Repriced.New.Data.normalizedPoincare D g).range) := by
  classical
  let := Fintype.ofFinite D.chosenGL
  exact TrackA34.Repriced.New.Data.exists_logarithmic_family_of_raw D h.1 h.2

theorem determinant {P : Parameters} (D : Data P)
    (h : TrackA34.Repriced.New.Data.RawSupply D ((D.x^63)⁻¹/4)) :
    D.m * D.totalRemainder ≤ (2000001/1000000:ℝ)*(D.f*D.a*D.logB^4) :=
  TrackA34.Repriced.New.star_inequality_of_logarithmic_family D (family D h)

/- All consumers use the raw input only through the determinant price. Replace
its first binder with the A29 quarter price and recheck their full proof terms. -/
run_cmd liftTermElabM do
  let mut changes : NameMap Name := {}
  changes := changes.insert `TrackA34.Repriced.TrackA30.Sharp.determinant_of_five `TrackA35.Rank.determinant
  for (old,new) in [
    (`TrackA34.Repriced.TrackA30.Sharp.primeRemainder_of_five, `TrackA35.Rank.prime),
    (`TrackA34.Repriced.TrackA31.sharp_prime_exp_bound_of_raw, `TrackA35.Rank.exponential),
    (`TrackA34.Repriced.TrackA31.primePortfolio_order_rigidity_of_raw, `TrackA35.Rank.rigidity),
    (`TrackA34.Repriced.TrackA31.nonvanishing_of_raw_separatingPortfolio, `TrackA35.Rank.onePortfolio),
    (`TrackA34.Repriced.TrackA31.grh_of_raw_separatingPortfolios, `TrackA35.Rank.separating),
    (`TrackA34.Repriced.TrackA31.grh_of_raw_box_portfolio, `TrackA35.Rank.box)] do
    let .thmInfo thm ← getConstInfo old | throwError "Expected a theorem at {old}"
    let .forallE a dom tail bi := thm.type | throwError "Missing raw input at {old}"
    unless ← isDefEq dom (mkConst `TrackA34.Repriced.TrackA31.RawFive) do
      throwError "Unexpected raw input in {old}"
    let .lam x _ body b := thm.value | throwError "Missing proof abstraction at {old}"
    let subst (e : Expr) := e.replace fun
      | .const n us => (changes.find? n).map fun target => .const target us
      | _ => none
    let replaced := subst body
    if replaced == body then throwError "Missing quantitative consumer at {old}"
    let q := mkConst `TrackA35.Rank.QuarterSupply
    let ty := Expr.forallE a q tail bi
    let val := Expr.lam x q replaced b
    addDecl (.thmDecl {thm with name := new, type := ty, value := val, all := [new]})
    changes := changes.insert old new

theorem density (raw : QuarterSupply) (d : TrackA34.FixedDensity) : DirichletLNonvanishingRightOfHalf := by
  apply separating raw
  intro q _ hq β ρ hβ hρ _
  obtain ⟨σ,hσ,hs⟩ := exists_between (lt_min hβ (by norm_num : (1/2:ℝ)<1))
  obtain ⟨θ,h₀,h₁,hcount⟩ := d q hq σ |ρ.im| hσ (lt_min_iff.mp hs).2 (abs_nonneg _)
  exact TrackA34.portfolio_of_sublinear_discard hq (lt_min_iff.mp hs).1.le hρ le_rfl h₀ h₁ hcount

theorem closed_nonvanishing : DirichletLNonvanishingRightOfHalf := box closed_quarter

theorem orbital_nonvanishing (p : TrackA35.ActualOrbitalPrices) (d : TrackA34.FixedDensity) :
    DirichletLNonvanishingRightOfHalf := density (orbital_quarter p) d

/-- A common admissible site is paid at the A29 quarter price on every datum. -/
theorem sparse_nonvanishing (p : TrackA35.ActualOrbitalPrices)
    (hs : ∀ (P : Parameters) (D : Data P), TrackA35.Historical.SparseCut D (D.f*(D.x^63)⁻¹/8))
    (d : TrackA34.FixedDensity) : DirichletLNonvanishingRightOfHalf :=
  density (fun P D ↦ TrackA35.Historical.raw_of_historical_sparse D (p P D) (hs P D)) d

end TrackA35.Rank
