/-
Park Junhu adapted the construction of proof terms from inherited declarations.
Upstream proof: Levent Alpöge. Readable edition: Copyright 2026 Anthropic, PBC.
Modifications and original contributions: Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
Source details and retained third-party credits: FILE_PROVENANCE_MANIFEST.tsv and ATTRIBUTION.md.
-/
import OrbitalMasses.Determinants.BudgetActual
import OrbitalMasses.Arithmetic.SquareSieve

noncomputable section
namespace TrackA37.Hybrid
open New Fintype Finset Module LinearMap Lean Meta Elab Command
open TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data
attribute [local instance 2000] TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.instIsAdmissibleEFilling
set_option maxHeartbeats 3000000
variable {P : Parameters} (D : Data P)

/-- The two actual operator tests in their original counting and source units. -/
def Mixed : Prop :=
  letI := Fintype.ofFinite D.chosenGL
  ∃ α η : ℝ, 0 ≤ α ∧ 0 ≤ η ∧ 2*α+η ≤ (37/40)*(D.x^63)⁻¹ ∧
    IsNearIsometry ((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀ ∘ₗ scaledPoincare D) α ∧
    D.targetDim * ∑ g : D.chosenGL, hilbertSchmidtNorm
      ((scaledPoincare D).adjoint ∘ₗ D.principalRep (D.spaceY 0) g ∘ₗ scaledPoincare D)^2 ≤
      card D.chosenGL * ((1+η)*D.filling.sourceDim^2)

def Supply := ∀ (P : Parameters) (D : Data P), Mixed D

theorem determinant (h : Mixed D) :
    D.m * D.totalRemainder ≤ (2000001/1000000:ℝ)*(D.f*D.a*D.logB^4) := by
  let := Fintype.ofFinite D.chosenGL
  obtain ⟨_,_,ha,he,hc,hn,hm⟩ := h
  exact Budget.determinant D ha he hc hn hm

/- Replay the cumulative numerical continuation with the two-price determinant
at its unique arithmetic call site. Each substitution must occur in the proof. -/
run_cmd liftTermElabM do
  let oldNS := `TrackA35.Cumulative.Rebuilt.TrackA35.Rank
  let oldQuarter := oldNS ++ `QuarterSupply
  let newNS := `TrackA37.Hybrid
  let mut replacements : NameMap Name := {}
  replacements := replacements.insert (oldNS ++ `determinant) (newNS ++ `determinant)
  for termName in [`prime,`exponential,`rigidity,`onePortfolio,`separating] do
    let old := oldNS ++ termName
    let new := newNS ++ termName
    let .thmInfo thm ← getConstInfo old | throwError "Expected a theorem at {old}"
    let .forallE a dom tail bi := thm.type | throwError "Missing supplier binder at {old}"
    unless ← isDefEq dom (mkConst oldQuarter) do throwError "Unexpected supplier type at {old}"
    let .lam x _ body b := thm.value | throwError "Missing proof abstraction at {old}"
    let replaced := body.replace fun
      | .const n us => (replacements.find? n).map fun target => .const target us
      | _ => none
    if replaced == body then throwError "Missing quantitative consumer at {old}"
    let supply := mkConst `TrackA37.Hybrid.Supply
    let ty := Expr.forallE a supply tail bi
    let val := Expr.lam x supply replaced b
    addDecl (.thmDecl {thm with name := new, type := ty, value := val, all := [new]})
    replacements := replacements.insert old new

theorem nonvanishing (raw : Supply)
    (hs : ∀ t : ℝ, 0<t → ∃ C : ℝ, 0≤C ∧ Sieve.squareSieve t C) :
    DirichletLNonvanishingRightOfHalf := by
  apply separating raw
  intro q _ hq β ρ hβ hρ _
  exact TrackA36.Density.portfolio_of_sieve (Sieve.published_of_square hs) q hq hβ hρ

end TrackA37.Hybrid
