-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
/-
Park Junhu adapted the construction of proof terms from inherited declarations.
Upstream proof: Levent Alpöge. Readable edition: Copyright 2026 Anthropic, PBC.
Modifications and original contributions: Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
Source details and retained third-party credits: FILE_PROVENANCE_MANIFEST.tsv and ATTRIBUTION.md.
-/
import OrbitalMasses.OrbitalGeometry.NormalizerPrice
import OrbitalMasses.Determinants.CompressionActual

noncomputable section
open scoped Classical
namespace TrackA39.NormalizerEndpoint
open New Finset Fintype Lean Meta Elab Command
open TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data
attribute [local instance 2000] TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.instIsAdmissibleEFilling
attribute [local instance low] Fintype.ofFinite
variable {P : Parameters} (D : Data P)

def Priced : Prop := ∃ (w₀ : D.filling.chosenPlaces 0) (w₁ : D.filling.chosenPlaces 1)
    (a m c b : ℝ), Compression.Feasible D a m ∧ 0≤c ∧ 0≤b ∧
    IsNearIsometry ((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀ ∘ₗ scaledPoincare D) a ∧
    Normalizer.totalPrice D w₀ w₁ c b ≤ (1+m)*D.filling.mainSecondMoment

theorem mixed (h : Priced D) : Compression.Mixed D := by
  let := Fintype.ofFinite D.chosenGL
  obtain ⟨w₀,w₁,a,m,c,b,hf,hc,hb,hn,hp⟩ := h
  exact ⟨a,m,hf,hn,D.a32_cumulative_mixed_of_total m
    ((Normalizer.total_bound D w₀ w₁ hb hc).1.trans hp)⟩

def Supply := ∀ (P : Parameters) (D : Data P), Priced D

theorem determinant (h : Priced D) :
    D.m*D.totalRemainder ≤ (2+3/(1000000000000-1):ℝ)*(D.f*D.a*D.logB^4) := by
  let := Fintype.ofFinite D.chosenGL
  obtain ⟨a,m,hf,hn,hm⟩ := mixed D h
  exact Compression.determinant D hf hn hm

run_cmd liftTermElabM do
  let prev := `TrackA38.RegionEndpoint
  let here := `TrackA39.NormalizerEndpoint
  let mut repl : NameMap Name := {}
  repl := repl.insert (prev++`Supply) (here++`Supply)
  repl := repl.insert (prev++`determinant) (here++`determinant)
  let mut prior := prev++`determinant
  for n in [`signed_fixed,`signed_uniform,`exponential_fixed,
      `exponential,`rigidity,`onePortfolio,`separating,`nonvanishing] do
    let old := prev++n
    let .thmInfo d ← getConstInfo old | throwError "Expected theorem {old}"
    unless d.value.getUsedConstants.contains prior do throwError "Missing predecessor {old} → {prior}"
    let change (e : Expr) := e.replace fun
      | .const m us => (repl.find? m).map fun dst ↦ .const dst us
      | _ => none
    let fresh := here++n
    addDecl (.thmDecl {d with name := fresh, type := change d.type, value := change d.value, all := [fresh]})
    repl := repl.insert old fresh
    prior := old

end TrackA39.NormalizerEndpoint
