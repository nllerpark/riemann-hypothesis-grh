-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
/-
Park Junhu adapted the construction of proof terms from inherited declarations.
Upstream proof: Levent Alpöge. Readable edition: Copyright 2026 Anthropic, PBC.
Modifications and original contributions: Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
Source details and retained third-party credits: FILE_PROVENANCE_MANIFEST.tsv and ATTRIBUTION.md.
-/
import OrbitalMasses.FourierAnalysis.Spectral

noncomputable section
open scoped Classical
open New New.Filling NumberField Finset Fintype TrackA39 TrackA38.Region
open TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data
namespace TrackA40.Dimension
attribute [local instance 2000] TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.instIsAdmissibleEFilling
attribute [local instance low] Fintype.ofFinite
variable {P : Parameters} (D : Data P)
private abbrev T := scaledPoincare D

def exactMass : ℝ := Nat.card D.chosenGL * D.filling.sourceDim^2 / D.targetDim


theorem sum_eq [Fintype D.chosenGL] :
    (∑ s, residueWeight D s) = ∑ g : D.chosenGL, hilbertSchmidtNorm
      ((T D).adjoint ∘ₗ D.principalRep (D.spaceY 0) g ∘ₗ T D)^2 := by
  refine Finset.sum_equiv (κ:=D.chosenGL) (Equiv.piCurry _).symm (by simp) fun s _ ↦ ?_
  rw [residueWeight,New.Data.levelRepresentation_apply]
  congr 4

theorem raw_price_iff [Fintype D.chosenGL] (k : ℝ) :
    (∑ s, residueWeight D s) ≤ k * exactMass D ↔
    D.targetDim * ∑ g : D.chosenGL, hilbertSchmidtNorm
      ((T D).adjoint ∘ₗ D.principalRep (D.spaceY 0) g ∘ₗ T D)^2 ≤
      Fintype.card D.chosenGL*(k*D.filling.sourceDim^2) := by
  rw [sum_eq,exactMass,Nat.card_eq_fintype_card,← mul_div_assoc,
    le_div_iff₀ (by exact_mod_cast D.targetDim_pos : (0:ℝ) < D.targetDim)]
  constructor <;> intro h <;> linarith only [h]

def Priced : Prop := operatingLoss D + ramification D < 1 ∧
    1 ≤ capacity D (operatingLoss D) ∧
    (∑ s, residueWeight D s) ≤ capacity D (operatingLoss D)*exactMass D


theorem determinant (h : Priced D) :
    D.m*D.totalRemainder ≤ (2+3/(1000000000000-1):ℝ)*(D.f*D.a*D.logB^4) := by
  let := Fintype.ofFinite D.chosenGL
  obtain ⟨hr,hc,hp⟩ := h
  let a := operatingLoss D
  let k := capacity D a
  have hm : 1+(k-1) = k := by ring
  apply Compression.determinant D (a:=a) (m:=k-1)
  · exact (feasible_iff D _ _).2 ⟨le_max_left _ _,hr,sub_nonneg.mpr hc,hm.le⟩
  · exact (near_iff D a).2 (le_max_right _ _)
  · rw [hm]
    exact (raw_price_iff D k).1 hp

def Supply := ∀ (P : Parameters) (D : Data P), Priced D

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let prev := `TrackA38.RegionEndpoint
  let here := `TrackA40.Dimension
  let mut replacements : NameMap Name := {}
  replacements := replacements.insert (prev++`Supply) (here++`Supply)
  replacements := replacements.insert (prev++`determinant) (here++`determinant)
  let mut prior := prev++`determinant
  for n in [`signed_fixed,`signed_uniform,`exponential_fixed,`exponential,
      `rigidity,`onePortfolio,`separating,`nonvanishing] do
    let .thmInfo d ← getConstInfo (prev++n) | throwError "Missing theorem {n}"
    unless d.value.getUsedConstants.contains prior do throwError "Missing predecessor {prior}"
    let change (e : Expr) := e.replace fun
      | .const name us => (replacements.find? name).map fun dst ↦ .const dst us
      | _ => none
    let fresh := here++n
    addDecl (.thmDecl {d with name:=fresh, type:=change d.type, value:=change d.value, all:=[fresh]})
    prior := prev++n
    replacements := replacements.insert prior fresh

end TrackA40.Dimension
