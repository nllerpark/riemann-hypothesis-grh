/-
Park Junhu adapted the construction of proof terms from inherited declarations.
Upstream proof: Levent Alpöge. Readable edition: Copyright 2026 Anthropic, PBC.
Modifications and original contributions: Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
Source details and retained third-party credits: FILE_PROVENANCE_MANIFEST.tsv and ATTRIBUTION.md.
-/
import OrbitalMasses.OrbitalGeometry.RegionActual

noncomputable section
namespace TrackA38.RegionEndpoint
open New Real Finset Filter Data Module Submodule Lean Meta Elab Command

def Supply := ∀ (P : Parameters) (D : Data P), Region.Mixed D
attribute [local instance 2000] TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.instIsAdmissibleEFilling

/-- Uniform cost after retaining the unrounded rank and the two small charges. -/
theorem determinant_of_family {P : Parameters} (D : Data P)
    (family : ∃ t : Finset D.chosenGL, (#t*finrank ℂ D.ramifiedSourceForms:ℝ) ≤
      D.targetDim*(66*D.logX) ∧ (1-(D.x^63)⁻¹)*D.targetDim ≤ finrank ℂ
        ↥(⨆ g ∈ t,(TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.normalizedPoincare D g).range)) :
    D.m * D.totalRemainder ≤ (2+3/(1000000000000-1):ℝ)*(D.f*D.a*D.logB^4) := by
  let S : ℝ := D.f*D.a*D.logB^4
  let v := (D.x^63)⁻¹
  have hv : v ≤ 1/1000000000000 := D.le_of_hasLogBound
  obtain ⟨r,hr,hr',hcost⟩ := TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.exists_rank_collision D (66 * D.logX) v family
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hcharge : D.b + v*D.completionHeight ≤ S / 1000000000000 := by
    dsimp only [v, completionHeight, S]
    have hmain : (D.x^63)⁻¹ * (D.x^99 + D.x^75*D.b+D.b) =
        D.x^36 + D.b*D.x^12 + D.b/(D.x^63) := by field_simp
    rw [hmain]
    have h₁ : D.x^36 ≤ D.b*D.x^12 := D.le_of_hasLogBound
    have h₂ : D.b/D.x^63 ≤ D.b*D.x^12 := D.le_of_hasLogBound
    have h₃ : D.b ≤ D.b*D.x^12 := D.le_of_hasLogBound
    have h₄ : 4000000000000 * (D.b*D.x^12) ≤ D.f*D.a*D.logB^4 := D.le_of_hasLogBound
    linarith only [h₁,h₂,h₃,h₄]
  have hindex : 4*(66*D.logX)*D.errorUnit ≤ S / 1000000000000 := by
    have hrates : 264*D.logX ≤ D.logB / 1000000000000 := by
      have hx : 100 ≤ D.logX₁ := by
        linarith only [D.logX_le_logX₁,D.constantBound_le,D.mul_log_logB_le_logX,(le_constantBound (P:=P)).1]
      have hpow : D.logX₁^6 ≤ D.logB := by
        have h := Real.exp_le_exp.mpr D.log_logX₁_le_log_logB
        have hp : 0 < D.logX₁ := by linarith
        have he : (6:ℝ)*Real.log D.logX₁ = Real.log (D.logX₁^6) := (Real.log_pow _ 6).symm
        rwa [he,Real.exp_log (pow_pos hp _),Real.exp_log (Data.HasLogBound.pos D)] at h
      have h5 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤100) hx 5
      have hx6 : 264000000*D.logX₁ ≤ D.logX₁^6 := by
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_right (by norm_num at h5; linarith only [h5]) (by linarith)
      linarith only [D.logX_le_logX₁,hx6,hpow]
    calc 4*(66*D.logX)*D.errorUnit = (264*D.logX)*D.errorUnit := by ring
         _ ≤ (D.logB/1000000000000)*D.errorUnit :=
           mul_le_mul_of_nonneg_right hrates (HasLogBound.pos D).le
         _ = S/1000000000000 := by dsimp [S, Data.errorUnit]; ring
  have hH := mul_le_mul_of_nonneg_right (show 1-r ≤ v by linarith) D.completionHeight_pos.le
  have hA := mul_le_mul_of_nonneg_right hr' D.mainAmount_nonneg
  have hlow : (1-1/1000000000000:ℝ)*S ≤ r*S :=
    mul_le_mul_of_nonneg_right (by linarith only [hr,hv]) hS
  change D.mainAmount - S - D.b ≤ r*(D.mainAmount-D.m*D.totalRemainder+S)+
    4*(66*D.logX)*D.errorUnit+(1-r)*D.completionHeight at hcost
  change D.m*D.totalRemainder ≤ (2+3/(1000000000000-1):ℝ)*S
  apply le_of_mul_le_mul_left (a := r) _ (by linarith only [hr,hv])
  have hlast : (1+r)*S+2*(S/1000000000000) ≤ r*((2+3/(1000000000000-1))*S) := by
    nlinarith only [hlow]
  nlinarith only [hcost,hH,hA,hlast,hindex,hcharge]


theorem determinant {P : Parameters} (D : Data P) (h : Region.Mixed D) :
    D.m*D.totalRemainder ≤ (2+3/(1000000000000-1):ℝ)*(D.f*D.a*D.logB^4) := by
  let := Fintype.ofFinite D.chosenGL
  obtain ⟨_,_,hf,hn,hm⟩ := h
  exact determinant_of_family D (Region.family D hf hn hm)

/- Recheck the exact fixed-trajectory transfers and each successive Landau
and portfolio consumer on the enlarged region, replacing their actual proof edges. -/
run_cmd liftTermElabM do
  let oldNum := `TrackA37.Rounding
  let oldEnd := `TrackA37.SharpEndpoint
  let here := `TrackA38.RegionEndpoint
  let mut repl : NameMap Name := {}
  repl := repl.insert `TrackA37.Hybrid.Supply (here++`Supply)
  repl := repl.insert (oldNum++`determinant) (here++`determinant)
  let mut prior := oldNum++`determinant
  for (ns,n) in [(oldNum,`signed_fixed),(oldNum,`signed_uniform),(oldEnd,`exponential_fixed),
    (oldEnd,`exponential),(oldEnd,`rigidity),(oldEnd,`onePortfolio),(oldEnd,`separating),(oldEnd,`nonvanishing)] do
    let old := ns++n
    let .thmInfo d ← getConstInfo old | throwError "Expected theorem {old}"
    unless d.value.getUsedConstants.contains prior do throwError "Missing quantitative edge {old} → {prior}"
    let change (e : Expr) := e.replace fun
      | .const m us => (repl.find? m).map fun dst ↦ .const dst us
      | _ => none
    let fresh := here++n
    addDecl (.thmDecl {d with name := fresh, type := change d.type, value := change d.value, all := [fresh]})
    repl := repl.insert old fresh
    prior := old

end TrackA38.RegionEndpoint
