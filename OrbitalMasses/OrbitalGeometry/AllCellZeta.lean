-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
/-
Park Junhu adapted the construction of proof terms from inherited declarations.
Upstream proof: Levent Alpöge. Readable edition: Copyright 2026 Anthropic, PBC.
Modifications and original contributions: Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
Source details and retained third-party credits: FILE_PROVENANCE_MANIFEST.tsv and ATTRIBUTION.md.
-/
import OrbitalMasses.OrbitalGeometry.AllCell
import OrbitalMasses.OrbitalGeometry.RankAdaptiveMassRatio
import Lean.Util.ReplaceExpr

noncomputable section
namespace New.Data
open Finset Real NumberField
variable {P : Parameters} (D : Data P)

/-- The rank-adaptive series gives sixteen dyadic units independently of the
interval length. There are at least eight ranks in the original mass budget. -/
theorem rankAdaptive_filling_mass_budget :
    |∑ i ∈ Ico D.k D.r, (log (mass D.E (i+1)) - log (mass D.E i) -
      D.f*((i+1/2)*log D.rootDisc + log i.factorial-(i+1)*log (2*π)))| ≤
      log (1+D.b⁻¹^9)-2*(D.f*(2/D.N)) := by
  have hp : 8*D.f ≤ 2^D.ϱ := D.nat_le_of_hasLogBound
  have hk : 4*D.ϱ+12 ≤ D.k := D.nat_le_of_hasLogBound
  have hm : 9 ≤ D.m := D.nat_le_of_hasLogBound
  have hlen : 8 ≤ D.r-D.k := by have h := D.r_add_one; omega
  refine (New.a32_rank_adaptive_mass_ratio_sum_le D.E D.k D.r D.ϱ hp hk).trans
    (le_trans ?_ D.sum_two_div_two_pow_le_log_sub)
  rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
  have hlen' : (8:ℝ) ≤ (D.r-D.k : ℕ) := by exact_mod_cast hlen
  have h2 : (0:ℝ) ≤ 2/2^D.ϱ := by positivity
  convert mul_le_mul_of_nonneg_right hlen' h2 using 1
  ring

/-- The second input is the pointwise sphere-mass estimate for the Siegel
constant branch of the original admissibility construction. -/
theorem independent_sphere_mass_budget {i : ℕ} (hi : D.k ≤ i) :
    |log (∏ v : D.Φ, D.unitSphereMass (i+1) v) -
      (log (mass D.E i) - log (mass D.E (i+1)))| ≤ 2/2^D.ϱ := by
  have hp : 8*D.f ≤ 2^D.ϱ := D.nat_le_of_hasLogBound
  have hk : 4*D.ϱ+12 ≤ D.k := D.nat_le_of_hasLogBound
  rw [log_prod_unitSphereMass, ← neg_sub (log (mass D.E (i+1))), neg_sub_neg]
  exact New.a32_abs_log_mass_ratio_sub_le D.E i D.ϱ hp (hk.trans hi)

end New.Data

namespace TrackA34.MassIntegration
open Lean

/-- Replay the named proof or definition, replacing the listed constants
in both its type and value and submitting the result as a fresh declaration.
This keeps the inherited mass algebra and point choices literally intact. -/
private def substitute (rewrites : NameMap Name) (old fresh : Name) : CoreM Unit := do
  let rewriteExpr (e : Expr) := e.replace fun
    | .const n us => (rewrites.find? n).map fun n' ↦ Expr.const n' us
    | _ => none
  match ← getConstInfo old with
  | .thmInfo v =>
    addDecl (.thmDecl {v with name := fresh, type := rewriteExpr v.type, value := rewriteExpr v.value, all := [fresh]})
  | .defnInfo v =>
    addDecl (.defnDecl {v with name := fresh, type := rewriteExpr v.type, value := rewriteExpr v.value, all := [fresh]})
  | _ => throwError "Expected a theorem or definition at {old}"

-- These are precisely the affected consumers between the two proved mass
-- inputs and the actual amplitude-block identity, in dependency order.
run_cmd Lean.Elab.Command.liftCoreM do
  let mut rewrites : NameMap Name := {}
  rewrites := rewrites.insert `New.Data.abs_sum_log_mass_ratio_sub_le
    `New.Data.rankAdaptive_filling_mass_budget
  rewrites := rewrites.insert `New.Data.abs_log_prod_unitSphereMass_sub_le
    `New.Data.independent_sphere_mass_budget
  let downstream := [
    (`New.Data.abs_log_mainSecondMoment_div_identitySecondMoment_sub_le, `New.Data.a34_log_main_identity_mass_ratio),
    (`New.Data.mainSecondMoment_div_identitySecondMoment_mem_Icc, `New.Data.a34_main_identity_mass_ratio),
    (`New.Data.prod_frameMass_mul_le, `New.Data.a34_prod_frameMass_mul_le),
    (`New.Data.card_sq_mul_mass_mul_prod_le, `New.Data.a34_card_sq_mul_mass_mul_prod_le),
    (`New.Data.card_mul_card_classes_mul_prod_le, `New.Data.a34_card_mul_card_classes_mul_prod_le),
    (`New.Data.scaledSiegelConst_le, `New.Data.a34_scaledSiegelConst_le),
    (`New.Data.instIsAdmissibleEFilling, `New.Data.independentMassAdmissible),
    (`New.Data.exists_poincareAt_eq_poincareMap_comp, `New.Data.a34_exists_poincareAt_eq),
    (`New.Data.besselPoint, `New.Data.a34_besselPoint),
    (`New.Data.besselForm._proof_1, `New.Data.a34_besselForm_aux),
    (`New.Data.besselForm, `New.Data.a34_besselForm),
    (`New.Data.poincare, `New.Data.a34_poincare),
    (`New.Data.poincare_eq_poincareMap_comp, `New.Data.a34_poincare_eq),
    (`New.Data.scaledPoincare, `New.Data.scaledPoincareZeta),
    (`New.Data.scaledPoincare.eq_1, `New.Data.a34_scaledPoincare_eq),
    (`New.Data.hasAmplitudeBlocks_scaledPoincare, `New.Data.a34_hasAmplitudeBlocks)]
  for (old, fresh) in downstream do
    substitute rewrites old fresh
    rewrites := rewrites.insert old fresh

end TrackA34.MassIntegration

namespace New.Data
open Matrix InnerProductSpace
variable {P : Parameters} (D : Data P)


attribute [local instance] New.Data.independentMassAdmissible

attribute [-instance] New.Data.instIsAdmissibleEFilling in
open scoped Classical in
/-- Complete canonical fourth-order remainder with the actual operator
constructed using the independent numerical zeta estimates on both arms. -/
theorem scaledPoincareZeta_fourth_of_allcell_link {a : ℝ} (ha : 1 ≤ a) (ha9 : a ≤ 9)
    (hlink : D.filling.a32CanonicalLinkMoment Set.univ ≤ ENNReal.ofReal
      (((a-6/D.b^18)/D.b^4)*D.filling.mainSecondMoment*D.filling.unipotentCovolume^2)) :
    (∑ s : D.filling.ResidueGL,
      (∑ l : Fin D.shape.n, ∑ w : D.filling.chosenPlaces 0, D.filling.a32ActualShallowWeight w l s) *
      hilbertSchmidtNorm (D.scaledPoincareZeta.adjoint ∘ₗ D.levelRepresentation s ∘ₗ
        D.scaledPoincareZeta-D.filling.besselTranslate s)^2) ≤ a/D.b^4*D.filling.mainSecondMoment := by
  rw [D.a34_hasAmplitudeBlocks.a32_canonical_remainder_eq_remaining_blocks D.filling]
  obtain ⟨hbudget,hprice⟩ := D.filling.allcell_fourth_simple_price ha ha9
  apply D.filling.full_remaining_fourth_of_allcell_link Set.univ (by linarith : 0 ≤ a) hbudget
  refine hlink.trans (ENNReal.ofReal_le_ofReal ?_)
  have hM : 0 ≤ D.filling.mainSecondMoment := Filling.mainSecondMoment_nonneg
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hprice hM) (sq_nonneg _)

end New.Data
