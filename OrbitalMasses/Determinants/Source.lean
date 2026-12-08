-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.FourierAnalysis.Bessel
import OrbitalMasses.OrbitalGeometry.RootIncidence

noncomputable section
namespace New.Data
open Matrix Complex Finset Fintype Filling NumberField
open scoped Classical
attribute [local instance low] Fintype.ofFinite
variable {P : Parameters} (D : Data P)

/-- Insert the independently priced central traces at the actual projected-source
consumer. Its geometric amplitude and unprojected near-isometry inputs are inherited. -/
theorem projectedSource_half_count :
    IsNearIsometry ((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀ ∘ₗ D.scaledPoincare)
      (D.localCountPrice+(2+4*Real.sqrt (D.localCountPrice/2))/D.b^15) := by
  have hp : 0 ≤ D.localCountPrice/2 := (div_nonneg (Real.exp_pos _).le (by norm_num))
  have H := D.projectedSource_share_of_localTrace hp (fun i ↦ by
    have h := D.badTrace_half_countPrice i
    unfold singlePrimeBesselTrace at h
    convert h using 1
    congr 3
    exact Subsingleton.elim _ _)
  exact H.mono (by linarith)

private theorem half_count_price_le_sixth :
    D.localCountPrice+(2+4*Real.sqrt (D.localCountPrice/2))/D.b^15 ≤
      (2000001/1000000:ℝ)/D.b^6 := by
  have hq : D.localCountPrice/2 ≤ 1 := by
    have he : D.localCountPrice ≤ 1 := by unfold localCountPrice; exact D.le_of_hasLogBound
    linarith
  have hs := (Real.sqrt_le_sqrt hq).trans_eq Real.sqrt_one
  have htail : (2+4*Real.sqrt (D.localCountPrice/2))/D.b^15 ≤ 6/D.b^15 :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hprice : D.localCountPrice+6/D.b^15 ≤ (2000001/1000000:ℝ)/D.b^6 := by
    unfold localCountPrice
    exact D.le_of_hasLogBound
  exact (add_le_add le_rfl htail).trans hprice


/-- A fourth-order histogram may be used directly without establishing the tighter
sixth-order estimate for the mixed term. -/
theorem rawFourth_of_direction_price (w : D.filling.chosenPlaces 0)
    (h : (D.levelPrime 0:ℝ)*(∑ s : D.filling.ResidueGL with D.filling.JointMinorWitness s,
        D.residueWeight s) + ∑ l, D.rootDirectionCost w l ≤
        ((D.levelPrime 0:ℝ)-2*D.shape.n)*((1+5/D.b^4)*D.filling.mainSecondMoment)) :
    D.RawSupply (5/D.b^4) := by
  have hslack : (2000001/1000000:ℝ)/D.b^6 ≤ 5/D.b^4 := D.le_of_hasLogBound
  refine ⟨D.projectedSource_half_count.mono ((half_count_price_le_sixth D).trans hslack), ?_⟩
  let := Fintype.ofFinite D.chosenGL
  exact D.mixed_of_root_direction_budget w _ h

end New.Data
