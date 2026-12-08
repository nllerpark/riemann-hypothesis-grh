-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Determinants.Source

noncomputable section
namespace New.Data
open Finset Fintype Filling
open scoped Classical InnerProductSpace
attribute [local instance low] Fintype.ofFinite
variable {P : Parameters} (D : Data P)

end New.Data

namespace New.Filling
open Matrix Complex Module InnerProductSpace EuclideanSpace Finset Fintype
open scoped Classical
attribute [local instance low] Fintype.ofFinite
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰} [S.IsAdmissible]


end New.Filling

namespace TrackA34
open Finset Fintype MulAction
open scoped Classical
attribute [local instance low] Fintype.ofFinite


end TrackA34

namespace New.Data
open Finset Fintype MulAction Filling
open scoped Classical
attribute [local instance low] Fintype.ofFinite
variable {P : Parameters} (D : Data P)


end New.Data

namespace New.Data
open Finset Fintype Filling Matrix
open scoped Classical InnerProductSpace
attribute [local instance low] Fintype.ofFinite
variable {P : Parameters} (D : Data P)


end New.Data

namespace New.Data
open Finset Fintype Filling
open scoped Classical
attribute [local instance low] Fintype.ofFinite
variable {P : Parameters} (D : Data P)

/-- The raw fourth-order consumer with a separate witnessed price and a
dimensionless full histogram allowance. Both original counting measures are explicit. -/
theorem rawFourth_of_split_histogram (w : D.filling.chosenPlaces 0)
    (hR : (∑ s : D.filling.ResidueGL with D.filling.JointMinorWitness s, D.residueWeight s) ≤
      (1 + (20000001/10000000:ℝ)/D.b^6 + 4/D.b^15)*D.filling.mainSecondMoment)
    (hH : (∑ l, D.rootDirectionCost w l) ≤ (D.levelPrime 0:ℝ) *
      (((4999997999/1000000000:ℝ)/D.b^4)*D.filling.mainSecondMoment)) :
    D.RawSupply (5/D.b^4) := by
  let p : ℝ := D.levelPrime 0
  have hp : 0 < p := by dsimp [p]; exact_mod_cast (D.levelPrime_prime 0).pos
  have hb : 0 < D.b := D.filling.b_pos
  have hM : 0 ≤ D.filling.mainSecondMoment := mainSecondMoment_nonneg
  have hn : (D.shape.n:ℝ) ≤ D.b := D.filling.succ_le_b
  have hprice : (20000001/10000000:ℝ)/D.b^2 + 4/D.b^11 +
      ((2*D.b^5)/p)*(1+5/D.b^4) ≤ (2001/1000000000:ℝ) := by
    dsimp only [p]; exact D.le_of_hasLogBound
  have hscalar : (1+(20000001/10000000:ℝ)/D.b^6+4/D.b^15) +
      (4999997999/1000000000:ℝ)/D.b^4 + (2*D.b/p)*(1+5/D.b^4) ≤ 1+5/D.b^4 := by
    have hh := div_le_div_of_nonneg_right hprice (pow_nonneg hb.le 4)
    convert add_le_add_left hh (1+(4999997999/1000000000:ℝ)/D.b^4) using 1 <;> field_simp <;> ring
  apply D.rawFourth_of_direction_price w
  have hcomb := add_le_add (mul_le_mul_of_nonneg_left hR hp.le) hH
  have hcost : (1+(20000001/10000000:ℝ)/D.b^6+4/D.b^15 + (4999997999/1000000000:ℝ)/D.b^4) *
        p ≤ (p-2*D.shape.n)*(1+5/D.b^4) := by
    have hh := mul_le_mul_of_nonneg_right hscalar hp.le
    have hterm : ((2*D.b/p)*(1+5/D.b^4))*p = 2*D.b*(1+5/D.b^4) := by field_simp
    rw [add_mul, hterm] at hh
    nlinarith only [hh, mul_le_mul_of_nonneg_right hn (show 0 ≤ 1+5/D.b^4 by positivity)]
  exact hcomb.trans (by convert mul_le_mul_of_nonneg_right hcost hM using 1 <;> ring)

end New.Data
