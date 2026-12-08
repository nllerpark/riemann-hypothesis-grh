-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.OrbitalGeometry.MassSharper
import OrbitalMasses.Arithmetic.ScaledMassBudget
import New.Spanning.Bessel.FillingData

/-! The independently improved pointwise mass error sums to 6/2^u instead of
16/2^u, uniformly in interval length, at rank k >= 4u+8 instead of 4u+12.
The Gauss and Siegel identities are retained source-framework inputs. -/
noncomputable section
open Finset Real NumberField
namespace New

 theorem a32_sharper_rank_adaptive_mass_ratio_sum_le
    (E : Type) [Field E] [CMType E] [WeilData E] (k r u : ℕ)
    (hu : 8 * Core.numInfPlaces E ≤ 2 ^ u) (hk : 4*u+8 ≤ k) :
    |∑ i ∈ Ico k r,
      (log (mass E (i+1))-log (mass E i)-Core.numInfPlaces E *
        ((i+1/2)*log (rootDiscr E)+log i.factorial-(i+1)*log (2*π)))| ≤
      6/(2:ℝ)^u := by
  calc
    _ ≤ 8*(3/4:ℝ)/(2:ℝ)^u := by
      apply A32.MassBudget.interval_signed_error_scaled_le (by norm_num)
      intro i hi
      have he := a32_abs_log_mass_ratio_sub_le_three_quarters E i (u+(i-k)/4)
        (by apply hu.trans; gcongr; omega)
        (by have := mem_Ico.mp hi; omega)
      convert he using 1
      ring
    _ = _ := by ring

namespace Data
variable {P : Parameters} (D : Data P)
 theorem a32_sharper_rank_adaptive_mass_error :
    |∑ i ∈ Ico D.k D.r, (log (mass D.E (i+1))-log (mass D.E i)-
      D.f*((i+1/2)*log D.rootDisc+log i.factorial-(i+1)*log (2*π)))| ≤
      6/(2:ℝ)^D.ϱ :=
  a32_sharper_rank_adaptive_mass_ratio_sum_le D.E D.k D.r D.ϱ
    D.nat_le_of_hasLogBound D.nat_le_of_hasLogBound

end Data
end New
