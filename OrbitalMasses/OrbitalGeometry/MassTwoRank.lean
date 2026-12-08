-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.OrbitalGeometry.MassIndependentParameters
import OrbitalMasses.OrbitalGeometry.TwoRankMassBudget
import New.Spanning.Bessel.FillingData

/-! Fix the number-field degree parameter while increasing density decay every
two ranks. The numerical supply is independent; Gauss/Siegel identities remain
explicit recovered inputs. No interval-length factor is introduced. -/
noncomputable section
open Finset Real NumberField
namespace New

 theorem a32_mass_interval_decoupled_le
    (E : Type) [Field E] [CMType E] [WeilData E] (k r a v : ℕ)
    (ha : 1 ≤ a) (hv : Module.finrank ℚ E ≤ 2 ^ v)
    (hk : 2*(a+v+3) ≤ k+1) :
    |∑ i ∈ Ico k r,
      (log (mass E (i+1))-log (mass E i)-Core.numInfPlaces E *
        ((i+1/2)*log (rootDiscr E)+log i.factorial-(i+1)*log (2*π)))| ≤
      6/(2:ℝ)^a := by
  calc
    _ ≤ 4*(3/2:ℝ)/(2:ℝ)^a := by
      apply A32.MassBudget.two_rank_interval_signed_error_le (by norm_num)
      intro i hi
      have he := a32_mass_error_decoupled_le E i (a+(i-k)/2) v (by omega) hv
        (by have := mem_Ico.mp hi; omega)
      convert he using 1
      ring
    _ = _ := by ring

 theorem a32_mass_interval_rank_exponential_le
    (E : Type) [Field E] [CMType E] [WeilData E] (k r v : ℕ)
    (hv : Module.finrank ℚ E ≤ 2 ^ v) (hk : v+4 ≤ (k+1)/2) :
    |∑ i ∈ Ico k r,
      (log (mass E (i+1))-log (mass E i)-Core.numInfPlaces E *
        ((i+1/2)*log (rootDiscr E)+log i.factorial-(i+1)*log (2*π)))| ≤
      6/(2:ℝ)^((k+1)/2-v-3) := by
  apply a32_mass_interval_decoupled_le E k r _ v (by omega) hv
  omega

 theorem a32_mass_interval_original_rank_le
    (E : Type) [Field E] [CMType E] [WeilData E] (k r u : ℕ)
    (hu : 8*Core.numInfPlaces E ≤ 2^u) (hk : 4*u+12 ≤ k) :
    |∑ i ∈ Ico k r,
      (log (mass E (i+1))-log (mass E i)-Core.numInfPlaces E *
        ((i+1/2)*log (rootDiscr E)+log i.factorial-(i+1)*log (2*π)))| ≤
      3/(4*(2:ℝ)^u) := by
  have hv : Module.finrank ℚ E ≤ 2^u := by
    rw [finrank_eq_two_mul_card_infinitePlace]
    omega
  have h := a32_mass_interval_decoupled_le E k r (u+3) u (by omega) hv (by omega)
  convert h using 1
  ring

 theorem a32_mass_interval_lower_rank_le
    (E : Type) [Field E] [CMType E] [WeilData E] (k r u : ℕ)
    (hu : 8*Core.numInfPlaces E ≤ 2^u) (hk : 4*u+8 ≤ k) :
    |∑ i ∈ Ico k r,
      (log (mass E (i+1))-log (mass E i)-Core.numInfPlaces E *
        ((i+1/2)*log (rootDiscr E)+log i.factorial-(i+1)*log (2*π)))| ≤
      3/(2:ℝ)^u := by
  have hv : Module.finrank ℚ E ≤ 2^u := by
    rw [finrank_eq_two_mul_card_infinitePlace]
    omega
  have h := a32_mass_interval_decoupled_le E k r (u+1) u (by omega) hv (by omega)
  convert h using 1
  ring

namespace Data
variable {P : Parameters} (D : Data P)
 theorem a32_mass_interval_three_quarters :
    |∑ i ∈ Ico D.k D.r, (log (mass D.E (i+1))-log (mass D.E i)-
      D.f*((i+1/2)*log D.rootDisc+log i.factorial-(i+1)*log (2*π)))| ≤
      3/(4*(2:ℝ)^D.ϱ) :=
  a32_mass_interval_original_rank_le D.E D.k D.r D.ϱ
    D.nat_le_of_hasLogBound D.nat_le_of_hasLogBound

 theorem a32_mass_interval_optimized :
    |∑ i ∈ Ico D.k D.r, (log (mass D.E (i+1))-log (mass D.E i)-
      D.f*((i+1/2)*log D.rootDisc+log i.factorial-(i+1)*log (2*π)))| ≤
      6/(2:ℝ)^((D.k+1)/2-D.ϱ-3) := by
  apply a32_mass_interval_rank_exponential_le D.E D.k D.r D.ϱ
  · have hf : 8*D.f ≤ 2^D.ϱ := D.nat_le_of_hasLogBound
    rw [finrank_eq_two_mul_card_infinitePlace]
    change 2*D.f ≤ 2^D.ϱ
    omega
  · have hk : 4*D.ϱ+12 ≤ D.k := D.nat_le_of_hasLogBound
    omega

end Data
end New
