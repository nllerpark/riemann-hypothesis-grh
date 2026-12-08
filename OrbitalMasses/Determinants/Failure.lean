-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Determinants.SignedPrice

noncomputable section
namespace TrackA41.Failure
open New TrackA40 TrackA39 Module Finset Fintype
open scoped Classical
open TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data
attribute [local instance 2000] TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.instIsAdmissibleEFilling
attribute [local instance low] Fintype.ofFinite
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.instances false
variable {P : Parameters} (D : Data P)

def rarePrice : ℝ := (2*D.shape.n*(3/(D.levelPrime 0:ℝ))^D.f)*D.filling.mainSecondMoment

/-- The cost paid inside the unwitnessed set together with the surviving
squares is the full failure mass on the literal finite residue group. -/
theorem failure_partition {z : ℕ} (hz : z ≤ BesselTail.fullMeet D.filling) :
    (∑ s : D.filling.ResidueGL with ¬ D.filling.JointMinorWitness s, residueWeight D s) =
      mass D (paidSet D z)-overlap D z+Signed.window D z (Signed.diagonal D)+Signed.window D z (Signed.interference D) := by
  have h := conservation D hz
  rw [Signed.surviving_eq,←sum_filter_add_sum_filter_not _ D.filling.JointMinorWitness] at h
  unfold TrackA38.Arithmetic.witnessed at h
  linarith only [h]

/-- Historical one-prime tensor-failure supplier, without the witnessed regular main term. -/
theorem historical_rare {z : ℕ} (hz : z ≤ BesselTail.fullMeet D.filling) :
    Signed.window D z (Signed.interference D) ≤ rarePrice D -
      (mass D (paidSet D z)-overlap D z) - Signed.window D z (Signed.diagonal D) := by
  have h : (∑ s : D.filling.ResidueGL with ¬ D.filling.JointMinorWitness s, residueWeight D s)
      ≤ rarePrice D := D.commonMinor_failure_tensor
  rw [failure_partition D hz] at h
  linarith only [h]

end TrackA41.Failure
