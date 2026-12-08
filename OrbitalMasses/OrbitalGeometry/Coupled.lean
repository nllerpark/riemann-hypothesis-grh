-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Nonvanishing.NormalizerEndpoint
import OrbitalMasses.FourierAnalysis.BesselSpecialization

noncomputable section
open scoped Classical InnerProductSpace
open New Finset Fintype TrackA39
open TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data
namespace TrackA40
attribute [local instance 2000] TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.instIsAdmissibleEFilling
attribute [local instance low] Fintype.ofFinite
variable {P : Parameters} (D : Data P)

def paidSet (z : ℕ) (s : D.filling.ResidueGL) : Prop :=
  BesselTail.scalar D s ∨ s ∈ BesselTail.high D z

def mass (A : D.filling.ResidueGL → Prop) : ℝ :=
  ∑ s with A s, residueWeight D s

def surviving (z : ℕ) : ℝ :=
  ∑ s with BesselTail.residual D z s, BesselTail.nonsingularMass D s

def overlap (z : ℕ) : ℝ :=
  mass D (fun s ↦ D.filling.JointMinorWitness s ∧ paidSet D z s)

theorem conservation {z : ℕ} (hz : z ≤ BesselTail.fullMeet D.filling) :
    (∑ s, residueWeight D s) =
      TrackA38.Arithmetic.witnessed D + mass D (paidSet D z) - overlap D z + surviving D z := by
  classical
  have translate : surviving D z = mass D (BesselTail.residual D z) :=
    sum_congr rfl fun s hs ↦ (BesselTail.physical_nonsingular D
      ((mem_filter.mp hs).2.2.2.2.trans_le hz)).symm
  rw [translate]
  simp only [TrackA38.Arithmetic.witnessed, overlap, mass, sum_filter, ← sum_add_distrib,
    ← sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : D.filling.Agrees s
  · by_cases j : D.filling.JointMinorWitness s <;> by_cases c : BesselTail.scalar D s <;>
      by_cases n : z ≤ D.filling.meetNorm s <;>
      simp [paidSet, BesselTail.high, BesselTail.residual, h, j, c, n, lt_iff_not_ge]
  · simp [BesselTail.vanishes D h]

end TrackA40
