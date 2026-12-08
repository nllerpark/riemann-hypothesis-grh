-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Arithmetic.ArithmeticCardinal

noncomputable section
set_option synthInstance.maxHeartbeats 800000
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.instances false
open scoped Classical InnerProductSpace
open Finset Module NumberField New New.Filling Real
namespace TrackA39.BesselTail
open TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data
attribute [local instance 2000] TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.instIsAdmissibleEFilling
attribute [local instance low] Fintype.ofFinite
variable {P : Parameters} (D : Data P)
local notation "β" => residueWeight D


def scalar (s : D.filling.ResidueGL) : Prop :=
  ∃ (ζ : D.E) (h_int : (ζ : 𝔸f D.E) ∈ Ô D.E), ζ * star ζ = 1 ∧ D.filling.InScalarCoset ⟨ζ,h_int⟩ s


def high (z : ℕ) : Set D.filling.ResidueGL := {s | ¬scalar D s ∧ z ≤ D.filling.meetNorm s}

def residual (z : ℕ) (s : D.filling.ResidueGL) : Prop :=
  ¬D.filling.JointMinorWitness s ∧ D.filling.Agrees s ∧ ¬scalar D s ∧ D.filling.meetNorm s < z

private theorem block (s : D.filling.ResidueGL) :
    β s = D.filling.secondMoment (D.filling.amplitudeSum .full Set.univ) {s} :=
  (hasAmplitudeBlocks_scaledPoincare D).hilbertSchmidtNorm_sq_eq_secondMoment s

/-- Every physical density and every positive clipping height vanish on
finite character disagreement, including beyond the rational compact block. -/
theorem vanishes {s : D.filling.ResidueGL} (hs : ¬D.filling.Agrees s) : β s = 0 := by
  have he (c c' : D.filling.Classes) : D.filling.amplitudeSum .full Set.univ c s c' = 0 :=
    amplitudeSum_eq_zero_of_not_agrees c s c' (fun _ _ _ _ _ ↦ Iff.rfl) hs
  rw [block]
  simp [secondMoment, sum_filter, he, Set.mem_singleton_iff]

end TrackA39.BesselTail
