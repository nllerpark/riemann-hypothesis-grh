-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Determinants.Margin

noncomputable section
open scoped Classical InnerProductSpace
open New Finset NumberField
namespace TrackA40.Signed

private theorem norm_split {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (f : ι → V) (h : Summable f) (hn : Summable fun i ↦ ‖f i‖) :
    ‖∑' i, f i‖^2 = (∑' i, ‖f i‖^2) +
      ∑' i, ∑' j, if j = i then 0 else inner ℝ (f i) (f j) := by
  classical
  let t := ∑' i, f i
  have line (y : V) : HasSum (fun j ↦ inner ℝ y (f j)) (inner ℝ y t) :=
    h.hasSum.mapL (innerSL ℝ y)
  have diag : Summable (fun i ↦ ‖f i‖^2) := by
    apply Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (f:=fun i ↦ (∑' j, ‖f j‖)*‖f i‖)
    · intro i
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hn.le_tsum i (fun _ _ ↦ norm_nonneg _)) (norm_nonneg _)
    · exact hn.mul_left _
  have row (i : ι) : (∑' j, if j = i then 0 else inner ℝ (f i) (f j)) =
      inner ℝ t (f i) - ‖f i‖^2 := by
    have a := (line (f i)).summable.tsum_eq_add_tsum_ite i
    rw [(line (f i)).tsum_eq, real_inner_self_eq_norm_sq, real_inner_comm t (f i)] at a
    linarith only [a]
  simp_rw [row]
  rw [(line t).summable.tsum_sub diag, (line t).tsum_eq, real_inner_self_eq_norm_sq]
  dsimp [t]
  ring

open TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data
attribute [local instance 2000] TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.instIsAdmissibleEFilling
attribute [local instance low] Fintype.ofFinite
variable {P : Parameters} (D : Data P)

abbrev Fibre (s : D.filling.ResidueGL) (c c' : D.filling.Classes) :=
  ↥({γ | D.filling.termDisc γ ≠ 0} ∩ D.filling.termsOver c s c')

private abbrev A (c c' : D.filling.Classes) (g : D.filling.G D.E) :=
  D.filling.amplitude .full c c' g

def diagonal (s : D.filling.ResidueGL) (c c' : D.filling.Classes) : ℝ :=
  ∑' g : Fibre D s c c', ‖A D c c' g‖^2

def interference (s : D.filling.ResidueGL) (c c' : D.filling.Classes) : ℝ :=
  ∑' g : Fibre D s c c', ∑' h : Fibre D s c c',
    if h = g then 0 else (inner ℂ (A D c c' g) (A D c c' h)).re

theorem block (s : D.filling.ResidueGL) (c c' : D.filling.Classes) :
    ‖D.filling.amplitudeSum .full {γ | D.filling.termDisc γ ≠ 0} c s c'‖^2 =
      diagonal D s c c' + interference D s c c' := by
  let := InnerProductSpace.rclikeToReal ℂ (EuclideanSpace ℂ (D.filling.BesselCoord × D.filling.BesselCoord))
  have h := D.filling.summable_amplitude (side:=.full) {γ | D.filling.termDisc γ ≠ 0} c s c'
  simpa only [diagonal,interference,New.Filling.amplitudeSum,real_inner_eq_re_inner ℂ,
    RCLike.re_eq_complex_re] using norm_split (fun g : Fibre D s c c' ↦ A D c c' g) h h.norm

def window (z : ℕ) (f : D.filling.ResidueGL → D.filling.Classes → D.filling.Classes → ℝ) : ℝ :=
  ∑ s : D.filling.ResidueGL with TrackA39.BesselTail.residual D z s,
    ∑ c, ∑ c', f s c c' / D.filling.unipotentCovolume^2

theorem surviving_eq (z : ℕ) :
    surviving D z = window D z (diagonal D) + window D z (interference D) := by
  classical
  simp only [surviving,TrackA39.BesselTail.nonsingularMass,New.Filling.secondMoment,
    Set.mem_singleton_iff,Finset.sum_filter,Finset.sum_ite_eq',Finset.mem_univ,ite_true,block,
    add_div,Finset.sum_add_distrib,window]

end TrackA40.Signed
