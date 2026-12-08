import OrbitalMasses.OrbitalGeometry.Incidence
import OrbitalMasses.OrbitalGeometry.FixerPrice

noncomputable section
namespace TrackA38.Overlap
set_option maxHeartbeats 1500000
open New Filling Finset Fintype NumberField Matrix
open TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data
open scoped Classical
attribute [local instance low] Fintype.ofFinite
attribute [local instance 2000] TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.instIsAdmissibleEFilling
variable {P : Parameters} (D : Data P)
local notation "β" => residueWeight D
variable (w₀ : D.filling.chosenPlaces 0) (w₁ : D.filling.chosenPlaces 1)

def anchor : Fin D.shape.n :=
  ⟨1,Nat.succ_lt_succ (pos_of_gt D.filling.ten_pow_five_le_varrho)⟩

/-- The line-preserving condition is enough, including at a site whose
element multiplies the first vector by any nonzero scalar. -/
def firstLine (i : Fin 2) (w : D.filling.chosenPlaces i) (s : D.filling.ResidueGL) : Prop :=
  ∀ j : D.shape.BesselIndex, j ≠ D.shape.besselFrame 0 →
    (s i w).val j (D.shape.besselFrame 0) = 0

theorem line_refund (U : Subgroup D.filling.ResidueGL) [Fintype U]
    (hU : ∀ s ∈ U, firstLine D 0 w₀ s ∧ firstLine D 1 w₁ s) :
    ((#(univ.filter (fun l : Fin D.shape.n ↦ anchor D < l)) : ℕ) : ℝ) *
      ((Fintype.card U : ℝ)/(Fintype.card D.filling.ResidueGL : ℝ)) *
      (∑ s : D.filling.ResidueGL, β s) ≤
        Incidence.refund D (fun _ ↦ w₀) (fun _ ↦ w₁) (fun _ ↦ anchor D) := by
  classical
  let a := anchor D
  let L := univ.filter (fun l : Fin D.shape.n ↦ a < l)
  have hρ : 0 < D.shape.ϱ := pos_of_gt D.filling.ten_pow_five_le_varrho
  have hs (s : D.filling.ResidueGL) (hs' : s ∈ U) (l : Fin D.shape.n) (hl : 0 < l.val) :
      Incidence.singular D (fun _ ↦ w₀) (fun _ ↦ w₁) l s :=
    ⟨leadingMinor_frameGram_eq_zero _ hρ (hU s hs').1 hl,
     leadingMinor_frameGram_eq_zero _ hρ (hU s hs').2 hl⟩
  let A (l : Fin D.shape.n) := univ.filter (fun s : D.filling.ResidueGL ↦
      Incidence.singular D (fun _ ↦ w₀) (fun _ ↦ w₁) l s ∧
      (D.filling.JointMinorWitness s ∨ a < l ∧ Incidence.singular D (fun _ ↦ w₀) (fun _ ↦ w₁) a s))
  have ha : 0 < a.val := by change 0 < (1:ℕ); norm_num
  have incl (l) (hl : l ∈ L) : (univ.filter (fun s : D.filling.ResidueGL ↦ s ∈ U)) ⊆ A l := by
    have hi := (mem_filter.mp hl).2
    intro s hs'
    have hsu := (mem_filter.mp hs').2
    exact mem_filter.mpr ⟨mem_univ _,hs s hsu l (lt_trans ha hi), Or.inr ⟨hi, hs s hsu a ha⟩⟩
  have hw (l) (hl : l ∈ L) : (∑ s : U, β s) ≤ ∑ s ∈ A l, β s := by
    classical
    calc _ = ∑ s ∈ (univ.filter (fun s : D.filling.ResidueGL ↦ s ∈ U)),β s := (Finset.sum_subtype _ (fun x ↦ mem_filter_univ x) β).symm
         _ ≤ _ := sum_le_sum_of_subset_of_nonneg (incl l hl) (fun _ _ _ ↦ sq_nonneg _)
  have hvol : ((Fintype.card U : ℝ)/(Fintype.card D.filling.ResidueGL : ℝ)) *
      (∑ s : D.filling.ResidueGL,β s) ≤ ∑ s : U,β s := by
    have h := TrackA36.FixerPrice.actual_gap D U
    have hp : 0 < (Fintype.card U : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hc : (∑ s : D.filling.ResidueGL, β s)/(Fintype.card D.filling.ResidueGL:ℝ) ≤
        (∑ s : U,β s)/(Fintype.card U:ℝ)  := by rw [h]; exact le_add_of_nonneg_right (sq_nonneg _)
    have hd := (le_div_iff₀ hp).mp hc
    convert hd using 1
    ring
  change (#L : ℝ)*_*(∑ s : D.filling.ResidueGL,β s) ≤ ∑ l,∑ s ∈ A l,β s
  rw [mul_assoc]
  calc
    _ ≤ (#L:ℝ)*(∑ s : U, β s) := mul_le_mul_of_nonneg_left hvol (by positivity)
    _ = ∑ _l ∈ L, (∑ s : U,β s) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ l ∈ L, ∑ s ∈ A l, β s := sum_le_sum hw
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ L) (fun _ _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _)

open scoped Pointwise

def axis (i : Fin 2) (w : D.filling.chosenPlaces i) : Set (D.shape.BesselIndex → ResField w.val) :=
  {x | ∀ j, j ≠ D.shape.besselFrame 0 → x j = 0}

def atLine (i : Fin 2) (w : D.filling.chosenPlaces i) : Subgroup D.filling.ResidueGL :=
  (MulAction.stabilizer (GL D.shape.BesselIndex (ResField w.val)) (axis D i w)).comap
    (D.cumulativeJointSiteRep i w)

theorem atLine_column (i : Fin 2) (w : D.filling.chosenPlaces i) {s : D.filling.ResidueGL}
    (hs : s ∈ atLine D i w) : firstLine D i w s := by
  let e : D.shape.BesselIndex → ResField w.val := Pi.single (D.shape.besselFrame 0) 1
  have he : e ∈ axis D i w := fun j hj ↦ by simp [e,hj]
  have hg : (s i w) • axis D i w = axis D i w := hs
  have hx : (s i w) • e ∈ axis D i w := hg ▸ (Set.smul_mem_smul_set he)
  intro j hj
  have h := hx j hj
  change ((s i w).val *ᵥ e) j = 0 at h
  rw [show e = Pi.single (D.shape.besselFrame 0) 1 from rfl, Matrix.mulVec_single_one] at h
  exact h

/-- An unconditional refund at every actual datum and pair of chosen places. -/
theorem paired_line_refund :
    let U := atLine D 0 w₀ ⊓ atLine D 1 w₁
    ((#(univ.filter (fun l : Fin D.shape.n ↦ anchor D < l)) : ℕ) : ℝ) *
      ((Fintype.card U : ℝ)/(Fintype.card D.filling.ResidueGL : ℝ)) *
      (∑ s : D.filling.ResidueGL, β s) ≤
        Incidence.refund D (fun _ ↦ w₀) (fun _ ↦ w₁) (fun _ ↦ anchor D) := by
  apply line_refund
  intro s hs
  exact ⟨atLine_column D 0 w₀ hs.1,atLine_column D 1 w₁ hs.2⟩

end TrackA38.Overlap
