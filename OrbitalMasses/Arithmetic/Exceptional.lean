import OrbitalMasses.Determinants.NonzeroRawConsumer
import OrbitalMasses.Nonvanishing.SharpEndpoint

noncomputable section
open scoped Classical
namespace TrackA38.Exceptional
open New Finset Fintype Matrix NumberField
open TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data
attribute [local instance 2000] TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.instIsAdmissibleEFilling
attribute [local instance low] Fintype.ofFinite
variable {P : Parameters} (D : Data P)
local notation "β" => residueWeight D

def bad (l : Fin D.shape.n) (i : Fin 2) (w : D.filling.chosenPlaces i)
    (g : GL D.shape.BesselIndex (ResField w.val)) : Prop :=
  leadingMinor ((D.filling.latticeMiddle (ResField w.val)).frameGram g.val) l.castSucc = 0

def singularCount : ℕ :=
  ∑ l : Fin D.shape.n, ∏ i : Fin 2, ∏ w : D.filling.chosenPlaces i,
    Fintype.card {g // bad D l i w g}

theorem all_places_card (l : Fin D.shape.n) :
    Fintype.card {s : D.filling.ResidueGL // ∀ i w, bad D l i w (s i w)} =
    ∏ i : Fin 2, ∏ w : D.filling.chosenPlaces i, Fintype.card {g // bad D l i w g} := by
  let e : {s : D.filling.ResidueGL // ∀ i w, bad D l i w (s i w)} ≃
      ((i : Fin 2) → (w : D.filling.chosenPlaces i) → {g // bad D l i w g}) :=
    { toFun := fun s i w ↦ ⟨s.val i w,s.property i w⟩
      invFun := fun t ↦ ⟨fun i w ↦ (t i w).val,fun i w ↦ (t i w).property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e,Fintype.card_pi]
  simp only [Fintype.card_pi]

theorem failure_card :
    #(univ.filter (fun s : D.filling.ResidueGL ↦ ¬D.filling.JointMinorWitness s)) ≤ singularCount D := by
  classical
  let E (l : Fin D.shape.n) := univ.filter (fun s : D.filling.ResidueGL ↦ ∀ i w, bad D l i w (s i w))
  have cover : (univ.filter (fun s : D.filling.ResidueGL ↦ ¬D.filling.JointMinorWitness s)) ⊆
      univ.biUnion E := by
    intro s hs
    have hn := (mem_filter.mp hs).2
    unfold Filling.JointMinorWitness at hn
    push Not at hn
    obtain ⟨l,h⟩ := hn
    exact mem_biUnion.mpr ⟨l,mem_univ _,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  apply (card_le_card cover).trans
  apply (card_biUnion_le).trans
  exact sum_le_sum fun l _ ↦ by
    dsimp [E]
    simpa only [Fintype.card_subtype] using (all_places_card D l).le

def tail (c : ℝ) : ℝ :=
  ∑ s : D.filling.ResidueGL with ¬D.filling.JointMinorWitness s, max (β s-c) 0

/-- The only large-value price on the exceptional arm is restricted to literal
unwitnessed elements. Products of cardinalities count uniform measure only. -/
theorem weighted_total {c : ℝ} (hc : 0 ≤ c) :
    (∑ s : D.filling.ResidueGL,β s) ≤
      (∑ s : D.filling.ResidueGL with D.filling.JointMinorWitness s,β s) +
      c*(singularCount D : ℝ)+tail D c := by
  classical
  let E := univ.filter (fun s : D.filling.ResidueGL ↦ ¬ D.filling.JointMinorWitness s)
  have hp (s : D.filling.ResidueGL) : β s ≤ c + max (β s-c) 0 := by
    linarith only [le_max_left (β s-c) 0]
  have ht := Finset.sum_le_sum (s:=E) (fun s _ ↦ hp s)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at ht
  have hn : (#E : ℝ) ≤ singularCount D := by exact_mod_cast failure_card D
  have hpart := sum_filter_add_sum_filter_not univ D.filling.JointMinorWitness β
  change (∑ s, β s) ≤ _ + ∑ s ∈ E, max (β s-c) 0
  linarith only [hpart,ht,mul_le_mul_of_nonneg_right hn hc]

end TrackA38.Exceptional
