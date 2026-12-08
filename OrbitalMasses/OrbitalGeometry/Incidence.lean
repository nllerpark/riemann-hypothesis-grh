-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Determinants.ActualJointConsumer
import OrbitalMasses.Nonvanishing.SharpEndpoint

noncomputable section
open scoped Classical
namespace TrackA38.Incidence
open Finset Fintype New Matrix NumberField
open TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data
attribute [local instance 2000] TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.instIsAdmissibleEFilling
attribute [local instance low] Fintype.ofFinite

variable {P : Parameters} (D : Data P)
local notation "β" => residueWeight D
variable (w₀ : Fin D.shape.n → D.filling.chosenPlaces 0)
variable (w₁ : Fin D.shape.n → D.filling.chosenPlaces 1)

def singular (l : Fin D.shape.n) (s : D.filling.ResidueGL) : Prop :=
  leadingMinor ((D.filling.latticeMiddle (ResField (w₀ l).val)).frameGram (s 0 (w₀ l)).val) l.castSucc = 0 ∧
  leadingMinor ((D.filling.latticeMiddle (ResField (w₁ l).val)).frameGram (s 1 (w₁ l)).val) l.castSucc = 0

/-- Witnessed elements need no coverage. On the complement, a charged child with
an earlier charged parent is redundant. Natural minor order fixes the orientation. -/
def refund (parent : Fin D.shape.n → Fin D.shape.n) : ℝ :=
  ∑ l, ∑ s : D.filling.ResidueGL with singular D w₀ w₁ l s ∧
      (D.filling.JointMinorWitness s ∨
         parent l < l ∧ singular D w₀ w₁ (parent l) s), β s

private theorem cover_atom {n : ℕ} (bad : Fin n → Prop) (W : Prop)
    (parent : Fin n → Fin n) {b : ℝ} (hb : 0 ≤ b) (h : ¬W → ∃ i, bad i) :
    (if W then 0 else b) + (∑ i, if bad i ∧ (W ∨ parent i < i ∧ bad (parent i)) then b else 0)
      ≤ ∑ i, if bad i then b else 0 := by
  classical
  let redundant i := W ∨ parent i < i ∧ bad (parent i)
  have split (i : Fin n) :
      (if bad i ∧ redundant i then b else 0) + (if bad i ∧ ¬redundant i then b else 0)
        = (if bad i then b else 0) := by
    by_cases u : bad i <;> by_cases v : redundant i <;> simp [u,v]
  rw [← Finset.sum_congr rfl (fun i _ ↦ split i), Finset.sum_add_distrib, add_comm]
  apply add_le_add_right
  by_cases hw : W
  · simp [hw,redundant]
  · simp only [hw, ↓reduceIte]
    let B := univ.filter bad
    have hB : B.Nonempty := by obtain ⟨i,hi⟩ := h hw; exact ⟨i,mem_filter.mpr ⟨mem_univ i,hi⟩⟩
    let i := B.min' hB
    have hi : bad i := (mem_filter.mp (B.min'_mem hB)).2
    have hn : ¬redundant i := by
      rintro (hw' | ⟨hlt,hb'⟩)
      · exact hw hw'
      · exact (not_le_of_gt hlt) (B.min'_le _ (mem_filter.mpr ⟨mem_univ _,hb'⟩))
    simpa [hi, hn] using
      (Finset.single_le_sum (f:=fun j ↦ if bad j ∧ ¬redundant j then b else 0)
        (fun j _ ↦ ite_nonneg hb le_rfl) (mem_univ i))

theorem weighted_cover (parent : Fin D.shape.n → Fin D.shape.n) :
    (∑ s : D.filling.ResidueGL with ¬D.filling.JointMinorWitness s, β s) + refund D w₀ w₁ parent ≤
      ∑ l, ∑ s : D.filling.ResidueGL with singular D w₀ w₁ l s, β s := by
  classical
  unfold refund
  simp only [sum_filter]
  rw [Finset.sum_comm (s:=univ) (t:=univ) (f:=fun l s ↦ if singular D w₀ w₁ l s ∧
      (D.filling.JointMinorWitness s ∨ parent l < l ∧ singular D w₀ w₁ (parent l) s) then β s else 0),
      ← sum_add_distrib, Finset.sum_comm (s:=univ) (t:=univ) (f:=fun l s ↦ if singular D w₀ w₁ l s then β s else 0)]
  apply sum_le_sum
  intro s _
  have hc : ¬D.filling.JointMinorWitness s → ∃ l, singular D w₀ w₁ l s := by
    intro h
    unfold Filling.JointMinorWitness at h
    push Not at h
    obtain ⟨l,hl⟩ := h
    exact ⟨l,hl 0 (w₀ l),hl 1 (w₁ l)⟩
  simp only [ite_not]
  exact cover_atom (fun l ↦ singular D w₀ w₁ l s) (D.filling.JointMinorWitness s)
    parent (show 0 ≤ β s from sq_nonneg _) hc

/-- Simultaneous arithmetic incidence after a witnessed and forest overlap refund.
No independence of the two primes or of adjacent minor failures enters. -/
theorem joint_total (parent : Fin D.shape.n → Fin D.shape.n) :
    (D.cumulativeJointKernelDenom-(∑ l : Fin D.shape.n,D.cumulativeJointKernelFactor l))*
      (∑ s : D.filling.ResidueGL,β s) + D.cumulativeJointKernelDenom*refund D w₀ w₁ parent ≤
      D.cumulativeJointKernelDenom*(∑ s : D.filling.ResidueGL with D.filling.JointMinorWitness s,β s)+
        ∑ l : Fin D.shape.n,D.cumulativeJointKernelFactor l*D.cumulativeJointMinorCost (w₀ l) (w₁ l) l := by
  have hp (i : Fin 2) : 1 ≤ (D.levelPrime i : ℝ) := by exact_mod_cast (D.levelPrime_prime i).one_le
  have hQ : 0 ≤ D.cumulativeJointKernelDenom := mul_nonneg (sub_nonneg.mpr (hp 0)) (sub_nonneg.mpr (hp 1))
  have h := mul_le_mul_of_nonneg_left (weighted_cover D w₀ w₁ parent) hQ
  rw [Finset.mul_sum] at h
  have hi (l : Fin D.shape.n) : D.cumulativeJointKernelDenom *
      (∑ s : D.filling.ResidueGL with singular D w₀ w₁ l s, β s) ≤
      D.cumulativeJointKernelFactor l*((∑ s : D.filling.ResidueGL,β s)+D.cumulativeJointMinorCost (w₀ l) (w₁ l) l) := by
    have hsite := D.cumulative_joint_site_incidence (w₀ l) (w₁ l) l
    unfold singular New.Data.cumulativeJointKernelDenom New.Data.cumulativeJointKernelFactor New.Data.cumulativeJointMinorCost
    simp only [add_assoc] at hsite ⊢
    exact hsite
  have H := h.trans (sum_le_sum fun l _ ↦ hi l)
  simp_rw [mul_add] at H
  rw [sum_add_distrib,←sum_mul] at H
  have hpart := sum_filter_add_sum_filter_not univ D.filling.JointMinorWitness β
  linear_combination H + D.cumulativeJointKernelDenom*hpart.symm


end TrackA38.Incidence
