-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import Portfolio.SPADESHS

noncomputable section
namespace Portfolio.SPADESHS
open Module LinearMap Submodule Finset Real
variable {Θ V W : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]

/-- A restart from a previously selected family contracts its remaining deficiency
until the next threshold. Labels and all previously paid ranks are retained. -/
theorem extend_until_deficiency {B : Θ → V →ₗ[ℂ] W} {r h : ℝ} (hr : 0 < r)
    (step : ∀ F : Submodule ℂ W, h < (finrank ℂ W - finrank ℂ F : ℝ) →
      ∃ i, (finrank ℂ W - finrank ℂ ↥(F ⊔ (B i).range) : ℝ) ≤
        (1-r)*(finrank ℂ W - finrank ℂ F : ℝ))
    (t₀ : Finset Θ) (k : ℕ) :
    ∃ t : Finset Θ, #t ≤ #t₀ + k ∧ t₀ ⊆ t ∧
      ((finrank ℂ W - finrank ℂ ↥(⨆ i ∈ t, (B i).range) : ℝ) ≤ h ∨
        (finrank ℂ W - finrank ℂ ↥(⨆ i ∈ t, (B i).range) : ℝ) ≤
          exp (-(k*r)) * (finrank ℂ W - finrank ℂ ↥(⨆ i ∈ t₀, (B i).range) : ℝ)) := by
  classical
  let S (t : Finset Θ) := ⨆ i ∈ t, (B i).range
  let miss (t : Finset Θ) : ℝ := finrank ℂ W - finrank ℂ ↥(S t)
  change ∃ t, #t ≤ #t₀ + k ∧ t₀ ⊆ t ∧ (miss t ≤ h ∨ miss t ≤ exp (-(k*r))*miss t₀)
  induction k with
  | zero => exact ⟨t₀,by simp,Subset.rfl,Or.inr (by simp)⟩
  | succ k ih =>
    obtain ⟨t,ht,hs,hv⟩ := ih
    by_cases stop : miss t ≤ h
    · exact ⟨t,by omega,hs,Or.inl stop⟩
    obtain ⟨i,hi⟩ := step (S t) (lt_of_not_ge stop)
    have hid : S (insert i t) = (S t) ⊔ (B i).range := by simp only [S,Finset.iSup_insert,sup_comm]
    have hin : miss (insert i t) ≤ (1-r)*miss t := by dsimp only [miss]; rwa [hid]
    have hpos : 0 ≤ miss t := sub_nonneg.mpr (by exact_mod_cast (S t).finrank_le)
    refine ⟨insert i t,(card_insert_le i _).trans (by omega),hs.trans (subset_insert _ _),Or.inr ?_⟩
    calc miss (insert i t) ≤ (1-r)*miss t := hin
      _ ≤ exp (-r)*miss t := mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-r)]) hpos
      _ ≤ exp (-r)*(exp (-(k*r))*miss t₀) := mul_le_mul_of_nonneg_left (hv.resolve_left stop) (exp_pos _).le
      _ = _ := by rw [← mul_assoc,←exp_add]; push_cast; ring_nf

end Portfolio.SPADESHS
