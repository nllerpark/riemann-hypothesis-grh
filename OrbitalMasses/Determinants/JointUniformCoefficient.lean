-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Arithmetic.JointDirectionCardinal
import OrbitalMasses.Arithmetic.UniformCardinalBudget
noncomputable section
open scoped Classical
namespace New.Data
open Matrix Finset NumberField
open TrackA36.Histogram A32.JointVariance A32.UniformCardinal A32.NonzeroConsumer
attribute [local instance low] Fintype.ofFinite
attribute [local instance 2000] TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.instIsAdmissibleEFilling
set_option synthInstance.maxHeartbeats 800000
variable {P : Parameters} (D : Data P)

/-- Exact single-site structural coefficient; it is not an arithmetic fixer average. -/
def jointUniformSiteCoefficient (i : Fin 2) (w : D.filling.chosenPlaces i) (l : Fin D.shape.n) : ℝ :=
  siteCoefficient (Fintype.card (ResField w.val)) (Fintype.card D.shape.BesselIndex) l.val

/-- Both orientations have the same exact cardinal contribution. -/
theorem jointOrientationUniform_eq_cardinal
    (w₀ : D.filling.chosenPlaces 0) (w₁ : D.filling.chosenPlaces 1)
    (l : Fin D.shape.n) (dual : Bool) :
    D.jointOrientationUniform w₀ w₁ l dual =
      (((Fintype.card (ResField w₀.val) : ℝ) ^ l.val - 1) *
       ((Fintype.card (ResField w₁.val) : ℝ) ^ l.val - 1)) *
      ((Fintype.card (PrimeGroup D 0) : ℝ) /
       ((Fintype.card (ResField w₀.val) : ℝ) ^ Fintype.card D.shape.BesselIndex - 1)) *
      ((Fintype.card (PrimeGroup D 1) : ℝ) /
       ((Fintype.card (ResField w₁.val) : ℝ) ^ Fintype.card D.shape.BesselIndex - 1)) := by
  have h₀ : 1 ≤ Fintype.card (ResField w₀.val) ^ l.val :=
    one_le_pow₀ (by exact Nat.le_of_lt (Fintype.one_lt_card (α := ResField w₀.val)))
  have h₁ : 1 ≤ Fintype.card (ResField w₁.val) ^ l.val :=
    one_le_pow₀ (by exact Nat.le_of_lt (Fintype.one_lt_card (α := ResField w₁.val)))
  unfold jointOrientationUniform inventoryUniform volume
  simp_rw [D.jointPrimeDirection_card_eq]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  rw [D.jointDirectionIndex_card, D.jointDirectionIndex_card]
  simp only [Nat.cast_sub h₀, Nat.cast_sub h₁, Nat.cast_pow, Nat.cast_one]
  ring

/-- Exact factorization of UNIFORM cardinal volumes only; no factorization of β. -/
theorem jointVarianceUniformCoefficient_eq_product
    (w₀ : D.filling.chosenPlaces 0) (w₁ : D.filling.chosenPlaces 1) (l : Fin D.shape.n) :
    D.jointVarianceUniformCoefficient w₀ w₁ l =
      D.jointUniformSiteCoefficient 0 w₀ l * D.jointUniformSiteCoefficient 1 w₁ l := by
  have hg₀ : (Fintype.card (PrimeGroup D 0) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hg₁ : (Fintype.card (PrimeGroup D 1) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hq₀ : 1 < (Fintype.card (ResField w₀.val) : ℝ) := by exact_mod_cast (Fintype.one_lt_card (α := ResField w₀.val))
  have hq₁ : 1 < (Fintype.card (ResField w₁.val) : ℝ) := by exact_mod_cast (Fintype.one_lt_card (α := ResField w₁.val))
  have hr := (D.joint_cardinal_rank_bounds l).2
  have hd₀ : (Fintype.card (ResField w₀.val) : ℝ) ^ Fintype.card D.shape.BesselIndex - 1 ≠ 0 :=
    ne_of_gt (sub_pos.mpr (one_lt_pow₀ hq₀ hr))
  have hd₁ : (Fintype.card (ResField w₁.val) : ℝ) ^ Fintype.card D.shape.BesselIndex - 1 ≠ 0 :=
    ne_of_gt (sub_pos.mpr (one_lt_pow₀ hq₁ hr))
  unfold jointVarianceUniformCoefficient
  rw [D.jointOrientationUniform_eq_cardinal, D.jointOrientationUniform_eq_cardinal]
  unfold jointHistogramScale jointUniformSiteCoefficient siteCoefficient
  rw [mul_pow, Real.sqrt_mul (pow_nonneg (Nat.cast_nonneg _) _)]
  field_simp
  ring

theorem jointUniformSiteCoefficient_mem_unit_interval
    (i : Fin 2) (w : D.filling.chosenPlaces i) (l : Fin D.shape.n) :
    D.jointUniformSiteCoefficient i w l ∈ Set.Icc (0 : ℝ) 1 := by
  have hq : 1 < (Fintype.card (ResField w.val) : ℝ) := by exact_mod_cast (Fintype.one_lt_card (α := ResField w.val))
  exact ⟨siteCoefficient_nonneg hq.le _ _,
    siteCoefficient_le_one hq (D.joint_cardinal_rank_bounds l).2 (D.joint_cardinal_rank_bounds l).1⟩

/-- The actual uniform joint coefficient is bounded without a weighted arithmetic premise. -/
theorem jointVarianceUniformCoefficient_mem_unit_interval
    (w₀ : D.filling.chosenPlaces 0) (w₁ : D.filling.chosenPlaces 1) (l : Fin D.shape.n) :
    D.jointVarianceUniformCoefficient w₀ w₁ l ∈ Set.Icc (0 : ℝ) 1 := by
  rw [D.jointVarianceUniformCoefficient_eq_product]
  have h₀ := D.jointUniformSiteCoefficient_mem_unit_interval 0 w₀ l
  have h₁ := D.jointUniformSiteCoefficient_mem_unit_interval 1 w₁ l
  exact ⟨mul_nonneg h₀.1 h₁.1, by
    simpa using mul_le_mul h₀.2 h₁.2 h₁.1 (show (0 : ℝ) ≤ 1 by norm_num)⟩

@[simp]
theorem jointVarianceUniformCoefficient_zero
    (w₀ : D.filling.chosenPlaces 0) (w₁ : D.filling.chosenPlaces 1) :
    D.jointVarianceUniformCoefficient w₀ w₁ 0 = 0 := by
  rw [D.jointVarianceUniformCoefficient_eq_product]
  simp [jointUniformSiteCoefficient]


/-- Discharges the bridge's positivity premise by actual finite-group counting. -/
theorem jointVarianceCoefficient_pos
    (w₀ : D.filling.chosenPlaces 0) (w₁ : D.filling.chosenPlaces 1) :
    0 < D.jointVarianceCoefficient w₀ w₁ :=
  D.a32_joint_variance_coefficient_pos_of_uniform_le_one w₀ w₁
    (fun l => (D.jointVarianceUniformCoefficient_mem_unit_interval w₀ w₁ l).2)

end New.Data
