-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Determinants.JointHistogram2

noncomputable section
open scoped Classical
open Finset
namespace A32.JointVariance
open TrackA36.FixerContrast
attribute [local instance low] Fintype.ofFinite
variable {G₀ G₁ I J : Type} [Group G₀] [Group G₁] [Fintype G₀] [Fintype G₁]
  [Fintype I] [Fintype J]

def volume (H : Subgroup G₀) (K : Subgroup G₁) : ℝ :=
  (Fintype.card H : ℝ)*(Fintype.card K : ℝ)

def uniformMean (β : G₀ → G₁ → ℝ) : ℝ := avg fun x ↦ avg (β x)

def marginalExcess (H : Subgroup G₀) (K : Subgroup G₁) (β : G₀ → G₁ → ℝ) : ℝ :=
  (mean H (fun x ↦ avg (β x))-uniformMean β)+
  (avg (fun x ↦ mean K (β x))-uniformMean β)

def mixedVariance (H : Subgroup G₀) (K : Subgroup G₁) (β : G₀ → G₁ → ℝ) : ℝ :=
  contrast H fun x ↦ contrast K (β x)


/-- Exact cardinal-weighted four-rectangle decomposition. No independence of β. -/
theorem rectangle_decomposition (H : Subgroup G₀) (K : Subgroup G₁) (β : G₀ → G₁ → ℝ) :
    (∑ x : H,∑ y : K,β x y)=volume H K*
      (uniformMean β+marginalExcess H K β+mixedVariance H K β) := by
  have hf := four_rectangles H K β
  have he : uniformMean β+marginalExcess H K β+mixedVariance H K β=
      mean H (fun x ↦ mean K (β x)) := by
    dsimp only [marginalExcess,uniformMean,mixedVariance]
    linarith only [hf]
  rw [he]
  simp only [volume,mean,avg,smul_eq_mul,←mul_sum]
  field_simp

def inventoryUniform (U : I → Subgroup G₀) (V : J → Subgroup G₁) : ℝ :=
  ∑ i,∑ j,volume (U i) (V j)

def inventoryMarginal (U : I → Subgroup G₀) (V : J → Subgroup G₁) (β : G₀ → G₁ → ℝ) : ℝ :=
  ∑ i,∑ j,volume (U i) (V j)*marginalExcess (U i) (V j) β

def inventoryMixed (U : I → Subgroup G₀) (V : J → Subgroup G₁) (β : G₀ → G₁ → ℝ) : ℝ :=
  ∑ i,∑ j,volume (U i) (V j)*mixedVariance (U i) (V j) β


/-- Exact inventory identity, retaining each subgroup's own cardinality. -/
theorem inventory_decomposition (U : I → Subgroup G₀) (V : J → Subgroup G₁) (β : G₀ → G₁ → ℝ) :
    (∑ i,∑ j,∑ x : U i,∑ y : V j,β x y)=
      inventoryUniform U V*uniformMean β+inventoryMarginal U V β+inventoryMixed U V β := by
  simp_rw [rectangle_decomposition]
  simp [inventoryUniform,inventoryMarginal,inventoryMixed,mul_add,sum_add_distrib,sum_mul]


theorem count_weight_sum (U : I → Subgroup G₀) (f : G₀ → ℝ) :
    (∑ x : G₀,TrackA36.Histogram.count U x*f x)=∑ i,∑ x : U i,f x := by
  simp only [TrackA36.Histogram.count,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp only [ite_mul,one_mul,zero_mul,←sum_filter]
  exact sum_subtype _ (by simp) f

/-- Fubini for product groups and arbitrary subgroup inventories. -/
theorem pair_count_eq_rectangles (U : I → Subgroup G₀) (V : J → Subgroup G₁) (β : G₀ → G₁ → ℝ) :
    (∑ x : G₀,∑ y : G₁,TrackA36.Histogram.count U x*TrackA36.Histogram.count V y*β x y)=
      ∑ i,∑ j,∑ x : U i,∑ y : V j,β x y := by
  simp_rw [mul_assoc,←mul_sum]
  rw [count_weight_sum]
  apply sum_congr rfl
  intro i _
  simp_rw [count_weight_sum V]
  rw [sum_comm]
end A32.JointVariance
