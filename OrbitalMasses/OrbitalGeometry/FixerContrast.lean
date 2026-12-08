-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.GroupTheory.Index

noncomputable section
namespace TrackA36.FixerContrast
open Finset Fintype
open scoped InnerProductSpace Classical
attribute [local instance low] Fintype.ofFinite

variable {G G₀ G₁ : Type*} [Group G] [Fintype G] [Group G₀] [Fintype G₀] [Group G₁] [Fintype G₁]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Probability-normalized average of a finite family. -/
def avg {I W : Type*} [Fintype I] [AddCommMonoid W] [Module ℝ W] (f : I → W) : W :=
  (Fintype.card I : ℝ)⁻¹ • ∑ i, f i

/-- Uniform subgroup average on ambient arguments, including the trivial subgroup. -/
def mean {W : Type*} [AddCommMonoid W] [Module ℝ W] (H : Subgroup G) (f : G → W) : W :=
  avg fun h : H ↦ f h

def contrast {W : Type*} [AddCommGroup W] [Module ℝ W] (H : Subgroup G) (f : G → W) : W :=
  mean H f - avg f

private theorem avg_const {I : Type*} [Fintype I] [Nonempty I] (c : ℝ) :
    avg (fun _ : I ↦ c) = c := by simp [avg,smul_eq_mul,Fintype.card_ne_zero]

private theorem avg_sub {I : Type*} [Fintype I] (f h : I → ℝ) :
    avg (fun i ↦ f i-h i) = avg f-avg h := by simp [avg,sum_sub_distrib,mul_sub]

private theorem avg_swap {I J : Type*} [Fintype I] [Fintype J] (f : I → J → ℝ) :
    avg (fun i ↦ avg (f i)) = avg (fun j ↦ avg (fun i ↦ f i j)) := by
  dsimp only [avg,smul_eq_mul]
  simp_rw [← mul_sum]
  rw [sum_comm]
  ring

private theorem avg_left (f : G → ℝ) (g : G) : avg (fun x ↦ f (g*x)) = avg f := by
  unfold avg
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun _ ↦ rfl)

private theorem avg_inv_right (f : G → ℝ) (g : G) : avg (fun x ↦ f (x⁻¹*g)) = avg f := by
  unfold avg
  congr 1
  exact Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulRight g)) _ _ (fun _ ↦ rfl)

private theorem avg_inner_left {I : Type*} [Fintype I] (f : I → V) (v : V) :
    ⟪avg f,v⟫_ℝ = avg (fun i ↦ ⟪f i,v⟫_ℝ) := by simp [avg,real_inner_smul_left,sum_inner,smul_eq_mul]

private theorem avg_inner_right {I : Type*} [Fintype I] (v : V) (f : I → V) :
    ⟪v,avg f⟫_ℝ = avg (fun i ↦ ⟪v,f i⟫_ℝ) := by simp [avg,real_inner_smul_right,inner_sum,smul_eq_mul]

/-- Unrestricted test function: the signed uniform contrast has exactly itself as autocorrelation. -/
theorem autocorrelation (H : Subgroup G) (f : G → ℝ) :
    contrast H (fun x ↦ contrast H (fun y ↦ f (x⁻¹*y))) = contrast H f := by
  have hh (x : H) : mean H (fun y ↦ f ((x:G)⁻¹*y)) = mean H f :=
    avg_left (fun z : H ↦ f z) x⁻¹
  have hs : avg (fun x : G ↦ mean H (fun y ↦ f (x⁻¹*y))) = avg f := by
    unfold mean
    rw [avg_swap]
    simp only [avg_inv_right,avg_const]
  unfold contrast
  change avg (fun x : H ↦ mean H (fun y ↦ f ((x:G)⁻¹*y)) - avg (fun y ↦ f ((x:G)⁻¹*y))) -
    avg (fun x : G ↦ mean H (fun y ↦ f (x⁻¹*y)) - avg (fun y ↦ f (x⁻¹*y))) = _
  simp only [avg_sub,hh,avg_left,avg_const,hs,sub_self,sub_zero]

private theorem contrast_inner_left (H : Subgroup G) (F : G → V) (z : V) :
    ⟪contrast H F,z⟫_ℝ = contrast H (fun x ↦ ⟪F x,z⟫_ℝ) := by
  simp only [contrast,mean,inner_sub_left,avg_inner_left]

private theorem contrast_inner_right (H : Subgroup G) (z : V) (F : G → V) :
    ⟪z,contrast H F⟫_ℝ = contrast H (fun x ↦ ⟪z,F x⟫_ℝ) := by
  simp only [contrast,mean,inner_sub_right,avg_inner_right]

theorem contrast_inner (H : Subgroup G) (F F' : G → V) (β : G → ℝ)
    (h : ∀ x y, ⟪F x,F' y⟫_ℝ = β (x⁻¹*y)) :
    ⟪contrast H F,contrast H F'⟫_ℝ = contrast H β := by
  calc _ = contrast H (fun x ↦ contrast H (fun y ↦ ⟪F x,F' y⟫_ℝ)) := by
             rw [contrast_inner_left];simp_rw [contrast_inner_right]
       _ = _ := by simp_rw [h];exact autocorrelation H β

/-- Centered subgroup averages commute across the independent group coordinates. -/
theorem contrast_swap (H₀ : Subgroup G₀) (H₁ : Subgroup G₁) (β : G₀ → G₁ → ℝ) :
    contrast H₀ (fun x ↦ contrast H₁ (β x)) =
      contrast H₁ (fun y ↦ contrast H₀ (fun x ↦ β x y)) := by
  simp only [contrast,mean,avg_sub]
  rw [avg_swap (fun (x:H₀) (y:H₁) ↦ β x y),avg_swap (fun (x:H₀) (y:G₁) ↦ β x y),
    avg_swap (fun (x:G₀) (y:H₁) ↦ β x y),avg_swap β]
  ring


/-- Probability-normalized inclusion-exclusion of the four rectangle averages. -/
theorem four_rectangles (H₀ : Subgroup G₀) (H₁ : Subgroup G₁) (β : G₀ → G₁ → ℝ) :
    contrast H₀ (fun x ↦ contrast H₁ (β x)) =
      mean H₀ (fun x ↦ mean H₁ (β x)) - mean H₀ (fun x ↦ avg (β x)) -
      avg (fun x ↦ mean H₁ (β x)) + avg (fun x ↦ avg (β x)) := by
  simp only [contrast,mean,avg_sub];ring


end TrackA36.FixerContrast
