-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Arithmetic.CardinalRectangle
noncomputable section
open scoped Classical InnerProductSpace
open Finset Fintype
namespace A32.CenteredIdentity
open TrackA36.FixerContrast
attribute [local instance low] Fintype.ofFinite
variable {G G₀ G₁ : Type} [Group G] [Fintype G] [Group G₀] [Fintype G₀]
  [Group G₁] [Fintype G₁]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]


theorem norm_avg_sq (F : G → V) (β : G → ℝ)
    (h : ∀ x y, ⟪F x,F y⟫_ℝ=β (x⁻¹*y)) : ‖avg F‖^2 = avg β := by
  have hl (f : G → V) (v : V) : ⟪avg f,v⟫_ℝ = avg (fun i ↦ ⟪f i,v⟫_ℝ) := by
    simp [avg,real_inner_smul_left,sum_inner,smul_eq_mul]
  have hr (v : V) (f : G → V) : ⟪v,avg f⟫_ℝ = avg (fun i ↦ ⟪v,f i⟫_ℝ) := by
    simp [avg,real_inner_smul_right,inner_sum,smul_eq_mul]
  have ha (g : G) : avg (fun y ↦ β (g*y)) = avg β := by
    unfold avg
    congr 1
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun _ ↦ rfl)
  rw [←real_inner_self_eq_norm_sq,hl]
  simp only [hr,h,ha]
  simp [avg,smul_eq_mul,Fintype.card_ne_zero]

omit [Group G₁] in
/-- Finite probability Fubini for one centered coordinate. -/
theorem avg_contrast_swap (H : Subgroup G₀) (β : G₀ → G₁ → ℝ) :
    avg (fun y ↦ contrast H (fun x ↦ β x y)) =
      contrast H (fun x ↦ avg (β x)) := by
  have hm : avg (fun y : G₁ ↦ mean H (fun x ↦ β x y)) =
      mean H (fun x ↦ avg (β x)) := by
    dsimp only [mean,avg,smul_eq_mul]
    simp_rw [←mul_sum]
    rw [sum_comm]
    ring
  have ha : avg (fun y : G₁ ↦ avg (fun x ↦ β x y)) =
      avg (fun x ↦ avg (β x)) := by
    unfold avg
    simp only [smul_eq_mul,←mul_sum]
    rw [sum_comm]
    ring
  calc
    _ = avg (fun y : G₁ ↦ mean H (fun x ↦ β x y)) -
        avg (fun y : G₁ ↦ avg (fun x ↦ β x y)) := by
      simp [contrast,avg,smul_eq_mul,sum_sub_distrib,mul_sub]
    _ = _ := by rw [hm,ha];rfl

def leftMarginal (H : Subgroup G₀) (β : G₀ → G₁ → ℝ) : ℝ :=
  contrast H (fun x ↦ avg (β x))

def rightMarginal (K : Subgroup G₁) (β : G₀ → G₁ → ℝ) : ℝ :=
  avg (fun x ↦ contrast K (β x))

def leftIdentity (H : Subgroup G₀) (β : G₀ → G₁ → ℝ) : ℝ :=
  contrast H (fun x ↦ β x 1)

def rightIdentity (K : Subgroup G₁) (β : G₀ → G₁ → ℝ) : ℝ :=
  contrast K (β 1)

variable {I J : Type} [Fintype I] [Fintype J]

end A32.CenteredIdentity
