-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.FourierAnalysis.EnergyBudget

noncomputable section
open scoped Classical InnerProductSpace
open Finset Fintype
namespace TrackA39.EnergyPartner
open TrackA36.FixerContrast A32.CenteredIdentity
attribute [local instance low] Fintype.ofFinite
variable {G G₀ G₁ : Type} [Group G] [Fintype G] [Group G₀] [Fintype G₀]
  [Group G₁] [Fintype G₁] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A single opposite-fixer translate tests energy in the orthogonal complement
of the subgroup mean. The factor 1/2 on coefficient displacement is independent
of the size of the subgroup. -/
theorem mean_partner (F : G → V) (β : G → ℝ) (h : ∀ x y, ⟪F x,F y⟫_ℝ=β (x⁻¹*y)) (k : G) :
    avg β ≤ (β 1+β k)/2 := by
  let M := avg F
  have hm (a : G) : ⟪F a,M⟫_ℝ=avg β := by
    dsimp [M,avg]
    simp only [real_inner_smul_right,inner_sum,h]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulLeft a⁻¹) _ _ (fun _ ↦ rfl)
  have hMM : ⟪M,M⟫_ℝ=avg β := (real_inner_self_eq_norm_sq M).trans (norm_avg_sq F β h)
  have pp := sq_nonneg ‖(F 1+F k)-(M+M)‖
  rw [←real_inner_self_eq_norm_sq] at pp
  simp only [inner_sub_left,inner_sub_right,inner_add_left,inner_add_right] at pp
  have hM (a:G) : ⟪M,F a⟫_ℝ=avg β := (real_inner_comm _ _).trans (hm a)
  have hk : ⟪F k,F 1⟫_ℝ=β k := by rw [real_inner_comm]; simpa using h 1 k
  rw [hm,hm,hM,hM,hMM,hk,h 1 1,h k k,h 1 k] at pp
  simp only [inv_mul_cancel,inv_one,one_mul] at pp
  linarith

theorem contrast_partner (H : Subgroup G) (k : H) (F : G → V) (β : G → ℝ)
    (h : ∀ x y, ⟪F x,F y⟫_ℝ=β (x⁻¹*y)) :
    contrast H β ≤ (β 1+β k)/2-avg β := by
  exact sub_le_sub_right (mean_partner (fun i : H ↦ F i) (fun i : H ↦ β i)
    (fun i j ↦ h i j) k) _

def mixedPrice (U : Subgroup G₀) (H : Subgroup G₁) (u : U) (k : H) (β : G₀ → G₁ → ℝ) : ℝ :=
  min ((leftIdentity U β+contrast U (fun x ↦ β x k))/2-leftMarginal U β)
    ((rightIdentity H β+contrast H (β u))/2-rightMarginal H β)

theorem mixed_le (U : Subgroup G₀) (H : Subgroup G₁) (u : U) (k : H) (F : G₀ → G₁ → V)
    (β : G₀ → G₁ → ℝ) (h : ∀ x y x' y', ⟪F x y,F x' y'⟫_ℝ=β (x⁻¹*x') (y⁻¹*y')) :
    A32.JointVariance.mixedVariance U H β ≤ mixedPrice U H u k β := by
  refine le_min ?_ ?_
  · have hc := contrast_partner H k (fun y ↦ contrast U (fun x ↦ F x y))
      (fun y ↦ contrast U (fun x ↦ β x y))
      (fun y y' ↦ contrast_inner U _ _ _ (fun x x' ↦ h x y x' y'))
    rw [←contrast_swap,avg_contrast_swap] at hc
    exact hc
  · exact contrast_partner U u (fun x ↦ contrast H (F x)) (fun x ↦ contrast H (β x))
      (fun x x' ↦ contrast_inner H _ _ _ (fun y y' ↦ h x y x' y'))


open New TrackA36.Histogram TrackA36.FixerPrice
open TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data
attribute [local instance 2000] TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.instIsAdmissibleEFilling
variable {P : Parameters} (D : Data P)

theorem actual (U : Subgroup (PrimeGroup D 0)) (H : Subgroup (PrimeGroup D 1)) (u : U) (k : H) :
    A32.JointVariance.mixedVariance U H (pairWeight D) ≤ mixedPrice U H u k (pairWeight D) := by
  let _ := InnerProductSpace.complexToReal (G:=PiLp 2 fun _ : Fin
    (Module.finrank ℂ (D.principalForms (D.spaceY 0))) ↦ D.principalForms (D.spaceY 0))
  exact mixed_le U H u k (fun x y ↦ actualVec D ((split D).symm (x,y))) _
    (fun x y x' y' ↦ D.centered_actual_gram x x' y y')


/-- A pair of explicit spikes from the two stabilizers is always sufficient for
an upper bound. Taking this finite minimum automatically retains the old identity. -/
def best (U : Subgroup G₀) (H : Subgroup G₁) (β : G₀ → G₁ → ℝ) : ℝ :=
  (univ : Finset (U×H)).inf' univ_nonempty (fun z ↦ mixedPrice U H z.1 z.2 β)

theorem actual_best (U : Subgroup (PrimeGroup D 0)) (H : Subgroup (PrimeGroup D 1)) :
    A32.JointVariance.mixedVariance U H (pairWeight D) ≤ best U H (pairWeight D) :=
  Finset.le_inf' _ _ fun z _ ↦ actual D U H z.1 z.2

variable (w₀ : D.filling.chosenPlaces 0) (w₁ : D.filling.chosenPlaces 1)

def orientationPrice (l : Fin D.shape.n) (dual : Bool) : ℝ :=
  let U := D.jointPrimeDirection 0 w₀ l dual
  let H := D.jointPrimeDirection 1 w₁ l dual
  ∑ i, ∑ j, A32.JointVariance.volume (U i) (H j)*best (U i) (H j) (pairWeight D)


def layerPrice (l : Fin D.shape.n) : ℝ :=
  D.jointHistogramScale w₀ w₁*(orientationPrice D w₀ w₁ l false+orientationPrice D w₀ w₁ l true)


def price (b : ℝ) : ℝ := ∑ l,D.cumulativeJointKernelFactor l*(Energy.common D w₀ w₁ l+
  min (layerPrice D w₀ w₁ l) (Energy.cap D w₀ w₁ b l))


open TrackA38
def totalPrice (c b : ℝ) : ℝ := min (Energy.exceptional D c)
    ((D.cumulativeJointKernelDenom*Arithmetic.witnessed D+price D w₀ w₁ b)/Arithmetic.coefficient D w₀ w₁)


end TrackA39.EnergyPartner
