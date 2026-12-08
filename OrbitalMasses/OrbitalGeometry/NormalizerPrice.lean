import OrbitalMasses.OrbitalGeometry.Normalizer

noncomputable section
open scoped Classical
open Finset Fintype New NumberField Matrix
namespace TrackA39.Normalizer
open TrackA36.Histogram A32.CenteredIdentity TrackA38
open TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data
attribute [local instance 2000] TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.instIsAdmissibleEFilling
attribute [local instance low] Fintype.ofFinite
set_option synthInstance.maxHeartbeats 800000
variable {P : Parameters} (D : Data P)

def sample (i : Fin 2) (H : Subgroup (PrimeGroup D i)) : Subgroup (PrimeGroup D i) :=
  H ⊓ ⨅ w : D.filling.chosenPlaces i,(Subgroup.normalizer (D.filling.besselSiteInducingGroup i w : Set _)).comap
    (MonoidHom.mk' (fun g : PrimeGroup D i ↦ g w) (by simp))

def rectangle (U : Subgroup (PrimeGroup D 0)) (H : Subgroup (PrimeGroup D 1)) : ℝ :=
  min (EnergyPartner.best U H (pairWeight D))
    (min (share D 1 (sample D 1 H)*leftIdentity U (pairWeight D)-leftMarginal U (pairWeight D))
      (share D 0 (sample D 0 U)*rightIdentity H (pairWeight D)-rightMarginal H (pairWeight D)))

theorem rectangle_bound (U : Subgroup (PrimeGroup D 0)) (H : Subgroup (PrimeGroup D 1)) :
    A32.JointVariance.mixedVariance U H (pairWeight D) ≤ rectangle D U H ∧
      rectangle D U H ≤ EnergyPartner.best U H (pairWeight D) :=
  ⟨le_min (EnergyPartner.actual_best D U H)
    (actual_two_sided D (sample D 0 U) U (sample D 1 H) H inf_le_left inf_le_left), min_le_left _ _⟩

variable (w₀ : D.filling.chosenPlaces 0) (w₁ : D.filling.chosenPlaces 1)
def orientationPrice (l : Fin D.shape.n) (dual : Bool) : ℝ :=
  let U := D.jointPrimeDirection 0 w₀ l dual
  let H := D.jointPrimeDirection 1 w₁ l dual
  ∑ i, ∑ j, A32.JointVariance.volume (U i) (H j)*rectangle D (U i) (H j)

theorem orientation_bound (l : Fin D.shape.n) (dual : Bool) :
    D.jointOrientationMixed w₀ w₁ l dual ≤ orientationPrice D w₀ w₁ l dual ∧
    orientationPrice D w₀ w₁ l dual ≤ EnergyPartner.orientationPrice D w₀ w₁ l dual := by
  constructor
  · exact sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (rectangle_bound D _ _).1 (by unfold A32.JointVariance.volume; positivity)
  · exact sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (rectangle_bound D _ _).2 (by unfold A32.JointVariance.volume; positivity)

def layerPrice (l : Fin D.shape.n) : ℝ :=
  D.jointHistogramScale w₀ w₁*(orientationPrice D w₀ w₁ l false+orientationPrice D w₀ w₁ l true)

theorem layer_bound (l : Fin D.shape.n) : D.jointVarianceMixed w₀ w₁ l ≤ layerPrice D w₀ w₁ l ∧
    layerPrice D w₀ w₁ l ≤ EnergyPartner.layerPrice D w₀ w₁ l := by
  have hf := orientation_bound D w₀ w₁ l false
  have ht := orientation_bound D w₀ w₁ l true
  have hp : 0≤D.jointHistogramScale w₀ w₁ := by unfold New.Data.jointHistogramScale; positivity
  exact ⟨mul_le_mul_of_nonneg_left (add_le_add hf.1 ht.1) hp, mul_le_mul_of_nonneg_left (add_le_add hf.2 ht.2) hp⟩

def price (b : ℝ) : ℝ := ∑ l,D.cumulativeJointKernelFactor l*(Energy.common D w₀ w₁ l+
  min (layerPrice D w₀ w₁ l) (Energy.cap D w₀ w₁ b l))

theorem price_bound {b : ℝ} (hb : 0≤b) : D.jointVarianceMeasuredPrice w₀ w₁ ≤ price D w₀ w₁ b ∧
    price D w₀ w₁ b ≤ EnergyPartner.price D w₀ w₁ b := by
  constructor
  · exact sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left
      (add_le_add_right (le_min (layer_bound D w₀ w₁ l).1 (Contrast.actual_tail D w₀ w₁ l hb)) _)
      (D.jointKernelFactor_mem_unit_interval l).1
  · exact sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left
      (add_le_add_right (min_le_min_right _ (layer_bound D w₀ w₁ l).2) _) (D.jointKernelFactor_mem_unit_interval l).1

def totalPrice (c b : ℝ) : ℝ := min (Energy.exceptional D c)
    ((D.cumulativeJointKernelDenom*Arithmetic.witnessed D+price D w₀ w₁ b)/Arithmetic.coefficient D w₀ w₁)

theorem total_bound {b c : ℝ} (hb : 0≤b) (hc : 0≤c) :
    (∑ s, residueWeight D s) ≤ totalPrice D w₀ w₁ c b ∧
      totalPrice D w₀ w₁ c b ≤ EnergyPartner.totalPrice D w₀ w₁ c b := by
  have hp (i : Fin 2) : 0 < (D.levelPrime i:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (D.levelPrime_prime i).one_lt)
  have hQ : 0≤D.cumulativeJointKernelDenom := mul_nonneg (hp 0).le (hp 1).le
  have hK : 0<Arithmetic.coefficient D w₀ w₁ := add_pos_of_pos_of_nonneg (D.jointVarianceCoefficient_pos w₀ w₁)
    (mul_nonneg hQ (by unfold Arithmetic.lineShare; positivity))
  constructor
  · refine le_min (Exceptional.weighted_total D hc) ((le_div_iff₀ hK).mpr ?_)
    have H := Arithmetic.measured_with_refund D w₀ w₁ (fun _ ↦ Overlap.anchor D)
    have H' : Arithmetic.lineShare D w₀ w₁*(∑ s,residueWeight D s) ≤ _ := Overlap.paired_line_refund D w₀ w₁
    unfold Arithmetic.coefficient
    linarith only [H,mul_le_mul_of_nonneg_left H' hQ,(price_bound D w₀ w₁ hb).1]
  · exact min_le_min_left _ (div_le_div_of_nonneg_right
      (add_le_add_right (price_bound D w₀ w₁ hb).2 _) hK.le)

end TrackA39.Normalizer
