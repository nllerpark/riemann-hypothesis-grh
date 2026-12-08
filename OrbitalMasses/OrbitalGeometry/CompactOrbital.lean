-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Determinants.AnalyticHookAmbientConsumer
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Basic

noncomputable section
namespace TrackA33
open MeasureTheory Finset
open scoped Classical ENNReal

variable {K G : Type*} [Group K] [Group G] [Fintype G] [MeasurableSpace K]
  [MeasurableMul K] [MeasurableSpace G] [MeasurableSingletonClass G]
  (μ : Measure K) [μ.IsMulLeftInvariant] (π : K →* G)
  (hm : Measurable π) (hs : Function.Surjective π)

include hm hs

theorem finiteQuotient_map_haar :
    μ.map π = μ (π.ker : Set K) • Measure.count := by
  apply Measure.ext_of_singleton
  intro t
  rw [Measure.map_apply hm (measurableSet_singleton _),Measure.smul_apply]
  simp only [Measure.count_singleton,smul_eq_mul,mul_one]
  obtain ⟨a, rfl⟩ := hs t
  rw [← measure_preimage_mul μ a (π ⁻¹' {π a})]
  congr 1
  ext x
  simp [MonoidHom.mem_ker]

theorem finiteQuotient_setIntegral {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (H : Finset G) (f : G → V) :
    ∫ y in π ⁻¹' (H : Set G), f (π y) ∂μ =
      (μ.real (π.ker : Set K)) • ∑ g ∈ H, f g := by
  have hmeas : StronglyMeasurable f := .of_discrete
  rw [← integral_map_of_stronglyMeasurable hm hmeas,
    ← Measure.restrict_map hm H.measurableSet, finiteQuotient_map_haar μ π hm hs,
    Measure.restrict_smul, integral_smul_measure, setIntegral_finset H Integrable.of_finite]
  simp [measureReal_def]

/-- The compact orbital integral on the full integral group, tested on any
finite union of residue fibers, with the inner integral left unnormalized. -/
theorem finiteQuotient_compact_orbital (H : Finset G) (c : G → ℂ) :
    (∫ x, ‖∫ y in π ⁻¹' (H : Set G), c (π (y*x*y⁻¹)) ∂μ‖^2 ∂μ) =
      (μ.real (π.ker : Set K))^3 * ∑ s : G, ‖∑ h ∈ H, c (h*s*h⁻¹)‖^2 := by
  let v := μ.real (π.ker : Set K)
  let f (s : G) := ‖v • (∑ h ∈ H, c (h*s*h⁻¹))‖^2
  have inner_eq (x : K) :
      (∫ y in π ⁻¹' (H : Set G), c (π (y*x*y⁻¹)) ∂μ) =
        v • ∑ h ∈ H, c (h*π x*h⁻¹) := by
    simpa only [map_mul,map_inv] using
      finiteQuotient_setIntegral μ π hm hs H (fun h => c (h*π x*h⁻¹))
  simp_rw [inner_eq]
  have ho := finiteQuotient_setIntegral μ π hm hs univ f
  simp only [coe_univ,Set.preimage_univ,Measure.restrict_univ] at ho
  change (∫ x, f (π x) ∂μ) = _
  rw [ho]
  simp only [f,norm_smul,Real.norm_eq_abs,mul_pow,
    ← mul_sum,smul_eq_mul]
  dsimp only [v]
  rw [abs_of_nonneg measureReal_nonneg]
  ring
/-- Exact normalization by the measured volume of the subgroup fibers and the
kernel volume; the displayed conjugation mean is normalized by the finite cardinal. -/
theorem compact_orbital_normalized (H : Finset G) (hne : H.Nonempty) (c : G → ℂ) :
    (∫ x, ‖∫ y in π ⁻¹' (H : Set G), c (π (y*x*y⁻¹)) ∂μ‖^2 ∂μ) =
      (μ.real (π ⁻¹' (H : Set G)))^2 * μ.real (π.ker : Set K) *
        ∑ s : G, ‖(H.card : ℝ)⁻¹ • ∑ h ∈ H, c (h*s*h⁻¹)‖^2 := by
  have hvol := finiteQuotient_setIntegral μ π hm hs H (fun _ => (1:ℝ))
  simp only [setIntegral_const, smul_eq_mul, mul_one, sum_const, nsmul_eq_mul] at hvol
  rw [finiteQuotient_compact_orbital μ π hm hs,hvol]
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (H.card : ℝ)⁻¹),
    mul_pow,← mul_sum]
  have hn : (H.card : ℝ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
  field_simp

end TrackA33

namespace TrackA33
end TrackA33

namespace TrackA33
open Matrix A32.StructuralCharacters A32.StructuralAffine
open scoped Classical
open A32.StructuralFinite
open A32.AnalyticHookAmbientConsumer A32.AnalyticConjugacyTransfer
open A32.AnalyticCoinducedCharacter A32.AnalyticAmbientInducedEnergy
open A32.AnalyticMiddleRightBridge A32.AnalyticLastLeftStep
variable {K I : Type*} [Field K] [Fintype K] [Fintype I] [DecidableEq I]

/-- Counting energy for the aligned mirabolic itself, before the full-group
averaging contraction. The endomorphism dimension is evaluated internally. -/
theorem alignedMirabolic_countingEnergy {r : ℕ} (ψ : AddChar K ℂ) (hψ : ψ.IsPrimitive)
    (cRight : Fin (r+1) → K) (hRight : ∀ a, cRight a ≠ 0)
    (cLeft : ℕ → K) (n : ℕ) (hLeft : ∀ m, m ≤ n → cLeft m ≠ 0) :
    countingEnergy (conjugacyAverage (initialHookP (I := I ⊕ Fin (r+2)) (n := n) ψ)
      (characterZeroExtension
        (New.unitriangular (leftBlockLevel (n := n+1) (middleLevel (I := I) (r+1))) K)
        (wholeHookCharacter (I := I) ψ cRight cLeft n))) =
      (Nat.card (New.unitriangular (leftBlockLevel (n := n+1)
        (middleLevel (I := I) (r+1))) K) : ℝ)^2 /
        Nat.card (initialHookP (I := I ⊕ Fin (r+2)) (n := n) ψ) *
        Nat.card (vectorMirabolic (K := K) (Z := I ⊕ Fin 0 → K)) := by
  have h := ambient_countingEnergy_character
    (initialHookP (I := I ⊕ Fin (r+2)) (n := n) ψ)
    (initialHookU (n := n) (middleLevel (I := I) (r+1)) ψ)
    (initialHookCharacter (middleLevel (I := I) (r+1)) ψ
      (wholeHookCharacter (I := I) ψ cRight cLeft n))
  rw [initialHook_zeroExtension,
    wholeHookEnd_finrank (I := I) ψ hψ cRight hRight cLeft n hLeft] at h
  simpa only [← Nat.card_eq_fintype_card,initialHookU_card] using h
end TrackA33
