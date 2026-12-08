-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.FourierAnalysis.JointVarianceConsumer

noncomputable section
namespace TrackA38.Contrast
open Finset Fintype New TrackA36.FixerContrast TrackA36.Histogram A32.JointVariance
open scoped Classical
attribute [local instance low] Fintype.ofFinite
attribute [local instance 2000] TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.instIsAdmissibleEFilling

variable {G H I J : Type} [Group G] [Group H] [Fintype G] [Fintype H] [Fintype I] [Fintype J]

private theorem avg_bounds {A : Type} [Fintype A] [Nonempty A]
    (f : A → ℝ) {b : ℝ} (h : ∀ x, 0 ≤ f x ∧ f x ≤ b) : 0 ≤ avg f ∧ avg f ≤ b := by
  have h0 := sum_nonneg (s:=univ) (fun x _ ↦ (h x).1)
  have h1 := sum_le_sum (s:=univ) (fun x _ ↦ (h x).2)
  have hcard : 0 < (card A : ℝ) := by exact_mod_cast Fintype.card_pos
  simp only [sum_const,card_univ,nsmul_eq_mul] at h1
  unfold avg
  simp only [smul_eq_mul]
  exact ⟨mul_nonneg (inv_nonneg.mpr hcard.le) h0, by
    calc _ ≤ (card A:ℝ)⁻¹*((card A:ℝ)*b) := by gcongr
         _ = b := by field_simp⟩

/-- A bounded nonnegative density costs at most twice its ceiling in a
double centered rectangle. The density need not be of positive type. -/
theorem rectangle_cap (U : Subgroup G) (V : Subgroup H) (f : G → H → ℝ)
    {b : ℝ} (h : ∀ x y, 0 ≤ f x y ∧ f x y ≤ b) : mixedVariance U V f ≤ 2*b := by
  have a x := avg_bounds (f x) (h x)
  have c x := avg_bounds (fun y:V ↦ f x y) (fun y ↦ h x y)
  have ac := avg_bounds (fun x:U ↦ avg (f x)) (fun x ↦ a x)
  have cc := avg_bounds (fun x:U ↦ mean V (f x)) (fun x ↦ c x)
  have ca := avg_bounds (fun x ↦ mean V (f x)) c
  have aa := avg_bounds (fun x ↦ avg (f x)) a
  rw [mixedVariance,four_rectangles]
  change avg (fun x:U ↦ mean V (f x)) - avg (fun x:U ↦ avg (f x)) - _ + _ ≤ _
  linarith only [ac.1,cc.2,ca.1,aa.2]

private theorem inventory_cap (U : I → Subgroup G) (V : J → Subgroup H) (f : G → H → ℝ)
    {b : ℝ} (h : ∀ x y, 0 ≤ f x y ∧ f x y ≤ b) :
    inventoryMixed U V f ≤ inventoryUniform U V*(2*b) := by
  unfold inventoryMixed inventoryUniform
  simp_rw [sum_mul]
  exact sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_left (rectangle_cap _ _ f h) (by unfold volume; positivity)

private theorem avg_add' {A : Type} [Fintype A] (f h : A → ℝ) :
    avg (fun x ↦ f x + h x) = avg f + avg h := by simp [avg,sum_add_distrib,mul_add]

private theorem contrast_add' (U : Subgroup G) (f h : G → ℝ) :
    contrast U (fun x ↦ f x + h x) = contrast U f + contrast U h := by
  simp only [contrast,mean,avg_add']; ring

private theorem inv_add (U : I → Subgroup G) (V : J → Subgroup H) (f h : G → H → ℝ) :
    inventoryMixed U V (fun x y ↦ f x y + h x y) =
      inventoryMixed U V f + inventoryMixed U V h := by
  simp only [inventoryMixed,mixedVariance,contrast_add',mul_add,sum_add_distrib]

variable {P : Parameters} (D : Data P)
variable (w₀ : D.filling.chosenPlaces 0) (w₁ : D.filling.chosenPlaces 1)
local notation "G₀" => PrimeGroup D 0
local notation "G₁" => PrimeGroup D 1

def mixedAt (f : G₀ → G₁ → ℝ) (l : Fin D.shape.n) : ℝ :=
  D.jointHistogramScale w₀ w₁ *
    (inventoryMixed (D.jointPrimeDirection 0 w₀ l false) (D.jointPrimeDirection 1 w₁ l false) f +
     inventoryMixed (D.jointPrimeDirection 0 w₀ l true) (D.jointPrimeDirection 1 w₁ l true) f)

private theorem mixedAt_add (f h : G₀ → G₁ → ℝ) (l : Fin D.shape.n) :
    mixedAt D w₀ w₁ (fun x y ↦ f x y+h x y) l =
      mixedAt D w₀ w₁ f l + mixedAt D w₀ w₁ h l := by
  simp only [mixedAt,inv_add]; ring

/-- Exact per-order arithmetic substitution. Only the amount above the
chosen pointwise cap on the original physical two-prime source is charged. -/
theorem actual_tail (l : Fin D.shape.n) {b : ℝ} (hb : 0 ≤ b) :
    D.jointVarianceMixed w₀ w₁ l ≤
      D.jointVarianceUniformCoefficient w₀ w₁ l *
        ((card G₀:ℝ)*(card G₁:ℝ))*(2*b) +
      mixedAt D w₀ w₁ (fun x y ↦ max (pairWeight D x y-b) 0) l := by
  let f (x:G₀) (y:G₁) := min (pairWeight D x y) b
  let h (x:G₀) (y:G₁) := max (pairWeight D x y - b) 0
  have hf x y : 0 ≤ f x y ∧ f x y ≤ b := ⟨le_min (sq_nonneg _) hb,min_le_right _ _⟩
  have hs : pairWeight D = (fun x y ↦ f x y+h x y) := by
    funext x y
    dsimp [f,h]
    rcases le_total (pairWeight D x y) b with h' | h'
    · simp [min_eq_left h',max_eq_right (sub_nonpos.mpr h')]
    · simp [min_eq_right h',max_eq_left (sub_nonneg.mpr h')]
  have hc d := inventory_cap (D.jointPrimeDirection 0 w₀ l d)
    (D.jointPrimeDirection 1 w₁ l d) f hf
  have hz : 0 ≤ D.jointHistogramScale w₀ w₁ := by unfold New.Data.jointHistogramScale; positivity
  change mixedAt D w₀ w₁ (pairWeight D) l ≤ _
  conv_lhs => rw [hs,mixedAt_add]
  apply add_le_add_left
  calc mixedAt D w₀ w₁ f l ≤ D.jointHistogramScale w₀ w₁ *
        ((D.jointOrientationUniform w₀ w₁ l false+D.jointOrientationUniform w₀ w₁ l true)*(2*b)) :=
      mul_le_mul_of_nonneg_left (by rw [add_mul]; exact add_le_add (hc false) (hc true)) hz
       _ = _ := by unfold New.Data.jointVarianceUniformCoefficient; field_simp


end TrackA38.Contrast
