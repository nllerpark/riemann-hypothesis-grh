import New.A31.Flag
import Mathlib.Data.Matrix.Block
noncomputable section
namespace New
open Finset Fintype Real Matrix Complex
open scoped Classical
variable {I G X : Type*} [Fintype I] [Fintype G] [Fintype X] [Zero X] [DecidableEq X]

/-- Fourier configurations on a product of sites. A coordinate on an axis
has cost one and a both-nonzero coordinate has cost the inverse size of X. -/
def axisPrice (x : X × X) : ℝ :=
  if x.1 = 0 ∨ x.2 = 0 then 1 else (card X:ℝ)⁻¹

lemma sum_axisPrice_le : ∑ x : X × X, axisPrice x ≤ 3 * card X := by
  have hp : 0 < (card X:ℝ) := by exact_mod_cast Fintype.card_pos
  calc _ ≤ ∑ x : X × X, ((if x.1=0 then (1:ℝ) else 0)+(if x.2=0 then 1 else 0)+(card X:ℝ)⁻¹) :=
             sum_le_sum fun x _ ↦ by
               unfold axisPrice
               split_ifs <;> first | positivity | linarith [inv_nonneg.mpr hp.le] | tauto
       _ = _ := by
          rw [Fintype.sum_prod_type]
          simp [Finset.sum_add_distrib, nsmul_eq_mul, hp.ne', mul_add, add_mul]
          simp [apply_ite Finset.card, apply_ite (Nat.cast : ℕ → ℝ)]
          ring

/-- An inverse field-size factor at every bad site, even for fully correlated
group weights. The product Fourier response is priced on its active support. -/
theorem multiSite_kernel_bound (q : ℕ) (hq : 0 < q)
    (β : G → ℝ) (hβ : ∀ g, 0 ≤ β g) (kern : I → G → ℕ)
    (bad : G → Prop) [DecidablePred bad] (hbad : ∀ g, bad g → ∀ i, q ≤ kern i g)
    (phase : I → X × X → G → ℂ)
    (horth : ∀ i g, ∑ x, phase i x g = (card X:ℂ) * kern i g)
    {B : ℝ} (hB : 0 ≤ B)
    (hFourier : ∀ F : I → X × X, (∑ g, ((∏ i,phase i (F i) g) * β g)).re ≤
      B * ∏ i, axisPrice (F i)) :
    (q:ℝ)^card I * (∑ g with bad g, β g) ≤ 3^card I * B := by
  classical
  have hN : 0 < (card X:ℝ) := by exact_mod_cast Fintype.card_pos
  have orth_prod (g : G) : ∑ F : I → X × X, ∏ i, phase i (F i) g =
      (card X:ℂ)^card I * ∏ i, (kern i g:ℂ) := by
    rw [← Fintype.prod_sum (fun (i : I) (x : X × X) ↦ phase i x g), show (card X:ℂ)^card I = ∏ _ : I, (card X:ℂ) by simp,
      ← prod_mul_distrib]
    exact prod_congr rfl fun i _ ↦ horth i g
  have hsum : (card X:ℝ)^card I * (∑ g, (∏ i, (kern i g:ℝ)) * β g) =
      ∑ F : I → X × X, (∑ g, ((∏ i,phase i (F i) g) * β g)).re := by
    calc _ = (∑ g, (card X:ℂ)^card I * (∏ i, (kern i g:ℂ)) * β g).re := by
               rw [mul_sum]
               simp only [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_prod,
                 ← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_re]
               ring_nf
         _ = _ := by
               simp_rw [← orth_prod, sum_mul]
               rw [sum_comm, Complex.re_sum]
  have htot : ∑ g, (∏ i, (kern i g:ℝ)) * β g ≤ 3^card I * B := by
    apply le_of_mul_le_mul_left ?_ (pow_pos hN (card I))
    rw [hsum]
    calc _ ≤ ∑ F : I → X × X, B * ∏ i, axisPrice (F i) := sum_le_sum fun F _ ↦ hFourier F
         _ = B * (∑ x : X × X, axisPrice x)^card I := by
               rw [← mul_sum, ← Fintype.prod_sum]; simp
         _ ≤ B * (3 * (card X:ℝ))^card I := by
               gcongr
               · exact sum_nonneg fun x _ ↦ by unfold axisPrice; split_ifs <;> positivity
               · exact sum_axisPrice_le
         _ = _ := by rw [mul_pow]; ring
  apply le_trans _ htot
  rw [mul_sum, sum_filter]
  apply sum_le_sum
  intro g hg
  split_ifs with h
  · exact mul_le_mul_of_nonneg_right (by
      rw [show (q:ℝ)^card I = ∏ _ : I, (q:ℝ) by simp]
      gcongr with i; exact_mod_cast hbad g h i) (hβ g)
  · exact mul_nonneg (prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) (hβ g)
end New
