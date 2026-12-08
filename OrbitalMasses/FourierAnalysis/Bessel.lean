-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import New.A31.Calibration
import OrbitalMasses.Determinants.IndependentFiniteSource

noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 300000
open Finset Complex Fintype Matrix
open scoped Classical BigOperators
attribute [local instance low] Fintype.ofFinite

namespace New.Filling

/-- Sharp uniform central-test constant with unnormalized counting energy. -/
theorem centralTest_four_sq {G : Type*} [Group G] [Fintype G]
    {e : MonoidAlgebra ℂ G} (he : IsCentralProj e) (μ : G → ℂ) (hμ : μ 1 = 1) :
    4 * ‖(∑ s, e.coeff s * μ s) - e.coeff 1‖^2 ≤
      ∑ s ∈ univ.erase 1, ‖μ s‖^2 := by
  classical
  let A := (univ : Finset G).erase 1
  have hsplit : (∑ s, e.coeff s * μ s) - e.coeff 1 =
      ∑ s ∈ A, e.coeff s * μ s := by
    have h := Finset.sum_erase_add (s:=univ) (f:=fun s => e.coeff s * μ s) (mem_univ (1:G))
    simp only [hμ,mul_one] at h
    exact sub_eq_of_eq_add h.symm
  have hnorm : (e.coeff 1).re^2 ≤ ‖e.coeff 1‖^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    nlinarith only [sq_nonneg (e.coeff 1).im]
  have hs := Finset.sum_erase_add (s:=univ) (f:=fun s => ‖e.coeff s‖^2) (mem_univ (1:G))
  rw [sum_norm_sq_coeff_of_isCentralProj he] at hs
  have hvar : (∑ s ∈ A, ‖e.coeff s‖^2) ≤ 1/4 := by
    dsimp only [A]
    nlinarith only [hs,hnorm,sq_nonneg ((e.coeff 1).re-1/2)]
  rw [hsplit]
  have hc : ‖∑ s ∈ A, e.coeff s * μ s‖^2 ≤
      (∑ s ∈ A, ‖e.coeff s‖^2) * (∑ s ∈ A, ‖μ s‖^2) := calc
    _ ≤ (∑ s ∈ A, ‖e.coeff s‖ * ‖μ s‖)^2 := by grw [norm_sum_le,norm_mul_le]
    _ ≤ _ := sum_mul_sq_le_sq_mul_sq ..
  have h := hc.trans (mul_le_mul_of_nonneg_right hvar
    (sum_nonneg (s:=A) fun s _ => sq_nonneg ‖μ s‖))
  change _ ≤ ∑ s ∈ A, ‖μ s‖^2
  linarith only [h]

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)


end New.Filling

namespace New.Filling
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)


end New.Filling

namespace New.Data
open Filling
variable {P : Parameters} (D : Data P)

/-- The complete prime slice, including central tests coupling all residue places. -/
theorem centralTrace_discrepancy (i : Fin 2)
    {e : MonoidAlgebra ℂ (∀ w : D.filling.chosenPlaces i, GL D.RowIndex (ResField w.val))}
    (he : IsCentralProj e) :
    |D.singlePrimeBesselTrace i e - D.filling.sourceDim * (e.coeff 1).re| ≤
      D.filling.sourceDim * ((D.b^18)⁻¹/2) := by
  let μ := fun t => D.filling.reducedCharMean (Pi.mulSingle i t)
  have hμ : μ 1 = 1 := by simp [μ,Filling.reducedCharMean,D.filling.reducedChar_at_one]
  have H := centralTest_four_sq he μ hμ
  have hh : 4 * ‖(∑ s, e.coeff s * μ s) - e.coeff 1‖^2 ≤ (D.b^36)⁻¹ :=
    H.trans (by
      convert D.a32_independent_sliceEnergy i using 1
      unfold sliceEnergy
      congr 2
      exact Subsingleton.elim _ _)
  have hprice : (D.b^36)⁻¹ = ((D.b^18)⁻¹)^2 := by ring
  rw [hprice] at hh
  have hN : ‖(∑ s, e.coeff s * μ s) - e.coeff 1‖ ≤ (D.b^18)⁻¹/2 := by
    apply (abs_le_of_sq_le_sq' _ (by positivity)).2
    linarith only [hh]
  have ht := D.trace_of_calibrated_conjugators i e he (fun t _ => μ t)
    (fun _ => Fintype.expect_const _)
  simp only [Fintype.expect_const] at ht
  rw [ht,←mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact (Complex.abs_re_le_norm ((∑ s, e.coeff s * μ s) - e.coeff 1)).trans hN

/-- The regular bad share and the independently bounded discrepancy together pay half
the recovered count price for the actual source dimension. -/
theorem badTrace_half_countPrice (i : Fin 2) :
    D.singlePrimeBesselTrace i (1-D.goodIdempotentAbove i) ≤
      (D.localCountPrice/2)*D.filling.sourceDim := by
  have h := (le_abs_self _).trans (D.centralTrace_discrepancy i
    (D.isCentralProj_goodIdempotentAbove i).one_sub)
  have hb : (D.b^18)⁻¹/2 ≤ D.localCountPrice/4 := by
    unfold localCountPrice
    exact D.le_of_hasLogBound
  have hreg := D.regularBadShare_countPrice i
  have hsum := mul_le_mul_of_nonneg_left (add_le_add hreg hb)
    (Nat.cast_nonneg (α:=ℝ) D.filling.sourceDim)
  linarith only [h,hsum]
end New.Data
