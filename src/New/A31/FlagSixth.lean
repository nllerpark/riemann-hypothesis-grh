import New.A31.FlagSieve
import New.A31.FlagJoint

noncomputable section
namespace New.Data
open Finset Fintype Module Filling Real
open scoped Classical
variable {P : Parameters} (D : Data P)

/-- The exact common error from the sixth-order restricted sieve and the
all-first-prime-sites joint failure test. -/
def jointSixthPrice : ℝ := ((20000001/10000000:ℝ)*(D.b^6)⁻¹)+4*(D.b^15)⁻¹+
    (2*D.shape.n*(3/(D.levelPrime 0:ℝ))^D.f)

theorem raw_second_sixth [Fintype D.chosenGL] :
    D.targetDim * ∑ g : D.chosenGL, hilbertSchmidtNorm (D.scaledPoincare.adjoint ∘ₗ
        D.principalRep (D.spaceY 0) g ∘ₗ D.scaledPoincare)^2 ≤
      card D.chosenGL * ((1+D.jointSixthPrice)*D.filling.sourceDim^2) := by
  let S := D.filling
  let v (w : S.chosenPlaces 0) : S.FrameVector w := ⟨true,1,one_ne_zero⟩
  have hopen := regular_fixer_sixth (S:=S) ∅ v
  rw [secondMoment_eq_sum_secondMoment_singleton] at hopen
  have ho : ∑ s : S.ResidueGL with S.JointMinorWitness s, D.residueWeight s ≤
      (1+((20000001/10000000:ℝ)*(D.b^6)⁻¹)+4*(D.b^15)⁻¹)*S.mainSecondMoment := by
    simp only [residueWeight,D.hasAmplitudeBlocks_scaledPoincare.hilbertSchmidtNorm_sq_eq_secondMoment]
    convert (by simpa [mem_fixer] using hopen :
      (∑ s : S.ResidueGL with S.JointMinorWitness s, secondMoment (S.amplitudeSum .full .univ) {s}) ≤
      (1+((20000001/10000000:ℝ)*(S.b^6)⁻¹)+4*(S.b^15)⁻¹)*S.mainSecondMoment) using 2 <;> congr 3
  have hsum : ∑ s : S.ResidueGL, D.residueWeight s ≤ (1+D.jointSixthPrice)*S.mainSecondMoment := by
    rw [← sum_filter_add_sum_filter_not _ S.JointMinorWitness]
    have rare : (∑ s : S.ResidueGL with ¬S.JointMinorWitness s, D.residueWeight s) ≤
        (2*D.shape.n*(3/(D.levelPrime 0:ℝ))^D.f)*S.mainSecondMoment := by
      convert D.commonMinor_failure_tensor using 2 <;> congr 3
    calc _ ≤ _ := add_le_add ho rare
         _ = _ := by dsimp only [jointSixthPrice]; ring
  have hraw : ∑ g : D.chosenGL, hilbertSchmidtNorm (D.scaledPoincare.adjoint ∘ₗ
        D.principalRep (D.spaceY 0) g ∘ₗ D.scaledPoincare)^2 ≤
      (1+D.jointSixthPrice)*S.mainSecondMoment := by
    refine le_of_eq_of_le (Eq.symm ?_) hsum
    refine Finset.sum_equiv (κ := D.chosenGL) (Equiv.piCurry _).symm (by simp) fun s _ ↦ ?_
    rw [residueWeight,levelRepresentation_apply]; congr 4
  have h_deg := D.filling.besselDegree_pos
  have h_mass := mass_pos D.E D.r
  calc _ ≤ (Nat.card D.chosenGL * D.filling.besselDegree * mass D.E D.r) *
        ((1+D.jointSixthPrice)*D.filling.mainSecondMoment) :=
      mul_le_mul D.targetDim_le_card_mul_besselDegree_mul_mass hraw (by positivity) (by positivity)
       _ = _ := by rw [mainSecondMoment,Shape.r,card_rowIndex,Nat.card_eq_fintype_card]; field


theorem jointSixthPrice_le : D.jointSixthPrice ≤ (2000001/1000000:ℝ)/D.b^6 := by
  have hb : 1000 ≤ D.b := D.le_of_hasLogBound
  have hb1 : 1 ≤ D.b := by linarith
  have hb0 : 0 < D.b := by linarith
  have hp : D.b^10 ≤ (D.levelPrime 0:ℝ) := D.filling.le_levelPrime 0
  have hb10 : 3 ≤ D.b^10 := (show (3:ℝ) ≤ D.b by linarith).trans (le_self_pow₀ hb1 (by decide))
  have hn : (D.shape.n:ℝ) ≤ D.b := D.filling.succ_le_b
  have hf : 1 ≤ D.f := NeZero.one_le
  have hrate : (3/(D.levelPrime 0:ℝ))^D.f ≤ 3/D.b^10 := by
    apply le_trans ?_ (div_le_div_of_nonneg_left (by norm_num) (pow_pos hb0 _) hp)
    simpa using pow_le_pow_of_le_one (by positivity : 0 ≤ 3/(D.levelPrime 0:ℝ))
      ((div_le_one (lt_of_lt_of_le (by norm_num) (hb10.trans hp))).2 (hb10.trans hp)) hf
  have hrare : (2*D.shape.n*(3/(D.levelPrime 0:ℝ))^D.f) ≤ 6/D.b^9 := by
    calc _ ≤ (2*D.b)*(3/D.b^10) := by gcongr
         _ = _ := by field
  have h15 : (D.b^15)⁻¹ ≤ (D.b^9)⁻¹ := inv_anti₀ (by positivity)
    (pow_le_pow_right₀ hb1 (by decide))
  have h3 : (10:ℝ)^9 ≤ D.b^3 :=
    (show (10:ℝ)^9 = (1000:ℝ)^3 by norm_num).le.trans (pow_le_pow_left₀ (by norm_num) hb _)
  have h10 : 10/D.b^9 ≤ (1/100000000:ℝ)/D.b^6 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),show D.b^9=D.b^3*D.b^6 by ring,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith only [h3]
  unfold jointSixthPrice
  simp only [div_eq_mul_inv] at hrare h10 ⊢
  linarith only [hrare,h10,h15, inv_nonneg.mpr (pow_nonneg hb0.le 6)]

theorem rawSupply_jointSixthPrice : D.RawSupply D.jointSixthPrice := by
  classical
  letI := Fintype.ofFinite D.chosenGL
  refine ⟨D.projectedSource_conductorShell.mono ?_,D.raw_second_sixth⟩
  have hb : 1000 ≤ D.b := D.le_of_hasLogBound
  have hb1 : 1 ≤ D.b := by linarith
  have hb0 : 0 < D.b := by linarith
  have hs : √((D.b^8)⁻¹/2) ≤ 1 := by
    apply (Real.sqrt_le_iff).2
    have h := inv_le_one_of_one_le₀ (one_le_pow₀ hb1 (n:=8))
    exact ⟨by norm_num,by linarith⟩
  have h2 : 2 ≤ D.b^2 := (show 2 ≤ D.b by linarith).trans (le_self_pow₀ hb1 (by decide))
  have h9 : 12 ≤ D.b^9 := (show 12 ≤ D.b by linarith).trans (le_self_pow₀ hb1 (by decide))
  have hi : (D.b^8)⁻¹ ≤ (D.b^6)⁻¹/2 := by
    rw [show D.b^8 = D.b^2*D.b^6 by ring]
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right h2 (pow_nonneg hb0.le 6),pow_pos hb0 6]
  have hd : (2+4*√((D.b^8)⁻¹/2))/D.b^15 ≤ (D.b^6)⁻¹/2 := by
    apply (div_le_div_of_nonneg_right (by linarith only [hs] : 2+4*√((D.b^8)⁻¹/2) ≤ 6)
      (by positivity)).trans
    rw [show D.b^15 = D.b^9*D.b^6 by ring]
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right h9 (pow_nonneg hb0.le 6),pow_pos hb0 6]
  unfold jointSixthPrice
  linarith only [hi,hd,show 0 ≤ (D.b^6)⁻¹ by positivity,show 0 ≤ 4*(D.b^15)⁻¹ by positivity,
    show 0 ≤ (2*D.shape.n*(3/(D.levelPrime 0:ℝ))^D.f) by positivity]

theorem rawSupply_sixth : D.RawSupply ((2000001/1000000:ℝ)/D.b^6) := by
  classical
  letI := Fintype.ofFinite D.chosenGL
  have h := D.rawSupply_jointSixthPrice
  exact ⟨h.1.mono D.jointSixthPrice_le,h.2.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (add_le_add_right D.jointSixthPrice_le 1) (sq_nonneg _)) (by positivity))⟩
end New.Data
