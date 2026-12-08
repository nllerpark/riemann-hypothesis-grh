-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Determinants.SignedPrice
import OrbitalMasses.Determinants.RankBarrier

noncomputable section
namespace TrackA41.Control
open New TrackA40 TrackA38.Region Module Finset Fintype Real
open scoped Classical
open TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data
attribute [local instance 2000] TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.instIsAdmissibleEFilling
attribute [local instance low] Fintype.ofFinite
set_option maxHeartbeats 2000000
variable {P : Parameters} (D : Data P)

/-- Historical A31 control on the same projected map, before ramification. -/
theorem historical_loss : operatingLoss D ≤ (2000001/1000000:ℝ)/D.b^6 := by
  apply max_le (by positivity)
  apply (near_iff D _).mp
  exact D.rawSupply_sixth.1

/-- Retain the unnormalized physical inequality from the A31 proof, before its
last ambient-target dimension relaxation. The witnessed and unwitnessed prices
are the original, historically supplied ones. -/
theorem historical_residues_exact :
    ∑ s : D.filling.ResidueGL, residueWeight D s ≤ (1+D.jointSixthPrice)*D.filling.mainSecondMoment := by
  let S := D.filling
  let v (w : S.chosenPlaces 0) : S.FrameVector w := ⟨true,1,one_ne_zero⟩
  have hopen := New.Filling.regular_fixer_sixth (S:=S) ∅ v
  rw [New.Filling.secondMoment_eq_sum_secondMoment_singleton] at hopen
  have ho : ∑ s : S.ResidueGL with S.JointMinorWitness s, D.residueWeight s ≤
      (1+((20000001/10000000:ℝ)*(D.b^6)⁻¹)+4*(D.b^15)⁻¹)*S.mainSecondMoment := by
    simp only [New.Data.residueWeight,D.hasAmplitudeBlocks_scaledPoincare.hilbertSchmidtNorm_sq_eq_secondMoment]
    convert (by simpa [New.Filling.mem_fixer] using hopen :
      (∑ s : S.ResidueGL with S.JointMinorWitness s, New.Filling.secondMoment (S.amplitudeSum .full .univ) {s}) ≤
      (1+((20000001/10000000:ℝ)*(S.b^6)⁻¹)+4*(S.b^15)⁻¹)*S.mainSecondMoment) using 2
    congr 3
  change ∑ s : S.ResidueGL, D.residueWeight s ≤ _
  rw [← sum_filter_add_sum_filter_not _ S.JointMinorWitness]
  have rare : (∑ s : S.ResidueGL with ¬S.JointMinorWitness s, D.residueWeight s) ≤
      (2*D.shape.n*(3/(D.levelPrime 0:ℝ))^D.f)*S.mainSecondMoment := by
    exact D.commonMinor_failure_tensor
  calc _ ≤ _ := add_le_add ho rare
       _ = _ := by dsimp only [New.Data.jointSixthPrice]; ring

/-- Exact physical signed-phase upper bound under the historical control. -/
theorem historical_interference {z : ℕ} (hz : z ≤ TrackA39.BesselTail.fullMeet D.filling) :
    Signed.window D z (Signed.interference D) ≤ (1+D.jointSixthPrice)*D.filling.mainSecondMoment -
      TrackA38.Arithmetic.witnessed D - (mass D (paidSet D z)-overlap D z) -
      Signed.window D z (Signed.diagonal D) := by
  have H := historical_residues_exact D
  rw [conservation D hz,Signed.surviving_eq] at H
  linarith only [H]

/-- An independent floor on the capacity remaining whenever the actual measured
loss and ramification pass the indicated very small, effective tests. -/
theorem capacity_floor {a ρ v s : ℝ} (hv : 0<v) (hv1 : v≤1/1000)
    (hs : 0 ≤ s) (hs1 : s≤1/1000000) (hsrc : a+ρ≤2*v/1000000) :
    a+ρ<1 ∧ 1+(999001/1000000:ℝ)*v ≤ (1-a-ρ)^2/(1-v+v*s) := by
  have hden : 0<1-v+v*s := by linarith only [hv1,mul_nonneg hv.le hs]
  refine ⟨by linarith only [hsrc,hv1],(le_div_iff₀ hden).mpr ?_⟩
  have hi : 1-v+v*s ≤ 1-(999999/1000000:ℝ)*v := by
    linarith only [mul_le_mul_of_nonneg_left hs1 hv.le]
  have hI := mul_le_mul_of_nonneg_left hi (show 0≤1+(999001/1000000:ℝ)*v by positivity)
  nlinarith only [hI,hsrc,sq_nonneg (a+ρ),sq_nonneg v,hv]

/-- The old suppliers leave at least 0.999 v M of spare mass at the
actual optimizer, uniformly in the physical data. -/
theorem historical_margin :
    operatingLoss D + ramification D < 1 ∧ 1 ≤ capacity D (operatingLoss D) ∧
      (1+D.jointSixthPrice+(999/1000:ℝ)*(D.x^63)⁻¹) ≤ capacity D (operatingLoss D) := by
  let v := (D.x^63)⁻¹
  have hv : 0<v := by dsimp [v]; positivity
  have hv1 : v≤1/1000 := D.le_of_hasLogBound
  have e : (2000001/1000000:ℝ)/D.b^6 ≤ v/1000000 := D.le_of_hasLogBound
  have ha := (historical_loss D).trans e
  have hr : ramification D ≤ v/1000000 := by
    have : Nontrivial D.SourceForm := D.sourceFormCoords.nontrivial
    have hu : (0:ℝ)<finrank ℂ D.SourceForm := by exact_mod_cast finrank_pos (R:=ℂ) (M:=D.SourceForm)
    have hcodim : ramification D ≤ ((D.b:ℝ)^8)⁻¹ := by
      apply (div_le_iff₀ hu).2
      have h₁ := D.le_finrank_ramifiedSourceForms
      have h₂ := mul_le_mul_of_nonneg_right D.f_div_N_sub_one_le hu.le
      linarith
    exact hcodim.trans D.le_of_hasLogBound
  have hs : overshoot D.logX ≤ 1/1000000 := by
    have hL : 10^15 ≤ D.logX := by
      linarith only [D.constantBound_le,D.mul_log_logB_le_logX,(New.Data.le_constantBound (P:=P)).1]
    have h := overshoot_le_previous hL
    apply h.trans
    rw [exp_neg,inv_le_comm₀ (exp_pos _) (by norm_num : (0:ℝ)<1/1000000)]
    norm_num
    exact (show (1000000:ℝ) ≤ gamma*D.logX+1 by dsimp [gamma]; linarith).trans (add_one_le_exp _)
  obtain ⟨hcontract,hcap⟩ := capacity_floor (a:=operatingLoss D) (ρ:=ramification D) hv hv1 (show 0≤overshoot D.logX by unfold overshoot; positivity) hs (by linarith only [ha,hr])
  change 1+_*v≤capacity D (operatingLoss D) at hcap
  have e₁ := D.jointSixthPrice_le.trans e
  refine ⟨hcontract,by linarith only [hcap,hv],?_⟩
  change 1+_+_*v≤_
  linarith only [hcap,e₁]

theorem historical_signed_slack {z : ℕ} (hz : z ≤ TrackA39.BesselTail.fullMeet D.filling) :
    Signed.window D z (Signed.interference D) + (999/1000:ℝ)*(D.x^63)⁻¹*D.filling.mainSecondMoment ≤
      Margin.budget D - TrackA38.Arithmetic.witnessed D - (mass D (paidSet D z)-overlap D z) -
      Signed.window D z (Signed.diagonal D) := by
  have hm := mul_le_mul_of_nonneg_right (historical_margin D).2.2 (Filling.mainSecondMoment_nonneg (S:=D.filling))
  unfold Margin.budget
  linarith only [hm,historical_interference D hz]

end TrackA41.Control
