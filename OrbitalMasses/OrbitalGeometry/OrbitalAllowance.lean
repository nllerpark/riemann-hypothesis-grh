-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Nonvanishing.ArithmeticEndpoints
import OrbitalMasses.OrbitalGeometry.OrbitalPairConsumer

noncomputable section
open New NumberField Matrix Finset Fintype Floors Subgroup IntegralPlace MeasureTheory PlaceData
open scoped ENNReal Classical
set_option maxHeartbeats 3000000
attribute [local instance low] Fintype.ofFinite
namespace TrackA37.Orbital

/-- The amount left after the finite two-prime and rank-dependent compact prices. -/
def room (b : ℝ) : ℝ := 1+b⁻¹^6-(1+b⁻¹^10/2)*(1+(b^36)⁻¹)^2

theorem actual_rank {P : Parameters} (D : Data P) : (2:ℝ)⁻¹^D.shape.ϱ ≤ D.b⁻¹^10 := by
  change (2:ℝ)⁻¹^D.ϱ ≤ D.b⁻¹^10
  have h : Real.exp (10*D.logB) ≤ (2:ℝ)^D.ϱ := D.hasLogLower_iff.1 inferInstance
  have hb : D.b^10 ≤ (2:ℝ)^D.ϱ := by
    change (Real.exp D.logB)^10 ≤ _
    rwa [← Real.exp_nat_mul]
  rw [inv_pow,inv_pow]
  exact inv_anti₀ (by exact pow_pos (Real.exp_pos _) _) hb

theorem uniform_room {b : ℝ} (hb : 1000 ≤ b) :
    (1-1/10^12:ℝ)*b⁻¹^6 ≤ room b := by
  have hb1 : 1 ≤ b := by linarith
  have hp : 0 < b := by linarith
  have ht : 0 ≤ b⁻¹^6 := by positivity
  have h10 : b⁻¹^10 ≤ b⁻¹^6/(10^12:ℝ) := by
    have h4 : (10:ℝ)^12 ≤ b^4 := by
      calc _ = (1000:ℝ)^4 := by norm_num
           _ ≤ _ := pow_le_pow_left₀ (by norm_num) hb _
    rw [show 10 = 6+4 from rfl, pow_add, div_eq_mul_inv]
    gcongr
    rw [inv_pow]
    exact inv_anti₀ (by norm_num) h4
  have h36 : (b^36)⁻¹ ≤ b⁻¹^6/(10^15:ℝ) := by
    have h30 : (10:ℝ)^15 ≤ b^30 := by
      calc _ = (1000:ℝ)^5 := by norm_num
           _ ≤ b^5 := pow_le_pow_left₀ (by norm_num) hb _
           _ ≤ _ := pow_le_pow_right₀ hb1 (by decide)
    rw [show 36 = 6+30 from rfl, pow_add, mul_inv, inv_pow, div_eq_mul_inv]
    gcongr
  have hsmall : (b^36)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hb1)
  have he : 0 ≤ (b^36)⁻¹ := by positivity
  have hs : (1+(b^36)⁻¹)^2 ≤ 1+3*(b^36)⁻¹ := by
    nlinarith [mul_nonneg he (sub_nonneg.mpr hsmall)]
  have ht10 : b⁻¹^10 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hb1)
  have hex := mul_le_mul_of_nonneg_left hs (show 0 ≤ 1+b⁻¹^10/2 by positivity)
  unfold room
  nlinarith [mul_nonneg he (sub_nonneg.mpr ht10)]

variable {E : Type} {𝔰 : Shape} [Field E] [CMType E] [WeilData E] {S : Filling E 𝔰}
  [S.IsAdmissible] {T : Finset (FinPlace E)} [T.StarStable]
  [P : IntegralPlace (LocProd T)]
  {F : PlaceData (Fin (𝔰.k - (6*𝔰.ϱ+13))) (S.latticeMiddle (LocProd T)) (𝔰.ϱ+1+2*𝔰.ϱ+5)}
  [hT : Fact (S.ideleM⁻¹.val ∈ integralOff T)]
  (h : S.IsFillingData T F) (d : ∀ w : S.chosenPlaces 0, S.FrameVector w)

include h d in
theorem absolute_of_room (hr : (2:ℝ)⁻¹^𝔰.ϱ ≤ S.b⁻¹^10)
    (tail : let K := S.integralGroupAt T
      (∫⁻ x in (K : Set _)ᶜ, ‖∫ y in (K : Set _), extendedBesselChar F.levelUnit (y*x*y⁻¹)
        ∂F.groupMeasure‖ₑ^2 ∂F.groupMeasure) ≤ F.groupMeasure K * F.groupMeasure F.congruenceSubgroup *
        .ofReal (room S.b)) :
    let K := S.integralGroupAt T
    F.massIntegral K ≤ F.groupMeasure K * F.groupMeasure F.congruenceSubgroup *
      .ofReal (1+S.b⁻¹^6) := by
  let K := S.integralGroupAt T
  let b := S.b
  have hb := S.thousand_le_b
  have hroom : 0 ≤ room b := by
    have hnon : 0 ≤ (1-1/10^12:ℝ)*b⁻¹^6 := by positivity
    exact hnon.trans (uniform_room hb)
  obtain ⟨_,hbox,_⟩ := h.volume_le_and_boxSet_closePairs_positions_eq
  have hv : F.groupMeasure K ≤ ENNReal.ofReal (1+b⁻¹^10/2) := by
    change F.groupMeasure (unitaryLevel P.integers 1 (S.latticeMiddle (LocProd T)).splitGram : Set _) ≤ _
    rw [←hbox]
    refine h.groupMeasure_boxSet_le.trans (ENNReal.ofReal_le_ofReal ?_)
    change 1+(2:ℝ)⁻¹^(𝔰.ϱ+1) ≤ _
    rw [pow_succ]
    linarith only [hr]
  have he (i : Fin 2) : ∑ t, ‖S.reducedCharMean (Pi.mulSingle i t)‖^2 ≤ 1 + (b^36)⁻¹ :=
    by linarith only [S.a32_independent_primeSlice i]
  have he2 : ∑ t : S.ResidueGL, ‖S.reducedCharMean t‖^2 ≤ (1+(b^36)⁻¹)^2 := by
    rw [S.two_level_energy, Fin.prod_univ_two,pow_two]
    exact mul_le_mul (he 0) (he 1) (by positivity) (by positivity)
  change F.massIntegral K ≤ _
  rw [PlaceData.massIntegral, ←lintegral_add_compl _ (measurableSet_unitaryLevel (g:=1) (T:=S.latticeMiddle (LocProd T)))]
  rw [h.lintegral_compact_full_orbital d]
  have hc : F.groupMeasure K ^ 2 * F.groupMeasure F.congruenceSubgroup *
      ENNReal.ofReal (∑ s : S.ResidueGL, ‖S.reducedCharMean s‖^2) ≤
      F.groupMeasure K * F.groupMeasure F.congruenceSubgroup * ENNReal.ofReal ((1+b⁻¹^10/2)*(1+(b^36)⁻¹)^2) := by
    rw [ENNReal.ofReal_mul (by positivity)]
    calc _ = F.groupMeasure K * F.groupMeasure F.congruenceSubgroup *
        (F.groupMeasure K * ENNReal.ofReal (∑ s : S.ResidueGL, ‖S.reducedCharMean s‖^2)) := by ring
      _ ≤ _ := by gcongr
  refine (add_le_add hc tail).trans_eq ?_
  rw [←mul_add, ←ENNReal.ofReal_add (by positivity) hroom]
  congr 2
  dsimp [room,b]
  ring

end TrackA37.Orbital
