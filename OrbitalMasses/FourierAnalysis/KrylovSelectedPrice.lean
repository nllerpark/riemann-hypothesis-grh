-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.FourierAnalysis.KrylovCompactQuotient
import OrbitalMasses.Determinants.PhysicalDual

noncomputable section
namespace New.Filling
open NumberField Matrix Finset Module
open TrackA42.MatrixFourier A32.AnalyticConjugacyTransfer A32.StructuralFinite
open scoped Classical ENNReal
attribute [local instance low] Fintype.ofFinite
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)


def a42SiteVectorFixer (i : Fin 2) (w : S.chosenPlaces i) (d : S.FrameVector w) :
    Subgroup (GL 𝔰.BesselIndex (ResField w.val)) :=
  (MulAction.stabilizer (GL 𝔰.BesselIndex (ResField w.val)) (inclMatrix _ 𝔰.besselFrame *ᵥ d.2.val)).comap
    (S.idOrInvAdjoint d.1).toMonoidHom


theorem a42OrbitalUnitFloor (i : Fin 2) (w : S.chosenPlaces i) :
    1 ≤ countingEnergy (conjugacyAverage ⊤ (fun s ↦ S.reducedChar (Pi.mulSingle i (Pi.mulSingle w s)))) := by
  rw [← fullAverage_eq_top,←S.a32_siteMean_fullAverage,S.a32_siteEnergy_eq_one_add]
  exact le_add_of_nonneg_right (S.siteOffEnergy_nonneg i w)

theorem a42SelectedPriceScalar [S.IsAdmissible] (i : Fin 2) :
    (4*S.b^(6*𝔰.k))*(28*(S.levelPrime i : ℝ)^(-(9:ℝ)*𝔰.k/10)) ≤ 1 := by
  have hnew := (S.finite_hook_price_twenty i (d:=0) (Nat.zero_le _)).2
  have hb : 0 < S.b := by linarith [S.thousand_le_b]
  have hk : 0 < 𝔰.k := by have hh := S.thousand_mul_le_k; omega
  have hs : (112:ℝ) ≤ S.b^(3*𝔰.k) := (by linarith [S.thousand_le_b] : (112:ℝ) ≤ S.b).trans
    (le_self_pow₀ S.one_le_b (by omega))
  calc _ ≤ (4*S.b^(6*𝔰.k))*(28/S.b^(9*𝔰.k)) := mul_le_mul_of_nonneg_left hnew (by positivity)
       _ ≤ 1 := by
         rw [show 9*𝔰.k = 6*𝔰.k + 3*𝔰.k by omega,pow_add,←mul_div_assoc,
           div_le_iff₀ (mul_pos (pow_pos hb _) (pow_pos hb _)),one_mul]
         nlinarith only [mul_le_mul_of_nonneg_left hs (pow_nonneg hb.le (6*𝔰.k))]

private theorem actual_card (i : Fin 2) (w : S.chosenPlaces i) (d : S.FrameVector w) :
    (Fintype.card (MulAction.orbit (GL 𝔰.BesselIndex (ResField w.val)) (inclMatrix _ 𝔰.besselFrame *ᵥ d.2.val)) : ℝ) =
      ((S.levelPrime i^𝔰.r-1:ℕ):ℝ) := by
  have h_inj : Function.Injective (inclMatrix (ResField w.val) 𝔰.besselFrame).mulVecLin :=
    inclMatrix_mulVecLin_injective ⟨𝔰.besselFrame,besselFrame_injective⟩ _
  have hne : inclMatrix (ResField w.val) 𝔰.besselFrame *ᵥ d.2.val ≠ 0 := by simpa using h_inj.ne d.2.prop
  have hc := New.index_stabilizer_GL_vector hne
  rw [MulAction.index_stabilizer,←Nat.card_coe_set_eq,Nat.card_eq_fintype_card,
    S.card_resField_eq_levelPrime] at hc
  exact_mod_cast hc

end New.Filling

namespace New.Filling
open NumberField Matrix Finset Module
open TrackA42.MatrixFourier A32.AnalyticConjugacyTransfer A32.StructuralFinite
open scoped Classical ENNReal
attribute [local instance low] Fintype.ofFinite
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

private theorem pay_finite [S.IsAdmissible] (i : Fin 2) (w : S.chosenPlaces i) (d : S.FrameVector w) :
    let K := ResField w.val
    let G := GL 𝔰.BesselIndex K
    let a := inclMatrix K 𝔰.besselFrame *ᵥ d.2.val
    let f := fun s : G ↦ S.reducedChar (Pi.mulSingle i (Pi.mulSingle w s))
    let SH := countingEnergy (conjugacyAverage (S.a42SiteVectorFixer i w d) f)
    SH ≤ (Fintype.card (MulAction.orbit G a):ℝ) * (28*(S.levelPrime i:ℝ)^(-(9:ℝ)*𝔰.k/10)) →
    4*S.b^(6*𝔰.k)*SH ≤ ((S.levelPrime i^𝔰.r-1:ℕ):ℝ) * countingEnergy (conjugacyAverage ⊤ f) := by
  intro K G a f SH hprice
  let I : ℝ := (S.levelPrime i^𝔰.r-1:ℕ)
  let κ := 28*(S.levelPrime i:ℝ)^(-(9:ℝ)*𝔰.k/10)
  let B := 4*S.b^(6*𝔰.k)
  have hb : 0 ≤ B := by dsimp only [B]; positivity [S.one_le_b]
  have hi : 0 ≤ I := by dsimp only [I]; positivity
  have hgain : B*κ ≤ 1 := S.a42SelectedPriceScalar i
  have hf := S.a42OrbitalUnitFloor i w
  have hbound : SH ≤ I*κ := by dsimp only [I]; rw [←S.actual_card i w d]; exact hprice
  change B*SH ≤ I*_
  calc B*SH ≤ B*(I*κ) := mul_le_mul_of_nonneg_left hbound hb
       _ = I*(B*κ) := by ring
       _ ≤ I*1 := mul_le_mul_of_nonneg_left hgain hi
       _ ≤ _ := mul_le_mul_of_nonneg_left hf hi

/-- The Haar-volume clearing used at an actual pair works also at zero and
infinite masses, since it uses only positivity and multiplication. -/
theorem a42ClearPairVolumes {volZ volK volC I SH SG B : ℝ≥0∞} (hvol : I*volZ=volK)
    (hprice : B*SH ≤ I*SG) :
    (volZ^2*volC*SH)*I*B ≤ volK^2*volC*SG := by
  calc _ = (volZ^2*volC*I)*(B*SH) := by ring
       _ ≤ (volZ^2*volC*I)*(I*SG) := mul_le_mul_right hprice _
       _ = (I*volZ)^2*volC*SG := by ring
       _ = _ := by rw [hvol]

end New.Filling

namespace New.Filling
open NumberField Matrix Finset Module
open A32.AnalyticConjugacyTransfer A32.StructuralFinite
open scoped Classical ENNReal
attribute [local instance low] Fintype.ofFinite
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰) [S.IsAdmissible]

private theorem bridge_energies {G : Type*} [Group G] {H L A B : Subgroup G}
    {i j : Fintype G} {l : Fintype L} {h : Fintype H} {a : Fintype A} {b : Fintype B}
    {f : G → ℂ} (h0 : @countingEnergy G i (@conjugacyAverage G _ H h f) =
        @countingEnergy G i (@conjugacyAverage G _ L l f))
    (ea : A=H) (eb : B=L) :
    @countingEnergy G j (@conjugacyAverage G _ A a f) = @countingEnergy G j (@conjugacyAverage G _ B b f) := by
  subst A; subst B
  cases Subsingleton.elim i j
  cases Subsingleton.elim h a
  cases Subsingleton.elim l b
  exact h0

set_option maxHeartbeats 800000 in
/-- Complete literal vector/covector price. The oriented subgroup is the
image of the source vectorFixer and the orbit uses its ordinary column action. -/
theorem a42OrientedFramePhysicalPrice (i : Fin 2) (w : S.chosenPlaces i) (d : S.FrameVector w) :
    let G := GL 𝔰.BesselIndex (ResField w.val)
    let a := inclMatrix (ResField w.val) 𝔰.besselFrame *ᵥ d.2.val
    let f := fun s : G ↦ S.reducedChar (Pi.mulSingle i (Pi.mulSingle w s))
    countingEnergy (conjugacyAverage (S.a42SiteVectorFixer i w d) f) ≤
      (Fintype.card (MulAction.orbit G a):ℝ) * (28*(S.levelPrime i:ℝ)^(-(9:ℝ)*𝔰.k/10)) := by
  intro G a f
  let H := MulAction.stabilizer G a
  have hp := S.a42DirectFramePhysicalPrice i w d.2.val d.2.prop
  dsimp only at hp
  apply (le_of_eq ?_).trans hp
  have ho := S.a42OrientedSubgroupEnergy i w H d.1
  dsimp only at ho
  apply bridge_energies ho
  · rfl
  · rfl

theorem a42CanonicalFiniteBudget (i : Fin 2) (w : S.chosenPlaces i) (d : S.FrameVector w) :
    let f := fun s : GL 𝔰.BesselIndex (ResField w.val) ↦ S.reducedChar (Pi.mulSingle i (Pi.mulSingle w s))
    4*S.b^(6*𝔰.k)*countingEnergy (conjugacyAverage (S.a42SiteVectorFixer i w d) f) ≤
      ((S.levelPrime i^𝔰.r-1:ℕ):ℝ)*countingEnergy (conjugacyAverage ⊤ f) :=
  S.pay_finite i w d (S.a42OrientedFramePhysicalPrice i w d)

theorem a42CanonicalFiniteBudgetENNReal (i : Fin 2) (w : S.chosenPlaces i) (d : S.FrameVector w) :
    let f := fun s : GL 𝔰.BesselIndex (ResField w.val) ↦ S.reducedChar (Pi.mulSingle i (Pi.mulSingle w s))
    (ENNReal.ofReal (S.b^(6*𝔰.k))*4)*ENNReal.ofReal (countingEnergy (conjugacyAverage
      (S.a42SiteVectorFixer i w d) f)) ≤
      ((S.levelPrime i^𝔰.r-1:ℕ):ℝ≥0∞)*ENNReal.ofReal (countingEnergy (conjugacyAverage ⊤ f)) := by
  intro f
  have h := ENNReal.ofReal_le_ofReal (S.a42CanonicalFiniteBudget i w d)
  have hb : 0 ≤ S.b^(6*𝔰.k) := pow_nonneg (by linarith [S.one_le_b]) _
  rw [ENNReal.ofReal_mul (mul_nonneg (by norm_num) hb),ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),
    ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast] at h
  simpa only [mul_comm (ENNReal.ofReal (S.b^(6*𝔰.k))) 4,ENNReal.ofReal_ofNat] using h

end New.Filling

namespace New.Filling
open NumberField Matrix Finset Module Floors Subgroup IntegralPlace MeasureTheory PlaceData
open A32.AnalyticConjugacyTransfer A32.StructuralFinite
open scoped Classical ENNReal
attribute [local instance low] Fintype.ofFinite
variable {E : Type} [Field E] [CMType E] [WeilData E] {𝔰 : Shape} {S : Filling E 𝔰} [S.IsAdmissible]

set_option maxHeartbeats 2100000 in
/-- Actual physical relative price, including all compact and noncompact
outer variables, at every original selected split pair and either orientation. -/
theorem a42SelectedPairPrices : S.SelectedPairPrices := by
  intro w d T _ _ F hw hpair h
  obtain ⟨hz,hk⟩ := h.a42CanonicalPairMasses w d hw hpair
  rw [hz,hk]
  exact a42ClearPairVolumes (h.canonicalPairFixer_volume w d hw) (S.a42CanonicalFiniteBudgetENNReal 0 w d)

set_option maxHeartbeats 1200000 in
/-- The original A42 compact residual is paid on the actual canonical subgroup
by the finite estimate and exact principal-congruence volume. -/
theorem a42SelectedCompactPrices : S.SelectedCompactPrices := by
  intro w d T _ _ F hw hpair h
  let Z : F.IntermediateGroup := ⟨_,h.canonicalPairFixer_between w d hw⟩
  let K : F.IntermediateGroup := ⟨S.integralGroupAt T,unitaryLevel_le_unitaryLevel_one,le_rfl⟩
  have hp := a42SelectedPairPrices (S:=S) w d hw hpair h
  change F.massIntegral Z.val * _ * _ ≤ F.massIntegral K.val at hp
  rw [h.a42SelectedMassIntegral_eq_compact w hw hpair Z,h.a42SelectedMassIntegral_eq_compact w hw hpair K] at hp
  exact hp

end New.Filling
