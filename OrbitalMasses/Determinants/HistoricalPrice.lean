-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Nonvanishing.SparseEndpoints

noncomputable section
open scoped Classical BigOperators
namespace TrackA35.Historical
open New New.Filling Matrix Finset Fintype Real InnerProductSpace Module
attribute [local instance low] Fintype.ofFinite
attribute [local instance 2000] TrackA34.Repriced.New.Data.instIsAdmissibleEFilling

variable {P : Parameters} (D : Data P)

/-- The actual sparse residue cut in units of the main moment and squared covolume. -/
def SparseCut (z : ℝ) : Prop :=
  D.filling.a32CanonicalLinkMoment
    {s | (12+3*D.f)*D.shape.k+4520*D.shape.n^4*D.f+2*7 ≤
      20*D.filling.a32MeetingPlaceCount s*D.shape.k}ᶜ ≤
    ENNReal.ofReal (z*D.filling.mainSecondMoment*D.filling.unipotentCovolume^2)


/-- The full remaining block norm over all sites, with a measured sparse price.
The normalized allowance for the dense sector and the two analytic tails are explicit. -/
theorem full_energy_of_sparse {z : ℝ} (hz : 0≤z) (hsp : SparseCut D z) :
    let S := D.filling
    S.a32WeightedSecondMoment
      (fun s ↦ ∑ l : Fin D.shape.n, ∑ w : S.chosenPlaces 0, S.a32ActualShallowWeight w l s)
      (S.amplitudeSum .full S.remainingTerms) Set.univ ≤
      ((9/8:ℝ)*(z+1/D.b^7+(D.b^(7*D.shape.k))⁻¹)+9*(D.b^(5*D.shape.k+40))⁻¹)*S.mainSecondMoment := by
  let S := D.filling
  have hM := mainSecondMoment_nonneg (S:=S)
  have hb : 0<D.b := S.b_pos
  have h := add_le_add (S.canonical_dense_meeting_price 7) hsp
  rw [S.a35_link_partition] at h
  have hlink : S.a32CanonicalLinkMoment Set.univ ≤ ENNReal.ofReal
      ((z+1/D.b^7)*S.mainSecondMoment*S.unipotentCovolume^2) := by
    refine h.trans_eq ?_
    have hd : 0≤S.unipotentCovolume^2*S.mainSecondMoment/S.b^7 :=
      div_nonneg (mul_nonneg (sq_nonneg _) hM) (pow_nonneg S.b_pos.le _)
    have hr : 0≤z*S.mainSecondMoment*S.unipotentCovolume^2 :=
      mul_nonneg (mul_nonneg hz hM) (sq_nonneg _)
    rw [←ENNReal.ofReal_add hd hr]
    congr 1
    change S.unipotentCovolume^2*S.mainSecondMoment/D.b^7 + z*S.mainSecondMoment*S.unipotentCovolume^2 = _
    ring
  let a := z+1/D.b^7+(D.b^(7*D.shape.k))⁻¹
  let t := (D.b^(5*D.shape.k+40))⁻¹
  have ha : 0≤a := by dsimp [a]; positivity
  have ht : 0≤t := by dsimp [t]; positivity
  have hnorm := S.full_remaining_norm_of_allcell_link Set.univ (z:=z+1/D.b^7) (by positivity) hlink
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hnorm 2
  have hn : 0 ≤ S.a32WeightedSecondMoment
      (fun s ↦ ∑ l : Fin D.shape.n, ∑ w : S.chosenPlaces 0, S.a32ActualShallowWeight w l s)
      (S.amplitudeSum .full S.remainingTerms) Set.univ :=
    sum_nonneg fun c _ ↦ sum_nonneg fun c' _ ↦ sum_nonneg fun s _ ↦
      mul_nonneg (sum_nonneg fun l _ ↦ sum_nonneg fun w _ ↦ S.a32ActualShallowWeight_nonneg w l s)
        (div_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [Real.sq_sqrt hn,mul_pow,Real.sq_sqrt hM] at hsq
  refine hsq.trans (mul_le_mul_of_nonneg_right ?_ hM)
  change (√a+√t)^2 ≤ 9/8*a+9*t
  nlinarith only [Real.sq_sqrt ha,Real.sq_sqrt ht,sq_nonneg (√a-8*√t)]

/-- On a first-prime site of below-average remainder energy, compare the full
Poincaré histogram to the compact Bessel witness and to the complete remainder. -/
theorem site_histogram {r : ℝ}
    (hr : D.filling.a32WeightedSecondMoment
      (fun s ↦ ∑ l : Fin D.shape.n, ∑ w : D.filling.chosenPlaces 0, D.filling.a32ActualShallowWeight w l s)
      (D.filling.amplitudeSum .full D.filling.remainingTerms) Set.univ ≤ D.f*r*D.filling.mainSecondMoment) :
    ∃ w : D.filling.chosenPlaces 0, (∑ l, TrackA35.Sparse.New.Data.rootDirectionCost D w l) ≤
      (D.levelPrime 0:ℝ)*((1001*D.shape.n/D.b^22+(1001/1000:ℝ)*r)*D.filling.mainSecondMoment) := by
  let S := D.filling
  let T := TrackA34.Repriced.New.Data.scaledPoincare D
  let Y (s : S.ResidueGL) := T.adjoint ∘ₗ D.levelRepresentation s ∘ₗ T
  let cost (w : S.chosenPlaces 0) := ∑ l : Fin D.shape.n, ∑ s : S.ResidueGL,
    S.a32ActualShallowWeight w l s * hilbertSchmidtNorm (Y s - S.besselTranslate s)^2
  have total : (∑ w : S.chosenPlaces 0, cost w) ≤ D.f*r*S.mainSecondMoment := by
    rw [←TrackA35.Sparse.New.Data.a32_scaledPoincare_canonical_remainder_eq D] at hr
    apply le_trans (le_of_eq ?_) hr
    dsimp only [cost,Y,T,S]
    simp_rw [Finset.sum_mul]
    conv_lhs => rw [sum_comm]
    conv_rhs => rw [sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    rw [sum_comm]
  have hsite : ∃ w : S.chosenPlaces 0, cost w ≤ r*S.mainSecondMoment := by
    by_contra! bad
    have hc : card (S.chosenPlaces 0) = D.f := S.card_chosenPlaces 0
    let _ : Nonempty (S.chosenPlaces 0) := Fintype.card_pos_iff.mp (hc.trans_gt (NeZero.pos _))
    have hf := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty : (univ : Finset (S.chosenPlaces 0)).Nonempty)
      (fun w _ ↦ bad w)
    simp only [sum_const,card_univ,hc,nsmul_eq_mul] at hf
    linarith only [hf,total,show D.f*r*S.mainSecondMoment = D.f*(r*S.mainSecondMoment) by ring]
  obtain ⟨w,hw⟩ := hsite
  refine ⟨w,?_⟩
  simp_rw [TrackA35.Sparse.New.Data.a35_cost_eq_shallow]
  rw [←mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hpt (s : S.ResidueGL) : TrackA34.Repriced.New.Data.residueWeight D s ≤
      1001*hilbertSchmidtNorm (S.besselTranslate s)^2+
      (1001/1000:ℝ)*hilbertSchmidtNorm (Y s-S.besselTranslate s)^2 := by
    change ‖hilbertSchmidtVector (Y s)‖^2 ≤ 1001*‖hilbertSchmidtVector (S.besselTranslate s)‖^2+
      (1001/1000:ℝ)*‖hilbertSchmidtVector (Y s-S.besselTranslate s)‖^2
    rw [map_sub]
    exact TrackA35.norm_young _ _
  apply le_trans (sum_le_sum fun l _ ↦ sum_le_sum fun s _ ↦
    mul_le_mul_of_nonneg_left (hpt s) (S.a32ActualShallowWeight_nonneg w l s))
  rw [TrackA35.sum_weighted_add]
  change _ ≤ (1001*(D.shape.n:ℝ)/D.b^22+1001/1000*r)*S.mainSecondMoment
  have hc := add_le_add (mul_le_mul_of_nonneg_left (S.a35_site_compact w) (by norm_num : (0:ℝ)≤1001))
    (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ)≤1001/1000))
  apply hc.trans_eq
  change 1001*((D.shape.n:ℝ)*(S.mainSecondMoment/D.b^22))+1001/1000*(r*S.mainSecondMoment) = _
  ring

/-- Insert a measured sparse link energy into the actual two-part raw supply
at any specified price. The three scalar hypotheses retain the source price,
all-site energy, and witnessed/directional charges in their original units. -/
theorem raw_of_sparse_price {e z r : ℝ} (hz : 0≤z)
    (hsource : D.localCountPrice+(2+4*√(D.localCountPrice/2))/D.b^15 ≤ e)
    (hfull : (9/8:ℝ)*(z+1/D.b^7+(D.b^(7*D.shape.k))⁻¹)+9*(D.b^(5*D.shape.k+40))⁻¹ ≤ D.f*r)
    (hbudget : (20000001/10000000:ℝ)/D.b^6+4/D.b^15+
      1001*D.shape.n/D.b^22+(1001/1000:ℝ)*r+2*D.shape.n/(D.levelPrime 0:ℝ)*(1+e) ≤ e)
    (prices : D.filling.OrbitalPrices) (hsp : SparseCut D z) : TrackA34.Repriced.New.Data.RawSupply D e := by
  let _ : Fintype D.chosenGL := Fintype.ofFinite _
  have hM := mainSecondMoment_nonneg (S:=D.filling)
  have henergy := (full_energy_of_sparse D hz hsp).trans (mul_le_mul_of_nonneg_right hfull hM)
  obtain ⟨w,hw⟩ := site_histogram D henergy
  have hR := TrackA35.witnessed_from_orbital D prices
  refine ⟨(TrackA35.Final.Rebuilt.TrackA34.Repriced.New.Data.projectedSource_half_count D).mono hsource,?_⟩
  apply TrackA35.Sparse.New.Data.mixed_of_root_direction_budget D w e
  have hp : 0 < (D.levelPrime 0:ℝ) := by exact_mod_cast (D.filling.levelPrime_prime_and_ne 0).1.pos
  have hbase := add_le_add (mul_le_mul_of_nonneg_left hR hp.le) hw
  apply hbase.trans
  have h := mul_le_mul_of_nonneg_right hbudget hp.le
  have hcancel : 2*(D.shape.n:ℝ)/(D.levelPrime 0:ℝ)*(1+e)*(D.levelPrime 0:ℝ) =
      2*(D.shape.n:ℝ)*(1+e) := by field_simp
  have hcoef :
      (D.levelPrime 0:ℝ)*(1+(20000001/10000000:ℝ)/D.b^6+4/D.b^15) +
      (D.levelPrime 0:ℝ)*(1001*D.shape.n/D.b^22+1001/1000*r) ≤
      ((D.levelPrime 0:ℝ)-2*D.shape.n)*(1+e) := by
    rw [add_mul,hcancel] at h
    linear_combination h
  convert mul_le_mul_of_nonneg_right hcoef hM using 1 <;> ring

/-- The actual all-site sparse price f/(8x^63) suffices for the A29 shared
source/covariance tolerance 1/(4x^63) at the original Poincaré map. -/
theorem raw_of_historical_sparse (prices : D.filling.OrbitalPrices)
    (hsp : SparseCut D (D.f*(D.x^63)⁻¹/8)) :
    TrackA34.Repriced.New.Data.RawSupply D ((D.x^63)⁻¹/4) := by
  let v := (D.x^63)⁻¹
  have hv : 0<v := by dsimp [v]; positivity
  have hf : 1≤(D.f:ℝ) := by exact_mod_cast (NeZero.one_le : 1≤D.f)
  have hfv : v ≤ D.f*v := le_mul_of_one_le_left hv.le hf
  have hb := D.filling.one_le_b
  have hk : 1≤D.shape.k := by have := D.filling.thousand_mul_le_k; omega
  have h7 : 1/D.b^7 ≤ v/1000 := by dsimp [v]; exact D.le_of_hasLogBound
  have he7 (a : ℕ) (ha : 7≤a) : (D.b^a)⁻¹ ≤ 1/D.b^7 := by
    rw [one_div]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hb ha)
  apply raw_of_sparse_price D (z:=D.f*v/8) (r:=v/6) (by positivity) _ _ _ prices hsp
  · have hq : D.localCountPrice/2 ≤ 1 := by
      have h : D.localCountPrice ≤ 1 := by unfold New.Data.localCountPrice; exact D.le_of_hasLogBound
      linarith
    have hs := (Real.sqrt_le_sqrt hq).trans_eq Real.sqrt_one
    have h₁ : (2+4*√(D.localCountPrice/2))/D.b^15 ≤ 6/D.b^15 :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    refine (add_le_add_right h₁ D.localCountPrice).trans ?_
    unfold New.Data.localCountPrice
    exact D.le_of_hasLogBound
  · linarith only [h7,he7 _ (show 7≤7*D.shape.k by omega),he7 _ (show 7≤5*D.shape.k+40 by omega),hfv,hv.le]
  · have hw : (20000001/10000000:ℝ)/D.b^6 + 4/D.b^15 ≤ v/1000 := by
      dsimp [v]; exact D.le_of_hasLogBound
    have hn : (D.shape.n:ℝ) ≤ D.b := D.filling.succ_le_b
    have hc : 1001*(D.shape.n:ℝ)/D.b^22 ≤ v/1000 := by
      calc _ ≤ 1001*D.b/D.b^22 := by gcongr
           _ ≤ _ := by dsimp [v]; exact D.le_of_hasLogBound
    have hp : 0 < (D.levelPrime 0:ℝ) := by exact_mod_cast (D.filling.levelPrime_prime_and_ne 0).1.pos
    have ht : 2*(D.shape.n:ℝ)/(D.levelPrime 0:ℝ)*(1+v/4) ≤ v/1000 := by
      have hx : v≤1 := by dsimp [v]; exact D.le_of_hasLogBound
      have hpB : D.b^10 ≤ (D.levelPrime 0:ℝ) := D.filling.le_levelPrime 0
      have hsmall : 4*D.b/D.b^10 ≤ v/1000 := by dsimp [v]; exact D.le_of_hasLogBound
      calc _ ≤ (2*(D.shape.n:ℝ)/(D.levelPrime 0:ℝ))*2 :=
             mul_le_mul_of_nonneg_left (show 1+v/4≤2 by linarith) (by positivity)
           _ ≤ (2*D.b/D.b^10)*2 := by gcongr
           _ = 4*D.b/D.b^10 := by ring
           _ ≤ _ := hsmall
    linarith only [hw,hc,ht,hv.le]


end TrackA35.Historical
