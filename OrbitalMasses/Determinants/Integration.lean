import OrbitalMasses.Determinants.Weighted
import OrbitalMasses.OrbitalGeometry.AllCellZeta
import OrbitalMasses.OrbitalGeometry.WeightedCompactRemainder

noncomputable section
open scoped Classical BigOperators InnerProductSpace
set_option maxHeartbeats 4000000
namespace TrackA35
theorem norm_young {V : Type*} [NormedAddCommGroup V] (x y : V) :
    ‖x‖^2 ≤ 1001*‖y‖^2 + (1001/1000:ℝ)*‖x-y‖^2 := by
  have h : ‖x‖ ≤ ‖y‖+‖x-y‖ := by simpa only [norm_sub_rev y x] using norm_le_norm_add_norm_sub y x
  nlinarith only [pow_le_pow_left₀ (norm_nonneg x) h 2, sq_nonneg (1000*‖y‖-‖x-y‖)]
theorem sum_weighted_add {I J : Type*} [Fintype I] [Fintype J]
    (w : I → J → ℝ) (x y : J → ℝ) (c d : ℝ) :
    (∑ i, ∑ j, w i j*(c*x j+d*y j)) =
      c*(∑ i, ∑ j, w i j*x j) + d*(∑ i, ∑ j, w i j*y j) := by
  simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib, mul_left_comm]

end TrackA35

namespace New.Data
open Matrix Finset Fintype Filling Real
attribute [local instance low] Fintype.ofFinite
variable {P : Parameters} (D : Data P)

/-- The weights in the two writers' constructions agree on the actual vectors,
including the zero-vector subtraction and the factor of the residue prime. -/
theorem a35_cost_eq_shallow (w : D.filling.chosenPlaces 0) (l : Fin D.shape.n) :
    D.rootDirectionCost w l = (D.levelPrime 0 : ℝ) *
      ∑ s, D.filling.a32ActualShallowWeight w l s * D.residueWeight s := by
  let S := D.filling
  have hc (o : Bool) (s : S.ResidueGL) :
      ((univ.filter (fun v : Fin l.castSucc → ResField w.val ↦
        v ≠ 0 ∧ S.a32MinorDirectionFixed w l o s v)).card : ℝ) =
        (S.levelPrime 0 : ℝ)^(S.a32MinorDirectionRank w l o s)-1 := by
    have h := S.a32_card_minor_direction w l o s
    have hp : 1 ≤ S.levelPrime 0 ^ S.a32MinorDirectionRank w l o s :=
      Nat.one_le_pow _ _ (S.levelPrime_prime_and_ne 0).1.pos
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype] at h
    exact_mod_cast (Nat.cast_sub (R := ℝ) hp ▸ congrArg (Nat.cast : ℕ → ℝ) h)
  have h0 (s : S.ResidueGL) := hc false s
  have h1 (s : S.ResidueGL) := hc true s
  unfold rootDirectionCost TrackA32.fixedDirections
  dsimp only
  simp only [Units.smul_def, Matrix.smul_eq_mulVec]
  trans Real.sqrt ((card (ResField w.val) : ℝ)^card D.shape.BesselIndex) *
      ((∑ s, ((univ.filter (fun v ↦ v ≠ 0 ∧ S.a32MinorDirectionFixed w l false s v)).card : ℝ)*D.residueWeight s) +
       (∑ s, ((univ.filter (fun v ↦ v ≠ 0 ∧ S.a32MinorDirectionFixed w l true s v)).card : ℝ)*D.residueWeight s))/2
  · congr 3 <;> apply Finset.sum_congr rfl <;> intro s _ <;> congr 2 <;>
      apply congrArg Finset.card <;> ext v <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and] <;> rfl
  simp_rw [h0,h1]
  have hp : (S.levelPrime 0 : ℝ) ≠ 0 := by exact_mod_cast (S.levelPrime_prime_and_ne 0).1.ne_zero
  rw [← Nat.card_eq_fintype_card,S.card_resField_eq_levelPrime,← sum_add_distrib,mul_sum,sum_div,mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  change √((S.levelPrime 0 : ℝ)^D.shape.r) * _ / 2 = (S.levelPrime 0:ℝ)*(_*_)
  unfold a32ActualShallowWeight
  dsimp only [S] at hp ⊢
  field_simp [hp]
  ring

end New.Data

namespace New.Filling
open Matrix Finset Fintype Real NumberField InnerProductSpace
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)
variable [S.IsAdmissible] [HasPrimitiveRoot5040 E]

theorem a35_site_compact (w : S.chosenPlaces 0) :
    (∑ l : Fin 𝔰.n, ∑ s : S.ResidueGL, S.a32ActualShallowWeight w l s *
      hilbertSchmidtNorm (S.besselTranslate s)^2) ≤ 𝔰.n*(S.mainSecondMoment/S.b^22) := by
  have hq : (1 : ℝ) ≤ S.levelPrime 0 := by exact_mod_cast (S.levelPrime_prime_and_ne 0).1.one_le
  have hq0 : (0 : ℝ) < S.levelPrime 0 := by linarith
  calc _ ≤ ∑ _l : Fin 𝔰.n, S.mainSecondMoment/S.b^22 := by
         apply sum_le_sum
         intro l _
         let C := (S.levelPrime 0 : ℝ)^l.val*√((S.levelPrime 0 : ℝ)^𝔰.r)/(S.levelPrime 0)
         have upper (s : S.ResidueGL) : S.a32ActualShallowWeight w l s ≤ C := by
           have h (o : Bool) := pow_le_pow_right₀ hq (S.a32_minor_direction_rank_le w l o s)
           unfold a32ActualShallowWeight
           dsimp only [C]
           rw [mul_div_assoc,mul_comm ((S.levelPrime 0:ℝ)^l.val)]
           exact mul_le_mul_of_nonneg_left (by linarith [h false,h true]) (by positivity)
         calc _ ≤ ∑ s, C*hilbertSchmidtNorm (S.besselTranslate s)^2 :=
                sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_right (upper s) (sq_nonneg _)
              _ ≤ C*S.identitySecondMoment := by
                rw [← mul_sum]
                exact mul_le_mul_of_nonneg_left (S.a32_compact_restricted_sum_le univ) (by dsimp [C]; positivity)
              _ ≤ _ := a32_compact_shallow_price (Nat.le_of_lt_succ l.isLt) 0
       _ = _ := by simp
end New.Filling

namespace New.Data
open Matrix Finset Fintype Filling Real InnerProductSpace
attribute [local instance low] Fintype.ofFinite
variable {P : Parameters} (D : Data P)

/-- The cut counts all first-prime places, while the determinant test uses a
single place. Choose that place before paying its compact model. -/
theorem a35_site_histogram_of_cut
    (hlink : D.filling.a32CanonicalLinkMoment Set.univ ≤ ENNReal.ofReal
      (D.filling.allcellFourthLinkCap ((499/100:ℝ)*D.f) *
        D.filling.mainSecondMoment*D.filling.unipotentCovolume^2)) :
    ∃ w : D.filling.chosenPlaces 0, (∑ l, D.rootDirectionCost w l) ≤ (D.levelPrime 0:ℝ)*
      (((4999997999/1000000000:ℝ)/D.b^4)*D.filling.mainSecondMoment) := by
  let S := D.filling
  let T := D.scaledPoincare
  let Y (s : S.ResidueGL) := T.adjoint ∘ₗ D.levelRepresentation s ∘ₗ T
  let cost (w : S.chosenPlaces 0) := ∑ l : Fin D.shape.n, ∑ s : S.ResidueGL,
    S.a32ActualShallowWeight w l s * hilbertSchmidtNorm (Y s - S.besselTranslate s)^2
  let a : ℝ := 499/100
  have hf : (1:ℝ) ≤ D.f := by exact_mod_cast (NeZero.one_le : 1 ≤ D.f)
  have ha : 1 ≤ a*D.f := by dsimp only [a]; linarith
  have hm := (S.allcell_fourth_simple_price (a:=1) le_rfl (by norm_num)).1
  have hm' := hm.trans (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt ha) (sq_nonneg _))
  have total : (∑ w : S.chosenPlaces 0, cost w) ≤ (a*D.f)/D.b^4*S.mainSecondMoment := by
    have hr := S.full_remaining_fourth_of_allcell_link Set.univ (zero_le_one.trans ha) hm' hlink
    rw [← D.a32_scaledPoincare_canonical_remainder_eq] at hr
    apply le_trans (le_of_eq ?_) hr
    dsimp only [cost,Y,T,S]
    simp_rw [Finset.sum_mul]
    conv_lhs => rw [sum_comm]
    conv_rhs => rw [sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    rw [sum_comm]
  have hsite : ∃ w : S.chosenPlaces 0, cost w ≤ a/D.b^4*S.mainSecondMoment := by
    by_contra! bad
    have hcard : card (S.chosenPlaces 0) = D.f := S.card_chosenPlaces 0
    let _ : Nonempty (S.chosenPlaces 0) := Fintype.card_pos_iff.mp (hcard.trans_gt (NeZero.pos _))
    have hs := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty : (univ : Finset (S.chosenPlaces 0)).Nonempty)
      (fun w _ ↦ bad w)
    simp only [sum_const,card_univ,hcard,nsmul_eq_mul] at hs
    linarith only [hs,total,show (a*D.f)/D.b^4*S.mainSecondMoment =
      D.f*(a/D.b^4*S.mainSecondMoment) by ring]
  obtain ⟨w,hw⟩ := hsite
  refine ⟨w,?_⟩
  simp_rw [D.a35_cost_eq_shallow]
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hpt (s : S.ResidueGL) : D.residueWeight s ≤ 1001*hilbertSchmidtNorm (S.besselTranslate s)^2 +
      (1001/1000:ℝ)*hilbertSchmidtNorm (Y s - S.besselTranslate s)^2 := by
    change ‖hilbertSchmidtVector (Y s)‖^2 ≤ 1001*‖hilbertSchmidtVector (S.besselTranslate s)‖^2 +
      (1001/1000:ℝ)*‖hilbertSchmidtVector (Y s-S.besselTranslate s)‖^2
    rw [map_sub]
    exact TrackA35.norm_young _ _
  have hcomp := S.a35_site_compact w
  have hs : (∑ l : Fin D.shape.n, ∑ s : S.ResidueGL, S.a32ActualShallowWeight w l s*D.residueWeight s) ≤
      1001*(D.shape.n*(S.mainSecondMoment/S.b^22))+(1001/1000:ℝ)*(a/D.b^4*S.mainSecondMoment) := by
    refine le_trans (sum_le_sum fun l _ ↦ sum_le_sum fun s _ ↦
      mul_le_mul_of_nonneg_left (hpt s) (S.a32ActualShallowWeight_nonneg w l s)) ?_
    have hc := add_le_add (mul_le_mul_of_nonneg_left hcomp (by norm_num : (0:ℝ) ≤ 1001))
      (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 1001/1000))
    rw [TrackA35.sum_weighted_add]
    exact hc
  refine hs.trans ?_
  have hcost : 1001*(D.shape.n:ℝ)/D.b^22 + (1001/1000:ℝ)*(499/100)/D.b^4 ≤
      (4999997999/1000000000:ℝ)/D.b^4 := by
    have hsmall : 1001000*(D.shape.n:ℝ) ≤ D.b^18 := D.le_of_hasLogBound
    have hdiv : 1001*(D.shape.n:ℝ)/D.b^18 ≤ (1/1000:ℝ) :=
      (div_le_iff₀ (pow_pos (show 0 < D.b from D.filling.b_pos) 18)).2 (by linarith only [hsmall])
    calc _ = (1001*(D.shape.n:ℝ)/D.b^18+(1001/1000:ℝ)*(499/100))/D.b^4 := by ring
         _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [hdiv]) (by positivity)
  change 1001*(D.shape.n*(S.mainSecondMoment/D.b^22))+(1001/1000:ℝ)*((499/100:ℝ)/D.b^4*S.mainSecondMoment) ≤ _
  convert mul_le_mul_of_nonneg_right hcost (mainSecondMoment_nonneg (S:=S)) using 1
  ring

/-- The actual complete fourth-order raw supply, keeping the independent
witnessed mass and the only remaining unspecified weighted cut cost visible. -/
theorem a35_raw_fourth_of_cut
    (hwitness : (∑ s : D.filling.ResidueGL with D.filling.JointMinorWitness s, D.residueWeight s) ≤
      (1+(20000001/10000000:ℝ)/D.b^6+4/D.b^15)*D.filling.mainSecondMoment)
    (hlink : D.filling.a32CanonicalLinkMoment Set.univ ≤ ENNReal.ofReal
      (D.filling.allcellFourthLinkCap ((499/100:ℝ)*D.f) *
        D.filling.mainSecondMoment*D.filling.unipotentCovolume^2)) :
    D.RawSupply (5/D.b^4) := by
  obtain ⟨w,hw⟩ := D.a35_site_histogram_of_cut hlink
  exact D.rawFourth_of_split_histogram w hwitness hw

end New.Data
