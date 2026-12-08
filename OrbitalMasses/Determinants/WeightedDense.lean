-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.OrbitalGeometry.WeightedLink

noncomputable section
namespace New.Filling
open Matrix Module NumberField Finset
open scoped Classical
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

/-- Each distinct oriented meeting place is counted with its original prime. -/
theorem meetNorm_lower_count (s : S.ResidueGL) :
    S.b^(10*S.a32MeetingPlaceCount s) ≤ (S.meetNorm s : ℝ) := by
  classical
  unfold meetNorm a32MeetingPlaceCount
  rw [Nat.cast_prod,pow_mul,← prod_const]
  exact prod_le_prod₀ (fun _ _ ↦ by positivity) (fun p _ ↦ S.le_levelPrime p.1.1)

variable [HasPrimitiveRoot5040 E] [S.IsAdmissible]

/-- The complete canonical same-link moment on the high-meeting sector, in
units of the actual main moment and squared unipotent covolume. The parameter
t sets the requested power of b. -/
theorem canonical_dense_meeting_price (t : ℕ) :
    S.a32CanonicalLinkMoment {s | (12+3*Core.numInfPlaces E)*𝔰.k +
      4520*𝔰.n^4*Core.numInfPlaces E+2*t ≤ 20*S.a32MeetingPlaceCount s*𝔰.k} ≤
      ENNReal.ofReal (S.unipotentCovolume^2*S.mainSecondMoment/S.b^t) := by
  let f := Core.numInfPlaces E
  let e := 2260*𝔰.n^4*f
  let C := S.tailScale^6*S.b^e
  have hb := S.b_pos
  have hτ : 0 < S.tailScale := zero_lt_one.trans_le S.one_le_tailScale
  have hC : 0 < C := by dsimp [C]; positivity
  have hC2 : C^2 = S.b^(3*(𝔰.k*f)+2*e) := by
    dsimp only [C]
    rw [mul_pow,show (S.tailScale^6)^2 = (S.tailScale^4)^3 by ring,tailScale_pow_four,
      ←pow_mul, ←pow_mul,←pow_add]
    congr 1
    dsimp only [f]
    ring
  refine (S.weighted_link_meet_price _ (J:=1/(C*S.b^t)) (by positivity) ?_).trans_eq ?_
  · intro s hs _
    have hex : 2*(6*𝔰.k) + (3*(𝔰.k*f)+2*e) + 2*t ≤ (10*S.a32MeetingPlaceCount s*𝔰.k)*2 := by
      change (12+3*f)*𝔰.k+4520*𝔰.n^4*f+2*t ≤ 20*S.a32MeetingPlaceCount s*𝔰.k at hs
      dsimp only [e]
      nlinarith only [hs]
    have hh : S.b^(6*𝔰.k)*(C*S.b^t) ≤ (S.meetNorm s : ℝ)^𝔰.k := by
      apply le_of_sq_le_sq _ (by positivity)
      calc _ = S.b^(2*(6*𝔰.k) + (3*(𝔰.k*f)+2*e) + 2*t) := by
             rw [mul_pow,mul_pow,hC2]
             simp only [←pow_mul,←pow_add]
             congr 1
             ring
           _ ≤ S.b^((10*S.a32MeetingPlaceCount s*𝔰.k)*2) := pow_le_pow_right₀ S.one_le_b hex
           _ ≤ _ := by
             rw [pow_mul, pow_mul]
             gcongr
             exact S.meetNorm_lower_count s
    refine (S.a32_actual_shallow_total_le s).trans ?_
    rw [one_div_mul_eq_div]
    exact (le_div_iff₀ (by positivity)).mpr hh
  · congr 1
    change _*(1/(C*S.b^t)*S.tailScale^6*S.b^e*_) = _
    rw [show 1/(C*S.b^t)*S.tailScale^6*S.b^e = (1/S.b^t) by
      dsimp only [C]
      field_simp]
    ring


end New.Filling
