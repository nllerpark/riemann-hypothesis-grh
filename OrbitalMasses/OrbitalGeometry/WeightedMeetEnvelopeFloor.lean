-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.FourierAnalysis.WeightedLinkMomentPrice

/-! Quantitative limitation of the established unweighted same-link envelope.
This is a lower bound on its numerical RHS, not a lower bound on the actual
amplitude and not a counterexample to the desired arithmetic estimate. -/
noncomputable section
namespace New.Filling
open NumberField Matrix Module ENNReal Finset
open scoped Classical
variable {E : Type} [Field E] [CMType E]
  {𝔰 : Shape} (S : Filling E 𝔰)

 def a32MeetingPlaceCount (s : S.ResidueGL) : ℕ :=
   (Finset.univ.filter fun p : (Σi : Fin 2,S.chosenPlaces i) × Bool=>S.MeetsAt s p).card

 theorem a32_meetNorm_le_meeting_count (s : S.ResidueGL) :
    (S.meetNorm s:ℝ)≤S.b^(11*S.a32MeetingPlaceCount s) := by
  classical
  unfold meetNorm a32MeetingPlaceCount
  rw [Nat.cast_prod]
  calc
    _ ≤ ∏_p ∈ Finset.univ.filter (fun p : (Σi : Fin 2,S.chosenPlaces i) × Bool=>S.MeetsAt s p),S.b^11 := by
      apply Finset.prod_le_prod₀
      · intro p _;positivity
      · intro p _;exact S.levelPrime_le p.1.1
    _ = _ := by rw [Finset.prod_const,← pow_mul]

 theorem a32_same_link_envelope_floor [S.IsAdmissible] {s : S.ResidueGL}
    (hcount : 22*S.a32MeetingPlaceCount s≤3*Core.numInfPlaces E) :
    S.mainSecondMoment≤S.tailScale^6*S.b^(2260*𝔰.n^4*Core.numInfPlaces E)*
      S.mainSecondMoment/(S.meetNorm s:ℝ)^𝔰.k := by
  have hb := S.b_pos
  have hτ : 1≤S.tailScale := one_le_tailScale
  have hM : 0≤S.mainSecondMoment := mainSecondMoment_nonneg
  have hz : 0<(S.meetNorm s:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt (S.one_le_meetNorm s))
  have hpow : (S.meetNorm s:ℝ)^𝔰.k≤S.tailScale^6 := by
    apply le_of_sq_le_sq _ (by positivity)
    calc
      _ ≤ (S.b^(11*S.a32MeetingPlaceCount s))^(2*𝔰.k) := by
        rw [← pow_mul,Nat.mul_comm 𝔰.k 2]
        exact pow_le_pow_left₀ (by positivity) (S.a32_meetNorm_le_meeting_count s) _
      _ = S.b^((22*S.a32MeetingPlaceCount s)*𝔰.k) := by rw [← pow_mul];congr 1;ring
      _ ≤ S.b^((3*Core.numInfPlaces E)*𝔰.k) :=
        pow_le_pow_right₀ S.one_le_b (Nat.mul_le_mul_right _ hcount)
      _ = (S.tailScale^4)^3 := by rw [tailScale_pow_four,← pow_mul];congr 1;ring
      _ = _ := by ring
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ ≤ S.mainSecondMoment*S.tailScale^6 := mul_le_mul_of_nonneg_left hpow hM
    _ ≤ S.mainSecondMoment*S.tailScale^6*S.b^(2260*𝔰.n^4*Core.numInfPlaces E) :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ S.one_le_b)
    _ = _ := by ring

end New.Filling
