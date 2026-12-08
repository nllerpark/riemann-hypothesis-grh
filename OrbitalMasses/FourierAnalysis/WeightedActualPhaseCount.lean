-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Determinants.WeightedCofactorResidual
import OrbitalMasses.FourierAnalysis.WeightedPhasePacking

/-! Uniform actual arithmetic count of norm-one canonical residual phases.
It is not a count of the remaining lifts or of all frames. -/
noncomputable section
open scoped Classical
namespace New.Filling
open Matrix NumberField Finset Complex ENNReal
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

 theorem a32_cofactor_residual_ne_zero {γ : S.G E} (hd : S.termDisc γ ≠ 0) :
    S.a32CofactorResidual γ ≠ 0 := by
  intro hz
  have h := S.a32_cofactor_residual_norm_identity γ
  simp [hz] at h
  exact hd h.symm

 theorem a32_integral_cofactor_phase [S.IsAdmissible]
    {c c' c'' : S.Classes} {s s' : S.ResidueGL} {γ γ' : S.G E}
    (hγ : γ ∈ S.termsOver c s c') (hγ' : γ' ∈ S.termsOver c s' c'') {ζ : E}
    (hphase : S.a32CofactorResidual γ'=ζ • S.a32CofactorResidual γ) :
    IsIntegral ℤ (((S.N:E)*S.termDisc γ)*ζ) := by
  have h := a32_integral_pairing_class_lattice (S.a32_N_cofactor_residual_mem hγ)
    (S.a32_N_cofactor_residual_mem hγ')
  rw [hphase] at h
  convert h using 1
  rw [← S.a32_cofactor_residual_norm_identity γ]
  simp [dotProduct,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

 theorem a32_phase_denominator_arch_bound [S.IsAdmissible] {γ : S.G E}
    (hnear : S.IsNear γ) (v : InfinitePlace E) :
    ‖Φ v ((S.N:E)*S.termDisc γ)‖ ≤ S.b^(148*𝔰.n^2+60*𝔰.n) := by
  have hδ := (norm_map_termDisc_le (S:=S) (γ:=γ) v).trans
    (S.a32_near_minor_radius_sq_148 hnear v ⊤)
  rw [map_mul,map_natCast,norm_mul,norm_natCast]
  calc
    _ ≤ (S.b^(60*𝔰.n))*S.b^(148*𝔰.n^2) :=
      mul_le_mul IsAdmissible.N_le hδ (norm_nonneg _) (by positivity [S.b_pos])
    _ = _ := by rw [← pow_add]; congr 1; omega

 def a32ResidualPhases (c : S.Classes) (γ₀ : S.G E) : Set E :=
  {ζ | ζ*star ζ=1 ∧ ∃ (c' : S.Classes) (s : S.ResidueGL) (γ : S.G E),
    γ ∈ S.termsOver c s c' ∧ S.a32CofactorResidual γ=ζ • S.a32CofactorResidual γ₀}

 theorem a32_actual_residual_phase_count [S.IsAdmissible]
    {c c₀ : S.Classes} {s₀ : S.ResidueGL} {γ₀ : S.G E}
    (hγ₀ : γ₀ ∈ S.termsOver c s₀ c₀) (hd : S.termDisc γ₀ ≠ 0) (hnear : S.IsNear γ₀) :
    (S.a32ResidualPhases c γ₀).encard ≤ ENNReal.ofReal
      ((1+2*S.b^(148*𝔰.n^2+60*𝔰.n))^(Core.numInfPlaces E*2)) := by
  have hN : (S.N:E) ≠ 0 := by exact_mod_cast S.N_prime.ne_zero
  apply New.a32_denominator_phase_count (S.a32ResidualPhases c γ₀) (mul_ne_zero hN hd)
  · intro ζ hζ
    obtain ⟨c',s,γ,hγ,hphase⟩ := hζ.2
    exact S.a32_integral_cofactor_phase hγ₀ hγ hphase
  · positivity [S.b_pos]
  · exact S.a32_phase_denominator_arch_bound hnear
  · intro ζ hζ v
    have hn : ‖Φ v ζ‖^2=1 := by
      have h := congrArg (fun x : E => ‖Φ v x‖) hζ.1
      simpa [norm_mul,pow_two] using h
    have hpos := norm_nonneg (Φ v ζ)
    nlinarith

 theorem a32_actual_residual_phase_count_rounded [S.IsAdmissible]
    {c c₀ : S.Classes} {s₀ : S.ResidueGL} {γ₀ : S.G E}
    (hγ₀ : γ₀ ∈ S.termsOver c s₀ c₀) (hd : S.termDisc γ₀ ≠ 0) (hnear : S.IsNear γ₀) :
    (S.a32ResidualPhases c γ₀).encard ≤ ENNReal.ofReal
      (S.b^((296*𝔰.n^2+120*𝔰.n+2)*Core.numInfPlaces E)) := by
  have hb : 0 ≤ S.b := S.b_pos.le
  have hx : 1 ≤ S.b^(148*𝔰.n^2+60*𝔰.n) := one_le_pow₀ S.one_le_b
  have h3 : (3:ℝ) ≤ S.b := le_trans (by norm_num) S.thousand_le_b
  have hbase : 1+2*S.b^(148*𝔰.n^2+60*𝔰.n) ≤ S.b^(148*𝔰.n^2+60*𝔰.n+1) := by
    rw [pow_succ S.b (148*𝔰.n^2+60*𝔰.n)]
    nlinarith [mul_le_mul_of_nonneg_right h3 (pow_nonneg hb (148*𝔰.n^2+60*𝔰.n))]
  refine (S.a32_actual_residual_phase_count hγ₀ hd hnear).trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    _ ≤ (S.b^(148*𝔰.n^2+60*𝔰.n+1))^(Core.numInfPlaces E*2) :=
      pow_le_pow_left₀ (by positivity) hbase _
    _ = _ := by rw [← pow_mul]; congr 1; ring

end New.Filling
