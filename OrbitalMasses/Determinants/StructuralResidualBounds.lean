-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Determinants.StructuralResidualSpace

/-! Actual class-lattice separation and radius for scaled cofactor residuals. -/
noncomputable section
open scoped Classical
namespace New.Filling
open Matrix NumberField Finset Complex
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

theorem a32_arch_class_spacing [S.IsAdmissible] {c : S.Classes}
    {x x' : 𝔰.κ → E}
    (hx : ((↑) : E → 𝔸f E) ∘ x ∈ S.classLatticeX₀ c)
    (hx' : ((↑) : E → 𝔸f E) ∘ x' ∈ S.classLatticeX₀ c) (hne : x ≠ x') :
    S.b⁻¹ ≤ ‖a32ArchVector (x-x')‖ := by
  by_contra! hsmall
  let z := x-x'
  let T : ℝ := ‖a32ArchVector z‖
  have hT : 0 ≤ T := norm_nonneg _
  have hTb : T*S.b<1 := (lt_div_iff₀ S.b_pos).mp (by simpa only [one_div] using hsmall)
  have hT1 : T<1 := by nlinarith [S.one_le_b]
  have hT2 : T^2 ≤ T := by nlinarith
  have hzmem : ((↑) : E → 𝔸f E) ∘ z ∈ S.classLatticeX₀ c := by
    convert (S.classLatticeX₀ c).sub_mem hx hx' using 1
    ext i
    simp [z]
  have hint := a32_integral_pairing_class_lattice hzmem hzmem
  have hzero : star z ⬝ᵥ z=0 := eq_zero_of_forall_norm_lt_one hint (fun v => ?_)
  · have v : InfinitePlace E := Classical.ofNonempty
    have hs : ∑ i,‖Φ v (z i)‖^2=0 := by
      have he := a32_map_self_pairing v z
      rw [hzero,map_zero] at he
      exact_mod_cast he.symm
    have hz : z=0 := by
      ext i
      have hi : ‖Φ v (z i)‖^2=0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖Φ v (z j)‖)).mp hs i (by simp)
      apply (Φ v).injective
      simp only [Pi.zero_apply,map_zero]
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (Φ v (z i))])
    exact hne (sub_eq_zero.mp hz)
  · have hv (i : 𝔰.κ) : ‖Φ v (z i)‖ ≤ T :=
      (norm_le_pi_norm (a32ArchVector z v) i).trans (norm_le_pi_norm (a32ArchVector z) v)
    have hsum : ∑ i,‖Φ v (z i)‖^2 ≤ (𝔰.k:ℝ)*T^2 := by
      calc _ ≤ ∑ _i : 𝔰.κ,T^2 := Finset.sum_le_sum fun i _ =>
          pow_le_pow_left₀ (norm_nonneg _) (hv i) 2
        _ = _ := by simp [Shape.k]
    rw [a32_map_self_pairing,norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    calc _ ≤ (𝔰.k:ℝ)*T^2 := hsum
      _ ≤ S.b*T^2 := mul_le_mul_of_nonneg_right S.k_le_b (sq_nonneg _)
      _ ≤ S.b*T := mul_le_mul_of_nonneg_left hT2 S.b_pos.le
      _ < 1 := by simpa [mul_comm] using hTb

theorem a32_scaled_residual_pairing (γ : S.G E) :
    star ((S.N:E) • S.a32CofactorResidual γ) ⬝ᵥ
      ((S.N:E) • S.a32CofactorResidual γ)=(S.N:E)*S.termDisc γ := by
  rw [← S.a32_cofactor_residual_norm_identity γ]
  simp only [star_smul,star_natCast,smul_dotProduct,dotProduct_smul,smul_eq_mul]

theorem a32_scaled_residual_arch_bound [S.IsAdmissible] {γ : S.G E}
    (hnear : S.IsNear γ) :
    ‖a32ArchVector ((S.N:E) • S.a32CofactorResidual γ)‖ ≤ S.b^(74*𝔰.n^2+30*𝔰.n) := by
  have hR : 0 ≤ S.b^(74*𝔰.n^2+30*𝔰.n) := by positivity [S.b_pos]
  apply (pi_norm_le_iff_of_nonneg hR).mpr
  intro v
  apply (pi_norm_le_iff_of_nonneg hR).mpr
  intro i
  let x := (S.N:E) • S.a32CofactorResidual γ
  have he : (∑ j,‖Φ v (x j)‖^2 : ℝ)=‖Φ v ((S.N:E)*S.termDisc γ)‖ := by
    rw [← S.a32_scaled_residual_pairing γ,a32_map_self_pairing]
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have hs : ‖Φ v (x i)‖^2 ≤ S.b^(148*𝔰.n^2+60*𝔰.n) :=
    (Finset.single_le_sum (fun j _ => sq_nonneg ‖Φ v (x j)‖) (Finset.mem_univ i)).trans
      (he.le.trans (S.a32_phase_denominator_arch_bound hnear v))
  have hpow : S.b^(148*𝔰.n^2+60*𝔰.n)=(S.b^(74*𝔰.n^2+30*𝔰.n))^2 := by
    rw [← pow_mul]
    congr 1
    omega
  rw [hpow] at hs
  change ‖Φ v (x i)‖ ≤ _
  nlinarith [norm_nonneg (Φ v (x i))]

end New.Filling
