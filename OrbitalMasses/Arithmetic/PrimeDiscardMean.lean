import OrbitalMasses.Arithmetic.PrimeDiscard

noncomputable section
namespace TrackA43.PrimeDiscard
open New Nat Finset Filter MeasureTheory Real NumberTheorySymbols jacobiSym
open ArithmeticFunction DirichletCharacter Complex Moebius ZMod LSeries
open scoped Classical

/-- The one-channel estimate allows the common coefficient to be reset at each T.
Both the finite sharp detector and its quantitative scales are independent of this input. -/
def OrdinaryMean (j : Fin 2) (η : ℝ) : Prop :=
  ∃ C : ℝ, ∀ T > (0 : ℝ), ∀ c : ℕ → ℂ, (∀ n, ‖c n‖ ≤ 1) →
    (∑ v ∈ Ioc 0 ⌊T^2⌋₊, J j (fun n ↦ c n * J(-v | ordCompl[2] n)) T) ≤ C*T^(2+η)

/-- The three channel multipliers may vary with T; they must be common to the
whole prime family for that T. The coefficient mean is used independently in each channel. -/
theorem primitive_of_ordinary_mean {σ H η : ℝ} (mean : ∀ j, OrdinaryMean j η) (hforce : SharpForcing σ H η) :
    PrimitiveCount σ H η := by
  intro M _ ψ hψ
  obtain ⟨j,hforce⟩ := hforce ψ hψ
  obtain ⟨C,hC⟩ := mean j
  refine ⟨3*C,?_⟩
  filter_upwards [hforce,eventually_gt_atTop (0:ℝ)] with T hw hT
  obtain ⟨α,hα,hbig⟩ := hw
  let W := Ioc 0 ⌊T^2⌋₊
  let Z := W.filter fun d ↦ d%8=7 ∧ M.Coprime d ∧ (M:ℝ)*d ≤ T^2 ∧ IsPrimeWithTwistZero ψ σ H d
  let F := fun (i : Fin 3) (v : ℕ) ↦ J j (fun n : ℕ ↦ (α i n*ψ n) * J(-v | ordCompl[2] n)) T
  have hnon (i : Fin 3) (v : ℕ) : 0 ≤ F i v := setIntegral_nonneg measurableSet_Ioi
    fun u hu ↦ div_nonneg (norm_nonneg _) ((inv_pos.mpr hT).trans hu).le
  have hmean (i : Fin 3) : ∑ v ∈ W, F i v ≤ C*T^(2+η) :=
    hC T hT _ fun n ↦ by rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (ψ.norm_le_one _)).trans (hα i n)
  have hlarge (d : ℕ) (hd : d ∈ Z) : T^(2*η) ≤ ∑ i, F i d := by
    obtain ⟨_,h8,hm,hcond,hz⟩ := mem_filter.mp hd
    let : Fact d.Prime := hz.prime
    have hh := hbig ⟨d,hz.prime.out⟩ h8 hm hcond hz
    apply hh.le.trans_eq
    apply sum_congr rfl
    intro i _
    have hc (n : ℕ+) : α i n * (quadTwist ψ d) n =
        (α i n * ψ n) * J(-d | ordCompl[2] (n:ℕ)) := by
      have hk : quadTwist ψ d n = ψ n * J(-d | ordCompl[2] (n:ℕ)) := by
        simpa [legendreSym_eq_jacobiSym_ordCompl h8 n.ne_zero] using quadTwist_apply ψ d (n:ℕ)
      rw [hk,mul_assoc]
    simp only [F,J,thetaSeries,gaussianTheta,hc]
  apply le_of_mul_le_mul_right _ (rpow_pos_of_pos hT (2*η))
  change (#Z:ℝ)*T^(2*η) ≤ (3*C*T^(2-η))*T^(2*η)
  calc _ ≤ ∑ d ∈ Z, ∑ i, F i d := by simpa using card_nsmul_le_sum Z _ _ hlarge
    _ = ∑ i, ∑ d ∈ Z, F i d := sum_comm
    _ ≤ ∑ i : Fin 3, C*T^(2+η) := by
      apply sum_le_sum
      intro i _
      exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun v _ _ ↦ hnon i v)).trans (hmean i)
    _ = _ := by
      simp only [sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
      rw [mul_assoc (3*C),←rpow_add hT];ring_nf

theorem quarter_of_ordinary_mean
    (mean : ∀ (j : Fin 2) {η : ℝ}, 0<η → OrdinaryMean j η)
    (raw : TrackA35.Cumulative.Rebuilt.TrackA35.Rank.QuarterSupply)
    (h : ∀ σ H : ℝ, 1/2 < σ → σ < 1 → 0 ≤ H →
      ∃ η : ℝ, 0<η ∧ η<1 ∧ SharpForcing σ H η) : DirichletLNonvanishingRightOfHalf := by
  apply TrackA35.Cumulative.Rebuilt.TrackA35.Rank.separating raw
  intro q _ hq β ρ hβ hρ _
  obtain ⟨σ,hlo,hup⟩ := exists_between (lt_min hβ (by norm_num : (1/2:ℝ)<1))
  obtain ⟨η,hη,hη',hf⟩ := h σ |ρ.im| hlo (lt_min_iff.mp hup).2 (abs_nonneg _)
  exact portfolio (by linarith) hη hη' (primitive_of_ordinary_mean (fun j ↦ mean j hη) hf) hq
    (lt_min_iff.mp hup).1.le hρ le_rfl

end TrackA43.PrimeDiscard
