import Lib.Analytic.QuadraticTwist

noncomputable section
namespace TrackA43.Cut
open Complex Real MeasureTheory Set New

def mass (f : ℝ → ℂ) (a : ℝ) : ℝ := ∫ u in Ioi a, ‖f u‖ / u

theorem norm_kernel {s : ℂ} {u : ℝ} (hu : 0 < u) (w : ℂ) :
    ‖(u : ℂ)^(s-2⁻¹-1) • w‖ = u^(s.re-1/2) * (‖w‖ / u) := by
  rw [norm_smul, norm_cpow_eq_rpow_re_of_pos hu]
  simp only [sub_re, one_re, show ((2:ℂ)⁻¹).re = 1/2 by norm_num]
  rw [Real.rpow_sub_one hu.ne']
  ring_nf

theorem split_price {f : ℝ → ℂ} {s : ℂ} {r ε : ℝ}
    (hr : 0 < r) (hr' : r ≤ 1) (he : 0 ≤ ε) (hs : ε ≤ s.re - 1/2)
    (hm : MellinConvergent f (s-2⁻¹))
    (hi : IntegrableOn (fun u : ℝ => ‖f u‖ / u) (Ioi 0)) :
    ‖mellin f (s-2⁻¹)‖ ≤ r^ε * mass f 0 +
      ∫ u in Ioi r, ‖(u : ℂ)^(s-2⁻¹-1) • f u‖ := by
  let k (u : ℝ) := (u : ℂ)^(s-2⁻¹-1) • f u
  have ik : IntegrableOn (fun u => ‖k u‖) (Ioi 0) := hm.norm
  have hlow : ∫ u in Ioc 0 r, ‖k u‖ ≤ r^ε * mass f 0 := by
    rw [mass, ← integral_const_mul]
    apply (setIntegral_mono_on (ik.mono_set Ioc_subset_Ioi_self)
      ((hi.mono_set Ioc_subset_Ioi_self).const_mul _) measurableSet_Ioc ?_).trans
    · exact setIntegral_mono_set (hi.const_mul _) (ae_restrict_of_forall_mem measurableSet_Ioi
        (fun u hu => mul_nonneg (Real.rpow_nonneg hr.le _) (div_nonneg (norm_nonneg _) hu.le)))
        (Filter.Eventually.of_forall Ioc_subset_Ioi_self)
    · intro u hu
      rw [show ‖k u‖ = _ from norm_kernel hu.1 _]
      apply mul_le_mul_of_nonneg_right _ (div_nonneg (norm_nonneg _) hu.1.le)
      exact (Real.rpow_le_rpow_of_exponent_ge hu.1 (hu.2.trans hr') hs).trans
        (Real.rpow_le_rpow hu.1.le hu.2 he)
  have hp := intervalIntegral.integral_Ioi_sub_Ioi ik hr.le
  rw [intervalIntegral.integral_of_le hr.le] at hp
  exact (norm_integral_le_integral_norm _).trans (by
    change (∫ u in Ioi 0, ‖k u‖) ≤ _
    exact (sub_le_iff_le_add.mp (hp.le.trans hlow)))

theorem mass_nonneg (f : ℝ → ℂ) {a : ℝ} (ha : 0 ≤ a) : 0 ≤ mass f a :=
  setIntegral_nonneg measurableSet_Ioi fun _ hu => div_nonneg (norm_nonneg _) (ha.trans hu.le)

theorem character_mass {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {j : Fin 2} {T : ℝ}
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (hj : χ (-1) = (-1)^j.val)
    (hT : 0 < T) (hq : q ≤ T^2) :
    mass (thetaSeries j (fun n : ℕ => χ n)) 0 ≤ 2 * mass (thetaSeries j (fun n : ℕ => χ n)) T⁻¹ := by
  have hp : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  unfold mass
  rw [integral_norm_thetaSeries_div hne hj hχ]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply setIntegral_mono_set
  exacts [integrableOn_norm_thetaSeries_div (fun n => χ.norm_le_one n) (inv_pos.mpr hT),
    ae_restrict_of_forall_mem measurableSet_Ioi (fun u hu => div_nonneg (norm_nonneg _) ((inv_pos.mpr hT).trans hu).le),
    Filter.Eventually.of_forall (Ioi_subset_Ioi (inv_anti₀ (Real.sqrt_pos.mpr hp) (Real.sqrt_le_iff.mpr ⟨hT.le,hq⟩)))]

theorem mass_sub {f g : ℝ → ℂ} (a : ℝ) (ha : 0 ≤ a)
    (hf : IntegrableOn (fun u : ℝ => ‖f u‖ / u) (Ioi a))
    (hg : IntegrableOn (fun u : ℝ => ‖g u‖ / u) (Ioi a))
    (hi : IntegrableOn (fun u : ℝ => ‖f u-g u‖ / u) (Ioi a)) :
    mass (fun u => f u-g u) a ≤ mass f a + mass g a := by
  unfold mass
  rw [← integral_add hf hg]
  exact setIntegral_mono_on hi (hf.add hg) measurableSet_Ioi fun u hu => by
    rw [← add_div]; exact div_le_div_of_nonneg_right (norm_sub_le _ _) (ha.trans hu.le)

theorem integrable_mass {f : ℝ → ℂ} (hf : MellinConvergent f (0:ℂ)) :
    IntegrableOn (fun u : ℝ => ‖f u‖ / u) (Ioi 0) := by
  refine hf.norm.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_)
  have hu' : 0 < u := hu
  simp [cpow_neg_one, abs_of_pos hu', div_eq_inv_mul]

end TrackA43.Cut
