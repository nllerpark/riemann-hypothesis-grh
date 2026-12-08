import OrbitalMasses.FourierAnalysis.GaussianTail
import OrbitalMasses.Arithmetic.SharpChannels

noncomputable section
open New Complex Real Set MeasureTheory TrackA35
namespace TrackA43.ZeroPrice

private theorem head_mass {j : Fin 2} {c : ℕ → ℂ} {M : ℕ} {T : ℝ}
    (hT : 0<T) (hMT : (M:ℝ) ≤ √T) (hc : ∀ n, ‖c n‖≤1) (high : ∀ n, M<n→c n=0) :
    Cut.mass (thetaSeries j c) 0 ≤ Cut.mass (thetaSeries j c) T⁻¹ + 6 := by
  have hm := (Gaussian.finite_mellin j (s:= (2:ℂ)⁻¹) high (by norm_num)).1
  have hi := Cut.integrable_mass (by simpa using hm)
  have hp := intervalIntegral.integral_Ioi_sub_Ioi hi (inv_pos.2 hT).le
  rw [intervalIntegral.integral_of_le (inv_pos.2 hT).le] at hp
  have hL : 6*(M:ℝ)/√T ≤ 6 := (div_le_iff₀ (sqrt_pos.2 hT)).mpr (by linarith)
  unfold Cut.mass
  linarith only [hp, Gaussian.low_head j hT hc high, hL]

/-- Mellin price of a band supported above X and ending at M, uniformly in the closed strip. -/
theorem finite_band (j : Fin 2) {c : ℕ→ℂ} {X M : ℕ} {T u : ℝ} {s : ℂ}
    (hX : 0<X) (hT : 0<T) (hMT : (M:ℝ)≤√T) (hu : 0<u)
    (hus : u ≤ s.re-1/2) (hs : s.re≤1) (hc : ∀ n, ‖c n‖≤1)
    (low : ∀ n, 1≤n → n≤X → c n=0) (high : ∀ n, M<n→c n=0) :
    ‖gaussianMellin j s * ∑ n ∈ Finset.Icc 1 M, c n/(n:ℂ)^s‖ ≤
      ((√(X:ℝ))⁻¹)^u * (Cut.mass (thetaSeries j c) T⁻¹+6)+6/(X:ℝ) := by
  have hm := Gaussian.finite_mellin j (s:=s) high (by linarith)
  have hm' := (Gaussian.finite_mellin j (s:=(2:ℂ)⁻¹) high (by norm_num)).1
  have hi := Cut.integrable_mass (by simpa using hm')
  have hr : 0<(√(X:ℝ))⁻¹ := by positivity
  have hr1 : (√(X:ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by exact_mod_cast hX))
  rw [← hm.2]
  exact (Cut.split_price hr hr1 hu.le hus hm.1 hi).trans
    (add_le_add (mul_le_mul_of_nonneg_left (head_mass hT hMT hc high) (by positivity))
      (Gaussian.high_mellin j hX hc low ⟨by linarith,hs⟩))

/-- At a zero of a primitive nonprincipal character's L-function, the initial Dirichlet
polynomial costs only the full-character and truncated-head theta masses. -/
theorem partial_at_zero (j : Fin 2) {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    {L : ℕ} {T u : ℝ} {s : ℂ} (hχ : χ.IsPrimitive) (hne : χ≠1)
    (hj : χ (-1)=(-1)^j.val) (hz : χ.LFunction s=0)
    (hT : 0<T) (hq : q≤T^2) (hL : 0<L) (hLT : (L:ℝ)≤√T)
    (hu : 0<u) (hus : u ≤ s.re-1/2) (hs : s.re≤1) :
    ‖gaussianMellin j s * partialL χ L s‖ ≤ ((√(L:ℝ))⁻¹)^u *
      (2*Cut.mass (thetaSeries j (fun n : ℕ => χ n)) T⁻¹ +
        Cut.mass (thetaSeries j (fun n : ℕ => Channels.head L n*χ n)) T⁻¹+6)+6/(L:ℝ) := by
  let a (n : ℕ) := Channels.head L n * χ n
  let b (n : ℕ) := (1-Channels.head L n)*χ n
  let F := thetaSeries j (fun n : ℕ => χ n)
  let H := thetaSeries j a
  have ha (n : ℕ) : ‖a n‖≤1 := by
    dsimp [a]
    rw [norm_mul]
    simpa using mul_le_mul (Channels.head_bound L n) (χ.norm_le_one _) (norm_nonneg _) zero_le_one
  have ha0 (n : ℕ) (hn : L<n) : a n=0 := by simp [a, Channels.head,hn.not_ge]
  have hb (n : ℕ) : ‖b n‖≤1 := by
    by_cases h : n≤L
    · simp [b, Channels.head,h]
    · simpa [b, Channels.head,h] using χ.norm_le_one (n:ZMod q)
  have hb0 (n : ℕ) (_ : 1≤n) (hn : n≤L) : b n=0 := by simp [b,Channels.head,hn]
  have hF := hasMellin_thetaSeries_char (s:=s) hne hj (by linarith)
  have hH := Gaussian.finite_mellin j (s:=s) ha0 (by linarith)
  have hdiff := hasMellin_sub hF.1 hH.1
  have hF0 := (hasMellin_thetaSeries_char (s:=(2:ℂ)⁻¹) hne hj (by norm_num)).1
  have hH0 := (Gaussian.finite_mellin j (s:=(2:ℂ)⁻¹) ha0 (by norm_num)).1
  have hD0 := (hasMellin_sub hF0 hH0).1
  have hiF : IntegrableOn (fun t : ℝ => ‖F t‖/t) (Ioi 0) :=
    Cut.integrable_mass (by simpa using hF0)
  have hiH : IntegrableOn (fun t : ℝ => ‖H t‖/t) (Ioi 0) :=
    Cut.integrable_mass (by simpa using hH0)
  have hiD : IntegrableOn (fun t : ℝ => ‖F t-H t‖/t) (Ioi 0) :=
    Cut.integrable_mass (by simpa using hD0)
  have hmass : Cut.mass (fun t => F t-H t) 0 ≤
      2*Cut.mass F T⁻¹+Cut.mass H T⁻¹+6 := by
    calc _ ≤ Cut.mass F 0 + Cut.mass H 0 := Cut.mass_sub 0 le_rfl hiF hiH hiD
         _ ≤ _ := by linarith only [Cut.character_mass hχ hne hj hT hq,head_mass (j:=j) hT hLT ha ha0]
  have hr : 0<(√(L:ℝ))⁻¹ := by positivity
  have hr1 : (√(L:ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by exact_mod_cast hL))
  have htail : (∫ t in Set.Ioi (√(L:ℝ))⁻¹, ‖(t:ℂ)^(s-2⁻¹-1) • (F t-H t)‖) ≤ 6/(L:ℝ) := by
    refine le_trans (le_of_eq (setIntegral_congr_fun measurableSet_Ioi (g:=fun t : ℝ =>
      ‖(t:ℂ)^(s-2⁻¹-1) • thetaSeries j b t‖) fun t ht => ?_))
        (Gaussian.high_mellin j hL hb hb0 ⟨by linarith,hs⟩)
    rw [show F t-H t=thetaSeries j b t from Channels.split_head j (fun n => χ.norm_le_one _) L (hr.trans ht)]
  have hp := (Cut.split_price hr hr1 hu.le hus hdiff.1 hiD).trans
    (add_le_add (mul_le_mul_of_nonneg_left hmass (by positivity)) htail)
  rw [hdiff.2,hF.2,hH.2,hz,mul_zero,zero_sub,norm_neg] at hp
  simpa [a,F,H,Channels.head_poly] using hp

end TrackA43.ZeroPrice
