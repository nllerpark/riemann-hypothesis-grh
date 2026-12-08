import OrbitalMasses.Arithmetic.SharpWitness
import OrbitalMasses.Arithmetic.ZeroMellinPrice
import OrbitalMasses.Arithmetic.SharpScales

noncomputable section
namespace TrackA43.Detector
open New TrackA35 TrackA43.PrimeDiscard TrackA43.Channels TrackA43.Witness
open Real Complex Filter Finset MeasureTheory

/-- A zero forces one of three bounded-coefficient tests on the same prime.
The Möbius convolution and the Gaussian fold are both used at that zero. -/
theorem full_strip (σ H : ℝ) (hσ : 1/2 < σ) (hs1 : σ < 1) (_hH : 0 ≤ H) :
    ∃ η : ℝ, 0<η ∧ η<1 ∧ SharpForcing σ H η := by
  let u := σ-1/2
  have hu : 0<u := sub_pos.mpr hσ
  obtain ⟨η,hη,hη',scales⟩ := SharpScales.scales hu (show u ≤ 1/2 by dsimp [u]; linarith)
  refine ⟨η,hη,hη',?_⟩
  intro M _ ψ hψ
  obtain ⟨j,hj⟩ : ∃ j : Fin 2, ψ (-1) = -(-1)^j.val := ψ.even_or_odd.elim
    (fun h => ⟨1,h.trans (by norm_num)⟩) (fun h => ⟨0,h.trans (by norm_num)⟩)
  obtain ⟨g,hg,hmin⟩ : ∃ g > 0, ∀ s ∈ Set.Icc (2:ℝ)⁻¹ 1 ×ℂ Set.Icc (-H) H,
        g ≤ ‖gaussianMellin j s‖ :=
    exists_pos_le_norm_gaussianMellin (isCompact_Icc.reProdIm isCompact_Icc)
      fun s hs => lt_of_lt_of_le (by norm_num) (mem_reProdIm.1 hs).1.1
  refine ⟨j,?_⟩
  filter_upwards [scales g hg] with T hsc
  obtain ⟨L,X,A,hT,hX,hXL,hMT,hA,hdiv,hsmall⟩ := hsc
  refine ⟨multipliers L X A,unit L X hA hdiv,?_⟩
  intro d h8 hM hq hz
  let χ := quadTwist ψ d.val
  have hd2 : d.val ≠ 2 := by omega
  have hprim := isPrimitive_quadTwist hψ hd2 hM
  have hne := quadTwist_ne_one ψ d.val hd2 hM
  have hpar : χ (-1)=(-1)^j.val := by
    simpa [χ,hj,legendreSym.at_neg_one hd2,
      ZMod.χ₄_nat_three_mod_four (show d.val % 4 = 3 by omega)] using quadTwist_apply ψ d.val (-1)
  obtain ⟨s,hs,him,hz'⟩ := hz.exists_zero
  have hzχ : χ.LFunction s = 0 := hz'
  have hsupper : s.re ≤ 1 := le_of_not_ge fun h => χ.LFunction_ne_zero_of_one_le_re (.inl hne) h hzχ
  have hus : u ≤ s.re-1/2 := sub_le_sub_right hs _
  have hq' : ((M*d.val:ℕ):ℝ) ≤ T^2 := by exact_mod_cast hq
  have hL : 1≤L := hX.trans hXL
  have hlm : (L:ℝ) ≤ √T := by
    apply le_trans _ hMT
    exact_mod_cast (show L ≤ L*X by simpa using Nat.mul_le_mul_left L hX)
  have hpc := TrackA43.ZeroPrice.partial_at_zero j hprim hne hpar hzχ hT hq' hL hlm hu hus hsupper
  let c (n : ℕ) := window L X A n * χ n
  have cc (n : ℕ) : ‖c n‖ ≤ 1 := by
    dsimp [c];rw [norm_mul]; simpa using mul_le_mul (window_bound hA hdiv n) (χ.norm_le_one _) (norm_nonneg _) zero_le_one
  have low (n : ℕ) (_ : 1≤n) (hn : n≤X) : c n = 0 := by simp [c,window,Finset.mem_Ioc,not_lt.mpr hn]
  have high (n : ℕ) (hn : L*X<n) : c n = 0 := by simp [c,window,Finset.mem_Ioc,not_le.mpr hn]
  have hbc := TrackA43.ZeroPrice.finite_band j hX hT hMT hu hus hsupper cc low high
  by_contra! hsum
  obtain ⟨p₀,p₁,p₂⟩ := each_price χ hT j hsum
  have bd := gamma_price χ j (by linarith : 0 ≤ s.re) hX hXL hA hpc hbc
  have floorγ := hmin s ⟨⟨by linarith, hsupper⟩,abs_le.mp him⟩
  apply (not_lt_of_ge floorγ)
  apply lt_of_le_of_lt bd
  apply lt_of_le_of_lt _ hsmall
  dsimp only [c]
  gcongr
  linarith
end TrackA43.Detector
