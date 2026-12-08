import OrbitalMasses.OrbitalGeometry.RegionPrice

noncomputable section
namespace TrackA38.Region
open Portfolio.SPADESHS Module LinearMap Submodule Finset Real
open scoped Classical
set_option maxHeartbeats 2000000

/-- Fractional terminal overshoot after the centered square-root phase. -/
def overshoot (L : ℝ) := 36*exp 1*exp (-((3/2)*L))

theorem overshoot_le_previous {L : ℝ} (hL : 10^15≤L) : overshoot L ≤ exp (-(gamma*L)) := by
  calc overshoot L = exp ((log 36+1)+(-((3/2)*L))) := by
        rw [exp_add,exp_add,exp_log (by norm_num : (0:ℝ)<36)]; rfl
       _ ≤ exp (-(gamma*L)) := by
        apply exp_le_exp.2
        dsimp [gamma]
        linarith only [hL,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<36)]

private theorem iterate {I : Type*} (w : Finset I → ℝ) (z f r : ℝ)
    (hf : f≤z) (step : ∀ t, z<w t → ∃ i, w (insert i t)-f ≤ (1-r)*(w t-f))
    (t₀ : Finset I) (k : ℕ) :
    ∃ t : Finset I, #t ≤ #t₀+k ∧ (w t≤z ∨ w t-f≤exp (-(k*r))*max (w t₀-f) 0) := by
  induction k with
  | zero => exact ⟨t₀,by simp,Or.inr (by simp)⟩
  | succ k ih =>
    obtain ⟨t,ht,h⟩ := ih
    by_cases stop : w t≤z
    · exact ⟨t,by omega,Or.inl stop⟩
    obtain ⟨i,hi⟩ := step t (lt_of_not_ge stop)
    have hp : 0 ≤ w t-f := by linarith
    refine ⟨insert i t,(card_insert_le i t).trans (by omega),Or.inr ?_⟩
    calc _ ≤ (1-r)*(w t-f) := hi
      _ ≤ exp (-r)*(w t-f) := mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp (-r)]) hp
      _ ≤ exp (-r)*(exp (-(k*r))*max (w t₀-f) 0) := mul_le_mul_of_nonneg_left (h.resolve_left stop) (exp_pos _).le
      _ = _ := by rw [←mul_assoc,←exp_add]; push_cast; ring_nf

variable {I V W : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]

private def miss (B : I → V →ₗ[ℂ] W) (t : Finset I) : ℝ :=
  1-(finrank ℂ ↥(⨆ i ∈ t,(B i).range):ℝ)/finrank ℂ W

omit [Module.Finite ℂ V] in
private theorem miss_nonneg (B : I → V →ₗ[ℂ] W) (t : Finset I) (hn : (0:ℝ)<finrank ℂ W) :
    0≤ miss B t :=
  sub_nonneg.mpr ((div_le_one hn).2 (by exact_mod_cast Submodule.finrank_le _))

private theorem root_step {B : I → V →ₗ[ℂ] W} {v : ℝ} (hv : 0<v) (hs : IsCenteredSpread B (2*v))
    (hn : (0:ℝ)<finrank ℂ W) (t : Finset I) (hstop : 6*√v<√(miss B t)) :
    ∃ i, √(miss B (insert i t))-3*√v ≤
      (1-((finrank ℂ V:ℝ)/finrank ℂ W)/2)*(√(miss B t)-3*√v) := by
  let n : ℝ := finrank ℂ W
  let u : ℝ := finrank ℂ V
  let q := u/n
  let F := ⨆ i ∈ t,(B i).range
  let α : ℝ := finrank ℂ F/n
  let y := miss B t
  have hα : 0 ≤ α := div_nonneg (Nat.cast_nonneg _) hn.le
  have hy : 0 ≤ y := miss_nonneg B t hn
  have hyid : 1-α=y := rfl
  have hu : 0≤u := Nat.cast_nonneg _
  have hα1 : α≤1 := by linarith only [hy,hyid]
  have hsy : 0<√y := lt_trans (by positivity) hstop
  have Hcross : sqrt (3*(2*v)*α*(1-α)) ≤ (5/2)*√v*√y := by
    rw [hyid]
    apply sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,mul_pow,sq_sqrt hv.le,sq_sqrt hy]
    nlinarith only [mul_nonneg (mul_nonneg hv.le hy) (sub_nonneg.mpr hα1),mul_nonneg hv.le hy]
  have Hl : (1+α/2)*(2*v) ≤ (1/2)*√v*√y := by
    nlinarith only [mul_le_mul_of_nonneg_right hstop.le (sqrt_nonneg v),sq_sqrt hv.le,mul_le_mul_of_nonneg_left hα1 hv.le]
  obtain ⟨i,hi⟩ := hs F
  change (finrank ℂ ↥(F.comap (B i)):ℝ) ≤ (α+sqrt (3*(2*v)*α*(1-α))+(1+α/2)*(2*v))*u at hi
  have H : (finrank ℂ ↥(F ⊔ (B i).range):ℝ) + finrank ℂ (F.comap (B i)) = finrank ℂ F+u := by
    dsimp only [u]; exact_mod_cast finrank_sup_range_add_finrank_comap (B i) F
  have sub : (finrank ℂ ↥(F.comap (B i)):ℝ) ≤ (α+3*√v*√y)*u :=
    hi.trans (mul_le_mul_of_nonneg_right (by linarith only [Hcross,Hl]) hu)
  let y' := miss B (insert i t)
  have hy' : 0≤y' := miss_nonneg B _ hn
  have hspan : (⨆ j ∈ insert i t,(B j).range) = F ⊔ (B i).range := by simp only [F,Finset.iSup_insert,sup_comm]
  have hnew : y' = 1-(finrank ℂ ↥(F ⊔ (B i).range):ℝ)/n := by dsimp only [y',miss]; rw [hspan]
  have hgeom : y'-y ≤ -q*y+q*(3*√v*√y) := by
    rw [hnew]
    apply (mul_le_mul_iff_left₀ hn).mp
    have hαn : α*n=finrank ℂ F := div_mul_cancel₀ _ hn.ne'
    have hqn : q*n=u := div_mul_cancel₀ _ hn.ne'
    have hvn : (finrank ℂ ↥(F ⊔ (B i).range):ℝ)/n*n = _ := div_mul_cancel₀ _ hn.ne'
    nlinarith only [H,sub,hαn,hvn,hqn,congrArg (fun z:ℝ ↦ n*z) hyid,congrArg (fun z:ℝ ↦ u*z) hyid,congrArg (fun z:ℝ ↦ y*z) hqn,congrArg (fun x:ℝ ↦ (3*√v*√y)*x) hqn]
  refine ⟨i,?_⟩
  change √y'-3*√v ≤ (1-q/2)*(√y-3*√v)
  apply (mul_le_mul_iff_left₀ hsy).mp
  nlinarith only [hgeom,sq_nonneg (√y'-√y),sq_sqrt hy',sq_sqrt hy,congrArg (fun z:ℝ ↦ q*z) (sq_sqrt hy)]

/-- The centered phase contracts the square root of deficiency about a fixed
multiple of sqrt(v). Its leading translate cost is exactly log(1/v). -/
theorem root_price [Nontrivial V] {B : I → V →ₗ[ℂ] W} {f L : ℝ} (hL : 1≤L)
    (hf : 0≤f) (hs : IsCenteredSpread B (2*exp (-(63*L))))
    (ht : HasTerminalSpread B (f/3)) (hW : 0<finrank ℂ W)
    (hq2 : (finrank ℂ V:ℝ)/finrank ℂ W≤2) :
    ∃ t : Finset I, (#t * finrank ℂ V:ℝ) ≤ 66*L*finrank ℂ W ∧
      (finrank ℂ W-finrank ℂ ↥(⨆ i ∈ t,(B i).range):ℝ) ≤
        (f+exp (-(63*L))*overshoot L)*finrank ℂ W := by
  let n : ℝ := finrank ℂ W
  let u : ℝ := finrank ℂ V
  let q := u/n
  let v := exp (-(63*L))
  have hn : 0<n := by dsimp [n]; exact_mod_cast hW
  have hu : 0<u := by dsimp [u]; exact_mod_cast finrank_pos (R:=ℂ) (M:=V)
  have hq : 0<q := div_pos hu hn
  have hv : 0<v := exp_pos _
  let k := ⌈(63*L-2)/q⌉₊
  let l := ⌈(3*L-2)/q⌉₊
  have HK : 63*L-2≤k*q := (div_le_iff₀ hq).1 (Nat.le_ceil _)
  have HL : 3*L-2≤l*q := (div_le_iff₀ hq).1 (Nat.le_ceil _)
  have K1 := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg (by linarith : 0≤63*L-2) hq.le)).le hq.le
  have K2 := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg (by linarith : 0≤3*L-2) hq.le)).le hq.le
  rw [add_mul,div_mul_cancel₀ _ hq.ne',one_mul] at K1 K2
  change (k:ℝ)*q≤_ at K1
  change (l:ℝ)*q≤_ at K2
  have hpay : ((k:ℝ)+l)*q≤66*L := by change q≤2 at hq2; nlinarith only [K1,K2,hq2]
  obtain ⟨t,hcard,hfirst⟩ := iterate (fun t ↦ √(miss B t)) (6*√v) (3*√v) (q/2)
    (by linarith only [sqrt_nonneg v]) (root_step hv hs hn) ∅ k
  simp only [card_empty,zero_add] at hcard
  have hstart : miss B ∅=1 := by simp [miss]
  have hearly : exp (-(k*(q/2))) ≤ 3*√v := by
    calc _ ≤ exp (1+(-(63*L))/2) := exp_le_exp.2 (by linarith only [HK])
      _ = exp 1 * √v := by
        rw [exp_add]
        have h : (exp (-(63*L)/2))^2=v := by rw [←exp_nat_mul]; dsimp [v]; congr 1; ring
        have H := congrArg Real.sqrt h
        rw [sqrt_sq (exp_nonneg _)] at H
        rw [H]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [Real.exp_one_lt_d9]) (sqrt_nonneg _)
  have hstart₁ : miss B t ≤ 36*v := by
    have hsq : √(miss B t) ≤ 6*√v := by
      rcases hfirst with h|h
      · exact h
      · rw [hstart,Real.sqrt_one] at h
        have hfac : max (1-3*√v) 0≤1 := max_le (by linarith only [sqrt_nonneg v]) zero_le_one
        have hm := mul_le_mul_of_nonneg_left hfac (exp_pos (-(k*(q/2)))).le
        linarith only [h,hearly,hm]
    have hp := mul_self_le_mul_self (sqrt_nonneg _) hsq
    nlinarith only [hp,sq_sqrt (miss_nonneg B t hn),sq_sqrt hv.le]
  have htail (t : Finset I) (_ : f< miss B t) :
      ∃ i, miss B (insert i t)-f ≤ (1-q/2)*(miss B t-f) := by
    let F := ⨆ j ∈ t,(B j).range
    obtain ⟨i,hi⟩ := ht F
    have H : (finrank ℂ ↥(F ⊔ (B i).range):ℝ)+finrank ℂ (F.comap (B i)) = finrank ℂ F+u := by
      dsimp only [u]; exact_mod_cast finrank_sup_range_add_finrank_comap (B i) F
    change (finrank ℂ ↥(F.comap (B i)):ℝ) ≤ ((1+finrank ℂ F/n)/2+3*(f/3)/2)*u at hi
    have hspan : (⨆ j ∈ insert i t,(B j).range) = F ⊔ (B i).range := by simp only [F,Finset.iSup_insert,sup_comm]
    refine ⟨i,?_⟩
    dsimp only [miss]; rw [hspan]
    change 1-(finrank ℂ ↥(F ⊔ (B i).range):ℝ)/n-f ≤ (1-q/2)*(1-finrank ℂ F/n-f)
    dsimp only [q]; field_simp at hi ⊢; nlinarith only [congrArg (fun z:ℝ ↦ n*z) H,hi]
  obtain ⟨t',hcard',hlate⟩ := iterate (miss B) f f (q/2) le_rfl htail t l
  have hd : exp (-(l*(q/2))) ≤ exp 1*exp (-((3/2)*L)) := by
    rw [←exp_add]; exact exp_le_exp.2 (by linarith only [HL])
  have hfinal : miss B t'≤ f+v*overshoot L := by
    rcases hlate with h|h
    · exact h.trans (le_add_of_nonneg_right (mul_nonneg hv.le (by unfold overshoot; positivity)))
    · have hm := mul_le_mul hd (max_le (show miss B t-f≤36*v by linarith) (by positivity)) (le_max_right _ 0) (by positivity)
      dsimp only [overshoot]; linarith only [h,hm]
  refine ⟨t',?_,?_⟩
  · have hc' : (#t':ℝ)≤(k:ℝ)+l := by exact_mod_cast hcard'.trans (Nat.add_le_add_right hcard l)
    change (#t':ℝ)*u≤_*n
    rw [←div_mul_cancel₀ u hn.ne',←mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hc' hq.le).trans hpay) hn.le
  · change (1-(finrank ℂ ↥(⨆ j ∈ t',(B j).range):ℝ)/n)≤f+v*overshoot L at hfinal
    have h := mul_le_mul_of_nonneg_right hfinal hn.le
    rwa [sub_mul,one_mul,div_mul_cancel₀ _ hn.ne'] at h

end TrackA38.Region
