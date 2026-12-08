import Portfolio.RawTerminalBudget

noncomputable section
namespace Portfolio.SPADESHS
open Module LinearMap Submodule Finset Real
variable {Θ V W : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]

private theorem exp_ceil_bound {t r : ℝ} (ht : 0<t) (hr : 0<r) :
    exp (-((⌈log t⁻¹/r⌉₊ : ℝ)*r)) ≤ t := by
  rw [←Real.le_log_iff_exp_le ht,←neg_le_neg_iff,neg_neg,←Real.log_inv]
  exact (div_le_iff₀ hr).mp (Nat.le_ceil _)

private theorem ceil_rate {A r : ℝ} (hA : 0≤A) (hr : 0<r) :
    (⌈A/r⌉₊ : ℝ)*r ≤ A+r := by
  have := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg hA hr.le)).le hr.le
  rwa [add_mul,div_mul_cancel₀ _ hr.ne',one_mul] at this

/-- Early centered contraction and exact terminal uncentered Young yield a common error of v/4. -/
theorem IsCenteredSpread.select_mixed_quarter [Nontrivial V]
    {B : Θ → V →ₗ[ℂ] W} {v : ℝ} (hv : 0<v) (hv1 : v≤1/1000)
    (hs : IsCenteredSpread B (v/4)) (htail : HasTerminalSpread B (v/4)) (hW : 0<finrank ℂ W) :
    ∃ t : Finset Θ,
      (#t * finrank ℂ V : ℝ) ≤ ((log v⁻¹)/(397/400)+164)*finrank ℂ W ∧
      (1-(15/16)*v)*finrank ℂ W ≤ finrank ℂ ↥(⨆ i ∈ t, (B i).range) := by
  let n : ℝ := finrank ℂ W
  let u : ℝ := finrank ℂ V
  let q := u/n
  have hn : 0<n := by dsimp only [n]; exact_mod_cast hW
  have hu : 0<u := by dsimp only [u]; exact_mod_cast finrank_pos (R:=ℂ) (M:=V)
  have hq : 0<q := by dsimp [q]; positivity
  have hqu : q*n=u := div_mul_cancel₀ _ hn.ne'
  let r := (397/400)*q
  let s := (1/10)*q
  have h1 (F : Submodule ℂ W) (hf : 32768*v*n < n-finrank ℂ F) :
      ∃ i, (n-finrank ℂ ↥(F ⊔ (B i).range) : ℝ) ≤ (1-r)*(n-finrank ℂ F) := by
    obtain ⟨i,hi⟩ := hs.exists_codim_le (show 0≤v/4 by positivity) (by norm_num : (0:ℝ)<3/400)
      (by norm_num : (3/400:ℝ)<1) (show 6*(v/4) ≤ (3/400)^2*(32768*v) by linarith)
      F hW hf
    refine ⟨i,?_⟩
    convert hi using 1 <;> dsimp [r,q,n,u] <;> ring
  have h2 (F : Submodule ℂ W) (hf : (15/16)*v*n < n-finrank ℂ F) :
      ∃ i, (n-finrank ℂ ↥(F ⊔ (B i).range) : ℝ) ≤ (1-s)*(n-finrank ℂ F) := by
    obtain ⟨i,hi⟩ := htail F
    let y : ℝ := (n-finrank ℂ F)/n
    have ha : (finrank ℂ F : ℝ)/n = 1-y := by dsimp [y]; field_simp; ring
    have hY : (15/16)*v ≤ y := (le_div_iff₀ hn).2 hf.le
    change (finrank ℂ ↥(F.comap (B i)) : ℝ) ≤ ((1+finrank ℂ F/n)/2+3*(v/4)/2)*u at hi
    rw [ha] at hi
    have hscalar : (1+(1-y))/2+3*(v/4)/2 ≤ 1-(1/10)*y := by linarith
    have h := hi.trans (mul_le_mul_of_nonneg_right hscalar hu.le)
    have hid : (finrank ℂ ↥(F ⊔ (B i).range) : ℝ)+finrank ℂ (F.comap (B i)) = finrank ℂ F + u := by
      dsimp only [u]; exact_mod_cast finrank_sup_range_add_finrank_comap (B i) F
    have hmul : q*(n-finrank ℂ F)=y*u := by dsimp only [q,y]; ring
    refine ⟨i,?_⟩
    dsimp only [s]
    rw [sub_mul,one_mul,mul_assoc,hmul]
    linarith only [h,hid]
  have hr : 0<r := by dsimp [r]; positivity
  have hs' : 0<s := by dsimp [s]; positivity
  let k := ⌈log v⁻¹/r⌉₊
  let l := ⌈log ((1/65536 : ℝ)⁻¹)/s⌉₊
  obtain ⟨t,ht,_,hfst⟩ := extend_until_deficiency hr h1 ∅ k
  simp only [card_empty,zero_add] at ht
  have hfst' : n-finrank ℂ ↥(⨆ i ∈ t, (B i).range) ≤ 32768*v*n := by
    rcases hfst with h|h
    · exact h
    · have ht' := exp_ceil_bound hv hr
      have hinit : (finrank ℂ W - finrank ℂ ↥(⨆ i ∈ (∅ : Finset Θ), (B i).range) : ℝ)=n := by simp [n]
      rw [hinit] at h
      have h' := h.trans (mul_le_mul_of_nonneg_right ht' hn.le)
      change n - _ ≤ _ at h'
      nlinarith [mul_nonneg hv.le hn.le]
  obtain ⟨t',ht',_,hfinal⟩ := extend_until_deficiency hs' h2 t l
  have H : n-finrank ℂ ↥(⨆ i ∈ t', (B i).range) ≤ (15/16)*v*n := by
    rcases hfinal with h|h
    · exact h
    · have hdec := exp_ceil_bound (by norm_num : (0:ℝ)<1/65536) hs'
      have hle := mul_le_mul_of_nonneg_left hfst' (exp_pos (-((l:ℝ)*s))).le
      have hle' := mul_le_mul_of_nonneg_right hdec (show 0≤32768*v*n by positivity)
      have h' := (h.trans hle).trans hle'
      change n - _ ≤ _ at h'
      nlinarith [mul_nonneg hv.le hn.le]
  have hq2 : q≤2 := by
    obtain ⟨i,hi⟩ := hs (⊥ : Submodule ℂ W)
    simp only [finrank_bot,Nat.cast_zero,zero_div,mul_zero,zero_mul,sub_zero,Real.sqrt_zero,add_zero,zero_add,one_mul] at hi
    have hid := finrank_sup_range_add_finrank_comap (B i) (⊥ : Submodule ℂ W)
    simp only [finrank_bot,zero_add] at hid
    have H' : (finrank ℂ ↥((⊥ : Submodule ℂ W) ⊔ (B i).range) : ℝ)+finrank ℂ ((⊥ : Submodule ℂ W).comap (B i))=u := by dsimp only [u]; exact_mod_cast hid
    have hdim : (finrank ℂ ↥((⊥ : Submodule ℂ W) ⊔ (B i).range) : ℝ)≤n := by dsimp [n]; exact_mod_cast Submodule.finrank_le _
    change _ ≤ (v/4)*u at hi
    apply (div_le_iff₀ hn).2
    nlinarith [mul_le_mul_of_nonneg_right hv1 hu.le]
  have hk := ceil_rate (log_nonneg ((one_le_inv₀ hv).2 (by linarith))) hr
  have hlog : log ((1/65536 : ℝ)⁻¹) ≤ 16 := by
    rw [show ((1/65536:ℝ)⁻¹)=(2:ℝ)^16 by norm_num,log_pow]
    norm_num1
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hl := ceil_rate (log_nonneg (show (1:ℝ)≤(1/65536:ℝ)⁻¹ by norm_num)) hs'
  change (k:ℝ)*((397/400)*q) ≤ log v⁻¹ + (397/400)*q at hk
  change (l:ℝ)*((1/10)*q) ≤ _ + (1/10)*q at hl
  have htot : (k+l : ℝ)*q ≤ log v⁻¹/(397/400)+164 := by linarith
  have hcard : (#t' : ℝ) ≤ (k+l : ℝ) := by exact_mod_cast (ht'.trans (Nat.add_le_add_right ht l))
  refine ⟨t',?_,by change _*n ≤ _; linarith only [H]⟩
  change (#t':ℝ)*u ≤ _*n
  rw [←hqu,←mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hcard hq.le).trans htot) hn.le

end Portfolio.SPADESHS
