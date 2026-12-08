-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
/-
Adapted material and project-specific additions.
Upstream proof: Levent Alpöge. Readable edition: Copyright 2026 Anthropic, PBC.
Modifications and original contributions: Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
Source details and retained third-party credits: FILE_PROVENANCE_MANIFEST.tsv and ATTRIBUTION.md.
-/
import Portfolio.MixedPhaseSelection

noncomputable section
namespace TrackA37.Budget
open Portfolio.SPADESHS
open Module LinearMap Finset Submodule Complex Real
open scoped InnerProductSpace

variable {S T : Type*}
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
  [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
  {Γ : Type*} [Group Γ] [Fintype Γ] {ρ : Representation ℂ Γ T}

/-- Uncentered HS–Young with separate loss and moment excess. -/
theorem terminal_spread
    (hρ : ∀ (s : Γ) (x y : T), ⟪ρ s x, ρ s y⟫_ℂ = ⟪x, y⟫_ℂ)
    {pr₀ : T →ₗ[ℂ] T} (hpr₀ : pr₀.IsSymmetricProjection)
    (h_comm : ∀ s : Γ, Commute pr₀ (ρ s))
    {B : S →ₗ[ℂ] T} {loss excess : ℝ} (hD_pos : 0 < finrank ℂ (LinearMap.range pr₀))
    (hS_pos : 0 < finrank ℂ S)
    (h_isom : ∀ U : Submodule ℂ S, (finrank ℂ U : ℝ) - loss * finrank ℂ S ≤
      hsNorm ((pr₀ ∘ₗ B) ∘ₗ U.starProjection.toLinearMap)^2)
    (h_moment : (finrank ℂ (LinearMap.range pr₀) : ℝ) *
        ∑ s : Γ, hsNorm (B.adjoint ∘ₗ ρ s ∘ₗ B) ^ 2 ≤
      Fintype.card Γ * ((1+excess)*(finrank ℂ S : ℝ)^2)) :
    HasTerminalSpread (fun s : Γ ↦ pr₀.rangeRestrict ∘ₗ ρ s ∘ₗ B) ((2*loss+excess)/3) := by
  intro W₀
  set D : ℝ := (finrank ℂ (LinearMap.range pr₀) : ℝ)
  set dS : ℝ := (finrank ℂ S : ℝ)
  set NΓ : ℝ := (Fintype.card Γ : ℝ)
  have hD : 0 < D := Nat.cast_pos.mpr hD_pos
  have hS : 0 < dS := Nat.cast_pos.mpr hS_pos
  have hNΓ : 0 < NΓ := Nat.cast_pos.mpr (Fintype.card_pos (α := Γ))
  set S_avg : T →ₗ[ℂ] T := (NΓ⁻¹ : ℂ) • ∑ s : Γ, (ρ s ∘ₗ B) ∘ₗ (ρ s ∘ₗ B).adjoint
  have hS_avg_norm : hsNorm S_avg ^ 2 =
      NΓ⁻¹ * ∑ s : Γ, hsNorm (B.adjoint ∘ₗ ρ s ∘ₗ B) ^ 2 := by
    have hsum_norm : ‖∑ s : Γ, hsVec ((ρ s ∘ₗ B) ∘ₗ (ρ s ∘ₗ B).adjoint)‖ ^ 2 =
        NΓ * ∑ s : Γ, hsNorm (B.adjoint ∘ₗ ρ s ∘ₗ B) ^ 2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ),
        inner_sum_sum_eq_card_mul (fun s ↦ ((hsNorm (B.adjoint ∘ₗ ρ s ∘ₗ B) ^ 2 : ℝ) : ℂ))
          (inner_hsVec_translate hρ B),
        ← ofReal_sum, ← ofReal_natCast, ← ofReal_mul]
      exact Complex.ofReal_re _
    have hvec : hsVec S_avg = (NΓ⁻¹ : ℂ) • ∑ s : Γ, hsVec ((ρ s ∘ₗ B) ∘ₗ (ρ s ∘ₗ B).adjoint) := by
      simp [S_avg, map_smul, map_sum]
    rw [hsNorm, hvec, norm_smul, mul_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hNΓ, hsum_norm]
    field_simp [hNΓ.ne']
  set W : Submodule ℂ T := W₀.map (LinearMap.range pr₀).subtype
  have hW_le : W ≤ LinearMap.range pr₀ := Submodule.map_subtype_le _ W₀
  have hW_fin : finrank ℂ W = finrank ℂ W₀ := Submodule.finrank_map_subtype_eq _ W₀
  let p := W.starProjection.toLinearMap
  have hsum : (∑ s : Γ, hsNorm (p ∘ₗ ρ s ∘ₗ B)^2) =
      NΓ * (inner ℂ (hsVec p) (hsVec S_avg)).re := by
    have hid : (inner ℂ (hsVec p) (hsVec S_avg)).re =
        NΓ⁻¹ * ∑ s : Γ, hsNorm (p ∘ₗ ρ s ∘ₗ B)^2 := by
      dsimp only [S_avg]
      simp only [map_smul, map_sum, inner_smul_right, inner_sum]
      rw [←ofReal_inv, Complex.re_ofReal_mul, Complex.re_sum]
      congr 1
      apply sum_congr rfl
      intro i _
      exact (hsNorm_starProjection_comp_sq W (ρ i ∘ₗ B)).symm
    rw [hid,←mul_assoc,mul_inv_cancel₀ hNΓ.ne',one_mul]
  have hnorm : D * hsNorm S_avg^2 ≤ (1+excess)*dS^2 := by
    rw [hS_avg_norm]
    apply (mul_le_mul_iff_right₀ hNΓ).1
    convert h_moment using 1
    dsimp only [NΓ,D,dS]
    field_simp
  have hp : hsNorm p ^ 2 = (finrank ℂ W₀ : ℝ) := (hsNorm_starProjection_sq W).trans (by rw [hW_fin])
  have hpair : (inner ℂ (hsVec p) (hsVec S_avg)).re ≤
      (hsNorm p)*(hsNorm S_avg) :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  let α : ℝ := finrank ℂ W₀ / D
  have hα : α * D = finrank ℂ W₀ := div_mul_cancel₀ _ hD.ne'
  have hcs : (hsNorm p)*(hsNorm S_avg) ≤ ((1+excess+α)/2)*dS := by
    have hscaled := sq_nonneg (dS*hsNorm p - D*hsNorm S_avg)
    have h1 := mul_le_mul_of_nonneg_left hnorm hD.le
    have h2 := hp
    rw [←hα] at h2
    apply (mul_le_mul_iff_right₀ (mul_pos hD hS)).mp
    nlinarith only [hscaled,h1,congrArg (fun v : ℝ ↦ dS^2*v) h2]
  have hmean := hsum.le.trans (mul_le_mul_of_nonneg_left (hpair.trans hcs) hNΓ.le)
  obtain ⟨s, -, hs⟩ : ∃ s ∈ (Finset.univ : Finset Γ),
      hsNorm ((W.starProjection : T →ₗ[ℂ] T) ∘ₗ ρ s ∘ₗ B) ^ 2 ≤
        ((1+excess+α)/2)*dS :=
    exists_le_of_sum_le Finset.univ_nonempty (by rwa [Finset.sum_const, Finset.card_univ,nsmul_eq_mul])
  refine ⟨s, ?_⟩
  set W' : Submodule ℂ S := W₀.comap (pr₀.rangeRestrict ∘ₗ ρ s ∘ₗ B)
  have h_agree (x : S) (hx : x ∈ W') : ρ s (pr₀ (B x)) = W.starProjection (ρ s (B x)) := by
    have h_mem : pr₀ (ρ s (B x)) ∈ W :=
      Submodule.mem_map_of_mem (f := (LinearMap.range pr₀).subtype) hx
    have h_orth (w : T) (hw : w ∈ W) : ⟪ρ s (B x) - pr₀ (ρ s (B x)), w⟫_ℂ = 0 := by
      obtain ⟨y, rfl⟩ : w ∈ LinearMap.range pr₀ := hW_le hw
      simp [← hpr₀.isSymmetric _ y, ← End.mul_apply pr₀ pr₀, hpr₀.isIdempotentElem.eq]
    rw [← End.mul_apply, ← (h_comm s).eq, End.mul_apply]
    exact (Submodule.eq_starProjection_of_mem_of_inner_eq_zero h_mem h_orth).symm
  have h_preimage : hsNorm ((pr₀ ∘ₗ B) ∘ₗ (W'.starProjection : S →ₗ[ℂ] S)) ≤
      hsNorm ((W.starProjection : T →ₗ[ℂ] T) ∘ₗ ρ s ∘ₗ B) := by
    have h_step1 : hsNorm ((pr₀ ∘ₗ B) ∘ₗ (W'.starProjection : S →ₗ[ℂ] S)) ≤
        hsNorm (((W.starProjection : T →ₗ[ℂ] T) ∘ₗ ρ s ∘ₗ B) ∘ₗ (W'.starProjection : S →ₗ[ℂ] S)) := by
      refine hsNorm_le_of_norm_le fun x ↦ ?_
      have h_iso : ∀ y : T, ‖ρ s y‖ = ‖y‖ := fun y ↦ by
        rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), hρ, ← norm_eq_sqrt_re_inner]
      simp only [LinearMap.comp_apply]
      change ‖pr₀ (B (W'.starProjection x))‖ ≤ ‖W.starProjection (ρ s (B (W'.starProjection x)))‖
      have h_eq1 : ‖pr₀ (B (W'.starProjection x))‖ = ‖ρ s (pr₀ (B (W'.starProjection x)))‖ :=
        (h_iso _).symm
      rw [h_eq1, h_agree (W'.starProjection x) (W'.starProjection_apply_mem x)]
    have h_projW' : (W'.starProjection : S →ₗ[ℂ] S).IsSymmetricProjection :=
      ⟨by ext x; exact Submodule.starProjection_eq_self_iff.2 (W'.starProjection_apply_mem x),
        W'.starProjection_isSymmetric⟩
    exact h_step1.trans (hsNorm_comp_isSymmetricProjection_le h_projW' _)
  have h_near := h_isom W'
  have h_sq : hsNorm ((pr₀ ∘ₗ B) ∘ₗ (W'.starProjection : S →ₗ[ℂ] S)) ^ 2 ≤
      hsNorm ((W.starProjection : T →ₗ[ℂ] T) ∘ₗ ρ s ∘ₗ B) ^ 2 :=
    pow_le_pow_left₀ (hsNorm_nonneg _) h_preimage 2
  change _ ≤ ((1+α)/2+3*((2*loss+excess)/3)/2)*dS
  linarith only [h_near,h_sq,hs]


open Module LinearMap Submodule Finset Real
variable {Θ V W : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]

private theorem exp_ceil_bound {t r : ℝ} (ht : 0<t) (hr : 0<r) :
    Real.exp (-((⌈Real.log t⁻¹/r⌉₊ : ℝ)*r)) ≤ t := by
  rw [←Real.le_log_iff_exp_le ht,←neg_le_neg_iff,neg_neg,←Real.log_inv]
  exact (div_le_iff₀ hr).mp (Nat.le_ceil _)

private theorem ceil_rate {A r : ℝ} (hA : 0≤A) (hr : 0<r) :
    (⌈A/r⌉₊ : ℝ)*r ≤ A+r := by
  have := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg hA hr.le)).le hr.le
  rwa [add_mul,div_mul_cancel₀ _ hr.ne',one_mul] at this

/-- Restart centered contraction with a separately priced terminal Young estimate. -/
theorem select_spreads [Nontrivial V]
    {B : Θ → V →ₗ[ℂ] W} {v : ℝ} (hv : 0<v) (hv1 : v≤1/1000)
    (hs : IsCenteredSpread B v) {e : ℝ} (htail : HasTerminalSpread B e) (he : 3*e ≤ (37/40)*v) (hW : 0<finrank ℂ W) :
    ∃ t : Finset Θ,
      (#t * finrank ℂ V : ℝ) ≤ ((Real.log v⁻¹)/(397/400)+2104)*finrank ℂ W ∧
      (1-(15/16)*v)*finrank ℂ W ≤ finrank ℂ ↥(⨆ i ∈ t, (B i).range) := by
  let n : ℝ := finrank ℂ W
  let u : ℝ := finrank ℂ V
  let q := u/n
  have hn : 0<n := by dsimp only [n]; exact_mod_cast hW
  have hu : 0<u := by dsimp only [u]; exact_mod_cast finrank_pos (R:=ℂ) (M:=V)
  have hq : 0<q := by dsimp [q]; positivity
  have hqu : q*n=u := div_mul_cancel₀ _ hn.ne'
  let r := (397/400)*q
  let s := (1/150)*q
  have h1 (F : Submodule ℂ W) (hf : 131072*v*n < n-finrank ℂ F) :
      ∃ i, (n-finrank ℂ ↥(F ⊔ (B i).range) : ℝ) ≤ (1-r)*(n-finrank ℂ F) := by
    obtain ⟨i,hi⟩ := hs.exists_codim_le (show 0≤v by positivity) (by norm_num : (0:ℝ)<3/400)
      (by norm_num : (3/400:ℝ)<1) (show 6*v ≤ (3/400)^2*(131072*v) by linarith)
      F hW hf
    refine ⟨i,?_⟩
    convert hi using 1
    dsimp [r,q,n,u]
    ring
  have h2 (F : Submodule ℂ W) (hf : (15/16)*v*n < n-finrank ℂ F) :
      ∃ i, (n-finrank ℂ ↥(F ⊔ (B i).range) : ℝ) ≤ (1-s)*(n-finrank ℂ F) := by
    obtain ⟨i,hi⟩ := htail F
    let y : ℝ := (n-finrank ℂ F)/n
    have ha : (finrank ℂ F : ℝ)/n = 1-y := by dsimp [y]; field_simp; ring
    have hY : (15/16)*v ≤ y := (le_div_iff₀ hn).2 hf.le
    change (finrank ℂ ↥(F.comap (B i)) : ℝ) ≤ ((1+finrank ℂ F/n)/2+3*e/2)*u at hi
    rw [ha] at hi
    have hscalar : (1+(1-y))/2+3*e/2 ≤ 1-(1/150)*y := by linarith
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
  let k := ⌈Real.log v⁻¹/r⌉₊
  let l := ⌈Real.log ((1/262144 : ℝ)⁻¹)/s⌉₊
  obtain ⟨t,ht,_,hfst⟩ := extend_until_deficiency hr h1 ∅ k
  simp only [card_empty,zero_add] at ht
  have hfst' : n-finrank ℂ ↥(⨆ i ∈ t, (B i).range) ≤ 131072*v*n := by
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
    · have hdec := exp_ceil_bound (by norm_num : (0:ℝ)<1/262144) hs'
      have hle := mul_le_mul_of_nonneg_left hfst' (exp_pos (-((l:ℝ)*s))).le
      have hle' := mul_le_mul_of_nonneg_right hdec (show 0≤131072*v*n by positivity)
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
    change _ ≤ v*u at hi
    apply (div_le_iff₀ hn).2
    nlinarith [mul_le_mul_of_nonneg_right hv1 hu.le]
  have hk := ceil_rate (log_nonneg ((one_le_inv₀ hv).2 (by linarith))) hr
  have hlog : Real.log ((1/262144 : ℝ)⁻¹) ≤ 14 := by
    rw [show ((1/262144:ℝ)⁻¹)=(2:ℝ)^18 by norm_num,log_pow]
    norm_num1
    linarith [Real.log_two_lt_d9]
  have hl := ceil_rate (log_nonneg (show (1:ℝ)≤(1/262144:ℝ)⁻¹ by norm_num)) hs'
  change (k:ℝ)*((397/400)*q) ≤ Real.log v⁻¹ + (397/400)*q at hk
  change (l:ℝ)*((1/150)*q) ≤ _ + (1/150)*q at hl
  have htot : (k+l : ℝ)*q ≤ Real.log v⁻¹/(397/400)+2104 := by linarith
  have hcard : (#t' : ℝ) ≤ (k+l : ℝ) := by exact_mod_cast (ht'.trans (Nat.add_le_add_right ht l))
  refine ⟨t',?_,by change _*n ≤ _; linarith only [H]⟩
  change (#t':ℝ)*u ≤ _*n
  rw [←hqu,←mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hcard hq.le).trans htot) hn.le

end TrackA37.Budget
