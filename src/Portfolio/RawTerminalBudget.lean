/-
Adapted material and project-specific additions.
Upstream proof: Levent Alpöge. Readable edition: Copyright 2026 Anthropic, PBC.
Modifications and original contributions: Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
Source details and retained third-party credits: FILE_PROVENANCE_MANIFEST.tsv and ATTRIBUTION.md.
-/
import Portfolio.TwoPhaseSelection

noncomputable section
namespace Portfolio.SPADESHS
open Module LinearMap Finset Submodule Complex Real
open scoped InnerProductSpace

/-- Upper bound on a translate preimage obtained by applying Hilbert–Schmidt
Young before centering. This coarse test is used only in the terminal band. -/
def HasTerminalSpread {Θ V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (B : Θ → V →ₗ[ℂ] W) (e : ℝ) : Prop :=
  ∀ F : Submodule ℂ W, ∃ i, (finrank ℂ (F.comap (B i)) : ℝ) ≤
    ((1+(finrank ℂ F:ℝ)/finrank ℂ W)/2 + 3*e/2) * finrank ℂ V

variable {S T : Type*}
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
  [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
  {Γ : Type*} [Group Γ] [Fintype Γ] {ρ : Representation ℂ Γ T}

theorem terminal_spread_of_moment
    (hρ : ∀ (s : Γ) (x y : T), ⟪ρ s x, ρ s y⟫_ℂ = ⟪x, y⟫_ℂ)
    {pr₀ : T →ₗ[ℂ] T} (hpr₀ : pr₀.IsSymmetricProjection)
    (h_comm : ∀ s : Γ, Commute pr₀ (ρ s))
    {B : S →ₗ[ℂ] T} {ε : ℝ} (hD_pos : 0 < finrank ℂ (LinearMap.range pr₀))
    (hS_pos : 0 < finrank ℂ S)
    (h_isom : ∀ U : Submodule ℂ S, (finrank ℂ U : ℝ) - ε * finrank ℂ S ≤
      hsNorm ((pr₀ ∘ₗ B) ∘ₗ U.starProjection.toLinearMap)^2)
    (h_moment : (finrank ℂ (LinearMap.range pr₀) : ℝ) *
        ∑ s : Γ, hsNorm (B.adjoint ∘ₗ ρ s ∘ₗ B) ^ 2 ≤
      Fintype.card Γ * ((1+ε)*(finrank ℂ S : ℝ)^2)) :
    HasTerminalSpread (fun s : Γ ↦ pr₀.rangeRestrict ∘ₗ ρ s ∘ₗ B) ε := by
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
  have hnorm : D * hsNorm S_avg^2 ≤ (1+ε)*dS^2 := by
    rw [hS_avg_norm]
    apply (mul_le_mul_iff_right₀ hNΓ).1
    convert h_moment using 1 <;> dsimp only [NΓ,D,dS] <;> field_simp <;> ring
  have hp : hsNorm p ^ 2 = (finrank ℂ W₀ : ℝ) := (hsNorm_starProjection_sq W).trans (by rw [hW_fin])
  have hpair : (inner ℂ (hsVec p) (hsVec S_avg)).re ≤
      (hsNorm p)*(hsNorm S_avg) :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  let α : ℝ := finrank ℂ W₀ / D
  have hα : α * D = finrank ℂ W₀ := div_mul_cancel₀ _ hD.ne'
  have hcs : (hsNorm p)*(hsNorm S_avg) ≤ ((1+ε+α)/2)*dS := by
    have hscaled := sq_nonneg (dS*hsNorm p - D*hsNorm S_avg)
    have h1 := mul_le_mul_of_nonneg_left hnorm hD.le
    have h2 := hp
    rw [←hα] at h2
    apply (mul_le_mul_iff_right₀ (mul_pos hD hS)).mp
    nlinarith only [hscaled,h1,congrArg (fun v : ℝ ↦ dS^2*v) h2]
  have hmean := hsum.le.trans (mul_le_mul_of_nonneg_left (hpair.trans hcs) hNΓ.le)
  obtain ⟨s, -, hs⟩ : ∃ s ∈ (Finset.univ : Finset Γ),
      hsNorm ((W.starProjection : T →ₗ[ℂ] T) ∘ₗ ρ s ∘ₗ B) ^ 2 ≤
        ((1+ε+α)/2)*dS :=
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
  change _ ≤ ((1+α)/2+3*ε/2)*dS
  linarith only [h_near,h_sq,hs]

end Portfolio.SPADESHS
