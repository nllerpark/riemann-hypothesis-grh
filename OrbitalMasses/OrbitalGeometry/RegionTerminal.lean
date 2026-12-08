import OrbitalMasses.Determinants.BudgetActual

noncomputable section
namespace TrackA38.Region
open Portfolio.SPADESHS Module LinearMap Finset Submodule Real
open scoped InnerProductSpace
set_option maxHeartbeats 1200000

/-- The missing fraction forced by the tight-frame trace/moment inequality. -/
def deficit (a m : ℝ) : ℝ := 1-(1-a)^2/(1+m)

variable {S T : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
  [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
  {Γ : Type*} [Group Γ] [Fintype Γ] {ρ : Representation ℂ Γ T}

theorem terminal (hρ : ∀ (s : Γ) (x y : T), ⟪ρ s x,ρ s y⟫_ℂ=⟪x,y⟫_ℂ)
    {pr : T →ₗ[ℂ] T} (hp : pr.IsSymmetricProjection) (hc : ∀ s, Commute pr (ρ s))
    {A : S →ₗ[ℂ] T} {a m : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) (hm : 0 ≤ m)
    (hd : 0 < finrank ℂ pr.range) (hu : 0 < finrank ℂ S)
    (hnear : ∀ U : Submodule ℂ S, (finrank ℂ U:ℝ)-a*finrank ℂ S ≤
      hsNorm ((pr ∘ₗ A) ∘ₗ U.starProjection.toLinearMap)^2)
    (hmoment : (finrank ℂ pr.range:ℝ)*∑ s : Γ, hsNorm (A.adjoint ∘ₗ ρ s ∘ₗ A)^2 ≤
      Fintype.card Γ*((1+m)*(finrank ℂ S:ℝ)^2)) :
    HasTerminalSpread (fun s : Γ ↦ pr.rangeRestrict ∘ₗ ρ s ∘ₗ A) (deficit a m/3) := by
  let t := (1-a)/(1+m)
  have ht : 0 < t := div_pos (by linarith) (by linarith)
  have ht1 : t ≤ 1 := (div_le_one (by linarith : 0<1+m)).2 (by linarith)
  let c : ℂ := ↑(√t)
  have hc0 : c ≠ 0 := by dsimp [c]; exact_mod_cast (sqrt_pos.2 ht).ne'
  have hcn : ‖c‖^2 = t := by
    simp only [c,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),sq_sqrt ht.le]
  let A' := c • A
  have hn (U : Submodule ℂ S) :
      (finrank ℂ U:ℝ)-(1-t*(1-a))*finrank ℂ S ≤
      hsNorm ((pr ∘ₗ A') ∘ₗ U.starProjection.toLinearMap)^2 := by
    simp only [A',comp_smul,smul_comp,hsNorm,map_smul,norm_smul,mul_pow,hcn]
    have hu' : (finrank ℂ U:ℝ) ≤ finrank ℂ S := by exact_mod_cast U.finrank_le
    change (finrank ℂ U:ℝ)-(1-t*(1-a))*finrank ℂ S ≤ t*hsNorm ((pr ∘ₗ A) ∘ₗ U.starProjection.toLinearMap)^2
    nlinarith only [mul_le_mul_of_nonneg_left (hnear U) ht.le,
      mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hu')]
  have he (s : Γ) : hsNorm (A'.adjoint ∘ₗ ρ s ∘ₗ A')^2 =
      t^2*hsNorm (A.adjoint ∘ₗ ρ s ∘ₗ A)^2 := by
    simp only [A',map_smulₛₗ,comp_smul,smul_comp,hsNorm,norm_smul,mul_pow,
      c,Complex.conj_ofReal,RingHom.id_apply,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),sq_sqrt ht.le]
    ring
  have hb : (finrank ℂ pr.range:ℝ)*∑ s : Γ, hsNorm (A'.adjoint ∘ₗ ρ s ∘ₗ A')^2 ≤
      Fintype.card Γ*((1+(t^2*(1+m)-1))*(finrank ℂ S:ℝ)^2) := by
    simp_rw [he]
    rw [←Finset.mul_sum]
    nlinarith only [mul_le_mul_of_nonneg_left hmoment (sq_nonneg t)]
  have H := TrackA37.Budget.terminal_spread hρ hp hc hd hu hn hb
  have hoff : 2*(1-t*(1-a))+(t^2*(1+m)-1) = deficit a m := by
    dsimp [t,deficit]; field_simp [show (1+m)≠0 by linarith]; ring
  intro F
  obtain ⟨s,hs⟩ := H F
  refine ⟨s,?_⟩
  have eq : F.comap (pr.rangeRestrict ∘ₗ ρ s ∘ₗ A') =
      F.comap (pr.rangeRestrict ∘ₗ ρ s ∘ₗ A) := by
    ext x; simp only [A',comp_smul,mem_comap,LinearMap.smul_apply,F.smul_mem_iff hc0]
  rw [eq,hoff] at hs
  exact hs

end TrackA38.Region
