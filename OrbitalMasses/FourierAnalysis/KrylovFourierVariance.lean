import OrbitalMasses.FourierAnalysis.KrylovFourierActual
import OrbitalMasses.OrbitalGeometry.StructuralActualMirabolicSite

noncomputable section
namespace TrackA42.MatrixFourier
open Matrix Finset
open scoped Classical
variable {K n : Type*} [Field K] [Fintype K] [Fintype n] [DecidableEq n]

private theorem ft_total (ψ : AddChar K ℂ) (hψ : ψ.IsPrimitive) (f : M n K → ℂ) :
    (∑ Y, ft ψ f Y) = (Fintype.card (M n K):ℂ)*f 0 := by
  classical
  have hz (X : M n K) : (∑ Y : M n K, ψ (-(Y*X).trace)) =
      if X = 0 then (Fintype.card (M n K):ℂ) else 0 := by
    have hh := ft_phase ψ hψ (⊤ : Submodule K (M n K)) 0 X
    have hi : cover (⊤ : Submodule K (M n K)) 0 X ↔ X = 0 := by
      constructor
      · intro h
        apply Matrix.ext_iff_trace_mul_right.mpr
        intro A
        have hv := h A Submodule.mem_top
        simpa using hv
      · rintro rfl A _
        simp
    simp only [ft,phase,Submodule.mem_top,ite_eq_left,zero_mul,Matrix.trace_zero,AddChar.map_zero_eq_one,
      one_mul,hi] at hh
    simp_rw [Matrix.trace_mul_comm X _] at hh
    simpa using hh
  unfold ft
  rw [sum_comm]
  simp_rw [←mul_sum,hz,mul_ite,mul_zero]
  simp [mul_comm]

theorem density_total (ψ : AddChar K ℂ) (hψ : ψ.IsPrimitive) (H : Subgroup (M n K)ˣ) [Fintype H]
    (W : Submodule K (M n K)) (N : M n K) :
    (∑ Y, density H W N Y) = (Fintype.card (M n K):ℝ) := by
  have h := ft_total ψ hψ (avg H (phase ψ W N))
  simp_rw [avg_phase_transform H ψ hψ] at h
  have hc : (Fintype.card H:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h0 : avg H (phase ψ W N) 0 = 1 := by simp [avg,phase,ad,hc]
  rw [h0,mul_one,←Complex.ofReal_sum] at h
  exact_mod_cast h

theorem centered_density (ψ : AddChar K ℂ) (hψ : ψ.IsPrimitive)
    (H : Subgroup (M n K)ˣ) [Fintype H] (W : Submodule K (M n K)) (N : M n K) :
    (∑ Y, (density H W N Y-1)^2) / Fintype.card (M n K) =
     (∑ Y, density H W N Y^2) / Fintype.card (M n K) - 1 := by
  have ht := density_total ψ hψ H W N
  have hs : ∀ y : M n K, (density H W N y - 1)^2 = density H W N y ^2 -2*density H W N y + 1 :=
    fun _ ↦ by ring
  simp_rw [hs]
  rw [sum_add_distrib, sum_sub_distrib,←mul_sum,ht]
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one]
  field_simp
  ring

end TrackA42.MatrixFourier

namespace New.Filling
open NumberField Matrix Finset Floors TrackA42.MatrixFourier
open A32.AnalyticConjugacyTransfer A32.AnalyticCentralCoordinates A32.StructuralFinite
open scoped Classical
attribute [local instance low] Fintype.ofFinite
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

/-- One of the two energetic inputs is now discharged for the *actual* affine
Fourier density by the independently proved finite mirabolic estimate. -/
theorem a42ActualFullVariance (i : Fin 2) (w : S.chosenPlaces i) :
    let K := ResField w.val
    let W := strictSpace (K:=K) (BesselIndex.level : 𝔰.BesselIndex → ℕ)
    let H := (⊤ : Subgroup (GL 𝔰.BesselIndex K))
    (∑ Y : Matrix 𝔰.BesselIndex 𝔰.BesselIndex K,
      (density H W (S.a42HookN K) Y - 1)^2)/ Fintype.card (Matrix 𝔰.BesselIndex 𝔰.BesselIndex K)
      ≤ 4/(S.levelPrime i:ℝ)^(𝔰.k+1) := by
  intro K W H
  obtain ⟨ψ,hψ,_⟩ := S.exists_a32PrimitiveActualNormalizedHookCharacter i w
  rw [centered_density ψ hψ,←S.a42PhysicalFourierEnergy i w H]
  let f (s : GL 𝔰.BesselIndex K) := S.reducedChar (Pi.mulSingle i (Pi.mulSingle w s))
  let g : GL 𝔰.BesselIndex K := S.a32FullMiddleShear
  change countingEnergy (conjugacyAverage ⊤ (fun s ↦ f (g*s*g⁻¹))) - 1 ≤ _
  rw [← fullAverage_eq_top,centralEnergy_conjugate]
  have he := S.a32_siteEnergy_eq_one_add i w
  rw [S.a32_siteMean_fullAverage] at he
  change countingEnergy (fullAverage f) = 1+S.siteOffEnergy i w at he
  rw [he,add_sub_cancel_left]
  simpa only [inv_pow,div_eq_mul_inv] using S.a32_siteOffEnergy_le_mirabolic i w

end New.Filling
