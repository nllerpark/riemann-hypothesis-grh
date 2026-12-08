-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Determinants.StructuralActualFullShear

/-! Exact whole-source Bessel phase after the full middle conjugation.
The distinguished right junction has its actual coefficient -N. -/
noncomputable section
namespace New.Filling
open NumberField Matrix Floors Finset
open scoped Classical BigOperators
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)
variable {K : Type} [Field K]

theorem a32Frame_ne_middleIndex (b : Fin (𝔰.ϱ+1)) :
    𝔰.besselFrame b ≠ 𝔰.indexX₀ 𝔰.k₀ := by
  refine Fin.lastCases ?_ (fun a => ?_) b
  · simp [Shape.besselFrame,Shape.z,Shape.indexX₀]
  · simp [Shape.besselFrame,Shape.indexX₀]

theorem a32LeftRoot_fullShear (s : GL 𝔰.BesselIndex K) :
    a32LeftRoot (S.a32FullMiddleShear*s*(S.a32FullMiddleShear)⁻¹) = a32LeftRoot s := by
  unfold a32LeftRoot
  apply Finset.sum_congr rfl
  intro a _
  apply S.a32FullMiddleShear_conjugate_entry
  · simp [Shape.besselFrame,Shape.z]
  · exact a32Frame_ne_middleIndex a.succ

def a32NormalizedRightRoot (s : GL 𝔰.BesselIndex K) : K :=
  ∑ a : Fin 𝔰.ϱ,
    if h : a.val+1 < 𝔰.ϱ then s (eStar ⟨a.val+1,h⟩) (eStar a)
    else -(S.N : K)*s 𝔰.z (eStar a)

theorem a32RightRoot_fullShear (s : GL 𝔰.BesselIndex K) (hN : (S.N : K) ≠ 0) :
    S.a32RightRoot (S.a32FullMiddleShear*s*(S.a32FullMiddleShear)⁻¹) =
      S.a32NormalizedRightRoot s := by
  unfold a32RightRoot a32NormalizedRightRoot
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : a.val+1 < 𝔰.ϱ
  · rw [dite_eq_left ha,dite_eq_left ha]
    exact S.a32FullMiddleShear_conjugate_entry s _ _ (by simp [Shape.z]) (by simp [Shape.indexX₀])
  · rw [dite_eq_right ha,dite_eq_right ha]
    change S.a32MiddleFunctional
      (fun t => (S.a32FullMiddleShear*s*(S.a32FullMiddleShear)⁻¹).val
        (Sum.inr (Sum.inl t)) (eStar a)) = _
    rw [S.a32MiddleFunctional_apply]
    change -(S.a32FullMiddleShear*s*(S.a32FullMiddleShear)⁻¹).val (𝔰.indexX₀ 𝔰.k₀) (eStar a) -
      (S.N : K)*(S.a32FullMiddleShear*s*(S.a32FullMiddleShear)⁻¹).val 𝔰.z (eStar a) = _
    rw [S.a32FullMiddleShear_conjugate_entry s _ _ (by simp [Shape.indexX₀,Shape.z])
      (by simp [Shape.indexX₀]), S.a32FullMiddleShear_conjugate_terminal s _ (by simp [Shape.indexX₀])]
    field_simp [hN]
    ring

/-- Exact actual local supplier input after independent structural
normalization: primitive phase, whole-U support, unchanged left chain, and
right junction coefficient -N. No finite character estimate is assumed. -/
theorem exists_a32PrimitiveActualNormalizedHookCharacter (i : Fin 2) (w : S.chosenPlaces i) :
    ∃ ψ : AddChar (ResField w.val) ℂ, ψ.IsPrimitive ∧
      ∀ s : GL 𝔰.BesselIndex (ResField w.val),
        S.reducedChar (Pi.mulSingle i (Pi.mulSingle w
          (S.a32FullMiddleShear*s*(S.a32FullMiddleShear)⁻¹))) =
          if s ∈ unitriangular BesselIndex.level (ResField w.val) then
            ψ (a32LeftRoot s + S.a32NormalizedRightRoot s) else 0 := by
  obtain ⟨ψ,hψ,hchar⟩ := S.exists_a32PrimitiveActualHookCharacter i w
  refine ⟨ψ,hψ,fun s => ?_⟩
  rw [hchar,S.a32FullMiddleShear_conjugate_mem_iff]
  split_ifs
  · rw [S.a32LeftRoot_fullShear,S.a32RightRoot_fullShear s (S.centerNorm_residue_ne_zero i w)]
  · rfl

end New.Filling
