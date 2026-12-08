-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.FourierAnalysis.StructuralActualOrderedPhase

/-! The actual normalized source Bessel character is the explicitly constructed
weighted hook character used by the independent finite recursion. -/
noncomputable section
namespace New.Filling
open NumberField Matrix Floors Finset A32.StructuralCharacters
open scoped Classical BigOperators
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)
variable {K : Type} [Field K]

def a32OrderedHookCharacter (ψ : AddChar K ℂ) :
    New.unitriangular (leftBlockLevel (n := 𝔰.ϱ) (hookBaseLevel (κ := 𝔰.κ) (h := 𝔰.ϱ))) K →* ℂˣ :=
  leftTowerCharacter ψ hookBaseLevel
    (fun a : Fin 𝔰.ϱ => Sum.inr a.castSucc) (fun a : Fin 𝔰.ϱ => Sum.inr a.succ)
    (S.a32RightCoefficient (K := K)) (by intro a; rfl)
    (Sum.inr (0 : Fin (𝔰.ϱ+1))) rfl (fun _ => 1) 𝔰.ϱ

/-- Exact character equality on the entire actual U, not just selected roots. -/
theorem a32OrderedHookCharacter_apply (ψ : AddChar K ℂ) (s : GL 𝔰.BesselIndex K)
    (hs : s ∈ unitriangular BesselIndex.level K) :
    (S.a32OrderedHookCharacter ψ
      ⟨hookGLReindex 𝔰.ϱ s,(hookGLReindex_mem_iff 𝔰.ϱ s).mpr hs⟩ : ℂ) =
      ψ (a32LeftRoot s + S.a32NormalizedRightRoot s) := by
  change ψ (∑ e : leftTowerEdges (Fin 𝔰.ϱ) 𝔰.ϱ,
    leftTowerWeight (S.a32RightCoefficient (K := K)) (fun _ => 1) 𝔰.ϱ e *
      (hookGLReindex 𝔰.ϱ s).val
        (leftTowerSource (fun a : Fin 𝔰.ϱ => Sum.inr a.castSucc) 𝔰.ϱ e)
        (leftTowerTarget (fun a : Fin 𝔰.ϱ => Sum.inr a.succ)
          (Sum.inr (0 : Fin (𝔰.ϱ+1))) 𝔰.ϱ e)) = _
  rw [leftTowerPhase_uniform]
  rw [← S.a32NormalizedRightRoot_ordered s,← a32LeftRoot_ordered s,add_comm]

/-- Actual primitive site character, including its zero extension, is exactly
the constructed independent hook character after the stated conjugation and
reindex. This contains no finite character-norm bound as a hypothesis. -/
theorem exists_a32PrimitiveActualTowerCharacter (i : Fin 2) (w : S.chosenPlaces i) :
    ∃ ψ : AddChar (ResField w.val) ℂ, ψ.IsPrimitive ∧
      ∀ s : GL 𝔰.BesselIndex (ResField w.val),
        S.reducedChar (Pi.mulSingle i (Pi.mulSingle w
          (S.a32FullMiddleShear*s*(S.a32FullMiddleShear)⁻¹))) =
          if hs : hookGLReindex 𝔰.ϱ s ∈ unitriangular (leftBlockLevel hookBaseLevel) (ResField w.val) then
            (S.a32OrderedHookCharacter ψ ⟨hookGLReindex 𝔰.ϱ s,hs⟩ : ℂ) else 0 := by
  obtain ⟨ψ,hψ,hchar⟩ := S.exists_a32PrimitiveActualNormalizedHookCharacter i w
  refine ⟨ψ,hψ,fun s => ?_⟩
  rw [hchar]
  by_cases hs : s ∈ unitriangular BesselIndex.level (ResField w.val)
  · have ht := (hookGLReindex_mem_iff 𝔰.ϱ s).mpr hs
    rw [ite_eq_left hs,dite_eq_left ht,S.a32OrderedHookCharacter_apply ψ s hs]
  · have ht : hookGLReindex 𝔰.ϱ s ∉ unitriangular (leftBlockLevel hookBaseLevel) (ResField w.val) :=
      fun h => hs ((hookGLReindex_mem_iff 𝔰.ϱ s).mp h)
    rw [ite_eq_right hs,dite_eq_right ht]

end New.Filling
