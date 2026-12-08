-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.FourierAnalysis.StructuralSinglePhase

/-! The actual one-site root tuple has precisely the two conjugate coordinates. -/
noncomputable section
namespace New.Filling
open NumberField Matrix Finset
open scoped Classical BigOperators
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

def a32LeftRoot {K : Type*} [CommRing K] (s : GL 𝔰.BesselIndex K) : K :=
  ∑ a : Fin 𝔰.ϱ, s (𝔰.besselFrame a.castSucc) (𝔰.besselFrame a.succ)

@[simp] theorem a32LeftRoot_one {K : Type*} [CommRing K] :
    a32LeftRoot (1 : GL 𝔰.BesselIndex K) = 0 := by
  apply Finset.sum_eq_zero
  intro a _
  exact Matrix.one_apply_ne (besselFrame_injective.ne a.castSucc_lt_succ.ne)

theorem a32RootTuple_single (i : Fin 2) (w : S.chosenPlaces i)
    (s : GL 𝔰.BesselIndex (ResField w.val)) :
    S.a32RootTuple (Pi.mulSingle i (Pi.mulSingle w s)) =
      Pi.single (⟨i,w⟩,false) (a32LeftRoot s) +
      Pi.single (⟨i,w⟩,true) (a32LeftRoot (S.invAdjoint s)) := by
  funext x
  obtain ⟨⟨j,v⟩,b⟩ := x
  change a32LeftRoot (S.idOrInvAdjoint b ((Pi.mulSingle i (Pi.mulSingle w s) : S.ResidueGL) j v)) = _
  by_cases hj : j=i
  · subst j
    by_cases hv : v=w
    · subst v
      cases b <;> simp [idOrInvAdjoint]
    · cases b <;> simp [idOrInvAdjoint, hv]
  · cases b <;> simp [idOrInvAdjoint, hj]

/-- The exact local phase is the left-root sum MINUS the inverse-adjoint
left-root sum. No character ratio or arithmetic estimate is involved. -/
theorem a32SingleRoot_phase (Ψ : AddChar S.A32ResidueRing ℂ)
    (hpull : ∀ r : Ô E, Ψ (S.a32ResidueMap r) =
      S.selfDualChar (S.ideleM⁻¹.val * (r : 𝔸f E)))
    (i : Fin 2) (w : S.chosenPlaces i) (s : GL 𝔰.BesselIndex (ResField w.val)) :
    Ψ (S.a32RootTuple (Pi.mulSingle i (Pi.mulSingle w s))) =
      A32.StructuralResidue.coordinateChar Ψ (⟨i,w⟩,false)
        (a32LeftRoot s - a32LeftRoot (S.invAdjoint s)) := by
  rw [S.a32RootTuple_single]
  exact S.a32PairedPhase_subtraction Ψ hpull _ _ _

end New.Filling
