-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Determinants.StructuralActualAdjoint
import New.A31.ShellOrbit

/-! The full left and right hook-chain phase of the actual recovered Bessel
character.  The middle junction uses the original lattice Gram column. -/
noncomputable section
namespace New.Filling
open NumberField Matrix Floors Finset
open scoped Classical BigOperators
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)
variable {K : Type} [Field K]

/-- Right adjacent chain, with its actual middle Gram functional at the junction. -/
def a32RightRoot (s : GL 𝔰.BesselIndex K) : K :=
  ∑ a : Fin 𝔰.ϱ,
    if h : a.val+1 < 𝔰.ϱ then s (eStar ⟨a.val+1,h⟩) (eStar a)
    else ∑ t : 𝔰.MiddleIndex,
      s (Sum.inr (Sum.inl t)) (eStar a) * S.latticeMiddle K t (Sum.inr ())

theorem a32LeftRoot_invAdjoint (s : GL 𝔰.BesselIndex K)
    (hs : s ∈ unitriangular BesselIndex.level K) :
    a32LeftRoot (S.invAdjoint s) = -S.a32RightRoot s := by
  unfold a32LeftRoot a32RightRoot
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Shape.besselFrame, Fin.snoc_castSucc]
  by_cases ha : a.val+1 < 𝔰.ϱ
  · rw [dite_eq_left ha]
    have heq : a.succ = (⟨a.val+1,ha⟩ : Fin 𝔰.ϱ).castSucc := Fin.ext rfl
    rw [heq, Fin.snoc_castSucc]
    exact S.a32InvAdjoint_adjacent_left s hs a ⟨a.val+1,ha⟩ rfl
  · rw [dite_eq_right ha]
    have heq : a.succ = Fin.last 𝔰.ϱ := Fin.ext (by simp; omega)
    rw [heq, Fin.snoc_last]
    exact S.a32InvAdjoint_terminal s hs a (by omega) (Sum.inr ())

/-- The actual one-site character is exactly the full two-sided hook phase. -/
theorem exists_a32PrimitiveActualHookCharacter (i : Fin 2) (w : S.chosenPlaces i) :
    ∃ ψ : AddChar (ResField w.val) ℂ, ψ.IsPrimitive ∧
      ∀ s : GL 𝔰.BesselIndex (ResField w.val),
        S.reducedChar (Pi.mulSingle i (Pi.mulSingle w s)) =
          if s ∈ unitriangular BesselIndex.level (ResField w.val) then
            ψ (a32LeftRoot s + S.a32RightRoot s) else 0 := by
  obtain ⟨ψ,hψ,hchar⟩ := S.exists_a32PrimitiveActualLocalCharacter i w
  refine ⟨ψ,hψ,fun s => ?_⟩
  rw [hchar]
  split_ifs with hs
  · rw [S.a32LeftRoot_invAdjoint s hs, sub_neg_eq_add]
  · rfl

end New.Filling
