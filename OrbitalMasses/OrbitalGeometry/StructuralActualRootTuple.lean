-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.FourierAnalysis.StructuralActualPhase

/-! Exact expression of the actual lifted unipotent phase on residue root data.
This precedes the adjacent-block hook normalization. -/
noncomputable section
namespace New.Filling
open NumberField Matrix Finset
open scoped Classical BigOperators
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

def a32RootTuple (s : S.ResidueGL) : S.A32ResidueRing := fun x =>
  ∑ a : Fin 𝔰.ϱ, S.idOrInvAdjoint x.2 (s x.1.1 x.1.2)
    (𝔰.besselFrame a.castSucc) (𝔰.besselFrame a.succ)

def a32IntegralRootSum (k : S.latticeStabilizer) : Ô E :=
  ∑ a : Fin 𝔰.ϱ, intGL.toMatrix ⟨k,k.2⟩
    (𝔰.besselFrame a.castSucc) (𝔰.besselFrame a.succ)

theorem a32IntegralRootSum_val (k : S.latticeStabilizer) :
    (S.a32IntegralRootSum k : 𝔸f E) = simpleRootSum k.val := by
  simp [a32IntegralRootSum, simpleRootSum, intGL.toMatrix]

theorem a32RootTuple_reduction (k : S.latticeStabilizer) :
    S.a32ResidueMap (S.a32IntegralRootSum k) = S.a32RootTuple (S.reduction k) := by
  ext x
  obtain ⟨⟨i,w⟩,b⟩ := x
  change S.reduceAboveM (⟨i,w⟩,b) (S.a32IntegralRootSum k) = _
  simp only [a32IntegralRootSum, map_sum, a32RootTuple]
  apply Finset.sum_congr rfl
  intro a _
  have h := congrArg (fun g : GL 𝔰.BesselIndex (ResField w.val) =>
    g (𝔰.besselFrame a.castSucc) (𝔰.besselFrame a.succ))
    (S.intGL_map_reduceAboveM k i w b)
  exact h

/-- Exact character formula for each actual integral lift. This uses no
arithmetic unfolding or estimate. -/
theorem a32UnipotentChar_rootTuple (Ψ : AddChar S.A32ResidueRing ℂ)
    (hpull : ∀ r : Ô E, Ψ (S.a32ResidueMap r) =
      S.selfDualChar (S.ideleM⁻¹.val * (r : 𝔸f E))) (k : S.latticeStabilizer) :
    S.unipotentChar k.val = Ψ (S.a32RootTuple (S.reduction k)) := by
  rw [← S.a32RootTuple_reduction, hpull, S.a32IntegralRootSum_val]
  rfl

end New.Filling
