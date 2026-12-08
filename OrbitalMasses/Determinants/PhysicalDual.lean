-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.FourierAnalysis.KrylovFullSpine

noncomputable section
namespace New.Filling
open NumberField Matrix Module Floors IsHermitianUnit A32.StructuralFinite A32.AnalyticConjugacyTransfer
open scoped Classical
attribute [local instance low] Fintype.ofFinite
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)
set_option maxHeartbeats 1600000

theorem a42InvAdjoint_involutive {K : Type} [Field K] :
    Function.Involutive (S.invAdjoint (F:=K)) := by
  intro s
  let := starRingOfComm (R:=K)
  apply Units.ext
  apply (isUnit (J:=(S.latticeMiddle K).splitGram)).mul_left_cancel
  rw [S.a32Gram_mul_invAdjoint]
  have ht := congrArg Matrix.transpose (S.a32Gram_mul_invAdjoint s⁻¹)
  simpa only [transpose_mul, map_inv, inv_inv, transpose_transpose, S.transpose_splitGram] using ht

theorem a42InvAdjoint_mem {K : Type} [Field K] (s : GL 𝔰.BesselIndex K) :
    S.invAdjoint s ∈ unitriangular BesselIndex.level K ↔ s ∈ unitriangular BesselIndex.level K := by
  let := starRingOfComm (R:=K)
  have keep (u : GL 𝔰.BesselIndex K) (hu : u ∈ unitriangular BesselIndex.level K) :
      S.invAdjoint u ∈ unitriangular BesselIndex.level K := by
    let J := (S.latticeMiddle K).splitGram
    obtain ⟨v,hv,huv⟩ := New.exists_invAdjoint_unitriangular (T:=S.latticeMiddle K) isUnit hu
    have eq : (S.invAdjoint u).val = v := by
      apply (IsUnit.mul (u.val.isUnit_transpose.mpr u.isUnit) (isUnit (J:=J))).mul_left_cancel
      rw [mul_assoc,S.a32Gram_mul_invAdjoint,←mul_assoc,←transpose_mul,Units.inv_mul,transpose_one,one_mul]
      exact hv.symm
    intro i j hij
    simpa [eq] using huv i j hij
  exact ⟨fun h ↦ S.a42InvAdjoint_involutive s ▸ keep _ h, keep s⟩

theorem a42ReducedChar_invAdjoint (i : Fin 2) (w : S.chosenPlaces i)
    (s : GL 𝔰.BesselIndex (ResField w.val)) :
    S.reducedChar (Pi.mulSingle i (Pi.mulSingle w (S.invAdjoint s))) =
      star (S.reducedChar (Pi.mulSingle i (Pi.mulSingle w s))) := by
  obtain ⟨ψ,_,hχ⟩ := S.exists_a32PrimitiveActualLocalCharacter i w
  rw [hχ,hχ,S.a42InvAdjoint_mem,S.a42InvAdjoint_involutive]
  split_ifs
  · rw [show a32LeftRoot (S.invAdjoint s)-a32LeftRoot s =
      -(a32LeftRoot s-a32LeftRoot (S.invAdjoint s)) by abel, AddChar.map_neg_eq_inv]
    simpa only [AddChar.inv_apply',starRingEnd_apply] using
      (AddChar.starComp_apply (R:=ResField w.val) (φ:=ψ) (CharP.char_is_prime (ResField w.val) _).pos
        (a32LeftRoot s-a32LeftRoot (S.invAdjoint s))).symm
  · simp

/-- Conjugating the true subgroup through the original inverse adjoint preserves
the original finite energy for every subgroup, including all frame positions. -/
theorem a42DualSubgroupEnergy (i : Fin 2) (w : S.chosenPlaces i)
    (H : Subgroup (GL 𝔰.BesselIndex (ResField w.val))) :
    let A := S.invAdjoint (F:=ResField w.val)
    let f := fun s : GL 𝔰.BesselIndex (ResField w.val) ↦ S.reducedChar (Pi.mulSingle i (Pi.mulSingle w s))
    countingEnergy (conjugacyAverage (H.comap A.toMonoidHom) f) = countingEnergy (conjugacyAverage H f) := by
  intro A f
  let g := fun x ↦ star (f x)
  have hmap : (H.comap A.toMonoidHom).map A.toMonoidHom = H := Subgroup.map_comap_eq_self_of_surjective A.surjective _
  have hinv (x) : A.symm x = A x := A.injective ((A.apply_symm_apply x).trans (S.a42InvAdjoint_involutive x).symm)
  have hf : f ∘ A.symm = g := funext fun x ↦ by
    change f (A.symm x) = star (f x)
    rw [hinv]; exact S.a42ReducedChar_invAdjoint i w x
  rw [TrackA42.MatrixFourier.reindex_subgroup_energy A,hmap,hf]
  apply Finset.sum_congr rfl
  intro s _
  have avg : conjugacyAverage H g s = star (conjugacyAverage H f s) := by
    simp [conjugacyAverage,g]
  simp [avg]

theorem a42OrientedSubgroupEnergy (i : Fin 2) (w : S.chosenPlaces i)
    (H : Subgroup (GL 𝔰.BesselIndex (ResField w.val))) (eps : Bool) :
    let f := fun s : GL 𝔰.BesselIndex (ResField w.val) ↦ S.reducedChar (Pi.mulSingle i (Pi.mulSingle w s))
    countingEnergy (conjugacyAverage (H.comap (S.idOrInvAdjoint eps).toMonoidHom) f) =
      countingEnergy (conjugacyAverage H f) := by
  intro f
  cases eps
  · have e : H.comap (S.idOrInvAdjoint false).toMonoidHom = H := by ext x; rfl
    exact congrArg (fun L ↦ countingEnergy (conjugacyAverage L f)) e
  · exact S.a42DualSubgroupEnergy i w H

end New.Filling
