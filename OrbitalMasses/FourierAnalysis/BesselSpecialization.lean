-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.FourierAnalysis.BesselTail

noncomputable section
open Finset Matrix New New.Filling New.Shape Function NumberField
open scoped Classical
namespace TrackA39.BesselTail

/-- A kernel relation with a unit coordinate in an extension ring survives
specialization of the integral matrix at any residue map. -/
private theorem specializes {O A k I J : Type*} [CommRing O] [CommRing A] [Field k]
    [Fintype I] [Fintype J] (inc : O →+* A) (hinj : Injective inc)
    (red : O →+* k) (hsur : Surjective red) (X : Matrix I J O) (v : J → A)
    (hx : X.map inc *ᵥ v = 0) {j : J} (hj : IsUnit (v j)) :
    ∃ u : J → k, u ≠ 0 ∧ X.map red *ᵥ u = 0 := by
  classical
  by_contra! h
  let Y := X.map red
  have inj : Y.toLin'.ker = ⊥ := LinearMap.ker_eq_bot'.mpr fun u hu ↦
    by_contra fun hne ↦ h u hne hu
  obtain ⟨L,hL⟩ := Y.toLin'.exists_leftInverse_of_injective inj
  let B := LinearMap.toMatrix' L
  have hB : B*Y = 1 := by simpa only [B,LinearMap.toMatrix'_comp,LinearMap.toMatrix'_toLin',LinearMap.toMatrix'_id] using congrArg LinearMap.toMatrix' hL
  let lift := surjInv hsur
  let C := B.map lift
  have hC : C.map red = B := by ext i j; exact surjInv_eq hsur _
  have hdetA : ((C*X).map inc).det = 0 := by
    apply det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors (i:=j) (v:=v) _ hj.mem_nonZeroDivisors
    rw [Matrix.map_mul, ← mulVec_mulVec, hx, mulVec_zero]
  have hd : (C*X).det=0 := hinj (by simpa [RingHom.map_det] using hdetA)
  have hdetk : ((C*X).map red).det = 0 := by simp only [← RingHom.mapMatrix_apply, ← RingHom.map_det,hd,map_zero]
  rw [Matrix.map_mul,hC,show X.map red = Y from rfl,hB,det_one] at hdetk
  exact one_ne_zero hdetk

variable {E : Type} [Field E] [CMType E]
    {𝔰 : Shape} {S : Filling E 𝔰}

/-- A singular rational term physically above this residue forces a primal
or dual meeting at *every* oriented level site. -/
theorem singular_meets_all {s : S.ResidueGL} {c c' : S.Classes} {γ : S.G E}
    (hγ : γ ∈ S.termsOver c s c') (hd : S.termDisc γ = 0)
    (w : (Σ i : Fin 2, S.chosenPlaces i) × Bool) : S.MeetsAt s w := by
  classical
  obtain ⟨k,rfl,hk⟩ := hγ
  obtain ⟨x,y,hy,hxy⟩ := termDisc_eq_zero_iff_exists.mp hd
  let v := x ⊕ᵥ -y
  have hrel : framePair γ *ᵥ v = 0 := by rw [show v = x ⊕ᵥ -y from rfl,fromCols_mulVec_sumElim,mulVec_neg,hxy,add_neg_cancel]
  let inc := (Ô E).subtype
  let emb := algebraMap E (𝔸f E)
  let X := framePair k.val
  let Z : Matrix _ _ (Ô E) := fun i j ↦ ⟨X i j, isIntMatrix_framePair k.prop.isIntMatrix i j⟩
  have hZ : Z.map inc = X := rfl
  have htrans : X = S.classCoord c * finAdeleMatrix (framePair γ) := by
    dsimp only [X]
    rw [hk, classCoord_mul_framePair]
  have hrel' : Z.map inc *ᵥ (emb ∘ v) = 0 := by
    rw [hZ,htrans,←mulVec_mulVec]
    change S.classCoord c *ᵥ (framePair γ).map emb *ᵥ (emb ∘ v) = 0
    have he : (framePair γ).map emb *ᵥ (emb ∘ v) = 0 := by
      funext i
      rw [← emb.map_mulVec, hrel]
      exact map_zero emb
    rw [he,mulVec_zero]
  obtain ⟨j,hj⟩ : ∃ j, y j ≠ 0 := Function.ne_iff.mp hy
  have hunit : IsUnit ((emb ∘ v) (Sum.inr j)) := (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr hj)).map emb
  let red := S.reduceAboveM w
  obtain ⟨lift, _,hr,_⟩ := S.exists_lift_reduceAboveM_eq w
  obtain ⟨u,hu,hker⟩ := specializes inc Subtype.val_injective red (fun t ↦ ⟨lift t,hr t⟩) Z
      (emb ∘ v) hrel' hunit
  have hred : Z.map red =
      (frameImage (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex _)).fromCols
      (frameImage (S.actionAt (S.reduction k) w)) := by
    rw [actionAt_reduction]
    ext a (b|b)
    · change red ⟨(1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (𝔸f E)) a (𝔰.besselFrame b),_⟩ =
        (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex _) a (𝔰.besselFrame b)
      by_cases hah : a=𝔰.besselFrame b
      · simp only [Matrix.one_apply,hah,ite_true]
        exact map_one red
      · simp only [Matrix.one_apply,hah,ite_false]
        exact map_zero red
    · rfl
  rw [hred,fromCols_mulVec] at hker
  have he : frameImage 1 *ᵥ u ∘ Sum.inl =
      frameImage (S.actionAt (S.reduction k) w) *ᵥ (- (u ∘ Sum.inr)) := by
    rw [mulVec_neg]
    exact eq_neg_of_add_eq_zero_left hker
  refine ⟨u ∘ Sum.inl, -(u ∘ Sum.inr), ?_, he⟩
  intro hu0
  have hker' : (S.actionAt (S.reduction k) w) *ᵥ frameImage 1 *ᵥ (u ∘ Sum.inr) = 0 := by
    rwa [hu0,mulVec_zero,zero_add,frameImage_mulVec] at hker
  have hinv : IsUnit (S.actionAt (S.reduction k) w) := by
    cases w with | mk q b =>
      cases b <;> exact Units.isUnit _
  have hf : frameImage 1 *ᵥ (u ∘ Sum.inr) = 0 :=
    (mulVec_injective_of_isUnit hinv) (by simpa using hker')
  have hu1 : u ∘ Sum.inr = 0 := by
    funext j
    simpa [frameImage,Matrix.mulVec,dotProduct,Matrix.one_apply,besselFrame_injective.eq_iff]
      using congrFun hf (𝔰.besselFrame j)
  exact hu (funext fun t ↦ by cases t with | inl j => exact congrFun hu0 j | inr j => exact congrFun hu1 j)

def fullMeet (S : Filling E 𝔰) : ℕ :=
  ∏ p : (Σ i : Fin 2, S.chosenPlaces i) × Bool, S.levelPrime p.1.fst

theorem singular_full_meet {s : S.ResidueGL} {c c' : S.Classes} {γ : S.G E}
    (hγ : γ ∈ S.termsOver c s c') (hd : S.termDisc γ = 0) : S.meetNorm s = fullMeet S := by
  classical
  simp [meetNorm,fullMeet,singular_meets_all hγ hd]


/-- Every contributing term at an incompletely meeting residue is
nonsingular before any full or cut amplitude is summed. -/
theorem amplitude_nonsingular {s : S.ResidueGL} (hl : S.meetNorm s < fullMeet S)
    (side : FullOrCut) (c c' : S.Classes) :
    S.amplitudeSum side Set.univ c s c' =
      S.amplitudeSum side {γ : S.G E | S.termDisc γ ≠ 0} c s c' := by
  have H : S.termsOver c s c' ⊆ {γ : S.G E | S.termDisc γ ≠ 0} := fun γ hγ hzero ↦
    hl.ne (singular_full_meet hγ hzero)
  exact tsum_congr_set_coe _ ((Set.univ_inter _).trans (Set.inter_eq_right.mpr H).symm)

open TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data
attribute [local instance 2000] TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.instIsAdmissibleEFilling
attribute [local instance low] Fintype.ofFinite
variable {P : Parameters} (D : Data P)

def nonsingularMass (s : D.filling.ResidueGL) : ℝ :=
  D.filling.secondMoment (D.filling.amplitudeSum .full {γ | D.filling.termDisc γ ≠ 0}) {s}

/-- Actual physical weighted sum on the surviving residues, with the
singular rational branch removed before either amplitude or squaring. -/
theorem physical_nonsingular {s : D.filling.ResidueGL}
    (hs : D.filling.meetNorm s < fullMeet D.filling) : residueWeight D s = nonsingularMass D s := by
  classical
  rw [(show residueWeight D s = D.filling.secondMoment (D.filling.amplitudeSum .full Set.univ) {s} from
    (hasAmplitudeBlocks_scaledPoincare D).hilbertSchmidtNorm_sq_eq_secondMoment s)]
  unfold nonsingularMass
  simp [secondMoment,sum_filter,amplitude_nonsingular hs]

end TrackA39.BesselTail
