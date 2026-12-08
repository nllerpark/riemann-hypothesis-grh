-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import New.Spanning.Frames.FixedLines
import Lib.General.Groups.IndexOfProduct

/-! The least simultaneous subgroup at the actual finite place set, with its relative index. -/
noncomputable section
namespace New.Filling
open NumberField Matrix Finset Fintype Floors Subgroup Pi IntegralPlace
open scoped Classical
variable {E : Type} {𝔰 : Shape} [Field E] [CMType E] [WeilData E]
variable {S : Filling E 𝔰} {T : Finset (FinPlace E)} [T.StarStable] [P : IntegralPlace (LocProd T)]
variable {F : PlaceData (Fin (𝔰.k - (6 * 𝔰.ϱ + 13))) (S.latticeMiddle (LocProd T))
  (𝔰.ϱ + 1 + 2 * 𝔰.ϱ + 5)}
variable (h : S.IsFillingData T F) (J : Finset (S.chosenPlaces 0))
  (d : ∀ w : S.chosenPlaces 0, S.FrameVector w)
  (hT : (↑S.ideleM⁻¹ : 𝔸f E) ∈ integralOff T)

private abbrev placeProjection := (S.toPlaces T).comp S.latticeStabilizer.subtype

omit [WeilData E] in
include h hT in
private theorem congruence_le_simultaneous :
    F.congruenceSubgroup.comap (placeProjection (S := S) (T := T)) ≤
      (S.fixer J d).comap S.reduction := by
  intro k hk
  apply mem_fixer.2
  intro w _
  have hw := h.reduction_eq_one (mem_of_inv_ideleM_mem_integralOff hT w) hk
  simp [vectorFixer, hw]

/-- Exact image of all the allowed global integral lifts, with no enlargement. -/
def IsFillingData.leastFixerGroup (h : S.IsFillingData T F) (J : Finset (S.chosenPlaces 0))
    (d : ∀ w : S.chosenPlaces 0, S.FrameVector w)
    (hT : (↑S.ideleM⁻¹ : 𝔸f E) ∈ integralOff T) : F.IntermediateGroup := by
  let p := placeProjection (S := S) (T := T)
  let H := (S.fixer J d).comap S.reduction
  have hr : p.range = unitaryLevel P.integers 1 (S.latticeMiddle (LocProd T)).splitGram :=
    range_toPlaces_latticeStabilizer
  refine ⟨H.map p, ?_, (H.map_le_range p).trans hr.le⟩
  have hc : F.congruenceSubgroup ≤ p.range := unitaryLevel_le_unitaryLevel_one.trans hr.ge
  rw [← map_comap_eq_self hc]
  exact map_mono (congruence_le_simultaneous h J d hT)

/-- Characterizes every candidate overgroup by actual fixer-lift containment. -/
theorem IsFillingData.leastFixerGroup_le_iff (Z : F.IntermediateGroup) :
    (h.leastFixerGroup J d hT).val ≤ Z.val ↔
      ∀ k : S.latticeStabilizer, S.reduction k ∈ S.fixer J d → S.toPlaces T k ∈ Z.val := by
  exact Subgroup.map_le_iff_le_comap


omit [WeilData E] in
/-- Independent restrictions on distinct residue components multiply their indices. -/
theorem simultaneous_fixer_index :
    (S.fixer J d).index = (S.levelPrime 0 ^ 𝔰.r - 1) ^ J.card := by
  classical
  let G (w : J) := GL 𝔰.BesselIndex (ResField (w.val : FinPlace E))
  let π : S.ResidueGL →* ∀ w : J, G w :=
    MonoidHom.mk' (fun s w ↦ S.idOrInvAdjoint (d w.val).1 (s 0 w.val)) (by intros; ext1; simp)
  let H (w : J) := MulAction.stabilizer (G w)
    (inclMatrix (ResField (w.val : FinPlace E)) 𝔰.besselFrame *ᵥ (d w.val).2.val)
  have hs : Function.Surjective π := by
    intro g
    let t (w : S.chosenPlaces 0) : GL 𝔰.BesselIndex (ResField (w : FinPlace E)) := if hw : w ∈ J then
      (S.idOrInvAdjoint (d w).1).symm (g ⟨w,hw⟩) else 1
    exact ⟨Pi.mulSingle 0 t, by funext w; simp [π, t, w.prop]⟩
  have hfix : S.fixer J d = (Subgroup.pi Set.univ H).comap π := by
    ext s
    simp only [mem_fixer, mem_comap, Subgroup.mem_pi, Set.mem_univ, forall_true_left]
    exact ⟨fun hs w ↦ hs w w.prop, fun hs w hw ↦ hs ⟨w,hw⟩⟩
  have hindex (w : J) : (H w).index = S.levelPrime 0 ^ 𝔰.r - 1 := by
    have hinj := inclMatrix_mulVecLin_injective ⟨𝔰.besselFrame, besselFrame_injective⟩
      (ResField (w.val : FinPlace E))
    have hn : inclMatrix (ResField (w.val : FinPlace E)) 𝔰.besselFrame *ᵥ (d w.val).2.val ≠ 0 := by
      simpa using hinj.ne (d w.val).2.prop
    dsimp only [H, G]
    rw [index_stabilizer_GL_vector hn, card_resField_eq_levelPrime]
  rw [hfix, index_comap_of_surjective _ hs, Seesaw.index_pi_univ]
  simp [hindex]


end New.Filling
