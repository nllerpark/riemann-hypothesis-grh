-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.OrbitalGeometry.OrbitalFixer
import OrbitalMasses.Nonvanishing.ZetaEndpoints

noncomputable section
namespace New.Filling
open NumberField Matrix Finset Fintype Floors Subgroup IntegralPlace MeasureTheory PlaceData
open scoped ENNReal Classical
set_option maxHeartbeats 3000000

variable {E : Type} {𝔰 : Shape} [Field E] [CMType E] {S : Filling E 𝔰}
  {T : Finset (FinPlace E)} [fT : T.StarStable]
  (J : Finset (S.chosenPlaces 0)) (d : ∀ w : S.chosenPlaces 0, S.FrameVector w)

/-- Each chosen conjugate pair has a separate fiber. All other places share the remaining fiber. -/
def selectedPairBlock (w : FinPlace E) : Option J := (exists_option_eq_some_iff J w).choose

theorem selectedPairBlock_spec (w : FinPlace E) (s : J) :
    selectedPairBlock J w = some s ↔ w = s ∨ star w = s := (exists_option_eq_some_iff J w).choose_spec s

instance selectedPairBlock_stable (i : Option J) : (placeFiber T (selectedPairBlock J) i).StarStable := by
  have hs (w : FinPlace E) : selectedPairBlock J (star w) = selectedPairBlock J w :=
    Option.ext fun s ↦ by rw [selectedPairBlock_spec,selectedPairBlock_spec]; simp [or_comm]
  exact ⟨by simp +contextual [fT.out,hs]⟩

abbrev selectedPairFiber (i : Option J) := placeFiber T (selectedPairBlock J) i

def selectedPairGroup (T : Finset (FinPlace E)) [T.StarStable] (i : Option J) :
    Subgroup (S.latticeMiddle (LocProd (selectedPairFiber (T:=T) J i))).G :=
  (((i.elim ⊤ fun w ↦ S.vectorFixer w.val (d w.val)) : Subgroup S.ResidueGL).comap S.reduction).map
    (S.integralProjection (selectedPairFiber (T:=T) J i))

theorem selectedPairGroup_none [WeilData E] [IntegralPlace (LocProd (selectedPairFiber (T:=T) J none))] :
    selectedPairGroup J d T none = S.integralGroupAt (selectedPairFiber (T:=T) J none) := by
  simp only [selectedPairGroup,Option.elim_none,Subgroup.comap_top,Subgroup.map_top]
  exact range_toPlaces_latticeStabilizer


omit fT in
private theorem selected_mem (hT : S.ideleM⁻¹.val ∈ integralOff T) (w : J) : (w.val : FinPlace E) ∈ selectedPairFiber (T:=T) J (some w) := by
  change _ ∈ (T.filter _)
  exact Finset.mem_filter.mpr ⟨mem_of_inv_ideleM_mem_integralOff hT w.val,(selectedPairBlock_spec J _ w).2 (.inl rfl)⟩

variable [P : IntegralPlace (LocProd T)]
  {F : PlaceData (Fin (𝔰.k - (6*𝔰.ϱ+13))) (S.latticeMiddle (LocProd T)) (𝔰.ϱ+1+2*𝔰.ϱ+5)}
  [∀ i : Option J, IntegralPlace (LocProd (selectedPairFiber (T:=T) J i))]
  {F' : ∀ i : Option J, PlaceData (Fin (𝔰.k - (6*𝔰.ϱ+13))) (S.latticeMiddle (LocProd (selectedPairFiber (T:=T) J i)))
    (𝔰.ϱ+1+2*𝔰.ϱ+5)}
  (h : S.IsFillingData T F) (h' : ∀ i, S.IsFillingData (selectedPairFiber (T:=T) J i) (F' i))
  (hT : S.ideleM⁻¹.val ∈ integralOff T)


variable [WeilData E]

include h h' hT in
/-- Exact subgroup equality, including the orientation bit of each actual frame direction. -/
theorem IsFillingData.leastFixer_eq_selectedPairProduct :
    (h.leastFixerGroup J d hT).val =
      (Subgroup.pi Set.univ (selectedPairGroup J d T)).comap (S.toFibers T (selectedPairBlock J)) := by
  let K := S.integralGroupAt T
  let p := S.integralProjection T
  let Q := (Subgroup.pi Set.univ (selectedPairGroup J d T)).comap (S.toFibers T (selectedPairBlock J))
  have hq : Q ≤ K := by
    have hk : K = (Subgroup.pi Set.univ fun i : Option J ↦ S.integralGroupAt (selectedPairFiber (T:=T) J i)).comap
        (S.toFibers T (selectedPairBlock J)) := by
      unfold K integralGroupAt
      rw [unitaryLevel_eq_comap_toFibers (selectedPairBlock J)]
      simp only [map_one,selectedPairFiber]
    rw [hk]
    intro x hx i hi
    have hy := hx i hi
    cases i with
    | none => simpa only [selectedPairGroup_none] using hy
    | some w => exact ((h' (some w)).canonicalPairFixer_between w.val (d w.val) (selected_mem J hT w)).2 hy
  have hp : p.range = K := range_toPlaces_latticeStabilizer
  apply le_antisymm
  · rintro x ⟨k,hk,rfl⟩ i _
    change S.toPlaces (selectedPairFiber (T:=T) J i) k.val ∈ selectedPairGroup J d T i
    refine ⟨k,?_,rfl⟩
    cases i with
    | none => exact Subgroup.mem_top _
    | some w => exact mem_fixer.1 hk w.val w.prop
  · intro x hx
    obtain ⟨k,rfl⟩ := hp.ge (hq hx)
    refine ⟨k,mem_fixer.2 (fun w hw ↦ ?_),rfl⟩
    let v : J := ⟨w,hw⟩
    have hp' := hx (some v) (by simp)
    change k ∈ (S.canonicalPairFixer (selectedPairFiber (T:=T) J (some v)) w (d w)).comap
      (S.integralProjection (selectedPairFiber (T:=T) J (some v))) at hp'
    rw [(h' (some v)).canonicalPairFixer_comap w (d w) (selected_mem J hT v)] at hp'
    exact hp'

variable [S.IsAdmissible]

include h h' hT in
/-- The unselected complement contributes the identical two factors to both sides.
Only the selected places carry a price, uniformly in the mass of the complement. -/
theorem IsFillingData.relative_from_selected_pair_scalars
    (hc : ∀ w : J, let i : Option J := some w
      (F' i).massIntegral (S.canonicalPairFixer (selectedPairFiber (T:=T) J i) w.val (d w.val)) *
        ((S.levelPrime 0^𝔰.r-1:ℕ):ℝ≥0∞) * (ENNReal.ofReal (S.b^(6*𝔰.k))*4) ≤
        (F' i).massIntegral (S.integralGroupAt (selectedPairFiber (T:=T) J i))) :
    let Z := (h.leastFixerGroup J d hT).val
    let K := S.integralGroupAt T
    F.massIntegral Z * F.groupMeasure K * ENNReal.ofReal (S.b^(6*𝔰.k))^J.card * 4^J.card ≤
      F.massIntegral K * F.groupMeasure Z := by
  classical
  let B := ENNReal.ofReal (S.b^(6*𝔰.k))
  let Ki := fun i : Option J ↦ S.integralGroupAt (selectedPairFiber (T:=T) J i)
  let cost := fun i : Option J ↦ i.elim (1:ℝ≥0∞) (fun _ ↦ B*4)
  have hi (i : Option J) : (F' i).massIntegral (selectedPairGroup J d T i) * (F' i).groupMeasure (Ki i) * cost i ≤
      (F' i).massIntegral (Ki i) * (F' i).groupMeasure (selectedPairGroup J d T i) := by
    cases i with
    | none => simp [cost,Ki,selectedPairGroup_none]
    | some w =>
      exact ((h' (some w)).canonicalPairFixer_relative_iff w.val (d w.val) (selected_mem J hT w) (B*4)).2 (hc w)
  have hh := h.massIntegral_pi_mul_le (selectedPairBlock J) h' hi
  have hk : (Subgroup.pi Set.univ Ki).comap (S.toFibers T (selectedPairBlock J)) = S.integralGroupAt T := by
    symm
    unfold Ki integralGroupAt
    rw [unitaryLevel_eq_comap_toFibers (selectedPairBlock J)]
    simp only [map_one,selectedPairFiber]
  rw [hk, ←h.leastFixer_eq_selectedPairProduct J d h' hT] at hh
  simpa [cost,mul_pow,B,mul_assoc] using hh
end New.Filling
