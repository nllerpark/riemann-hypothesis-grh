-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.OrbitalGeometry.OrbitalSelected
import OrbitalMasses.Nonvanishing.OrbitalEndpoints

noncomputable section
namespace New.Filling
open NumberField Finset Floors IntegralPlace MeasureTheory PlaceData
open scoped ENNReal Classical
set_option maxHeartbeats 2000000

variable {E : Type} {𝔰 : Shape} [Field E] [CMType E]

/-- A local price only at a chosen split conjugate pair, in either frame orientation.
A star-stable T containing w and contained in the pair is the entire pair. -/
def SelectedPairPrices (S : Filling E 𝔰) : Prop :=
  ∀ (w : S.chosenPlaces 0) (d : S.FrameVector w) {T : Finset (FinPlace E)} [T.StarStable]
    {_P : IntegralPlace (LocProd T)}
    {F : PlaceData (Fin (𝔰.k - (6*𝔰.ϱ+13))) (S.latticeMiddle (LocProd T)) (𝔰.ϱ+1+2*𝔰.ϱ+5)},
    (w : FinPlace E) ∈ T → (∀ v ∈ T, v = w ∨ star v = w) → S.IsFillingData T F →
    F.massIntegral (S.canonicalPairFixer T w d) * ((S.levelPrime 0^𝔰.r-1 : ℕ) : ℝ≥0∞) *
      (ENNReal.ofReal (S.b^(6*𝔰.k))*4) ≤ F.massIntegral (S.integralGroupAt T)

variable [WeilData E] {S : Filling E 𝔰} [S.IsAdmissible]

/-- The least simultaneous fixer meets the original relative price if its actual
single-pair integrals satisfy SelectedPairPrices. The geometric fiber data are constructed. -/
theorem IsFillingData.relative_leastFixer_of_selectedPairPrices (prices : S.SelectedPairPrices)
    {T : Finset (FinPlace E)} [T.StarStable] {_P : IntegralPlace (LocProd T)}
    {F : PlaceData (Fin (𝔰.k - (6*𝔰.ϱ+13))) (S.latticeMiddle (LocProd T)) (𝔰.ϱ+1+2*𝔰.ϱ+5)}
    (h : S.IsFillingData T F) (J : Finset (S.chosenPlaces 0)) (d : ∀ w, S.FrameVector w)
    (hT : S.ideleM⁻¹.val ∈ integralOff T) :
    let Z := (h.leastFixerGroup J d hT).val
    let K := S.integralGroupAt T
    F.massIntegral Z * F.groupMeasure K * ENNReal.ofReal (S.b^(6*𝔰.k))^J.card * 4^J.card ≤
      F.massIntegral K * F.groupMeasure Z := by
  classical
  have hs (i : Option J) := TrackA34.Repriced.New.Filling.exists_isFillingData (S:=S)
    (selectedPairFiber (T:=T) J i)
  choose P' F' h' using hs
  apply h.relative_from_selected_pair_scalars J d h' hT
  intro w
  apply prices w.val (d w.val) _ _ (h' (some w))
  · exact Finset.mem_filter.mpr ⟨mem_of_inv_ideleM_mem_integralOff hT w.val,
      (selectedPairBlock_spec J _ w).2 (.inl rfl)⟩
  · intro v hv
    exact (selectedPairBlock_spec J v w).1 (Finset.mem_filter.mp hv).2


end New.Filling
