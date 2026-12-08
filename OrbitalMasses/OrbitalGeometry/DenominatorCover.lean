-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
/-
Adapted material and project-specific additions.
Upstream proof: Levent Alpöge. Readable edition: Copyright 2026 Anthropic, PBC.
Modifications and original contributions: Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
Source details and retained third-party credits: FILE_PROVENANCE_MANIFEST.tsv and ATTRIBUTION.md.
-/
import OrbitalMasses.FourierAnalysis.KrylovSelectedPrice
import OrbitalMasses.Arithmetic.IndependentSieve
import OrbitalMasses.Arithmetic.SquareSieve

noncomputable section
open MeasureTheory Real Finset Matrix Filter Fintype RingHom Complex
namespace New.Filling.A43Cover
open Floors
set_option maxHeartbeats 2000000
open scoped ENNReal

/-- A single compatible finite-place filling suffices. The selected denominator
cover may depend on the filling. It is common to every fixer and every rank block. -/
def Priced {E : Type} {𝔰 : Shape} [Field E] [CMType E] [WeilData E]
    (S : Filling E 𝔰) [S.IsAdmissible] : Prop :=
  ∃ T : Finset (FinPlace E), ∃ _ : T.StarStable,
    (∀ t ∈ S.entrySet, t.val ∈ ratIntegralOff T ∧ t⁻¹.val ∈ ratIntegralOff T) ∧
    Fact (S.ideleM⁻¹.val ∈ integralOff T) ∧
    S.latticeBasis ∈ intGL 𝔰.BesselIndex (integralOff T) ∧ (S.N:E)⁻¹ ∈ ratIntegralOff T ∧
    ∃ (_ : IntegralPlace (LocProd T)) (F : PlaceData (Fin (𝔰.k-(6*𝔰.ϱ+13)))
        (S.latticeMiddle (LocProd T)) (𝔰.ϱ+1+2*𝔰.ϱ+5)), S.IsFillingData T F ∧
      F.massIntegral (S.integralGroupAt T) ≤ F.groupMeasure (S.integralGroupAt T) *
        F.groupMeasure F.congruenceSubgroup * ENNReal.ofReal (1+S.b⁻¹^6)

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰} [WeilData E]

theorem of_exact_complement [S.IsAdmissible] (tail : TrackA39.OrbitalRelative.ExactComplement S) : Priced S := by
  obtain ⟨T,hStar,hentry,hm,hbasis,hN⟩ := S.exists_places_integralOff S.entrySet
  obtain ⟨P,F,h⟩ := TrackA34.Repriced.New.Filling.exists_isFillingData (S:=S) T
  let d : ∀ w : S.chosenPlaces 0, S.FrameVector w := fun w ↦
    ⟨false,⟨fun _ ↦ 1, fun hz ↦ (one_ne_zero : (1:ResField w.val)≠0) (congrFun hz 0)⟩⟩
  exact ⟨T,hStar,hentry,hm,hbasis,hN,P,F,h,(TrackA39.OrbitalRelative.absolute_price_iff h d).2 (tail h hm.out)⟩

private theorem sum_at_cover [S.IsAdmissible] (Sg : Finset (S.chosenPlaces 0))
    (D : ∀ w : S.chosenPlaces 0, S.FrameVector w) {ι : Type} [Fintype ι] {c c' : ι → S.Classes}
    {σ : ι → S.G E} {n : ι → S.latticeStabilizer} {t : ι → Eˣ}
    (h_inj : (fun i : ι ↦ (c i, c' i, S.reduction (n i), σ i)).Injective)
    (hσ : ∀ i : ι, σ i ∈ Shape.Form.floorGroup 𝔰.ϱ)
    (h_tail : ∀ i : ι, S.frameProducts (σ i) 𝔰.top 𝔰.top = t i)
    (h_large : ∀ (i : ι) (v : NumberField.InfinitePlace E), S.N ^ 2 < ‖Φ v (t i).val‖ ^ 2)
    (hn_fix : ∀ i : ι, S.reduction (n i) ∈ S.fixer Sg D)
    {T₀ : Finset Eˣ} (ht : ∀ i : ι, t i ∈ T₀) {T : Finset (FinPlace E)} [T.StarStable]
    (hT₀ : ∀ x ∈ T₀, x.val ∈ ratIntegralOff T ∧ x⁻¹.val ∈ ratIntegralOff T)
    [hT_M : Fact (S.ideleM⁻¹.val ∈ integralOff T)]
    (hT_basis : S.latticeBasis ∈ intGL 𝔰.BesselIndex (integralOff T))
    (hT_N : (S.N : E)⁻¹ ∈ ratIntegralOff T)
    (h_off : ∀ i : ι, S.IsIntegralOff T (S.translateByClassReps (c i) (c' i) (σ i)))
    [P : IntegralPlace (LocProd T)] {G : PlaceData (Fin (𝔰.k-(6*𝔰.ϱ+13)))
      (S.latticeMiddle (LocProd T)) (𝔰.ϱ+1+2*𝔰.ϱ+5)}
    (hG : S.IsFillingData T G)
    (absPrice : G.massIntegral (S.integralGroupAt T) ≤ G.groupMeasure (S.integralGroupAt T) *
      G.groupMeasure G.congruenceSubgroup * ENNReal.ofReal (1+S.b⁻¹^6)) :
    ∑ i : ι, ‖∑ p : Fin 𝔰.ϱ → T₀, S.cosetAmplitude .cut (c i) (S.reduction (n i)) (c' i)
        (Floors.FloorGroups.weylElem 𝔰.ϱ (padTuple (fun a : Fin 𝔰.ϱ ↦ (p a).val) (t i)) *
          σ i)‖ ^ 2 ≤
      (1 + (20000001/10000000:ℝ)*(S.b ^ 6)⁻¹) * (S.b ^ (6 * 𝔰.k))⁻¹ ^ #Sg * S.mainSecondMoment *
        S.unipotentCovolume ^ 2 := by
  classical
  -- Siegel's step bounds the sum by the top densities, `sieve` bounds these, and
  -- `sieve_constant_sixth` evaluates the constant.
  obtain ⟨kPred, hk⟩ : ∃ kPred : ℕ, 𝔰.k = kPred + 1 := ⟨𝔰.k - 1, by grind [S.thousand_mul_le_k]⟩
  -- at `T`: a filling datum `G`, and a group `Y` that contains the components of the `n i` and
  -- whose normalised forms are a system for the sieve, with the density at the last entry as top
  -- form
  let Z := hG.leastFixerGroup Sg D hT_M.out
  have hZ_mem := (hG.leastFixerGroup_le_iff Sg D hT_M.out Z).1 le_rfl
  have hrel := hG.relative_leastFixer_of_selectedPairPrices (New.Filling.a42SelectedPairPrices (S:=S)) Sg D hT_M.out
  obtain ⟨Y,hY_mem,hY_sys⟩ := hG.sieveSystem_of_orbital_prices Sg D Z hZ_mem hrel absPrice
  -- the heads at the infinite place `v` and at `T`, and the weighted sum of the top densities
  let x (v : NumberField.InfinitePlace E) (p : Fin 𝔰.ϱ → T₀) (t : Eˣ) (a : ℕ) : ℂˣ :=
    unitOrOne (S.frameScaleSq v a * Φ v (padTuple (fun b ↦ (p b).val) t a).val)
  let y (p : Fin 𝔰.ϱ → T₀) (t : Eˣ) : ℕ → (LocProd T)ˣ :=
    Units.map (ratToPlaces T) ∘ padTuple (fun a ↦ (p a).val) t
  let topSum : ℝ := (∑ t' ∈ univ.image t, ∑ p : Fin 𝔰.ϱ → T₀, ∑ q : Fin 𝔰.ϱ → T₀,
    (∏ v, (S.besselSystem v).bandLimit 𝔰.n (x v p t') (x v q t')) *
      (G.lastEntryDensity (S.piNAt T) Y (y p t') (y q t') / Y.massRatio.toReal)).re
  have h_siegel : S.normalizingConst kPred ^ 2 * ∑ i : ι, ‖∑ p : Fin 𝔰.ϱ → T₀,
      S.cosetAmplitude .cut (c i) (S.reduction (n i)) (c' i)
        (Floors.FloorGroups.weylElem 𝔰.ϱ (padTuple (fun a ↦ (p a).val) (t i)) * σ i)‖ ^ 2 ≤
      (1 + S.b⁻¹ ^ 6) * S.scaledSiegelConst * topSum :=
    TrackA34.Repriced.New.Filling.IsFillingData.mul_sum_norm_sum_cosetAmplitude_sq_le hG Y hk h_inj hσ h_tail h_large
      (fun i ↦ hY_mem (n i) (hn_fix i)) hT₀ hT_basis hT_N h_off
  have h_sieve : topSum ≤ (∏ i ∈ range 𝔰.n, S.poissonConst i) *
      ((∏ v, (1 + S.b⁻¹ ^ 10) / (S.besselSystem v).deg) *
          ((1 + S.b⁻¹ ^ 6) / (S.b ^ (6 * 𝔰.k)) ^ #Sg) +
        S.b ^ (2403 * 𝔰.n ^ 9 * Core.numInfPlaces E) * S.decayConst) := by
    have h_top_index : ¬𝔰.n ≤ 𝔰.ϱ := Nat.not_succ_le_self 𝔰.ϱ
    simpa only [ite_eq_right h_top_index] using
      S.sieve T hT₀ hT_M.out hY_sys (U := univ.image t) (image_subset_iff.2 fun i _ ↦ ht i)
  have h_coeff : 0 ≤ (1 + S.b⁻¹ ^ 6) * S.scaledSiegelConst := by
    unfold scaledSiegelConst siegelConst
    positivity
  have hSg : #Sg ≤ Core.numInfPlaces E := Sg.card_le_univ.trans_eq (S.card_chosenPlaces 0)
  refine le_of_mul_le_mul_left (h_siegel.trans ?_) (normalizingConst_sq_pos kPred)
  exact (mul_le_mul_of_nonneg_left h_sieve h_coeff).trans (sieve_constant_sixth hk hSg)

theorem link_sixth [S.IsAdmissible] (cover : Priced S) (Sg : Finset (S.chosenPlaces 0))
    (D : ∀ w : S.chosenPlaces 0, S.FrameVector w) :
    linkSecondMoment {γ : S.G E | S.termDisc γ ≠ 0}
      {s : S.ResidueGL | s ∈ S.fixer Sg D ∧ S.JointMinorWitness s} ≤
      .ofReal ((1 + (20000001/10000000:ℝ)*(S.b ^ 6)⁻¹) * (S.b ^ (6 * 𝔰.k))⁻¹ ^ #Sg * S.mainSecondMoment *
        S.unipotentCovolume ^ 2) := by
  -- The left side is a sum of squared norms of blocks. It suffices to bound finite sums `F` of
  -- nonzero blocks; each is a finite sum of double coset sums over the tuples `p` of entries in
  -- `S.entrySet`. These entries are units off the set `T` of places, and the inverses of the level
  -- and of `N` are integral there.
  obtain ⟨T, _, hT₀, hT_M, hT_basis, hT_N, P, G, hG, habs⟩ := cover
  simp_rw [linkSecondMoment, ← ENNReal.tsum_prod]
  refine (tsum_subtype_support _).ge.trans (ENNReal.summable.tsum_le_of_sum_le fun F ↦ ?_)
  -- a block `j` has two classes, a reduction and a link
  let block (j : F) : S.Classes × S.Classes × {s | s ∈ S.fixer Sg D ∧ S.JointMinorWitness s} ×
      Submodule E (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → E) := j.val.val
  let c (j : F) : S.Classes := (block j).fst
  let c' (j : F) : S.Classes := (block j).snd.fst
  let s (j : F) : S.ResidueGL := (block j).snd.snd.fst
  let Λ (j : F) : Submodule E (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → E) := (block j).snd.snd.snd
  let classSum (j : F) : EuclideanSpace ℂ (S.BesselCoord × S.BesselCoord) :=
    S.amplitudeSum .cut (S.termsOfLink (Λ j)) (c j) (s j) (c' j)
  have hs (j : F) : s j ∈ S.fixer Sg D ∧ S.JointMinorWitness (s j) := (block j).snd.snd.fst.prop
  have h_ne (j : F) : classSum j ≠ 0 := by simpa using show ‖classSum j‖ₑ ^ 2 ≠ 0 from j.val.prop
  have h_class (j : F) : ∃ (t : Eˣ) (σ : S.G E) (n : S.latticeStabilizer),
      S.NamesLink T (c j) (s j) (c' j) (Λ j) t σ n ∧
      classSum j = ∑ p : Fin 𝔰.ϱ → S.entrySet, S.cosetAmplitude .cut (c j) (s j) (c' j)
        (Floors.FloorGroups.weylElem 𝔰.ϱ (padTuple (fun a ↦ (p a).1) t) * σ) :=
    exists_amplitudeSum_eq_sum_cosetAmplitude hT₀ (h_ne j)
      fun _ ↦ (hs j).right.rational_minor
  choose t σ n h_names h_sum using h_class
  have h_red (j : F) : S.reduction (n j) = s j := (h_names j).reduction_eq
  -- distinct blocks give distinct tuples `(c j, c' j, S.reduction (n j), σ j)`: `S.reduction (n j)`
  -- is the reduction of `j` and `σ j` determines its link
  have h_inj : (fun j ↦ (c j, c' j, S.reduction (n j), σ j)).Injective := by
    intro i j h
    obtain ⟨hc, hc', h_s, h_eq⟩ : c i = c j ∧ c' i = c' j ∧ s i = s j ∧ σ i = σ j := by
      simpa [h_red] using h
    have hΛ : Λ i = Λ j := by rw [(h_names i).link_eq, (h_names j).link_eq, h_eq]
    exact Subtype.ext (Subtype.ext (Prod.ext hc (Prod.ext hc' (Prod.ext (Subtype.ext h_s) hΛ))))
  have h_bound : ∑ j : F, ‖classSum j‖ ^ 2 ≤
      (1 + (20000001/10000000:ℝ)*(S.b ^ 6)⁻¹) * (S.b ^ (6 * 𝔰.k))⁻¹ ^ #Sg * S.mainSecondMoment *
        S.unipotentCovolume ^ 2 := by
    simpa only [h_sum, ← h_red] using sum_at_cover Sg D h_inj
      (fun j ↦ (h_names j).mem_floorGroup)
      (fun j ↦ (h_names j).frameProducts_top_top) (fun j ↦ (h_names j).sq_lt_norm_sq)
      (by simpa only [h_red] using fun j ↦ (hs j).left)
      (fun j ↦ (h_names j).mem_entrySet) hT₀ hT_basis hT_N (fun j ↦ (h_names j).isIntegralOff) hG habs
  refine le_of_eq_of_le ?_ (ENNReal.ofReal_le_ofReal h_bound)
  simp only [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ sq_nonneg ‖classSum j‖,
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  exact (F.sum_coe_sort _).symm

/-- The same single cover also pays the fourth-order branch of the joint-rank proof. -/
theorem link_fourth [S.IsAdmissible] (cover : Priced S) (Sg : Finset (S.chosenPlaces 0))
    (D : ∀ w : S.chosenPlaces 0, S.FrameVector w) :
    linkSecondMoment {γ : S.G E | S.termDisc γ ≠ 0}
      {s : S.ResidueGL | s ∈ S.fixer Sg D ∧ S.JointMinorWitness s} ≤
      .ofReal ((1+(S.b^4)⁻¹)*(S.b^(6*𝔰.k))⁻¹^#Sg*S.mainSecondMoment*S.unipotentCovolume^2) := by
  apply (link_sixth cover Sg D).trans
  apply ENNReal.ofReal_le_ofReal
  have hb : 1000 ≤ S.b := S.thousand_le_b
  have hpow : (20000001/10000000:ℝ) * (S.b^6)⁻¹ ≤ (S.b^4)⁻¹ := by
    have hb0 : 0<S.b := by linarith
    field_simp
    nlinarith only [sq_nonneg (S.b-1000),hb,pow_pos hb0 4,
      mul_nonneg (pow_nonneg hb0.le 4) (show 0 ≤ S.b^2-3 by nlinarith)]
  gcongr
  exact mainSecondMoment_nonneg

end New.Filling.A43Cover

namespace TrackA43.DenominatorCover
open Lean Meta Elab Command

/- Relink the checked rank consumers at the two numerical link bounds. The data
arguments, including the cumulative admissibility instance, are reused verbatim. -/
run_cmd liftTermElabM do
  let mut substitutions : NameMap Name := {}
  for (old,new) in [
    (`New.Filling.OrbitalPrices,`New.Filling.A43Cover.Priced),
    (`TrackA35.Orbital.New.Filling.linkSecondMoment_jointMinorWitness_sixth,`New.Filling.A43Cover.link_sixth),
    (`TrackA35.Orbital.New.Filling.linkSecondMoment_jointMinorWitness_le,`New.Filling.A43Cover.link_fourth)] do
    let a ← getConstInfo old
    let b ← getConstInfo new
    let ty := a.type.replace fun
      | .const n ls => (substitutions.find? n).map fun n' => .const n' ls
      | _ => none
    unless ← isDefEq ty b.type do throwError "Cover interface mismatch at {old} and {new}"
    substitutions := substitutions.insert old new
  let baseName := `TrackA35.Final.Rebuilt.TrackA35.Orbital
  let finalPrefix := `TrackA35.Cumulative.Rebuilt ++ baseName
  for (old,new) in [
    (`TrackA35.Orbital.New.Filling.regular_fixer_sixth,`regularSixth),
    (`TrackA35.Orbital.New.Filling.secondMoment_fixer_jointMinorWitness_le,`secondMoment),
    (baseName ++ `New.Filling.flagMass_uniform_bound,`flagMass),
    (baseName ++ `New.Filling.partial_stabilizer_price,`partial),
    (baseName ++ `New.Filling.simultaneous_minor_mass,`simultaneous),
    (baseName ++ `New.Filling.failure_mass_tensor,`failure),
    (finalPrefix ++ `New.Data.commonMinor_failure_tensor,`common),
    (finalPrefix ++ `New.Data.raw_second_sixth,`rawSecond),
    (finalPrefix ++ `TrackA34.rawSixth,`rawSixth)] do
    let .thmInfo src ← getConstInfo old | throwError "Missing checked theorem {old}"
    let subst (e : Expr) := e.replace fun
      | .const n ls => (substitutions.find? n).map fun n' => .const n' ls
      | _ => none
    let fresh := `TrackA43.DenominatorCover ++ new
    let body := subst src.value
    if body == src.value then throwError "Unaffected consumer {old}"
    addDecl (.thmDecl {src with name := fresh,type := subst src.type,value := body,all := [fresh]})
    substitutions := substitutions.insert old fresh

open New
theorem quarter (cover : ∀ (P : Parameters) (D : Data P),
    @Filling.A43Cover.Priced _ _ _ _ _ D.filling
      (TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.instIsAdmissibleEFilling D)) :
    TrackA35.Cumulative.Rebuilt.TrackA35.Rank.QuarterSupply :=
  fun P D ↦ TrackA35.Cumulative.Rebuilt.TrackA35.Rank.quarter_of_sixth D (rawSixth D (cover P D))

end TrackA43.DenominatorCover

namespace New.Filling.A43Cover
open Valued NumberField
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}

end New.Filling.A43Cover
