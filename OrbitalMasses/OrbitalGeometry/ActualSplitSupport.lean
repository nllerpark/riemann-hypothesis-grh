-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
/-
Adapted material and project-specific additions.
Upstream proof: Levent Alpöge. Readable edition: Copyright 2026 Anthropic, PBC.
Modifications and original contributions: Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
Source details and retained third-party credits: FILE_PROVENANCE_MANIFEST.tsv and ATTRIBUTION.md.
-/
import OrbitalMasses.Determinants.Lift
import OrbitalMasses.OrbitalGeometry.Stationary
import New.Spanning.Frames.FixedLines

noncomputable section
open Matrix MeasureTheory New New.Floors New.Floors.A34Flags IntegralPlace
open scoped Classical

namespace TrackA42.SplitSupport

variable {A : Type} {𝔰 : Shape} [SemilocalField A] [StarRing A] [P : IntegralPlace A]
    {T : 𝔰.Form A} (μ : Measure T.G) {g : Aˣ}

/-- Nonzero principal-level average forces the original double coset to meet
the Bessel unipotent. The raw character need only be right level invariant. -/
theorem actual_double_support {x : T.G} (hn : levelOrbital μ g x ≠ 0) :
    ∃ k ∈ unitaryLevel P.integers g T.splitGram, ∃ u ∈ T.besselU,
      ∃ l ∈ unitaryLevel P.integers g T.splitGram, x = k * u * l := by
  classical
  let K := unitaryLevel P.integers g T.splitGram
  obtain ⟨y,hy,hn'⟩ : ∃ y ∈ K, extendedBesselChar g (y*x) ≠ 0 := by
    by_contra! hz
    apply hn
    rw [levelOrbital_eq_left_integral]
    simpa using setIntegral_congr_fun unitaryLevel_open_compact.1.measurableSet hz
  obtain ⟨u,hu,hl⟩ := exists_besselU_of_extendedBesselChar_ne_zero hn'
  exact ⟨y⁻¹,inv_mem hy,u,hu,u⁻¹*(y*x),hl,by group⟩

open Valued WithZero IsLocalRing in
/-- Data for a single *physical* split pair. The three group tests and the
integral character equality are coordinate identities only. No orbital
integral, zero-support assertion or Haar transport enters the inputs. -/
structure Coordinates (F : Type*) [Field F] [Valued F ℤᵐ⁰]
    (T : 𝔰.Form A) (g : Aˣ) where
  identify : GL 𝔰.BesselIndex F ≃* T.G
  integral : ∀ k : GL 𝔰.BesselIndex 𝒪[F], identify (GeneralLinearGroup.map 𝒪[F].subtype k) ∈
    unitaryLevel P.integers 1 T.splitGram
  principal : ∀ y, y ∈ unitaryLevel P.integers g T.splitGram ↔ ∃ k : GL 𝔰.BesselIndex 𝒪[F],
    GeneralLinearGroup.map (residue 𝒪[F]) k = 1 ∧ identify (GeneralLinearGroup.map 𝒪[F].subtype k) = y
  unipotent : ∀ x, identify x ∈ T.besselU ↔ x ∈ unitriangular BesselIndex.level F
  coefficients : Fin (2*𝔰.ϱ) → ResidueField 𝒪[F]
  coefficients_ne : ∀ j, coefficients j ≠ 0
  residueChar : AddChar (ResidueField 𝒪[F]) ℂ
  nontrivial : ∃ a, residueChar a ≠ 1
  character : ∀ u ∈ unitriangular BesselIndex.level 𝒪[F],
    P.ψ (g⁻¹.val * simpleRootSum (identify (GeneralLinearGroup.map 𝒪[F].subtype u))) =
      spineCharacter residueChar (hookNode 𝔰) coefficients (u.val.map (residue 𝒪[F]))

open Valued WithZero IsLocalRing in
theorem actual_zero_off_integral [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
    {F : Type*} [Field F] [Valued F ℤᵐ⁰] (C : Coordinates F T g)
    (x : T.G) (hx : x ∉ unitaryLevel P.integers 1 T.splitGram) :
    (∫ y in (unitaryLevel P.integers g T.splitGram : Set T.G),
      extendedBesselChar g (y*x*y⁻¹) ∂μ) = 0 := by
  classical
  let e := C.identify
  let inc := GeneralLinearGroup.map 𝒪[F].subtype (n := 𝔰.BesselIndex)
  let Q (z : GL 𝔰.BesselIndex F) := levelOrbital μ g (e z)
  have hk (k : GL 𝔰.BesselIndex 𝒪[F]) (h : GeneralLinearGroup.map (residue 𝒪[F]) k = 1) :
      e (inc k) ∈ unitaryLevel P.integers g T.splitGram := (C.principal _).2 ⟨k,h,rfl⟩
  have hu (u : GL 𝔰.BesselIndex 𝒪[F]) (h : u ∈ unitriangular BesselIndex.level 𝒪[F]) :
      e (inc u) ∈ T.besselU := by
    apply (C.unipotent _).2
    intro i j hij
    change 𝒪[F].subtype (u.val i j) = _
    rw [h i j hij]
    simp [Matrix.one_apply]
  have hn : e.symm x ∉ intGL _ 𝒪[F] := by
    rintro ⟨k,hk'⟩
    have he := congrArg e hk'
    apply hx
    rw [MulEquiv.apply_symm_apply] at he
    rw [← he]
    exact C.integral k
  have hzero := A34Lift.kernel_zero_off_integral C.coefficients C.coefficients_ne C.nontrivial Q
  have hz : Q (e.symm x) = 0 := by
    apply hzero _ _ _ _ _ hn
    · intro z hne
      obtain ⟨kr,hkr,u,hu',lr,hlr,he⟩ := actual_double_support μ hne
      obtain ⟨k,hk',hke⟩ := (C.principal kr).1 hkr
      obtain ⟨l,hl',hle⟩ := (C.principal lr).1 hlr
      refine ⟨k,l,hk',hl',e.symm u,(C.unipotent _).1 (by simpa only [e,MulEquiv.apply_symm_apply] using hu'),?_⟩
      apply e.injective
      simpa only [map_mul,MulEquiv.apply_symm_apply,e,hke,hle] using he
    · intro k l hk' hl' z
      simpa only [Q,map_mul] using levelOrbital_double_coset μ (hk k hk') (hk l hl') (e z)
    · intro u hu' z
      simpa only [Q,map_mul,← C.character u hu'] using levelOrbital_besselU_left μ (hu u hu') (C.integral u) (g:=g) (e z)
    · intro u hu' z
      rw [← C.character u hu']
      have right {w : T.G} (hw : w ∈ T.besselU) (hwk : w ∈ unitaryLevel P.integers 1 T.splitGram) (v : T.G) :
          levelOrbital μ g (v*w) = levelOrbital μ g v * P.ψ (g⁻¹.val * simpleRootSum w) := by
        simp only [levelOrbital_eq_left_integral,← mul_assoc,
          extendedBesselChar_besselU_right_integral hw hwk,integral_mul_const]
      simpa only [Q,map_mul] using right (hu u hu') (C.integral u) (e z)
  simpa only [Q,MulEquiv.apply_symm_apply] using hz

set_option maxHeartbeats 1200000 in
/-- Insertion of the principal average into *any* compact intermediate
subgroup. The subgroup can couple arbitrarily many sites. -/
theorem coupled_zero [μ.IsHaarMeasure] [SigmaFinite μ] (H : Subgroup T.G)
    (hopen : IsOpen (H : Set T.G)) (hcomp : IsCompact (H : Set T.G))
    (hin : unitaryLevel P.integers g T.splitGram ≤ H) (x : T.G)
    (hz : ∀ y ∈ H, levelOrbital μ g (y*x*y⁻¹) = 0) :
    (∫ y in (H : Set T.G), extendedBesselChar g (y*x*y⁻¹) ∂μ) = 0 := by
  let K := unitaryLevel P.integers g T.splitGram
  let φ (y : T.G) := extendedBesselChar g (y*x*y⁻¹)
  have hkopen : IsOpen (K : Set T.G) := unitaryLevel_open_compact.1
  have hkcomp : IsCompact (K : Set T.G) := hcomp.of_isClosed_subset (K.isClosed_of_isOpen hkopen) hin
  have ha (k : T.G) (hk : k ∈ K) :
      (∫ y in (H : Set T.G), φ (k*y) ∂μ) = ∫ y in (H : Set T.G), φ y ∂μ := by
    rw [← (measurePreserving_mul_left μ k).setIntegral_image_emb (measurableEmbedding_mulLeft _)]
    simp [Set.preimage,mul_mem_cancel_left,hin hk]
  have hf : Integrable (Function.uncurry (fun k y : T.G ↦ φ (k*y)))
      ((μ.restrict (K : Set T.G)).prod (μ.restrict (H : Set T.G))) := by
    rw [Measure.prod_restrict]
    apply ContinuousOn.integrableOn_compact (hkcomp.prod hcomp)
    dsimp [Function.uncurry,φ]
    fun_prop
  have hi : μ.real K • (∫ y in (H : Set T.G), φ y ∂μ) = (0 : ℂ) := by
    rw [← setIntegral_const, ← setIntegral_congr_fun hkopen.measurableSet ha,integral_integral_swap hf]
    have hzero (y : T.G) (hy : y ∈ H) : (∫ k in (K : Set T.G), φ (k*y) ∂μ) = 0 := by
      simpa only [φ,levelOrbital,K,_root_.mul_inv_rev,mul_assoc] using hz y hy
    simpa using setIntegral_congr_fun hopen.measurableSet hzero
  exact (smul_eq_zero.mp hi).resolve_left (ENNReal.toReal_pos
    (hkopen.measure_ne_zero _ ⟨1,one_mem _⟩) hkcomp.measure_lt_top.ne).ne'

end TrackA42.SplitSupport

namespace New.Filling
open NumberField Matrix Finset Fintype MeasureTheory Valued WithZero Floors ENNReal Subgroup Pi IntegralPlace

variable {E : Type} {𝔰 : Shape} [Field E] [CMType E] {S : Filling E 𝔰}
  {T : Finset (FinPlace E)} [fT : T.StarStable] [P : IntegralPlace (LocProd T)]
  {F : PlaceData (Fin (𝔰.k - (6 * 𝔰.ϱ + 13))) (S.latticeMiddle (LocProd T)) (𝔰.ϱ + 1 + 2 * 𝔰.ϱ + 5)}
  {ι : Type} [DecidableEq ι] (blk : FinPlace E → ι) [∀ i : ι, (placeFiber T blk i).StarStable]
  [Fintype ι] [P' : ∀ i : ι, IntegralPlace (LocProd (placeFiber T blk i))]

variable {F' : ∀ i : ι, PlaceData (Fin (𝔰.k - (6 * 𝔰.ϱ + 13)))
  (S.latticeMiddle (LocProd (placeFiber T blk i))) (𝔰.ϱ + 1 + 2 * 𝔰.ϱ + 5)}

end New.Filling
