import OrbitalMasses.OrbitalGeometry.SplitPairLevel
import OrbitalMasses.Arithmetic.SplitResidueCharacter
import OrbitalMasses.FourierAnalysis.SpineIndex

noncomputable section
open Matrix New New.Filling New.Floors New.Floors.A34Flags NumberField IsLocalRing Valued
open scoped Classical
namespace TrackA42.Pair
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)
    {T : Finset (FinPlace E)} [T.StarStable] {i : Fin 2} (w : S.chosenPlaces i) (hw : w.val ∈ T)

private theorem shear_integral :
    ∃ j : GL 𝔰.BesselIndex (LocInt w.val),
      GeneralLinearGroup.map (LocInt w.val).toSubring.subtype j = S.a32FullMiddleShear := by
  let O := LocInt w.val
  let ι := O.toSubring.subtype
  have hn : IsUnit (S.N : O) := (residue_ne_zero_iff_isUnit _).1 (by
    rw [map_natCast]
    exact S.centerNorm_residue_ne_zero i w)
  let c := -(hn.unit⁻¹.val : O)
  have hu : (hn.unit.map ι.toMonoidHom).val = (S.N : LocField w.val) := by
    change ι hn.unit.val = _
    rw [hn.unit_spec,map_natCast]
  have hc : ι c = -(S.N : LocField w.val)⁻¹ := by
    rw [←hu]
    simp only [c,map_neg]
    exact congrArg Neg.neg (Units.val_inv_eq_inv_val (hn.unit.map ι.toMonoidHom))
  refine ⟨GeneralLinearGroup.transvection 𝔰.z (𝔰.indexX₀ 𝔰.k₀) (by simp [Shape.z,Shape.indexX₀]) c,?_⟩
  apply Units.ext
  change (1 + Matrix.single 𝔰.z (𝔰.indexX₀ 𝔰.k₀) c).map ι =
    1 + Matrix.single 𝔰.z (𝔰.indexX₀ 𝔰.k₀) (-(S.N : LocField w.val)⁻¹)
  rw [Matrix.map_add _ (map_add ι), Matrix.map_single, Matrix.map_one _ (map_zero ι) (map_one ι), hc]

/-- Every actual selected split pair has the coordinates used by the integral
two-flag support theorem. The integral shear is used on both sides of every
subgroup and character identity. -/
theorem selected_coordinates [P : IntegralPlace (LocProd T)]
    {F : PlaceData (Fin (𝔰.k - (6*𝔰.ϱ+13))) (S.latticeMiddle (LocProd T)) (𝔰.ϱ+1+2*𝔰.ϱ+5)}
    (h : S.IsFillingData T F)
    (hpair : ∀ u : T, u = ⟨w.val,hw⟩ ∨ u.val = star w.val) :
    Nonempty (TrackA42.SplitSupport.Coordinates (LocField w.val) (S.latticeMiddle (LocProd T)) F.levelUnit) := by
  let v₀ : T := ⟨w.val,hw⟩
  let K := LocField w.val
  let O := LocInt w.val
  let inc := GeneralLinearGroup.map O.toSubring.subtype (n:=𝔰.BesselIndex)
  let red := GeneralLinearGroup.map (residue O) (n:=𝔰.BesselIndex)
  have hne : star w.val ≠ w.val := fun e ↦ S.star_notMem_chosenPlaces w.prop (e ▸ w.prop)
  let J := S.a32FullMiddleShear (K:=K)
  obtain ⟨j,hj⟩ := shear_integral S w
  change inc j = J at hj
  let u₀ := physicalCoordinates S v₀ hne hpair
  let e := (MulAut.conj J).trans u₀
  have proj (x : GL 𝔰.BesselIndex K) : firstGL S v₀ (e x) = J*x*J⁻¹ :=
    u₀.symm_apply_apply _
  have upper (x : GL 𝔰.BesselIndex K) : e x ∈ (S.latticeMiddle (LocProd T)).besselU ↔
      x ∈ unitriangular BesselIndex.level K := by
    rw [unipotent_iff S v₀ hpair,proj,S.a32FullMiddleShear_conjugate_mem_iff]
  obtain ⟨χ,hχ,χvalue⟩ := exists_residue_character S w hw h.psi_eq
  refine ⟨{ identify := e
            integral := ?_
            principal := ?_
            unipotent := upper
            coefficients := edgeWeight (S.N : ResidueField O)
            coefficients_ne := ?_
            residueChar := χ
            nontrivial := hχ
            character := ?_ }⟩
  · intro k
    apply (integral_iff S v₀ hpair _).2
    rw [proj,← hj]
    exact mul_mem (mul_mem ⟨j,rfl⟩ ⟨k,rfl⟩) (inv_mem ⟨j,rfl⟩)
  · intro y
    rw [h.levelUnit_eq]
    change y ∈ unitaryLevel SemilocalField.O (modulus S T) _ ↔ _
    rw [principal_iff S w hw hpair]
    change (∃ k : GL 𝔰.BesselIndex O, red k = 1 ∧ inc k = firstGL S v₀ y) ↔
      ∃ k : GL 𝔰.BesselIndex O, red k = 1 ∧ e (inc k) = y
    constructor
    · rintro ⟨k,hk,hval⟩
      change red k = 1 at hk
      change inc k = firstGL S v₀ y at hval
      refine ⟨j⁻¹*k*j,?_,?_⟩
      · simp [map_mul,map_inv,hk]
      · apply (physical_projection_bijective S v₀ hne hpair).1
        change firstGL S v₀ (e (inc (j⁻¹*k*j))) = firstGL S v₀ y
        rw [proj,←hval,map_mul,map_mul,map_inv,hj]
        group
    · rintro ⟨k,hk,rfl⟩
      change red k = 1 at hk
      refine ⟨j*k*j⁻¹,?_,?_⟩
      · simp [map_mul,map_inv,hk]
      · rw [proj,map_mul,map_mul,map_inv,hj]
  · intro jt
    unfold edgeWeight
    split_ifs
    · exact neg_ne_zero.mpr (S.centerNorm_residue_ne_zero i w)
    · exact one_ne_zero
  · change ∀ u ∈ unitriangular BesselIndex.level O,
      P.ψ (F.levelUnit⁻¹.val * simpleRootSum (e (inc u))) =
        spineCharacter χ (hookNode 𝔰) (edgeWeight (S.N : ResidueField O)) (u.val.map (residue O))
    intro u hu
    have huK : inc u ∈ unitriangular BesselIndex.level K := by
      intro a b hab
      change O.toSubring.subtype (u.val a b) = _
      rw [hu a b hab]
      by_cases he : a = b <;> simp [Matrix.one_apply,he]
    have hz := actual_hook_phase S v₀ hne hpair (e (inc u)) ((upper _).2 huK)
    rw [proj,S.a32LeftRoot_fullShear,S.a32RightRoot_fullShear] at hz
    case hN => exact_mod_cast (by exact S.N_prime.ne_zero : S.N ≠ 0)
    rw [h.psi_eq,h.levelUnit_eq]
    change S.charOnPlaces T (evalPlaces T S.ideleM⁻¹.val * simpleRootSum (e (inc u))) = _
    rw [hz,← spine_sum]
    let z : O := ∑ a : Fin (2*𝔰.ϱ), edgeWeight (S.N : O) a *
      u (hookNode 𝔰 a.castSucc) (hookNode 𝔰 a.succ)
    have mapped {L : Type} [Field L] (f : O →+* L) : f z =
        ∑ a : Fin (2*𝔰.ϱ), edgeWeight (S.N : L) a *
          f (u (hookNode 𝔰 a.castSucc) (hookNode 𝔰 a.succ)) := by
      simp [z,edgeWeight,apply_ite]
    have hK := mapped O.toSubring.subtype
    change _ = ∑ a, edgeWeight (S.N : K) a *
      (inc u) (hookNode 𝔰 a.castSucc) (hookNode 𝔰 a.succ) at hK
    rw [←hK]
    change lineCharacter S (⟨w.val,hw⟩ : T) z.val = _
    rw [←χvalue z]
    apply congrArg χ
    exact mapped (residue O)

end TrackA42.Pair
