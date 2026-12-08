import OrbitalMasses.OrbitalGeometry.SplitPairLattices
import OrbitalMasses.Determinants.StructuralActualNormalizedHook

noncomputable section
open Matrix New New.Filling NumberField New.Floors
open scoped Classical
namespace TrackA42.Pair
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)
    {T : Finset (FinPlace E)} [T.StarStable] (w : T)

private abbrev mInv : LocProd T := evalPlaces T S.ideleM⁻¹.val
private theorem star_mInv : star (mInv (T:=T) S) = mInv (T:=T) S := by
  have hs : star S.ideleM = S.ideleM := by
    apply Units.ext
    change star S.ideleM.val = S.ideleM.val
    rw [S.ideleM_val,star_natCast]
  have hsi : star S.ideleM⁻¹.val = S.ideleM⁻¹.val :=
    congrArg (fun u : (𝔸f E)ˣ ↦ u.val) (show star S.ideleM⁻¹ = S.ideleM⁻¹ by rw [star_inv, hs])
  unfold mInv
  rw [star_evalPlaces,hsi]

/-- Actual character restricted to the first coordinate, with the full rational
modulus and the source's different-normalized additive character. -/
def lineCharacter : AddChar (LocField w.val) ℂ where
  toFun x := S.charOnPlaces T (mInv S * Pi.single w x)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by rw [Pi.single_add,mul_add,AddChar.map_add_eq_mul]

private theorem star_single_vanishes (hne : star w.val ≠ w.val) (x : LocField w.val) :
    eval w (star (Pi.single w x : LocProd T)) = 0 := by
  let u : T := ⟨star w.val,star_mem_of_starStable w.prop⟩
  have hu : u ≠ w := fun h ↦ hne (congrArg Subtype.val h)
  change conjLoc (star_star w.val) ((Pi.single w x : LocProd T) u) = 0
  rw [Pi.single_eq_of_ne hu,map_zero]

/-- The two components of the actual character combine with the difference
sign, for all field elements of the physical split pair. -/
theorem physical_character (hne : star w.val ≠ w.val)
    (hpair : ∀ u : T, u = w ∨ u.val = star w.val) (a : LocProd T) :
    S.charOnPlaces T (mInv S * a) = lineCharacter S w (eval w a - eval w (star a)) := by
  let b := (Pi.single w (eval w (star a)) : LocProd T)
  let c := (Pi.single w (eval w a - eval w (star a)) : LocProd T)
  have he : a = c + (b + star b) := by
    apply component_pair_injective w hpair
    · simp only [map_add]
      rw [show eval w (star b) = 0 from star_single_vanishes w hne _]
      simp [b,c,eval]
    · simp only [star_add,star_star,map_add]
      rw [star_single_vanishes w hne,star_single_vanishes w hne]
      simp [b,eval]
  have hd : mInv S * a = mInv S * c + (mInv S * b + star (mInv S * b)) := by
    rw [he,mul_add,mul_add,star_mul',star_mInv]
  rw [hd, AddChar.map_add_eq_mul,S.charOnPlaces_add_star,mul_one]
  rfl

/-- Raw complementary matrix equals the historical inverse-adjoint map,
deduced from the physical Gram matrix. -/
theorem otherGL_invAdjoint (g : (S.latticeMiddle (LocProd T)).G) :
    otherGL S w g = S.invAdjoint (firstGL S w g) := by
  let : StarRing (LocField w.val) := starRingOfComm
  let j := (Floors.IsHermitianUnit.isUnit (J:=(S.latticeMiddle (LocField w.val)).splitGram)).unit
  have hj : j.val = (S.latticeMiddle (LocField w.val)).splitGram := IsUnit.unit_spec _
  have hji : invTransposeGL j⁻¹ = j := by
    apply Units.ext
    change ((j⁻¹)⁻¹.val)ᵀ = j.val
    rw [inv_inv,hj,S.transpose_splitGram]
  have hj' : invTransposeGL j = j⁻¹ := by rw [map_inv] at hji; exact inv_eq_iff_eq_inv.mp hji
  rw [opposite_coordinate S w g j hj,map_mul,map_mul,hj',hji]
  rfl

/-- Both physical wings, on an arbitrary noncompact unipotent at the chosen
pair, have one and the same actual line character. -/
theorem actual_hook_phase (hne : star w.val ≠ w.val)
    (hpair : ∀ u : T, u = w ∨ u.val = star w.val) (g : (S.latticeMiddle (LocProd T)).G)
    (hu : g ∈ (S.latticeMiddle (LocProd T)).besselU) :
    S.charOnPlaces T (mInv S * simpleRootSum g) =
      lineCharacter S w (a32LeftRoot (firstGL S w g) + S.a32RightRoot (firstGL S w g)) := by
  rw [physical_character S w hne hpair]
  have mapped (f : LocProd T →+* LocField w.val) :
      f (simpleRootSum g) = a32LeftRoot (GeneralLinearGroup.map f g.val) := by
    simp only [simpleRootSum,a32LeftRoot,map_sum,GeneralLinearGroup.map_apply]
  rw [mapped]
  change lineCharacter S w (_ - ((eval w).comp (starRingEnd _)) (simpleRootSum g)) = _
  rw [mapped]
  change lineCharacter S w (_ - a32LeftRoot (otherGL S w g)) = _
  rw [otherGL_invAdjoint,S.a32LeftRoot_invAdjoint _ ((unipotent_iff S w hpair g).1 hu),sub_neg_eq_add]

end TrackA42.Pair
