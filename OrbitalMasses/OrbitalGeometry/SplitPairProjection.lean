-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.OrbitalGeometry.ActualSplitSupport

noncomputable section
open Matrix New NumberField
namespace TrackA42.Pair
variable {A F I : Type*} [CommRing A] [StarRing A] [Field F] [Fintype I] [DecidableEq I]
  (f : A →+* F)

private def other := f.comp (starRingEnd A)

omit [Fintype I] [DecidableEq I] in
/-- A Hermitian matrix over the physical split pair is determined by its
first component, using its two coordinate projections. -/
private theorem hermitian_ext (hj : ∀ a b : A, f a = f b → f (star a) = f (star b) → a = b)
    {J D : Matrix I I A} (hJ : Jᴴ = J) (hD : Dᴴ = D) (h : D.map f = J.map f) : D = J := by
  ext i j
  apply hj
  · exact congrFun (congrFun h i) j
  · simpa only [← Matrix.conjTranspose_apply, hD,hJ,Matrix.map_apply] using
      (congrFun (congrFun h j) i : f (D j i) = f (J j i))

private theorem first_equation (g : GL I A) (J : Matrix I I A) :
    (g.valᴴ * J * g.val).map f =
      (GeneralLinearGroup.map (other f) g).valᵀ * J.map f * (GeneralLinearGroup.map f g).val := by
  rw [Matrix.map_mul,Matrix.map_mul]
  rfl

/-- Invert the physical projection to the first member of the pair. The target
of the second projection is forced by the first isometry equation. -/
theorem unitary_projection_bijective
    (hinj : ∀ a b : A, f a = f b → f (star a) = f (star b) → a = b)
    (hsur : ∀ s t : GL I F, ∃ g : GL I A, GeneralLinearGroup.map f g = s ∧
      GeneralLinearGroup.map (f.comp (starRingEnd A)) g = t)
    (J : Matrix I I A) (hJ : Jᴴ = J) (hJu : IsUnit (J.map f)) :
    Function.Bijective (fun u : U J ↦ GeneralLinearGroup.map f u.val) := by
  let j := hJu.unit
  have hj : j.val = J.map f := hJu.unit_spec
  constructor
  · intro u v h
    have right (u : U J) :
        (GeneralLinearGroup.map (other f) u.val).valᵀ = j.val * (GeneralLinearGroup.map f u.val)⁻¹.val * j⁻¹.val := by
      have he := congrArg (fun M : Matrix I I A ↦ M.map f) (mem_U.mp u.prop)
      rw [first_equation,←hj] at he
      calc _ = ((GeneralLinearGroup.map (other f) u.val).valᵀ * j.val * (GeneralLinearGroup.map f u.val).val) *
          (GeneralLinearGroup.map f u.val)⁻¹.val * j⁻¹.val := by
            simp only [Matrix.mul_assoc,←Units.val_mul,mul_inv_cancel_right,mul_inv_cancel,Units.val_one,Matrix.mul_one]
      _ = _ := by rw [he]
    have he := (right u).trans (by rw [show GeneralLinearGroup.map f u.val = GeneralLinearGroup.map f v.val from h,←right])
    apply Subtype.ext
    apply Units.ext
    ext i j'
    apply hinj
    · exact congrFun (congrFun (congrArg (fun m : GL I F ↦ m.val) h) i) j'
    · exact congrFun (congrFun he j') i
  · intro s
    let t := invTransposeGL (j*s*j⁻¹)
    obtain ⟨g,hs,ht⟩ := hsur s t
    refine ⟨⟨g,?_⟩,hs⟩
    apply hermitian_ext f hinj hJ
    · simp only [conjTranspose_mul,conjTranspose_conjTranspose,hJ,Matrix.mul_assoc]
    · rw [first_equation,hs,show GeneralLinearGroup.map (other f) g = t from ht,←hj]
      change ((j*s*j⁻¹)⁻¹.val)ᵀᵀ * j.val * s.val = j.val
      rw [transpose_transpose]
      exact congrArg (fun m : GL I F ↦ m.val) (show (j*s*j⁻¹)⁻¹*j*s = j by group)

section Physical
open NumberField
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)
    {T : Finset (FinPlace E)} [T.StarStable] (w : T)

abbrev eval : LocProd T →+* LocField w.val := Pi.evalRingHom _ w

/-- Off its conjugate a single place supplies arbitrary independent first and
conjugate GL components, with each lift constructed from an adelic single. -/
theorem component_pair_surjective {n : Type} [Fintype n] [DecidableEq n]
    (hne : star w.val ≠ w.val) (s t : GL n (LocField w.val)) :
    ∃ g : GL n (LocProd T), GeneralLinearGroup.map (eval w) g = s ∧
      GeneralLinearGroup.map ((eval w).comp (starRingEnd _)) g = t := by
  classical
  let lift (s : GL n (LocField w.val)) := GeneralLinearGroup.map (evalPlaces T) (singleGL w.val s)
  let c := GeneralLinearGroup.map (starRingEnd (LocProd T)) (n:=n)
  have first (s : GL n (LocField w.val)) : GeneralLinearGroup.map (eval w) (lift s) = s := evalAt_singleGL _ s
  have cross (s : GL n (LocField w.val)) : GeneralLinearGroup.map (eval w) (c (lift s)) = 1 := by
    apply Units.ext
    apply Matrix.ext
    intro i j
    have hz := congrArg (fun g : GL n (LocField w.val) ↦ g.val j i) (evalAt_star_singleGL hne s)
    change evalAt w.val (star ((singleGL w.val s).val i j)) = (1 : Matrix n n _) i j
    change evalAt w.val (star ((singleGL w.val s).val i j)) = (1 : Matrix n n _) j i at hz
    by_cases he : i = j
    · subst j
      exact hz
    · simpa only [Matrix.one_apply_ne he,Matrix.one_apply_ne (Ne.symm he)] using hz
  have c2 (s : GL n (LocProd T)) : c (c s) = s := by
    apply Units.ext
    apply Matrix.ext
    intro i j
    exact star_star _
  refine ⟨lift s * c (lift t),?_,?_⟩
  · rw [map_mul,first,cross,mul_one]
  · change GeneralLinearGroup.map (eval w) (c (lift s * c (lift t))) = t
    rw [map_mul,map_mul,c2,cross,first,one_mul]

/-- Injectivity of the joint coordinates on the actual completion pair. -/
theorem component_pair_injective (hpair : ∀ u : T, u = w ∨ u.val = star w.val)
    (a b : LocProd T) (h : eval w a = eval w b) (hs : eval w (star a) = eval w (star b)) :
    a = b := by
  funext u
  rcases hpair u with rfl | hv
  · exact h
  · let w' : T := ⟨star w.val,star_mem_of_starStable w.prop⟩
    have he : u = w' := Subtype.ext hv
    subst u
    exact (conjLoc (star_star w.val)).injective hs

/-- Projection of the actual unitary group on a two-place split pair to the
full local general linear group. No formal local splitting is assumed. -/
theorem physical_projection_bijective (hne : star w.val ≠ w.val)
    (hpair : ∀ u : T, u = w ∨ u.val = star w.val) :
    Function.Bijective (fun g : (S.latticeMiddle (LocProd T)).G ↦
      GeneralLinearGroup.map (eval w) g.val) := by
  apply unitary_projection_bijective (eval w) (component_pair_injective w hpair)
    (component_pair_surjective w hne)
  · exact (S.isUnimodular_latticeMiddle (R:=⊤)).splitGram.1
  · rw [S.map_splitGram_latticeMiddle]
    let : StarRing (LocField w.val) := starRingOfComm
    exact Floors.IsHermitianUnit.isUnit

/-- The multiplicative coordinate inverse used by the first-level support criterion. -/
def physicalCoordinates (hne : star w.val ≠ w.val)
    (hpair : ∀ u : T, u = w ∨ u.val = star w.val) :
    GL 𝔰.BesselIndex (LocField w.val) ≃* (S.latticeMiddle (LocProd T)).G :=
  (MulEquiv.ofBijective ((GeneralLinearGroup.map (eval w)).comp (U _).subtype)
    (physical_projection_bijective S w hne hpair)).symm

end Physical
end TrackA42.Pair
