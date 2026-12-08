import OrbitalMasses.OrbitalGeometry.SplitPairProjection
import New.Spanning.Unfolding.ReducedGroups

noncomputable section
open Matrix New New.Filling NumberField New.Floors Valued
namespace TrackA42.Pair
open scoped Classical
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)
    {T : Finset (FinPlace E)} [T.StarStable] (w : T)

abbrev firstGL (g : (S.latticeMiddle (LocProd T)).G) := GeneralLinearGroup.map (eval w) g.val
abbrev otherGL (g : (S.latticeMiddle (LocProd T)).G) :=
  GeneralLinearGroup.map ((eval w).comp (starRingEnd (LocProd T))) g.val

/-- The second coordinate of the physical unitary is forced at every depth. -/
theorem opposite_coordinate (g : (S.latticeMiddle (LocProd T)).G)
    (j : GL 𝔰.BesselIndex (LocField w.val)) (hj : j.val = (S.latticeMiddle (LocField w.val)).splitGram) :
    otherGL S w g = invTransposeGL (j * firstGL S w g * j⁻¹) := by
  have he := congrArg (fun M : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (LocProd T) ↦ M.map (eval w)) (mem_U.mp g.prop)
  rw [Matrix.map_mul,Matrix.map_mul,S.map_splitGram_latticeMiddle,←hj] at he
  let a := transposeGL (otherGL S w g)
  let s := firstGL S w g
  have hg : a*j*s = j := Units.ext he
  have ha : a = (j*s*j⁻¹)⁻¹ := by
    calc a = (a*j*s)*s⁻¹*j⁻¹ := by group
    _ = _ := by rw [hg]; group
  apply Units.ext
  apply Matrix.transpose_injective
  change a.val = ((j*s*j⁻¹)⁻¹.val)ᵀᵀ
  rw [transpose_transpose, ha]

/-- On a physical two-place orbit test integrality on its two projections. -/
theorem integer_coordinates (hpair : ∀ u : T, u = w ∨ u.val = star w.val) (x : LocProd T) :
    x ∈ SemilocalField.O ↔ eval w x ∈ LocInt w.val ∧ eval w (star x) ∈ LocInt w.val := by
  let w' : T := ⟨star w.val,star_mem_of_starStable w.prop⟩
  have hstar : v (eval w (star x)) = v (x w') := v_conjLoc (star_star w.val) (x w')
  change x ∈ SemilocalField.O ↔ v (x w) ≤ 1 ∧ v (eval w (star x)) ≤ 1
  rw [mem_O_locProd,hstar]
  refine ⟨fun h ↦ ⟨h w,h w'⟩,?_⟩
  intro h u
  rcases hpair u with rfl | hu
  · exact h.1
  · obtain rfl : u = w' := Subtype.ext hu
    exact h.2

/-- Projection identifies the original full integral unitary subgroup on the
physical pair with GL of the local integers. -/
theorem integral_iff (hpair : ∀ u : T, u = w ∨ u.val = star w.val)
    (g : (S.latticeMiddle (LocProd T)).G) :
    g ∈ unitaryLevel SemilocalField.O 1 (S.latticeMiddle (LocProd T)).splitGram ↔
      firstGL S w g ∈ intGL _ (LocInt w.val).toSubring := by
  let : StarRing (LocField w.val) := starRingOfComm
  obtain ⟨j,hj,hval⟩ := (S.isUnimodular_latticeMiddle (R:=(LocInt w.val).toSubring)).splitGram.2
  rw [unitaryLevel_one]
  change g.val ∈ intGL _ SemilocalField.O ↔ _
  constructor
  · intro h
    obtain ⟨h1,h2⟩ := mem_intGL.1 h
    exact mem_intGL.2 ⟨fun i j ↦ ((integer_coordinates w hpair _).1 (h1 i j)).1,
      fun i j ↦ ((integer_coordinates w hpair _).1 (h2 i j)).1⟩
  · intro h
    have ho : otherGL S w g ∈ intGL _ (LocInt w.val).toSubring := by
      rw [opposite_coordinate S w g j hval,invTransposeGL_mem_intGL]
      exact mul_mem (mul_mem hj h) (inv_mem hj)
    obtain ⟨h1,h2⟩ := mem_intGL.1 h
    obtain ⟨o1,o2⟩ := mem_intGL.1 ho
    exact mem_intGL.2 ⟨fun i j ↦ (integer_coordinates w hpair _).2 ⟨h1 i j,o1 i j⟩,
      fun i j ↦ (integer_coordinates w hpair _).2 ⟨h2 i j,o2 i j⟩⟩

/-- The split unitary Bessel unipotent projects onto the entire strict block
unipotent, including matrices with denominators. -/
theorem unipotent_iff (hpair : ∀ u : T, u = w ∨ u.val = star w.val)
    (g : (S.latticeMiddle (LocProd T)).G) :
    g ∈ (S.latticeMiddle (LocProd T)).besselU ↔
      firstGL S w g ∈ unitriangular BesselIndex.level (LocField w.val) := by
  let : StarRing (LocField w.val) := starRingOfComm
  let J := (S.latticeMiddle (LocField w.val)).splitGram
  let s := firstGL S w g
  let t := otherGL S w g
  have onef (i j : 𝔰.BesselIndex) : eval w ((1 : Matrix _ _ (LocProd T)) i j) =
      (1 : Matrix _ _ (LocField w.val)) i j := by simp [Matrix.one_apply,apply_ite]
  have onec (i j : 𝔰.BesselIndex) : eval w (star ((1 : Matrix _ _ (LocProd T)) i j)) =
      (1 : Matrix _ _ (LocField w.val)) i j := by simp [Matrix.one_apply,apply_ite]
  rw [mem_besselU]
  constructor
  · intro h i j hij
    exact (congrArg (eval w) (h i j hij)).trans (onef i j)
  · intro hs
    have hw := congrArg (fun M : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (LocProd T) ↦ M.map (eval w)) (mem_U.mp g.prop)
    rw [Matrix.map_mul,Matrix.map_mul,S.map_splitGram_latticeMiddle] at hw
    change t.valᵀ * J * s.val = J at hw
    have hJ : Jᵀ = J := S.transpose_splitGram
    have ht := congrArg Matrix.transpose hw
    simp only [transpose_mul,transpose_transpose,hJ] at ht
    obtain ⟨t',he,ht'⟩ := exists_invAdjoint_unitriangular (T:=S.latticeMiddle (LocField w.val))
      Floors.IsHermitianUnit.isUnit hs
    change s.valᵀ * J * t' = J at he
    have hcancel : IsUnit (s.valᵀ * J) :=
      (transposeGL s).isUnit.mul (Floors.IsHermitianUnit.isUnit (J:=J))
    have heq : t' = t.val := hcancel.mul_right_injective (he.trans (by simpa only [Matrix.mul_assoc] using ht.symm))
    intro i j hij
    apply component_pair_injective w hpair
    · exact (hs i j hij).trans (onef i j).symm
    · exact (heq ▸ ht' i j hij).trans (onec i j).symm

/-- Localize the actual global ideal condition at a chosen place. This
identifies the original M-divisibility, even before choosing a uniformizer. -/
theorem chosen_level_exact {i : Fin 2} (v₀ : S.chosenPlaces i) (a : LocField v₀.val) :
    v (S.ideleM⁻¹.val v₀.val * a) ≤ 1 ↔ v a < 1 := by
  constructor
  · intro ha
    have hf : a = S.ideleM.val v₀.val * (S.ideleM⁻¹.val v₀.val * a) := by
      rw [← mul_assoc]
      have hh := congrArg (evalAt v₀.val) S.ideleM.val_inv
      change S.ideleM.val v₀.val * S.ideleM⁻¹.val v₀.val = 1 at hh
      rw [hh,one_mul]
    rw [hf,map_mul]
    exact (mul_le_of_le_one_right' ha).trans_lt (v_ideleM_lt_one v₀)
  · intro ha
    let z := singleAdele v₀.val a
    have less (v' : FinPlace E) : v (z v') < 1 := by
      by_cases he : v' = v₀.val
      · subst v'
        simpa [z] using ha
      · simp [z,singleAdele_of_ne he]
    let z₀ : Ô E := ⟨z,mem_Ô.2 fun v' ↦ (less v').le⟩
    have hz := (S.inv_ideleM_smul_mem_iff z₀).2 (by
      rintro ⟨⟨i,w⟩,b⟩
      cases b with
      | false => exact reduceAt_eq_zero.2 (less w.val)
      | true =>
        apply reduceAt_eq_zero.2
        change v (star z w.val) < 1
        simpa only [finAdele_star_apply,v_conjLoc] using less (star w.val))
    have hp := mem_Ô.1 hz v₀.val
    change v (S.ideleM⁻¹.val v₀.val * singleAdele v₀.val a v₀.val) ≤ 1 at hp
    simpa using hp

end TrackA42.Pair
