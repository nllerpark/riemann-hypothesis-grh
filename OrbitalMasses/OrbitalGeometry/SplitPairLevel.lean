import OrbitalMasses.OrbitalGeometry.SplitPairLattices

noncomputable section
open Matrix New New.Filling NumberField New.Floors Valued IsLocalRing
open scoped Classical
namespace TrackA42.Pair
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)
    {T : Finset (FinPlace E)} [T.StarStable] {i : Fin 2} (w : S.chosenPlaces i) (hw : w.val ∈ T)

abbrev modulus (T : Finset (FinPlace E)) : (LocProd T)ˣ := S.ideleM.map (evalPlaces T).toMonoidHom

private theorem physical_ideal
    (hpair : ∀ u : T, u = ⟨w.val,hw⟩ ∨ u.val = star w.val) (a : LocProd T) :
    (modulus S T)⁻¹.val * a ∈ SemilocalField.O ↔
    v (eval (⟨w.val,hw⟩ : T) a) < 1 ∧ v (eval (⟨w.val,hw⟩ : T) (star a)) < 1 := by
  let v₀ : T := ⟨w.val, hw⟩
  have hs : star S.ideleM = S.ideleM := by
    apply Units.ext
    change star S.ideleM.val = S.ideleM.val
    rw [S.ideleM_val,star_natCast]
  have hsi : star S.ideleM⁻¹.val = S.ideleM⁻¹.val :=
    congrArg (fun u : (𝔸f E)ˣ ↦ u.val) (show star S.ideleM⁻¹ = S.ideleM⁻¹ by rw [star_inv, hs])
  have hs' : star (modulus S T)⁻¹.val = (modulus S T)⁻¹.val := by
    change star (evalPlaces T S.ideleM⁻¹.val) = _
    rw [star_evalPlaces,hsi]
    rfl
  rw [integer_coordinates v₀ hpair,star_mul,hs',mul_comm (star a)]
  exact and_congr (chosen_level_exact S w (eval v₀ a)) (chosen_level_exact S w (eval v₀ (star a)))

private theorem reduction_one {n : Type} [Fintype n] [DecidableEq n] (k : GL n (LocInt w.val)) :
    GeneralLinearGroup.map (residue (LocInt w.val)) k = 1 ↔
      ∀ a b, v ((GeneralLinearGroup.map (LocInt w.val).toSubring.subtype k).val a b -
        (1 : Matrix n n (LocField w.val)) a b) < 1 := by
  let O := LocInt w.val
  have norm (a b : n) : (residue O) ((1 : Matrix n n O) a b) =
      (1 : Matrix n n (ResidueField O)) a b := by simp [Matrix.one_apply,apply_ite]
  have norm' (a b : n) : (((1 : Matrix n n O) a b : O) : LocField w.val) =
      (1 : Matrix n n (LocField w.val)) a b := by simp [Matrix.one_apply,apply_ite]
  constructor
  · intro h a b
    rw [← norm']
    apply residue_eq_iff_valuation_sub_lt_one.mp
    exact (congrArg (fun z : GL n (ResidueField O) ↦ z.val a b) h).trans (norm a b).symm
  · intro h
    apply GeneralLinearGroup.ext
    intro a b
    have hz := h a b
    rw [←norm'] at hz
    exact (residue_eq_iff_valuation_sub_lt_one.mpr hz).trans (norm a b)

private theorem map_opposite {n R R' : Type*} [Fintype n] [DecidableEq n] [CommRing R] [CommRing R']
    (φ : R →+* R') (s : GL n R) :
    GeneralLinearGroup.map φ (invTransposeGL s) = invTransposeGL (GeneralLinearGroup.map φ s) := rfl

set_option maxHeartbeats 700000 in
/-- The original first congruence subgroup, with the actual rational modulus
and both conjugate completions, equals reduction-one in the projected GL. -/
theorem principal_iff (hpair : ∀ u : T, u = ⟨w.val,hw⟩ ∨ u.val = star w.val)
    (g : (S.latticeMiddle (LocProd T)).G) :
    g ∈ unitaryLevel SemilocalField.O (modulus S T) (S.latticeMiddle (LocProd T)).splitGram ↔
      ∃ k : GL 𝔰.BesselIndex (LocInt w.val), GeneralLinearGroup.map (residue (LocInt w.val)) k = 1 ∧
        GeneralLinearGroup.map (LocInt w.val).toSubring.subtype k = firstGL S ⟨w.val,hw⟩ g := by
  let v₀ : T := ⟨w.val,hw⟩
  let O := LocInt w.val
  let inc := GeneralLinearGroup.map O.toSubring.subtype (n:=𝔰.BesselIndex)
  let red := GeneralLinearGroup.map (residue O) (n:=𝔰.BesselIndex)
  let A : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (LocProd T) := g.val.val-1
  have sub (f : LocProd T →+* LocField w.val) (a b : 𝔰.BesselIndex) :
      f (A a b) = (GeneralLinearGroup.map f g.val).val a b - (1 : Matrix _ _ (LocField w.val)) a b := by
    by_cases he : a = b <;> simp [A,GeneralLinearGroup.map_apply,Matrix.one_apply,he]
  have hi := integral_iff S v₀ hpair g
  rw [unitaryLevel_one] at hi
  rw [mem_unitaryLevel_def]
  constructor
  · intro h
    obtain ⟨k,hk⟩ := hi.1 h.1
    refine ⟨k,(reduction_one S w k).2 ?_,hk⟩
    intro a b
    have hdiv := h.2 a b
    change (modulus S T)⁻¹.val * A a b ∈ SemilocalField.O at hdiv
    rw [hk,←sub]
    exact ((physical_ideal S w hw hpair _).1 hdiv).1
  · rintro ⟨k,hr,hk⟩
    change inc k = firstGL S v₀ g at hk
    change red k = 1 at hr
    refine ⟨hi.2 ⟨k,hk⟩,?_⟩
    let : StarRing (LocField w.val) := starRingOfComm
    obtain ⟨j,⟨j₀,hj₀⟩,hj⟩ := (S.isUnimodular_latticeMiddle (R:=O.toSubring)).splitGram.2
    let k' := invTransposeGL (j₀*k*j₀⁻¹)
    have he : inc k' = otherGL S v₀ g := by
      rw [opposite_coordinate S v₀ g j hj]
      change GeneralLinearGroup.map O.toSubring.subtype (invTransposeGL (j₀*k*j₀⁻¹)) = _
      rw [map_opposite]
      apply congrArg invTransposeGL
      change inc (j₀*k*j₀⁻¹) = _
      rw [map_mul,map_mul,map_inv,hk,show inc j₀ = j from hj₀]
    have hr' : red k' = 1 := by
      change GeneralLinearGroup.map (residue O) (invTransposeGL (j₀*k*j₀⁻¹)) = _
      rw [map_opposite]
      change invTransposeGL (red (j₀*k*j₀⁻¹)) = _
      have hbase : red (j₀*k*j₀⁻¹) = 1 := by simp only [map_mul,map_inv,hr,mul_one,mul_inv_cancel]
      rw [hbase,map_one]
    intro a b
    apply (physical_ideal S w hw hpair (A a b)).2
    constructor
    · rw [sub]
      change v ((firstGL S v₀ g).val a b - _) < 1
      rw [←hk]
      exact (reduction_one S w k).1 hr a b
    · change v (((eval v₀).comp (starRingEnd _)) (A a b)) < 1
      rw [sub]
      change v ((otherGL S v₀ g).val a b - _) < 1
      rw [←he]
      exact (reduction_one S w k').1 hr' a b

end TrackA42.Pair
