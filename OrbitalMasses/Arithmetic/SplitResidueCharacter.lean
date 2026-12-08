import OrbitalMasses.FourierAnalysis.SplitPairPhase

noncomputable section
open Matrix New New.Filling New.Floors NumberField IsLocalRing Valued
open scoped Classical
namespace TrackA42.Pair
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)
    {T : Finset (FinPlace E)} [T.StarStable] {i : Fin 2} (w : S.chosenPlaces i) (hw : w.val ∈ T)

private def slice (a : LocField w.val) : LocProd T :=
  evalPlaces T S.ideleM⁻¹.val * (Pi.single (⟨w.val,hw⟩ : T) a : LocProd T)

omit [T.StarStable] in
private theorem slice_integral (a : LocField w.val) :
    slice S w hw a ∈ SemilocalField.O ↔ v a < 1 := by
  let w' : T := ⟨w.val,hw⟩
  rw [mem_O_locProd,←chosen_level_exact S w]
  constructor
  · intro h
    have hs := h w'
    change v (S.ideleM⁻¹.val w.val * (Pi.single w' a : LocProd T) w') ≤ 1 at hs
    simpa only [Pi.single_eq_same] using hs
  · intro h u
    by_cases he : u = w'
    · subst u
      change v (S.ideleM⁻¹.val w.val * (Pi.single w' a : LocProd T) w') ≤ 1
      simpa only [Pi.single_eq_same] using h
    · change v (_ * (Pi.single w' a : LocProd T) u) ≤ 1
      rw [Pi.single_eq_of_ne he,mul_zero,map_zero]
      exact zero_le_one

/-- A primitive additive residue character is obtained *from* the actual
place character and its self-dual lattice; M-adic divisibility is proved. -/
theorem exists_residue_character [P : IntegralPlace (LocProd T)] (hψ : P.ψ = S.charOnPlaces T) :
    ∃ χ : AddChar (ResidueField (LocInt w.val)) ℂ, (∃ t, χ t ≠ 1) ∧
      ∀ a : LocInt w.val, χ (residue (LocInt w.val) a) =
        lineCharacter S (⟨w.val,hw⟩ : T) a.val := by
  let O := LocInt w.val
  let w' : T := ⟨w.val,hw⟩
  let φ := lineCharacter S w'
  have fiber (a b : O) (hab : residue O a = residue O b) : φ a.val = φ b.val := by
    have hlt : v (a.val-b.val) < 1 := residue_eq_iff_valuation_sub_lt_one.mp hab
    have hz := (P.self_dual _).2 ((slice_integral S w hw _).2 hlt) 1 (one_mem _)
    rw [one_mul,hψ] at hz
    change φ (a.val-b.val) = 1 at hz
    rw [AddChar.map_sub_eq_div] at hz
    exact (div_eq_one_iff_eq (φ.val_isUnit _).ne_zero).1 hz
  choose rep hrep using (residue_surjective (R:=O))
  let f : ResidueField O → ℂ := fun t ↦ φ (rep t).val
  have agrees (a : O) : f (residue O a) = φ a.val := fiber _ _ (hrep _)
  let χ : AddChar (ResidueField O) ℂ :=
    { toFun := f
      map_zero_eq_one' := by simpa only [map_zero, ZeroMemClass.coe_zero,AddChar.map_zero_eq_one] using agrees 0
      map_add_eq_mul' := by
        intro x y
        obtain ⟨a,rfl⟩ := residue_surjective (R:=O) x
        obtain ⟨b,rfl⟩ := residue_surjective (R:=O) y
        rw [←map_add,agrees,agrees,agrees]
        exact φ.map_add_eq_mul _ _ }
  refine ⟨χ,?_,agrees⟩
  have hnot : slice S w hw 1 ∉ SemilocalField.O := by simp [slice_integral]
  rw [←P.self_dual] at hnot
  push Not at hnot
  obtain ⟨t,ht,hn⟩ := hnot
  let a : O := ⟨t w',mem_O_locProd.1 ht w'⟩
  have hmul : t * slice S w hw 1 = slice S w hw a.val := by
    funext u
    by_cases h : u = w'
    · subst u
      simp [slice,w',a,mul_comm]
    · change t u * (_ * (Pi.single w' (1 : LocField w.val) : LocProd T) u) =
        _ * (Pi.single w' a.val : LocProd T) u
      rw [Pi.single_eq_of_ne h,Pi.single_eq_of_ne h]
      simp
  refine ⟨residue O a,?_⟩
  change f (residue O a) ≠ 1
  rw [agrees]
  rw [hmul,hψ] at hn
  exact hn

end TrackA42.Pair
