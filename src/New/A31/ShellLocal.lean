-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import New.A30.Arithmetic
import New.A30.LeviTrace

/-! Finite character factorization in the actual split residue model. -/
noncomputable section
namespace New.Filling
open Matrix Complex Finset Fintype NumberField Floors
open scoped Classical
attribute [local instance low] Fintype.ofFinite
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

lemma reducedChar_at_unipotent (k : S.latticeStabilizer)
    (hk : k.val ∈ (S.latticeMiddle (𝔸f E)).besselU) :
    S.reducedChar (S.reduction k) = S.unipotentChar k.val := by
  let h : ∃ l : S.latticeStabilizer, l.val ∈ (S.latticeMiddle (𝔸f E)).besselU ∧
    S.reduction l = S.reduction k := ⟨k,hk,rfl⟩
  rw [reducedChar, dite_eq_left h]
  apply unipotentChar_eq_of_mem_principalLevel hk h.choose_spec.1 1
  have hker : k⁻¹*h.choose ∈ S.reduction.ker := by
    simp [MonoidHom.mem_ker, h.choose_spec.2]
  have hp : ((k⁻¹*h.choose : S.latticeStabilizer) : S.GFin) ∈ S.principalLevel :=
    ⟨_,hker,rfl⟩
  simpa using hp

theorem reducedChar_mul_on_unipotent {s t : S.ResidueGL}
    (hs : s ∈ S.reducedImage besselU) (ht : t ∈ S.reducedImage besselU) :
    S.reducedChar (s*t) = S.reducedChar s * S.reducedChar t := by
  obtain ⟨a,ha,rfl⟩ := hs
  obtain ⟨b,hb,rfl⟩ := ht
  have ha' : a.val ∈ (S.latticeMiddle (𝔸f E)).besselU := ha
  have hb' : b.val ∈ (S.latticeMiddle (𝔸f E)).besselU := hb
  rw [← map_mul, S.reducedChar_at_unipotent _ (mul_mem ha' hb'),
    S.reducedChar_at_unipotent _ ha', S.reducedChar_at_unipotent _ hb']
  change S.selfDualChar (_ * simpleRootSum (a.val*b.val)) = _ * _
  rw [simpleRootSum_mul (mem_partialUnitriangularGroup_of_mem_besselU ha')
    (mem_partialUnitriangularGroup_of_mem_besselU hb'),mul_add,AddChar.map_add_eq_mul]
  rfl

lemma reducedChar_at_one : S.reducedChar 1 = 1 := by
  simpa only [map_one, Subgroup.coe_one, unipotentChar_one] using
    S.reducedChar_at_unipotent 1 (one_mem _)

lemma reducedChar_off_unipotent {s : S.ResidueGL} (hs : s ∉ S.reducedImage besselU) :
    S.reducedChar s = 0 := by
  rw [reducedChar, dite_eq_right]
  exact hs

end New.Filling

namespace New.Filling
open Matrix Complex Finset Fintype NumberField Floors
open scoped Classical
attribute [local instance low] Fintype.ofFinite
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

lemma reducedChar_prime_mem (i : Fin 2) (s : ∀ w : S.chosenPlaces i, GL 𝔰.BesselIndex (ResField w.val)) :
    Pi.mulSingle i s ∈ S.reducedImage besselU ↔
    ∀ w : S.chosenPlaces i, s w ∈ unitriangular BesselIndex.level (ResField w.val) := by
  rw [S.mem_reducedImage_besselU]
  refine ⟨fun h w ↦ ?_,fun h j w ↦ ?_⟩
  · simpa using h i w
  · by_cases hj : j=i
    · subst j; simpa using h w
    · simpa [Pi.mulSingle_eq_of_ne hj] using (one_mem (unitriangular BesselIndex.level (ResField w.val)))

/-- The extended actual unipotent character on one split prime factors into its true one-place
restrictions. It vanishes on a tuple as soon as any one place is outside the reduced subgroup. -/
theorem reducedChar_prime_factor (i : Fin 2)
    (s : ∀ w : S.chosenPlaces i, GL 𝔰.BesselIndex (ResField w.val)) :
    S.reducedChar (Pi.mulSingle i s) =
      ∏ w, S.reducedChar (Pi.mulSingle i (Pi.mulSingle w (s w))) := by
  classical
  by_cases h : ∀ w : S.chosenPlaces i, s w ∈ unitriangular BesselIndex.level (ResField w.val)
  · let t (A : Finset (S.chosenPlaces i)) (w : S.chosenPlaces i) :=
      if w ∈ A then s w else 1
    have hmem (A : Finset (S.chosenPlaces i)) : Pi.mulSingle i (t A) ∈ S.reducedImage besselU := by
      apply (S.reducedChar_prime_mem i _).2
      intro w
      by_cases hw : w ∈ A <;> simp [t,hw,h w]
    have hA (A : Finset (S.chosenPlaces i)) :
        S.reducedChar (Pi.mulSingle i (t A)) =
          ∏ w ∈ A, S.reducedChar (Pi.mulSingle i (Pi.mulSingle w (s w))) := by
      induction A using Finset.induction_on with
      | empty =>
        have hempty : t ∅ = 1 := by funext w; simp [t]
        simp [hempty,S.reducedChar_at_one]
      | @insert a A ha ih =>
        have hsing : t {a} = Pi.mulSingle a (s a) := by
          funext w; by_cases hw : w=a
          · subst w; simp [t]
          · simp [t,hw,Pi.mulSingle_eq_of_ne hw]
        have hi : t (insert a A) = t {a} * t A := by
          funext w; by_cases hw : w=a
          · subst w; simp [t,ha]
          · simp [t,hw]
        rw [hi,Pi.mulSingle_mul, S.reducedChar_mul_on_unipotent (hmem _) (hmem _),ih,hsing,prod_insert ha]
    simpa [t] using hA univ
  · obtain ⟨w,hw⟩ := not_forall.mp h
    have hall : Pi.mulSingle i s ∉ S.reducedImage besselU :=
      fun hmem ↦ hw ((S.reducedChar_prime_mem i s).1 hmem w)
    have hone : Pi.mulSingle i (Pi.mulSingle w (s w)) ∉ S.reducedImage besselU := by
      intro hmem
      exact hw (by simpa using (S.reducedChar_prime_mem i _).1 hmem w)
    rw [S.reducedChar_off_unipotent hall, Finset.prod_eq_zero (mem_univ w) (S.reducedChar_off_unipotent hone)]


end New.Filling

namespace New.Filling
open Matrix Complex Finset Fintype NumberField Floors
open scoped Classical
attribute [local instance low] Fintype.ofFinite
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

end New.Filling

namespace New.Data
open Matrix Complex Finset Fintype NumberField Floors Polynomial
open scoped Classical
attribute [local instance low] Fintype.ofFinite
variable {P : Parameters} (D : Data P)

end New.Data
