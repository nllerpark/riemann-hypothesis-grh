-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.IntegralGeometry.StructuralUnitriangularCard

/-! Exact count of the free entries in the actual Bessel block shape. -/
noncomputable section
namespace A32.StructuralCounting
open Finset Matrix
open scoped Classical
variable {I : Type*} [Fintype I] [DecidableEq I]

abbrev SameLevelEntry (level : I → ℕ) := {p : I × I // level p.1 = level p.2}

omit [DecidableEq I] in
theorem upper_same_card (level : I → ℕ) :
    2 * Fintype.card (UpperEntry level) + Fintype.card (SameLevelEntry level) =
      Fintype.card I ^ 2 := by
  let e : {p : I × I // level p.2 < level p.1} ≃ UpperEntry level :=
    { toFun p := ⟨p.val.swap,p.property⟩
      invFun p := ⟨p.val.swap,p.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  have hgt := Fintype.card_congr e
  have h1 := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (I × I))) (fun p => level p.1 < level p.2)
  have h2 := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ.filter fun p : I × I => ¬level p.1 < level p.2))
    (fun p => level p.2 < level p.1)
  have hg : (Finset.univ.filter fun p : I × I => ¬level p.1 < level p.2).filter
      (fun p => level p.2 < level p.1) =
      Finset.univ.filter (fun p : I × I => level p.2 < level p.1) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have he : (Finset.univ.filter fun p : I × I => ¬level p.1 < level p.2).filter
      (fun p => ¬level p.2 < level p.1) =
      Finset.univ.filter (fun p : I × I => level p.1 = level p.2) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  rw [hg,he] at h2
  simp only [Fintype.card_subtype] at hgt ⊢
  simp only [Finset.card_univ,Fintype.card_prod] at h1
  nlinarith [h1,h2,hgt]

open New

def sameLevelBesselPair (𝔰 : Shape) :
    (Fin 𝔰.ϱ ⊕ (𝔰.MiddleIndex × 𝔰.MiddleIndex) ⊕ Fin 𝔰.ϱ) →
      SameLevelEntry (BesselIndex.level (ϱ := 𝔰.ϱ) (μ := 𝔰.MiddleIndex))
  | Sum.inl a => ⟨(Sum.inl a,Sum.inl a),rfl⟩
  | Sum.inr (Sum.inl p) => ⟨(Sum.inr (Sum.inl p.1),Sum.inr (Sum.inl p.2)),rfl⟩
  | Sum.inr (Sum.inr a) => ⟨(eStar a,eStar a),rfl⟩

theorem sameLevelBesselPair_bijective (𝔰 : Shape) :
    Function.Bijective (sameLevelBesselPair 𝔰) := by
  constructor
  · intro x y h
    have hv := congrArg Subtype.val h
    clear h
    rcases x with a | (p | a) <;> rcases y with b | (q | b) <;>
      simp_all [sameLevelBesselPair, Prod.ext_iff]
  · rintro ⟨⟨a,b⟩,h⟩
    rcases a with a | (a | a) <;> rcases b with b | (b | b)
    · have hab : a=b := Fin.ext h
      subst b
      exact ⟨Sum.inl a,rfl⟩
    · change (a : ℕ)=𝔰.ϱ at h
      omega
    · change (a : ℕ)=2*𝔰.ϱ-b.val at h
      omega
    · change 𝔰.ϱ=(b : ℕ) at h
      omega
    · exact ⟨Sum.inr (Sum.inl (a,b)),rfl⟩
    · change 𝔰.ϱ=2*𝔰.ϱ-b.val at h
      omega
    · change 2*𝔰.ϱ-a.val=(b : ℕ) at h
      omega
    · change 2*𝔰.ϱ-a.val=𝔰.ϱ at h
      omega
    · have hab : a=b := Fin.ext (by change 2*𝔰.ϱ-a.val=2*𝔰.ϱ-b.val at h; omega)
      subst b
      exact ⟨Sum.inr (Sum.inr a),rfl⟩

theorem card_sameLevel_bessel (𝔰 : Shape) :
    Fintype.card (SameLevelEntry (BesselIndex.level (ϱ := 𝔰.ϱ) (μ := 𝔰.MiddleIndex))) =
      2*𝔰.ϱ + (𝔰.k+1)^2 := by
  rw [← Fintype.card_congr (Equiv.ofBijective (sameLevelBesselPair 𝔰)
    (sameLevelBesselPair_bijective 𝔰))]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Shape.MiddleIndex,
    Fintype.card_unique, Shape.k]
  ring

theorem card_upperEntry_bessel (𝔰 : Shape) :
    Fintype.card (UpperEntry (BesselIndex.level (ϱ := 𝔰.ϱ) (μ := 𝔰.MiddleIndex))) =
      𝔰.ϱ*(2*𝔰.k+2*𝔰.ϱ+1) := by
  have h := upper_same_card (BesselIndex.level (ϱ := 𝔰.ϱ) (μ := 𝔰.MiddleIndex))
  rw [card_sameLevel_bessel] at h
  simp only [SplitIndex,Fintype.card_sum,Fintype.card_fin,Shape.MiddleIndex,
    Fintype.card_unique,Shape.k] at h ⊢
  nlinarith

theorem card_bessel_unitriangular (𝔰 : Shape) (K : Type*) [CommRing K] [Finite K] :
    Nat.card (New.unitriangular (BesselIndex.level (ϱ := 𝔰.ϱ) (μ := 𝔰.MiddleIndex)) K) =
      Nat.card K ^ (𝔰.ϱ*(2*𝔰.k+2*𝔰.ϱ+1)) := by
  rw [card_unitriangular]
  have h : Nat.card (UpperEntry (BesselIndex.level (ϱ := 𝔰.ϱ) (μ := 𝔰.MiddleIndex))) =
      𝔰.ϱ*(2*𝔰.k+2*𝔰.ϱ+1) := by
    rw [Nat.card_eq_fintype_card]
    exact card_upperEntry_bessel 𝔰
  rw [h]

end A32.StructuralCounting
