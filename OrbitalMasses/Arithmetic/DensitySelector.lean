-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Arithmetic.DensityEnvelope
import OrbitalMasses.Determinants.Selection

noncomputable section
namespace TrackA36.Density
open Finset Nat Real New TrackA34 TrackA35
open scoped Classical

/-- Actual primes in an arbitrary finite interval or support, on the prescribed progression. -/
def candidates {q : ℕ} (a : ZMod q) (I : Finset ℕ) : Finset Nat.Primes :=
  (I.subtype Nat.Prime).filter fun d ↦ (d.val : ZMod q) = a

/-- Convert the natural-indexed A34 discard count without costing multiplicity or lifting
the original characters to artificial primitive moduli. -/
theorem discarded_eq_card {q : ℕ} [NeZero q] (a : ZMod q) (I : Finset ℕ) (σ H : ℝ) :
    ∑ n ∈ I, discarded q a σ H n =
      ((candidates a I).filter fun d ↦ 0 < rectangleIncidences q σ H d).card := by
  classical
  let T := (candidates a I).filter fun d ↦ 0 < rectangleIncidences q σ H d
  have hT (d : Nat.Primes) : d ∈ T ↔ (d.val ∈ I ∧ (d.val:ZMod q) = a) ∧
      0 < rectangleIncidences q σ H d := by
    simp only [T,mem_filter,and_congr_left_iff]
    intro _
    obtain ⟨v,hp⟩ := d
    change (⟨v,hp⟩ : {v : ℕ // v.Prime}) ∈ ((I.subtype Nat.Prime).filter
      fun p ↦ (p.val : ZMod q) = a) ↔ _
    rw [mem_filter,mem_subtype]
  have he (n : ℕ) (hn : n ∈ I) : discarded q a σ H n =
      if n ∈ T.image Subtype.val then 1 else 0 := by
    by_cases hp : n.Prime
    · have hv : n ∈ T.image Subtype.val ↔ (n: ZMod q) = a ∧
          0 < rectangleIncidences q σ H ⟨n,hp⟩ := by
        constructor
        · intro hh
          obtain ⟨⟨v,hv⟩,ht,rfl⟩ := mem_image.mp hh
          exact ⟨((hT _).mp ht).1.2,((hT _).mp ht).2⟩
        · rintro ⟨hc,hz⟩
          exact mem_image.mpr ⟨⟨n,hp⟩,(hT _).mpr ⟨⟨hn,hc⟩,hz⟩,rfl⟩
      simp only [hv]; by_cases hc : (n : ZMod q) = a
      · by_cases hpos : 0 < rectangleIncidences q σ H ⟨n,hp⟩
        · simp [discarded,hp,hc,hpos,min_eq_left (show 1 ≤ _ from hpos)]
        · simp [discarded,hp,hc,Nat.eq_zero_of_not_pos hpos]
      · simp [discarded,hp,hc]
    · have hn' : n ∉ T.image Subtype.val := by
        rintro hh
        obtain ⟨⟨v,hv⟩,_,rfl⟩ := mem_image.mp hh
        exact hp hv
      simp [discarded,hp,hn']
  have hsub : T.image Subtype.val ⊆ I := by
    intro n hn
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hn
    exact ((hT _).mp hd).1.1
  have hfilter : (I.filter fun n ↦ n ∈ T.image Subtype.val) = T.image Subtype.val := by
    ext n
    simp only [mem_filter, and_iff_right_iff_imp]
    exact fun hn ↦ hsub hn
  calc
    _ = ∑ n ∈ I, if n ∈ T.image Subtype.val then 1 else 0 := sum_congr rfl he
    _ = _ := by
      rw [← sum_filter, hfilter, sum_const, nsmul_eq_mul, mul_one]
      exact card_image_of_injective T (fun _ _ hh ↦ Subtype.ext hh)


end TrackA36.Density
