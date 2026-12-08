-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.IntegralGeometry.StructuralRestrictedBlockSquares

/-! The same exact collision count for any established source cell rank,
including singular proper cells. No new lattice-inventory bound is asserted. -/
noncomputable section
namespace New.Filling
open NumberField Matrix Module Fintype ENNReal
open scoped Classical BigOperators
attribute [local instance low] Fintype.ofFinite
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

/-- The frame count bounds actual squared-block collisions by its square,
with no additional residue-block or endpoint-class factor. -/
theorem a32_cellRestrictedLabelPairs_encard_le [HasPrimitiveRoot5040 E] [S.IsAdmissible]
    (T : Set (S.G E)) (hT : ∀ γ ∈ T, ∃ j, S.HasCellRank j γ) (c : S.Classes)
    (t : S.reducedImage besselS) {r a : ℕ} (hr : r+a=𝔰.k)
    (L : Submodule (Ô E) (𝔰.κ → 𝔸f E)) (hL : IsLatticeOfRank r L)
    (hle : L ≤ S.classLatticeX₀ c) (hd : discriminant r L ≤ S.discriminantBound) :
    (S.a32RestrictedLabelPairs T c t L).encard ≤
      (ENNReal.ofReal (S.b^(2000*𝔰.n^6*(a+1)*numInfPlaces E)))^2 := by
  let B : Set (S.Classes × S.G E) :=
    {p | S.IsNearTermAt c t p ∧ L ≤ S.termLattice c p.1 p.2}
  let f : ((S.Classes × S.ResidueGL) × (S.G E × S.G E)) →
      (S.Classes × S.G E) × (S.Classes × S.G E) :=
    fun q => ((q.1.1,q.2.1),(q.1.1,q.2.2))
  have hm : Set.MapsTo f (S.a32RestrictedLabelPairs T c t L) (B ×ˢ B) := by
    rintro ⟨⟨c',s⟩,γ,δ⟩ ⟨ht,hγ,hδ⟩
    exact ⟨⟨⟨⟨hγ.2.2.1,(hT γ hγ.1)⟩,s,hγ.2.1,ht⟩,hγ.2.2.2⟩,
      ⟨⟨⟨hδ.2.2.1,(hT δ hδ.1)⟩,s,hδ.2.1,ht⟩,hδ.2.2.2⟩⟩
  have hb : B.encard ≤ ENNReal.ofReal (S.b^(2000*𝔰.n^6*(a+1)*numInfPlaces E)) :=
    encard_setOf_isNearTermAt_and_le_termLattice_le t hr hL hle hd
  calc ((S.a32RestrictedLabelPairs T c t L).encard : ℝ≥0∞)
      ≤ (B ×ˢ B).encard := by
        exact_mod_cast Set.encard_le_encard_of_injOn hm
          (S.a32_restrictedPair_injOn T c t L)
    _ ≤ (ENNReal.ofReal (S.b^(2000*𝔰.n^6*(a+1)*numInfPlaces E)))^2 := by
      rw [Set.encard_prod,ENat.toENNReal_mul,pow_two]
      exact mul_le_mul' hb hb

/-- There is exactly one outer class factor and one Bessel-label factor.
The choice of a containing lattice is supplied separately for every (c,t). -/
theorem a32_cellRestrictedAllPairs_encard_le [HasPrimitiveRoot5040 E] [S.IsAdmissible]
    (T : Set (S.G E)) (hT : ∀ γ ∈ T, ∃ j, S.HasCellRank j γ) {r a : ℕ} (hr : r+a=𝔰.k)
    (L : S.Classes → S.reducedImage besselS → Submodule (Ô E) (𝔰.κ → 𝔸f E))
    (hL : ∀ c t, IsLatticeOfRank r (L c t))
    (hle : ∀ c t, L c t ≤ S.classLatticeX₀ c)
    (hd : ∀ c t, discriminant r (L c t) ≤ S.discriminantBound) :
    (S.a32RestrictedAllPairs T L).encard ≤
      (Nat.card (S.reducedImage besselS) : ℝ≥0∞) * card S.Classes *
        (ENNReal.ofReal (S.b^(2000*𝔰.n^6*(a+1)*numInfPlaces E)))^2 := by
  let F (ct : S.Classes × S.reducedImage besselS) :=
    (fun q => (ct.1,q)) '' S.a32RestrictedLabelPairs T ct.1 ct.2 (L ct.1 ct.2)
  have hsub : S.a32RestrictedAllPairs T L ⊆ ⋃ ct, F ct := by
    rintro ⟨c,q⟩ hq
    exact Set.mem_iUnion.mpr ⟨(c,(Subgroup.groupEquivQuotientProdSubgroup q.1.2).2),q,hq,rfl⟩
  have hF (ct : S.Classes × S.reducedImage besselS) : (F ct).encard ≤
      (ENNReal.ofReal (S.b^(2000*𝔰.n^6*(a+1)*numInfPlaces E)))^2 := by
    rw [show (F ct).encard = (S.a32RestrictedLabelPairs T ct.1 ct.2 (L ct.1 ct.2)).encard from
      (show Function.Injective (fun q => (ct.1,q)) from fun _ _ h => (Prod.mk.inj h).2).encard_image _]
    exact S.a32_cellRestrictedLabelPairs_encard_le T hT ct.1 ct.2 hr _ (hL ..) (hle ..) (hd ..)
  calc ((S.a32RestrictedAllPairs T L).encard : ℝ≥0∞)
      ≤ (⋃ ct, F ct).encard := by exact_mod_cast Set.encard_mono hsub
    _ ≤ ((∑ ct, (F ct).encard : ℕ∞) : ℝ≥0∞) := by
      exact_mod_cast Set.encard_iUnion_le_of_fintype F
    _ = ∑ ct, ((F ct).encard : ℝ≥0∞) := map_sum ENat.toENNRealRingHom _ _
    _ ≤ ∑ _ct : S.Classes × S.reducedImage besselS,
        (ENNReal.ofReal (S.b^(2000*𝔰.n^6*(a+1)*numInfPlaces E)))^2 :=
      Finset.sum_le_sum fun ct _ => hF ct
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        nsmul_eq_mul, Nat.cast_mul, Nat.card_eq_fintype_card]; ring

/-- Literal block-square form valid in both open and proper cells. -/
theorem a32_cellRestricted_block_squares_le [HasPrimitiveRoot5040 E] [S.IsAdmissible]
    (T : Set (S.G E)) (hT : ∀ γ ∈ T, ∃ j, S.HasCellRank j γ) {r a : ℕ} (hr : r+a=𝔰.k)
    (L : S.Classes → S.reducedImage besselS → Submodule (Ô E) (𝔰.κ → 𝔸f E))
    (hL : ∀ c t, IsLatticeOfRank r (L c t))
    (hle : ∀ c t, L c t ≤ S.classLatticeX₀ c)
    (hd : ∀ c t, discriminant r (L c t) ≤ S.discriminantBound) :
    (∑ c : S.Classes, ∑ c' : S.Classes, ∑ s : S.ResidueGL,
      ((S.a32RestrictedBlockTerms T L c c' s).encard : ℝ≥0∞)^2) ≤
      (Nat.card (S.reducedImage besselS) : ℝ≥0∞) * card S.Classes *
        (ENNReal.ofReal (S.b^(2000*𝔰.n^6*(a+1)*numInfPlaces E)))^2 := by
  rw [← S.a32_restrictedAllPairs_encard_eq T L]
  exact S.a32_cellRestrictedAllPairs_encard_le T hT hr L hL hle hd

end New.Filling
