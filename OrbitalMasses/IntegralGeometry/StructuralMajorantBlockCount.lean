-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.OrbitalGeometry.StructuralCellRestrictedCollision

/-! Literal near-representative blocks of the actual unfolded majorant.
One lattice per (base class,label) must contain EVERY counted term. -/
noncomputable section
namespace New.Filling
open NumberField Matrix Module Fintype ENNReal
open scoped Classical BigOperators
attribute [local instance low] Fintype.ofFinite
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

/-- Exactly the support of the near-representative sum in the open-block majorant. -/
def a32MajorantBlockTerms (T : Set (S.G E)) (c c' : S.Classes) (s : S.ResidueGL) :
    Set (S.G E) := {γ | γ ∈ T ∧ γ ∈ S.termsOver c s c' ∧ S.IsNearRepresentative c c' γ}

/-- Remove the extra lattice condition only after proving it for every counted term. -/
theorem a32_restrictedBlockTerms_eq_majorant (T : Set (S.G E))
    (L : S.Classes → S.reducedImage besselS → Submodule (Ô E) (𝔰.κ → 𝔸f E))
    (hcontain : ∀ c c' s γ, γ ∈ S.a32MajorantBlockTerms T c c' s →
      L c (Subgroup.groupEquivQuotientProdSubgroup s).2 ≤ S.termLattice c c' γ)
    (c c' : S.Classes) (s : S.ResidueGL) :
    S.a32RestrictedBlockTerms T L c c' s = S.a32MajorantBlockTerms T c c' s := by
  ext γ
  constructor
  · intro h; exact ⟨h.1,h.2.1,h.2.2.1⟩
  · intro h; exact ⟨h.1,h.2.1,h.2.2,hcontain c c' s γ h⟩

/-- Exact majorant-block square bound. It retains the containing-lattice hypothesis;
there is no unexplained residue multiplicity, endpoint-class loss or stabilizer factor. -/
theorem a32_majorant_block_squares_le [HasPrimitiveRoot5040 E] [S.IsAdmissible]
    (T : Set (S.G E)) (hT : ∀ γ ∈ T, ∃ j, S.HasCellRank j γ) {r a : ℕ} (hr : r+a=𝔰.k)
    (L : S.Classes → S.reducedImage besselS → Submodule (Ô E) (𝔰.κ → 𝔸f E))
    (hL : ∀ c t, IsLatticeOfRank r (L c t))
    (hle : ∀ c t, L c t ≤ S.classLatticeX₀ c)
    (hd : ∀ c t, discriminant r (L c t) ≤ S.discriminantBound)
    (hcontain : ∀ c c' s γ, γ ∈ S.a32MajorantBlockTerms T c c' s →
      L c (Subgroup.groupEquivQuotientProdSubgroup s).2 ≤ S.termLattice c c' γ) :
    (∑ c : S.Classes, ∑ c' : S.Classes, ∑ s : S.ResidueGL,
      ((S.a32MajorantBlockTerms T c c' s).encard : ℝ≥0∞)^2) ≤
      (Nat.card (S.reducedImage besselS) : ℝ≥0∞) * card S.Classes *
        (ENNReal.ofReal (S.b^(2000*𝔰.n^6*(a+1)*numInfPlaces E)))^2 := by
  simpa only [S.a32_restrictedBlockTerms_eq_majorant T L hcontain] using
    S.a32_cellRestricted_block_squares_le T hT hr L hL hle hd

/-- Each actual majorant block is finite under the stated containing-lattice hypotheses. -/
theorem a32_majorantBlockTerms_finite [HasPrimitiveRoot5040 E] [S.IsAdmissible]
    (T : Set (S.G E)) (hT : ∀ γ ∈ T, ∃ j, S.HasCellRank j γ) {r a : ℕ} (hr : r+a=𝔰.k)
    (L : S.Classes → S.reducedImage besselS → Submodule (Ô E) (𝔰.κ → 𝔸f E))
    (hL : ∀ c t, IsLatticeOfRank r (L c t))
    (hle : ∀ c t, L c t ≤ S.classLatticeX₀ c)
    (hd : ∀ c t, discriminant r (L c t) ≤ S.discriminantBound)
    (hcontain : ∀ c c' s γ, γ ∈ S.a32MajorantBlockTerms T c c' s →
      L c (Subgroup.groupEquivQuotientProdSubgroup s).2 ≤ S.termLattice c c' γ)
    (c c' : S.Classes) (s : S.ResidueGL) : (S.a32MajorantBlockTerms T c c' s).Finite := by
  let t : S.reducedImage besselS := (Subgroup.groupEquivQuotientProdSubgroup s).2
  let B : Set (S.Classes × S.G E) :=
    {p | S.IsNearTermAt c t p ∧ L c t ≤ S.termLattice c p.1 p.2}
  have hb : B.encard ≤ ENNReal.ofReal (S.b^(2000*𝔰.n^6*(a+1)*numInfPlaces E)) :=
    encard_setOf_isNearTermAt_and_le_termLattice_le t hr (hL c t) (hle c t) (hd c t)
  have hfinite : B.Finite := by
    apply Set.encard_lt_top_iff.mp
    exact_mod_cast lt_of_le_of_lt hb ENNReal.ofReal_lt_top
  have hm : Set.MapsTo (fun γ => (c',γ)) (S.a32MajorantBlockTerms T c c' s) B := by
    intro γ hγ
    exact ⟨⟨⟨hγ.2.2,hT γ hγ.1⟩,s,hγ.2.1,rfl⟩,hcontain c c' s γ hγ⟩
  exact hfinite.of_injOn hm (fun _ _ _ _ h => (Prod.mk.inj h).2)

end New.Filling
