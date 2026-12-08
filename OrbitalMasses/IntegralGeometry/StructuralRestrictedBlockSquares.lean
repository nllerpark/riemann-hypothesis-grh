-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.IntegralGeometry.StructuralRestrictedCollision

/-! The exact restricted pair count is the sum of squared majorant block sizes. -/
noncomputable section
namespace New.Filling
open NumberField Matrix Module Fintype ENNReal
open scoped Classical BigOperators
attribute [local instance low] Fintype.ofFinite
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

def a32RestrictedBlockTerms (T : Set (S.G E))
    (L : S.Classes → S.reducedImage besselS → Submodule (Ô E) (𝔰.κ → 𝔸f E))
    (c c' : S.Classes) (s : S.ResidueGL) : Set (S.G E) :=
  S.a32RestrictedNearTerms T c c' s (L c (Subgroup.groupEquivQuotientProdSubgroup s).2)

/-- Literal indexing equivalence, with both terms sharing the same c,c',s. -/
def a32RestrictedAllPairsEquiv (T : Set (S.G E))
    (L : S.Classes → S.reducedImage besselS → Submodule (Ô E) (𝔰.κ → 𝔸f E)) :
    ↥(S.a32RestrictedAllPairs T L) ≃
      Σ c : S.Classes, Σ c' : S.Classes, Σ s : S.ResidueGL,
        ↥(S.a32RestrictedBlockTerms T L c c' s) × ↥(S.a32RestrictedBlockTerms T L c c' s) where
  toFun q := ⟨q.val.1,q.val.2.1.1,q.val.2.1.2,
    ⟨q.val.2.2.1,q.prop.2.1⟩,⟨q.val.2.2.2,q.prop.2.2⟩⟩
  invFun q := ⟨(q.1,((q.2.1,q.2.2.1),(q.2.2.2.1.val,q.2.2.2.2.val))),
    rfl,q.2.2.2.1.prop,q.2.2.2.2.prop⟩
  left_inv q := by rfl
  right_inv q := by rfl

/-- Exact collision square identity, valid even before finiteness is established. -/
theorem a32_restrictedAllPairs_encard_eq (T : Set (S.G E))
    (L : S.Classes → S.reducedImage besselS → Submodule (Ô E) (𝔰.κ → 𝔸f E)) :
    ((S.a32RestrictedAllPairs T L).encard : ℝ≥0∞) =
      ∑ c : S.Classes, ∑ c' : S.Classes, ∑ s : S.ResidueGL,
        ((S.a32RestrictedBlockTerms T L c c' s).encard : ℝ≥0∞)^2 := by
  rw [← ENNReal.tsum_set_one]
  have he := (S.a32RestrictedAllPairsEquiv T L).tsum_eq (fun _ => (1 : ℝ≥0∞))
  rw [he]
  simp only [ENNReal.tsum_sigma',tsum_fintype]
  congr 1; ext c
  congr 1; ext c'
  congr 1; ext s
  rw [ENNReal.tsum_prod']
  simp only [ENNReal.tsum_set_const, mul_one, pow_two]


end New.Filling
