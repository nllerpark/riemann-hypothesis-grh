-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.OrbitalGeometry.WeightedPairLatticeColoring

/-! Exact same-link rank, separated from all numerical pair pricing. -/
noncomputable section
namespace New.Filling
open NumberField Matrix Module
open scoped Classical
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

 theorem a32_same_link_common_finrank {γ γ' : S.G E}
    (hδ : S.termDisc γ≠0) (hlink : link γ=link γ') :
    finrank E (commonLink γ γ')+1=𝔰.k := by
  have he : commonLink γ γ'=commonLink γ γ := by
    simp only [commonLink,← hlink]
  rw [he,commonLink_self]
  exact finrank_linkedX₀_add_one hδ

 theorem a32_same_link_mem_nonsingular_corank_one [HasPrimitiveRoot5040 E] [S.IsAdmissible]
    {c c' : S.Classes} {γ γ' : S.G E}
    (hq : S.IsNearPairOverAgreeingBlock c c' (γ,γ')) (hsame : S.InSameLinkClass γ γ') :
    (γ,γ')∈S.a32NonsingularCorankOnePairs c c' := by
  exact ⟨⟨hq,S.a32_same_link_common_finrank hsame.1 hsame.2.2,
    hq.corank_le_and_pairDiscriminant_le.2⟩,hsame.1,hsame.2.1⟩

end New.Filling
