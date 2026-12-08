-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import New.Spanning.SecondMoment.SpanningTheorem

/-! Single-prime Levi marginals of the genuine, full Bessel source.
The arithmetic trace is the regular trace on each split-prime Levi. -/
noncomputable section
namespace New.Filling
open Matrix Complex Module InnerProductSpace EuclideanSpace Finset Fintype
open scoped Classical
attribute [local instance low] Fintype.ofFinite
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰} [S.IsAdmissible]

omit [S.IsAdmissible] in
lemma reducedChar_zero_of_levi {s : S.ResidueGL} (hs : s ∈ S.reducedImage besselH)
    (hne : s ≠ 1) : S.reducedChar s = 0 := by
  rw [reducedChar, dite_eq_right]
  rintro ⟨g,hg,heq⟩
  exact hne (Subgroup.disjoint_def.mp S.disjoint_reducedImage_besselU_besselH ⟨g,hg,heq⟩ hs)

end New.Filling
