-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import New.Spanning.RemainingTerms.Sum

/-! Actual squared-block collision bookkeeping for one chosen containing lattice
per base class and Bessel label. Endpoint classes and residue blocks are retained
in the source; the reduction is erased only using its actual uniqueness theorem.
This does not count the inventory of possible containing lattices. -/
noncomputable section
namespace New.Filling
open NumberField Matrix Module Fintype ENNReal
open scoped Classical BigOperators
attribute [local instance low] Fintype.ofFinite
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

/-- The terms in the exact open-block majorant, with a containing lattice restriction. -/
def a32RestrictedNearTerms (T : Set (S.G E)) (c c' : S.Classes) (s : S.ResidueGL)
    (L : Submodule (Ô E) (𝔰.κ → 𝔸f E)) : Set (S.G E) :=
  {γ | γ ∈ T ∧ γ ∈ S.termsOver c s c' ∧ S.IsNearRepresentative c c' γ ∧
    L ≤ S.termLattice c c' γ}

/-- Actual pairs in the same amplitude block, with its Bessel label retained. -/
def a32RestrictedLabelPairs (T : Set (S.G E)) (c : S.Classes)
    (t : S.reducedImage besselS) (L : Submodule (Ô E) (𝔰.κ → 𝔸f E)) :
    Set ((S.Classes × S.ResidueGL) × (S.G E × S.G E)) :=
  {q | (Subgroup.groupEquivQuotientProdSubgroup q.1.2).2 = t ∧
    q.2.1 ∈ S.a32RestrictedNearTerms T c q.1.1 q.1.2 L ∧
    q.2.2 ∈ S.a32RestrictedNearTerms T c q.1.1 q.1.2 L}

/-- Erasing the residue block loses no multiplicity when the base class is fixed. -/
theorem a32_restrictedPair_injOn (T : Set (S.G E)) (c : S.Classes)
    (t : S.reducedImage besselS) (L : Submodule (Ô E) (𝔰.κ → 𝔸f E)) :
    Set.InjOn (fun q : (S.Classes × S.ResidueGL) × (S.G E × S.G E) =>
      ((q.1.1,q.2.1),(q.1.1,q.2.2))) (S.a32RestrictedLabelPairs T c t L) := by
  rintro ⟨⟨c',s⟩,γ,δ⟩ h ⟨⟨c'',s'⟩,γ',δ'⟩ h' he
  obtain ⟨⟨rfl,rfl⟩,_,rfl⟩ : (c'=c'' ∧ γ=γ') ∧ (c'=c'' ∧ δ=δ') := by
    simpa only [Prod.mk.injEq] using he
  have hs : s=s' := eq_of_mem_termsOver h.2.1.2.1 h'.2.1.2.1
  subst s'
  rfl


/-- All actual same-block pairs, allowing one specified lattice per (c,t). -/
def a32RestrictedAllPairs (T : Set (S.G E))
    (L : S.Classes → S.reducedImage besselS → Submodule (Ô E) (𝔰.κ → 𝔸f E)) :
    Set (S.Classes × ((S.Classes × S.ResidueGL) × (S.G E × S.G E))) :=
  {q | q.2 ∈ S.a32RestrictedLabelPairs T q.1
    (Subgroup.groupEquivQuotientProdSubgroup q.2.1.2).2
    (L q.1 (Subgroup.groupEquivQuotientProdSubgroup q.2.1.2).2)}


end New.Filling
