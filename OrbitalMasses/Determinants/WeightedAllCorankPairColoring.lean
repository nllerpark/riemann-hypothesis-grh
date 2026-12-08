-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
/-
Adapted material and project-specific additions.
Upstream proof: Levent Alpöge. Readable edition: Copyright 2026 Anthropic, PBC.
Modifications and original contributions: Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
Source details and retained third-party credits: FILE_PROVENANCE_MANIFEST.tsv and ATTRIBUTION.md.
-/
import OrbitalMasses.OrbitalGeometry.WeightedAllCorankFrameCount

/-! Nonsingular pairs in every corank are colored by their ACTUAL pair lattice and
Bessel label. The new independent frame count controls each fiber. The lattice
inventory sum remains explicit; the original numerical pair-count theorem is
not used. -/
noncomputable section
namespace New.Filling
open NumberField Matrix Module Fintype ENNReal Pointwise
open scoped Classical
variable {E : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E]
  {𝔰 : Shape} (S : Filling E 𝔰) [S.IsAdmissible]

 def a32NonsingularAllCorankPairs (l : ℕ) (c c' : S.Classes) : Set (S.G E × S.G E) :=
  {q | q∈S.boundedDiscNearPairs l c c' ∧ S.termDisc q.1≠0 ∧ S.termDisc q.2≠0}

 theorem a32_all_corank_pairDiscriminant_inv_le_inventory {c : S.Classes} {r l : ℕ}
    (hr : r+l=𝔰.k) :
    (∑c' : S.Classes,∑'q : S.a32NonsingularAllCorankPairs l c c',
      ENNReal.ofReal (S.pairDiscriminant c c' q.val.1 q.val.2^𝔰.k)⁻¹) ≤
      Nat.card (S.reducedImage besselS)*
        (∑'L : S.ClassBoundedDiscLattice c r,
          ENNReal.ofReal (discriminant r L.val^𝔰.k)⁻¹)*
        ENNReal.ofReal (S.b^(2*((406*l+492)*𝔰.n^4*Core.numInfPlaces E))) := by
  let terms : S.reducedImage besselS × S.ClassBoundedDiscLattice c r → Set (S.Classes × S.G E) :=
    fun (t,L)=>{p | S.IsNearTermAt c t p ∧ S.termDisc p.2≠0 ∧ L.val≤S.termLattice c p.1 p.2}
  let termPair : (Σc' : S.Classes,S.a32NonsingularAllCorankPairs l c c') →
      (S.Classes × S.G E) × (S.Classes × S.G E)
    | ⟨c',⟨(γ,γ'),_⟩⟩ => ((c',γ),(c',γ'))
  have hinj : Function.Injective termPair := by
    rintro ⟨c',⟨γ,γ'⟩,hγ⟩ ⟨c'',⟨δ,δ'⟩,hδ⟩ he
    obtain ⟨⟨rfl,rfl⟩,_,rfl⟩ : (c'=c'' ∧ γ=δ) ∧ c'=c'' ∧ γ'=δ' := by
      simpa only [termPair,Prod.mk.injEq] using he
    rfl
  rw [← tsum_fintype (L:=.unconditional _),← ENNReal.tsum_sigma]
  refine (tsum_le_tsum_mul_of_encard_le
    (x:=ENNReal.ofReal (S.b^(2*((406*l+492)*𝔰.n^4*Core.numInfPlaces E))))
    (w:=fun (_,L)=>ENNReal.ofReal (discriminant r L.val^𝔰.k)⁻¹)
    (fun i y=>termPair i∈terms y ×ˢ terms y) ?_ ?_).trans_eq ?_
  · rintro ⟨c',⟨γ,γ'⟩,⟨hpair,hlink,hdisc⟩,hγ,hγ'⟩
    obtain rfl : r=finrank E (commonLink γ γ') := Nat.add_right_cancel (hr.trans hlink.symm)
    obtain ⟨t,ht⟩ := exists_isLabelledPair_of_isNearPairOverAgreeingBlock hpair
    let L : S.ClassBoundedDiscLattice c (finrank E (commonLink γ γ')) :=
      ⟨S.pairLattice c c' γ γ',ht.isLatticeOfRank,ht.le_classLatticeX₀,hdisc⟩
    have hl : (c',γ)∈terms (t,L) := ⟨ht.isNearTermAt_left,hγ,ht.le_termLattice_left⟩
    have hh : (c',γ')∈terms (t,L) := ⟨ht.isNearTermAt_right,hγ',ht.le_termLattice_right⟩
    exact ⟨(t,L),Set.mk_mem_prod hl hh,rfl⟩
  · rintro ⟨t,⟨L,hL,hle,hdisc⟩⟩
    let B : Set (S.Classes × S.G E) := terms (t,⟨L,hL,hle,hdisc⟩)
    have hB : (B.encard : ℝ≥0∞)^2≤ENNReal.ofReal (S.b^(2*((406*l+492)*𝔰.n^4*Core.numInfPlaces E))) :=
      S.a32_nonsingular_common_all_corank_pair_count c t L hL hr hdisc
    calc ((termPair ⁻¹' (B ×ˢ B)).encard : ℝ≥0∞)
        ≤ (B ×ˢ B).encard := by
          exact_mod_cast Set.encard_le_encard_of_injOn (Set.mapsTo_preimage termPair (B ×ˢ B)) hinj.injOn
      _ = (B.encard : ℝ≥0∞)^2 := by rw [Set.encard_prod,ENat.toENNReal_mul,pow_two]
      _ ≤ _ := hB
  · simp [ENNReal.tsum_prod']

 theorem a32_all_corank_pairDiscriminant_inv_sum_le_inventory {r l : ℕ}
    (hr : r+l=𝔰.k) :
    (∑c : S.Classes,∑c' : S.Classes,∑'q : S.a32NonsingularAllCorankPairs l c c',
      ENNReal.ofReal (S.pairDiscriminant c c' q.val.1 q.val.2^𝔰.k)⁻¹) ≤
      Nat.card (S.reducedImage besselS)*
        (∑c : S.Classes,∑'L : S.ClassBoundedDiscLattice c r,
          ENNReal.ofReal (discriminant r L.val^𝔰.k)⁻¹)*
        ENNReal.ofReal (S.b^(2*((406*l+492)*𝔰.n^4*Core.numInfPlaces E))) := by
  calc
    _ ≤ ∑c : S.Classes,Nat.card (S.reducedImage besselS)*
        (∑'L : S.ClassBoundedDiscLattice c r,
          ENNReal.ofReal (discriminant r L.val^𝔰.k)⁻¹)*
        ENNReal.ofReal (S.b^(2*((406*l+492)*𝔰.n^4*Core.numInfPlaces E))) :=
      Finset.sum_le_sum fun _ _=>S.a32_all_corank_pairDiscriminant_inv_le_inventory hr
    _ = _ := by rw [← Finset.sum_mul,← Finset.mul_sum]

 theorem a32_all_corank_pairDiscriminant_inv_le_inventory_tail {c : S.Classes} {r l : ℕ}
    (hr : r+l=𝔰.k) (hl : l≤𝔰.n^3) :
    (∑c' : S.Classes,∑'q : S.a32NonsingularAllCorankPairs l c c',
      ENNReal.ofReal (S.pairDiscriminant c c' q.val.1 q.val.2^𝔰.k)⁻¹) ≤
      Nat.card (S.reducedImage besselS)*
        (∑'L : S.ClassBoundedDiscLattice c r,
          ENNReal.ofReal (discriminant r L.val^𝔰.k)⁻¹)*ENNReal.ofReal S.tailScale := by
  exact (S.a32_all_corank_pairDiscriminant_inv_le_inventory hr).trans
    (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (S.a32_all_corank_squared_count_le_tailScale hl)))

end New.Filling
