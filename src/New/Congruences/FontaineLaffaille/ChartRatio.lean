/-
Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
-/
import New.Congruences.FontaineLaffaille.ChartFreeRatio
import New.Congruences.FontaineLaffaille.O5ChartFreeClosure
import Lib.PadicHodge.Kisin.KummerChartExistence

/-! Compatibility with the chart supplied in the manuscript hypotheses. -/

noncomputable section

namespace New.Congruences.FontaineLaffaille

open New New.Period New.Lift O5ChartFree Algebra algebraMap

variable {p : ℕ} [ThePrime p]

/-- Every element fixing the canonical unramified field fixes the coefficients of
the finite residue field pointwise. -/
theorem unramifiedSubgroup_fixes_flatFq (f : ℕ+) (g : unramifiedSubgroup p f)
    (x : flatFq (p := p) f) : (g : Gp p) • (x : OFlat) = x.1 := by
  have ht := teichmuller_mem_bmaxFixed_unramifiedSubgroup f x g
  let w : Ainf (p := p) := WittVector.teichmuller p x.1
  have htB : algebraMap Ainf Bmax ((g : Gp p) • w) = algebraMap Ainf Bmax w :=
    (smul_algebraMap_eq_algebraMap_smul (g : Gp p) w).symm.trans ht
  have ht' : (g : Gp p) • w = w := by
    apply (algebraMap.coe_inj Ainf BdR).mp
    simpa [← IsScalarTower.algebraMap_apply Ainf Bmax BdR] using
      congrArg (algebraMap Bmax BdR) htB
  exact congrArg (fun z : Ainf => z.coeff 0) ht'

variable [Γ : GroupOverGp p]

/-- For the given unramified chart, the image of the group contains the canonical
unramified subgroup at the chart's residue degree. -/
theorem unramifiedSubgroup_le_range_of_chart (k : KummerChart Γ) (hu : k.IsUnramified) :
    unramifiedSubgroup p k.f ≤ Γ.overGp.toGp.range := by
  intro g hg
  have hW : FixesLambda k.f g := by
    intro w
    ext j
    exact unramifiedSubgroup_fixes_flatFq k.f ⟨g, hg⟩ (w.coeff j)
  have hθ := k.chart.theta_E
  rw [hu.1] at hθ
  change theta ((k.z : Ainf) + (p : Ainf)) = 0 at hθ
  rw [map_add, map_natCast] at hθ
  have hθ' := eq_neg_of_add_eq_zero_left hθ
  obtain ⟨γ, hγ⟩ := k.isChartOf g ⟨hW, by
    change g • theta (k.z : Ainf) = theta (k.z : Ainf)
    rw [hθ']; simp⟩
  exact ⟨γ.val, hγ⟩

/-- The fixed field of the given group lies in the canonical unramified field. -/
theorem localFieldOf_le_unramifiedField_of_chart (k : KummerChart Γ) (hu : k.IsUnramified) :
    localFieldOf (p := p) Γ ≤ unramifiedField p k.f := by
  rw [← localFieldOf_unramifiedSubgroup]
  intro z hz
  apply mem_localFieldOf.mpr
  intro g
  obtain ⟨γ, hγ⟩ := unramifiedSubgroup_le_range_of_chart k hu g.prop
  change (g : Gp p) z = z
  rw [← hγ]
  exact mem_localFieldOf.mp hz γ

/-- Under the manuscript degree equality, the two embedded fields coincide. -/
theorem localFieldOf_eq_unramifiedField_of_chart (k : KummerChart Γ) (hu : k.IsUnramified)
    (hdeg : k.f.val = Γ.overGp.toGp.range.index) :
    localFieldOf (p := p) Γ = unramifiedField p k.f := by
  apply IntermediateField.eq_of_le_of_finrank_eq (localFieldOf_le_unramifiedField_of_chart k hu)
  rw [unramifiedField.finrank_eq]
  exact (finrank_fixedFieldOf Γ.overGp.toGp.range).trans hdeg.symm

omit Γ in
/-- Unramified period lifting descends to any fixed field contained in a
canonical unramified field inside the chosen algebraic closure. -/
theorem isUnramifiedBaseCF_of_localField_le {G : Type*} [Group G] [OverGp G p]
    (f : ℕ+) (hK : localFieldOf (p := p) G ≤ unramifiedField p f) :
    IsUnramifiedBaseCF (p := p) G := by
  intro z hz
  have hz' : z ∈ localFieldOf (p := p) (unramifiedSubgroup p f) := by
    rw [localFieldOf_unramifiedSubgroup]
    exact hK hz
  obtain ⟨c, hc⟩ := isUnramifiedBaseCF_unramifiedSubgroup (p := p) f z hz'
  refine ⟨⟨c.1, ?_⟩, hc⟩
  intro γ
  apply (algebraMap.coe_inj Bmax BdR).mp
  change algebraMap Bmax BdR (toGp γ • c.val) = algebraMap Bmax BdR c.val
  calc
    _ = toGp γ • algebraMap Bmax BdR c.val :=
      (smul_algebraMap_eq_algebraMap_smul (toGp γ) c.val).symm
    _ = _ := by rw [hc]; simpa using mem_localFieldOf.mp hz γ

/-- The original unramified chart provides a period lift for every element of
the manuscript fixed field, without any degree equality. -/
theorem isUnramifiedBaseCF_of_given_chart (k : KummerChart Γ) (hu : k.IsUnramified) :
    IsUnramifiedBaseCF (p := p) Γ :=
  isUnramifiedBaseCF_of_localField_le k.f (localFieldOf_le_unramifiedField_of_chart k hu)

omit Γ in
/-- The residue stabilizer hypothesis `hψ` implies the unramified period lift required for
the crystalline Tate dual. -/
theorem isUnramifiedBaseCF_of_residue_stabilizer {G k : Type*} [Group G] [OverGp G p]
    [Field k] [CharP k p] [Fintype k] (ι : k →+* OFlat (p := p))
    (hψ : ∀ g : Gp p, (∀ x : k, g • ι x = ι x) → g ∈ Set.range (toGp : G → Gp p)) :
    IsUnramifiedBaseCF (p := p) G := by
  obtain ⟨f, _, hf⟩ := FiniteField.card k p
  apply isUnramifiedBaseCF_of_localField_le f
  rw [← localFieldOf_unramifiedSubgroup]
  intro z hz
  apply mem_localFieldOf.mpr
  intro g
  have hg (x : k) : (g : Gp p) • ι x = ι x := by
    have hx : ι x ∈ flatFq (p := p) f := by
      change iterateFrobenius _ p f.val (ι x) = ι x
      rw [iterateFrobenius_def, ← hf, ← map_pow, FiniteField.pow_card]
    exact unramifiedSubgroup_fixes_flatFq f g ⟨ι x, hx⟩
  obtain ⟨γ, hγ⟩ := hψ g hg
  change (g : Gp p) z = z
  rw [← hγ]
  exact mem_localFieldOf.mp hz γ

/-- A Witt presentation of an arbitrary nonzero-denominator ratio fixed by the
full manuscript group. -/
theorem exists_witt_ratio_of_given_chart (k : KummerChart Γ) (hu : k.IsUnramified)
    {a b : Bmax (p := p)} (hb : b ≠ 0)
    (h : ∀ g : Γ, b * toGp g • a = toGp g • b * a) :
    ∃ (d : ℕ+) (n : ℕ) (w : WittFq d), (p : Bmax) ^ n * a = (w : Ainf) * b :=
  exists_witt_ratio_of_unramifiedBase (isUnramifiedBaseCF_of_given_chart k hu) hb h

end New.Congruences.FontaineLaffaille
