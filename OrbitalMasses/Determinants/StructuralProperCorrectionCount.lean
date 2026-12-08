-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Determinants.StructuralProjectedColorMove
import OrbitalMasses.Arithmetic.StructuralProperResidues
import OrbitalMasses.FourierAnalysis.WeightedSamePhaseCount

/-! Actual proper-cell frame count at fixed Gram and shared vectors. The
single intrinsic row-module color replaces the old separate lift/column
colors; its loss is raised to lattice corank, not lattice rank. -/
noncomputable section
namespace New.Filling
open NumberField Matrix Module A32.StructuralModuleKernel ENNReal
open scoped Classical
variable {E : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E]
  {𝔰 : Shape} (S : Filling E 𝔰) [S.IsAdmissible]

theorem a32_proper_fixed_shared_count {r : ℕ}
    (c : S.Classes) (t : S.reducedImage besselS) (A : Set (S.Classes × S.G E))
    (hnear : ∀ p∈A,S.IsNearTermAt c t p)
    {j : Fin (𝔰.ϱ+2)} (hj : j.val≤𝔰.ϱ) (hcell : ∀p∈A,S.HasCellRank j p.2)
    {y : Matrix 𝔰.κ (Fin r) E} (hy : HasLeftInv y) (a : GL (Fin r) (𝔸f E)) (hr : r≤𝔰.k)
    (hL : ∀p∈A,colLattice (Ô E) (finAdeleMatrix y*a.val)≤S.termLattice c p.1 p.2)
    (p0 : S.Classes × S.G E) (hp0 : p0∈A)
    (hZ : ∀p∈A,S.frameProducts p.2=S.frameProducts p0.2)
    (hshared : ∀p∈A,∀q∈A,S.sharedVectors j p.2=S.sharedVectors j q.2)
    (d' : (𝔸f E)ˣ) (hd' : d'.val=algebraMap E (𝔸f E) (S.frameModulus j (S.frameProducts p0.2))) :
    A.encard ≤ ENNReal.ofReal
      ((genIndex (algebraMap E (𝔸f E) ((S.M:E)^j.val*leadingMinor (S.frameProducts p0.2) j)))^(𝔰.k-r)*
        discriminant r (colLattice (Ô E) (finAdeleMatrix y*a.val))^(2*j.val)*
        genIndex d'.val^(𝔰.ϱ*𝔰.n)) := by
  let V := finAdeleMatrix y*a.val
  have hL0 : colLattice (Ô E) V≤S.classLatticeX₀ c := (hL p0 hp0).trans inf_le_left
  obtain ⟨s0,hs0,_⟩ := (hnear p0 hp0).2
  obtain ⟨hfinite,_⟩ := S.a32_projected_row_finite_card hs0 (hcell p0 hp0) hj
  let Q := S.a32ProjectedRowQuotient j p0.2
  let : Finite Q := hfinite
  let B := S.a32CorrectionPairing c V hL0
  let K := (matrixAction (Q:=Q) B).ker
  let : Fintype K := Fintype.ofFinite K
  have hcard := S.a32_actual_projected_kernel_bound hs0 (hcell p0 hp0) hj hy a hr hL0
  have hover (p : A) : ∃s,p.val.2∈S.termsOver c s p.val.1 := by
    obtain ⟨s,hs,_⟩ := (hnear p.val p.property).2
    exact ⟨s,hs⟩
  choose s hs using hover
  let color (p : A) : K := ⟨S.a32ProjectedSourceColor hs0 (hs p) (hcell p0 hp0)
    (hcell p.val p.property) hj (hZ p.val p.property),
    S.a32_projected_source_color_kernel hs0 (hs p) (hcell p0 hp0)
      (hcell p.val p.property) hj (hZ p.val p.property) (hL p0 hp0) (hL p.val p.property)⟩
  have hcolors : (Set.range color).encard≤ENNReal.ofReal (Nat.card K:ℝ) := by
    calc
      _ ≤ (Fintype.card K:ℝ≥0∞) := by
        have hh := Set.encard_le_card (s:=Set.range color)
        rw [ENat.card_eq_coe_fintype_card] at hh
        exact_mod_cast hh
      _ = _ := by simp [Nat.card_eq_fintype_card]
  let R (p q : S.Classes × S.G E) : Prop :=
    ∃u∈S.classUnipotent₀ c,framePartX₀ (u*q.2)=framePartX₀ p.2
  have hrel (p q : A) (hc : color p=color q) : R p q := by
    exact S.a32_same_projected_color_class_move hs0 (hs p) (hs q) (hcell p0 hp0)
      (hcell p.val p.property) (hcell q.val q.property) hj
      (hZ p.val p.property) (hZ q.val q.property) (congrArg Subtype.val hc).symm
  have hclasses (C : Set (S.Classes × S.G E)) (hC : C⊆A)
      (q0 : S.Classes × S.G E) (hq0 : q0∈C)
      (hcol : ∀p∈C,∀q∈C,R p q) : C.encard≤ENNReal.ofReal (genIndex d'.val^(𝔰.ϱ*𝔰.n)) := by
    have hm (p : S.Classes × S.G E) :
        ∃u : S.G E,p∈C→u∈S.classUnipotent₀ c ∧ framePartX₀ (u*p.2)=framePartX₀ q0.2 := by
      by_cases hp : p∈C
      · obtain ⟨u,hu,he⟩ := hcol q0 hq0 p hp
        exact ⟨u,fun _=>⟨hu,he⟩⟩
      · exact ⟨1,fun hp'=>False.elim (hp hp')⟩
    choose u hu using hm
    exact S.a32_proper_isotropic_residue_count c t C (fun p hp=>hnear p (hC hp))
      (fun p hp=>hZ p (hC hp)) (hcell p0 hp0).leadingMinor_ne_zero
      (fun p hp=>hcell p (hC hp)) (fun p hp q hq=>hshared p (hC hp) q (hC hq))
      (fun p hp=>(hu p hp).1) (fun p hp q hq=>(hu p hp).2.trans (hu q hq).2.symm) hd'
  have hcount : A.encard≤ENNReal.ofReal (Nat.card K:ℝ)*
      ENNReal.ofReal (genIndex d'.val^(𝔰.ϱ*𝔰.n)) := by
    rw [← ENNReal.tsum_set_one]
    refine tsum_le_of_encard_range_le (R:=R) (w:=fun _=>1)
      (x:=ENNReal.ofReal (genIndex d'.val^(𝔰.ϱ*𝔰.n))) color hcolors hrel ?_
    intro C hC q0 hq0 hcol
    rw [ENNReal.tsum_set_one]
    exact hclasses C hC q0 hq0 hcol
  calc
    _ ≤ _ := hcount
    _ ≤ ENNReal.ofReal
        (genIndex (algebraMap E (𝔸f E) ((S.M:E)^j.val*leadingMinor (S.frameProducts p0.2) j))^(𝔰.k-r)*
          discriminant r (colLattice (Ô E) V)^(2*j.val))*
        ENNReal.ofReal (genIndex d'.val^(𝔰.ϱ*𝔰.n)) := by gcongr
    _ = _ := (ENNReal.ofReal_mul ((Nat.cast_nonneg (Nat.card K)).trans hcard)).symm

end New.Filling
