-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Determinants.WeightedCorrectionColors

/-! Actual fixed-Gram, fixed-residual source frame count. Correction colors
are finite by the proved adelic theorem; equal colors are reconstructed by
allowed source moves before the final isotropic residue count. -/
noncomputable section
namespace New.Filling
open NumberField Matrix Module A32.AnalyticFiniteKernel ENNReal
open scoped Classical
variable {E : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E]
  {𝔰 : Shape} (S : Filling E 𝔰) [S.IsAdmissible]

 theorem a32_same_residual_frame_count {r : ℕ}
    (c : S.Classes) (t : S.reducedImage besselS) (A : Set (S.Classes × S.G E))
    (hnear : ∀ p ∈ A, S.IsNearTermAt c t p)
    {y : Matrix 𝔰.κ (Fin r) E} (hy : HasLeftInv y) (a : GL (Fin r) (𝔸f E))
    (hr : r≤𝔰.k)
    (hL : ∀ p ∈ A, colLattice (Ô E) (finAdeleMatrix y*a.val) ≤ S.termLattice c p.1 p.2)
    (p0 : S.Classes × S.G E) (hp0 : p0∈A) (hd0 : S.termDisc p0.2≠0)
    (hZ : ∀ p∈A, S.frameProducts p.2=S.frameProducts p0.2)
    (hv : ∀ p∈A, S.a32CofactorResidual p.2=S.a32CofactorResidual p0.2)
    (d d' : (𝔸f E)ˣ)
    (hd : d.val=algebraMap E (𝔸f E) ((S.M:E)*(S.frameProducts p0.2).det))
    (hd' : d'.val=algebraMap E (𝔸f E) (S.frameModulus ⊤ (S.frameProducts p0.2))) :
    A.encard ≤ ENNReal.ofReal
      ((genIndex d.val^(𝔰.k-r)*discriminant r (colLattice (Ô E) (finAdeleMatrix y*a.val))^2)^𝔰.ϱ*
        genIndex d'.val^(𝔰.ϱ*𝔰.n)) := by
  let V := finAdeleMatrix y*a.val
  have hL0 : colLattice (Ô E) V ≤ S.classLatticeX₀ c := (hL p0 hp0).trans inf_le_left
  obtain ⟨s0,hs0,_⟩ := (hnear p0 hp0).2
  have hdint : d.val∈Ô E := by
    rw [hd]
    exact algebraMap_mem_Ô.mpr (S.a32_integral_correction_modulus hs0)
  obtain ⟨hfinite,hcard⟩ := S.a32_actual_correction_quotient_bound c hy a hr hL0 d hdint
  let Q := S.a32CorrectionQuotient c V hL0 d
  let : Finite Q := hfinite
  let : Fintype Q := Fintype.ofFinite Q
  have hex (p : A) : ∃ η : Matrix 𝔰.κ (Fin 𝔰.ϱ) E,
      framePartX₀ p.val.2-framePartX₀ p0.2=
        (S.M:E) • (η*isotropicRows (S.frameProducts p0.2)) ∧
      ∀ j, (S.a32ClassBasisCoordinates c*finAdeleMatrix η).col j ∈
        correctionModule (Ô E) (S.a32CorrectionPairing c V hL0) d := by
    obtain ⟨s,hs,_⟩ := (hnear p.val p.property).2
    exact S.a32_source_correction_columns hs0 hs (hL p0 hp0) (hL p.val p.property)
      (hZ p.val p.property) hd0 (hv p.val p.property) d hd
  choose η hη hmem using hex
  let color (p : A) : Fin 𝔰.ϱ→Q := S.a32CorrectionColor c V hL0 d (η p) (hmem p)
  have hcolors : (Set.range color).encard ≤ ENNReal.ofReal ((Nat.card Q:ℝ)^𝔰.ϱ) := by
    calc
      _ ≤ (Fintype.card (Fin 𝔰.ϱ→Q) : ℝ≥0∞) := by
        have hh := (Set.encard_le_card (s:=Set.range color))
        rw [ENat.card_eq_coe_fintype_card] at hh
        exact_mod_cast hh
      _ = _ := by simp [Nat.card_eq_fintype_card]
  let R (p q : S.Classes × S.G E) : Prop :=
    ∃ u∈S.classUnipotent₀ c,framePartX₀ (u*q.2)=framePartX₀ p.2
  have hrel (p q : A) (hc : color p=color q) : R p q := by
    exact S.a32_same_correction_color_move c V hL0 d
      (hZ p.val p.property) (hZ q.val q.property) (hη p) (hη q) (hmem p) (hmem q) hc
  have hclasses (B : Set (S.Classes × S.G E)) (hB : B⊆A)
      (q0 : S.Classes × S.G E) (hq0 : q0∈B)
      (hcol : ∀ p∈B,∀ q∈B,R p q) :
      B.encard ≤ ENNReal.ofReal (genIndex d'.val^(𝔰.ϱ*𝔰.n)) := by
    have hm (p : S.Classes × S.G E) :
        ∃ u : S.G E, p∈B → u∈S.classUnipotent₀ c ∧
          framePartX₀ (u*p.2)=framePartX₀ q0.2 := by
      by_cases hp : p∈B
      · obtain ⟨u,hu,he⟩ := hcol q0 hq0 p hp
        exact ⟨u,fun _=>⟨hu,he⟩⟩
      · exact ⟨1,fun hp'=>False.elim (hp hp')⟩
    choose u hu using hm
    apply S.a32_nonsingular_isotropic_residue_count c t B (fun p hp=>hnear p (hB hp))
      (fun p hp=>hZ p (hB hp)) (S.hasCellRank_last hd0).leadingMinor_ne_zero
      (fun p hp=>(hu p hp).1) (fun p hp q hq=>(hu p hp).2.trans (hu q hq).2.symm) hd'
  have hcount : A.encard ≤ ENNReal.ofReal ((Nat.card Q:ℝ)^𝔰.ϱ)*
      ENNReal.ofReal (genIndex d'.val^(𝔰.ϱ*𝔰.n)) := by
    rw [← ENNReal.tsum_set_one]
    refine tsum_le_of_encard_range_le (R:=R) (w:=fun _=>1)
      (x:=ENNReal.ofReal (genIndex d'.val^(𝔰.ϱ*𝔰.n))) color hcolors hrel ?_
    intro B hB q0 hq0 hcol
    rw [ENNReal.tsum_set_one]
    exact hclasses B hB q0 hq0 hcol
  calc
    _ ≤ _ := hcount
    _ ≤ ENNReal.ofReal
        ((genIndex d.val^(𝔰.k-r)*discriminant r (colLattice (Ô E) (finAdeleMatrix y*a.val))^2)^𝔰.ϱ)*
        ENNReal.ofReal (genIndex d'.val^(𝔰.ϱ*𝔰.n)) := by
      gcongr
    _ = _ := (ENNReal.ofReal_mul (by positivity [genIndex_pos d])).symm

end New.Filling
