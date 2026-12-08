-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.FourierAnalysis.WeightedSamePhaseCount

/-! Exact fixed-Gram assembly for every corank. A displayed bound for the
actual residual image is multiplied by the independently proved correction
quotient and final source isotropic residue cost. -/
noncomputable section
namespace New.Filling
open NumberField Matrix Module ENNReal
open scoped Classical
variable {E : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E]
  {𝔰 : Shape} (S : Filling E 𝔰) [S.IsAdmissible]

 set_option maxHeartbeats 400000 in
 theorem a32_fixed_gram_residual_count {r : ℕ}
    (c : S.Classes) (t : S.reducedImage besselS) (A : Set (S.Classes × S.G E))
    (hnear : ∀ p∈A, S.IsNearTermAt c t p)
    {y : Matrix 𝔰.κ (Fin r) E} (hy : HasLeftInv y) (a : GL (Fin r) (𝔸f E))
    (hr : r≤𝔰.k)
    (hL : ∀ p∈A, colLattice (Ô E) (finAdeleMatrix y*a.val) ≤ S.termLattice c p.1 p.2)
    (p0 : S.Classes × S.G E) (hd0 : S.termDisc p0.2≠0)
    (hZ : ∀ p∈A, S.frameProducts p.2=S.frameProducts p0.2)
    (d d' : (𝔸f E)ˣ)
    (hd : d.val=algebraMap E (𝔸f E) ((S.M:E)*(S.frameProducts p0.2).det))
    (hd' : d'.val=algebraMap E (𝔸f E) (S.frameModulus ⊤ (S.frameProducts p0.2)))
    {X : ℝ≥0∞}
    (hres : ((fun p : S.Classes × S.G E=>S.a32CofactorResidual p.2) '' A).encard≤X) :
    A.encard ≤ X*ENNReal.ofReal
      ((genIndex d.val^(𝔰.k-r)*discriminant r (colLattice (Ô E) (finAdeleMatrix y*a.val))^2)^𝔰.ϱ*
        genIndex d'.val^(𝔰.ϱ*𝔰.n)) := by
  let color : A → (𝔰.κ→E) := fun p=>S.a32CofactorResidual p.val.2
  have hcolors : (Set.range color).encard≤X := by
    have hsub : Set.range color⊆(fun p : S.Classes × S.G E=>S.a32CofactorResidual p.2) '' A := by
      rintro _ ⟨p,rfl⟩
      exact ⟨p.val,p.property,rfl⟩
    exact (ENat.toENNReal_mono (Set.encard_mono hsub)).trans hres
  let K : ℝ := (genIndex d.val^(𝔰.k-r)*
    discriminant r (colLattice (Ô E) (finAdeleMatrix y*a.val))^2)^𝔰.ϱ*
    genIndex d'.val^(𝔰.ϱ*𝔰.n)
  have hclasses (B : Set (S.Classes × S.G E)) (hB : B⊆A)
      (q0 : S.Classes × S.G E) (hq0 : q0∈B)
      (hv : ∀ p∈B,∀ q∈B,S.a32CofactorResidual p.2=S.a32CofactorResidual q.2) :
      B.encard ≤ ENNReal.ofReal K := by
    have hδ : S.termDisc q0.2≠0 := by simpa only [termDisc,hZ q0 (hB hq0)] using hd0
    have hh := S.a32_same_residual_frame_count c t B (fun p hp=>hnear p (hB hp)) hy a hr
      (fun p hp=>hL p (hB hp)) q0 hq0 hδ
      (fun p hp=>(hZ p (hB hp)).trans (hZ q0 (hB hq0)).symm)
      (fun p hp=>hv p hp q0 hq0) d d'
      (by rw [hZ q0 (hB hq0)];exact hd) (by rw [hZ q0 (hB hq0)];exact hd')
    exact hh
  change (A.encard : ℝ≥0∞)≤X*ENNReal.ofReal K
  rw [← ENNReal.tsum_set_one]
  refine tsum_le_of_encard_range_le (α:=S.Classes × S.G E) (β:=𝔰.κ→E) (A:=A) (N:=X)
    (R:=fun (p q : S.Classes × S.G E)=>S.a32CofactorResidual p.2=S.a32CofactorResidual q.2)
    (w:=fun _=>1) (x:=ENNReal.ofReal K) color hcolors (fun _ _ h=>h) ?_
  intro B hB q0 hq0 hv
  rw [ENNReal.tsum_set_one]
  exact hclasses B hB q0 hq0 hv

end New.Filling
