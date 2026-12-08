-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Determinants.StructuralProperCorrectionCount
import OrbitalMasses.IntegralGeometry.StructuralSharedImage

/-! Actual proper-cell frame count at fixed Gram, now including the full
shared-vector image price. No middle-frame or final-residue multiplicity is
left as an assumed count. -/
noncomputable section
namespace New.Filling
open NumberField Matrix Module ENNReal
open scoped Classical
variable {E : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E]
  {𝔰 : Shape} (S : Filling E 𝔰) [S.IsAdmissible]

theorem a32_proper_fixed_gram_count {r : ℕ}
    (c : S.Classes) (t : S.reducedImage besselS) (A : Set (S.Classes × S.G E))
    (hnear : ∀p∈A,S.IsNearTermAt c t p)
    {j : Fin (𝔰.ϱ+2)} (hj : j.val≤𝔰.ϱ) (hcell : ∀p∈A,S.HasCellRank j p.2)
    {y : Matrix 𝔰.κ (Fin r) E} (hy : HasLeftInv y) (a : GL (Fin r) (𝔸f E)) (hr : r≤𝔰.k)
    (hL : ∀p∈A,colLattice (Ô E) (finAdeleMatrix y*a.val)≤S.termLattice c p.1 p.2)
    (p0 : S.Classes × S.G E) (_hp0 : p0∈A)
    (hZ : ∀p∈A,S.frameProducts p.2=S.frameProducts p0.2)
    (d' : (𝔸f E)ˣ) (hd' : d'.val=algebraMap E (𝔸f E) (S.frameModulus j (S.frameProducts p0.2))) :
    A.encard ≤ ENNReal.ofReal (S.b^(366*𝔰.n^4*numInfPlaces E)*
      (genIndex (algebraMap E (𝔸f E) ((S.M:E)^j.val*leadingMinor (S.frameProducts p0.2) j))^(𝔰.k-r)*
        discriminant r (colLattice (Ô E) (finAdeleMatrix y*a.val))^(2*j.val)*
        genIndex d'.val^(𝔰.ϱ*𝔰.n))) := by
  let color (p : A) := S.sharedVectors j p.val.2
  have hcolors := S.a32_shared_image_count hcell (fun p hp=>(hnear p hp).1.1.1)
    (fun p hp=>by obtain ⟨s,hs,_⟩ := (hnear p hp).2;exact ⟨s,hs⟩)
  have hcount : A.encard≤ENNReal.ofReal (S.b^(366*𝔰.n^4*numInfPlaces E))*
      ENNReal.ofReal (genIndex (algebraMap E (𝔸f E)
        ((S.M:E)^j.val*leadingMinor (S.frameProducts p0.2) j))^(𝔰.k-r)*
        discriminant r (colLattice (Ô E) (finAdeleMatrix y*a.val))^(2*j.val)*
        genIndex d'.val^(𝔰.ϱ*𝔰.n)) := by
    rw [← ENNReal.tsum_set_one]
    refine tsum_le_of_encard_range_le
      (R:=fun p q=>S.sharedVectors j p.2=S.sharedVectors j q.2) (w:=fun _=>1)
      (x:=ENNReal.ofReal (genIndex (algebraMap E (𝔸f E)
        ((S.M:E)^j.val*leadingMinor (S.frameProducts p0.2) j))^(𝔰.k-r)*
        discriminant r (colLattice (Ô E) (finAdeleMatrix y*a.val))^(2*j.val)*
        genIndex d'.val^(𝔰.ϱ*𝔰.n))) color hcolors (fun _ _ h=>h) ?_
    intro C hC q0 hq0 hshared
    rw [ENNReal.tsum_set_one]
    have hh := S.a32_proper_fixed_shared_count c t C (fun p hp=>hnear p (hC hp))
      hj (fun p hp=>hcell p (hC hp)) hy a hr (fun p hp=>hL p (hC hp)) q0 hq0
      (fun p hp=>(hZ p (hC hp)).trans (hZ q0 (hC hq0)).symm) hshared d'
      (by rw [hZ q0 (hC hq0)];exact hd')
    simpa only [hZ q0 (hC hq0)] using hh
  exact hcount.trans_eq (ENNReal.ofReal_mul (by positivity [S.b_pos])).symm

end New.Filling
