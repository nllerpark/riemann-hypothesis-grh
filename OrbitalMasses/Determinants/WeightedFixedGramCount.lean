-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.FourierAnalysis.WeightedSamePhaseCount
import OrbitalMasses.OrbitalGeometry.WeightedFrameGaugeBudget

/-! Actual fixed-Gram common-corank-one frame count. Norm-one residual
phases and integral correction residues are both counted with their exact
source normalizations; arbitrary endpoint classes remain in the family. -/
noncomputable section
namespace New.Filling
open NumberField Matrix Module ENNReal
open scoped Classical
variable {E : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E]
  {𝔰 : Shape} (S : Filling E 𝔰) [S.IsAdmissible]

 theorem a32_fixed_gram_corank_one_count {r : ℕ}
    (c : S.Classes) (t : S.reducedImage besselS) (A : Set (S.Classes × S.G E))
    (hnear : ∀ p∈A, S.IsNearTermAt c t p)
    {y : Matrix 𝔰.κ (Fin r) E} (hy : HasLeftInv y) (a : GL (Fin r) (𝔸f E))
    (hr : r+1=𝔰.k)
    (hL : ∀ p∈A, colLattice (Ô E) (finAdeleMatrix y*a.val) ≤ S.termLattice c p.1 p.2)
    (p0 : S.Classes × S.G E) (hp0 : p0∈A) (hd0 : S.termDisc p0.2≠0)
    (hZ : ∀ p∈A, S.frameProducts p.2=S.frameProducts p0.2)
    (d d' : (𝔸f E)ˣ)
    (hd : d.val=algebraMap E (𝔸f E) ((S.M:E)*(S.frameProducts p0.2).det))
    (hd' : d'.val=algebraMap E (𝔸f E) (S.frameModulus ⊤ (S.frameProducts p0.2))) :
    A.encard ≤ ENNReal.ofReal
      (S.b^((296*𝔰.n^2+120*𝔰.n+2)*Core.numInfPlaces E)*
        (genIndex d.val^𝔰.ϱ*discriminant r (colLattice (Ô E) (finAdeleMatrix y*a.val))^(2*𝔰.ϱ))*
        genIndex d'.val^(𝔰.ϱ*𝔰.n)) := by
  obtain ⟨s0,hs0,_⟩ := (hnear p0 hp0).2
  have hex (p : A) : ∃ ζ∈S.a32ResidualPhases c p0.2,
      S.a32CofactorResidual p.val.2=ζ • S.a32CofactorResidual p0.2 := by
    obtain ⟨s,hs,_⟩ := (hnear p.val p.property).2
    exact S.a32_common_corank_one_mem_residualPhases hy hr (hL p0 hp0)
      (hL p.val p.property) hs (hZ p.val p.property) hd0
  choose color hcolor hphase using hex
  have hcolors : (Set.range color).encard ≤ ENNReal.ofReal
      (S.b^((296*𝔰.n^2+120*𝔰.n+2)*Core.numInfPlaces E)) := by
    have hsub : Set.range color⊆S.a32ResidualPhases c p0.2 := by
      rintro _ ⟨p,rfl⟩
      exact hcolor p
    exact (ENat.toENNReal_mono (Set.encard_mono hsub)).trans
      (S.a32_actual_residual_phase_count_rounded hs0 hd0 (hnear p0 hp0).1.1.1)
  let K : ℝ := (genIndex d.val^𝔰.ϱ*
    discriminant r (colLattice (Ô E) (finAdeleMatrix y*a.val))^(2*𝔰.ϱ))*
    genIndex d'.val^(𝔰.ϱ*𝔰.n)
  have hclasses (B : Set (S.Classes × S.G E)) (hB : B⊆A)
      (q0 : S.Classes × S.G E) (hq0 : q0∈B)
      (hv : ∀ p∈B,∀ q∈B,S.a32CofactorResidual p.2=S.a32CofactorResidual q.2) :
      B.encard ≤ ENNReal.ofReal K := by
    have hδ : S.termDisc q0.2≠0 := by simpa only [termDisc,hZ q0 (hB hq0)] using hd0
    have hh := S.a32_same_residual_frame_count c t B (fun p hp=>hnear p (hB hp)) hy a
      (by omega) (fun p hp=>hL p (hB hp)) q0 hq0 hδ
      (fun p hp=>(hZ p (hB hp)).trans (hZ q0 (hB hq0)).symm)
      (fun p hp=>hv p hp q0 hq0) d d'
      (by rw [hZ q0 (hB hq0)];exact hd) (by rw [hZ q0 (hB hq0)];exact hd')
    simpa only [show 𝔰.k-r=1 by omega,pow_one,mul_pow,← pow_mul,K] using hh
  have hcount : A.encard ≤ ENNReal.ofReal
      (S.b^((296*𝔰.n^2+120*𝔰.n+2)*Core.numInfPlaces E))*ENNReal.ofReal K := by
    rw [← ENNReal.tsum_set_one]
    refine tsum_le_of_encard_range_le (R:=fun p q=>S.a32CofactorResidual p.2=S.a32CofactorResidual q.2)
      (w:=fun _=>1) (x:=ENNReal.ofReal K) color hcolors ?_ ?_
    · intro p q hpq
      rw [hphase p,hphase q,hpq]
    · intro B hB q0 hq0 hv
      rw [ENNReal.tsum_set_one]
      exact hclasses B hB q0 hq0 hv
  convert hcount using 1
  rw [← ENNReal.ofReal_mul (by positivity [S.b_pos])]
  congr 1
  dsimp [K]
  ring

 theorem a32_fixed_gram_corank_one_count_rounded {r : ℕ}
    (c : S.Classes) (t : S.reducedImage besselS) (A : Set (S.Classes × S.G E))
    (hnear : ∀ p∈A, S.IsNearTermAt c t p)
    {y : Matrix 𝔰.κ (Fin r) E} (hy : HasLeftInv y) (a : GL (Fin r) (𝔸f E))
    (hr : r+1=𝔰.k)
    (hL : ∀ p∈A, colLattice (Ô E) (finAdeleMatrix y*a.val) ≤ S.termLattice c p.1 p.2)
    (hdisc : discriminant r (colLattice (Ô E) (finAdeleMatrix y*a.val))≤S.discriminantBound)
    (p0 : S.Classes × S.G E) (hp0 : p0∈A) (hd0 : S.termDisc p0.2≠0)
    (hZ : ∀ p∈A, S.frameProducts p.2=S.frameProducts p0.2) :
    A.encard ≤ ENNReal.ofReal (S.b^(982*𝔰.n^4*Core.numInfPlaces E)) := by
  let d : (𝔸f E)ˣ := Units.map (algebraMap E (𝔸f E)).toMonoidHom
    (Units.mk0 ((S.M:E)*(S.frameProducts p0.2).det) (S.a32_correction_modulus_ne_zero hd0))
  let d' : (𝔸f E)ˣ := Units.map (algebraMap E (𝔸f E)).toMonoidHom
    (Units.mk0 (S.frameModulus ⊤ (S.frameProducts p0.2))
      (frameModulus_ne_zero (S.hasCellRank_last hd0).leadingMinor_ne_zero))
  have hcount := S.a32_fixed_gram_corank_one_count c t A hnear hy a hr hL p0 hp0 hd0 hZ d d' rfl rfl
  have hpos : 0≤discriminant r (colLattice (Ô E) (finAdeleMatrix y*a.val)) :=
    (show IsLatticeOfRank r (colLattice (Ô E) (finAdeleMatrix y*a.val)) from ⟨y,a,hy,rfl⟩).discriminant_pos.le
  refine hcount.trans (ENNReal.ofReal_le_ofReal ?_)
  have hn := (hnear p0 hp0).1.1.1
  change _*genIndex (S.frameModulus ⊤ (S.frameProducts p0.2) : 𝔸f E)^(𝔰.ϱ*𝔰.n)≤_
  calc
    _ ≤ S.b^(640*𝔰.n^4*Core.numInfPlaces E)*S.b^(342*𝔰.n^4*Core.numInfPlaces E) := by
      exact mul_le_mul (S.a32_phase_correction_budget hn hpos hdisc)
        (S.a32_final_isotropic_gauge_budget hn) (pow_nonneg (genIndex_pos d').le _)
        (by positivity [S.b_pos])
    _ = _ := by rw [← pow_add];congr 1;ring

end New.Filling
