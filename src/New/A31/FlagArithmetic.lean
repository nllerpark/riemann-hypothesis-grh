/-
Adapted material and project-specific additions.
Upstream proof: Levent Alpöge. Readable edition: Copyright 2026 Anthropic, PBC.
Modifications and original contributions: Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
Source details and retained third-party credits: FILE_PROVENANCE_MANIFEST.tsv and ATTRIBUTION.md.
-/
import New.A31.FlagProduct
noncomputable section
namespace New.FlagBlocks
open Matrix Finset Fintype Real Complex
open scoped Classical
variable {n m k K : Type*} [Fintype n] [DecidableEq n] [Fintype m] [Field k] [Field K]

lemma transportVector (e : K ≃+* k) (A : Matrix n m K) (z : m → k) :
    e ∘ (A *ᵥ (e.symm ∘ z)) = (A.map e) *ᵥ z := by
  ext i
  change e.toRingHom ((A *ᵥ (e.symm ∘ z)) i) = _
  rw [e.toRingHom.map_mulVec]
  have h : e.toRingHom ∘ (e.symm ∘ z) = z := funext fun a ↦ e.apply_symm_apply _
  rw [h]; rfl

/-- Descent of a stabilizer identity to the original residue field. -/
lemma fixes_native (e : K ≃+* k) (A : Matrix n m K) (g : Matrix n n K) (z : m → k)
    (h : (A.map e) *ᵥ z = (g.map e) *ᵥ ((A.map e) *ᵥ z)) :
    A *ᵥ (e.symm ∘ z) = g *ᵥ (A *ᵥ (e.symm ∘ z)) := by
  funext j
  apply e.injective
  change (e ∘ (A *ᵥ (e.symm ∘ z))) j = e.toRingHom ((g *ᵥ (A *ᵥ (e.symm ∘ z))) j)
  rw [transportVector, e.toRingHom.map_mulVec]
  change ((A.map e) *ᵥ z) j = ((g.map e) *ᵥ (e ∘ (A *ᵥ (e.symm ∘ z)))) j
  rw [transportVector]
  exact congrFun h j
end New.FlagBlocks

namespace New.Filling
open Matrix Complex Module InnerProductSpace EuclideanSpace Finset Fintype
open scoped Classical
attribute [local instance low] Fintype.ofFinite
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰} [S.IsAdmissible]

def minorFrame (w : S.chosenPlaces 0) (l : Fin 𝔰.n) :
    Matrix 𝔰.BesselIndex (Fin l.castSucc) (ResField w.1) :=
  frameImage 1 * inclMatrix (ResField w.1) (Fin.castLE l.castSucc.is_le)

def minorDual (w : S.chosenPlaces 0) (l : Fin 𝔰.n) :=
  (S.latticeMiddle (ResField w.1)).splitGram * minorFrame w l

lemma det_minorFrame (s : S.ResidueGL) (w : S.chosenPlaces 0) (l : Fin 𝔰.n) :
    ((minorDual w l)ᵀ * (s 0 w).val * minorFrame w l).det =
      leadingMinor ((S.latticeMiddle (ResField w.1)).frameGram (s 0 w).val) l.castSucc := by
  let ι : Fin l.castSucc → 𝔰.BesselIndex := 𝔰.besselFrame ∘ Fin.castLE l.castSucc.is_le
  unfold minorDual
  rw [show minorFrame w l = inclMatrix (ResField w.1) ι from mul_inclMatrix _ _,
    mul_inclMatrix, mul_inclMatrix, transpose_submatrix, transpose_splitGram]
  rfl

lemma coord_nonzero (w : S.chosenPlaces 0) (l : Fin 𝔰.n) (v : Fin l.castSucc → ResField w.1)
    (hv : v ≠ 0) :
    inclMatrix (ResField w.1) (Fin.castLE l.castSucc.is_le) *ᵥ v ≠ 0 :=
  (map_ne_zero_iff _ (inclMatrix_mulVecLin_injective (Fin.castLEEmb l.castSucc.is_le) _)).2 hv

/-- Fixing the local test in common-field coordinates still fixes the specified
nonzero arithmetic frame vector, in each of the two orientations. -/
lemma fix_native_test (w : S.chosenPlaces 0) (l : Fin 𝔰.n) (v : Fin l.castSucc → ResField w.1)
    (hv : v ≠ 0) (o : Bool) (s : S.ResidueGL)
    (hx : (if o then minorDual w l else minorFrame w l) *ᵥ v =
      (if o then (invTransposeGL (s 0 w)).val else (s 0 w).val) *ᵥ
        ((if o then minorDual w l else minorFrame w l) *ᵥ v)) :
    s ∈ S.vectorFixer w ⟨o,_,coord_nonzero w l v hv⟩ := by
  cases o
  · rw [mem_vectorFixer_false,mulVec_mulVec v]
    simp only [Bool.false_eq_true, ↓reduceIte,minorFrame,Units.smul_def] at hx ⊢
    convert hx.symm using 1 <;> congr! 8 <;> try apply Subsingleton.elim
  · rw [mem_vectorFixer_true,mulVec_mulVec v,mulVec_mulVec v]
    simp only [↓reduceIte,minorDual,minorFrame,Units.smul_def,Matrix.mul_assoc] at hx ⊢
    convert hx.symm using 1 <;> congr! 8 <;> try apply Subsingleton.elim

end New.Filling

namespace New.Filling
open Matrix Complex Module InnerProductSpace EuclideanSpace Finset Fintype
open scoped Classical
attribute [local instance low] Fintype.ofFinite
variable {E : Type} [Field E] [CMType E] [WeilData E] {𝔰 : Shape} {S : Filling E 𝔰} [S.IsAdmissible]

/-- Uniform arithmetic price for a full tuple of tested vector stabilizers
inside the genuine first-prime residue group, with the opposite prime free. -/
lemma partial_stabilizer_price
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {u : S.ResidueGL → H}
    (hgram : ∀ a b : S.ResidueGL, ⟪u a,u b⟫_ℂ =
       (secondMoment (S.amplitudeSum .full .univ) {a⁻¹*b}:ℝ))
    (hp : ∀ s : S.ResidueGL, secondMoment (S.amplitudeSum .full .univ) {s} ≤ 2*S.sourceDim)
    (J : Finset (S.chosenPlaces 0)) (d : ∀ w : J,S.FrameVector w.val)
    (cond : S.ResidueGL → Prop) [DecidablePred cond]
    (hfix : ∀ s, cond s → ∀ w : J,s ∈ S.vectorFixer w.val (d w)) :
    (∑ s : S.ResidueGL with cond s, secondMoment (S.amplitudeSum .full .univ) {s}) ≤
      (2*S.mainSecondMoment)*S.fixerPrice⁻¹^#J := by
  let v (w : S.chosenPlaces 0) : S.FrameVector w :=
    if h : w ∈ J then d ⟨w,h⟩ else ⟨false,1,one_ne_zero⟩
  calc _ ≤ S.flagMass J v := by
             apply sum_le_sum_of_subset_of_nonneg (monotone_filter_right _ fun s _ hs ↦ ?_) (fun _ _ _ ↦ secondMoment_nonneg)
             apply mem_fixer.mpr
             intro w hw
             simpa [v,hw] using hfix s hs ⟨w,hw⟩
       _ ≤ _ := (S.flagMass_uniform_bound hgram hp J v).trans_eq (by ring)

/-- For any one proper order l, its vanishing at every first-prime place has
weighted price at most 2·(3/p)^f, independent of the inter-place correlations. -/
theorem simultaneous_minor_mass {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {u : S.ResidueGL → H} (hgram : ∀ a b : S.ResidueGL, ⟪u a,u b⟫_ℂ =
       (secondMoment (S.amplitudeSum .full .univ) {a⁻¹*b}:ℝ))
    (hp : ∀ s : S.ResidueGL, secondMoment (S.amplitudeSum .full .univ) {s} ≤ 2*S.sourceDim)
    (l : Fin 𝔰.n) :
    (∑ s : S.ResidueGL with ∀ w : S.chosenPlaces 0,
      leadingMinor ((S.latticeMiddle (ResField w.1)).frameGram (s 0 w).val) l.castSucc=0,
      secondMoment (S.amplitudeSum .full .univ) {s}) ≤
        (3/(S.levelPrime 0:ℝ))^Core.numInfPlaces E * (2*S.mainSecondMoment) := by
  let p := S.levelPrime 0
  letI : Fact (Nat.Prime p) := ⟨(S.levelPrime_prime_and_ne 0).1⟩
  let K := ZMod p
  let e (w : S.chosenPlaces 0) : ResField w.1 ≃+* K :=
    (ZMod.ringEquivOfPrime _ (S.levelPrime_prime_and_ne 0).1
      ((card_eq_nat_card).trans (card_resField_eq_levelPrime S 0 w))).symm
  let π₀ (w : S.chosenPlaces 0) : S.ResidueGL →* GL 𝔰.BesselIndex (ResField w.1) :=
    MonoidHom.mk' (fun s : S.ResidueGL ↦ s 0 w) (by simp)
  let ρ (w : S.chosenPlaces 0) : S.ResidueGL →* GL 𝔰.BesselIndex K :=
    (Units.mapEquiv (e w).mapMatrix.toMulEquiv).toMonoidHom.comp (π₀ w)
  let A (w : S.chosenPlaces 0) := (minorFrame w l).map (e w)
  let C (w : S.chosenPlaces 0) := (minorDual w l).map (e w)
  have hK : card K = S.levelPrime 0 := ZMod.card _
  have hW : (card K:ℝ)^card (Fin l.castSucc) * √((card K:ℝ)^card 𝔰.BesselIndex) ≤ S.fixerPrice := by
    rw [hK,Fintype.card_fin,Fin.val_castSucc]; exact local_incidence_cost_le (S:=S) l
  let β (s : S.ResidueGL) := secondMoment (S.amplitudeSum .full .univ) {s}
  have hcosets (o : Bool) (J : Finset (S.chosenPlaces 0)) (x : J → Fin l.castSucc → K)
      (hx : ∀ i,x i ≠ 0) :
      (∑ s : S.ResidueGL with ∀ i : J, (if o then C i else A i) *ᵥ x i =
        (if o then (invTransposeGL (ρ i s)).val else (ρ i s).val) *ᵥ
        ((if o then C i else A i) *ᵥ x i), β s) ≤ (2*S.mainSecondMoment)*S.fixerPrice⁻¹^#J := by
    let y (w : J) := (e w).symm ∘ x w
    have hy (w : J) : y w ≠ 0 := by
      intro h
      apply hx w
      funext j
      simpa [y,Function.comp_def] using congrArg (e w) (congrFun h j)
    let d (w : J) : S.FrameVector w.val := ⟨o,_,coord_nonzero w.val l (y w) (hy w)⟩
    apply partial_stabilizer_price hgram hp J d _ (fun s hs w ↦ ?_)
    apply fix_native_test w.val l (y w) (hy w) o s
    cases o
    · exact FlagBlocks.fixes_native (e w) (minorFrame w.val l) (s 0 w.val).val (x w) (hs w)
    · exact FlagBlocks.fixes_native (e w) (minorDual w.val l) (invTransposeGL (s 0 w.val)).val (x w) (hs w)
  have heq (s : S.ResidueGL) (w : S.chosenPlaces 0) :
      ((C w)ᵀ*(ρ w s).val*A w).det = (e w) (leadingMinor
        ((S.latticeMiddle (ResField w.1)).frameGram (s 0 w).val) l.castSucc) := by
    rw [← det_minorFrame]
    change _ = (e w).toRingHom _
    rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul, Matrix.map_mul]
    rfl
  have h := FlagBlocks.det_all_sites ρ A C (fun s ↦ secondMoment_nonneg (S:=S)) hgram
    (B:=2*S.mainSecondMoment) (by positivity [mainSecondMoment_nonneg (S:=S)]) hW
    (fun J x hx ↦ hcosets true J x hx) (fun J x hx ↦ hcosets false J x hx)
  simp only [hK, S.card_chosenPlaces, heq, map_eq_zero] at h
  have hpos : 0 < (S.levelPrime 0:ℝ)^Core.numInfPlaces E :=
    pow_pos (by exact_mod_cast (S.levelPrime_prime_and_ne 0).1.pos) _
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ hpos]
  rw [mul_comm]; exact h
end New.Filling
