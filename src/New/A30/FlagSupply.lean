-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
/-
Adapted material and project-specific additions.
Upstream proof: Levent Alpöge. Readable edition: Copyright 2026 Anthropic, PBC.
Modifications and original contributions: Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
Source details and retained third-party credits: FILE_PROVENANCE_MANIFEST.tsv and ATTRIBUTION.md.
-/
import New.A30.Residual
import New.A30.AveragedIncidence

/-! Fixed-site descent. The finite coordinate comparison adapts the frame
identifications of MomentBounds; the absolute child price does not depend on the
unknown mass of the parent. -/
noncomputable section
namespace New.Filling
open Matrix Complex Module InnerProductSpace EuclideanSpace Finset Fintype
open scoped Classical
attribute [local instance low] Fintype.ofFinite
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}
lemma minor_mass_of_child_price [S.IsAdmissible] {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] {β : S.ResidueGL → ℝ} (h_nonneg : ∀ s : S.ResidueGL, 0 ≤ β s)
      {u : S.ResidueGL → V}
    (h_posType : ∀ a b : S.ResidueGL, ⟪u a, u b⟫_ℂ = β (a⁻¹ * b)) {Γ : Subgroup S.ResidueGL}
    {w : S.chosenPlaces 0}
    {Y : ℝ} (hY : 0 ≤ Y) (h_stab : ∀ d : S.FrameVector w, ∑ s : Γ with s.val ∈ S.vectorFixer w d, β s.val ≤
      Y) (l : Fin 𝔰.n) :
    ∑ s : Γ with leadingMinor ((S.latticeMiddle (ResField (w : FinPlace E))).frameGram
        (s.val 0 w).val) l.castSucc = 0, β s.val ≤
      (2 * (∑ s : Γ, β s.val) + S.fixerPrice*Y) / S.b^10 := by
  -- `δ_l` is the determinant of the pairings of the first `l` frame vectors with their images.
  have hb : 0 < S.b := b_pos
  set total : ℝ := ∑ s : Γ, β s.1
  set stabFactor : ℝ := S.fixerPrice
  have hstab_pos : 0 < stabFactor := fixerPrice_pos
  have h_total_nonneg : 0 ≤ total := sum_nonneg fun s _ ↦ h_nonneg s
  -- The group `Γ` acts on the lattice modulo `w`; the residue field has `p₀` elements.
  let π : Γ →* GL 𝔰.BesselIndex (ResField w.1) := MonoidHom.mk' (fun s ↦ s.1 0 w) (by simp)
  have h_card : card (ResField w.1) = S.levelPrime 0 :=
    card_eq_nat_card.trans (card_resField_eq_levelPrime S 0 w)
  -- The columns of `e` are the first `l` frame vectors, those of `J * e` their linear forms.
  let J : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (ResField w.1) :=
    (S.latticeMiddle (ResField w.1)).splitGram
  let e : Matrix 𝔰.BesselIndex (Fin l.castSucc) (ResField w.1) :=
    frameImage 1 * inclMatrix (ResField w.1) (Fin.castLE l.castSucc.is_le)
  have h_det (s : Γ) : ((J * e)ᵀ * (π s).1 * e).det =
      leadingMinor ((S.latticeMiddle (ResField w.1)).frameGram (s.1 0 w).1) l.castSucc := by
    let ι : Fin l.castSucc → 𝔰.BesselIndex := 𝔰.besselFrame ∘ Fin.castLE l.castSucc.is_le
    rw [show e = inclMatrix (ResField w.1) ι from mul_inclMatrix _ _, mul_inclMatrix,
      mul_inclMatrix, transpose_submatrix, transpose_splitGram]
    rfl
  -- The stabilizer of a vector, or of a form, fixes a vector modulo `w`, or modulo its conjugate.
  have h_le_of_fixes (d : S.FrameVector w) (p : Γ → Prop) [DecidablePred p]
      (hp : ∀ s : Γ, p s → s.1 ∈ S.vectorFixer w d) :
      ∑ s : Γ with p s, β s.1 ≤ Y :=
    (sum_le_sum_of_subset_of_nonneg (monotone_filter_right _ fun s _ h ↦ hp s h)
      fun s _ _ ↦ h_nonneg s).trans (h_stab d)
  have h_coord (v : Fin l.castSucc → ResField w.1) (hv : v ≠ 0) :
      inclMatrix (ResField w.1) (Fin.castLE l.castSucc.is_le) *ᵥ v ≠ 0 :=
    (map_ne_zero_iff _ (inclMatrix_mulVecLin_injective (Fin.castLEEmb l.castSucc.is_le) _)).2 hv
  have h_fix_vector (v : Fin l.castSucc → ResField w.1) (hv : v ≠ 0) :
      ∑ s with e *ᵥ v = π s • e *ᵥ v, β s.1 ≤ Y := by
    refine h_le_of_fixes ⟨false, _, h_coord v hv⟩ _ fun s hs ↦ ?_
    rw [mem_vectorFixer_false, mulVec_mulVec v]
    exact hs.symm
  have h_fix_form (v : Fin l.castSucc → ResField w.1) (hv : v ≠ 0) :
      ∑ s with (J * e) *ᵥ v = invTransposeGL (π s) • (J * e) *ᵥ v, β s.1 ≤ Y := by
    refine h_le_of_fixes ⟨true, _, h_coord v hv⟩ _ fun s hs ↦ ?_
    rw [mem_vectorFixer_true, mulVec_mulVec v, mulVec_mulVec v]
    exact hs.symm
  rw [le_div_iff₀' (by positivity)]
  calc _ ≤ card (ResField w.1) * ∑ s with ((J * e)ᵀ * (π s).1 * e).det = 0, β s.1 := by
        simp only [h_det, h_card]
        exact mul_le_mul_of_nonneg_right (S.le_levelPrime 0) (sum_nonneg fun s _ ↦ h_nonneg s)
    _ ≤ 2 * total + card (ResField w.1) ^ card (Fin l.castSucc) *
        √(card (ResField w.1) ^ card 𝔰.BesselIndex) * (Y) :=
      card_mul_sum_det_eq_zero_le_averaged π e (J * e) (fun s ↦ h_nonneg s)
        (fun a b ↦ h_posType a b) (fun _ ↦ Y) (fun _ ↦ Y) (fun _ ↦ hY)
        (fun _ ↦ hY) h_fix_vector h_fix_form (by simp [two_mul])
    _ ≤ 2 * total + stabFactor * (Y) := by
      grw [h_card, Fintype.card_fin, Fin.val_castSucc, local_incidence_cost_le]

lemma joint_failure_of_child_price [S.IsAdmissible] {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] {β : S.ResidueGL → ℝ} (h_nonneg : ∀ s : S.ResidueGL, 0 ≤ β s)
      {u : S.ResidueGL → V}
    (h_posType : ∀ a b : S.ResidueGL, ⟪u a, u b⟫_ℂ = β (a⁻¹ * b)) {Γ : Subgroup S.ResidueGL}
    {w : S.chosenPlaces 0}
    {Y : ℝ} (hY : 0 ≤ Y) (h_stab : ∀ d : S.FrameVector w, ∑ s : Γ with s.val ∈ S.vectorFixer w d, β s.val ≤
      Y) :
    ∑ s : Γ with ¬S.JointMinorWitness s.val, β s.val ≤ (2 * (∑ s : Γ, β s.val) + S.fixerPrice*Y) / S.b^9 := by
  have hb : 1000 ≤ S.b := S.thousand_le_b
  have h_total_nonneg : 0 ≤ ∑ s : Γ, β s.1 := sum_nonneg fun s _ ↦ h_nonneg s
  let δ (l : Fin 𝔰.n) (s : S.ResidueGL) : ResField w.1 :=
    leadingMinor ((S.latticeMiddle (ResField w.1)).frameGram (s 0 w).1) l.castSucc
  calc
    _ ≤ ∑ l : Fin 𝔰.n, ∑ s : Γ with δ l s.val = 0, β s.val := by
      simp only [sum_filter]
      rw [sum_comm]
      refine sum_le_sum fun s _ ↦ ?_
      split_ifs with hs
      · exact sum_nonneg fun l _ ↦ ite_nonneg (h_nonneg s) le_rfl
      · obtain ⟨l, hl⟩ : ∃ l : Fin 𝔰.n, δ l s.val = 0 := by_contra fun h ↦ hs (fun l ↦ ⟨0,w,not_exists.1 h l⟩)
        refine le_trans ?_ (single_le_sum (fun l _ ↦ ite_nonneg (h_nonneg s) le_rfl) (mem_univ l))
        rw [ite_eq_left hl]
    _ ≤ card (Fin 𝔰.n) • ((2 * (∑ s : Γ, β s.1) + S.fixerPrice*Y) / S.b^10) :=
      sum_le_card_nsmul _ _ _ fun l _ ↦ minor_mass_of_child_price h_nonneg h_posType hY h_stab l
    _ ≤ (2 * (∑ s : Γ, β s.1) + S.fixerPrice*Y) / S.b^9 := by
      rw [Fintype.card_fin, nsmul_eq_mul]
      have hp : 0 ≤ S.fixerPrice := fixerPrice_pos.le
      have hb0 : 0 < S.b := by linarith
      calc _ ≤ S.b * ((2 * (∑ s : Γ, β s.val) + S.fixerPrice*Y) / S.b^10) :=
              mul_le_mul_of_nonneg_right S.succ_le_b (by positivity)
           _ = _ := by field

variable [S.IsAdmissible] [WeilData E]
def flagMass (S : Filling E 𝔰) (J : Finset (S.chosenPlaces 0))
    (v : ∀ w : S.chosenPlaces 0, S.FrameVector w) : ℝ :=
  ∑ s : S.ResidueGL with s ∈ S.fixer J v,
    secondMoment (S.amplitudeSum .full .univ) {s}

/-- All absolute child prices follow by descending from full depth.
There is no extremizing choice of a subgroup or a relative stabilizer hypothesis. -/
theorem flagMass_uniform_bound {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {u : S.ResidueGL → V}
    (hgram : ∀ a b : S.ResidueGL, ⟪u a, u b⟫_ℂ =
      (secondMoment (S.amplitudeSum .full .univ) {a⁻¹*b} : ℝ))
    (hpoint : ∀ s : S.ResidueGL, secondMoment (S.amplitudeSum .full .univ) {s} ≤ 2*S.sourceDim)
    (J : Finset (S.chosenPlaces 0)) (v : ∀ w : S.chosenPlaces 0, S.FrameVector w) :
    S.flagMass J v ≤ 2*(S.fixerPrice⁻¹ ^ #J * S.mainSecondMoment) := by
  let β (s : S.ResidueGL) := secondMoment (S.amplitudeSum .full .univ) {s}
  have hn (s : S.ResidueGL) : 0 ≤ β s := secondMoment_nonneg
  have hb := S.thousand_le_b
  have hb0 : 0 < S.b := by linarith
  have hW : 0 < S.fixerPrice := fixerPrice_pos
  have hmain : 0 ≤ S.mainSecondMoment := mainSecondMoment_nonneg
  have h4 : 4/S.b^4 ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [le_self_pow₀ S.one_le_b (by decide : 4 ≠ 0)]
  have h9 : 12 ≤ S.b^9 := by linarith [le_self_pow₀ S.one_le_b (by decide : 9 ≠ 0)]
  revert v
  refine Finset.strongDownwardInductionOn (n:=card (S.chosenPlaces 0)) J ?_ J.card_le_univ
  intro J ih _ v
  let price := S.fixerPrice⁻¹ ^ #J * S.mainSecondMoment
  have ht : 0 ≤ price := mul_nonneg (by positivity) hmain
  have hopen := S.secondMoment_fixer_jointMinorWitness_le J v
  rw [secondMoment_eq_sum_secondMoment_singleton] at hopen
  by_cases hfull : J = univ
  · have hcov : S.CoversFixer #J := coversFixer_of_depth (by
        rw [hfull,card_univ,S.card_chosenPlaces]; omega)
    have hterm := S.secondMoment_covered_fixer_le J hcov v hpoint
    rw [secondMoment_eq_sum_secondMoment_singleton] at hterm
    exact hterm.trans (mul_le_mul_of_nonneg_right (by linarith) ht)
  · obtain ⟨w,hw⟩ : ∃ w : S.chosenPlaces 0, w ∉ J := not_forall.1 (mt eq_univ_iff_forall.2 hfull)
    let Γ := S.fixer J v
    have htotal : (∑ s : Γ, β s.val) = S.flagMass J v :=
      (sum_subtype _ (by simp [Γ]) β).symm
    have hstab (d : S.FrameVector w) :
        ∑ s : Γ with s.val ∈ S.vectorFixer w d, β s.val ≤ 2*(S.fixerPrice⁻¹*price) := by
      have hh := ih (insert w J).card_le_univ (Finset.ssubset_insert hw) (Function.update v w d)
      rw [card_insert_of_notMem hw, pow_succ] at hh
      rw [sum_subgroup_filter _ (· ∈ S.vectorFixer w d)]
      simpa only [flagMass,mem_fixer_insert hw,Function.update_self,price,
        mul_left_comm,mul_assoc, mul_comm, Γ, β, and_comm] using hh
    have htail := joint_failure_of_child_price hn hgram
      (Y:=2*(S.fixerPrice⁻¹*price)) (by positivity) hstab
    rw [htotal] at htail
    have hfilter : (∑ s : Γ with ¬S.JointMinorWitness s.val, β s.val) =
        ∑ s : S.ResidueGL with s ∈ Γ ∧ ¬S.JointMinorWitness s, β s := by
      convert sum_subgroup_filter Γ (fun s ↦ ¬S.JointMinorWitness s) β using 1 <;>
        congr 3 <;> exact Subsingleton.elim _ _
    rw [hfilter] at htail
    have hcancel : S.fixerPrice * (2*(S.fixerPrice⁻¹*price)) = 2*price := by field
    rw [hcancel] at htail
    have hsub : (S.b^(6*𝔰.k))⁻¹ ^ #J * S.mainSecondMoment ≤ price :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (inv_anti₀ hW fixerPrice_le) _) hmain
    have hhopen := hopen.trans (mul_le_mul_of_nonneg_left hsub (by positivity))
    have hsplit : S.flagMass J v ≤ (1+4/S.b^4)*price + (2*S.flagMass J v + 2*price)/S.b^9 := by
      have heq : S.flagMass J v =
          (∑ s : S.ResidueGL with s ∈ Γ ∧ S.JointMinorWitness s, β s) +
          ∑ s : S.ResidueGL with s ∈ Γ ∧ ¬S.JointMinorWitness s, β s := by
        simp only [flagMass, ← filter_filter]
        exact (sum_filter_add_sum_filter_not _ _ _).symm
      calc _ = _ := heq
           _ ≤ _ := add_le_add hhopen htail
    by_contra! hf
    change 2*price < S.flagMass J v at hf
    have hsmall : (2*S.flagMass J v + 2*price)/S.b^9 ≤
        (2*S.flagMass J v + 2*price)/12 :=
      div_le_div_of_nonneg_left (by linarith) (by norm_num) h9
    have hp4 := mul_le_mul_of_nonneg_right h4 ht
    linarith only [hsplit,hf,hsmall,hp4]

end New.Filling

namespace New.Data
open Finset Fintype Module Filling
open scoped Classical
variable {P : Parameters} (D : Data P)


end New.Data
