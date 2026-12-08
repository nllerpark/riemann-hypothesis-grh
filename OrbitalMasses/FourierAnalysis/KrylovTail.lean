-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.FourierAnalysis.KrylovMoments

noncomputable section
open Finset Module
open scoped Classical
namespace TrackA42.Krylov
attribute [local instance low] Fintype.ofFinite
variable (K V : Type*) [Field K] [Fintype K] [AddCommGroup V] [Module K V] [Finite V]
local instance : Finite (Module.End K V) :=
  Finite.of_injective (fun Y : Module.End K V ↦ (Y : V → V)) DFunLike.coe_injective

omit [Fintype K] in
/-- All candidate polynomials are controlled by the same short-vector set. -/
theorem short_of_aeval {Y : Module.End K V} {v : V} (P : Polynomial K)
    (hP : P ≠ 0) (hv : Polynomial.aeval Y P v = 0) : short K V P.natDegree Y v := by
  classical
  let d := P.natDegree
  let vec (i : ℕ) := (Y^i) v
  let W := Submodule.span K (Set.range (fun i : Fin d ↦ vec i))
  have basisMem {i : ℕ} (hi : i < d) : vec i ∈ W :=
    Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩
  have terminal : vec d ∈ W := by
    have hp0 : P.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
    rw [Polynomial.aeval_eq_sum_range,LinearMap.sum_apply] at hv
    simp only [LinearMap.smul_apply] at hv
    change (∑ i ∈ range (d+1),P.coeff i • vec i) = 0 at hv
    rw [sum_range_succ] at hv
    have hpre : (∑ i ∈ range d,P.coeff i • vec i) ∈ W :=
      W.sum_mem (fun i hi ↦ W.smul_mem _ (basisMem (mem_range.mp hi)))
    have hlast : P.coeff d • vec d ∈ W := by
      rw [eq_neg_of_add_eq_zero_right hv]
      exact W.neg_mem hpre
    have hh := W.smul_mem (P.coeff d)⁻¹ hlast
    simpa only [smul_smul,inv_mul_cancel₀ hp0,one_smul] using hh
  have allMem (i : ℕ) (hi : i ≤ d) : vec i ∈ W := by
    rcases lt_or_eq_of_le hi with h|rfl
    · exact basisMem h
    · exact terminal
  refine ⟨W,?_,?_,?_⟩
  · intro w hw
    change w ∈ W.comap Y
    apply (show W ≤ W.comap Y from Submodule.span_le.mpr ?_) hw
    rintro _ ⟨i,rfl⟩
    change Y (vec i) ∈ W
    simpa only [vec,pow_succ',Module.End.mul_apply] using allMem (i.val+1) i.isLt
  · simpa [vec] using allMem 0 (Nat.zero_le _)
  · exact (finrank_range_le_card (R:=K) (fun i : Fin d ↦ vec i)).trans_eq (Fintype.card_fin d)

def bad (d : ℕ) (α : ℝ) : Finset (Module.End K V) :=
  univ.filter (fun Y ↦ (Fintype.card K : ℝ)^α < Nat.card (Short K V d Y))

/-- Normalized counting measure on every endomorphism, including singular matrices. -/
theorem markov {m d : ℕ} (hm : 1 ≤ m) (α : ℝ) :
    ((bad K V d α).card : ℝ) / Nat.card (Module.End K V) ≤
       8 * (Fintype.card K : ℝ)^((d:ℝ)*(m:ℝ)^2-α*m) := by
  classical
  let q : ℝ := Fintype.card K
  have hq : 0 < q := by dsimp [q]; positivity
  let N : ℝ := Nat.card (Module.End K V)
  have hN : 0 < N := by dsimp [N]; exact_mod_cast Nat.card_pos
  have hbase : 0 < (q^α)^m := pow_pos (Real.rpow_pos_of_pos hq α) _
  let B := bad K V d α
  have hsum : (B.card:ℝ)*(q^α)^m ≤ ∑ Y : Module.End K V, (Nat.card (Short K V d Y):ℝ)^m := by
    calc _ = ∑ _Y ∈ B,(q^α)^m := by simp
         _ ≤ ∑ Y ∈ B,(Nat.card (Short K V d Y):ℝ)^m := by
           apply sum_le_sum; intro Y hY
           exact pow_le_pow_left₀ (Real.rpow_nonneg hq.le _) (mem_filter.mp hY).2.le _
         _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ by positivity)
  have htot := hsum.trans (short_moment K V m d hm)
  change (B.card:ℝ)/N ≤ 8*q^_
  rw [Real.rpow_sub hq, ←mul_div_assoc, div_le_div_iff₀ hN (Real.rpow_pos_of_pos hq _)]
  rw [Real.rpow_mul hq.le,Real.rpow_natCast]
  have he : (d:ℝ)*(m:ℝ)^2 = ((m*m*d : ℕ):ℝ) := by push_cast; ring
  rw [he,Real.rpow_natCast]
  change (B.card:ℝ)*(q^α)^m ≤ _ at htot
  linarith only [htot]


omit [Fintype K] in
/-- A nonempty fiber translates injectively into the *same* short-vector set,
so taking a union over possible polynomials is unnecessary. -/
theorem polynomial_fiber {d : ℕ} (Y : Module.End K V) (P : Polynomial K)
    (hP : P ≠ 0) (hd : P.natDegree ≤ d) (w : V) :
    (univ.filter (fun v : V ↦ Polynomial.aeval Y P v = w)).card ≤
       Nat.card (Short K V d Y) := by
  classical
  let T := univ.filter (fun v : V ↦ Polynomial.aeval Y P v = w)
  by_cases h : T.Nonempty
  · obtain ⟨v0,h0⟩ := h
    let f (v : T) : Short K V d Y := ⟨v.val-v0,by
      have ha : Polynomial.aeval Y P (v.val-v0) = 0 := by
        rw [map_sub,(mem_filter.mp v.2).2,(mem_filter.mp h0).2,sub_self]
      obtain ⟨W,hW,hv,hdeg⟩ := short_of_aeval K V P hP ha
      exact ⟨W,hW,hv,hdeg.trans hd⟩⟩
    have inj : Function.Injective f := by
      intro x y hh
      exact Subtype.ext (sub_left_inj.mp (congrArg Subtype.val hh))
    simpa only [Nat.card_eq_fintype_card (α:=T),Fintype.card_coe] using Nat.card_le_card_of_injective f inj
  · change T.card ≤ _
    simp [not_nonempty_iff_eq_empty.mp h]

end TrackA42.Krylov
