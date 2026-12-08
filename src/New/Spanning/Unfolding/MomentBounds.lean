-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
/-
Modified from the readable-edition source.
Upstream proof: Levent Alpöge. Readable edition: Copyright 2026 Anthropic, PBC.
Modifications and original contributions: Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
Source details and retained third-party credits: FILE_PROVENANCE_MANIFEST.tsv and ATTRIBUTION.md.
-/
import New.Spanning.MainTerm.EnergyEstimate
import New.Spanning.SecondMoment.PositiveType
import New.Spanning.Unfolding.SquareExpansion
import Portfolio.FINERQuantitative

/-!
# The second moment over the whole group

This file proves the bound on the sum of the second moments of the operators `P_s = P* s P` over the
whole group, stated in terms of their blocks. It bounds the contribution of the cosets of `R̄₀` and
that of the elements that are not open.

The blocks of `P_s` are the complex conjugates of the sums `amplitudeSum` over all terms, divided by
`unipotentCovolume`, so `‖P_s‖²` (Hilbert–Schmidt norm) is the `secondMoment` of these sums at `s`.
In the same way the terms in the Bessel subgroup `R₀ = besselS` give `r_ψ(s)`, and those off it give
`P_s - r_ψ(s)`. The operator `r_ψ(s)` is `New.Filling.besselTranslate`; the passage from operators
to blocks is `New.Filling.HasAmplitudeBlocks`.

We write `R̄₀` for `reducedImage besselS`, `D_X` for `sourceDim`, `𝒟_id` for `identitySecondMoment`,
`𝒟_main` for `mainSecondMoment`, `b` for the parameter `S.b` of the filling, `p_i` for
`levelPrime i`, `M = p₀ p₁` for the level, `f` for the number of infinite places, `k = |κ|`,
`n = ϱ + 1` for the length of the frame, `e₁` for its vector of index `0` and `δ_l` for the leading
minors of `frameGram`. In `InScalarCoset ζ s` the scalar `ζ` is an integral adele, acting through
its residues.

## Main definitions and results

* `New.Filling.sum_secondMoment_le`: `∑ ‖P_s‖² ≤ (1 + 9 b⁻⁴) 𝒟_main`, if `s ↦ ‖P_s‖²` has positive
  type and `‖P_1‖² ≤ 2 D_X`.
* `New.Filling.secondMoment_univ_eq_secondMoment_compl_besselS`: if `Ω` is disjoint from the
  reduction `R̄₀` of the Bessel subgroup, then the terms in the Bessel subgroup give `0` over `Ω`,
  so all terms and the terms off the Bessel subgroup have the same second moment over `Ω`.

Notions from other files:
* `termsOver c s c'`: the rational `γ` such that `h_c⁻¹ γ h_c'` (`translateByClassReps`) is integral
  with reduction `s`; such a `γ` lies over the block `(c, s, c')`.
* `amplitudeSum side T c s c'`: the sum of the amplitudes of the elements of `T` over that block.
* `secondMoment A Ω`: the sum of `‖A c s c'‖² / unipotentCovolume²` over all classes `c`, `c'` and
  `s ∈ Ω`.
* `reducedImage A`: the image in the finite group `ResidueGL` of the integral elements of `A`.
-/

namespace New

open Matrix Complex Module InnerProductSpace EuclideanSpace Finset Fintype

attribute [local instance low] Fintype.ofFinite

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}

namespace Filling

/-! ### The second moment over the whole group -/

/-- The second moment of a family of blocks at one element `σ`: `unipotentCovolume⁻²` times the sum
of the squared norms of the blocks over `σ`. -/
lemma secondMoment_singleton {V : Type} [NormedAddCommGroup V]
    (A : S.Classes → S.ResidueGL → S.Classes → V) (σ : S.ResidueGL) :
    secondMoment A {σ} = ∑ c : S.Classes, ∑ c' : S.Classes,
      ‖A c σ c'‖ ^ 2 / S.unipotentCovolume ^ 2 :=
  sum_congr rfl fun c _ ↦ sum_congr rfl fun c' _ ↦
    sum_eq_single_of_mem σ (by simp) (by simp +contextual)

/-- The second moment of a family of blocks over a set `Ω` is the sum of its second moments at the
elements of `Ω`. -/
lemma secondMoment_eq_sum_secondMoment_singleton {V : Type} [NormedAddCommGroup V]
    (A : S.Classes → S.ResidueGL → S.Classes → V) (Ω : Set S.ResidueGL) [DecidablePred (· ∈ Ω)] :
    secondMoment A Ω = ∑ s : S.ResidueGL with s ∈ Ω, secondMoment A {s} := by
  simp only [secondMoment_singleton]
  rw [secondMoment, sum_comm_cycle]
  congr!

/-- If `Ω` is disjoint from the reduction `R̄₀` of the Bessel subgroup, then the terms in the Bessel
subgroup give `0` over `Ω`, so all terms and the terms off the Bessel subgroup have the same second
moment over `Ω`. -/
lemma secondMoment_univ_eq_secondMoment_compl_besselS [HasPrimitiveRoot5040 E] [S.IsAdmissible]
    {Ω : Set S.ResidueGL} (hΩ : ∀ s ∈ Ω, s ∉ S.reducedImage besselS) :
    secondMoment (S.amplitudeSum .full Set.univ) Ω =
      secondMoment (S.amplitudeSum .full (S.ratMiddle E).besselSᶜ) Ω := by
  classical
  rw [amplitudeSum_eq_inter_compl_add_inter Set.univ (S.ratMiddle E).besselS, Set.univ_inter,
    Set.univ_inter]
  refine sum_congr rfl fun c _ ↦ sum_congr rfl fun c' _ ↦ sum_congr rfl fun s hs ↦ ?_
  simp only [Pi.add_apply, amplitudeSum_besselS_eq_zero (hΩ s (mem_filter.1 hs).2), add_zero]

open scoped Classical in
/-- At most `M ^ f #R̄₀` elements lie in a coset of the reduction `R̄₀` of the Bessel subgroup by an
integral scalar (`InScalarCoset`), as only the residues of the scalar at the chosen places
matter. -/
lemma card_inScalarCoset_le : #{s : S.ResidueGL | ∃ ζ : Ô E, S.InScalarCoset ζ s} ≤
    S.M ^ Core.numInfPlaces E * Nat.card (S.reducedImage besselS) := by
  -- An element `s = ζ t` is determined by the residues of `ζ` and by `t`.
  have h_scalar (s : {s : S.ResidueGL // ∃ ζ : Ô E, S.InScalarCoset ζ s}) :
      ∃ (ζ : Ô E) (t : S.ResidueGL), t ∈ S.reducedImage besselS ∧ ∀ (i : Fin 2)
        (w : S.chosenPlaces i),
        (s.1 i w).1 = New.reduceAt w.1 ζ • (t i w).1 := s.2
  choose ζ t ht h_eq using h_scalar
  let φ (s : {s : S.ResidueGL // ∃ ζ : Ô E, S.InScalarCoset ζ s}) :
      (∀ (i : Fin 2) (w : S.chosenPlaces i), ResField w.1) × S.reducedImage besselS :=
    (fun _ w ↦ New.reduceAt w.1 (ζ s), ⟨t s, ht s⟩)
  have hφ : φ.Injective := fun s s' h ↦ by
    obtain ⟨h_res, h_t⟩ := Prod.ext_iff.1 h
    refine Subtype.ext (funext₂ fun i w ↦ Units.ext ?_)
    rw [h_eq, h_eq, show New.reduceAt w.1 (ζ s) = New.reduceAt w.1 (ζ s') from congrFun₂ h_res i w,
      show t s = t s' from congrArg Subtype.val h_t]
  rw [← Fintype.card_subtype, card_eq_nat_card]
  refine (Nat.card_le_card_of_injective φ hφ).trans_eq ?_
  simp only [Nat.card_prod, Nat.card_pi, card_resField_eq_levelPrime, prod_const, card_univ,
    S.card_chosenPlaces, Fin.prod_univ_two, mul_pow]

/-- Let the filling `S` be admissible (`IsAdmissible`), which includes the bound
`b^(11kf) 𝒟_id ≤ 𝒟_main`. Then `b^(5kf) 𝒟_id ≤ b^(-6ka) 𝒟_main` for any set `places` of chosen
places above the level prime `p₀` (`chosenPlaces 0`), where `a = #places`. -/
lemma pow_mul_identitySecondMoment_le_mul_mainSecondMoment [hS : S.IsAdmissible]
    (places : Finset (S.chosenPlaces 0)) :
    S.b ^ (5 * (𝔰.k * Core.numInfPlaces E)) * S.identitySecondMoment ≤
      (S.b ^ (6 * 𝔰.k))⁻¹ ^ #places * S.mainSecondMoment := by
  have hb : 1 ≤ S.b := S.one_le_b
  have h_id_nonneg : 0 ≤ S.identitySecondMoment := identitySecondMoment_nonneg
  have h_places : #places ≤ Core.numInfPlaces E :=
    places.card_le_univ.trans_eq (S.card_chosenPlaces 0)
  rw [inv_pow, le_inv_mul_iff₀ (by positivity)]
  calc _ ≤ (S.b ^ (6 * 𝔰.k)) ^ Core.numInfPlaces E *
        (S.b ^ (5 * (𝔰.k * Core.numInfPlaces E)) * S.identitySecondMoment) := by
        gcongr
        exact one_le_pow₀ hb
    _ = S.b ^ (11 * (𝔰.k * Core.numInfPlaces E)) * S.identitySecondMoment := by ring
    _ ≤ S.mainSecondMoment := hS.mul_identitySecondMoment_le

open scoped Classical in
/-- Let `E` contain a primitive `5040`-th root of unity and let the filling data `S` be admissible
(`IsAdmissible`). For `s` in `ResidueGL`, write `‖P_s‖²` for the `secondMoment` at `s` of the
amplitude sums of all terms. If `‖P_s‖² ≤ 2 D_X` for all `s`, with `D_X = sourceDim`, then the sum
of `‖P_s‖²` over the cosets of the reduction `R̄₀` of the Bessel subgroup by integral scalars
(`InScalarCoset`) is at most `2 M ^ f 𝒟_id`. -/
lemma sum_secondMoment_inScalarCoset_le [HasPrimitiveRoot5040 E] [S.IsAdmissible]
    (h_le : ∀ s : S.ResidueGL, secondMoment (S.amplitudeSum .full Set.univ) {s} ≤ 2 * S.sourceDim) :
    ∑ s : S.ResidueGL with ∃ ζ : Ô E, S.InScalarCoset ζ s,
        secondMoment (S.amplitudeSum .full Set.univ) {s} ≤
      2 * S.M ^ Core.numInfPlaces E * S.identitySecondMoment :=
  calc _ ≤ #{s : S.ResidueGL | ∃ ζ : Ô E, S.InScalarCoset ζ s} • (2 * S.sourceDim : ℝ) :=
        sum_le_card_nsmul _ _ _ fun s _ ↦ h_le s
    _ ≤ _ := by
      grw [nsmul_eq_mul, card_inScalarCoset_le, identitySecondMoment]
      exact le_of_eq (by push_cast; ring)

/-- Fixing a frame vector at each chosen place forces the full product of those place norms
to divide or be bounded by the meet norm. -/
lemma levelPrime_pow_le_meetNorm_of_mem_partial_fixer [S.IsAdmissible]
    {places : Finset (S.chosenPlaces 0)} {vectors : ∀ w : S.chosenPlaces 0, S.FrameVector w} {s : S.ResidueGL}
    (hs : s ∈ S.fixer places vectors) : S.levelPrime 0 ^ #places ≤ S.meetNorm s := by
  classical
  let φ (w : S.chosenPlaces 0) : (Σ j : Fin 2, S.chosenPlaces j) × Bool := (⟨0, w⟩, (vectors w).1)
  have hφ : φ.Injective := fun w w' h ↦ by simpa [φ] using congrArg Prod.fst h
  have h_meet : ∀ p ∈ places.image φ, S.MeetsAt s p :=
    forall_mem_image.2 fun w hw ↦ meetsAt_of_mem_vectorFixer (mem_fixer.1 hs w hw)
  refine le_trans ?_ (prod_le_meetNorm h_meet)
  rw [prod_image hφ.injOn]
  simp [φ]

/-- Arithmetic penalty for fixing one further residue frame vector. It is large
enough for Fourier incidence on the actual residue-field representation. -/
def fixerExponent (𝔰 : Shape) : ℕ := 𝔰.k / 2 + 2 * 𝔰.n

def fixerPrice (S : Filling E 𝔰) : ℝ := (S.levelPrime 0 : ℝ) ^ fixerExponent 𝔰

lemma fixerExponent_bound [S.IsAdmissible] :
    1000 * fixerExponent 𝔰 ≤ 501 * 𝔰.k := by
  unfold fixerExponent
  have hk := S.thousand_mul_le_k
  change 1000 * (𝔰.k / 2 + 2 * (𝔰.ϱ + 1)) ≤ 501 * 𝔰.k
  omega

lemma fixerPrice_le [S.IsAdmissible] : S.fixerPrice ≤ S.b ^ (6 * 𝔰.k) := by
  unfold fixerPrice
  refine (pow_le_pow_left₀ (by positivity) (S.levelPrime_le 0) _).trans ?_
  rw [← pow_mul]
  exact pow_le_pow_right₀ S.one_le_b (by have := fixerExponent_bound (S:=S); omega)

lemma fixerPrice_pos : 0 < S.fixerPrice := by
  unfold fixerPrice
  exact pow_pos (by exact_mod_cast (S.levelPrime_prime_and_ne 0).1.pos) _

/-- The exact arithmetic condition under which the same-link estimate pays for
the entire fixer. It refers only to the sizes of p₀,b and the integer ranks. -/
def CoversFixer (S : Filling E 𝔰) (j : ℕ) : Prop :=
  S.b^(2 * Core.numInfPlaces E * 𝔰.k) ≤
    (S.levelPrime 0 : ℝ)^((𝔰.k - fixerExponent 𝔰)*j)

lemma coversFixer_of_depth [S.IsAdmissible] {j : ℕ}
    (hj : 200 * Core.numInfPlaces E ≤ 499*j) : S.CoversFixer j := by
  have hE := fixerExponent_bound (S:=S)
  have he : fixerExponent 𝔰 ≤ 𝔰.k := by omega
  have hexp : 2 * Core.numInfPlaces E * 𝔰.k ≤ 10*((𝔰.k - fixerExponent 𝔰)*j) := by
    have hsub := Nat.sub_add_cancel he
    have hp := Nat.mul_le_mul_right 𝔰.k hj
    have hu := Nat.mul_le_mul_right j hE
    nlinarith only [hp,hu,congrArg (·*j) hsub]
  exact (pow_le_pow_right₀ S.one_le_b hexp).trans (by
    rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) (S.le_levelPrime 0) _)

lemma coversFixer_link_budget [S.IsAdmissible] (places : Finset (S.chosenPlaces 0))
    (hj : S.CoversFixer #places) :
    (S.b ^ (2*Core.numInfPlaces E) / (S.levelPrime 0 ^ #places : ℕ)) ^ 𝔰.k * S.mainSecondMoment ≤
    S.fixerPrice⁻¹ ^ #places * S.mainSecondMoment := by
  have he : fixerExponent 𝔰 ≤ 𝔰.k := by have := fixerExponent_bound (S:=S); omega
  have hp : 0 < (S.levelPrime 0 : ℝ) := by exact_mod_cast (S.levelPrime_prime_and_ne 0).1.pos
  apply mul_le_mul_of_nonneg_right _ mainSecondMoment_nonneg
  rw [div_pow, Nat.cast_pow, inv_pow, ← one_div, div_le_div_iff₀ (by positivity) (by
    exact pow_pos fixerPrice_pos _),one_mul]
  unfold fixerPrice
  rw [← pow_mul,← pow_mul,← pow_mul]
  calc _ ≤ (S.levelPrime 0 : ℝ)^((𝔰.k - fixerExponent 𝔰)*#places) *
      (S.levelPrime 0 : ℝ)^(fixerExponent 𝔰 * #places) := mul_le_mul_of_nonneg_right hj (by positivity)
       _ = _ := by rw [← pow_add, ← Nat.add_mul, Nat.sub_add_cancel he, Nat.mul_comm]

/-- When the actual meet norm covers the local incidence price, bound the whole cell without the
open-cell main term or the positive-type estimate for non-open elements. -/
lemma secondMoment_covered_fixer_le [HasPrimitiveRoot5040 E] [S.IsAdmissible]
    (places : Finset (S.chosenPlaces 0)) (hj : S.CoversFixer #places)
    (vectors : ∀ w : S.chosenPlaces 0, S.FrameVector w)
    (h_le : ∀ s : S.ResidueGL, secondMoment (S.amplitudeSum .full Set.univ) {s} ≤ 2 * S.sourceDim) :
    secondMoment (S.amplitudeSum .full Set.univ) (S.fixer places vectors) ≤
      (1 + 4/S.b^4) * (S.fixerPrice⁻¹ ^ #places * S.mainSecondMoment) := by
  classical
  have hb : 1000 ≤ S.b := S.thousand_le_b
  let target := S.fixerPrice⁻¹ ^ #places * S.mainSecondMoment
  have ht : 0 ≤ target := mul_nonneg (pow_nonneg (inv_nonneg.mpr (fixerPrice_pos (S:=S)).le) _) mainSecondMoment_nonneg
  have hweight : (S.b ^ (6*𝔰.k))⁻¹ ^ #places * S.mainSecondMoment ≤ target := by
    apply mul_le_mul_of_nonneg_right _ mainSecondMoment_nonneg
    exact pow_le_pow_left₀ (by positivity) (inv_anti₀ fixerPrice_pos fixerPrice_le) _
  have hid : S.identitySecondMoment ≤ target := (le_mul_of_one_le_left identitySecondMoment_nonneg
     (one_le_pow₀ S.one_le_b)).trans ((pow_mul_identitySecondMoment_le_mul_mainSecondMoment places).trans hweight)
  let β (s : S.ResidueGL) := secondMoment (S.amplitudeSum .full Set.univ) {s}
  let Ω : Set S.ResidueGL := {s | s ∈ S.fixer places vectors ∧ ¬∃ ζ : Ô E, S.InScalarCoset ζ s}
  have hex : 23 * Core.numInfPlaces E + 5 ≤ 5 * (𝔰.k * Core.numInfPlaces E) := by
    nlinarith [S.thousand_mul_le_k, NeZero.one_le (n := Core.numInfPlaces E)]
  have h_id_nonneg : 0 ≤ S.identitySecondMoment := identitySecondMoment_nonneg
  have hcos0 : S.b^4 * (2 * S.M^Core.numInfPlaces E * S.identitySecondMoment) ≤ target := calc
    _ ≤ S.b^4 * (S.b * (S.b^23)^Core.numInfPlaces E * S.identitySecondMoment) := by
      grw [M_le_b_pow, show (2:ℝ) ≤ S.b by linarith]
    _ = S.b ^ (23*Core.numInfPlaces E+5) * S.identitySecondMoment := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ S.one_le_b hex)
      identitySecondMoment_nonneg).trans ((pow_mul_identitySecondMoment_le_mul_mainSecondMoment places).trans hweight)
  have hcos : ∑ s : S.ResidueGL with ∃ ζ : Ô E, S.InScalarCoset ζ s, β s ≤ (S.b^4)⁻¹*target :=
    (sum_secondMoment_inScalarCoset_le h_le).trans ((le_inv_mul_iff₀ (by positivity)).2 hcos0)
  have hrest : ∑ s : S.ResidueGL with s ∈ Ω, β s ≤ (1 + (S.b^4)⁻¹)^2 * target := by
    have h_avoid : S.AvoidsScalarCosets Ω := fun ζ h_int _ _ s hs h ↦ hs.2 ⟨⟨ζ,h_int⟩,h⟩
    have h_off : ∀ s ∈ Ω, s ∉ S.reducedImage besselS :=
      fun s hs h ↦ hs.2 ⟨1,inScalarCoset_one h⟩
    rw [← secondMoment_eq_sum_secondMoment_singleton, secondMoment_univ_eq_secondMoment_compl_besselS h_off]
    let C := (S.b ^ (2 * Core.numInfPlaces E) / (S.levelPrime 0 ^ #places : ℕ)) ^ 𝔰.k * S.mainSecondMoment
    have hC : 0 ≤ C := mul_nonneg (by positivity) mainSecondMoment_nonneg
    have hs := sqrt_secondMoment_compl_besselS_le h_avoid hC
      (linkSecondMoment_le_of_le_meetNorm (pow_ne_zero _ (S.levelPrime_prime_and_ne 0).1.ne_zero)
        fun s hs ↦ levelPrime_pow_le_meetNorm_of_mem_partial_fixer hs.1)
    have hc : C ≤ target := coversFixer_link_budget places hj
    have hinv : (S.b^15)⁻¹ ≤ (S.b^4)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ S.one_le_b (by norm_num : 4 ≤ 15))
    have hh : √(secondMoment (S.amplitudeSum .full (S.ratMiddle E).besselSᶜ) Ω) ≤
        (1+(S.b^4)⁻¹)*√target := by
      calc _ ≤ √C + (S.b^15)⁻¹ * √S.identitySecondMoment := hs
        _ ≤ √target + (S.b^4)⁻¹ * √target := by grw [hc,hid,hinv]
        _ = _ := by ring
    grw [(Real.sqrt_le_iff.1 hh).2, mul_pow, Real.sq_sqrt ht]
  have hd : (S.b^4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ S.one_le_b)
  have hn : 0 ≤ (S.b^4)⁻¹ := by positivity
  have hadd : ((S.b^4)⁻¹+(1+(S.b^4)⁻¹)^2)*target ≤ (1+4/S.b^4)*target := by
    apply mul_le_mul_of_nonneg_right _ ht
    rw [div_eq_mul_inv]
    nlinarith [mul_le_mul_of_nonneg_left hd hn]
  calc _ = ∑ s : S.ResidueGL with s ∈ S.fixer places vectors ∧ ∃ ζ : Ô E, S.InScalarCoset ζ s, β s +
        ∑ s : S.ResidueGL with s ∈ Ω, β s := by
        rw [secondMoment_eq_sum_secondMoment_singleton,
          ← sum_filter_add_sum_filter_not _ fun s : S.ResidueGL ↦ ∃ ζ : Ô E, S.InScalarCoset ζ s,
          filter_filter, filter_filter]
        congr!
    _ ≤ ∑ s : S.ResidueGL with ∃ ζ : Ô E, S.InScalarCoset ζ s, β s + ∑ s : S.ResidueGL with s ∈ Ω,
      β s := by
      gcongr
      · exact fun s _ _ ↦ secondMoment_nonneg
      · exact And.right
    _ ≤ _ := by linarith only [hcos,hrest,hadd]

/-- Let the filling `S` be admissible (`IsAdmissible`) and assume Weil data on `E`. Over the open
`s` that fix the given nonzero vectors of the span of the frame at a set of `a` chosen places above
`p₀` (`fixer`) we have `∑ ‖P_s‖² ≤ (1 + 4 b⁻⁴) b^(-6ka) 𝒟_main`. The element `s` is open if at some
chosen place above `p₀` no leading minor of size less than `n = ϱ + 1` of `frameGram`, the matrix of
the products of the frame with its image under `s`, vanishes. -/
lemma secondMoment_fixer_isOpenElement_le [S.IsAdmissible] [WeilData E]
    (places : Finset (S.chosenPlaces 0))
    (vectors : ∀ w : S.chosenPlaces 0, S.FrameVector w) :
    secondMoment (S.amplitudeSum .full Set.univ)
        {s : S.ResidueGL | s ∈ S.fixer places vectors ∧ S.IsOpenElement s} ≤
      (1 + 4 / S.b ^ 4) * ((S.b ^ (6 * 𝔰.k))⁻¹ ^ #places * S.mainSecondMoment) := by
  -- No open element lies in a scalar coset, so the expansion and the main term apply.
  have hb : 1000 ≤ S.b := S.thousand_le_b
  have hb₁ : 1 ≤ S.b := S.one_le_b
  set target : ℝ := (S.b ^ (6 * 𝔰.k))⁻¹ ^ #places * S.mainSecondMoment with h_target_def
  have h_id : S.identitySecondMoment ≤ target := (le_mul_of_one_le_left identitySecondMoment_nonneg
    (one_le_pow₀ hb₁)).trans (pow_mul_identitySecondMoment_le_mul_mainSecondMoment places)
  have h_target_nonneg : 0 ≤ target := identitySecondMoment_nonneg.trans h_id
  set Ω : Set S.ResidueGL := {s | s ∈ S.fixer places vectors ∧ S.IsOpenElement s}
  have h_avoid : S.AvoidsScalarCosets Ω :=
    fun ζ h_int _ _ s hs h_coset ↦ h_coset.not_isOpenElement hs.2
  have h_off : ∀ s ∈ Ω, s ∉ S.reducedImage besselS :=
    fun s hs h ↦ (inScalarCoset_one h).not_isOpenElement hs.2
  -- With `x = b⁻⁴` we have `(1 + x)^(1/2) ≤ 1 + x / 2` and `b⁻¹⁵ ≤ x / 2`.
  have hx₀ : 0 ≤ (S.b ^ 4)⁻¹ := by positivity
  have hx : (S.b ^ 4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hb₁)
  have h_small : (S.b ^ 15)⁻¹ ≤ (S.b ^ 4)⁻¹ / 2 := by
    field_simp
    linarith [le_self_pow₀ hb₁ (by norm_num : 11 ≠ 0)]
  have h_bound : √(secondMoment (S.amplitudeSum .full (S.ratMiddle E).besselSᶜ) Ω) ≤
      (1 + (S.b ^ 4)⁻¹) * √target :=
    calc _ ≤ √((1 + (S.b ^ 4)⁻¹) * target) + (S.b ^ 15)⁻¹ * √S.identitySecondMoment := by
          refine sqrt_secondMoment_compl_besselS_le h_avoid (by positivity) ?_
          rw [h_target_def, ← mul_assoc]
          exact linkSecondMoment_isOpenElement_le places vectors
      _ ≤ (1 + (S.b ^ 4)⁻¹ / 2) * √target + (S.b ^ 4)⁻¹ / 2 * √target := by
        grw [Real.sqrt_mul (by positivity), Real.sqrt_one_add_le (by linarith), h_small, h_id]
      _ = (1 + (S.b ^ 4)⁻¹) * √target := by ring
  calc _ ≤ (1 + (S.b ^ 4)⁻¹) ^ 2 * target := by
        grw [secondMoment_univ_eq_secondMoment_compl_besselS h_off, (Real.sqrt_le_iff.1 h_bound).2,
          mul_pow, Real.sq_sqrt h_target_nonneg]
    _ ≤ (1 + 4 / S.b ^ 4) * target := by
      gcongr
      rw [div_eq_mul_inv]
      nlinarith

/-- The residue-field incidence factor is bounded by the local fixer penalty. -/
lemma local_incidence_cost_le [S.IsAdmissible] (l : Fin 𝔰.n) :
    (S.levelPrime 0 : ℝ) ^ l.val * √(S.levelPrime 0 ^ card 𝔰.BesselIndex) ≤ S.fixerPrice := by
  have hp : (1:ℝ) ≤ S.levelPrime 0 := by exact_mod_cast (S.levelPrime_prime_and_ne 0).1.one_le
  have h_rank : card 𝔰.BesselIndex = 2 * 𝔰.ϱ + 𝔰.k + 1 := by simp +arith
  rw [← sq_le_sq₀ (by positivity) fixerPrice_pos.le, mul_pow, Real.sq_sqrt (by positivity)]
  unfold fixerPrice fixerExponent
  rw [← pow_mul, ← pow_add, ← pow_mul]
  exact pow_le_pow_right₀ hp (by
    change l.val * 2 + card 𝔰.BesselIndex ≤ (𝔰.k/2 + 2*(𝔰.ϱ+1))*2
    have hl : l.val < 𝔰.ϱ+1 := l.isLt
    omega)

open scoped Classical in
/-- Let the filling `S` be admissible (`IsAdmissible`), with large parameter `b = S.b` and with
`k = 𝔰.k` the rank of `X₀`. Let `β ≥ 0` on `ResidueGL` have positive type. Let `Γ` be a subgroup and
`w` a chosen place above `p₀`. The frame consists of the `ϱ + 1` basis vectors `e₁, …, e_ϱ, z`, and
a `FrameVector` at `w` is a nonzero vector of their span, taken modulo `w` or modulo its conjugate.
Suppose that the stabilizer in `Γ` of any such vector carries at most a proportion `1 / S.fixerPrice` of the
sum of `β` over `Γ`. Let `l < 𝔰.n`, and let `δ_l` be the leading minor of size `l` of the
`frameGram` of the component `s 0 w` over the residue field at `w`. Then the `s` in `Γ` with
`δ_l = 0` carry at most a proportion `3 / b¹⁰`. -/
lemma sum_leadingMinor_eq_zero_le [S.IsAdmissible] {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] {β : S.ResidueGL → ℝ} (h_nonneg : ∀ s : S.ResidueGL, 0 ≤ β s)
      {u : S.ResidueGL → V}
    (h_posType : ∀ a b : S.ResidueGL, ⟪u a, u b⟫_ℂ = β (a⁻¹ * b)) {Γ : Subgroup S.ResidueGL}
    {w : S.chosenPlaces 0}
    (h_stab : ∀ d : S.FrameVector w, ∑ s : Γ with s.val ∈ S.vectorFixer w d, β s.val ≤
      (∑ s : Γ, β s.val) / S.fixerPrice) (l : Fin 𝔰.n) :
    ∑ s : Γ with leadingMinor ((S.latticeMiddle (ResField (w : FinPlace E))).frameGram
        (s.val 0 w).val) l.castSucc = 0, β s.val ≤
      3 * (∑ s : Γ, β s.val) / S.b ^ 10 := by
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
      ∑ s : Γ with p s, β s.1 ≤ total / stabFactor :=
    (sum_le_sum_of_subset_of_nonneg (monotone_filter_right _ fun s _ h ↦ hp s h)
      fun s _ _ ↦ h_nonneg s).trans (h_stab d)
  have h_coord (v : Fin l.castSucc → ResField w.1) (hv : v ≠ 0) :
      inclMatrix (ResField w.1) (Fin.castLE l.castSucc.is_le) *ᵥ v ≠ 0 :=
    (map_ne_zero_iff _ (inclMatrix_mulVecLin_injective (Fin.castLEEmb l.castSucc.is_le) _)).2 hv
  have h_fix_vector (v : Fin l.castSucc → ResField w.1) (hv : v ≠ 0) :
      ∑ s with e *ᵥ v = π s • e *ᵥ v, β s.1 ≤ total / stabFactor := by
    refine h_le_of_fixes ⟨false, _, h_coord v hv⟩ _ fun s hs ↦ ?_
    rw [mem_vectorFixer_false, mulVec_mulVec v]
    exact hs.symm
  have h_fix_form (v : Fin l.castSucc → ResField w.1) (hv : v ≠ 0) :
      ∑ s with (J * e) *ᵥ v = invTransposeGL (π s) • (J * e) *ᵥ v, β s.1 ≤ total / stabFactor := by
    refine h_le_of_fixes ⟨true, _, h_coord v hv⟩ _ fun s hs ↦ ?_
    rw [mem_vectorFixer_true, mulVec_mulVec v, mulVec_mulVec v]
    exact hs.symm
  rw [le_div_iff₀' (by positivity)]
  calc _ ≤ card (ResField w.1) * ∑ s with ((J * e)ᵀ * (π s).1 * e).det = 0, β s.1 := by
        simp only [h_det, h_card]
        exact mul_le_mul_of_nonneg_right (S.le_levelPrime 0) (sum_nonneg fun s _ ↦ h_nonneg s)
    _ ≤ 2 * total + card (ResField w.1) ^ card (Fin l.castSucc) *
        √(card (ResField w.1) ^ card 𝔰.BesselIndex) * (total / stabFactor) :=
      card_mul_sum_det_eq_zero_le π e (J * e) (fun s ↦ h_nonneg s) (fun a b ↦ h_posType a b) _
        (by positivity) h_fix_vector h_fix_form
    _ ≤ 2 * total + stabFactor * (total / stabFactor) := by
      grw [h_card, Fintype.card_fin, Fin.val_castSucc, local_incidence_cost_le]
    _ = 3 * total := by field

open scoped Classical in
/-- Let the filling `S` be admissible (`IsAdmissible`), with `k = 𝔰.k` the rank of `X₀` and `S.b`
its large parameter. Let `β ≥ 0` on `ResidueGL` have positive type: `β (a⁻¹ * b) = ⟪u a, u b⟫` for
all `a`, `b`, for a map `u` into an inner product space. Let `Γ` be a subgroup of `ResidueGL` and
`w` a chosen place above `p₀`. Suppose that for every nonzero vector of the span of the frame,
modulo `w` or its conjugate, the elements of `Γ` that fix it (`vectorFixer`) carry at most a
proportion `1 / S.fixerPrice` of the sum of `β` over `Γ`. Then the elements of `Γ` that are not open carry
at most a proportion `S.b⁻⁴` of that sum. -/
lemma sum_not_isOpenElement_le [S.IsAdmissible] {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] {β : S.ResidueGL → ℝ} (h_nonneg : ∀ s : S.ResidueGL, 0 ≤ β s)
      {u : S.ResidueGL → V}
    (h_posType : ∀ a b : S.ResidueGL, ⟪u a, u b⟫_ℂ = β (a⁻¹ * b)) {Γ : Subgroup S.ResidueGL}
    {w : S.chosenPlaces 0}
    (h_stab : ∀ d : S.FrameVector w, ∑ s : Γ with s.val ∈ S.vectorFixer w d, β s.val ≤
      (∑ s : Γ, β s.val) / S.fixerPrice) :
    ∑ s : Γ with ¬S.IsOpenElement s.val, β s.val ≤ (S.b ^ 4)⁻¹ * ∑ s : Γ, β s.val := by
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
      · obtain ⟨l, hl⟩ : ∃ l : Fin 𝔰.n, δ l s.val = 0 := by_contra fun h ↦ hs ⟨w, not_exists.1 h⟩
        refine le_trans ?_ (single_le_sum (fun l _ ↦ ite_nonneg (h_nonneg s) le_rfl) (mem_univ l))
        rw [ite_eq_left hl]
    _ ≤ card (Fin 𝔰.n) • (3 * (∑ s : Γ, β s.1) / S.b ^ 10) :=
      sum_le_card_nsmul _ _ _ fun l _ ↦ sum_leadingMinor_eq_zero_le h_nonneg h_posType h_stab l
    _ ≤ (S.b ^ 4)⁻¹ * ∑ s : Γ, β s.1 := by
      -- `3 n ≤ 3 b ≤ b⁶`
      have h_three : 3 ≤ S.b ^ 5 := le_trans (by linarith) (le_self_pow₀ S.one_le_b (by norm_num))
      grw [Fintype.card_fin, nsmul_eq_mul, S.succ_le_b, h_three]
      exact le_of_eq (by field)

/-- Let the filling `S` over the CM field `E` be admissible (`IsAdmissible`) and assume Weil data on
`E`, which include a primitive `5040`-th root of unity. If `s ↦ ‖P_s‖²` has positive type, that is,
`‖P_(x⁻¹ y)‖² = ⟪u x, u y⟫` for vectors `u x` of an inner product space, and `‖P_1‖² ≤ 2 D_X`, then
`∑ ‖P_s‖² ≤ (1 + 5/(b⁴−1)) 𝒟_main`. -/
theorem sum_secondMoment_le_exact [S.IsAdmissible] {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [WeilData E] (u : S.ResidueGL → V)
    (h_posType : ∀ a b : S.ResidueGL,
      ⟪u a, u b⟫_ℂ = (secondMoment (S.amplitudeSum .full Set.univ) {a⁻¹ * b} :
      ℝ))
    (h_one : secondMoment (S.amplitudeSum .full Set.univ) {1} ≤ 2 * S.sourceDim) :
    ∑ s : S.ResidueGL, secondMoment (S.amplitudeSum .full Set.univ) {s} ≤
      (1 + 5 / (S.b ^ 4 - 1)) * S.mainSecondMoment := by
  classical
  -- Choose places and vectors maximizing `stabFactor ^ #places` times the sum over the fixer.
  -- Comparison with the empty set of places shows that it suffices to bound the sum for this
  -- choice.
  have hb : 1000 ≤ S.b := S.thousand_le_b
  have hden : 0 < S.b ^ 4 - 1 := by nlinarith [show (2:ℝ)^4 ≤ S.b^4 from pow_le_pow_left₀ (by norm_num) (by linarith) 4]
  have h_main_nonneg : 0 ≤ S.mainSecondMoment := mainSecondMoment_nonneg
  let β (s : S.ResidueGL) : ℝ := secondMoment (S.amplitudeSum .full Set.univ) {s}
  have h_nonneg (s : S.ResidueGL) : 0 ≤ β s := secondMoment_nonneg
  set stabFactor : ℝ := S.fixerPrice
  have hstab_pos : 0 < stabFactor := fixerPrice_pos
  let mass (places : Finset (S.chosenPlaces 0))
      (vectors : ∀ w : S.chosenPlaces 0, S.FrameVector w) : ℝ :=
    ∑ s : S.ResidueGL with s ∈ S.fixer places vectors, β s
  have : Nonempty (∀ w : S.chosenPlaces 0, S.FrameVector w) := ⟨fun _ ↦ (true, ⟨1, one_ne_zero⟩)⟩
  obtain ⟨places, vectors, h_max⟩ : ∃ places vectors, ∀ places' vectors',
      stabFactor ^ #places' * mass places' vectors' ≤
        stabFactor ^ #places * mass places vectors := by
    simpa only [Prod.exists, Prod.forall, Function.uncurry_apply_pair] using Finite.exists_max
      (Function.uncurry fun places vectors ↦ stabFactor ^ #places * mass places vectors)
  suffices h_mass : mass places vectors ≤
      (1 + 5 / (S.b ^ 4 - 1)) * (stabFactor⁻¹ ^ #places * S.mainSecondMoment) by
    calc _ = stabFactor ^ #(∅ : Finset (S.chosenPlaces 0)) * mass ∅ vectors := by
          simp [mass, β, mem_fixer]
      _ ≤ stabFactor ^ #places * mass places vectors := h_max ∅ vectors
      _ ≤ stabFactor ^ #places *
          ((1 + 5 / (S.b ^ 4 - 1)) * (stabFactor⁻¹ ^ #places * S.mainSecondMoment)) := by gcongr
      _ = (1 + 5 / (S.b ^ 4 - 1)) * S.mainSecondMoment := by
        rw [inv_pow]
        field
  by_cases hdeep : S.CoversFixer #places
  · calc _ = secondMoment (S.amplitudeSum .full Set.univ) (S.fixer places vectors) :=
          (secondMoment_eq_sum_secondMoment_singleton _ (S.fixer places vectors : Set S.ResidueGL)).symm
      _ ≤ _ := (secondMoment_covered_fixer_le places hdeep vectors (fun s ↦
          (le_apply_one_of_inner_eq (β := β) h_posType s).trans h_one)).trans
          (mul_le_mul_of_nonneg_right (by
            have hpos : 0 < S.b^4 := by positivity
            rw [add_le_add_iff_left]
            apply (div_le_div_iff₀ hpos hden).2
            linarith) (by positivity))
  have h_places : places ≠ univ := by
    intro heq
    apply hdeep
    apply coversFixer_of_depth
    rw [heq,card_univ,S.card_chosenPlaces]
    omega
  -- Take `w ∉ places`. Stabilizers of vectors at `w` are fixers for `insert w places`, so they are
  -- small by maximality.
  obtain ⟨w, hw⟩ : ∃ w : S.chosenPlaces 0, w ∉ places :=
    not_forall.1 (mt eq_univ_iff_forall.2 h_places)
  have mass_eq : mass places vectors = ∑ s : S.fixer places vectors, β s.1 :=
    sum_subtype _ (by simp) β
  have h_stab (d : S.FrameVector w) :
      ∑ s : S.fixer places vectors with s.1 ∈ S.vectorFixer w d, β s.1 ≤
        mass places vectors / stabFactor := by
    have h_le := h_max (insert w places) (Function.update vectors w d)
    rw [card_insert_of_notMem hw, pow_succ, mul_assoc, mul_le_mul_iff_right₀ (by positivity),
      ← le_div_iff₀' (by positivity)] at h_le
    rw [sum_subgroup_filter _ (· ∈ S.vectorFixer w d)]
    simpa only [mass, mem_fixer_insert hw] using h_le
  have h_other : ∑ s : S.fixer places vectors with ¬S.IsOpenElement s.1, β s.1 ≤
      (S.b ^ 4)⁻¹ * mass places vectors := by
    rw [mass_eq] at h_stab ⊢
    exact sum_not_isOpenElement_le h_nonneg h_posType h_stab
  have h_open : ∑ s : S.fixer places vectors with S.IsOpenElement s.1, β s.1 ≤
      (1 + 4 / S.b ^ 4) * (stabFactor⁻¹ ^ #places * S.mainSecondMoment) := by
    apply le_trans _ (show (1+4/S.b^4)*((S.b^(6*𝔰.k))⁻¹ ^ #places * S.mainSecondMoment) ≤
        (1+4/S.b^4)*(stabFactor⁻¹ ^ #places*S.mainSecondMoment) by
      gcongr
      exact fixerPrice_le (S:=S))
    refine le_trans (le_of_eq ?_) (secondMoment_fixer_isOpenElement_le places vectors)
    rw [sum_subgroup_filter, secondMoment_eq_sum_secondMoment_singleton]
    congr!
  have h_split : mass places vectors ≤
      (1 + 4 / S.b ^ 4) * (stabFactor⁻¹ ^ #places * S.mainSecondMoment) + (S.b ^ 4)⁻¹ * mass places
        vectors := by
    grw [← h_open, ← h_other, sum_filter_add_sum_filter_not, mass_eq]
  simp only [div_eq_mul_inv _ (S.b ^ 4)] at h_split ⊢
  exact Portfolio.FINERQuantitative.affine_tail_contraction_coupled_b4 (by linarith) h_split

/-- Comparison with the historical nine-coefficient interface. -/
lemma exactMoment_le_nine {b : ℝ} (hb : 1000 ≤ b) :
    1+5/(b^4-1) ≤ 1+9/b^4 := by
  have h : (16:ℝ) ≤ b^4 := by
    calc
      (16 : ℝ) = 2^4 := by norm_num
      _ ≤ b^4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
  apply add_le_add_right
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith


end Filling

end New
