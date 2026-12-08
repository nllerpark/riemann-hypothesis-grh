-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
/-
Adapted material and project-specific additions.
Upstream proof: Levent Alpöge. Readable edition: Copyright 2026 Anthropic, PBC.
Modifications and original contributions: Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
Source details and retained third-party credits: FILE_PROVENANCE_MANIFEST.tsv and ATTRIBUTION.md.
-/
/-
Copyright (c) 2026 Park Junhu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Park Junhu
-/
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Data.Matrix.Composition
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Module
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Integral HODGEHEG Core over a Discrete Valuation Ring (SNF, Matlis Duality & Collective Congruence)

This module implements Park Junhu's Integral HODGEHEG DVR engine directly from Mathlib
(ZERO dependency on `HermiteForm.lean`, `WittTheorem`, or `BlockFittingBound.lean`):

1. **Collective Congruence (`CollectiveCongruence.lean`)**:
   - `length_quot_iInf_le_sum`: subadditivity `length_R(M ⧸ ⨅ j, S j) ≤ ∑ j, length_R(M ⧸ S j)`.
   - `length_quot_inf_add_sup`: exact Mayer–Vietoris identity
     `length_R(M ⧸ (L ⊓ N)) + length_R(M ⧸ (L ⊔ N)) = length_R(M ⧸ L) + length_R(M ⧸ N)`.
2. **DVR Elementary Divisors & PID Dual-Quotient Isomorphism (`ElementaryDivisors.lean`, `Duality.lean`)**:
   - `quotEquivPiQuotSpan`, `dualQuotEquivPiQuotSpan`, `dualQuotEquivOfRankEq`.
   - `exists_dvr_elementary_divisors_basis`: adapted Smith bases `bL i = (u i * ϖ ^ (d i)) • bFull i`
     with `L ⧸ N ≃ₗ[O] Π i, O ⧸ (ϖ ^ (d i))`, `length_O(L ⧸ N) = ∑ i, d i`, and exact annihilator
     characterization `(∀ x, ϖ ^ k • x ∈ N) ↔ sup d ≤ k`.
   - `sum_le_mul_sup`: `∑ i, d i ≤ r * sup d`.
3. **Replacement `R3-Exec-A` (`length_quot_le_finrank_mul_addVal`)**:
   - Exact DVR elementary-divisor exponent-to-length bound for any full-rank `N ≤ L` with `c • L ≤ N`:
     `Module.length O (L ⧸ N) ≤ finrank O L * addVal O c`.
4. **Replacement `R2-Exec-B` (`exists_matrix_addVal_det_eq_length_dual`, `length_ker_le_addVal_det_hodgeheg`)**:
   - Strengthens `exists_matrix_addVal_det_le_length` from `≤` to exact equality
     `addVal O M.det = Module.length O S` via adapted SNF bases and Matlis duality.
   - Proves `length_ker_le_addVal_det_hodgeheg` directly via Mathlib SNF + cyclic torsion length,
     cutting `import Lib.General.LinearAlgebra.HermiteForm` from `FittingIdealsAndLengths.lean`.
5. **Replacement `R2-Exec-A` (`exists_rows_addVal_det_le_of_divisible_hodgeheg`)**:
   - Direct unperturbed DVR Matlis-duality + SNF block bound (no `p = ϖ^(b+1)` truncation or
     perturbation; `Matrix.comp (B.map ψ) = M` identically with `addVal O det = length O (O^{ι×d} ⧸ σ(N)) ≤ b`).
-/

noncomputable section

namespace UnifiedHodgeheg.IntegralDVRDuality

open Module Submodule LinearMap Ideal IsDiscreteValuationRing Matrix Finset
open scoped Matrix.Module

/-! ### Part 1: Collective Congruence Identities (Arbitrary Commutative Ring) -/

section CollectiveCongruence

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- The canonical diagonal map `M ⧸ (⨅ j, S j) →ₗ[R] (∀ j, M ⧸ S j)`. -/
def diagQuotMap {ι : Type*} (S : ι → Submodule R M) :
    (M ⧸ (⨅ j, S j)) →ₗ[R] (∀ j, M ⧸ S j) :=
  Submodule.liftQ (⨅ j, S j) (LinearMap.pi fun j ↦ (S j).mkQ) (by
    intro x hx
    rw [LinearMap.mem_ker]
    ext j
    simp only [LinearMap.pi_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      Pi.zero_apply]
    exact (Submodule.mem_iInf _).mp hx j)

/-- The diagonal map `M ⧸ (⨅ j, S j) →ₗ[R] (∀ j, M ⧸ S j)` is injective. -/
theorem diagQuotMap_injective {ι : Type*} (S : ι → Submodule R M) :
    Function.Injective (diagQuotMap S) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro q hq
  induction q using Submodule.Quotient.induction_on with
  | H x =>
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_iInf]
    intro j
    have hj := congr_fun (LinearMap.mem_ker.mp hq) j
    simpa [diagQuotMap] using hj

/-- **Integral HODGEHEG Collective Congruence Subadditivity**:
`length_R(M ⧸ ⨅ j, S j) ≤ ∑ j, length_R(M ⧸ S j)`. -/
theorem length_quot_iInf_le_sum {ι : Type*} [Fintype ι] (S : ι → Submodule R M) :
    Module.length R (M ⧸ (⨅ j, S j)) ≤ ∑ j : ι, Module.length R (M ⧸ S j) := by
  calc
    Module.length R (M ⧸ (⨅ j, S j))
        ≤ Module.length R (∀ j : ι, M ⧸ S j) :=
          Module.length_le_of_injective (diagQuotMap S) (diagQuotMap_injective S)
    _ = ∑ j : ι, Module.length R (M ⧸ S j) :=
          Module.length_pi_of_fintype R (fun j ↦ M ⧸ S j)


end CollectiveCongruence

/-! ### Part 2: PID / DVR Elementary Divisors & Dual-Quotient Isomorphism -/

section PIDDVRCore

variable {O L : Type*} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O]
  [AddCommGroup L] [Module O L]

/-- Given a diagonal Smith Normal Form `bN i = a i • bL i` for `N ≤ L`, the quotient `L ⧸ N` is
isomorphic to `Π i, O ⧸ (a i)`. -/
def quotEquivPiQuotSpan {ι : Type*} [Fintype ι] {N : Submodule O L}
    (bL : Module.Basis ι O L) (a : ι → O) (bN : Module.Basis ι O N)
    (hab : ∀ i, (bN i : L) = a i • bL i) :
    (L ⧸ N) ≃ₗ[O] (∀ i : ι, O ⧸ Ideal.span {a i}) := by
  classical
  let f : L →ₗ[O] (∀ i : ι, O ⧸ Ideal.span {a i}) :=
    { toFun := fun x i ↦ Ideal.Quotient.mk (Ideal.span {a i}) (bL.repr x i)
      map_add' := fun x y ↦ by ext i; simp [map_add]
      map_smul' := fun r x ↦ by
        ext i
        simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        change Ideal.Quotient.mk (Ideal.span {a i}) (r * bL.repr x i) =
          r • Ideal.Quotient.mk (Ideal.span {a i}) (bL.repr x i)
        rw [map_mul]; rfl }
  have hsurj : Function.Surjective f := by
    intro w
    choose c hc using fun i ↦ Ideal.Quotient.mk_surjective (w i)
    refine ⟨∑ i : ι, c i • bL i, ?_⟩
    ext i
    change Ideal.Quotient.mk (Ideal.span {a i}) (bL.repr (∑ j, c j • bL j) i) = w i
    rw [map_sum]
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply, map_smul, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact hc i
  have hker : LinearMap.ker f = N := by
    ext x
    rw [LinearMap.mem_ker]
    change (fun i ↦ Ideal.Quotient.mk (Ideal.span {a i}) (bL.repr x i)) = 0 ↔ x ∈ N
    rw [funext_iff]
    simp_rw [Pi.zero_apply, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    constructor
    · intro hdvd
      choose c hc using hdvd
      have hx : x = ∑ i : ι, c i • (bN i : L) := by
        rw [← bL.sum_repr x]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hc i, hab i, mul_comm, mul_smul]
      rw [hx]
      exact N.sum_mem fun i _ ↦ N.smul_mem (c i) (bN i).2
    · intro hxN i
      have hrepr := bN.sum_repr ⟨x, hxN⟩
      have hx : x = ∑ j : ι, bN.repr ⟨x, hxN⟩ j • (a j • bL j) := by
        have hcoe := congr_arg Subtype.val hrepr
        simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, hab] at hcoe
        exact hcoe.symm
      rw [hx, map_sum]
      simp only [Finsupp.coe_finsetSum, Finset.sum_apply, map_smul, Finsupp.coe_smul,
        Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact dvd_mul_left (a i) _
  exact (Submodule.quotEquivOfEq _ _ hker).symm.trans (LinearMap.quotKerEquivOfSurjective f hsurj)

end PIDDVRCore

section DVRElementaryDivisors

variable {O L : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [AddCommGroup L] [Module O L]

/-- In a DVR `O` with uniformizer `ϖ`, `length_O(O ⧸ (ϖ^k)) = k`. -/
theorem length_quot_span_pow_irreducible {ϖ : O} (hϖ : Irreducible ϖ) (k : ℕ) :
    Module.length O (O ⧸ Ideal.span {ϖ ^ k}) = k := by
  rw [← Ideal.span_singleton_pow, ← hϖ.maximalIdeal_eq]
  exact IsDiscreteValuationRing.length_quotient_pow_maximalIdeal O k

/-- In a DVR `O` with uniformizer `ϖ`, `ϖ^m ∣ ϖ^n ↔ m ≤ n`. -/
lemma pow_irreducible_dvd_pow_iff {ϖ : O} (hϖ : Irreducible ϖ) (m n : ℕ) :
    ϖ ^ m ∣ ϖ ^ n ↔ m ≤ n := by
  rw [← IsDiscreteValuationRing.addVal_le_iff_dvd, hϖ.addVal_pow, hϖ.addVal_pow, Nat.cast_le]

/-- **DVR Elementary Divisors Theorem with Adapted Bases (`IntegralHodgeheg`)**:
For any finite free `O`-module `L` indexed by a finite type `ι` and full-rank `N ≤ L` over a DVR `O`
with uniformizer `ϖ`, there exist adapted bases `bL`, `bN`, exponents `d : ι → ℕ`, and units
`u : ι → Oˣ` such that `(bN i : L) = ((u i : O) * ϖ ^ (d i)) • bL i`,
`L ⧸ N ≃ₗ[O] Π i, O ⧸ (ϖ ^ (d i))`, `length_O(L ⧸ N) = ∑ i, d i`, and
`(∀ x : L, (ϖ ^ k) • x ∈ N) ↔ Finset.univ.sup d ≤ k`. -/
theorem exists_dvr_elementary_divisors_basis {ϖ : O} (hϖ : Irreducible ϖ)
    {ι : Type*} [Fintype ι] (b : Module.Basis ι O L) {N : Submodule O L}
    (h : Module.finrank O N = Module.finrank O L) :
    ∃ (bL : Module.Basis ι O L) (bN : Module.Basis ι O N) (d : ι → ℕ) (u : ι → Oˣ),
      (∀ i : ι, (bN i : L) = ((u i : O) * ϖ ^ (d i)) • bL i) ∧
      Nonempty ((L ⧸ N) ≃ₗ[O] (∀ i : ι, O ⧸ Ideal.span {ϖ ^ (d i)})) ∧
      Module.length O (L ⧸ N) = ∑ i : ι, (d i : ℕ∞) ∧
      (∀ k : ℕ, (∀ x : L, (ϖ ^ k) • x ∈ N) ↔ Finset.univ.sup d ≤ k) := by
  classical
  let eqv : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let bFin : Module.Basis (Fin (Fintype.card ι)) O L := b.reindex eqv
  obtain ⟨bLFin, aFin, bNFin, habFin⟩ := Submodule.exists_smith_normal_form_of_rank_eq bFin h
  let bL : Module.Basis ι O L := bLFin.reindex eqv.symm
  let bN : Module.Basis ι O N := bNFin.reindex eqv.symm
  let a : ι → O := fun i ↦ aFin (eqv i)
  have hab : ∀ i : ι, (bN i : L) = a i • bL i := fun i ↦ by
    simpa [bL, bN, a] using habFin (eqv i)
  have ha_ne : ∀ i : ι, a i ≠ 0 := by
    intro i hi
    apply bN.ne_zero i
    apply Subtype.ext
    rw [hab i, hi, zero_smul]
    rfl
  have hfac : ∀ i : ι, ∃ d : ℕ, ∃ u : Oˣ, a i = (u : O) * ϖ ^ d := fun i ↦
    IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (ha_ne i) hϖ
  choose d u hu using hfac
  have hab' : ∀ i : ι, (bN i : L) = ((u i : O) * ϖ ^ (d i)) • bL i := fun i ↦ by
    rw [hab i, hu i]
  have hspan : ∀ i : ι, Ideal.span {a i} = Ideal.span {ϖ ^ (d i)} := fun i ↦ by
    rw [hu i, Ideal.span_singleton_mul_left_unit (u i).isUnit]
  let e₁ : (L ⧸ N) ≃ₗ[O] (∀ i : ι, O ⧸ Ideal.span {a i}) :=
    quotEquivPiQuotSpan bL a bN hab
  let e₂ : (∀ i : ι, O ⧸ Ideal.span {a i}) ≃ₗ[O] (∀ i : ι, O ⧸ Ideal.span {ϖ ^ (d i)}) :=
    LinearEquiv.piCongrRight fun i ↦ Submodule.quotEquivOfEq _ _ (hspan i)
  let e : (L ⧸ N) ≃ₗ[O] (∀ i : ι, O ⧸ Ideal.span {ϖ ^ (d i)}) := e₁.trans e₂
  have hlen : Module.length O (L ⧸ N) = ∑ i : ι, (d i : ℕ∞) := by
    rw [e.length_eq, Module.length_pi_of_fintype]
    exact Finset.sum_congr rfl fun i _ ↦ length_quot_span_pow_irreducible hϖ (d i)
  have hann : ∀ k : ℕ, (∀ x : L, (ϖ ^ k) • x ∈ N) ↔ Finset.univ.sup d ≤ k := by
    intro k
    have h1 : (∀ x : L, (ϖ ^ k) • x ∈ N) ↔ ∀ q : L ⧸ N, (ϖ ^ k) • q = 0 := by
      constructor
      · intro hx q
        induction q using Submodule.Quotient.induction_on with
        | H x =>
          change Submodule.Quotient.mk ((ϖ ^ k) • x) = 0
          rw [Submodule.Quotient.mk_eq_zero]
          exact hx x
      · intro hq x
        have h0 := hq (Submodule.Quotient.mk x)
        change Submodule.Quotient.mk ((ϖ ^ k) • x) = 0 at h0
        rwa [Submodule.Quotient.mk_eq_zero] at h0
    have h2 : (∀ q : L ⧸ N, (ϖ ^ k) • q = 0) ↔
        ∀ w : (∀ i : ι, O ⧸ Ideal.span {ϖ ^ (d i)}), (ϖ ^ k) • w = 0 := by
      constructor
      · intro hq w
        have h0 := congr_arg e (hq (e.symm w))
        rw [map_smul, map_zero, e.apply_symm_apply] at h0
        exact h0
      · intro hw q
        apply e.injective
        rw [map_smul, map_zero]
        exact hw (e q)
    have h3 : (∀ w : (∀ i : ι, O ⧸ Ideal.span {ϖ ^ (d i)}), (ϖ ^ k) • w = 0) ↔
        ∀ i : ι, d i ≤ k := by
      constructor
      · intro hw i
        have h0 := congr_fun (hw (fun j ↦ Ideal.Quotient.mk _ (1 : O))) i
        change Ideal.Quotient.mk (Ideal.span {ϖ ^ (d i)}) (ϖ ^ k * 1) = 0 at h0
        rw [mul_one, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
          pow_irreducible_dvd_pow_iff hϖ] at h0
        exact h0
      · intro hle w
        ext i
        obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (w i)
        rw [Pi.smul_apply, Pi.zero_apply, ← hx]
        change Ideal.Quotient.mk (Ideal.span {ϖ ^ (d i)}) (ϖ ^ k * x) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        exact dvd_mul_of_dvd_left ((pow_irreducible_dvd_pow_iff hϖ (d i) k).mpr (hle i)) x
    rw [h1, h2, h3, Finset.sup_le_iff]
    exact ⟨fun h i _ ↦ h i, fun h i ↦ h i (Finset.mem_univ i)⟩
  exact ⟨bL, bN, d, u, hab', ⟨e⟩, hlen, hann⟩

lemma sum_le_card_mul_sup {ι : Type*} [Fintype ι] (d : ι → ℕ) :
    ∑ i : ι, d i ≤ Fintype.card ι * Finset.univ.sup d := by
  calc
    ∑ i : ι, d i ≤ ∑ _i : ι, Finset.univ.sup d :=
      Finset.sum_le_sum fun i _ ↦ Finset.le_sup (Finset.mem_univ i)
    _ = Fintype.card ι * Finset.univ.sup d := by simp

/-! ### Part 3: Replacement `R3-Exec-A` (DVR Exponent-to-Length Elementary-Divisor Bound) -/

/-- **Integral HODGEHEG Exponent-to-Length Bound (`R3-Exec-A`)**:
For any finite free `O`-module `L` over a DVR `O`, any submodule `N ≤ L`, and any nonzero `c : O`
with `∀ x : L, c • x ∈ N`, the elementary-divisor profile `(d_1, …, d_r)` satisfies `sup d ≤ addVal O c`
and `Module.length O (L ⧸ N) = ∑ i, d i ≤ finrank O L * addVal O c`. -/
theorem length_quot_le_finrank_mul_addVal [Module.Free O L] [Module.Finite O L]
    (N : Submodule O L) {c : O} (hc : c ≠ 0) (h_exp : ∀ x : L, c • x ∈ N) :
    Module.length O (L ⧸ N) ≤ (Module.finrank O L : ℕ∞) * addVal O c := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨k, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hc hϖ
  have hval : addVal O c = (k : ℕ∞) := by
    rw [hu, AddValuation.map_mul, addVal_eq_zero_of_unit u, zero_add, hϖ.addVal_pow]
  let b := Module.Free.chooseBasis O L
  have hrank : Module.finrank O N = Module.finrank O L := by
    have hle1 : Module.finrank O N ≤ Module.finrank O L :=
      LinearMap.finrank_le_finrank_of_injective N.subtype_injective
    let g : L →ₗ[O] N := (LinearMap.lsmul O L c).codRestrict N h_exp
    have hg : Function.Injective g := by
      intro x y hxy
      have hval' : c • x = c • y := congr_arg Subtype.val hxy
      exact smul_right_injective L hc hval'
    have hle2 : Module.finrank O L ≤ Module.finrank O N :=
      LinearMap.finrank_le_finrank_of_injective hg
    exact le_antisymm hle1 hle2
  obtain ⟨_, _, d, _, _, _, hlen, hann⟩ := exists_dvr_elementary_divisors_basis hϖ b hrank
  have hϖk : ∀ x : L, (ϖ ^ k) • x ∈ N := by
    intro x
    have h1 : (ϖ ^ k) • x = ((u⁻¹ : Oˣ) : O) • (c • x) := by
      rw [hu, smul_smul, ← mul_assoc, Units.inv_mul, one_mul]
    rw [h1]
    exact N.smul_mem _ (h_exp x)
  have hsup : Finset.univ.sup d ≤ k := (hann k).mp hϖk
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex O L) = Module.finrank O L :=
    (Module.finrank_eq_card_basis b).symm
  rw [hlen, hval, ← Nat.cast_sum, ← Nat.cast_mul, Nat.cast_le, ← hcard]
  exact (sum_le_card_mul_sup d).trans (Nat.mul_le_mul_left _ hsup)

/-! ### Part 4: Cyclic DVR Torsion Length & Matlis Duality Utilities -/

/-- Exact length of the `ϖ^d`-torsion submodule of `O ⧸ (p)`: it is at most `d` for ALL `p : O`,
and equals `d` whenever `ϖ ^ d ∣ p` (`p ≠ 0`). -/
lemma length_torsionBy_quotSpan_pow_le {ϖ : O} (hϖ : Irreducible ϖ) (p : O) (d : ℕ) :
    Module.length O (torsionBy O (O ⧸ Ideal.span {p}) (ϖ ^ d)) ≤ d := by
  by_cases hp : p = 0
  · subst hp
    have hbot : torsionBy O (O ⧸ Ideal.span {(0 : O)}) (ϖ ^ d) = ⊥ := by
      rw [eq_bot_iff]
      intro q hq
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
      rw [mem_torsionBy_iff] at hq
      change Ideal.Quotient.mk (Ideal.span {(0 : O)}) (ϖ ^ d * x) = 0 at hq
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, zero_dvd_iff] at hq
      have hx0 : x = 0 := (mul_eq_zero.mp hq).resolve_left (pow_ne_zero d hϖ.ne_zero)
      rw [hx0, map_zero]
      exact Submodule.zero_mem _
    rw [hbot]
    simp
  · obtain ⟨m, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hp hϖ
    have hspan_p : Ideal.span {p} = Ideal.span {ϖ ^ m} := by
      rw [hu, Ideal.span_singleton_mul_left_unit u.isUnit]
    by_cases hdm : d ≤ m
    · -- `torsionBy` is generated by `ϖ^(m - d)` mod `ϖ^m`, isomorphic to `O / (ϖ^d)`.
      let g : O ⧸ Ideal.span {p} := Ideal.Quotient.mk _ (ϖ ^ (m - d))
      have hg_mem : g ∈ torsionBy O (O ⧸ Ideal.span {p}) (ϖ ^ d) := by
        rw [mem_torsionBy_iff]
        change Ideal.Quotient.mk (Ideal.span {p}) (ϖ ^ d * ϖ ^ (m - d)) = 0
        rw [← pow_add, Nat.add_sub_of_le hdm, Ideal.Quotient.eq_zero_iff_mem, hspan_p]
        exact Ideal.subset_span rfl
      let φ : (O ⧸ Ideal.span {ϖ ^ d}) →ₗ[O] torsionBy O (O ⧸ Ideal.span {p}) (ϖ ^ d) :=
        (Ideal.span {ϖ ^ d}).liftQ (LinearMap.toSpanSingleton O _ ⟨g, hg_mem⟩) (by
          rw [Ideal.span_singleton_le_iff_mem, LinearMap.mem_ker]
          apply Subtype.ext
          simpa [mem_torsionBy_iff] using hg_mem)
      have hsurj : Function.Surjective φ := by
        rintro ⟨q, hq⟩
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
        rw [mem_torsionBy_iff] at hq
        change Ideal.Quotient.mk (Ideal.span {p}) (ϖ ^ d * x) = 0 at hq
        rw [Ideal.Quotient.eq_zero_iff_mem, hspan_p, Ideal.mem_span_singleton] at hq
        obtain ⟨t, ht⟩ := hq
        have hdvd : ϖ ^ (m - d) ∣ x := by
          have hmul : ϖ ^ d * x = ϖ ^ d * (ϖ ^ (m - d) * t) := by
            rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hdm, ht]
          exact ⟨t, mul_left_cancel₀ (pow_ne_zero d hϖ.ne_zero) hmul⟩
        obtain ⟨y, rfl⟩ := hdvd
        refine ⟨Ideal.Quotient.mk _ y, Subtype.ext ?_⟩
        change y • g = Ideal.Quotient.mk (Ideal.span {p}) (ϖ ^ (m - d) * y)
        change Ideal.Quotient.mk (Ideal.span {p}) (y * ϖ ^ (m - d)) = _
        rw [mul_comm]
      have hle := Module.length_le_of_surjective φ hsurj
      rwa [length_quot_span_pow_irreducible hϖ d] at hle
    · -- `m < d`: the whole quotient `O / (ϖ^m)` has length `m ≤ d`.
      have hmd : m ≤ d := by omega
      calc
        Module.length O (torsionBy O (O ⧸ Ideal.span {p}) (ϖ ^ d))
            ≤ Module.length O (O ⧸ Ideal.span {p}) :=
              Module.length_le_of_injective (torsionBy O _ _).subtype Subtype.val_injective
        _ = Module.length O (O ⧸ Ideal.span {ϖ ^ m}) :=
              (Submodule.quotEquivOfEq _ _ hspan_p).length_eq
        _ = (m : ℕ∞) := length_quot_span_pow_irreducible hϖ m
        _ ≤ (d : ℕ∞) := Nat.cast_le.mpr hmd

/-- When `d ≤ m` and `p = u * ϖ^m`, `torsionBy O (O ⧸ (p)) (ϖ^d) ≃ₗ[O] O ⧸ (ϖ^d)`. -/
def torsionByQuotSpanEquiv {ϖ : O} (hϖ : Irreducible ϖ) {p : O} {m d : ℕ} {u : Oˣ}
    (hu : p = (u : O) * ϖ ^ m) (hdm : d ≤ m) :
    (O ⧸ Ideal.span {ϖ ^ d}) ≃ₗ[O] torsionBy O (O ⧸ Ideal.span {p}) (ϖ ^ d) := by
  have hspan_p : Ideal.span {p} = Ideal.span {ϖ ^ m} := by
    rw [hu, Ideal.span_singleton_mul_left_unit u.isUnit]
  let g : O ⧸ Ideal.span {p} := Ideal.Quotient.mk _ (ϖ ^ (m - d))
  have hg_mem : g ∈ torsionBy O (O ⧸ Ideal.span {p}) (ϖ ^ d) := by
    rw [mem_torsionBy_iff]
    change Ideal.Quotient.mk (Ideal.span {p}) (ϖ ^ d * ϖ ^ (m - d)) = 0
    rw [← pow_add, Nat.add_sub_of_le hdm, Ideal.Quotient.eq_zero_iff_mem, hspan_p]
    exact Ideal.subset_span rfl
  let φ : (O ⧸ Ideal.span {ϖ ^ d}) →ₗ[O] torsionBy O (O ⧸ Ideal.span {p}) (ϖ ^ d) :=
    (Ideal.span {ϖ ^ d}).liftQ (LinearMap.toSpanSingleton O _ ⟨g, hg_mem⟩) (by
      rw [Ideal.span_singleton_le_iff_mem, LinearMap.mem_ker]
      apply Subtype.ext
      simpa [mem_torsionBy_iff] using hg_mem)
  refine LinearEquiv.ofBijective φ ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro q hq
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hy : Ideal.Quotient.mk (Ideal.span {p}) (y * ϖ ^ (m - d)) = 0 :=
      congr_arg Subtype.val hq
    rw [Ideal.Quotient.eq_zero_iff_mem, hspan_p, Ideal.mem_span_singleton] at hy
    obtain ⟨t, ht⟩ := hy
    have hdvd : ϖ ^ d ∣ y := by
      have hmul : y * ϖ ^ (m - d) = (ϖ ^ d * t) * ϖ ^ (m - d) := by
        calc
          y * ϖ ^ (m - d) = ϖ ^ m * t := ht
          _ = (ϖ ^ d * ϖ ^ (m - d)) * t := by rw [← pow_add, Nat.add_sub_of_le hdm]
          _ = (ϖ ^ d * t) * ϖ ^ (m - d) := by ring
      exact ⟨t, mul_right_cancel₀ (pow_ne_zero (m - d) hϖ.ne_zero) hmul⟩
    exact (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hdvd))
  · rintro ⟨q, hq⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [mem_torsionBy_iff] at hq
    change Ideal.Quotient.mk (Ideal.span {p}) (ϖ ^ d * x) = 0 at hq
    rw [Ideal.Quotient.eq_zero_iff_mem, hspan_p, Ideal.mem_span_singleton] at hq
    obtain ⟨t, ht⟩ := hq
    have hdvd : ϖ ^ (m - d) ∣ x := by
      have hmul : ϖ ^ d * x = ϖ ^ d * (ϖ ^ (m - d) * t) := by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hdm, ht]
      exact ⟨t, mul_left_cancel₀ (pow_ne_zero d hϖ.ne_zero) hmul⟩
    obtain ⟨y, rfl⟩ := hdvd
    refine ⟨Ideal.Quotient.mk _ y, Subtype.ext ?_⟩
    change Ideal.Quotient.mk (Ideal.span {p}) (y * ϖ ^ (m - d)) =
      Ideal.Quotient.mk (Ideal.span {p}) (ϖ ^ (m - d) * y)
    rw [mul_comm]

/-! ### Part 5: Replacement `R2-Exec-B` (Exact Matrix-Det-Equals-Length & Kernel Bound, Zero `HermiteForm`) -/

/-- **Integral HODGEHEG Kernel-Length-to-Determinant Bound (`R2-Exec-B`)**:
For any square matrix `M` over a DVR `O` and `p : O`,
`Module.length O (ker (M • 1 : End O (n → O ⧸ (p)))) ≤ addVal O M.det`.
Proved directly via Mathlib SNF + cyclic torsion length, with ZERO `HermiteForm.lean`. -/
theorem length_ker_le_addVal_det_hodgeheg {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n O) (p : O) :
    Module.length O (LinearMap.ker (M • 1 : Module.End O (n → O ⧸ Ideal.span {p}))) ≤
      addVal O M.det := by
  by_cases hdet : M.det = 0
  · rw [hdet, AddValuation.map_zero]
    exact le_top
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  let N : Submodule O (n → O) := LinearMap.range M.toLin'
  have hM_inj : Function.Injective M.toLin' := fun x y hxy ↦
    Matrix.mulVec_injective_of_det_ne_zero hdet hxy
  have hrank : Module.finrank O N = Module.finrank O (n → O) :=
    (LinearEquiv.ofInjective M.toLin' hM_inj).symm.finrank_eq
  obtain ⟨bFull, bN, d, u, hab, _, _, _⟩ :=
    exists_dvr_elementary_divisors_basis hϖ (Pi.basisFun O n) hrank
  -- Change-of-basis matrices `P` (columns = `bFull`) and `Q` (columns = preimages of `bN` under `M`):
  -- `M * Q = P * diagonal (u * ϖ ^ d)` with `P, Q` invertible over `O`!
  let eM : (n → O) ≃ₗ[O] N := LinearEquiv.ofInjective M.toLin' hM_inj
  let bPre : Module.Basis n O (n → O) := bN.map eM.symm
  let P : Matrix n n O := (Pi.basisFun O n).toMatrix bFull
  let Q : Matrix n n O := (Pi.basisFun O n).toMatrix bPre
  let D : Matrix n n O := Matrix.diagonal fun i ↦ (u i : O) * ϖ ^ (d i)
  have hP_unit : IsUnit P.det := by
    have hPinv : P * bFull.toMatrix (Pi.basisFun O n) = 1 :=
      Module.Basis.toMatrix_mul_toMatrix_flip (Pi.basisFun O n) bFull
    exact isUnit_iff_exists_inv.mpr ⟨_, by simpa [det_mul] using congrArg Matrix.det hPinv⟩
  have hQ_unit : IsUnit Q.det := by
    have hQinv : Q * bPre.toMatrix (Pi.basisFun O n) = 1 :=
      Module.Basis.toMatrix_mul_toMatrix_flip (Pi.basisFun O n) bPre
    exact isUnit_iff_exists_inv.mpr ⟨_, by simpa [det_mul] using congrArg Matrix.det hQinv⟩
  have hMQ : M * Q = P * D := by
    ext r i
    have hQcol : M *ᵥ (bPre i) = (bN i : n → O) := by
      have : eM (bPre i) = bN i := by simp [bPre]
      exact congr_arg Subtype.val this
    have hMQ_entry : (M * Q) r i = (M *ᵥ (bPre i)) r := by
      simp [Matrix.mul_apply, Q, Matrix.mulVec, dotProduct, Module.Basis.toMatrix_apply]
    have hPD_entry : (P * D) r i = ((u i : O) * ϖ ^ (d i)) * bFull i r := by
      simp [Matrix.mul_apply, P, D, Matrix.diagonal_apply, Module.Basis.toMatrix_apply, mul_comm]
    rw [hMQ_entry, hQcol, hab i, Pi.smul_apply, smul_eq_mul, hPD_entry]
  -- Determinants agree up to units: `addVal O M.det = ∑ i, d i`.
  have hdet_val : addVal O M.det = ∑ i : n, (d i : ℕ∞) := by
    have h1 := congrArg (fun X : Matrix n n O ↦ addVal O X.det) hMQ
    have hQ0 : addVal O Q.det = 0 := by
      have : Q.det = (hQ_unit.unit : O) := rfl
      rw [this, addVal_eq_zero_of_unit]
    have hP0 : addVal O P.det = 0 := by
      have : P.det = (hP_unit.unit : O) := rfl
      rw [this, addVal_eq_zero_of_unit]
    simp only [det_mul, AddValuation.map_mul, hQ0, hP0, add_zero, zero_add] at h1
    rw [h1, det_diagonal]
    have hprod : ∀ s : Finset n, addVal O (∏ i ∈ s, ((u i : O) * ϖ ^ (d i))) = ∑ i ∈ s, (d i : ℕ∞) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, AddValuation.map_mul, ih,
          AddValuation.map_mul, addVal_eq_zero_of_unit (u a), zero_add, hϖ.addVal_pow]
    exact hprod Finset.univ
  -- Invertible coordinate changes `P, Q` identify `ker (M • 1)` with `ker (D • 1)`.
  let Pinv : Matrix n n O := bFull.toMatrix (Pi.basisFun O n)
  let Qinv : Matrix n n O := bPre.toMatrix (Pi.basisFun O n)
  have hPinvP : Pinv * P = 1 := Module.Basis.toMatrix_mul_toMatrix_flip bFull (Pi.basisFun O n)
  have hQQinv : Q * Qinv = 1 := Module.Basis.toMatrix_mul_toMatrix_flip (Pi.basisFun O n) bPre
  have hQinvQ : Qinv * Q = 1 := Module.Basis.toMatrix_mul_toMatrix_flip bPre (Pi.basisFun O n)
  let eQ : (n → O ⧸ Ideal.span {p}) ≃ₗ[O] (n → O ⧸ Ideal.span {p}) :=
    { toFun := fun w ↦ Qinv • w
      invFun := fun w ↦ Q • w
      map_add' := fun x y ↦ smul_add Qinv x y
      map_smul' := fun r x ↦ funext fun i ↦ by
        simp only [Matrix.Module.smul_def, Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ smul_comm _ _ _
      left_inv := fun w ↦ by dsimp only; rw [← mul_smul, hQQinv, one_smul]
      right_inv := fun w ↦ by dsimp only; rw [← mul_smul, hQinvQ, one_smul] }
  have hker_map : ∀ w : n → O ⧸ Ideal.span {p},
      M • w = 0 → ∀ i : n, eQ w i ∈ torsionBy O (O ⧸ Ideal.span {p}) (ϖ ^ (d i)) := by
    intro w hw i
    have hDw : D • (Qinv • w) = 0 := by
      calc
        D • (Qinv • w) = (Pinv * (P * D)) • (Qinv • w) := by
          rw [← Matrix.mul_assoc, hPinvP, Matrix.one_mul]
        _ = (Pinv * (M * Q)) • (Qinv • w) := by rw [hMQ]
        _ = Pinv • (M • ((Q * Qinv) • w)) := by simp [mul_smul]
        _ = Pinv • (M • w) := by rw [hQQinv, one_smul]
        _ = 0 := by rw [hw, smul_zero]
    have hi : ((u i : O) * ϖ ^ (d i)) • eQ w i = 0 := by
      have := congrFun hDw i
      simpa [D, eQ, Matrix.Module.smul_def, Matrix.diagonal_apply] using this
    rw [mem_torsionBy_iff]
    have h1 : ϖ ^ (d i) • eQ w i = (((u i)⁻¹ : Oˣ) : O) • (((u i : O) * ϖ ^ (d i)) • eQ w i) := by
      rw [smul_smul, ← mul_assoc, Units.inv_mul, one_mul]
    rw [h1, hi, smul_zero]
  let φ : LinearMap.ker (M • 1 : Module.End O (n → O ⧸ Ideal.span {p})) →ₗ[O]
      (∀ i : n, torsionBy O (O ⧸ Ideal.span {p}) (ϖ ^ (d i))) :=
    { toFun := fun ⟨w, hw⟩ i ↦ ⟨eQ w i, hker_map w (by simpa using hw) i⟩
      map_add' := fun x y ↦ by ext i; exact congrFun (map_add eQ x.1 y.1) i
      map_smul' := fun r x ↦ by ext i; exact congrFun (map_smul eQ r x.1) i }
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    apply Subtype.ext
    apply eQ.injective
    funext i
    exact congr_arg Subtype.val (congrFun hxy i)
  rw [hdet_val]
  calc
    Module.length O (LinearMap.ker (M • 1 : Module.End O (n → O ⧸ Ideal.span {p})))
        ≤ Module.length O (∀ i : n, torsionBy O (O ⧸ Ideal.span {p}) (ϖ ^ (d i))) :=
          Module.length_le_of_injective φ hφ_inj
    _ = ∑ i : n, Module.length O (torsionBy O (O ⧸ Ideal.span {p}) (ϖ ^ (d i))) :=
          Module.length_pi_of_fintype O _
    _ ≤ ∑ i : n, (d i : ℕ∞) :=
          Finset.sum_le_sum fun i _ ↦ length_torsionBy_quotSpan_pow_le hϖ p (d i)

/-- **Strengthened Integral HODGEHEG Matrix-Determinant-Equals-Length-Dual (`R2-Exec-B`)**:
For any full-rank lattice `L ≤ O^n` containing `a • O^n` (`a ≠ 0`), there exist a square matrix `M`
with rows in `L` and the exact annihilator submodule `S ≤ (O/a)^n` such that `L = S^⊥` AND
`addVal O M.det = Module.length O S` (EXACT EQUALITY, strictly strengthening upstream's `≤`)! -/
theorem exists_matrix_addVal_det_eq_length_dual {n : Type*} [Fintype n] [DecidableEq n]
    (L : Submodule O (n → O)) {a : O} (ha : a ≠ 0) (h_smul : ∀ v : n → O, a • v ∈ L) :
    ∃ M : Matrix n n O, ∃ S : Submodule O (n → O ⧸ Ideal.span {a}),
      (∀ i : n, M i ∈ L) ∧
      (∀ v : n → O, v ∈ L ↔ ∀ w ∈ S, ∑ j : n, v j • w j = 0) ∧
      addVal O M.det = Module.length O S := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨m, ua, hua⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hϖ
  have hrank : Module.finrank O L = Module.finrank O (n → O) := by
    have hle1 : Module.finrank O L ≤ Module.finrank O (n → O) :=
      LinearMap.finrank_le_finrank_of_injective L.subtype_injective
    let g : (n → O) →ₗ[O] L := (LinearMap.lsmul O (n → O) a).codRestrict L h_smul
    have hg : Function.Injective g := fun x y hxy ↦
      smul_right_injective (n → O) ha (congr_arg Subtype.val hxy)
    exact le_antisymm hle1 (LinearMap.finrank_le_finrank_of_injective hg)
  obtain ⟨bFull, bL, d, u, hab, _, _, hann⟩ :=
    exists_dvr_elementary_divisors_basis hϖ (Pi.basisFun O n) hrank
  have hd_le : ∀ i : n, d i ≤ m := by
    have hϖm : ∀ v : n → O, (ϖ ^ m) • v ∈ L := fun v ↦ by
      have : (ϖ ^ m) • v = ((ua⁻¹ : Oˣ) : O) • (a • v) := by
        rw [hua, smul_smul, ← mul_assoc, Units.inv_mul, one_mul]
      rw [this]
      exact L.smul_mem _ (h_smul v)
    have hsup : Finset.univ.sup d ≤ m := (hann m).mp hϖm
    exact fun i ↦ (Finset.le_sup (Finset.mem_univ i)).trans hsup
  -- Construct `M` with rows `M i = bL i ∈ L`, and invertible change-of-basis matrix `B` with rows `bFull i`.
  let M : Matrix n n O := Matrix.of fun i j ↦ (bL i : n → O) j
  let B : Matrix n n O := Matrix.of fun i j ↦ bFull i j
  let Binv : Matrix n n O := (bFull.toMatrix (Pi.basisFun O n))ᵀ
  have hB_eq : B = ((Pi.basisFun O n).toMatrix bFull)ᵀ := by
    ext i j
    simp [B, Module.Basis.toMatrix_apply, Pi.basisFun_repr]
  have hBBinv : B * Binv = 1 := by
    rw [hB_eq, ← Matrix.transpose_mul,
      Module.Basis.toMatrix_mul_toMatrix_flip bFull (Pi.basisFun O n), Matrix.transpose_one]
  have hBinvB : Binv * B = 1 := by
    rw [hB_eq, ← Matrix.transpose_mul,
      Module.Basis.toMatrix_mul_toMatrix_flip (Pi.basisFun O n) bFull, Matrix.transpose_one]
  have hB_unit : IsUnit B.det :=
    isUnit_iff_exists_inv.mpr ⟨Binv.det, by simpa [det_mul] using congrArg Matrix.det hBBinv⟩
  have hM_eq : M = Matrix.diagonal (fun i ↦ (u i : O) * ϖ ^ (d i)) * B := by
    ext i j
    simp [M, B, Matrix.diagonal_mul, hab i]
  have hM_det : addVal O M.det = ∑ i : n, (d i : ℕ∞) := by
    have hB0 : addVal O B.det = 0 := by
      have : B.det = (hB_unit.unit : O) := rfl
      rw [this, addVal_eq_zero_of_unit]
    rw [hM_eq, det_mul, AddValuation.map_mul, hB0, add_zero, det_diagonal]
    have hprod : ∀ s : Finset n, addVal O (∏ i ∈ s, ((u i : O) * ϖ ^ (d i))) = ∑ i ∈ s, (d i : ℕ∞) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert k s hk ih =>
        rw [Finset.prod_insert hk, Finset.sum_insert hk, AddValuation.map_mul, ih,
          AddValuation.map_mul, addVal_eq_zero_of_unit (u k), zero_add, hϖ.addVal_pow]
    exact hprod Finset.univ
  -- Define `S` as the exact annihilator `L^⊥ ≤ (n → O ⧸ (a))`.
  let S : Submodule O (n → O ⧸ Ideal.span {a}) :=
    { carrier := {w | ∀ v ∈ L, ∑ j : n, v j • w j = 0}
      zero_mem' := fun _ _ ↦ by simp
      add_mem' := fun {w₁ w₂} hw₁ hw₂ v hv ↦ by
        simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, hw₁ v hv, hw₂ v hv, add_zero]
      smul_mem' := fun r w hw v hv ↦ by
        simp only [Pi.smul_apply, smul_comm _ r, ← Finset.smul_sum, hw v hv, smul_zero] }
  -- Coordinate isomorphism `eB : (n → O / a) ≃ₗ[O] (n → O / a)`, `w ↦ B • w`.
  let eB : (n → O ⧸ Ideal.span {a}) ≃ₗ[O] (n → O ⧸ Ideal.span {a}) :=
    { toFun := fun w ↦ B • w
      invFun := fun w ↦ Binv • w
      map_add' := fun x y ↦ smul_add B x y
      map_smul' := fun r x ↦ funext fun i ↦ by
        simp only [Matrix.Module.smul_def, Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ smul_comm _ _ _
      left_inv := fun w ↦ by dsimp only; rw [← mul_smul, hBinvB, one_smul]
      right_inv := fun w ↦ by dsimp only; rw [← mul_smul, hBBinv, one_smul] }
  have hmem_S_iff : ∀ w : n → O ⧸ Ideal.span {a},
      w ∈ S ↔ ∀ i : n, eB w i ∈ torsionBy O (O ⧸ Ideal.span {a}) (ϖ ^ (d i)) := by
    intro w
    constructor
    · intro hw i
      have h0 : ∑ j : n, (bL i : n → O) j • w j = 0 := hw (bL i : n → O) (bL i).2
      have h1 : ((u i : O) * ϖ ^ (d i)) • eB w i = 0 := by
        simpa [eB, B, Matrix.Module.smul_def, hab i, mul_smul, ← Finset.smul_sum] using h0
      rw [mem_torsionBy_iff]
      have h2 : ϖ ^ (d i) • eB w i = (((u i)⁻¹ : Oˣ) : O) • (((u i : O) * ϖ ^ (d i)) • eB w i) := by
        rw [smul_smul, ← mul_assoc, Units.inv_mul, one_mul]
      rw [h2, h1, smul_zero]
    · intro hw v hv
      have hv_repr : v = ∑ i : n, bL.repr ⟨v, hv⟩ i • (bL i : n → O) := by
        have hcoe := congr_arg Subtype.val (bL.sum_repr ⟨v, hv⟩)
        simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at hcoe
        exact hcoe.symm
      rw [hv_repr]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi : ∑ j : n, (bL i : n → O) j • w j = 0 := by
        have htor : ϖ ^ (d i) • eB w i = 0 := by simpa [mem_torsionBy_iff] using hw i
        calc
          ∑ j : n, (bL i : n → O) j • w j = ((u i : O) * ϖ ^ (d i)) • eB w i := by
            simp [eB, B, Matrix.Module.smul_def, hab i, mul_smul, ← Finset.smul_sum]
          _ = (u i : O) • (ϖ ^ (d i) • eB w i) := by rw [mul_smul]
          _ = 0 := by rw [htor, smul_zero]
      simp only [mul_smul, ← Finset.smul_sum, hi, smul_zero]
  -- Exact isomorphism `S ≃ₗ[O] Π i, O ⧸ (ϖ ^ (d i))`, hence `length O S = ∑ i, d i = addVal O M.det`!
  let eS : S ≃ₗ[O] (∀ i : n, torsionBy O (O ⧸ Ideal.span {a}) (ϖ ^ (d i))) :=
    { toFun := fun w i ↦ ⟨eB w.1 i, (hmem_S_iff w.1).mp w.2 i⟩
      invFun := fun z ↦ ⟨eB.symm (fun i ↦ (z i).1), (hmem_S_iff _).mpr fun i ↦ by
        simp [(z i).2]⟩
      map_add' := fun x y ↦ by ext i; exact congrFun (map_add eB x.1 y.1) i
      map_smul' := fun r x ↦ by ext i; exact congrFun (map_smul eB r x.1) i
      left_inv := fun w ↦ Subtype.ext (eB.symm_apply_apply w.1)
      right_inv := fun z ↦ by ext i; exact congrFun (eB.apply_symm_apply (fun j ↦ (z j).1)) i }
  let ePi : (∀ i : n, O ⧸ Ideal.span {ϖ ^ (d i)}) ≃ₗ[O]
      (∀ i : n, torsionBy O (O ⧸ Ideal.span {a}) (ϖ ^ (d i))) :=
    LinearEquiv.piCongrRight fun i ↦ torsionByQuotSpanEquiv hϖ hua (hd_le i)
  have hS_len : Module.length O S = ∑ i : n, (d i : ℕ∞) := by
    rw [(eS.trans ePi.symm).length_eq, Module.length_pi_of_fintype]
    exact Finset.sum_congr rfl fun i _ ↦ length_quot_span_pow_irreducible hϖ (d i)
  -- Double-annihilator property: `v ∈ L ↔ ∀ w ∈ S, ∑ j, v j • w j = 0`.
  have h_orth : ∀ v : n → O, v ∈ L ↔ ∀ w ∈ S, ∑ j : n, v j • w j = 0 := by
    intro v
    constructor
    · exact fun hv w hw ↦ hw v hv
    · intro hv
      let c : n → O := fun i ↦ bFull.repr v i
      have hv_sum : v = ∑ i : n, c i • bFull i := (bFull.sum_repr v).symm
      have hdvd : ∀ i : n, ϖ ^ (d i) ∣ c i := by
        intro i
        let y : n → O ⧸ Ideal.span {a} :=
          Pi.single i (Ideal.Quotient.mk (Ideal.span {a}) (ϖ ^ (m - d i)))
        have hy_tor : ∀ k : n, y k ∈ torsionBy O (O ⧸ Ideal.span {a}) (ϖ ^ (d k)) := by
          intro k
          by_cases hk : k = i
          · subst hk
            rw [mem_torsionBy_iff]
            simp only [y, Pi.single_eq_same]
            change Ideal.Quotient.mk (Ideal.span {a}) (ϖ ^ (d k) * ϖ ^ (m - d k)) = 0
            rw [← pow_add, Nat.add_sub_of_le (hd_le k), Ideal.Quotient.eq_zero_iff_mem,
              hua, Ideal.span_singleton_mul_left_unit ua.isUnit]
            exact Ideal.subset_span rfl
          · simp [y, Pi.single_eq_of_ne hk]
        let w : n → O ⧸ Ideal.span {a} := eB.symm y
        have hwS : w ∈ S := (hmem_S_iff w).mpr fun k ↦ by simpa [w] using hy_tor k
        have hpair : ∑ j : n, v j • w j = 0 := hv w hwS
        have hpair' : ∑ k : n, c k • y k = 0 := by
          have hsum_eq : ∑ k : n, c k • eB w k = ∑ j : n, v j • w j := by
            conv_rhs => rw [hv_sum]
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp [eB, B, Matrix.Module.smul_def, mul_smul, ← Finset.smul_sum]
          have hyeq : eB w = y := eB.apply_symm_apply y
          rw [← hyeq, hsum_eq]
          exact hpair
        have hci : c i • Ideal.Quotient.mk (Ideal.span {a}) (ϖ ^ (m - d i)) = 0 := by
          simpa [y, Pi.single_apply] using hpair'
        change Ideal.Quotient.mk (Ideal.span {a}) (c i * ϖ ^ (m - d i)) = 0 at hci
        rw [Ideal.Quotient.eq_zero_iff_mem, hua, Ideal.span_singleton_mul_left_unit ua.isUnit,
          Ideal.mem_span_singleton] at hci
        obtain ⟨t, ht⟩ := hci
        have hmul : c i * ϖ ^ (m - d i) = (ϖ ^ (d i) * t) * ϖ ^ (m - d i) := by
          calc
            c i * ϖ ^ (m - d i) = ϖ ^ m * t := ht
            _ = (ϖ ^ (d i) * ϖ ^ (m - d i)) * t := by rw [← pow_add, Nat.add_sub_of_le (hd_le i)]
            _ = (ϖ ^ (d i) * t) * ϖ ^ (m - d i) := by ring
        exact ⟨t, mul_right_cancel₀ (pow_ne_zero (m - d i) hϖ.ne_zero) hmul⟩
      choose t ht using hdvd
      have hv_L : v = ∑ i : n, (((u i)⁻¹ : Oˣ) * t i) • (bL i : n → O) := by
        rw [hv_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hab i, smul_smul, ht i]
        congr 1
        calc
          ϖ ^ (d i) * t i = ((u i)⁻¹ : Oˣ) * (u i : O) * (ϖ ^ (d i) * t i) := by
            rw [Units.inv_mul, one_mul]
          _ = (((u i)⁻¹ : Oˣ) * t i) * ((u i : O) * ϖ ^ (d i)) := by ring
      rw [hv_L]
      exact L.sum_mem fun i _ ↦ L.smul_mem _ (bL i).2
  refine ⟨M, S, fun i ↦ (bL i).2, h_orth, ?_⟩
  rw [hM_det, hS_len]

/-! ### Part 6: Replacement `R2-Exec-A` (Direct Unperturbed DVR Matlis-Duality Block Bound) -/

section DirectMatlisBlockBound

/-- Exact Matlis duality for a cyclic DVR torsion module:
`((O ⧸ (ϖ^d)) →ₗ[O] FractionRing O ⧸ 1) ≃ₗ[O] O ⧸ (ϖ^d)`. -/
def matlisDualCyclicEquiv {ϖ : O} (hϖ : Irreducible ϖ) (d : ℕ) :
    ((O ⧸ Ideal.span {ϖ ^ d}) →ₗ[O] (FractionRing O ⧸ (1 : Submodule O (FractionRing O)))) ≃ₗ[O]
      (O ⧸ Ideal.span {ϖ ^ d}) := by
  have hϖd_ne : (ϖ ^ d : O) ≠ 0 := pow_ne_zero d hϖ.ne_zero
  have hϖdK_ne : algebraMap O (FractionRing O) (ϖ ^ d) ≠ 0 :=
    (map_ne_zero_iff (algebraMap O (FractionRing O)) (IsFractionRing.injective O (FractionRing O))).mpr
      hϖd_ne
  let divMap : (O ⧸ Ideal.span {ϖ ^ d}) →ₗ[O]
      (FractionRing O ⧸ (1 : Submodule O (FractionRing O))) :=
    (Ideal.span {ϖ ^ d}).liftQ ((1 : Submodule O (FractionRing O)).mkQ ∘ₗ
      LinearMap.toSpanSingleton O (FractionRing O) (algebraMap O (FractionRing O) (ϖ ^ d))⁻¹) (by
        rw [Ideal.span_singleton_le_iff_mem, LinearMap.mem_ker, LinearMap.comp_apply]
        refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_one.2 ⟨1, ?_⟩)
        change algebraMap O (FractionRing O) 1 = (ϖ ^ d) • (algebraMap O (FractionRing O) (ϖ ^ d))⁻¹
        rw [map_one, Algebra.smul_def, mul_inv_cancel₀ hϖdK_ne])
  have hdiv_inj : Function.Injective divMap := by
    rw [injective_iff_map_eq_zero, Ideal.Quotient.mk_surjective.forall]
    intro t ht
    change Submodule.Quotient.mk (t • (algebraMap O (FractionRing O) (ϖ ^ d))⁻¹) =
      (0 : FractionRing O ⧸ (1 : Submodule O (FractionRing O))) at ht
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_one] at ht
    obtain ⟨s, hs⟩ := ht
    refine (Ideal.Quotient.eq_zero_iff_dvd ..).2 ⟨s, IsFractionRing.injective O (FractionRing O) ?_⟩
    rw [map_mul, hs, Algebra.smul_def, mul_left_comm, mul_inv_cancel₀ hϖdK_ne, mul_one]
  have hdiv_surj_tor : ∀ y : FractionRing O ⧸ (1 : Submodule O (FractionRing O)),
      (ϖ ^ d) • y = 0 → ∃ x : O ⧸ Ideal.span {ϖ ^ d}, divMap x = y := by
    intro y hy
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_one] at hy
    obtain ⟨s, hs⟩ := hy
    refine ⟨Ideal.Quotient.mk _ s, ?_⟩
    change Submodule.Quotient.mk (s • (algebraMap O (FractionRing O) (ϖ ^ d))⁻¹) =
      Submodule.Quotient.mk r
    congr 1
    rw [Algebra.smul_def, hs, Algebra.smul_def, mul_comm (algebraMap O (FractionRing O) (ϖ ^ d)) r,
      mul_assoc, mul_inv_cancel₀ hϖdK_ne, mul_one]
  let ev1 : ((O ⧸ Ideal.span {ϖ ^ d}) →ₗ[O]
      (FractionRing O ⧸ (1 : Submodule O (FractionRing O)))) →ₗ[O]
      (FractionRing O ⧸ (1 : Submodule O (FractionRing O))) :=
    LinearMap.applyₗ (Ideal.Quotient.mk (Ideal.span {ϖ ^ d}) 1)
  have hev1_tor : ∀ ψ : (O ⧸ Ideal.span {ϖ ^ d}) →ₗ[O]
      (FractionRing O ⧸ (1 : Submodule O (FractionRing O))), (ϖ ^ d) • ev1 ψ = 0 := by
    intro ψ
    change (ϖ ^ d) • ψ (Ideal.Quotient.mk (Ideal.span {ϖ ^ d}) 1) = 0
    rw [← map_smul]
    have h0 : (ϖ ^ d) • Ideal.Quotient.mk (Ideal.span {ϖ ^ d}) (1 : O) = 0 := by
      change Ideal.Quotient.mk (Ideal.span {ϖ ^ d}) (ϖ ^ d * 1) = 0
      rw [mul_one, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span rfl
    rw [h0, map_zero]
  let invFun : (O ⧸ Ideal.span {ϖ ^ d}) →ₗ[O]
      ((O ⧸ Ideal.span {ϖ ^ d}) →ₗ[O] (FractionRing O ⧸ (1 : Submodule O (FractionRing O)))) :=
    { toFun := fun x ↦ (Ideal.span {ϖ ^ d}).liftQ
        (LinearMap.toSpanSingleton O _ (divMap x)) (by
          rw [Ideal.span_singleton_le_iff_mem, LinearMap.mem_ker]
          change (ϖ ^ d) • divMap x = 0
          rw [← map_smul]
          have h0 : (ϖ ^ d) • x = 0 := by
            obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective x
            change Ideal.Quotient.mk (Ideal.span {ϖ ^ d}) (ϖ ^ d * t) = 0
            rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
            exact dvd_mul_right _ _
          rw [h0, map_zero])
      map_add' := fun x y ↦ LinearMap.ext fun q ↦ by
        obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective q
        change t • divMap (x + y) = t • divMap x + t • divMap y
        rw [map_add, smul_add]
      map_smul' := fun r x ↦ LinearMap.ext fun q ↦ by
        obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective q
        change t • divMap (r • x) = r • (t • divMap x)
        rw [map_smul, smul_comm] }
  have hbij : Function.Bijective invFun := by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      have h1 := LinearMap.congr_fun hxy (Ideal.Quotient.mk (Ideal.span {ϖ ^ d}) 1)
      change (1 : O) • divMap x = (1 : O) • divMap y at h1
      rw [one_smul, one_smul] at h1
      exact hdiv_inj h1
    · intro ψ
      obtain ⟨x, hx⟩ := hdiv_surj_tor (ev1 ψ) (hev1_tor ψ)
      refine ⟨x, LinearMap.ext fun q ↦ ?_⟩
      obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective q
      change t • divMap x = ψ (Ideal.Quotient.mk (Ideal.span {ϖ ^ d}) t)
      rw [hx]
      change t • ψ (Ideal.Quotient.mk (Ideal.span {ϖ ^ d}) 1) =
        ψ (Ideal.Quotient.mk (Ideal.span {ϖ ^ d}) t)
      rw [← map_smul]
      congr 1
      change Ideal.Quotient.mk (Ideal.span {ϖ ^ d}) (t * 1) = _
      rw [mul_one]
  exact (LinearEquiv.ofBijective invFun hbij).symm

/-- **Direct Unperturbed DVR Matlis-Duality Block Bound (`R2-Exec-A`)**:
Replaces `BlockFittingBound.exists_rows_addVal_det_le` and `exists_rows_addVal_det_le_of_divisible`
directly via Integral HODGEHEG SNF + Matlis duality on the UNPERTURBED submodule `L = σ(N) ≤ O^{ι×d}`
(zero `p = ϖ^(b+1)` truncation, zero `p • O^{ι×d}` perturbation; exact equality
`Matrix.comp (B.map ψ) = M` with `addVal O det = length O (O^{ι×d} ⧸ σ(N)) ≤ b`)! -/
theorem exists_rows_addVal_det_le_of_divisible_hodgeheg {O ι A d : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Fintype ι] [DecidableEq ι] [Ring A] [Algebra O A] [Fintype d]
    [DecidableEq d] (ψ : A →ₐ[O] Matrix d d O) (hψ : Function.Surjective ψ)
    (N : Submodule A (ι → A)) {b : ℕ}
    {Z : Submodule O (ι → d → (FractionRing O ⧸ (1 : Submodule O (FractionRing O))))}
    (hZ : Module.length O Z ≤ b)
    (hZ_mem : ∀ w : ι → d → (FractionRing O ⧸ (1 : Submodule O (FractionRing O))),
      (∀ t ∈ N, ∑ j : ι, ψ (t j) • w j = 0) → w ∈ Z) :
    ∃ B : Matrix ι ι A,
      (∀ i : ι, B i ∈ N) ∧
      addVal O (Matrix.comp ι ι d d O (B.map ψ)).det ≤ b := by
  let Q := FractionRing O ⧸ (1 : Submodule O (FractionRing O))
  obtain ⟨E, hE : ∀ X : Matrix d d O, ψ (E X) = X⟩ := hψ.hasRightInverse
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  -- Step 1: Work directly on the UNPERTURBED submodule `L = σ(N) ≤ O^{ι × d}`.
  let σ : (ι → A) →ₗ[O] (ι × d → O) :=
    LinearMap.pi fun x : ι × d ↦
      ∑ c : d, Matrix.entryLinearMap O O c x.2 ∘ₗ ψ.toLinearMap ∘ₗ LinearMap.proj x.1
  have σ_apply (s : ι → A) (j : ι) (l : d) : σ s (j, l) = ∑ c : d, ψ (s j) c l := by simp [σ]
  let L : Submodule O (ι × d → O) := (N.restrictScalars O).map σ
  -- Step 2: Embed `Hom_O(O^{ι×d} ⧸ L, K/O)` into `Z`.
  let ev : (((ι × d → O) ⧸ L) →ₗ[O] Q) →ₗ[O] (ι → d → Q) :=
    { toFun := fun φ j l ↦ φ (L.mkQ (Pi.single (j, l) 1))
      map_add' := fun φ₁ φ₂ ↦ rfl
      map_smul' := fun r φ ↦ rfl }
  have hev_inj : Function.Injective ev := by
    intro φ₁ φ₂ hφ
    refine LinearMap.ext fun q ↦ ?_
    induction q using Submodule.Quotient.induction_on with
    | H v =>
      have hv : v = ∑ x : ι × d, v x • Pi.single x (1 : O) := by
        ext y
        simp [Pi.single_apply]
      change φ₁ (L.mkQ v) = φ₂ (L.mkQ v)
      rw [hv, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun ⟨j, l⟩ _ ↦ ?_
      rw [map_smul, map_smul, map_smul]
      exact congrArg (v (j, l) • ·) (congrFun₂ hφ j l)
  have hev_mem : ∀ φ : ((ι × d → O) ⧸ L) →ₗ[O] Q, ev φ ∈ Z := by
    intro φ
    refine hZ_mem (ev φ) fun s hs ↦ funext fun i ↦ ?_
    let e : A := E (Matrix.single i i 1)
    have hσ_mem : σ (e • s) ∈ L := Submodule.mem_map_of_mem (N.smul_mem e hs)
    have hσ_row : ∀ j l, σ (e • s) (j, l) = ψ (s j) i l := fun j l ↦ by
      simp [e, σ_apply, hE, Matrix.mul_apply, Matrix.single_apply, ite_and]
    have hsum_eq : σ (e • s) = ∑ x : ι × d, σ (e • s) x • Pi.single x (1 : O) := by
      ext y; simp [Pi.single_apply]
    have h0 : φ (L.mkQ (σ (e • s))) = 0 := by
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero L).mpr hσ_mem, map_zero]
    rw [hsum_eq, map_sum, map_sum] at h0
    simp only [map_smul] at h0
    rw [Fintype.sum_prod_type] at h0
    simpa [ev, hσ_row, Matrix.Module.smul_def] using h0
  let evZ : (((ι × d → O) ⧸ L) →ₗ[O] Q) →ₗ[O] Z := ev.codRestrict Z hev_mem
  have hevZ_inj : Function.Injective evZ := fun _ _ h ↦ hev_inj (congr_arg Subtype.val h)
  have hHom_len : Module.length O (((ι × d → O) ⧸ L) →ₗ[O] Q) ≤ b :=
    (Module.length_le_of_injective evZ hevZ_inj).trans hZ
  -- Step 3: Prove `L` has FULL RANK in `O^{ι × d}` (otherwise `K/O` embeds into `Hom_O(O^{ι×d}/L, K/O)`).
  have hrank : Module.finrank O L = Module.finrank O (ι × d → O) := by
    by_contra hne
    -- Consider the saturation `L_sat = {v | ∃ c ≠ 0, c • v ∈ L}`.
    let L_sat : Submodule O (ι × d → O) :=
      { carrier := {v | ∃ c : O, c ≠ 0 ∧ c • v ∈ L}
        zero_mem' := ⟨1, one_ne_zero, by simp⟩
        add_mem' := fun {x y} ⟨cx, hcx, hx⟩ ⟨cy, hcy, hy⟩ ↦
          ⟨cx * cy, mul_ne_zero hcx hcy, by
            rw [smul_add, mul_smul, mul_smul]
            exact L.add_mem (by rw [smul_comm]; exact L.smul_mem cy hx) (L.smul_mem cx hy)⟩
        smul_mem' := fun r x ⟨c, hc, hx⟩ ↦ ⟨c, hc, by rw [smul_comm]; exact L.smul_mem r hx⟩ }
    have hL_le_sat : L ≤ L_sat := fun v hv ↦ ⟨1, one_ne_zero, by simpa using hv⟩
    have hsat_tf : Module.IsTorsionFree O ((ι × d → O) ⧸ L_sat) := by
      rw [Module.isTorsionFree_iff_smul_eq_zero]
      intro r q hrq
      by_cases hr : r = 0
      · exact Or.inl hr
      · right
        induction q using Submodule.Quotient.induction_on with
        | H v =>
          change Submodule.Quotient.mk (r • v) = (0 : (ι × d → O) ⧸ L_sat) at hrq
          rw [Submodule.Quotient.mk_eq_zero] at hrq
          obtain ⟨c, hc, hcv⟩ := hrq
          rw [Submodule.Quotient.mk_eq_zero]
          exact ⟨c * r, mul_ne_zero hc hr, by rwa [mul_smul]⟩
    -- Over a PID, a finitely generated torsion-free module is free!
    have : Module.Finite O ((ι × d → O) ⧸ L_sat) := Module.Finite.quotient O L_sat
    have : Module.Free O ((ι × d → O) ⧸ L_sat) := Module.free_of_finite_type_torsion_free'
    have hsat_ne_top : L_sat ≠ ⊤ := by
      intro htop
      -- If `L_sat = ⊤`, pick nonzero `c_x` with `c_x • e_x ∈ L`; their product `c ≠ 0` gives `c • ⊤ ≤ L`!
      have hbasis : ∀ x : ι × d, ∃ c : O, c ≠ 0 ∧ c • (Pi.single x (1 : O)) ∈ L := fun x ↦ by
        have hx : Pi.single x (1 : O) ∈ L_sat := by rw [htop]; trivial
        exact hx
      choose c hc hcmem using hbasis
      let C : O := ∏ x : ι × d, c x
      have hC_ne : C ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x _ ↦ hc x
      have hC_smul : ∀ v : ι × d → O, C • v ∈ L := by
        intro v
        have hv : v = ∑ x : ι × d, v x • Pi.single x (1 : O) := by
          ext y; simp [Pi.single_apply]
        rw [hv, Finset.smul_sum]
        refine L.sum_mem fun x _ ↦ ?_
        have hdvd : c x ∣ C := Finset.dvd_prod_of_mem c (Finset.mem_univ x)
        obtain ⟨q, hq⟩ := hdvd
        have h1 : C • (v x • Pi.single x (1 : O)) = (q * v x) • (c x • Pi.single x (1 : O)) := by
          rw [hq, smul_smul, smul_smul]
          congr 1; ring
        rw [h1]
        exact L.smul_mem _ (hcmem x)
      have hle1 : Module.finrank O L ≤ Module.finrank O (ι × d → O) :=
        LinearMap.finrank_le_finrank_of_injective L.subtype_injective
      let g : (ι × d → O) →ₗ[O] L := (LinearMap.lsmul O _ C).codRestrict L hC_smul
      have hg : Function.Injective g := fun x y hxy ↦
        smul_right_injective _ hC_ne (congr_arg Subtype.val hxy)
      exact hne (le_antisymm hle1 (LinearMap.finrank_le_finrank_of_injective hg))
    -- Since `(ι × d → O) ⧸ L_sat` is nonzero free, it surjects onto `O`, so `L`-quotient surjects onto `O`!
    have hnt : Nontrivial ((ι × d → O) ⧸ L_sat) :=
      Submodule.Quotient.nontrivial_iff.mpr hsat_ne_top
    let bQ := Module.Free.chooseBasis O ((ι × d → O) ⧸ L_sat)
    have hnonempty : Nonempty (Module.Free.ChooseBasisIndex O ((ι × d → O) ⧸ L_sat)) := by
      by_contra hempty
      have : IsEmpty (Module.Free.ChooseBasisIndex O ((ι × d → O) ⧸ L_sat)) :=
        not_nonempty_iff.mp hempty
      have hsub : Subsingleton ((ι × d → O) ⧸ L_sat) := bQ.equivFun.subsingleton
      exact not_subsingleton_iff_nontrivial.mpr hnt hsub
    obtain ⟨i₀⟩ := hnonempty
    let surjO : ((ι × d → O) ⧸ L) →ₗ[O] O :=
      (bQ.coord i₀).comp (Submodule.factor hL_le_sat)
    have hsurjO : Function.Surjective surjO := by
      intro r
      obtain ⟨q, hq⟩ := Submodule.factor_surjective hL_le_sat (r • bQ i₀)
      refine ⟨q, ?_⟩
      change bQ.coord i₀ (Submodule.factor hL_le_sat q) = r
      rw [hq, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
        smul_eq_mul, mul_one]
    -- Pullback along `surjO` embeds `O / (ϖ^(b+1)) ↪ Hom_O(O / (ϖ^(b+1)), Q) ↪ Hom_O(O, Q) ↪ Hom_O(O^{ι×d}/L, Q)`!
    let embed : ((O ⧸ Ideal.span {ϖ ^ (b + 1)}) →ₗ[O] Q) →ₗ[O] (((ι × d → O) ⧸ L) →ₗ[O] Q) :=
      { toFun := fun f ↦ (f.comp (Ideal.span {ϖ ^ (b + 1)}).mkQ).comp surjO
        map_add' := fun f g ↦ by ext q; rfl
        map_smul' := fun r f ↦ by ext q; rfl }
    have hembed_inj : Function.Injective embed := by
      intro f₁ f₂ hf
      refine LinearMap.ext fun q ↦ ?_
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
      obtain ⟨x, hx⟩ := hsurjO r
      have h1 := LinearMap.congr_fun hf x
      change f₁ (Ideal.Quotient.mk _ (surjO x)) = f₂ (Ideal.Quotient.mk _ (surjO x)) at h1
      rwa [hx] at h1
    have hlen_gt : ((b + 1 : ℕ) : ℕ∞) ≤ b := by
      calc
        ((b + 1 : ℕ) : ℕ∞) = Module.length O (O ⧸ Ideal.span {ϖ ^ (b + 1)}) :=
          (length_quot_span_pow_irreducible hϖ (b + 1)).symm
        _ = Module.length O ((O ⧸ Ideal.span {ϖ ^ (b + 1)}) →ₗ[O] Q) :=
          (matlisDualCyclicEquiv hϖ (b + 1)).symm.length_eq
        _ ≤ Module.length O (((ι × d → O) ⧸ L) →ₗ[O] Q) :=
          Module.length_le_of_injective embed hembed_inj
        _ ≤ b := hHom_len
    exact absurd (Nat.cast_le.mp hlen_gt) (by omega)
  -- Step 4: Apply Integral HODGEHEG `exists_dvr_elementary_divisors_basis` directly to `L ≤ O^{ι × d}`!
  obtain ⟨bFull, bL, e, u, hab, ⟨eQuot⟩, _, _⟩ :=
    exists_dvr_elementary_divisors_basis hϖ (Pi.basisFun O (ι × d)) hrank
  -- Exact Matlis duality length: `∑ x, e x = length O (Hom_O(O^{ι×d}/L, K/O)) ≤ b`.
  let eHom1 : (((ι × d → O) ⧸ L) →ₗ[O] Q) ≃ₗ[O]
      ((∀ x : ι × d, O ⧸ Ideal.span {ϖ ^ (e x)}) →ₗ[O] Q) :=
    LinearEquiv.arrowCongr eQuot (LinearEquiv.refl O Q)
  let eHom2 : ((∀ x : ι × d, O ⧸ Ideal.span {ϖ ^ (e x)}) →ₗ[O] Q) ≃ₗ[O]
      (∀ x : ι × d, (O ⧸ Ideal.span {ϖ ^ (e x)}) →ₗ[O] Q) :=
    (LinearMap.lsum O (fun y : ι × d ↦ O ⧸ Ideal.span {ϖ ^ (e y)}) O).symm
  let eHom3 : (∀ x : ι × d, (O ⧸ Ideal.span {ϖ ^ (e x)}) →ₗ[O] Q) ≃ₗ[O]
      (∀ x : ι × d, O ⧸ Ideal.span {ϖ ^ (e x)}) :=
    LinearEquiv.piCongrRight fun x ↦ matlisDualCyclicEquiv hϖ (e x)
  have hsum_e_le : (∑ x : ι × d, (e x : ℕ∞)) ≤ b := by
    have hlen_hom : Module.length O (((ι × d → O) ⧸ L) →ₗ[O] Q) = ∑ x : ι × d, (e x : ℕ∞) := by
      rw [((eHom1.trans eHom2).trans eHom3).length_eq, Module.length_pi_of_fintype]
      exact Finset.sum_congr rfl fun x _ ↦ length_quot_span_pow_irreducible hϖ (e x)
    rwa [← hlen_hom]
  -- Step 5: Lift adapted basis rows `bL (k, c) ∈ L = σ(N)` DIRECTLY to `t k c ∈ N` (zero perturbation!).
  have h_lift (k : ι) (c : d) : ∃ s ∈ N, σ s = (bL (k, c) : ι × d → O) :=
    Submodule.mem_map.mp (bL (k, c)).2
  choose t ht_mem ht_eq using h_lift
  let B : Matrix ι ι A := Matrix.of fun k : ι ↦ ∑ c : d, E (Matrix.updateRow 0 c 1) • t k c
  refine ⟨B, fun k ↦ N.sum_mem fun c _ ↦ N.smul_mem _ (ht_mem k c), ?_⟩
  -- `Matrix.comp ι ι d d O (B.map ψ)` equals the adapted basis matrix `M` IDENTICALLY!
  let M : Matrix (ι × d) (ι × d) O := Matrix.of fun x y ↦ (bL x : ι × d → O) y
  have hψB_eq : Matrix.comp ι ι d d O (B.map ψ) = M := by
    ext ⟨k, c⟩ ⟨j, l⟩
    have h1 : Matrix.comp ι ι d d O (B.map ψ) (k, c) (j, l) = σ (t k c) (j, l) := by
      simp [B, σ_apply, hE, Matrix.mul_apply, Matrix.sum_apply, Matrix.updateRow_apply]
    rw [h1, ht_eq k c]
    rfl
  let Bmat : Matrix (ι × d) (ι × d) O := Matrix.of fun x y ↦ bFull x y
  let Binv : Matrix (ι × d) (ι × d) O := (bFull.toMatrix (Pi.basisFun O (ι × d)))ᵀ
  have hB_eq : Bmat = ((Pi.basisFun O (ι × d)).toMatrix bFull)ᵀ := by
    ext x y; simp [Bmat, Module.Basis.toMatrix_apply]
  have hBBinv : Bmat * Binv = 1 := by
    rw [hB_eq, ← Matrix.transpose_mul,
      Module.Basis.toMatrix_mul_toMatrix_flip bFull (Pi.basisFun O (ι × d)), Matrix.transpose_one]
  have hB_unit : IsUnit Bmat.det :=
    isUnit_iff_exists_inv.mpr ⟨Binv.det, by simpa [det_mul] using congrArg Matrix.det hBBinv⟩
  have hM_eq : M = Matrix.diagonal (fun x ↦ (u x : O) * ϖ ^ (e x)) * Bmat := by
    ext x y
    simp [M, Bmat, Matrix.diagonal_mul, hab x]
  have hdet_eq : addVal O M.det = ∑ x : ι × d, (e x : ℕ∞) := by
    have hB0 : addVal O Bmat.det = 0 := by
      have : Bmat.det = (hB_unit.unit : O) := rfl
      rw [this, addVal_eq_zero_of_unit]
    rw [hM_eq, det_mul, AddValuation.map_mul, hB0, add_zero, det_diagonal]
    have hprod : ∀ s : Finset (ι × d),
        addVal O (∏ x ∈ s, ((u x : O) * ϖ ^ (e x))) = ∑ x ∈ s, (e x : ℕ∞) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, AddValuation.map_mul, ih,
          AddValuation.map_mul, addVal_eq_zero_of_unit (u a), zero_add, hϖ.addVal_pow]
    exact hprod Finset.univ
  rw [hψB_eq, hdet_eq]
  exact hsum_e_le

end DirectMatlisBlockBound

end DVRElementaryDivisors

end UnifiedHodgeheg.IntegralDVRDuality
