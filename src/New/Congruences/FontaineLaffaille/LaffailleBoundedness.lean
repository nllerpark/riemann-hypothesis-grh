/-
Copyright (c) 2026 Park Junhu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Park Junhu
-/
import New.Congruences.FontaineLaffaille.LaffailleExistence
import Mathlib.Topology.Algebra.Valued.ValuedField
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# General-Rank Laffaille Boundedness & Strongly Divisible Lattice Existence

This module proves Laffaille (1980), Theorem 3.2 in arbitrary finite rank `d`, without a
bounded-orbit assumption:

1. **Lattice Index `latticeIdx` & Exact Properties**:
   - Well-defined `p`-adic index valuation `idx(L₁, L₂) ∈ ℕ` for full lattices `L₁ ≤ L₂ ⊂ D`.
   - Zero-iff-equal, transitivity, equal-determinant invariance under `ℒ` (when `t_N = t_H`),
     and the Diamond Identity `idx(L₁ ⊓ L₂, L₁) = idx(L₂, L₁ ⊔ L₂)` via splitting of
     `0 → L₁ ⊓ L₂ → L₁ ⊕ L₂ → L₁ ⊔ L₂ → 0` and block-matrix determinant `= 1`.

2. **Defect Minimization & Proper `ℒ`-Stable Submodule**:
   - Minimizing `δ(M) = idx(M, M ⊔ ℒ(M))` over all full lattices `M ⊂ D`: either `δ(M₀) = 0`
     (giving a strongly divisible lattice immediately), or `L = ⨆ k, ℒ(M_k)` satisfies
     `ℒ(M₀) ≤ L`, `L ≠ ⊤`, and `ℒ(L) ≤ L`.

3. **Divisible Part & Compactness Criterion**:
   - `divisiblePart L = { x ∈ D | ∀ n, p^{-n} x ∈ L }` is a `φ`-stable `ℚ_[p]`-subspace contained
     in `L`, and by compactness of `ℤ_[p]^d`, `divisiblePart L = ⊥` implies `L` is bounded (hence
     a full lattice).

4. **Quotient Filtered `φ`-Modules & Strict Short Exact Additivity**:
   - `FilteredPhiModule.quotient W hW`, `strictShortExact_restrict_quotient`, additivity of
     `t_N` and `t_H`, and `t_H ≤ t_N` whenever `ℒ(M) ≤ M`.

5. **Main Theorem (`FilteredPhiModule.exists_stronglyDivisible_of_isWeaklyAdmissible`)**:
   - Strong induction on `dim_{ℚ_p} D`: every finite-dimensional weakly admissible
     `FilteredPhiModule p` admits a strongly divisible full lattice, and every full lattice has
     a bounded Laffaille chain.

6. **Direct Bridge to `D_cris(ρ)`**:
   - `Dcris.exists_isStronglyDivisible_of_isWeaklyAdmissible` and
     `Dcris.modPow_gr_projective_of_isWeaklyAdmissible`.

7. **Unramified Generalization (`SemilinearFilteredPhiModule` over `K₀ / ℚ_[p]`)**:
   - Strongly divisible `O_{K_0}`-lattice existence for `σ`-semilinear Frobenius (`f ≥ 1`).

8. **Rank-3 Irreducible Examples**:
   - Rank-3 irreducible crystalline modules (`φ³ = p` and `φ³ = p²`) for all odd primes `p ≥ 3`.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 80000

namespace New.Congruences.FontaineLaffaille

open New New.Period Submodule Nat

namespace FilteredPhiModule

variable {p : ℕ} [hp : ThePrime p] (D : FilteredPhiModule p)

/-! ============================================================================================
## Section 1: Lattice Index `latticeIdx` & Exact Properties
============================================================================================ -/

/-- Every finite-dimensional filtered `φ`-module `D` admits a full `ℤ_[p]`-lattice. -/
lemma exists_fullLattice [FiniteDimensional ℚ_[p] D.Carrier] :
    ∃ M : Submodule ℤ_[p] D.Carrier, D.IsFullLattice M := by
  classical
  let b := Module.finBasis ℚ_[p] D.Carrier
  let M : Submodule ℤ_[p] D.Carrier := Submodule.span ℤ_[p] (Set.range b)
  refine ⟨M, ?_, ?_⟩
  · exact Submodule.fg_span (Set.finite_range b)
  · rw [eq_top_iff]
    intro x _
    rw [← b.sum_repr x]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span (Submodule.subset_span ⟨j, rfl⟩)

/-- Every full lattice `M ⊂ D` has a `ℤ_[p]`-basis indexed by `Fin (finrank ℚ_[p] D.Carrier)`. -/
lemma IsFullLattice.exists_basis {D : FilteredPhiModule p} [FiniteDimensional ℚ_[p] D.Carrier]
    {M : Submodule ℤ_[p] D.Carrier} (hM : D.IsFullLattice M) :
    Nonempty (Module.Basis (Fin (Module.finrank ℚ_[p] D.Carrier)) ℤ_[p] M) := by
  obtain ⟨B⟩ := D.exists_adaptedBasis hM.1
  have hrank : B.rank = Module.finrank ℚ_[p] D.Carrier := by
    have h1 := Module.finrank_eq_card_basis (B.toQpBasis hM)
    rw [Fintype.card_fin] at h1
    exact h1.symm
  exact ⟨B.basis.reindex (finCongr hrank)⟩

/-- Any `ℤ_[p]`-basis of a full lattice `M ⊂ D` gives a `ℚ_[p]`-basis of `D`. -/
def basisToQp {ι : Type*} [Fintype ι] {M : Submodule ℤ_[p] D.Carrier} (hM : D.IsFullLattice M)
    (b : Module.Basis ι ℤ_[p] M) : Module.Basis ι ℚ_[p] D.Carrier :=
  Module.Basis.mk
    (by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      obtain ⟨N, z, hNz⟩ := exists_pow_p_mul_mem_zp_fin (p := p) c
      have hN_ne : (p : ℚ_[p]) ^ N ≠ 0 := pow_ne_zero N (Nat.cast_ne_zero.mpr hp.out.ne_zero)
      have hz_sum : ∑ j : ι, z j • b j = 0 := by
        apply Subtype.ext
        have h1 : (p : ℚ_[p]) ^ N • (∑ j : ι, c j • (b j : D.Carrier)) = 0 := by
          rw [hc, smul_zero]
        rw [Finset.smul_sum] at h1
        have h2 : ∑ j : ι, (p : ℚ_[p]) ^ N • (c j • (b j : D.Carrier)) =
            ∑ j : ι, z j • (b j : D.Carrier) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [smul_smul, hNz j, algebraMap_smul]
        rw [h2] at h1
        simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, ZeroMemClass.coe_zero] using h1
      have hz0 := Fintype.linearIndependent_iff.mp b.linearIndependent z hz_sum
      intro j
      have hmul : (p : ℚ_[p]) ^ N * c j = 0 := by rw [hNz j, hz0 j, map_zero]
      exact (mul_eq_zero.mp hmul).resolve_left hN_ne)
    (by
      rw [← hM.2, Submodule.span_le]
      intro x hx
      have hx_eq : (⟨x, hx⟩ : M) = ∑ j, b.repr ⟨x, hx⟩ j • b j := (b.sum_repr ⟨x, hx⟩).symm
      have hcoe : x = ∑ j, (b.repr ⟨x, hx⟩ j) • (b j : D.Carrier) := by
        have := congrArg Subtype.val hx_eq
        simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using this
      rw [hcoe]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [← algebraMap_smul ℚ_[p]]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))

@[simp]
lemma basisToQp_apply {ι : Type*} [Fintype ι] {M : Submodule ℤ_[p] D.Carrier}
    (hM : D.IsFullLattice M) (b : Module.Basis ι ℤ_[p] M) (j : ι) :
    D.basisToQp hM b j = (b j : D.Carrier) := by
  simp [basisToQp]

/-- Clearing denominators for a finitely generated `ℤ_[p]`-submodule into a full lattice. -/
lemma exists_pow_p_scale_le {M L : Submodule ℤ_[p] D.Carrier}
    (hM : M.FG) (hL : D.IsFullLattice L) :
    ∃ N : ℕ, D.scaleLattice ((p : ℚ_[p]) ^ N) M ≤ L := by
  classical
  obtain ⟨B⟩ := D.exists_adaptedBasis hL.1
  let bQ := B.toQpBasis hL
  rcases hM with ⟨s, hs⟩
  have h1 : ∀ x : s, ∃ n : ℕ, (p : ℚ_[p]) ^ n • x.1 ∈ L := by
    intro x
    obtain ⟨N, z, hNz⟩ := exists_pow_p_mul_mem_zp_fin (p := p) (bQ.repr x.1)
    refine ⟨N, ?_⟩
    have hx_eq : x.1 = ∑ j, bQ.repr x.1 j • (B.basis j : D.Carrier) := by
      simpa only [bQ, AdaptedBasis.toQpBasis_apply] using (bQ.sum_repr x.1).symm
    rw [hx_eq, Finset.smul_sum]
    refine Submodule.sum_mem L fun j _ => ?_
    rw [smul_smul, hNz j, algebraMap_smul]
    exact L.smul_mem (z j) (B.basis j).2
  choose n hn using h1
  let N : ℕ := Finset.univ.sup n
  refine ⟨N, ?_⟩
  rintro x hx
  rcases (D.mem_scaleLattice).mp hx with ⟨m, hm, rfl⟩
  rw [← hs] at hm
  refine Submodule.span_induction (p := fun y _ => (p : ℚ_[p]) ^ N • y ∈ L)
    ?_ (by rw [smul_zero]; exact L.zero_mem)
    (fun _ _ _ _ h₁ h₂ => by rw [smul_add]; exact L.add_mem h₁ h₂)
    (fun a _ _ hy => by
      rw [← algebraMap_smul ℚ_[p] a, smul_comm, algebraMap_smul]
      exact L.smul_mem a hy) hm
  intro y hy
  have hys : y ∈ s := hy
  let y' : s := ⟨y, hys⟩
  have hle : n y' ≤ N := Finset.le_sup (f := n) (Finset.mem_univ y')
  have hpow : (p : ℚ_[p]) ^ N =
      algebraMap ℤ_[p] ℚ_[p] ((p : ℤ_[p]) ^ (N - n y')) * (p : ℚ_[p]) ^ (n y') := by
    rw [map_pow, map_natCast, ← pow_add, Nat.sub_add_cancel hle]
  rw [hpow, mul_smul, algebraMap_smul]
  exact L.smul_mem _ (hn y')

/-- The supremum of two full lattices is a full lattice. -/
lemma IsFullLattice.sup {D : FilteredPhiModule p} {L₁ L₂ : Submodule ℤ_[p] D.Carrier}
    (h₁ : D.IsFullLattice L₁) (h₂ : D.IsFullLattice L₂) :
    D.IsFullLattice (L₁ ⊔ L₂) := by
  refine ⟨Submodule.FG.sup h₁.1 h₂.1, ?_⟩
  rw [eq_top_iff, ← h₁.2]
  exact Submodule.span_mono (fun x hx => Submodule.mem_sup_left hx)

/-- The infimum of two full lattices is a full lattice. -/
lemma IsFullLattice.inf {D : FilteredPhiModule p} {L₁ L₂ : Submodule ℤ_[p] D.Carrier}
    (h₁ : D.IsFullLattice L₁) (h₂ : D.IsFullLattice L₂) :
    D.IsFullLattice (L₁ ⊓ L₂) := by
  refine ⟨?_, ?_⟩
  · have hNoeth : IsNoetherian ℤ_[p] L₁ := isNoetherian_of_fg_of_noetherian L₁ h₁.1
    have hsub : ((L₁ ⊓ L₂).comap L₁.subtype).FG := IsNoetherian.noetherian _
    have hmap : Submodule.map L₁.subtype ((L₁ ⊓ L₂).comap L₁.subtype) = L₁ ⊓ L₂ := by
      rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr inf_le_left]
    rw [← hmap]
    exact hsub.map _
  · obtain ⟨N, hN⟩ := D.exists_pow_p_scale_le h₁.1 h₂
    have hN_ne : (p : ℚ_[p]) ^ N ≠ 0 := pow_ne_zero N (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    have hscale_le : D.scaleLattice ((p : ℚ_[p]) ^ N) L₁ ≤ L₁ ⊓ L₂ := by
      refine le_inf ?_ hN
      rintro x hx
      rcases (D.mem_scaleLattice).mp hx with ⟨m, hm, rfl⟩
      have hpow : (p : ℚ_[p]) ^ N = algebraMap ℤ_[p] ℚ_[p] ((p : ℤ_[p]) ^ N) := by
        rw [map_pow, map_natCast]
      rw [hpow, algebraMap_smul]
      exact L₁.smul_mem _ hm
    rw [eq_top_iff, ← (IsFullLattice.scale D h₁ hN_ne).2]
    exact Submodule.span_mono (fun x hx => hscale_le hx)

/-- If `det φ ≠ 0`, then `ℒ(M)` is a full lattice whenever `M` is a full lattice. -/
lemma IsFullLattice.laffailleOp {D : FilteredPhiModule p} [FiniteDimensional ℚ_[p] D.Carrier]
    {M : Submodule ℤ_[p] D.Carrier} (hM : D.IsFullLattice M)
    (hdet : LinearMap.det D.frob ≠ 0) :
    D.IsFullLattice (D.laffailleOp M) := by
  refine ⟨D.laffailleOp_fg hM.1, ?_⟩
  obtain ⟨B⟩ := D.exists_adaptedBasis hM.1
  let bQ := B.toQpBasis hM
  -- `D.frob` is bijective since `det D.frob ≠ 0`.
  have hbij : Function.Bijective D.frob := by
    have hinj : Function.Injective D.frob := by
      rw [← LinearMap.ker_eq_bot]
      by_contra hne
      obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      have hdet0 : LinearMap.det D.frob = 0 := by
        rw [LinearMap.det_eq_zero_iff_ker_ne_bot]
        exact hne
      exact hdet hdet0
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  rw [eq_top_iff]
  intro y _
  obtain ⟨x, rfl⟩ := hbij.2 y
  rw [← bQ.sum_repr x, map_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [map_smul, AdaptedBasis.toQpBasis_apply]
  have hpw_ne : (p : ℚ_[p]) ^ (B.weight j) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have heq : bQ.repr x j • D.frob (B.basis j : D.Carrier) =
      (bQ.repr x j * (p : ℚ_[p]) ^ (B.weight j)) •
        (((p : ℚ_[p]) ^ (B.weight j))⁻¹ • D.frob (B.basis j : D.Carrier)) := by
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ hpw_ne, mul_one]
  rw [heq]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  rw [B.laffailleOp_eq_span]
  exact Submodule.subset_span ⟨j, rfl⟩

/-- Helper: valuation of a unit in `ℤ_[p]` is `0`. -/
lemma padic_val_unit_eq_zero {u : ℤ_[p]} (hu : IsUnit u) :
    Padic.valuation (algebraMap ℤ_[p] ℚ_[p] u) = 0 := by
  have hu_ne : (algebraMap ℤ_[p] ℚ_[p] u) ≠ 0 := by
    intro h0
    exact hu.ne_zero (FaithfulSMul.algebraMap_injective ℤ_[p] ℚ_[p] (h0.trans (map_zero _).symm))
  have hnorm : ‖algebraMap ℤ_[p] ℚ_[p] u‖ = 1 := PadicInt.isUnit_iff.mp hu
  rw [Padic.norm_eq_zpow_neg_valuation hu_ne] at hnorm
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : ((p : ℝ) ^ (-Padic.valuation (algebraMap ℤ_[p] ℚ_[p] u))) > 1 :=
      one_lt_zpow₀ hp1 (by omega)
    linarith
  · have : ((p : ℝ) ^ (-Padic.valuation (algebraMap ℤ_[p] ℚ_[p] u))) < 1 :=
      zpow_lt_one_of_neg₀ hp1 (by omega)
    linarith

/-- Helper: valuation of any element of `ℤ_[p]` is nonnegative. -/
lemma padic_val_zp_nonneg (z : ℤ_[p]) :
    0 ≤ Padic.valuation (algebraMap ℤ_[p] ℚ_[p] z) := by
  by_cases hz : (algebraMap ℤ_[p] ℚ_[p] z) = 0
  · rw [hz, Padic.valuation_zero]
  · exact (Padic.norm_le_one_iff_val_nonneg (algebraMap ℤ_[p] ℚ_[p] z)).mp z.2

/-- Transition matrix of an inclusion `L₁ ≤ L₂` of full lattices with respect to `ℤ_[p]`-bases. -/
def inclusionMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L₁ L₂ : Submodule ℤ_[p] D.Carrier} (hle : L₁ ≤ L₂)
    (b₁ : Module.Basis ι ℤ_[p] L₁) (b₂ : Module.Basis ι ℤ_[p] L₂) : Matrix ι ι ℤ_[p] :=
  LinearMap.toMatrix b₁ b₂ (Submodule.inclusion hle)

/-- Over `ℚ_[p]`, `inclusionMatrix` is the change-of-basis matrix from `basisToQp b₁` to `basisToQp b₂`. -/
lemma inclusionMatrix_map_qp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L₁ L₂ : Submodule ℤ_[p] D.Carrier} (h₁ : D.IsFullLattice L₁) (h₂ : D.IsFullLattice L₂)
    (hle : L₁ ≤ L₂) (b₁ : Module.Basis ι ℤ_[p] L₁) (b₂ : Module.Basis ι ℤ_[p] L₂) :
    (D.inclusionMatrix hle b₁ b₂).map (algebraMap ℤ_[p] ℚ_[p]) =
      LinearMap.toMatrix (D.basisToQp h₁ b₁) (D.basisToQp h₂ b₂) LinearMap.id := by
  ext k j
  simp only [Matrix.map_apply, inclusionMatrix, LinearMap.toMatrix_apply, LinearMap.id_apply,
    basisToQp_apply]
  have h1 : (Submodule.inclusion hle (b₁ j) : L₂) =
      ∑ l, (b₂.repr (Submodule.inclusion hle (b₁ j)) l) • b₂ l :=
    (b₂.sum_repr _).symm
  have hcoe : (b₁ j : D.Carrier) =
      ∑ l, (algebraMap ℤ_[p] ℚ_[p] (b₂.repr (Submodule.inclusion hle (b₁ j)) l)) •
        D.basisToQp h₂ b₂ l := by
    have h2 := congrArg Subtype.val h1
    rw [AddSubmonoidClass.coe_finsetSum] at h2
    simpa only [Submodule.coe_inclusion, SetLike.val_smul, algebraMap_smul, basisToQp_apply] using h2
  rw [hcoe, map_sum]
  simp only [map_smul, Module.Basis.repr_self, Finsupp.coe_finsetSum, Finsupp.coe_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- The determinant of `inclusionMatrix` is nonzero in `ℚ_[p]`. -/
lemma inclusionMatrix_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L₁ L₂ : Submodule ℤ_[p] D.Carrier} (h₁ : D.IsFullLattice L₁) (h₂ : D.IsFullLattice L₂)
    (hle : L₁ ≤ L₂) (b₁ : Module.Basis ι ℤ_[p] L₁) (b₂ : Module.Basis ι ℤ_[p] L₂) :
    algebraMap ℤ_[p] ℚ_[p] (D.inclusionMatrix hle b₁ b₂).det ≠ 0 := by
  rw [RingHom.map_det]
  change ((D.inclusionMatrix hle b₁ b₂).map (algebraMap ℤ_[p] ℚ_[p])).det ≠ 0
  rw [D.inclusionMatrix_map_qp h₁ h₂ hle b₁ b₂]
  have hmul :
      LinearMap.toMatrix (D.basisToQp h₁ b₁) (D.basisToQp h₂ b₂) LinearMap.id *
        LinearMap.toMatrix (D.basisToQp h₂ b₂) (D.basisToQp h₁ b₁) LinearMap.id = 1 := by
    rw [← LinearMap.toMatrix_comp, LinearMap.comp_id, LinearMap.toMatrix_id]
  have hdet1 : (LinearMap.toMatrix (D.basisToQp h₁ b₁) (D.basisToQp h₂ b₂) LinearMap.id).det *
      (LinearMap.toMatrix (D.basisToQp h₂ b₂) (D.basisToQp h₁ b₁) LinearMap.id).det = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  exact left_ne_zero_of_mul_eq_one hdet1

/-- The `p`-adic valuation of `det (inclusionMatrix hle b₁ b₂)` is independent of the choice of bases. -/
lemma inclusionMatrix_det_val_indep {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L₁ L₂ : Submodule ℤ_[p] D.Carrier} (h₁ : D.IsFullLattice L₁) (h₂ : D.IsFullLattice L₂)
    (hle : L₁ ≤ L₂)
    (b₁ b₁' : Module.Basis ι ℤ_[p] L₁) (b₂ b₂' : Module.Basis ι ℤ_[p] L₂) :
    Padic.valuation (algebraMap ℤ_[p] ℚ_[p] (D.inclusionMatrix hle b₁ b₂).det) =
      Padic.valuation (algebraMap ℤ_[p] ℚ_[p] (D.inclusionMatrix hle b₁' b₂').det) := by
  let P₁ := LinearMap.toMatrix b₁' b₁ (LinearMap.id : L₁ →ₗ[ℤ_[p]] L₁)
  let P₂ := LinearMap.toMatrix b₂ b₂' (LinearMap.id : L₂ →ₗ[ℤ_[p]] L₂)
  have hcomp : D.inclusionMatrix hle b₁' b₂' = P₂ * D.inclusionMatrix hle b₁ b₂ * P₁ := by
    simp only [inclusionMatrix, P₁, P₂]
    rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp, LinearMap.id_comp, LinearMap.comp_id]
  have hP₁_unit : IsUnit P₁.det :=
    isUnit_iff_exists_inv.mpr ⟨(LinearMap.toMatrix b₁ b₁' LinearMap.id).det, by
      rw [← Matrix.det_mul, ← LinearMap.toMatrix_comp, LinearMap.id_comp, LinearMap.toMatrix_id,
        Matrix.det_one]⟩
  have hP₂_unit : IsUnit P₂.det :=
    isUnit_iff_exists_inv.mpr ⟨(LinearMap.toMatrix b₂' b₂ LinearMap.id).det, by
      rw [← Matrix.det_mul, ← LinearMap.toMatrix_comp, LinearMap.id_comp, LinearMap.toMatrix_id,
        Matrix.det_one]⟩
  have hP₁_ne : algebraMap ℤ_[p] ℚ_[p] P₁.det ≠ 0 := by
    intro h0
    exact hP₁_unit.ne_zero (FaithfulSMul.algebraMap_injective ℤ_[p] ℚ_[p] (h0.trans (map_zero _).symm))
  have hP₂_ne : algebraMap ℤ_[p] ℚ_[p] P₂.det ≠ 0 := by
    intro h0
    exact hP₂_unit.ne_zero (FaithfulSMul.algebraMap_injective ℤ_[p] ℚ_[p] (h0.trans (map_zero _).symm))
  have hA_ne := D.inclusionMatrix_det_ne_zero h₁ h₂ hle b₁ b₂
  rw [hcomp, Matrix.det_mul, Matrix.det_mul, map_mul, map_mul,
    Padic.valuation_mul (mul_ne_zero hP₂_ne hA_ne) hP₁_ne,
    Padic.valuation_mul hP₂_ne hA_ne,
    padic_val_unit_eq_zero hP₁_unit, padic_val_unit_eq_zero hP₂_unit, zero_add, add_zero]

/-- **Lattice Index `idx(L₁, L₂) ∈ ℕ`** for full lattices `L₁ ≤ L₂ ⊂ D`:
the `p`-adic valuation of the determinant of the inclusion `L₁ ↪ L₂`. -/
def latticeIdx [FiniteDimensional ℚ_[p] D.Carrier]
    {L₁ L₂ : Submodule ℤ_[p] D.Carrier} (h₁ : D.IsFullLattice L₁) (h₂ : D.IsFullLattice L₂)
    (hle : L₁ ≤ L₂) : ℕ :=
  let b₁ := Classical.choice h₁.exists_basis
  let b₂ := Classical.choice h₂.exists_basis
  (Padic.valuation (algebraMap ℤ_[p] ℚ_[p] (D.inclusionMatrix hle b₁ b₂).det)).toNat

/-- Computing `latticeIdx` in any chosen `ℤ_[p]`-bases of `L₁` and `L₂`. -/
lemma latticeIdx_eq_val [FiniteDimensional ℚ_[p] D.Carrier]
    {L₁ L₂ : Submodule ℤ_[p] D.Carrier} (h₁ : D.IsFullLattice L₁) (h₂ : D.IsFullLattice L₂)
    (hle : L₁ ≤ L₂)
    (b₁ : Module.Basis (Fin (Module.finrank ℚ_[p] D.Carrier)) ℤ_[p] L₁)
    (b₂ : Module.Basis (Fin (Module.finrank ℚ_[p] D.Carrier)) ℤ_[p] L₂) :
    (D.latticeIdx h₁ h₂ hle : ℤ) =
      Padic.valuation (algebraMap ℤ_[p] ℚ_[p] (D.inclusionMatrix hle b₁ b₂).det) := by
  unfold latticeIdx
  dsimp only
  rw [D.inclusionMatrix_det_val_indep h₁ h₂ hle _ b₁ _ b₂]
  exact Int.toNat_of_nonneg (padic_val_zp_nonneg _)

/-- `latticeIdx` is independent of the index type (for any `Fintype` basis of size `d`). -/
lemma latticeIdx_eq_val_of_equiv [FiniteDimensional ℚ_[p] D.Carrier]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L₁ L₂ : Submodule ℤ_[p] D.Carrier} (h₁ : D.IsFullLattice L₁) (h₂ : D.IsFullLattice L₂)
    (hle : L₁ ≤ L₂)
    (b₁ : Module.Basis ι ℤ_[p] L₁) (b₂ : Module.Basis ι ℤ_[p] L₂) :
    (D.latticeIdx h₁ h₂ hle : ℤ) =
      Padic.valuation (algebraMap ℤ_[p] ℚ_[p] (D.inclusionMatrix hle b₁ b₂).det) := by
  have hcard : Fintype.card ι = Module.finrank ℚ_[p] D.Carrier :=
    (Module.finrank_eq_card_basis (D.basisToQp h₁ b₁)).symm
  let e : ι ≃ Fin (Module.finrank ℚ_[p] D.Carrier) := (Fintype.equivFin ι).trans (finCongr hcard)
  rw [D.latticeIdx_eq_val h₁ h₂ hle (b₁.reindex e) (b₂.reindex e)]
  have hmat : D.inclusionMatrix hle (b₁.reindex e) (b₂.reindex e) =
      (D.inclusionMatrix hle b₁ b₂).submatrix e.symm e.symm := by
    ext k j
    simp [inclusionMatrix, LinearMap.toMatrix_apply, Matrix.submatrix_apply]
  rw [hmat, Matrix.det_submatrix_equiv_self]

/-- **Zero-iff-equal**: `idx(L₁, L₂) = 0 ↔ L₁ = L₂`. -/
lemma latticeIdx_eq_zero_iff [FiniteDimensional ℚ_[p] D.Carrier]
    {L₁ L₂ : Submodule ℤ_[p] D.Carrier} (h₁ : D.IsFullLattice L₁) (h₂ : D.IsFullLattice L₂)
    (hle : L₁ ≤ L₂) :
    D.latticeIdx h₁ h₂ hle = 0 ↔ L₁ = L₂ := by
  let b₁ := Classical.choice h₁.exists_basis
  let b₂ := Classical.choice h₂.exists_basis
  have hval := D.latticeIdx_eq_val h₁ h₂ hle b₁ b₂
  constructor
  · intro h0
    have hval0 : Padic.valuation (algebraMap ℤ_[p] ℚ_[p] (D.inclusionMatrix hle b₁ b₂).det) = 0 := by
      omega
    have hdet_ne := D.inclusionMatrix_det_ne_zero h₁ h₂ hle b₁ b₂
    have hunit_det : IsUnit (D.inclusionMatrix hle b₁ b₂).det := by
      rw [PadicInt.isUnit_iff]
      change ‖algebraMap ℤ_[p] ℚ_[p] (D.inclusionMatrix hle b₁ b₂).det‖ = 1
      rw [Padic.norm_eq_zpow_neg_valuation hdet_ne, hval0, neg_zero, zpow_zero]
    have hunit_mat : IsUnit (D.inclusionMatrix hle b₁ b₂) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr hunit_det
    rcases hunit_mat.exists_right_inv with ⟨C, hAC⟩
    apply le_antisymm hle
    intro x hx
    -- Show every basis vector `b₂ l` is in `L₁`.
    have hb₂_mem : ∀ l, (b₂ l : D.Carrier) ∈ L₁ := by
      intro l
      have hsum : ∑ j, C j l • Submodule.inclusion hle (b₁ j) = b₂ l := by
        apply b₂.repr.injective
        refine Finsupp.ext fun k => ?_
        simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply]
        have hAC_kl : (D.inclusionMatrix hle b₁ b₂ * C) k l =
            (1 : Matrix _ _ ℤ_[p]) k l := congrArg (fun M => M k l) hAC
        simp only [Matrix.mul_apply, Matrix.one_apply, inclusionMatrix, LinearMap.toMatrix_apply] at hAC_kl
        have hite : (if l = k then (1 : ℤ_[p]) else 0) = if k = l then 1 else 0 := by simp [eq_comm]
        rw [hite, ← hAC_kl]
        refine Finset.sum_congr rfl fun j _ => mul_comm _ _
      have hcoe := congrArg Subtype.val hsum
      rw [AddSubmonoidClass.coe_finsetSum] at hcoe
      rw [← hcoe]
      refine Submodule.sum_mem L₁ fun j _ => ?_
      simpa only [SetLike.val_smul, Submodule.coe_inclusion] using L₁.smul_mem (C j l) (b₁ j).2
    have hx_eq : (⟨x, hx⟩ : L₂) = ∑ l, b₂.repr ⟨x, hx⟩ l • b₂ l := (b₂.sum_repr ⟨x, hx⟩).symm
    have hcoe : x = ∑ l, (b₂.repr ⟨x, hx⟩ l) • (b₂ l : D.Carrier) := by
      have := congrArg Subtype.val hx_eq
      rw [AddSubmonoidClass.coe_finsetSum] at this
      simpa only [SetLike.val_smul] using this
    rw [hcoe]
    refine Submodule.sum_mem L₁ fun l _ => L₁.smul_mem _ (hb₂_mem l)
  · intro heq
    subst heq
    have hinc : Submodule.inclusion hle = LinearMap.id := by ext x; rfl
    have h1 : D.inclusionMatrix hle b₁ b₁ = 1 := by
      rw [inclusionMatrix, hinc, LinearMap.toMatrix_id]
    have h2 := D.latticeIdx_eq_val h₁ h₂ hle b₁ b₁
    rw [h1, Matrix.det_one, map_one, Padic.valuation_one] at h2
    omega

/-- **Transitivity (additivity in chains)**: `idx(L₁, L₃) = idx(L₁, L₂) + idx(L₂, L₃)`. -/
lemma latticeIdx_trans [FiniteDimensional ℚ_[p] D.Carrier]
    {L₁ L₂ L₃ : Submodule ℤ_[p] D.Carrier}
    (h₁ : D.IsFullLattice L₁) (h₂ : D.IsFullLattice L₂) (h₃ : D.IsFullLattice L₃)
    (h₁₂ : L₁ ≤ L₂) (h₂₃ : L₂ ≤ L₃) :
    D.latticeIdx h₁ h₃ (h₁₂.trans h₂₃) = D.latticeIdx h₁ h₂ h₁₂ + D.latticeIdx h₂ h₃ h₂₃ := by
  let b₁ := Classical.choice h₁.exists_basis
  let b₂ := Classical.choice h₂.exists_basis
  let b₃ := Classical.choice h₃.exists_basis
  have hcomp : D.inclusionMatrix (h₁₂.trans h₂₃) b₁ b₃ =
      D.inclusionMatrix h₂₃ b₂ b₃ * D.inclusionMatrix h₁₂ b₁ b₂ := by
    simp only [inclusionMatrix]
    rw [← LinearMap.toMatrix_comp]
    rfl
  have h13 := D.latticeIdx_eq_val h₁ h₃ (h₁₂.trans h₂₃) b₁ b₃
  have h12 := D.latticeIdx_eq_val h₁ h₂ h₁₂ b₁ b₂
  have h23 := D.latticeIdx_eq_val h₂ h₃ h₂₃ b₂ b₃
  have hne12 := D.inclusionMatrix_det_ne_zero h₁ h₂ h₁₂ b₁ b₂
  have hne23 := D.inclusionMatrix_det_ne_zero h₂ h₃ h₂₃ b₂ b₃
  rw [hcomp, Matrix.det_mul, map_mul, Padic.valuation_mul hne23 hne12] at h13
  omega

/-- **Equal-Determinant Invariance under `ℒ`**:
When `det φ ≠ 0` and `t_N(D) = t_H(D)`, for any full lattices `M, N` with `M ≤ N` and `ℒ(M) ≤ N`,
we have `idx(ℒ(M), N) = idx(M, N)`. -/
lemma latticeIdx_laffailleOp_eq [FiniteDimensional ℚ_[p] D.Carrier]
    (hdet : LinearMap.det D.frob ≠ 0) (ht : D.tN = (D.tH : ℤ))
    {M N : Submodule ℤ_[p] D.Carrier} (hM : D.IsFullLattice M) (hN : D.IsFullLattice N)
    (hMN : M ≤ N) (hLN : D.laffailleOp M ≤ N) :
    D.latticeIdx (hM.laffailleOp hdet) hN hLN = D.latticeIdx hM hN hMN := by
  classical
  obtain ⟨B⟩ := D.exists_adaptedBasis hM.1
  let bQ : Module.Basis (Fin B.rank) ℚ_[p] D.Carrier := B.toQpBasis hM
  -- Construct the `ℤ_[p]`-basis `bL` of `ℒ(M)` given by `v_j = p^{-w_j} φ(b_j)`.
  let v : Fin B.rank → D.Carrier := fun j => ((p : ℚ_[p]) ^ (B.weight j))⁻¹ • D.frob (B.basis j)
  have hv_mem : ∀ j, v j ∈ D.laffailleOp M := fun j => by
    rw [B.laffailleOp_eq_span]; exact Submodule.subset_span ⟨j, rfl⟩
  let diag : D.Carrier →ₗ[ℚ_[p]] D.Carrier :=
    bQ.constr ℚ_[p] (fun j => ((p : ℚ_[p]) ^ (B.weight j))⁻¹ • bQ j)
  let ψ : D.Carrier →ₗ[ℚ_[p]] D.Carrier := D.frob.comp diag
  have hψ_apply : ∀ j, ψ (bQ j) = v j := by
    intro j
    simp only [ψ, LinearMap.comp_apply, diag, Module.Basis.constr_basis, map_smul, v]
    dsimp only [bQ]; rw [AdaptedBasis.toQpBasis_apply]
  have hdet_diag : LinearMap.det diag = ((p : ℚ_[p]) ^ D.tH)⁻¹ := by
    rw [← LinearMap.det_toMatrix bQ]
    have hdiag_mat : LinearMap.toMatrix bQ bQ diag =
        Matrix.diagonal (fun j : Fin B.rank => ((p : ℚ_[p]) ^ (B.weight j))⁻¹) := by
      ext k j
      simp only [LinearMap.toMatrix_apply, diag, Module.Basis.constr_basis, map_smul,
        Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
        Matrix.diagonal_apply]
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [hkj, eq_comm]
    rw [hdiag_mat, Matrix.det_diagonal, Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum,
      B.sum_weight_eq_tH hM]
  have hdet_ψ : LinearMap.det ψ = LinearMap.det D.frob * ((p : ℚ_[p]) ^ D.tH)⁻¹ := by
    rw [LinearMap.det_comp, hdet_diag]
  have hp_pow_ne : ((p : ℚ_[p]) ^ D.tH)⁻¹ ≠ 0 :=
    inv_ne_zero (pow_ne_zero D.tH (Nat.cast_ne_zero.mpr hp.out.ne_zero))
  have hdet_ψ_ne : LinearMap.det ψ ≠ 0 := by rw [hdet_ψ]; exact mul_ne_zero hdet hp_pow_ne
  have hψ_inj : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot]
    by_contra hne
    exact hdet_ψ_ne (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hne)
  -- `bL : Module.Basis (Fin B.rank) ℤ_[p] (D.laffailleOp M)`.
  let bL : Module.Basis (Fin B.rank) ℤ_[p] (D.laffailleOp M) :=
    Module.Basis.mk (v := fun j => (⟨v j, hv_mem j⟩ : D.laffailleOp M))
      (by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hsum : ψ (∑ j, (algebraMap ℤ_[p] ℚ_[p] (c j)) • bQ j) = 0 := by
          rw [map_sum]
          have hcoe := congrArg Subtype.val hc
          rw [AddSubmonoidClass.coe_finsetSum, ZeroMemClass.coe_zero] at hcoe
          have hterm : ∀ j, ψ ((algebraMap ℤ_[p] ℚ_[p] (c j)) • bQ j) = c j • v j := fun j => by
            rw [map_smul, hψ_apply, algebraMap_smul]
          simp_rw [hterm]
          simpa only [SetLike.val_smul] using hcoe
        have hzero : ∑ j, (algebraMap ℤ_[p] ℚ_[p] (c j)) • bQ j = 0 :=
          hψ_inj (hsum.trans (map_zero ψ).symm)
        have hc0 := Fintype.linearIndependent_iff.mp bQ.linearIndependent _ hzero
        intro j
        exact FaithfulSMul.algebraMap_injective ℤ_[p] ℚ_[p] ((hc0 j).trans (map_zero _).symm))
      (by
        intro x _
        have hx : x.1 ∈ Submodule.span ℤ_[p] (Set.range v) := by
          rw [← B.laffailleOp_eq_span]; exact x.2
        have hmem : ∀ y ∈ Submodule.span ℤ_[p] (Set.range v), ∀ hy : y ∈ D.laffailleOp M,
            (⟨y, hy⟩ : D.laffailleOp M) ∈ Submodule.span ℤ_[p] (Set.range (fun j => (⟨v j, hv_mem j⟩ : D.laffailleOp M))) := by
          intro y hy_span
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hy_span
          · rintro _ ⟨j, rfl⟩ hy
            exact Submodule.subset_span ⟨j, Subtype.ext rfl⟩
          · intro hy
            exact (show (⟨0, hy⟩ : D.laffailleOp M) = 0 from Subtype.ext rfl) ▸ Submodule.zero_mem _
          · intro y₁ y₂ hy₁ hy₂ ih₁ ih₂ hy12
            have hm1 : y₁ ∈ D.laffailleOp M := B.laffailleOp_eq_span.symm ▸ hy₁
            have hm2 : y₂ ∈ D.laffailleOp M := B.laffailleOp_eq_span.symm ▸ hy₂
            exact (show (⟨y₁ + y₂, hy12⟩ : D.laffailleOp M) = ⟨y₁, hm1⟩ + ⟨y₂, hm2⟩ from Subtype.ext rfl) ▸
              Submodule.add_mem _ (ih₁ hm1) (ih₂ hm2)
          · intro a y₁ hy₁ ih₁ hay
            have hm1 : y₁ ∈ D.laffailleOp M := B.laffailleOp_eq_span.symm ▸ hy₁
            exact (show (⟨a • y₁, hay⟩ : D.laffailleOp M) = a • ⟨y₁, hm1⟩ from Subtype.ext rfl) ▸
              Submodule.smul_mem _ a (ih₁ hm1)
        exact hmem x.1 hx x.2)
  -- Pick a `ℤ_[p]`-basis `bN` of `N` indexed by `Fin B.rank`.
  have hrank : B.rank = Module.finrank ℚ_[p] D.Carrier := by
    have h1 := Module.finrank_eq_card_basis bQ
    rw [Fintype.card_fin] at h1
    exact h1.symm
  let bN : Module.Basis (Fin B.rank) ℤ_[p] N :=
    (Classical.choice hN.exists_basis).reindex (finCongr hrank.symm)
  -- Over `ℚ_[p]`, `inclusionMatrix hLN bL bN = inclusionMatrix hMN B.basis bN * toMatrix bQ bQ ψ`.
  have hmat_prod :
      (D.inclusionMatrix hLN bL bN).map (algebraMap ℤ_[p] ℚ_[p]) =
        (D.inclusionMatrix hMN B.basis bN).map (algebraMap ℤ_[p] ℚ_[p]) *
          LinearMap.toMatrix bQ bQ ψ := by
    rw [D.inclusionMatrix_map_qp (hM.laffailleOp hdet) hN hLN bL bN,
      D.inclusionMatrix_map_qp hM hN hMN B.basis bN]
    have hbQ_eq : D.basisToQp hM B.basis = bQ := by
      ext j; simp [bQ]
    rw [hbQ_eq, ← LinearMap.toMatrix_comp, LinearMap.id_comp]
    ext k j
    simp only [LinearMap.toMatrix_apply, LinearMap.id_apply, hψ_apply, basisToQp_apply, bL,
      Module.Basis.coe_mk]
  have hdet_eq :
      algebraMap ℤ_[p] ℚ_[p] (D.inclusionMatrix hLN bL bN).det =
        algebraMap ℤ_[p] ℚ_[p] (D.inclusionMatrix hMN B.basis bN).det * LinearMap.det ψ := by
    rw [RingHom.map_det, RingHom.map_det]
    change ((D.inclusionMatrix hLN bL bN).map (algebraMap ℤ_[p] ℚ_[p])).det =
      ((D.inclusionMatrix hMN B.basis bN).map (algebraMap ℤ_[p] ℚ_[p])).det * LinearMap.det ψ
    rw [hmat_prod, Matrix.det_mul, LinearMap.det_toMatrix]
  have hval_ψ : Padic.valuation (LinearMap.det ψ) = 0 := by
    rw [hdet_ψ, Padic.valuation_mul hdet hp_pow_ne, Padic.valuation_inv,
      Padic.valuation_pow (p : ℚ_[p]) D.tH, Padic.valuation_p]
    change D.tN + -((D.tH : ℤ) * 1) = 0
    omega
  have hL_idx := D.latticeIdx_eq_val_of_equiv (hM.laffailleOp hdet) hN hLN bL bN
  have hM_idx := D.latticeIdx_eq_val_of_equiv hM hN hMN B.basis bN
  have hMN_ne := D.inclusionMatrix_det_ne_zero hM hN hMN B.basis bN
  rw [hdet_eq, Padic.valuation_mul hMN_ne hdet_ψ_ne, hval_ψ, add_zero] at hL_idx
  omega

/-- **Diamond Identity for `latticeIdx`**:
For any two full lattices `L₁, L₂ ⊂ D`,
`idx(L₁ ⊓ L₂, L₁) = idx(L₂, L₁ ⊔ L₂)`.
Proved via the splitting of `0 → L₁ ⊓ L₂ → L₁ ⊕ L₂ → L₁ ⊔ L₂ → 0` and block-matrix
determinant `= 1`. -/
lemma latticeIdx_inf_left_eq_right_sup [FiniteDimensional ℚ_[p] D.Carrier]
    {L₁ L₂ : Submodule ℤ_[p] D.Carrier}
    (h₁ : D.IsFullLattice L₁) (h₂ : D.IsFullLattice L₂) :
    D.latticeIdx (h₁.inf h₂) h₁ inf_le_left = D.latticeIdx h₂ (h₁.sup h₂) le_sup_right := by
  classical
  let I := L₁ ⊓ L₂
  let B := L₁ ⊔ L₂
  have hI : D.IsFullLattice I := h₁.inf h₂
  have hB : D.IsFullLattice B := h₁.sup h₂
  -- Enough to prove `idx(I, B) = idx(L₁, B) + idx(L₂, B)`.
  suffices hsum : D.latticeIdx hI hB (inf_le_left.trans le_sup_left) =
      D.latticeIdx h₁ hB le_sup_left + D.latticeIdx h₂ hB le_sup_right by
    have htrans := D.latticeIdx_trans hI h₁ hB inf_le_left le_sup_left
    omega
  -- Pick `ℤ_[p]`-bases of `I`, `L₁`, `L₂`, `B` indexed by `Fin d`.
  let d := Module.finrank ℚ_[p] D.Carrier
  let bI : Module.Basis (Fin d) ℤ_[p] I := Classical.choice hI.exists_basis
  let b₁ : Module.Basis (Fin d) ℤ_[p] L₁ := Classical.choice h₁.exists_basis
  let b₂ : Module.Basis (Fin d) ℤ_[p] L₂ := Classical.choice h₂.exists_basis
  let bB : Module.Basis (Fin d) ℤ_[p] B := Classical.choice hB.exists_basis
  -- Split the surjection `Σ : L₁ × L₂ → B`, `(x, y) ↦ x + y` using freeness of `B`.
  let addMap : (L₁ × L₂) →ₗ[ℤ_[p]] B :=
    { toFun := fun p => ⟨p.1.1 + p.2.1, Submodule.add_mem _ ((le_sup_left : L₁ ≤ B) p.1.2) ((le_sup_right : L₂ ≤ B) p.2.2)⟩
      map_add' := fun p q => Subtype.ext (by simp [add_add_add_comm])
      map_smul' := fun c p => Subtype.ext (by simp [smul_add]) }
  have hsurj : Function.Surjective addMap := by
    rintro ⟨z, hz⟩
    rcases Submodule.mem_sup.mp hz with ⟨x, hx, y, hy, rfl⟩
    exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), Subtype.ext rfl⟩
  have hsplit : ∀ j : Fin d, ∃ p : L₁ × L₂, addMap p = bB j := fun j => hsurj (bB j)
  choose secPt hsecPt using hsplit
  let s : B →ₗ[ℤ_[p]] L₁ × L₂ := bB.constr ℤ_[p] secPt
  have hadd_s : ∀ z : B, addMap (s z) = z := by
    intro z
    rw [← bB.sum_repr z, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, map_smul, bB.constr_basis, hsecPt j]
  let s₁ : B →ₗ[ℤ_[p]] L₁ := (LinearMap.fst ℤ_[p] L₁ L₂).comp s
  let s₂ : B →ₗ[ℤ_[p]] L₂ := (LinearMap.snd ℤ_[p] L₁ L₂).comp s
  have hs_sum : ∀ z : B, (s₁ z : D.Carrier) + (s₂ z : D.Carrier) = (z : D.Carrier) := fun z =>
    congrArg Subtype.val (hadd_s z)
  -- Construct the `ℤ_[p]`-linear equivalence `f : I × B ≃ₗ[ℤ_[p]] L₁ × L₂`,
  -- `(w, z) ↦ (w + s₁ z, -w + s₂ z)`.
  let f : (I × B) ≃ₗ[ℤ_[p]] (L₁ × L₂) :=
    { toFun := fun p =>
        (⟨p.1.1 + (s₁ p.2).1, L₁.add_mem p.1.2.1 (s₁ p.2).2⟩,
         ⟨-p.1.1 + (s₂ p.2).1, L₂.add_mem (L₂.neg_mem p.1.2.2) (s₂ p.2).2⟩)
      invFun := fun q =>
        let z : B := addMap q
        have hw₁ : q.1.1 - (s₁ z).1 ∈ L₁ := L₁.sub_mem q.1.2 (s₁ z).2
        have hw₂ : q.1.1 - (s₁ z).1 ∈ L₂ := by
          have heq : q.1.1 - (s₁ z).1 = (s₂ z).1 - q.2.1 := by
            have hz := hs_sum z
            change (s₁ z).1 + (s₂ z).1 = q.1.1 + q.2.1 at hz
            have h1 : q.1.1 + q.2.1 - (s₁ z).1 = (s₂ z).1 := by
              rw [← hz]; abel
            have h2 : q.1.1 - (s₁ z).1 + q.2.1 = (s₂ z).1 := by
              rw [← h1]; abel
            exact eq_sub_of_add_eq h2
          rw [heq]
          exact L₂.sub_mem (s₂ z).2 q.2.2
        (⟨q.1.1 - (s₁ z).1, ⟨hw₁, hw₂⟩⟩, z)
      left_inv := fun p => by
        have hadd_f : addMap (⟨p.1.1 + (s₁ p.2).1, L₁.add_mem p.1.2.1 (s₁ p.2).2⟩,
            ⟨-p.1.1 + (s₂ p.2).1, L₂.add_mem (L₂.neg_mem p.1.2.2) (s₂ p.2).2⟩) = p.2 := by
          apply Subtype.ext
          change (p.1.1 + (s₁ p.2).1) + (-p.1.1 + (s₂ p.2).1) = p.2.1
          rw [← hs_sum p.2]; abel
        apply Prod.ext
        · apply Subtype.ext
          dsimp only
          rw [hadd_f]
          abel
        · exact hadd_f
      right_inv := fun q => by
        have hz := hs_sum (addMap q)
        change (s₁ (addMap q)).1 + (s₂ (addMap q)).1 = q.1.1 + q.2.1 at hz
        apply Prod.ext
        · apply Subtype.ext; dsimp only; abel
        · apply Subtype.ext; dsimp only
          have : -(q.1.1 - (s₁ (addMap q)).1) + (s₂ (addMap q)).1 =
              ((s₁ (addMap q)).1 + (s₂ (addMap q)).1) - q.1.1 := by abel
          rw [this, hz]; abel
      map_add' := fun p q => by
        apply Prod.ext
        · apply Subtype.ext
          change (p.1.1 + q.1.1) + (s₁ (p.2 + q.2)).1 = (p.1.1 + (s₁ p.2).1) + (q.1.1 + (s₁ q.2).1)
          rw [map_add]
          change (p.1.1 + q.1.1) + ((s₁ p.2).1 + (s₁ q.2).1) = _
          abel
        · apply Subtype.ext
          change -(p.1.1 + q.1.1) + (s₂ (p.2 + q.2)).1 = (-p.1.1 + (s₂ p.2).1) + (-q.1.1 + (s₂ q.2).1)
          rw [map_add]
          change -(p.1.1 + q.1.1) + ((s₂ p.2).1 + (s₂ q.2).1) = _
          abel
      map_smul' := fun c p => by
        apply Prod.ext <;> apply Subtype.ext <;> simp only [Prod.smul_fst, Prod.smul_snd, map_smul,
          RingHom.id_apply, SetLike.val_smul, smul_add, smul_neg] }
  -- Express `f` in the product bases `bI.prod bB` and `b₁.prod b₂`: its matrix `U` is in `GL_{2d}(ℤ_[p])`.
  let bIB := bI.prod bB
  let b12 := b₁.prod b₂
  let U : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℤ_[p] :=
    LinearMap.toMatrix bIB b12 f.toLinearMap
  have hU_unit : IsUnit U.det :=
    isUnit_iff_exists_inv.mpr ⟨(LinearMap.toMatrix b12 bIB f.symm.toLinearMap).det, by
      rw [← Matrix.det_mul, ← LinearMap.toMatrix_comp, f.comp_symm, LinearMap.toMatrix_id,
        Matrix.det_one]⟩
  -- Define the `ℤ_[p]`-matrices of `I ↪ B`, `L₁ ↪ B`, `L₂ ↪ B`, and `s₁, s₂ : B → B`.
  let P_I := D.inclusionMatrix (inf_le_left.trans le_sup_left : I ≤ B) bI bB
  let P_1 := D.inclusionMatrix (le_sup_left : L₁ ≤ B) b₁ bB
  let P_2 := D.inclusionMatrix (le_sup_right : L₂ ≤ B) b₂ bB
  let S₁ : Matrix (Fin d) (Fin d) ℤ_[p] :=
    LinearMap.toMatrix bB bB ((Submodule.inclusion le_sup_left).comp s₁)
  let S₂ : Matrix (Fin d) (Fin d) ℤ_[p] :=
    LinearMap.toMatrix bB bB ((Submodule.inclusion le_sup_right).comp s₂)
  have hS_sum : S₁ + S₂ = 1 := by
    rw [← map_add, ← LinearMap.toMatrix_id (v₁ := bB)]
    congr 1
    ext z
    exact hs_sum z
  -- Prove the block matrix identity:
  -- `fromBlocks P_1 0 0 P_2 * U = fromBlocks 1 S₁ (-1) S₂ * fromBlocks P_I 0 0 1`.
  have hblock :
      Matrix.fromBlocks P_1 0 0 P_2 * U =
        Matrix.fromBlocks (1 : Matrix (Fin d) (Fin d) ℤ_[p]) S₁ (-1) S₂ *
          Matrix.fromBlocks P_I 0 0 (1 : Matrix (Fin d) (Fin d) ℤ_[p]) := by
    let inc12 : (L₁ × L₂) →ₗ[ℤ_[p]] (B × B) :=
      LinearMap.prodMap (Submodule.inclusion le_sup_left) (Submodule.inclusion le_sup_right)
    have hLHS : Matrix.fromBlocks P_1 0 0 P_2 * U =
        LinearMap.toMatrix bIB (bB.prod bB) (inc12.comp f.toLinearMap) := by
      rw [LinearMap.toMatrix_comp bIB b12 (bB.prod bB)]
      congr 1
      ext (i | i) (j | j) <;>
        simp [P_1, P_2, inclusionMatrix, inc12, b12, LinearMap.toMatrix_apply,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
          Matrix.fromBlocks_apply₂₂]
    have hRHS : Matrix.fromBlocks (1 : Matrix (Fin d) (Fin d) ℤ_[p]) S₁ (-1) S₂ *
          Matrix.fromBlocks P_I 0 0 (1 : Matrix (Fin d) (Fin d) ℤ_[p]) =
        Matrix.fromBlocks P_I S₁ (-P_I) S₂ := by
      rw [Matrix.fromBlocks_multiply]
      simp
    rw [hLHS, hRHS]
    ext (i | i) (j | j)
    · -- `(inl i, inl j)`: `bI j` mapped to `B`
      simp [bIB, inc12, f, P_I, inclusionMatrix, LinearMap.toMatrix_apply,
        Matrix.fromBlocks_apply₁₁]
      rfl
    · -- `(inl i, inr j)`: `s₁ (bB j)` mapped to `B`
      simp [bIB, inc12, f, S₁, LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₁₂]
    · -- `(inr i, inl j)`: `-bI j` mapped to `B`
      have harg : (inc12 (f (bIB (Sum.inl j)))).2 =
          -Submodule.inclusion (inf_le_left.trans le_sup_left : I ≤ B) (bI j) := by
        apply Subtype.ext
        simp [inc12, f, bIB]
      simp only [LinearMap.toMatrix_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        Module.Basis.prod_repr_inr, Matrix.fromBlocks_apply₂₁, Matrix.neg_apply, P_I, inclusionMatrix]
      rw [harg, map_neg, Finsupp.coe_neg, Pi.neg_apply]
    · -- `(inr i, inr j)`: `s₂ (bB j)` mapped to `B`
      simp [bIB, inc12, f, S₂, LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₂₂]
  -- Compute `det (fromBlocks 1 S₁ (-1) S₂) = 1` using `fromBlocks 1 0 1 1 * fromBlocks 1 S₁ (-1) S₂ = fromBlocks 1 S₁ 0 1`.
  have hdet_F : (Matrix.fromBlocks (1 : Matrix (Fin d) (Fin d) ℤ_[p]) S₁ (-1) S₂).det = 1 := by
    have hE : Matrix.fromBlocks (1 : Matrix (Fin d) (Fin d) ℤ_[p]) 0 1 1 *
        Matrix.fromBlocks 1 S₁ (-1) S₂ =
        Matrix.fromBlocks 1 S₁ 0 1 := by
      rw [Matrix.fromBlocks_multiply]
      simp [hS_sum]
    have hdetE : (Matrix.fromBlocks (1 : Matrix (Fin d) (Fin d) ℤ_[p]) 0 1
        (1 : Matrix (Fin d) (Fin d) ℤ_[p])).det = 1 := by
      rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
    have hdetR : (Matrix.fromBlocks (1 : Matrix (Fin d) (Fin d) ℤ_[p]) S₁ 0 1).det = 1 := by
      rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
    have h1 := congrArg Matrix.det hE
    rw [Matrix.det_mul, hdetE, one_mul, hdetR] at h1
    exact h1
  -- Take determinants of `hblock`.
  have hdet_eq := congrArg Matrix.det hblock
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₁₂,
    hdet_F, one_mul, Matrix.det_one, mul_one] at hdet_eq
  -- Apply `Padic.valuation ∘ algebraMap ℤ_[p] ℚ_[p]`.
  have hmap := congrArg (fun z : ℤ_[p] => Padic.valuation (algebraMap ℤ_[p] ℚ_[p] z)) hdet_eq
  have hne1 := D.inclusionMatrix_det_ne_zero h₁ hB le_sup_left b₁ bB
  have hne2 := D.inclusionMatrix_det_ne_zero h₂ hB le_sup_right b₂ bB
  have hU_ne : algebraMap ℤ_[p] ℚ_[p] U.det ≠ 0 := by
    intro h0
    exact hU_unit.ne_zero (FaithfulSMul.algebraMap_injective ℤ_[p] ℚ_[p] (h0.trans (map_zero _).symm))
  simp only [map_mul] at hmap
  rw [Padic.valuation_mul (mul_ne_zero hne1 hne2) hU_ne, Padic.valuation_mul hne1 hne2,
    padic_val_unit_eq_zero hU_unit, add_zero] at hmap
  have hI_val := D.latticeIdx_eq_val hI hB (inf_le_left.trans le_sup_left) bI bB
  have h1_val := D.latticeIdx_eq_val h₁ hB le_sup_left b₁ bB
  have h2_val := D.latticeIdx_eq_val h₂ hB le_sup_right b₂ bB
  dsimp only [P_I, P_1, P_2] at hmap
  omega

/-! ============================================================================================
## Section 2: Defect Minimization & Proper `ℒ`-Stable Submodule
============================================================================================ -/

/-- The Laffaille defect of a full lattice `M ⊂ D`: `δ(M) = idx(M, M ⊔ ℒ(M)) ∈ ℕ`. -/
def laffailleDefect [FiniteDimensional ℚ_[p] D.Carrier]
    (hdet : LinearMap.det D.frob ≠ 0)
    {M : Submodule ℤ_[p] D.Carrier} (hM : D.IsFullLattice M) : ℕ :=
  D.latticeIdx hM (hM.sup (hM.laffailleOp hdet)) le_sup_left

lemma laffailleDefect_eq_zero_iff [FiniteDimensional ℚ_[p] D.Carrier]
    (hdet : LinearMap.det D.frob ≠ 0)
    {M : Submodule ℤ_[p] D.Carrier} (hM : D.IsFullLattice M) :
    D.laffailleDefect hdet hM = 0 ↔ D.laffailleOp M ≤ M := by
  rw [laffailleDefect, D.latticeIdx_eq_zero_iff]
  constructor
  · intro h; exact le_sup_right.trans_eq h.symm
  · intro h; exact (sup_eq_left.mpr h).symm

/-- **Defect Step Identity**:
When `t_N(D) = t_H(D)`, for any full lattice `M` and `M' = M ⊔ ℒ(M)`,
`idx(ℒ(M), M' ⊓ ℒ(M')) + δ(M') = δ(M)`. -/
lemma laffailleDefect_step_add [FiniteDimensional ℚ_[p] D.Carrier]
    (hdet : LinearMap.det D.frob ≠ 0) (ht : D.tN = (D.tH : ℤ))
    {M : Submodule ℤ_[p] D.Carrier} (hM : D.IsFullLattice M) :
    let M' := M ⊔ D.laffailleOp M
    have hM' : D.IsFullLattice M' := hM.sup (hM.laffailleOp hdet)
    have hLM_le : D.laffailleOp M ≤ M' ⊓ D.laffailleOp M' :=
      le_inf le_sup_right (D.laffailleOp_mono le_sup_left)
    D.latticeIdx (hM.laffailleOp hdet) (hM'.inf (hM'.laffailleOp hdet)) hLM_le +
      D.laffailleDefect hdet hM' = D.laffailleDefect hdet hM := by
  intro M' hM' hLM_le
  have h1 := D.latticeIdx_trans (hM.laffailleOp hdet) (hM'.inf (hM'.laffailleOp hdet)) hM'
    hLM_le inf_le_left
  have h2 := D.latticeIdx_laffailleOp_eq hdet ht hM hM' le_sup_left le_sup_right
  have h3 := D.latticeIdx_inf_left_eq_right_sup hM' (hM'.laffailleOp hdet)
  have h4 := D.latticeIdx_laffailleOp_eq hdet ht hM' (hM'.sup (hM'.laffailleOp hdet))
    le_sup_left le_sup_right
  change D.latticeIdx (hM.laffailleOp hdet) (hM'.inf (hM'.laffailleOp hdet)) hLM_le +
    D.latticeIdx hM' (hM'.sup (hM'.laffailleOp hdet)) le_sup_left =
    D.latticeIdx hM hM' le_sup_left
  omega

/-- **Dichotomy via Defect Minimization**:
If `D` is finite-dimensional with `det φ ≠ 0` and `t_N(D) = t_H(D)`, then either:
1. `D` admits a strongly divisible full lattice, or
2. There exists a `ℤ_[p]`-submodule `L ⊂ D` containing a full lattice `L₀` such that
   `L ≠ ⊤` and `ℒ(L) ≤ L`. -/
theorem stronglyDivisible_or_exists_proper_laffailleStable
    [FiniteDimensional ℚ_[p] D.Carrier]
    (hdet : LinearMap.det D.frob ≠ 0) (ht : D.tN = (D.tH : ℤ)) :
    (∃ M : Submodule ℤ_[p] D.Carrier, D.IsStronglyDivisibleLat M) ∨
    (∃ L L₀ : Submodule ℤ_[p] D.Carrier,
      D.IsFullLattice L₀ ∧ L₀ ≤ L ∧ L ≠ ⊤ ∧ D.laffailleOp L ≤ L) := by
  classical
  -- Choose a full lattice `M₀` minimizing `laffailleDefect`.
  have hex : ∃ n : ℕ, ∃ M : Submodule ℤ_[p] D.Carrier, ∃ hM : D.IsFullLattice M,
      D.laffailleDefect hdet hM = n := by
    obtain ⟨M, hM⟩ := D.exists_fullLattice
    exact ⟨D.laffailleDefect hdet hM, M, hM, rfl⟩
  let dMin : ℕ := Nat.find hex
  have hdMin_min : ∀ (N : Submodule ℤ_[p] D.Carrier) (hN : D.IsFullLattice N),
      dMin ≤ D.laffailleDefect hdet hN := fun N hN =>
    Nat.find_min' hex ⟨N, hN, rfl⟩
  obtain ⟨M₀, hM₀, hM₀_def⟩ := Nat.find_spec hex
  by_cases hd0 : dMin = 0
  · -- Case 1: `δ(M₀) = 0`, so `M₀` is already strongly divisible.
    left
    have hle : D.laffailleOp M₀ ≤ M₀ :=
      (D.laffailleDefect_eq_zero_iff hdet hM₀).mp (hM₀_def.trans hd0)
    exact ⟨M₀, D.isStronglyDivisible_of_le hdet ht hM₀ hle⟩
  · -- Case 2: `δ(M₀) > 0`. Iterate `M_k = laffailleChain M₀ k`.
    right
    have hchain : ∀ k : ℕ, ∃ hMk : D.IsFullLattice (D.laffailleChain M₀ k),
        D.laffailleDefect hdet hMk = dMin ∧
        D.laffailleChain M₀ (k + 1) ⊓ D.laffailleOp (D.laffailleChain M₀ (k + 1)) =
          D.laffailleOp (D.laffailleChain M₀ k) := by
      intro k
      induction k with
      | zero =>
        refine ⟨hM₀, hM₀_def, ?_⟩
        have hstep := D.laffailleDefect_step_add hdet ht hM₀
        have hM1 : D.IsFullLattice (M₀ ⊔ D.laffailleOp M₀) := hM₀.sup (hM₀.laffailleOp hdet)
        have hmin1 := hdMin_min _ hM1
        have hidx0 : D.latticeIdx (hM₀.laffailleOp hdet) (hM1.inf (hM1.laffailleOp hdet))
            (le_inf le_sup_right (D.laffailleOp_mono le_sup_left)) = 0 := by omega
        exact ((D.latticeIdx_eq_zero_iff _ _ _).mp hidx0).symm
      | succ k ih =>
        rcases ih with ⟨hMk, hMk_def, _⟩
        have hMk1 : D.IsFullLattice (D.laffailleChain M₀ (k + 1)) :=
          hMk.sup (hMk.laffailleOp hdet)
        have hstep_k :
            D.latticeIdx (hMk.laffailleOp hdet) (hMk1.inf (hMk1.laffailleOp hdet))
              (le_inf le_sup_right (D.laffailleOp_mono le_sup_left)) +
            D.laffailleDefect hdet hMk1 = D.laffailleDefect hdet hMk :=
          D.laffailleDefect_step_add hdet ht hMk
        have hmin_k1 := hdMin_min _ hMk1
        have hMk1_def : D.laffailleDefect hdet hMk1 = dMin := by omega
        refine ⟨hMk1, hMk1_def, ?_⟩
        have hMk2 : D.IsFullLattice (D.laffailleChain M₀ (k + 2)) :=
          hMk1.sup (hMk1.laffailleOp hdet)
        have hstep_k1 :
            D.latticeIdx (hMk1.laffailleOp hdet) (hMk2.inf (hMk2.laffailleOp hdet))
              (le_inf le_sup_right (D.laffailleOp_mono le_sup_left)) +
            D.laffailleDefect hdet hMk2 = D.laffailleDefect hdet hMk1 :=
          D.laffailleDefect_step_add hdet ht hMk1
        have hmin_k2 := hdMin_min _ hMk2
        have hidx0 : D.latticeIdx (hMk1.laffailleOp hdet) (hMk2.inf (hMk2.laffailleOp hdet))
            (le_inf le_sup_right (D.laffailleOp_mono le_sup_left)) = 0 := by omega
        exact ((D.latticeIdx_eq_zero_iff _ _ _).mp hidx0).symm
    -- Prove by induction on `k` that `M₀ ⊓ ℒ(M_k) = M₀ ⊓ ℒ(M₀)`.
    have hinf_eq : ∀ k : ℕ, M₀ ⊓ D.laffailleOp (D.laffailleChain M₀ k) = M₀ ⊓ D.laffailleOp M₀ := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rcases hchain k with ⟨_, _, heq⟩
        have hle0 : M₀ ≤ D.laffailleChain M₀ (k + 1) := D.laffailleChain_mono M₀ (Nat.zero_le _)
        calc M₀ ⊓ D.laffailleOp (D.laffailleChain M₀ (k + 1))
            = (M₀ ⊓ D.laffailleChain M₀ (k + 1)) ⊓ D.laffailleOp (D.laffailleChain M₀ (k + 1)) := by
                rw [inf_eq_left.mpr hle0]
          _ = M₀ ⊓ (D.laffailleChain M₀ (k + 1) ⊓ D.laffailleOp (D.laffailleChain M₀ (k + 1))) :=
                inf_assoc _ _ _
          _ = M₀ ⊓ D.laffailleOp (D.laffailleChain M₀ k) := by rw [heq]
          _ = M₀ ⊓ D.laffailleOp M₀ := ih
    -- Define `L = ⨆ k, ℒ(M_k)` and `L₀ = ℒ(M₀)`.
    let L : Submodule ℤ_[p] D.Carrier := ⨆ k : ℕ, D.laffailleOp (D.laffailleChain M₀ k)
    have hL_dir : Directed (· ≤ ·) (fun k : ℕ => D.laffailleOp (D.laffailleChain M₀ k)) :=
      fun i j => ⟨max i j, D.laffailleOp_mono (D.laffailleChain_mono M₀ (le_max_left i j)),
        D.laffailleOp_mono (D.laffailleChain_mono M₀ (le_max_right i j))⟩
    have hmem_L : ∀ x, x ∈ L ↔ ∃ k : ℕ, x ∈ D.laffailleOp (D.laffailleChain M₀ k) :=
      fun x => Submodule.mem_iSup_of_directed _ hL_dir
    refine ⟨L, D.laffailleOp M₀, hM₀.laffailleOp hdet, le_iSup (fun k => D.laffailleOp (D.laffailleChain M₀ k)) 0, ?_, ?_⟩
    · -- `L ≠ ⊤`: pick `x₀ ∈ M₀ \ ℒ(M₀)`; then `x₀ ∉ L`.
      have hnot_le : ¬ (M₀ ≤ D.laffailleOp M₀) := by
        intro hle
        have hidx := D.latticeIdx_laffailleOp_eq hdet ht hM₀ (hM₀.laffailleOp hdet) hle le_rfl
        have h0 : D.latticeIdx (hM₀.laffailleOp hdet) (hM₀.laffailleOp hdet) le_rfl = 0 :=
          (D.latticeIdx_eq_zero_iff _ _ _).mpr rfl
        have hM_eq : M₀ = D.laffailleOp M₀ := (D.latticeIdx_eq_zero_iff _ _ _).mp (hidx.symm.trans h0)
        have hd_eq : D.laffailleDefect hdet hM₀ = 0 :=
          (D.laffailleDefect_eq_zero_iff hdet hM₀).mpr hM_eq.symm.le
        exact hd0 (hM₀_def.symm.trans hd_eq)
      rw [IsConcreteLE.not_le_iff_exists] at hnot_le
      obtain ⟨x₀, hx₀M, hx₀not⟩ := hnot_le
      intro hLtop
      have hx₀L : x₀ ∈ L := hLtop.symm ▸ Submodule.mem_top
      obtain ⟨k, hx₀k⟩ := (hmem_L x₀).mp hx₀L
      have hx₀_inf : x₀ ∈ M₀ ⊓ D.laffailleOp M₀ := (hinf_eq k) ▸ ⟨hx₀M, hx₀k⟩
      exact hx₀not hx₀_inf.2
    · -- `ℒ(L) ≤ L`: if `x ∈ L ⊓ Fil^i`, then `x ∈ ℒ(M_k) ≤ M_{k+1}`, so `p^{-i} φ(x) ∈ ℒ(M_{k+1}) ≤ L`.
      rw [laffailleOp]
      refine iSup_le fun i => ?_
      rintro _ ⟨x, ⟨hxL, hxFil⟩, rfl⟩
      obtain ⟨k, hxk⟩ := (hmem_L x).mp hxL
      refine (hmem_L _).mpr ⟨k + 1, ?_⟩
      rw [laffailleOp]
      refine Submodule.mem_iSup_of_mem i ?_
      exact ⟨x, ⟨Submodule.mem_sup_right hxk, hxFil⟩, rfl⟩

/-! ============================================================================================
## Section 3: Divisible Part & Compactness Criterion
============================================================================================ -/

/-- The `p`-divisible part of a `ℤ_[p]`-submodule `L ⊂ D`:
`V'(L) = { x ∈ D | ∀ n : ℕ, p^{-n} • x ∈ L }`.
This is always a `ℚ_[p]`-subspace of `D` contained in `L`. -/
def divisiblePart (L : Submodule ℤ_[p] D.Carrier) : Submodule ℚ_[p] D.Carrier where
  carrier := { x : D.Carrier | ∀ n : ℕ, ((p : ℚ_[p]) ^ n)⁻¹ • x ∈ L }
  zero_mem' n := by rw [smul_zero]; exact L.zero_mem
  add_mem' hx hy n := by rw [smul_add]; exact L.add_mem (hx n) (hy n)
  smul_mem' q x hx n := by
    obtain ⟨m, z, hmz⟩ := exists_pow_p_mul_mem_zp (p := p) q
    have hpm_ne : (p : ℚ_[p]) ^ m ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    have hq_eq : ((p : ℚ_[p]) ^ n)⁻¹ * q =
        algebraMap ℤ_[p] ℚ_[p] z * ((p : ℚ_[p]) ^ (n + m))⁻¹ := by
      have hpn_ne : (p : ℚ_[p]) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr hp.out.ne_zero)
      rw [← hmz, pow_add, mul_inv]
      field_simp [hpn_ne, hpm_ne]
    rw [smul_smul, hq_eq, mul_smul, algebraMap_smul]
    exact L.smul_mem z (hx (n + m))

lemma mem_divisiblePart {L : Submodule ℤ_[p] D.Carrier} {x : D.Carrier} :
    x ∈ D.divisiblePart L ↔ ∀ n : ℕ, ((p : ℚ_[p]) ^ n)⁻¹ • x ∈ L :=
  Iff.rfl

lemma divisiblePart_le {L : Submodule ℤ_[p] D.Carrier} {x : D.Carrier}
    (hx : x ∈ D.divisiblePart L) : x ∈ L := by
  have h0 := hx 0
  simp only [pow_zero, inv_one, one_smul] at h0
  exact h0

/-- If `ℒ(L) ≤ L`, then `divisiblePart L` is `φ`-stable. -/
lemma divisiblePart_frob_stable {L : Submodule ℤ_[p] D.Carrier}
    (hL : D.laffailleOp L ≤ L) :
    Submodule.map D.frob (D.divisiblePart L) ≤ D.divisiblePart L := by
  rintro _ ⟨x, hx, rfl⟩ n
  have hxn : ((p : ℚ_[p]) ^ n)⁻¹ • x ∈ L := hx n
  have hmem_fil0 : ((p : ℚ_[p]) ^ n)⁻¹ • x ∈ D.filZp 0 := by
    show ((p : ℚ_[p]) ^ n)⁻¹ • x ∈ D.fil 0
    rw [D.fil_zero]
    exact Submodule.mem_top
  have hp0 : 0 < p - 1 := by
    have := hp.out.two_le
    -- `p.Prime` gives `p ≥ 2`, so `0 < p - 1`.
    omega
  have hdiv : D.divFrobMap 0 (((p : ℚ_[p]) ^ n)⁻¹ • x) ∈ D.laffailleOp L := by
    rw [laffailleOp]
    exact Submodule.mem_iSup_of_mem ⟨0, hp0⟩ ⟨((p : ℚ_[p]) ^ n)⁻¹ • x, ⟨hxn, hmem_fil0⟩, rfl⟩
  have heq : D.divFrobMap 0 (((p : ℚ_[p]) ^ n)⁻¹ • x) = ((p : ℚ_[p]) ^ n)⁻¹ • D.frob x := by
    change ((p : ℚ_[p]) ^ 0)⁻¹ • D.frob (((p : ℚ_[p]) ^ n)⁻¹ • x) = _
    rw [pow_zero, inv_one, one_smul, map_smul]
  rw [← heq]
  exact hL hdiv

/-- **Compactness Criterion**:
If `L ⊂ D` is a `ℤ_[p]`-submodule containing a full lattice `L₀` and `divisiblePart L = ⊥`,
then `L` is bounded by `p^{-N} • L₀` for some `N : ℕ`, and hence `L` is a full lattice. -/
theorem isFullLattice_of_divisiblePart_eq_bot [FiniteDimensional ℚ_[p] D.Carrier]
    {L L₀ : Submodule ℤ_[p] D.Carrier} (hL₀ : D.IsFullLattice L₀) (h0L : L₀ ≤ L)
    (hdiv : D.divisiblePart L = ⊥) :
    D.IsFullLattice L := by
  classical
  -- First prove boundedness: `∃ N : ℕ, L ≤ p^{-N} • L₀`.
  have hbdd : ∃ N : ℕ, L ≤ D.scaleLattice (((p : ℚ_[p]) ^ N)⁻¹) L₀ := by
    by_contra hnot
    push Not at hnot
    let d := Module.finrank ℚ_[p] D.Carrier
    let b : Module.Basis (Fin d) ℤ_[p] L₀ := Classical.choice hL₀.exists_basis
    let bQ : Module.Basis (Fin d) ℚ_[p] D.Carrier := D.basisToQp hL₀ b
    -- Helper: `y ∈ L₀ ↔ ∀ j, ‖bQ.repr y j‖ ≤ 1`.
    have hmem_L₀ : ∀ y : D.Carrier, (∀ j : Fin d, ‖bQ.repr y j‖ ≤ 1) → y ∈ L₀ := by
      intro y hy
      rw [← bQ.sum_repr y]
      refine Submodule.sum_mem L₀ fun j _ => ?_
      let z : ℤ_[p] := ⟨bQ.repr y j, hy j⟩
      have heq : bQ.repr y j • bQ j = z • (b j : D.Carrier) := by
        rw [basisToQp_apply, ← algebraMap_smul ℚ_[p] z]; rfl
      rw [heq]
      exact L₀.smul_mem z (b j).2
    -- For each `n : ℕ`, pick `y_n ∈ L` not in `p^{-n} • L₀`, and rescale to `u_n ∈ (Fin d → ℤ_[p])`
    -- with `max_j ‖u_n j‖ = 1` and `p^{-r} • (∑ j, u_n j • b j) ∈ L` for all `r ≤ k_n` (`k_n > n`).
    have hex_seq : ∀ n : ℕ, ∃ (k : ℕ) (u : Fin d → ℤ_[p]),
        n < k ∧
        (∃ j : Fin d, ‖u j‖ = 1) ∧
        (∀ r : ℕ, r ≤ k →
          ((p : ℚ_[p]) ^ r)⁻¹ • (∑ j : Fin d, u j • (b j : D.Carrier)) ∈ L) := by
      intro n
      have hnot_le := hnot n
      rw [IsConcreteLE.not_le_iff_exists] at hnot_le
      obtain ⟨y, hyL, hy_not⟩ := hnot_le
      -- At least one coordinate `bQ.repr y j` has norm `> p^n` (i.e., valuation `< -n`).
      have hex_big : ∃ j : Fin d, 1 < ‖(p : ℚ_[p]) ^ n * bQ.repr y j‖ := by
        by_contra hall
        push Not at hall
        apply hy_not
        refine ⟨(p : ℚ_[p]) ^ n • y, ?_, ?_⟩
        · apply hmem_L₀
          intro j
          rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
          exact hall j
        · change ((p : ℚ_[p]) ^ n)⁻¹ • ((p : ℚ_[p]) ^ n • y) = y
          rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero n (Nat.cast_ne_zero.mpr hp.out.ne_zero)), one_smul]
      obtain ⟨j₀, hj₀⟩ := hex_big
      have hne_fin : (Finset.univ : Finset (Fin d)).Nonempty := ⟨j₀, Finset.mem_univ j₀⟩
      -- Pick `j_max` maximizing `‖bQ.repr y j‖`.
      obtain ⟨jmax, _, hjmax_ge⟩ := Finset.exists_max_image Finset.univ (fun j => ‖bQ.repr y j‖) hne_fin
      have hnorm_j₀_gt : (p : ℝ) ^ n < ‖bQ.repr y j₀‖ := by
        rw [norm_mul, norm_pow, Padic.norm_p] at hj₀
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
        have hpn_pos : (0 : ℝ) < (p : ℝ) ^ n := pow_pos hp_pos n
        rw [inv_pow] at hj₀
        have h1 : (p : ℝ) ^ n * ((p : ℝ) ^ n)⁻¹ * ‖bQ.repr y j₀‖ = ‖bQ.repr y j₀‖ := by
          rw [mul_inv_cancel₀ (ne_of_gt hpn_pos), one_mul]
        have h2 := mul_lt_mul_of_pos_left hj₀ hpn_pos
        rw [mul_one, ← mul_assoc, h1] at h2
        exact h2
      have hnorm_max_gt : (p : ℝ) ^ n < ‖bQ.repr y jmax‖ :=
        lt_of_lt_of_le hnorm_j₀_gt (hjmax_ge j₀ (Finset.mem_univ j₀))
      have hmax_ne : bQ.repr y jmax ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hnorm_max_gt
        have : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (by exact_mod_cast hp.out.pos) n
        linarith
      -- Let `k = (-Padic.valuation (bQ.repr y jmax)).toNat`; then `n < k` and `‖bQ.repr y jmax‖ = p^k`.
      set v := Padic.valuation (bQ.repr y jmax)
      have hv_lt : v < -(n : ℤ) := by
        rw [Padic.norm_eq_zpow_neg_valuation hmax_ne] at hnorm_max_gt
        have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
        have hcast : ((p : ℝ) ^ (n : ℤ)) < (p : ℝ) ^ (-v) := by
          simpa only [zpow_natCast] using hnorm_max_gt
        have hlt := (zpow_lt_zpow_iff_right₀ hp1).mp hcast
        omega
      let k : ℕ := (-v).toNat
      have hk_gt : n < k := by omega
      have hk_eq : (k : ℤ) = -v := by omega
      have hpk_norm : ‖(p : ℚ_[p]) ^ k‖ = ((p : ℝ) ^ k)⁻¹ := by
        rw [norm_pow, Padic.norm_p, inv_pow]
      have hmax_norm : ‖bQ.repr y jmax‖ = (p : ℝ) ^ k := by
        rw [Padic.norm_eq_zpow_neg_valuation hmax_ne, ← hk_eq, zpow_natCast]
      have hcoord_le : ∀ j : Fin d, ‖(p : ℚ_[p]) ^ k * bQ.repr y j‖ ≤ 1 := by
        intro j
        rw [norm_mul, hpk_norm]
        have hle := hjmax_ge j (Finset.mem_univ j)
        rw [hmax_norm] at hle
        have hpk_pos : (0 : ℝ) < (p : ℝ) ^ k := pow_pos (by exact_mod_cast hp.out.pos) k
        calc ((p : ℝ) ^ k)⁻¹ * ‖bQ.repr y j‖
            ≤ ((p : ℝ) ^ k)⁻¹ * (p : ℝ) ^ k :=
                mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (le_of_lt hpk_pos))
          _ = 1 := inv_mul_cancel₀ (ne_of_gt hpk_pos)
      let u : Fin d → ℤ_[p] := fun j => ⟨(p : ℚ_[p]) ^ k * bQ.repr y j, hcoord_le j⟩
      refine ⟨k, u, hk_gt, ⟨jmax, ?_⟩, ?_⟩
      · change ‖(p : ℚ_[p]) ^ k * bQ.repr y jmax‖ = 1
        rw [norm_mul, hpk_norm, hmax_norm, inv_mul_cancel₀ (ne_of_gt (pow_pos (by exact_mod_cast hp.out.pos) k))]
      · intro r hr
        have hsum_eq : ∑ j : Fin d, u j • (b j : D.Carrier) = (p : ℚ_[p]) ^ k • y := by
          have hy_eq : y = ∑ j : Fin d, bQ.repr y j • bQ j := (bQ.sum_repr y).symm
          rw [hy_eq, Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [smul_smul, basisToQp_apply, ← algebraMap_smul ℚ_[p] (u j)]
          rfl
        rw [hsum_eq, smul_smul]
        have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
        have hpow : ((p : ℚ_[p]) ^ r)⁻¹ * (p : ℚ_[p]) ^ k =
            algebraMap ℤ_[p] ℚ_[p] ((p : ℤ_[p]) ^ (k - r)) := by
          rw [map_pow, map_natCast,
            show (p : ℚ_[p]) ^ k = (p : ℚ_[p]) ^ r * (p : ℚ_[p]) ^ (k - r) by
              rw [← pow_add, Nat.add_sub_of_le hr],
            ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero r hp_ne), one_mul]
        rw [hpow, algebraMap_smul]
        exact L.smul_mem _ hyL
    choose kSeq uSeq hk_gt hu_norm hu_mem using hex_seq
    -- By compactness of `Fin d → ℤ_[p]`, extract a convergent subsequence `uSeq ∘ subseq → uLim`.
    obtain ⟨uLim, -, subseq, hsub_mono, hsub_tendsto⟩ :=
      isCompact_univ.tendsto_subseq (x := uSeq) (fun _ => Set.mem_univ _)
    let xLim : D.Carrier := ∑ j : Fin d, uLim j • (b j : D.Carrier)
    -- Show `xLim ∈ D.divisiblePart L`.
    have hxLim_div : xLim ∈ D.divisiblePart L := by
      intro m
      have hε_pos : (0 : ℝ) < ((p : ℝ) ^ m)⁻¹ :=
        inv_pos.mpr (pow_pos (by exact_mod_cast hp.out.pos) m)
      have hcoord_ev : ∀ j : Fin d, ∀ᶠ r in Filter.atTop,
          ‖uSeq (subseq r) j - uLim j‖ < ((p : ℝ) ^ m)⁻¹ := by
        intro j
        have ht := (tendsto_pi_nhds.mp hsub_tendsto) j
        rw [Metric.tendsto_atTop] at ht
        obtain ⟨R, hR⟩ := ht ((p : ℝ) ^ m)⁻¹ hε_pos
        exact Filter.eventually_atTop.mpr ⟨R, fun r hr => by
          simpa only [dist_eq_norm, Function.comp_apply] using hR r hr⟩
      have hall_ev : ∀ᶠ r in Filter.atTop,
          (∀ j : Fin d, ‖uSeq (subseq r) j - uLim j‖ < ((p : ℝ) ^ m)⁻¹) ∧ m ≤ subseq r := by
        have h1 : ∀ᶠ r in Filter.atTop, ∀ j : Fin d, ‖uSeq (subseq r) j - uLim j‖ < ((p : ℝ) ^ m)⁻¹ :=
          Filter.eventually_all.mpr hcoord_ev
        have h2 : ∀ᶠ r in Filter.atTop, m ≤ subseq r :=
          Filter.eventually_atTop.mpr ⟨m, fun r hr => le_trans hr (hsub_mono.id_le r)⟩
        exact h1.and h2
      obtain ⟨r, hr_dist, hr_m⟩ := hall_ev.exists
      -- Split `p^{-m} • xLim = p^{-m} • (xLim - x_{subseq r}) + p^{-m} • x_{subseq r}`.
      let xSub : D.Carrier := ∑ j : Fin d, uSeq (subseq r) j • (b j : D.Carrier)
      have h1 : ((p : ℚ_[p]) ^ m)⁻¹ • xSub ∈ L :=
        hu_mem (subseq r) m (le_of_lt (lt_of_le_of_lt hr_m (hk_gt (subseq r))))
      have h2 : ((p : ℚ_[p]) ^ m)⁻¹ • (xLim - xSub) ∈ L₀ := by
        have hdiff : xLim - xSub = ∑ j : Fin d, (uLim j - uSeq (subseq r) j) • (b j : D.Carrier) := by
          simp only [xLim, xSub, ← Finset.sum_sub_distrib, sub_smul]
        rw [hdiff, Finset.smul_sum]
        refine Submodule.sum_mem L₀ fun j _ => ?_
        have hnorm_le : ‖((p : ℚ_[p]) ^ m)⁻¹ * ((uLim j - uSeq (subseq r) j : ℤ_[p]) : ℚ_[p])‖ ≤ 1 := by
          rw [norm_mul, norm_inv, norm_pow, Padic.norm_p, inv_pow, inv_inv]
          have hdist : ‖((uLim j - uSeq (subseq r) j : ℤ_[p]) : ℚ_[p])‖ < ((p : ℝ) ^ m)⁻¹ := by
            have hsym : uLim j - uSeq (subseq r) j = -(uSeq (subseq r) j - uLim j) := (neg_sub _ _).symm
            rw [hsym]
            change ‖-(uSeq (subseq r) j - uLim j : ℤ_[p])‖ < _
            rw [norm_neg]
            exact hr_dist j
          have hpm_pos : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast hp.out.pos) m
          calc (p : ℝ) ^ m * ‖((uLim j - uSeq (subseq r) j : ℤ_[p]) : ℚ_[p])‖
              ≤ (p : ℝ) ^ m * ((p : ℝ) ^ m)⁻¹ :=
                  mul_le_mul_of_nonneg_left (le_of_lt hdist) (le_of_lt hpm_pos)
            _ = 1 := mul_inv_cancel₀ (ne_of_gt hpm_pos)
        let w : ℤ_[p] := ⟨((p : ℚ_[p]) ^ m)⁻¹ * ((uLim j - uSeq (subseq r) j : ℤ_[p]) : ℚ_[p]), hnorm_le⟩
        have hterm : ((p : ℚ_[p]) ^ m)⁻¹ • ((uLim j - uSeq (subseq r) j) • (b j : D.Carrier)) =
            w • (b j : D.Carrier) := by
          rw [← algebraMap_smul ℚ_[p] (uLim j - uSeq (subseq r) j), smul_smul, ← algebraMap_smul ℚ_[p] w]
          rfl
        rw [hterm]
        exact L₀.smul_mem w (b j).2
      have hsplit : ((p : ℚ_[p]) ^ m)⁻¹ • xLim =
          ((p : ℚ_[p]) ^ m)⁻¹ • (xLim - xSub) + ((p : ℚ_[p]) ^ m)⁻¹ • xSub := by
        rw [← smul_add, sub_add_cancel]
      rw [hsplit]
      exact L.add_mem (h0L h2) h1
    -- Since `divisiblePart L = ⊥`, we get `xLim = 0`, hence `uLim = 0`.
    have hxLim_zero : xLim = 0 := by
      rw [hdiv, Submodule.mem_bot] at hxLim_div
      exact hxLim_div
    have huLim_zero : ∀ j : Fin d, uLim j = 0 := by
      have hsum0 : ∑ j : Fin d, uLim j • b j = 0 := by
        apply Subtype.ext
        rw [AddSubmonoidClass.coe_finsetSum, ZeroMemClass.coe_zero]
        simpa only [SetLike.val_smul] using hxLim_zero
      exact Fintype.linearIndependent_iff.mp b.linearIndependent uLim hsum0
    -- Contradiction: `uSeq (subseq r) → 0` implies eventually `∀ j, ‖uSeq (subseq r) j‖ < 1`, contradicting `hu_norm`.
    have hlt1 : ∀ᶠ r in Filter.atTop, ∀ j : Fin d, ‖uSeq (subseq r) j‖ < 1 := by
      refine Filter.eventually_all.mpr fun j => ?_
      have ht := (tendsto_pi_nhds.mp hsub_tendsto) j
      rw [huLim_zero j, Metric.tendsto_atTop] at ht
      obtain ⟨R, hR⟩ := ht 1 one_pos
      exact Filter.eventually_atTop.mpr ⟨R, fun r hr => by
        simpa only [_root_.dist_zero_right, Function.comp_apply] using hR r hr⟩
    obtain ⟨r, hr⟩ := hlt1.exists
    obtain ⟨j, hj⟩ := hu_norm (subseq r)
    linarith [hr j]
  -- Deduce `D.IsFullLattice L` from boundedness `L ≤ p^{-N} • L₀` and `L₀ ≤ L`.
  obtain ⟨N, hN⟩ := hbdd
  have hN_fg : (D.scaleLattice (((p : ℚ_[p]) ^ N)⁻¹) L₀).FG :=
    D.scaleLattice_fg _ hL₀.1
  have hNoeth : IsNoetherian ℤ_[p] (D.scaleLattice (((p : ℚ_[p]) ^ N)⁻¹) L₀) :=
    isNoetherian_of_fg_of_noetherian _ hN_fg
  have hL_fg : L.FG := by
    let B := D.scaleLattice (((p : ℚ_[p]) ^ N)⁻¹) L₀
    have hsub : (L.comap B.subtype).FG := IsNoetherian.noetherian _
    have hmap : Submodule.map B.subtype (L.comap B.subtype) = L := by
      rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hN]
    rw [← hmap]
    exact hsub.map _
  refine ⟨hL_fg, ?_⟩
  rw [eq_top_iff, ← hL₀.2]
  exact Submodule.span_mono (fun x hx => h0L hx)

/-! ============================================================================================
## Section 4: Strict Short Exact Additivity (`t_N`, `t_H`) & Quotient Weak Admissibility
============================================================================================ -/

/-- Helper: `finrank (D.gr i) + finrank (D.fil (i + 1)) = finrank (D.fil i)`. -/
lemma finrank_gr_add_finrank_fil {E : FilteredPhiModule p} [FiniteDimensional ℚ_[p] E.Carrier]
    (i : ℕ) :
    Module.finrank ℚ_[p] (E.gr i) + Module.finrank ℚ_[p] (E.fil (i + 1)) =
      Module.finrank ℚ_[p] (E.fil i) := by
  have hadd := Submodule.finrank_quotient_add_finrank ((E.fil (i + 1)).submoduleOf (E.fil i))
  have hsub : Module.finrank ℚ_[p] ((E.fil (i + 1)).submoduleOf (E.fil i)) =
      Module.finrank ℚ_[p] (E.fil (i + 1)) :=
    ({ toFun := fun x => ⟨x.1.1, x.2⟩
       invFun := fun y => ⟨⟨y.1, E.fil_antitone (Nat.le_succ i) y.2⟩, y.2⟩
       left_inv := fun _ => rfl, right_inv := fun _ => rfl
       map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
      ((E.fil (i + 1)).submoduleOf (E.fil i)) ≃ₗ[ℚ_[p]] E.fil (i + 1)).finrank_eq
  rw [hsub] at hadd
  exact hadd

/-- **Additivity of `t_N` in a Strict Short Exact Sequence**:
If `0 → D₁ → D → D₂ → 0` is exact and `det φ ≠ 0`, then `det φ₁ ≠ 0`, `det φ₂ ≠ 0`,
and `t_N(D) = t_N(D₁) + t_N(D₂)`. -/
lemma StrictShortExact.tN_add {D₁ D D₂ : FilteredPhiModule p}
    [FiniteDimensional ℚ_[p] D₁.Carrier] [FiniteDimensional ℚ_[p] D.Carrier]
    [FiniteDimensional ℚ_[p] D₂.Carrier]
    (S : StrictShortExact D₁ D D₂) (hdet : LinearMap.det D.frob ≠ 0) :
    LinearMap.det D₁.frob ≠ 0 ∧ LinearMap.det D₂.frob ≠ 0 ∧ D.tN = D₁.tN + D₂.tN := by
  classical
  let b₁ := Module.finBasis ℚ_[p] D₁.Carrier
  let b₂ := Module.finBasis ℚ_[p] D₂.Carrier
  have hlift : ∀ j, ∃ e : D.Carrier, S.π e = b₂ j := fun j => S.surj (b₂ j)
  choose e₂ he₂ using hlift
  let d₁ := Module.finrank ℚ_[p] D₁.Carrier
  let d₂ := Module.finrank ℚ_[p] D₂.Carrier
  let v : Fin d₁ ⊕ Fin d₂ → D.Carrier := Sum.elim (fun j => S.ι (b₁ j)) e₂
  have hv_li : LinearIndependent ℚ_[p] v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hπ : ∑ j : Fin d₂, c (Sum.inr j) • b₂ j = 0 := by
      have h1 := congrArg S.π hc
      rw [map_zero, map_sum, Fintype.sum_sum_type] at h1
      have hleft : ∑ j : Fin d₁, S.π (c (Sum.inl j) • v (Sum.inl j)) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [map_smul]
        have hker : S.π (S.ι (b₁ j)) = 0 :=
          LinearMap.mem_ker.mp (S.exact ▸ LinearMap.mem_range_self S.ι (b₁ j))
        change c (Sum.inl j) • S.π (S.ι (b₁ j)) = 0
        rw [hker, smul_zero]
      rw [hleft, zero_add] at h1
      simpa only [v, Sum.elim_inr, map_smul, he₂] using h1
    have hc_r : ∀ j : Fin d₂, c (Sum.inr j) = 0 :=
      Fintype.linearIndependent_iff.mp b₂.linearIndependent _ hπ
    have hι : S.ι (∑ j : Fin d₁, c (Sum.inl j) • b₁ j) = 0 := by
      rw [map_sum]
      rw [Fintype.sum_sum_type] at hc
      have hright : ∑ j : Fin d₂, c (Sum.inr j) • v (Sum.inr j) = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [hc_r j, zero_smul]
      rw [hright, add_zero] at hc
      simpa only [v, Sum.elim_inl, map_smul] using hc
    have hc_l : ∀ j : Fin d₁, c (Sum.inl j) = 0 :=
      Fintype.linearIndependent_iff.mp b₁.linearIndependent _ (S.inj (hι.trans (map_zero S.ι).symm))
    rintro (j | j)
    · exact hc_l j
    · exact hc_r j
  have hv_span : ⊤ ≤ Submodule.span ℚ_[p] (Set.range v) := by
    intro x _
    let y : D.Carrier := ∑ j : Fin d₂, b₂.repr (S.π x) j • e₂ j
    have hdiff : x - y ∈ LinearMap.range S.ι := by
      rw [S.exact, LinearMap.mem_ker, map_sub, map_sum]
      have hπy : ∑ j : Fin d₂, S.π (b₂.repr (S.π x) j • e₂ j) = S.π x := by
        simp_rw [map_smul, he₂]
        exact b₂.sum_repr (S.π x)
      rw [hπy, sub_self]
    rcases hdiff with ⟨w, hw⟩
    have hx_eq : x = S.ι w + y := by rw [hw, sub_add_cancel]
    rw [hx_eq]
    refine Submodule.add_mem _ ?_ ?_
    · rw [← b₁.sum_repr w, map_sum]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl j, rfl⟩)
    · refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨Sum.inr j, rfl⟩
  let bD : Module.Basis (Fin d₁ ⊕ Fin d₂) ℚ_[p] D.Carrier := Module.Basis.mk hv_li hv_span
  -- In the basis `bD`, `D.frob` is block upper-triangular with diagonal blocks `M₁` and `M₂`.
  let M : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℚ_[p] := LinearMap.toMatrix bD bD D.frob
  let M₁ : Matrix (Fin d₁) (Fin d₁) ℚ_[p] := LinearMap.toMatrix b₁ b₁ D₁.frob
  let M₂ : Matrix (Fin d₂) (Fin d₂) ℚ_[p] := LinearMap.toMatrix b₂ b₂ D₂.frob
  let B : Matrix (Fin d₁) (Fin d₂) ℚ_[p] := fun i j => M (Sum.inl i) (Sum.inr j)
  have hbD_inl : ∀ l : Fin d₁, bD (Sum.inl l) = S.ι (b₁ l) := fun l => by simp [bD, v]
  have hbD_inr : ∀ l : Fin d₂, bD (Sum.inr l) = e₂ l := fun l => by simp [bD, v]
  have hM_block : M = Matrix.fromBlocks M₁ B 0 M₂ := by
    ext (i | i) (j | j)
    · -- `(inl i, inl j)`
      rw [Matrix.fromBlocks_apply₁₁]
      simp only [M, M₁, LinearMap.toMatrix_apply]
      have h1 : D.frob (bD (Sum.inl j)) = ∑ l : Fin d₁, (b₁.repr (D₁.frob (b₁ j)) l) • bD (Sum.inl l) := by
        rw [hbD_inl j, S.comm_frob_ι]
        conv_lhs => rw [← b₁.sum_repr (D₁.frob (b₁ j))]
        rw [map_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_smul, hbD_inl l]
      rw [h1, map_sum]
      simp [map_smul, Finsupp.single_apply]
    · -- `(inl i, inr j)`
      rw [Matrix.fromBlocks_apply₁₂]
    · -- `(inr i, inl j)`: zero since `D.frob (S.ι (b₁ j)) ∈ range S.ι`.
      rw [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      simp only [M, LinearMap.toMatrix_apply]
      have h1 : D.frob (bD (Sum.inl j)) = ∑ l : Fin d₁, (b₁.repr (D₁.frob (b₁ j)) l) • bD (Sum.inl l) := by
        rw [hbD_inl j, S.comm_frob_ι]
        conv_lhs => rw [← b₁.sum_repr (D₁.frob (b₁ j))]
        rw [map_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_smul, hbD_inl l]
      rw [h1, map_sum]
      simp [map_smul]
    · -- `(inr i, inr j)`: apply `S.π` to `D.frob (e₂ j) = ∑ c • bD`.
      rw [Matrix.fromBlocks_apply₂₂]
      simp only [M, M₂, LinearMap.toMatrix_apply]
      have hsum := bD.sum_repr (D.frob (bD (Sum.inr j)))
      have hπ := congrArg S.π hsum
      rw [map_sum, Fintype.sum_sum_type] at hπ
      have hleft : ∑ l : Fin d₁, S.π ((bD.repr (D.frob (bD (Sum.inr j))) (Sum.inl l)) • bD (Sum.inl l)) = 0 := by
        refine Finset.sum_eq_zero fun l _ => ?_
        rw [map_smul, hbD_inl l]
        have hker : S.π (S.ι (b₁ l)) = 0 :=
          LinearMap.mem_ker.mp (S.exact ▸ LinearMap.mem_range_self S.ι (b₁ l))
        rw [hker, smul_zero]
      rw [hleft, zero_add] at hπ
      have hrhs : S.π (D.frob (bD (Sum.inr j))) = D₂.frob (b₂ j) := by
        rw [hbD_inr j, ← S.comm_frob_π, he₂ j]
      rw [hrhs] at hπ
      have hrepr := congrArg (fun z => b₂.repr z i) hπ.symm
      rw [map_sum] at hrepr
      have hterm : ∀ l : Fin d₂,
          b₂.repr (S.π ((bD.repr (D.frob (bD (Sum.inr j))) (Sum.inr l)) • bD (Sum.inr l))) i =
            if l = i then bD.repr (D.frob (bD (Sum.inr j))) (Sum.inr l) else 0 := by
        intro l
        rw [map_smul, hbD_inr l, he₂ l, map_smul, Module.Basis.repr_self]
        simp [Finsupp.single_apply]
      simp_rw [Finsupp.coe_finsetSum, Finset.sum_apply, hterm] at hrepr
      simpa only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using hrepr.symm
  have hdet_mul : LinearMap.det D.frob = LinearMap.det D₁.frob * LinearMap.det D₂.frob := by
    rw [← LinearMap.det_toMatrix bD, ← LinearMap.det_toMatrix b₁, ← LinearMap.det_toMatrix b₂]
    change M.det = M₁.det * M₂.det
    rw [hM_block, Matrix.det_fromBlocks_zero₂₁]
  have hdet₁ : LinearMap.det D₁.frob ≠ 0 := left_ne_zero_of_mul (hdet_mul ▸ hdet)
  have hdet₂ : LinearMap.det D₂.frob ≠ 0 := right_ne_zero_of_mul (hdet_mul ▸ hdet)
  refine ⟨hdet₁, hdet₂, ?_⟩
  rw [tN, tN, tN, hdet_mul, Padic.valuation_mul hdet₁ hdet₂]

/-- **Additivity of `t_H` in a Strict Short Exact Sequence**:
For any strict short exact sequence `0 → D₁ → D → D₂ → 0`, `t_H(D) = t_H(D₁) + t_H(D₂)`. -/
lemma StrictShortExact.tH_add {D₁ D D₂ : FilteredPhiModule p}
    [FiniteDimensional ℚ_[p] D₁.Carrier] [FiniteDimensional ℚ_[p] D.Carrier]
    [FiniteDimensional ℚ_[p] D₂.Carrier]
    (S : StrictShortExact D₁ D D₂) :
    D.tH = D₁.tH + D₂.tH := by
  -- For each `i`, `finrank (D.fil i) = finrank (D₁.fil i) + finrank (D₂.fil i)` by rank-nullity
  -- on `π|_{D.fil i} : D.fil i → D₂.fil i`.
  have hfil_add : ∀ i : ℕ,
      Module.finrank ℚ_[p] (D.fil i) =
        Module.finrank ℚ_[p] (D₁.fil i) + Module.finrank ℚ_[p] (D₂.fil i) := by
    intro i
    let f : D.fil i →ₗ[ℚ_[p]] D₂.fil i :=
      { toFun := fun x => ⟨S.π x.1, S.strict_π i ▸ ⟨x.1, x.2, rfl⟩⟩
        map_add' := fun x y => Subtype.ext (map_add S.π x.1 y.1)
        map_smul' := fun c x => Subtype.ext (map_smul S.π c x.1) }
    have hf_surj : Function.Surjective f := by
      rintro ⟨y, hy⟩
      rw [← S.strict_π i] at hy
      rcases hy with ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, Subtype.ext rfl⟩
    have hrange : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr hf_surj
    have hker_equiv : D₁.fil i ≃ₗ[ℚ_[p]] LinearMap.ker f := by
      have hι_mem : ∀ w ∈ D₁.fil i, S.ι w ∈ D.fil i := fun w hw => by
        have h : S.ι w ∈ D.fil i ⊓ LinearMap.range S.ι := by
          rw [← S.strict_ι i]; exact ⟨w, hw, rfl⟩
        exact h.1
      have hι_ker : ∀ (w : D₁.fil i), (⟨S.ι w.1, hι_mem w.1 w.2⟩ : D.fil i) ∈ LinearMap.ker f := fun w => by
        rw [LinearMap.mem_ker]
        apply Subtype.ext
        exact LinearMap.mem_ker.mp (S.exact ▸ LinearMap.mem_range_self S.ι w.1)
      refine LinearEquiv.ofBijective
        ({ toFun := fun w => ⟨⟨S.ι w.1, hι_mem w.1 w.2⟩, hι_ker w⟩
           map_add' := fun x y => Subtype.ext (Subtype.ext (map_add S.ι x.1 y.1))
           map_smul' := fun c x => Subtype.ext (Subtype.ext (map_smul S.ι c x.1)) } :
          D₁.fil i →ₗ[ℚ_[p]] LinearMap.ker f)
        ⟨?_, ?_⟩
      · intro x y hxy
        exact Subtype.ext (S.inj (congrArg (fun z => z.1.1) hxy))
      · rintro ⟨⟨x, hxFil⟩, hxKer⟩
        have hxRange : x ∈ D.fil i ⊓ LinearMap.range S.ι := by
          refine ⟨hxFil, ?_⟩
          rw [S.exact]
          exact congrArg Subtype.val hxKer
        rw [← S.strict_ι i] at hxRange
        rcases hxRange with ⟨w, hw, rfl⟩
        exact ⟨⟨w, hw⟩, Subtype.ext (Subtype.ext rfl)⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker f
    rw [hrange, finrank_top, ← hker_equiv.finrank_eq] at hrn
    omega
  -- Deduce `finrank (D.gr i) = finrank (D₁.gr i) + finrank (D₂.gr i)` for each `i`.
  have hgr_add : ∀ i : ℕ,
      Module.finrank ℚ_[p] (D.gr i) =
        Module.finrank ℚ_[p] (D₁.gr i) + Module.finrank ℚ_[p] (D₂.gr i) := by
    intro i
    have hD := finrank_gr_add_finrank_fil (E := D) i
    have hD₁ := finrank_gr_add_finrank_fil (E := D₁) i
    have hD₂ := finrank_gr_add_finrank_fil (E := D₂) i
    have hi := hfil_add i
    have hi1 := hfil_add (i + 1)
    omega
  rw [tH, tH, tH, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hgr_add i, mul_add]

/-- **Lattice Inequality (`ℒ(M) ≤ M` ⟹ `t_H(D) ≤ t_N(D)`)**:
If `D` has `det φ ≠ 0` and admits a full lattice `M` with `ℒ(M) ≤ M`, then `t_H(D) ≤ t_N(D)`. -/
lemma tH_le_tN_of_laffailleOp_le [FiniteDimensional ℚ_[p] D.Carrier]
    (hdet : LinearMap.det D.frob ≠ 0)
    {M : Submodule ℤ_[p] D.Carrier} (hM : D.IsFullLattice M)
    (hle : D.laffailleOp M ≤ M) :
    (D.tH : ℤ) ≤ D.tN := by
  classical
  obtain ⟨B⟩ := D.exists_adaptedBasis hM.1
  let bQ : Module.Basis (Fin B.rank) ℚ_[p] D.Carrier := B.toQpBasis hM
  let v : Fin B.rank → D.Carrier := fun j => ((p : ℚ_[p]) ^ (B.weight j))⁻¹ • D.frob (B.basis j)
  have hv_mem : ∀ j, v j ∈ M := fun j =>
    hle (B.laffailleOp_eq_span.symm ▸ Submodule.subset_span ⟨j, rfl⟩)
  let A : Matrix (Fin B.rank) (Fin B.rank) ℤ_[p] :=
    fun k j => B.basis.repr ⟨v j, hv_mem j⟩ k
  let diag : D.Carrier →ₗ[ℚ_[p]] D.Carrier :=
    bQ.constr ℚ_[p] (fun j => ((p : ℚ_[p]) ^ (B.weight j))⁻¹ • bQ j)
  let ψ : D.Carrier →ₗ[ℚ_[p]] D.Carrier := D.frob.comp diag
  have hψ_apply : ∀ j, ψ (bQ j) = v j := by
    intro j
    simp only [ψ, LinearMap.comp_apply, diag, Module.Basis.constr_basis, map_smul, v]
    dsimp only [bQ]; rw [AdaptedBasis.toQpBasis_apply]
  have hmat : A.map (algebraMap ℤ_[p] ℚ_[p]) = LinearMap.toMatrix bQ bQ ψ := by
    ext k j
    simp only [Matrix.map_apply, LinearMap.toMatrix_apply, hψ_apply]
    have hv_eq : v j = ∑ l, (algebraMap ℤ_[p] ℚ_[p] (A l j)) • bQ l := by
      have h1 : (⟨v j, hv_mem j⟩ : M) = ∑ l, A l j • B.basis l := (B.basis.sum_repr ⟨v j, hv_mem j⟩).symm
      have hcoe := congrArg Subtype.val h1
      rw [AddSubmonoidClass.coe_finsetSum] at hcoe
      simpa only [SetLike.val_smul, algebraMap_smul, bQ, AdaptedBasis.toQpBasis_apply] using hcoe
    rw [hv_eq, map_sum]
    simp [map_smul, Finsupp.single_apply]
  have hdet_diag : LinearMap.det diag = ((p : ℚ_[p]) ^ D.tH)⁻¹ := by
    rw [← LinearMap.det_toMatrix bQ]
    have hdiag_mat : LinearMap.toMatrix bQ bQ diag =
        Matrix.diagonal (fun j : Fin B.rank => ((p : ℚ_[p]) ^ (B.weight j))⁻¹) := by
      ext k j
      simp only [LinearMap.toMatrix_apply, diag, Module.Basis.constr_basis, map_smul,
        Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
        Matrix.diagonal_apply]
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [hkj, eq_comm]
    rw [hdiag_mat, Matrix.det_diagonal, Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum,
      B.sum_weight_eq_tH hM]
  have hdet_A : algebraMap ℤ_[p] ℚ_[p] A.det = LinearMap.det D.frob * ((p : ℚ_[p]) ^ D.tH)⁻¹ := by
    rw [RingHom.map_det]
    change (A.map (algebraMap ℤ_[p] ℚ_[p])).det = _
    rw [hmat, LinearMap.det_toMatrix, LinearMap.det_comp, hdet_diag]
  have hp_pow_ne : ((p : ℚ_[p]) ^ D.tH)⁻¹ ≠ 0 :=
    inv_ne_zero (pow_ne_zero D.tH (Nat.cast_ne_zero.mpr hp.out.ne_zero))
  have hval_nonneg : 0 ≤ Padic.valuation (algebraMap ℤ_[p] ℚ_[p] A.det) :=
    padic_val_zp_nonneg A.det
  rw [hdet_A, Padic.valuation_mul hdet hp_pow_ne, Padic.valuation_inv,
    Padic.valuation_pow (p : ℚ_[p]) D.tH, Padic.valuation_p] at hval_nonneg
  change 0 ≤ D.tN + -((D.tH : ℤ) * 1) at hval_nonneg
  omega

/-- If `D` is weakly admissible and `W` is a `φ`-stable subspace with `t_N(W) = t_H(W)`,
then both `D.restrict W hW` and `D.quotient W hW` are weakly admissible. -/
lemma isWeaklyAdmissible_restrict_and_quotient [FiniteDimensional ℚ_[p] D.Carrier]
    (hwa : D.IsWeaklyAdmissible)
    (W : Submodule ℚ_[p] D.Carrier) (hW : Submodule.map D.frob W ≤ W)
    (htW : (D.restrict W hW).tN = ((D.restrict W hW).tH : ℤ)) :
    (D.restrict W hW).IsWeaklyAdmissible ∧ (D.quotient W hW).IsWeaklyAdmissible := by
  let S := D.strictShortExact_restrict_quotient W hW
  obtain ⟨hdet₁, hdet₂, htN_add⟩ := S.tN_add hwa.1
  have htH_add := S.tH_add
  constructor
  · -- `D.restrict W hW` is weakly admissible.
    refine ⟨hdet₁, htW, fun U hU => ?_⟩
    let U' : Submodule ℚ_[p] D.Carrier := Submodule.map W.subtype U
    have hU' : Submodule.map D.frob U' ≤ U' := by
      rintro _ ⟨_, ⟨x, hxU, rfl⟩, rfl⟩
      exact ⟨(D.restrict W hW).frob x, hU ⟨x, hxU, rfl⟩, rfl⟩
    -- `((D.restrict W hW).restrict U hU)` is isomorphic to `D.restrict U' hU'`.
    let e : ((D.restrict W hW).restrict U hU).Carrier ≃ₗ[ℚ_[p]] (D.restrict U' hU').Carrier :=
      { toFun := fun x => ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y =>
          have hyW : y.1 ∈ W := by rcases y.2 with ⟨x, _, hx⟩; rw [← hx]; exact x.2
          have hyU : (⟨y.1, hyW⟩ : W) ∈ U := by
            rcases y.2 with ⟨x, hxU, hx⟩
            have : (⟨y.1, hyW⟩ : W) = x := Subtype.ext hx.symm
            rwa [this]
          ⟨⟨y.1, hyW⟩, hyU⟩
        left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ => Subtype.ext rfl
        map_add' := fun _ _ => Subtype.ext rfl
        map_smul' := fun _ _ => Subtype.ext rfl }
    have hdet_eq : LinearMap.det ((D.restrict W hW).restrict U hU).frob =
        LinearMap.det (D.restrict U' hU').frob := by
      have hconj : ((D.restrict W hW).restrict U hU).frob =
          e.symm.toLinearMap.comp ((D.restrict U' hU').frob.comp e.toLinearMap) := by
        ext x; rfl
      rw [hconj]
      exact LinearMap.det_conj _ e.symm
    have htN_eq : ((D.restrict W hW).restrict U hU).tN = (D.restrict U' hU').tN := by
      rw [tN, tN, hdet_eq]
    have htH_eq : ((D.restrict W hW).restrict U hU).tH = (D.restrict U' hU').tH := by
      rw [tH, tH]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      have hfil_eq : ∀ k : ℕ, Module.finrank ℚ_[p] (((D.restrict W hW).restrict U hU).fil k) =
          Module.finrank ℚ_[p] ((D.restrict U' hU').fil k) := fun k =>
        ({ toFun := fun x => ⟨e x.1, x.2⟩
           invFun := fun y => ⟨e.symm y.1, y.2⟩
           left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
           right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
           map_add' := fun _ _ => Subtype.ext (map_add e _ _)
           map_smul' := fun _ _ => Subtype.ext (map_smul e _ _) } :
          ((D.restrict W hW).restrict U hU).fil k ≃ₗ[ℚ_[p]] (D.restrict U' hU').fil k).finrank_eq
      have hstep : ∀ (E : FilteredPhiModule p) [FiniteDimensional ℚ_[p] E.Carrier],
          Module.finrank ℚ_[p] (E.gr i) + Module.finrank ℚ_[p] (E.fil (i + 1)) =
            Module.finrank ℚ_[p] (E.fil i) := by
        intro E _
        have hadd := Submodule.finrank_quotient_add_finrank ((E.fil (i + 1)).submoduleOf (E.fil i))
        have hsub : Module.finrank ℚ_[p] ((E.fil (i + 1)).submoduleOf (E.fil i)) =
            Module.finrank ℚ_[p] (E.fil (i + 1)) :=
          ({ toFun := fun x => ⟨x.1.1, x.2⟩
             invFun := fun y => ⟨⟨y.1, E.fil_antitone (Nat.le_succ i) y.2⟩, y.2⟩
             left_inv := fun _ => rfl, right_inv := fun _ => rfl
             map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
            ((E.fil (i + 1)).submoduleOf (E.fil i)) ≃ₗ[ℚ_[p]] E.fil (i + 1)).finrank_eq
        rw [hsub] at hadd
        exact hadd
      have h1 := hstep ((D.restrict W hW).restrict U hU)
      have h2 := hstep (D.restrict U' hU')
      have hf1 := hfil_eq i
      have hf2 := hfil_eq (i + 1)
      omega
    rw [htH_eq, htN_eq]
    exact hwa.2.2 U' hU'
  · -- `D.quotient W hW` is weakly admissible.
    refine ⟨hdet₂, by have := hwa.2.1; omega, fun U hU => ?_⟩
    -- Pull `U` back to `U' = W.mkQ⁻¹(U) ⊂ D`: `0 → D|_W → D|_{U'} → (D/W)|_U → 0` is strict short exact.
    let U' : Submodule ℚ_[p] D.Carrier := U.comap W.mkQ
    have hWU' : W ≤ U' := fun x hx => by
      change W.mkQ x ∈ U
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).mpr hx]
      exact U.zero_mem
    have hU' : Submodule.map D.frob U' ≤ U' := by
      rintro _ ⟨x, hxU', rfl⟩
      change W.mkQ (D.frob x) ∈ U
      have hcomm : W.mkQ (D.frob x) = (D.quotient W hW).frob (W.mkQ x) := rfl
      rw [hcomm]
      exact hU ⟨W.mkQ x, hxU', rfl⟩
    let S_U : StrictShortExact (D.restrict W hW) (D.restrict U' hU') ((D.quotient W hW).restrict U hU) :=
      { ι := Submodule.inclusion hWU'
        π := { toFun := fun x => ⟨W.mkQ x.1, x.2⟩
               map_add' := fun x y => Subtype.ext (map_add W.mkQ x.1 y.1)
               map_smul' := fun c x => Subtype.ext (map_smul W.mkQ c x.1) }
        inj := Submodule.inclusion_injective hWU'
        surj := by
          rintro ⟨y, hy⟩
          obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective W y
          exact ⟨⟨x, hy⟩, Subtype.ext rfl⟩
        exact := by
          ext ⟨x, hxU'⟩
          simp only [LinearMap.mem_range, LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk,
            Subtype.ext_iff, ZeroMemClass.coe_zero, Submodule.coe_inclusion]
          constructor
          · rintro ⟨⟨w, hw⟩, rfl⟩
            exact (Submodule.Quotient.mk_eq_zero W).mpr hw
          · intro h0
            have hw : x ∈ W := (Submodule.Quotient.mk_eq_zero W).mp h0
            exact ⟨⟨x, hw⟩, rfl⟩
        comm_frob_ι _ := Subtype.ext rfl
        comm_frob_π _ := Subtype.ext rfl
        strict_ι i := by
          ext ⟨x, hxU'⟩
          simp only [Submodule.mem_map, Submodule.mem_inf, LinearMap.mem_range, Subtype.ext_iff,
            Submodule.coe_inclusion]
          constructor
          · rintro ⟨⟨w, hw⟩, hwFil, rfl⟩
            exact ⟨hwFil, ⟨⟨w, hw⟩, rfl⟩⟩
          · rintro ⟨hxFil, ⟨⟨w, hw⟩, rfl⟩⟩
            exact ⟨⟨w, hw⟩, hxFil, rfl⟩
        strict_π i := by
          ext ⟨y, hyU⟩
          simp only [Submodule.mem_map, LinearMap.coe_mk, AddHom.coe_mk, Subtype.ext_iff]
          constructor
          · rintro ⟨⟨x, hxU'⟩, hxFil, rfl⟩
            exact ⟨x, hxFil, rfl⟩
          · rintro ⟨x, hxFil, rfl⟩
            exact ⟨⟨x, hyU⟩, hxFil, rfl⟩ }
    -- Note `det (D.restrict U' hU').frob ≠ 0` since `D.frob` is injective.
    have hdet_U' : LinearMap.det (D.restrict U' hU').frob ≠ 0 := by
      intro h0
      rw [LinearMap.det_eq_zero_iff_ker_ne_bot] at h0
      obtain ⟨⟨x, _⟩, hx_ker, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
      have hfx : D.frob x = 0 := congrArg Subtype.val hx_ker
      have hx0 : x ≠ 0 := fun h => hx_ne (Subtype.ext h)
      have hkerD : LinearMap.ker D.frob ≠ ⊥ := by
        intro hbot
        have : x ∈ LinearMap.ker D.frob := hfx
        rw [hbot, Submodule.mem_bot] at this
        exact hx0 this
      exact hwa.1 (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hkerD)
    obtain ⟨_, _, htN_U⟩ := S_U.tN_add hdet_U'
    have htH_U := S_U.tH_add
    have hwa_U' := hwa.2.2 U' hU'
    omega

/-! ============================================================================================
## Section 5: Main Theorem — General-Rank Laffaille Existence & Boundedness
============================================================================================ -/

/-- **General-Rank Laffaille Existence Theorem (Laffaille 1980, Theorem 3.2)**:
Every finite-dimensional weakly admissible `FilteredPhiModule p` over `ℚ_[p]` (of arbitrary
rank `d = dim_{ℚ_p} D ≥ 0`) admits a strongly divisible full `ℤ_[p]`-lattice `M ⊂ D`.
No `bounded_chain` assumption is made. -/
theorem exists_stronglyDivisible_of_isWeaklyAdmissible
    (D : FilteredPhiModule p) [FiniteDimensional ℚ_[p] D.Carrier]
    (hdet : LinearMap.det D.frob ≠ 0)
    (hwa : D.IsWeaklyAdmissible) :
    ∃ M : Submodule ℤ_[p] D.Carrier, D.IsFullLattice M ∧ D.IsStronglyDivisibleLat M := by
  have _ := hdet
  -- Strong induction on `n = Module.finrank ℚ_[p] D.Carrier`.
  suffices hind : ∀ n : ℕ, ∀ (E : FilteredPhiModule p) [FiniteDimensional ℚ_[p] E.Carrier],
      Module.finrank ℚ_[p] E.Carrier = n → E.IsWeaklyAdmissible →
      ∃ M : Submodule ℤ_[p] E.Carrier, E.IsStronglyDivisibleLat M by
    obtain ⟨M, hM⟩ := hind (Module.finrank ℚ_[p] D.Carrier) D rfl hwa
    exact ⟨M, hM.1, hM⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro E _ hdim hwaE
    by_cases hn0 : n = 0
    · -- Base case `dim E = 0`: `M = ⊥` is strongly divisible.
      subst hn0
      have hsub : Subsingleton E.Carrier :=
        Module.finrank_zero_iff.mp hdim
      refine ⟨⊥, ⟨Submodule.fg_bot, ?_⟩, ?_⟩
      · rw [eq_top_iff]
        intro x _
        rw [Subsingleton.elim x 0]
        exact Submodule.zero_mem _
      · rw [eq_bot_iff]
        intro x _
        rw [Subsingleton.elim x 0]
        exact Submodule.zero_mem _
    · -- Inductive step `n ≥ 1`: apply the Defect Minimization Dichotomy.
      rcases E.stronglyDivisible_or_exists_proper_laffailleStable hwaE.1 hwaE.2.1 with
        ⟨M, hM⟩ | ⟨L, L₀, hL₀, h0L, hL_ne_top, hL_stab⟩
      · exact ⟨M, hM⟩
      · -- Look at the divisible part `V' = E.divisiblePart L`.
        let V' := E.divisiblePart L
        have hV'_frob : Submodule.map E.frob V' ≤ V' := E.divisiblePart_frob_stable hL_stab
        by_cases hV'_bot : V' = ⊥
        · -- Subcase A: `V' = ⊥` ⟹ by compactness `L` is a full lattice with `ℒ(L) ≤ L`.
          have hL_full : E.IsFullLattice L :=
            E.isFullLattice_of_divisiblePart_eq_bot hL₀ h0L hV'_bot
          exact ⟨L, E.isStronglyDivisible_of_le hwaE.1 hwaE.2.1 hL_full hL_stab⟩
        · -- Subcase B: `V' ≠ ⊥` and `V' ≠ ⊤` (since `V' ≤ L ≠ ⊤`).
          have hV'_ne_top : V' ≠ ⊤ := by
            intro htop
            apply hL_ne_top
            rw [eq_top_iff]
            intro x _
            have hxV : x ∈ V' := htop.symm ▸ Submodule.mem_top
            exact E.divisiblePart_le hxV
          -- Form the quotient `E₂ = E / V'` and image `L₂ = π(L) ⊂ E₂`.
          let E₂ := E.quotient V' hV'_frob
          let πZp : E.Carrier →ₗ[ℤ_[p]] E₂.Carrier := V'.mkQ.restrictScalars ℤ_[p]
          let L₂ : Submodule ℤ_[p] E₂.Carrier := Submodule.map πZp L
          let L₂₀ : Submodule ℤ_[p] E₂.Carrier := Submodule.map πZp L₀
          have hL₂₀_full : E₂.IsFullLattice L₂₀ := by
            refine ⟨hL₀.1.map πZp, ?_⟩
            rw [eq_top_iff]
            intro y _
            obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective V' y
            have hx : x ∈ Submodule.span ℚ_[p] (L₀ : Set E.Carrier) := by
              rw [hL₀.2]; exact Submodule.mem_top
            refine Submodule.span_induction
              (p := fun z _ => V'.mkQ z ∈ Submodule.span ℚ_[p] (L₂₀ : Set E₂.Carrier))
              (fun z hz => Submodule.subset_span ⟨z, hz, rfl⟩)
              (by rw [map_zero]; exact Submodule.zero_mem _)
              (fun _ _ _ _ h₁ h₂ => by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
              (fun q _ _ hz => by rw [map_smul]; exact Submodule.smul_mem _ q hz) hx
          have h0L₂ : L₂₀ ≤ L₂ := Submodule.map_mono h0L
          -- Show `E₂.divisiblePart L₂ = ⊥`.
          have hdiv₂ : E₂.divisiblePart L₂ = ⊥ := by
            rw [eq_bot_iff]
            intro y hy
            obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective V' y
            have hx_div : x ∈ V' := by
              intro m
              have hm : ((p : ℚ_[p]) ^ m)⁻¹ • V'.mkQ x ∈ L₂ := hy m
              rcases hm with ⟨z, hzL, hz_eq⟩
              change V'.mkQ z = ((p : ℚ_[p]) ^ m)⁻¹ • V'.mkQ x at hz_eq
              have hdiff : ((p : ℚ_[p]) ^ m)⁻¹ • x - z ∈ V' := by
                rw [← Submodule.Quotient.mk_eq_zero V', ← Submodule.mkQ_apply, map_sub,
                  map_smul, hz_eq, sub_self]
              have hadd : ((p : ℚ_[p]) ^ m)⁻¹ • x = (((p : ℚ_[p]) ^ m)⁻¹ • x - z) + z :=
                (sub_add_cancel _ _).symm
              rw [hadd]
              exact L.add_mem (E.divisiblePart_le hdiff) hzL
            exact (Submodule.Quotient.mk_eq_zero V').mpr hx_div
          -- By compactness on `E₂`, `L₂` is a full lattice.
          have hL₂_full : E₂.IsFullLattice L₂ :=
            E₂.isFullLattice_of_divisiblePart_eq_bot hL₂₀_full h0L₂ hdiv₂
          -- Show `E₂.laffailleOp L₂ ≤ L₂`.
          have hL₂_stab : E₂.laffailleOp L₂ ≤ L₂ := by
            rw [laffailleOp]
            refine iSup_le fun i => ?_
            rintro _ ⟨y, ⟨hyL₂, hyFil⟩, rfl⟩
            rcases hyL₂ with ⟨x₁, hx₁L, rfl⟩
            rcases hyFil with ⟨x₂, hx₂Fil, hx₂_eq⟩
            change V'.mkQ x₂ = V'.mkQ x₁ at hx₂_eq
            have hdiff : x₂ - x₁ ∈ V' := by
              rw [← Submodule.Quotient.mk_eq_zero V', ← Submodule.mkQ_apply, map_sub, hx₂_eq, sub_self]
            have hx₂L : x₂ ∈ L := by
              have : x₂ = (x₂ - x₁) + x₁ := (sub_add_cancel x₂ x₁).symm
              rw [this]
              exact L.add_mem (E.divisiblePart_le hdiff) hx₁L
            have hdiv_mem : E.divFrobMap i.1 x₂ ∈ L := by
              apply hL_stab
              rw [laffailleOp]
              exact Submodule.mem_iSup_of_mem i ⟨x₂, ⟨hx₂L, hx₂Fil⟩, rfl⟩
            refine ⟨E.divFrobMap i.1 x₂, hdiv_mem, ?_⟩
            change V'.mkQ (((p : ℚ_[p]) ^ i.1)⁻¹ • E.frob x₂) =
              ((p : ℚ_[p]) ^ i.1)⁻¹ • E₂.frob (V'.mkQ x₁)
            rw [← hx₂_eq, map_smul]
            rfl
          -- Deduce `t_H(E₂) ≤ t_N(E₂)`, hence `t_N(V') = t_H(V')`.
          let S := E.strictShortExact_restrict_quotient V' hV'_frob
          obtain ⟨hdet₁, hdet₂, htN_add⟩ := S.tN_add hwaE.1
          have htH_add := S.tH_add
          have htH₂_le : (E₂.tH : ℤ) ≤ E₂.tN :=
            E₂.tH_le_tN_of_laffailleOp_le hdet₂ hL₂_full hL₂_stab
          have htH₁_le : ((E.restrict V' hV'_frob).tH : ℤ) ≤ (E.restrict V' hV'_frob).tN :=
            hwaE.2.2 V' hV'_frob
          have htV' : (E.restrict V' hV'_frob).tN = ((E.restrict V' hV'_frob).tH : ℤ) := by
            have := hwaE.2.1
            dsimp only [E₂] at htH₂_le
            omega
          -- Both `E₁ = E.restrict V'` and `E₂ = E.quotient V'` are weakly admissible of strictly smaller dim.
          obtain ⟨hwa₁, hwa₂⟩ := E.isWeaklyAdmissible_restrict_and_quotient hwaE V' hV'_frob htV'
          have hdim_add := Submodule.finrank_quotient_add_finrank V'
          have hdim₁_pos : 0 < Module.finrank ℚ_[p] V' :=
            Module.finrank_pos_iff_exists_ne_zero.mpr (by
              obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV'_bot
              exact ⟨⟨v, hv⟩, fun h => hv0 (congrArg Subtype.val h)⟩)
          have hdim₁_lt : Module.finrank ℚ_[p] (E.restrict V' hV'_frob).Carrier < n := by
            change Module.finrank ℚ_[p] V' < n
            have hle : Module.finrank ℚ_[p] V' ≤ n := hdim ▸ Submodule.finrank_le V'
            have hne : Module.finrank ℚ_[p] V' ≠ n := by
              intro heq
              exact hV'_ne_top (Submodule.eq_top_of_finrank_eq (heq.trans hdim.symm))
            omega
          have hdim₂_lt : Module.finrank ℚ_[p] E₂.Carrier < n := by
            change Module.finrank ℚ_[p] (E.Carrier ⧸ V') < n
            omega
          obtain ⟨M₁, hM₁⟩ := ih _ hdim₁_lt (E.restrict V' hV'_frob) rfl hwa₁
          obtain ⟨M₂, hM₂⟩ := ih _ hdim₂_lt E₂ rfl hwa₂
          exact S.exists_stronglyDivisible hM₁ hM₂

/-- **General-Rank Laffaille Boundedness**:
In any finite-dimensional weakly admissible `FilteredPhiModule p`, the ascending Laffaille chain
`M_{k+1} = M_k + ℒ(M_k)` starting from any full lattice `M₀` is bounded above by a full
lattice `N` (namely a rescaled strongly divisible lattice). -/
theorem laffailleChain_bounded_of_isWeaklyAdmissible
    (D : FilteredPhiModule p) [FiniteDimensional ℚ_[p] D.Carrier]
    (hwa : D.IsWeaklyAdmissible)
    {M₀ : Submodule ℤ_[p] D.Carrier} (hM₀ : D.IsFullLattice M₀) :
    ∃ N : Submodule ℤ_[p] D.Carrier, D.IsFullLattice N ∧ ∀ k : ℕ, D.laffailleChain M₀ k ≤ N := by
  obtain ⟨L, hL_full, hL_sd⟩ := D.exists_stronglyDivisible_of_isWeaklyAdmissible hwa.1 hwa
  obtain ⟨c, hc⟩ := D.exists_pow_p_scale_le hM₀.1 hL_full
  have hpc_ne : ((p : ℚ_[p]) ^ c)⁻¹ ≠ 0 :=
    inv_ne_zero (pow_ne_zero c (Nat.cast_ne_zero.mpr hp.out.ne_zero))
  let N := D.scaleLattice (((p : ℚ_[p]) ^ c)⁻¹) L
  have hN_full : D.IsFullLattice N := IsFullLattice.scale D hL_full hpc_ne
  have h0N : M₀ ≤ N := by
    intro x hx
    refine ⟨(p : ℚ_[p]) ^ c • x, hc ⟨x, hx, rfl⟩, ?_⟩
    change ((p : ℚ_[p]) ^ c)⁻¹ • ((p : ℚ_[p]) ^ c • x) = x
    rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero c (Nat.cast_ne_zero.mpr hp.out.ne_zero)), one_smul]
  have hN_stab : D.laffailleOp N ≤ N := by
    rw [D.laffailleOp_scale hpc_ne L, hL_sd.2]
  exact ⟨N, hN_full, D.laffailleChain_le_of_stable h0N hN_stab⟩

end FilteredPhiModule

/-! ============================================================================================
## Section 6: Direct Bridge to `D_cris(ρ)` (Arbitrary Finite Dimension)
============================================================================================ -/

section DcrisBridge

variable {p : ℕ} [hp : ThePrime p]
variable {Γ : Type*} [Group Γ] [OverGp Γ p]
variable {T : Type*} [AddCommGroup T] [Module ℤ_[p] T]

/-- **General-Rank Strongly Divisible Lattice Existence in `D_cris(ρ)`**:
Every finite-dimensional weakly admissible `D_cris(ρ)` with Hodge–Tate weights in `[0, p - 2]`
admits a finitely generated strongly divisible lattice `M ⊂ D_cris(ρ)` satisfying
`IsStronglyDivisible (p := p) ρ (toCoeffSubmodule ρ M)` (and hence `hM.toFLModule`,
`hM.isSaturated_of_isIntegral`, and `hM.modPow_gr_projective`). -/
theorem Dcris.exists_isStronglyDivisible_of_isWeaklyAdmissible (ρ : Representation ℤ_[p] Γ T)
    (hfil_zero : Dcris.hodgeFil (p := p) ρ 0 = ⊤)
    (hfil_top : Dcris.hodgeFil (p := p) ρ ((p - 1 : ℕ) : ℤ) = ⊥)
    [FiniteDimensional ℚ_[p] (Dcris (p := p) ρ)]
    (hwa : (Dcris.toFilteredPhiModule (p := p) ρ hfil_zero hfil_top).IsWeaklyAdmissible) :
    ∃ M : Submodule ℤ_[p] (Dcris (p := p) ρ),
      IsStronglyDivisible (p := p) ρ (Dcris.toCoeffSubmodule (p := p) ρ M) ∧ M.FG := by
  let D := Dcris.toFilteredPhiModule (p := p) ρ hfil_zero hfil_top
  obtain ⟨M, hM_full, -, hM_eq⟩ := D.exists_stronglyDivisible_of_isWeaklyAdmissible hwa.1 hwa
  exact ⟨M, Dcris.isStronglyDivisible_of_laffailleOp_eq ρ hfil_zero hfil_top M hM_eq, hM_full.1⟩

/-- **General-Rank `D_cris(ρ)` ⟹ Projective `gr^i (M / p^n M)`**:
From any finite-dimensional weakly admissible `D_cris(ρ)` with weights in `[0, p - 2]`,
produces a finitely generated strongly divisible lattice `M` whose mod-`p^n` graded pieces
are projective over `ℤ_[p] / p^n` for all `n, i : ℕ`. -/
theorem Dcris.exists_modPow_gr_projective_of_isWeaklyAdmissible (ρ : Representation ℤ_[p] Γ T)
    (hfil_zero : Dcris.hodgeFil (p := p) ρ 0 = ⊤)
    (hfil_top : Dcris.hodgeFil (p := p) ρ ((p - 1 : ℕ) : ℤ) = ⊥)
    [FiniteDimensional ℚ_[p] (Dcris (p := p) ρ)]
    (hwa : (Dcris.toFilteredPhiModule (p := p) ρ hfil_zero hfil_top).IsWeaklyAdmissible) :
    ∃ (M : Submodule ℤ_[p] (Dcris (p := p) ρ))
      (hL : (Dcris.toFilteredPhiModule (p := p) ρ hfil_zero hfil_top).laffailleOp M = M),
      M.FG ∧
      ∀ (n i : ℕ),
        let hM := Dcris.isStronglyDivisible_of_laffailleOp_eq ρ hfil_zero hfil_top M hL
        Module.Projective (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ n})
          (((hM.toFLModule).modPow
            (fun j x hx => hM.isSaturated_of_isIntegral j (p : ℤ_[p]) x
              (Nat.cast_ne_zero.mpr hp.out.ne_zero) hx) n).gr i) := by
  let D := Dcris.toFilteredPhiModule (p := p) ρ hfil_zero hfil_top
  obtain ⟨M, hM_full, -, hM_eq⟩ := D.exists_stronglyDivisible_of_isWeaklyAdmissible hwa.1 hwa
  exact ⟨M, hM_eq, hM_full.1, fun n i =>
    Dcris.modPow_gr_projective_of_laffailleOp_eq ρ hfil_zero hfil_top M hM_full.1 hM_eq n i⟩

end DcrisBridge

/-! ============================================================================================
## Section 7: Unramified Base-Field Generalization (`K₀ = W(k)[1/p]`, `σ`-Semilinear `φ`)
============================================================================================ -/

/-- A filtered `φ`-module over an unramified base `(O, K₀, σ)` over `(ℤ_[p], ℚ_[p])`:
`D` is a `K₀`-vector space with a decreasing `K₀`-filtration in `[0, p - 2]` and a
`σ`-semilinear Frobenius `φ : D →ₛₗ[σ] D`, where `σ : K₀ ≃+* K₀` fixes `ℚ_[p]` and maps
`O` bijectively onto `O` (as in `K₀ = W(k)[1/p]`, `O = W(k)` for a finite field `k / 𝔽_p`). -/
structure SemilinearFilteredPhiModule (p : ℕ) [hp : ThePrime p]
    (O : Type*) [CommRing O] [Algebra ℤ_[p] O]
    (K₀ : Type*) [Field K₀] [Algebra ℚ_[p] K₀] [Algebra O K₀] [Algebra ℤ_[p] K₀]
    [IsScalarTower ℤ_[p] O K₀] [IsScalarTower ℤ_[p] ℚ_[p] K₀]
    (σ : K₀ ≃+* K₀) where
  σ_fixes_qp : ∀ q : ℚ_[p], σ (algebraMap ℚ_[p] K₀ q) = algebraMap ℚ_[p] K₀ q
  σ_O_mem : ∀ a : O, ∃ b : O, σ (algebraMap O K₀ a) = algebraMap O K₀ b
  σ_O_surj : ∀ a : O, ∃ b : O, σ (algebraMap O K₀ b) = algebraMap O K₀ a
  Carrier : Type*
  [addCommGroup : AddCommGroup Carrier]
  [moduleK0 : Module K₀ Carrier]
  [moduleO : Module O Carrier]
  [moduleQp : Module ℚ_[p] Carrier]
  [moduleZp : Module ℤ_[p] Carrier]
  [towerOK0 : IsScalarTower O K₀ Carrier]
  [towerQpK0 : IsScalarTower ℚ_[p] K₀ Carrier]
  [towerZpQp : IsScalarTower ℤ_[p] ℚ_[p] Carrier]
  [towerZpO : IsScalarTower ℤ_[p] O Carrier]
  fil : ℕ → Submodule K₀ Carrier
  fil_zero : fil 0 = ⊤
  fil_top : fil (p - 1) = ⊥
  fil_antitone : Antitone fil
  frob : Carrier →ₛₗ[σ.toRingHom] Carrier

attribute [instance] SemilinearFilteredPhiModule.addCommGroup SemilinearFilteredPhiModule.moduleK0
  SemilinearFilteredPhiModule.moduleO SemilinearFilteredPhiModule.moduleQp
  SemilinearFilteredPhiModule.moduleZp SemilinearFilteredPhiModule.towerOK0
  SemilinearFilteredPhiModule.towerQpK0 SemilinearFilteredPhiModule.towerZpQp
  SemilinearFilteredPhiModule.towerZpO

namespace SemilinearFilteredPhiModule

variable {p : ℕ} [hp : ThePrime p]
variable {O : Type*} [CommRing O] [Algebra ℤ_[p] O]
variable {K₀ : Type*} [Field K₀] [Algebra ℚ_[p] K₀] [Algebra O K₀] [Algebra ℤ_[p] K₀]
variable [IsScalarTower ℤ_[p] O K₀] [IsScalarTower ℤ_[p] ℚ_[p] K₀]
variable {σ : K₀ ≃+* K₀}
variable (D : SemilinearFilteredPhiModule p O K₀ σ)

/-- Restriction of scalars of a `σ`-semilinear filtered `φ`-module over `K₀` to a `ℚ_[p]`-linear
`FilteredPhiModule p` (using `σ|_{ℚ_[p]} = id`). -/
@[reducible]
def toFilteredPhiModule : FilteredPhiModule p where
  Carrier := D.Carrier
  addCommGroup := inferInstance
  moduleQp := inferInstance
  moduleZp := inferInstance
  isScalarTower := inferInstance
  fil i := (D.fil i).restrictScalars ℚ_[p]
  fil_zero := by ext x; change x ∈ D.fil 0 ↔ True; rw [D.fil_zero]; simp
  fil_top := by ext x; change x ∈ D.fil (p - 1) ↔ x = 0; rw [D.fil_top]; simp
  fil_antitone _ _ h := fun _ hx => D.fil_antitone h hx
  frob :=
    { toFun := D.frob
      map_add' := map_add D.frob
      map_smul' := fun q x => by
        simp only [RingHom.id_apply]
        have h1 : q • x = (algebraMap ℚ_[p] K₀ q) • x := (algebraMap_smul K₀ q x).symm
        rw [h1, map_smulₛₗ]
        change σ (algebraMap ℚ_[p] K₀ q) • D.frob x = q • D.frob x
        rw [D.σ_fixes_qp q, algebraMap_smul] }

/-- A full `O`-lattice in `D`: finitely generated over `O` and spanning `D` over `K₀`. -/
def IsFullOLattice (M : Submodule O D.Carrier) : Prop :=
  M.FG ∧ Submodule.span K₀ (M : Set D.Carrier) = ⊤

/-- The `O`-linear Laffaille operator `ℒ_O(M) = ∑_{i < p - 1} p^{-i} φ(M ∩ Fil^i D)` on
`O`-submodules `M ⊂ D`. Since `σ(O) = O`, the `ℤ_[p]`-submodule `ℒ(M)` is closed
under `O`-scalar multiplication. -/
def laffailleOpO (M : Submodule O D.Carrier) : Submodule O D.Carrier where
  carrier := (D.toFilteredPhiModule.laffailleOp (M.restrictScalars ℤ_[p]) : Set D.Carrier)
  zero_mem' := Submodule.zero_mem _
  add_mem' := Submodule.add_mem _
  smul_mem' a y hy := by
    rw [SetLike.mem_coe, FilteredPhiModule.laffailleOp_eq_span] at hy ⊢
    obtain ⟨b, hb⟩ := D.σ_O_surj a
    refine Submodule.span_induction
      (p := fun z _ => a • z ∈ Submodule.span ℤ_[p]
        (⋃ i : Fin (p - 1),
          { w : D.Carrier |
            ∃ d ∈ M.restrictScalars ℤ_[p], d ∈ D.toFilteredPhiModule.fil i.1 ∧
              w = ((p : ℚ_[p]) ^ i.1)⁻¹ • D.toFilteredPhiModule.frob d }))
      ?_ (by rw [smul_zero]; exact Submodule.zero_mem _)
      (fun _ _ _ _ h₁ h₂ => by rw [smul_add]; exact Submodule.add_mem _ h₁ h₂)
      (fun c z _ hz => by
        have hcomm : a • (c • z) = c • (a • z) := by
          rw [← algebraMap_smul O c z, smul_smul, mul_comm, ← smul_smul, algebraMap_smul]
        rw [hcomm]
        exact Submodule.smul_mem _ c hz) hy
    rintro _ ⟨_, ⟨i, rfl⟩, ⟨d, hdM, hdFil, rfl⟩⟩
    refine Submodule.subset_span (Set.mem_iUnion.mpr ⟨i, ?_⟩)
    refine ⟨b • d, M.smul_mem b hdM, ?_, ?_⟩
    · change b • d ∈ D.fil i.1
      rw [← algebraMap_smul K₀ b]
      exact (D.fil i.1).smul_mem _ hdFil
    · change a • (((p : ℚ_[p]) ^ i.1)⁻¹ • D.frob d) =
        ((p : ℚ_[p]) ^ i.1)⁻¹ • D.frob (b • d)
      rw [← algebraMap_smul K₀ b, map_smulₛₗ]
      change a • (((p : ℚ_[p]) ^ i.1)⁻¹ • D.frob d) =
        ((p : ℚ_[p]) ^ i.1)⁻¹ • (σ (algebraMap O K₀ b) • D.frob d)
      rw [hb, ← algebraMap_smul K₀ a, ← algebraMap_smul K₀ (((p : ℚ_[p]) ^ i.1)⁻¹),
        smul_comm, algebraMap_smul]

lemma laffailleOpO_restrictScalars (M : Submodule O D.Carrier) :
    (D.laffailleOpO M).restrictScalars ℤ_[p] =
      D.toFilteredPhiModule.laffailleOp (M.restrictScalars ℤ_[p]) :=
  rfl

/-- Ascending `O`-Laffaille chain `M_{k+1} = M_k ⊔ ℒ_O(M_k)`. -/
def laffailleChainO (M₀ : Submodule O D.Carrier) : ℕ → Submodule O D.Carrier
  | 0 => M₀
  | k + 1 => laffailleChainO M₀ k ⊔ D.laffailleOpO (laffailleChainO M₀ k)

lemma laffailleChainO_restrictScalars (M₀ : Submodule O D.Carrier) (k : ℕ) :
    (D.laffailleChainO M₀ k).restrictScalars ℤ_[p] =
      D.toFilteredPhiModule.laffailleChain (M₀.restrictScalars ℤ_[p]) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (D.laffailleChainO M₀ k ⊔ D.laffailleOpO (D.laffailleChainO M₀ k)).restrictScalars ℤ_[p] =
      D.toFilteredPhiModule.laffailleChain (M₀.restrictScalars ℤ_[p]) k ⊔
        D.toFilteredPhiModule.laffailleOp (D.toFilteredPhiModule.laffailleChain (M₀.restrictScalars ℤ_[p]) k)
    rw [Submodule.restrictScalars_sup, ih, D.laffailleOpO_restrictScalars, ih]

/-- **Unramified General-Rank Laffaille Existence (`K₀ = W(k)[1/p]`, `f ≥ 1`)**:
If `D` is a finite-dimensional `σ`-semilinear filtered `φ`-module over `(O, K₀, σ)` (with `O`
finite over `ℤ_[p]` and `D` finite-dimensional over `ℚ_[p]`) whose underlying `ℚ_[p]`-filtered
`φ`-module is weakly admissible, then `D` admits a strongly divisible full `O`-lattice
`M : Submodule O D.Carrier` with `ℒ_O(M) = M`. -/
theorem exists_stronglyDivisible_O_lattice
    [FiniteDimensional K₀ D.Carrier] [FiniteDimensional ℚ_[p] D.Carrier]
    [Module.Finite ℤ_[p] O] [IsNoetherianRing O]
    (hO_span : Submodule.span ℚ_[p] ((algebraMap O K₀) '' Set.univ) = ⊤)
    (hwa : D.toFilteredPhiModule.IsWeaklyAdmissible) :
    ∃ M : Submodule O D.Carrier, D.IsFullOLattice M ∧ D.laffailleOpO M = M := by
  classical
  -- Step 1: Construct an initial full `O`-lattice `M₀ = span_O(b)` from a `K₀`-basis `b` of `D`.
  let b := Module.finBasis K₀ D.Carrier
  let M₀ : Submodule O D.Carrier := Submodule.span O (Set.range b)
  have hM₀_O : D.IsFullOLattice M₀ := by
    refine ⟨Submodule.fg_span (Set.finite_range b), ?_⟩
    rw [eq_top_iff]
    intro x _
    rw [← b.sum_repr x]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span (Submodule.subset_span ⟨j, rfl⟩)
  -- `M₀.restrictScalars ℤ_[p]` is a full `ℤ_[p]`-lattice in `D.toFilteredPhiModule`.
  have hM₀_Zp : D.toFilteredPhiModule.IsFullLattice (M₀.restrictScalars ℤ_[p]) := by
    refine ⟨?_, ?_⟩
    · have : Module.Finite O M₀ := Module.Finite.iff_fg.mpr hM₀_O.1
      have : Module.Finite ℤ_[p] M₀ := Module.Finite.trans O M₀
      exact Module.Finite.iff_fg.mp this
    · rw [eq_top_iff]
      intro x _
      rw [← b.sum_repr x]
      refine Submodule.sum_mem _ fun j _ => ?_
      have hc : b.repr x j ∈ Submodule.span ℚ_[p] ((algebraMap O K₀) '' Set.univ) := by
        rw [hO_span]; exact Submodule.mem_top
      refine Submodule.span_induction
        (p := fun c _ => c • b j ∈ Submodule.span ℚ_[p] ((M₀.restrictScalars ℤ_[p] : Submodule ℤ_[p] D.Carrier) : Set D.Carrier))
        ?_ (by rw [zero_smul]; exact Submodule.zero_mem _)
        (fun _ _ _ _ h₁ h₂ => by rw [add_smul]; exact Submodule.add_mem _ h₁ h₂)
        (fun q _ _ hc' => by
          rw [Algebra.smul_def, mul_smul, algebraMap_smul]
          exact Submodule.smul_mem _ q hc') hc
      rintro _ ⟨a, -, rfl⟩
      rw [algebraMap_smul]
      exact Submodule.subset_span (M₀.smul_mem a (Submodule.subset_span ⟨j, rfl⟩))
  -- Step 2: By general-rank boundedness on `D.toFilteredPhiModule`, the `O`-chain is bounded.
  obtain ⟨N, hN_full, hbound⟩ :=
    D.toFilteredPhiModule.laffailleChain_bounded_of_isWeaklyAdmissible hwa hM₀_Zp
  obtain ⟨k₀, hstab, hle0, -, hfg_Zp⟩ :=
    D.toFilteredPhiModule.laffailleChain_stabilizes hN_full.1 hbound
  let M : Submodule O D.Carrier := D.laffailleChainO M₀ k₀
  have hM_Zp_eq : M.restrictScalars ℤ_[p] =
      D.toFilteredPhiModule.laffailleChain (M₀.restrictScalars ℤ_[p]) k₀ :=
    D.laffailleChainO_restrictScalars M₀ k₀
  have hM_full_Zp : D.toFilteredPhiModule.IsFullLattice (M.restrictScalars ℤ_[p]) := by
    rw [hM_Zp_eq]
    refine ⟨hfg_Zp, ?_⟩
    rw [eq_top_iff, ← hM₀_Zp.2]
    exact Submodule.span_mono (fun x hx => hle0 hx)
  have hM_stab_Zp : D.toFilteredPhiModule.laffailleOp (M.restrictScalars ℤ_[p]) ≤
      M.restrictScalars ℤ_[p] := hM_Zp_eq ▸ hstab
  have hM_eq_Zp : D.toFilteredPhiModule.laffailleOp (M.restrictScalars ℤ_[p]) =
      M.restrictScalars ℤ_[p] :=
    D.toFilteredPhiModule.laffailleOp_eq_of_le_of_tN_eq_tH hM_full_Zp hM_stab_Zp hwa.1 hwa.2.1
  refine ⟨M, ⟨?_, ?_⟩, ?_⟩
  · -- `M.FG` over `O` (since `M` is FG over `ℤ_[p]`).
    rcases hM_full_Zp.1 with ⟨s, hs⟩
    refine ⟨s, le_antisymm ?_ ?_⟩
    · rw [Submodule.span_le]
      intro x hx
      have : x ∈ M.restrictScalars ℤ_[p] := hs ▸ Submodule.subset_span hx
      exact this
    · intro x hx
      have hx' : x ∈ Submodule.span ℤ_[p] (s : Set D.Carrier) := hs.symm ▸ hx
      refine Submodule.span_induction
        (p := fun y _ => y ∈ Submodule.span O (s : Set D.Carrier))
        (fun y hy => Submodule.subset_span hy) (Submodule.zero_mem _)
        (fun _ _ _ _ h₁ h₂ => Submodule.add_mem _ h₁ h₂)
        (fun c _ _ hy => by
          rw [← algebraMap_smul O c]
          exact Submodule.smul_mem _ _ hy) hx'
  · -- `span K₀ M = ⊤` (since `M₀ ≤ M`).
    rw [eq_top_iff, ← hM₀_O.2]
    exact Submodule.span_mono (fun x hx => by
      have : x ∈ M.restrictScalars ℤ_[p] := hM_Zp_eq.symm ▸ hle0 hx
      exact this)
  · -- `ℒ_O(M) = M`.
    ext x
    change x ∈ (D.laffailleOpO M).restrictScalars ℤ_[p] ↔ x ∈ M.restrictScalars ℤ_[p]
    rw [D.laffailleOpO_restrictScalars, hM_eq_Zp]

end SemilinearFilteredPhiModule

/-! ============================================================================================
## Section 8: Rank-3 Irreducible Examples (`φ³ = p` & `φ³ = p²`)
============================================================================================ -/

section RankThreeRegressions

variable (p : ℕ) [hp : ThePrime p]

/-- Helper: for `e ∈ {1, 2}`, the companion matrix of `X³ - p^e` on `ℚ_[p]^3` has determinant `p^e`
and no eigenvalues in `ℚ_[p]` (since `3 v_p(λ) = e` is impossible in `ℤ`), hence no nonzero proper
`φ`-stable subspaces. -/
lemma companion3_no_proper_invariant (e : ℕ) (he : e = 1 ∨ e = 2) :
    let mat : Matrix (Fin 3) (Fin 3) ℚ_[p] :=
      !![(0 : ℚ_[p]), 0, (p : ℚ_[p]) ^ e;
         1,           0, 0;
         0,           1, 0]
    let f : (Fin 3 → ℚ_[p]) →ₗ[ℚ_[p]] (Fin 3 → ℚ_[p]) := Matrix.toLin' mat
    LinearMap.det f = (p : ℚ_[p]) ^ e ∧
    ∀ W : Submodule ℚ_[p] (Fin 3 → ℚ_[p]), Submodule.map f W ≤ W → W = ⊥ ∨ W = ⊤ := by
  intro mat f
  have hpe_ne : (p : ℚ_[p]) ^ e ≠ 0 := pow_ne_zero e (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have hdet : LinearMap.det f = (p : ℚ_[p]) ^ e := by
    rw [LinearMap.det_toLin', Matrix.det_fin_three]
    simp [mat]
  -- Helper: `f³ = p^e • id`, and no `l : ℚ_[p]` satisfies `l^3 = p^e`.
  have hno_cube : ∀ l : ℚ_[p], l ^ 3 ≠ (p : ℚ_[p]) ^ e := by
    intro l hl
    have hl_ne : l ≠ 0 := by
      intro h0; rw [h0, zero_pow (by norm_num)] at hl; exact hpe_ne hl.symm
    have hval := congrArg Padic.valuation hl
    rw [Padic.valuation_pow l 3, Padic.valuation_pow (p : ℚ_[p]) e, Padic.valuation_p] at hval
    rcases he with rfl | rfl <;> omega
  have hf3 : ∀ x : Fin 3 → ℚ_[p], f (f (f x)) = (p : ℚ_[p]) ^ e • x := by
    intro x
    ext i
    fin_cases i <;>
      (simp [f, mat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; try ring)
  refine ⟨hdet, fun W hW => ?_⟩
  have hdim_le : Module.finrank ℚ_[p] W ≤ 3 :=
    le_trans (Submodule.finrank_le W) (le_of_eq (Module.finrank_fin_fun ℚ_[p]))
  interval_cases hdimW : Module.finrank ℚ_[p] W
  · left; exact Submodule.finrank_eq_zero.mp hdimW
  · -- `dim W = 1`: `W` is spanned by an eigenvector `v ≠ 0` with `f v = l • v`, so `l^3 = p^e`.
    exfalso
    have hW_nt : Nontrivial W := Module.nontrivial_of_finrank_eq_succ hdimW
    obtain ⟨⟨v, hvW⟩, hv_ne_sub⟩ := exists_ne (0 : W)
    have hv_ne : v ≠ 0 := fun h => hv_ne_sub (Subtype.ext h)
    have hW_span : W = Submodule.span ℚ_[p] {v} :=
      (Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvW))
        (by rw [finrank_span_singleton hv_ne, hdimW])).symm
    have hfv : f v ∈ Submodule.span ℚ_[p] {v} := hW_span ▸ hW ⟨v, hvW, rfl⟩
    rcases Submodule.mem_span_singleton.mp hfv with ⟨l, hl⟩
    have hf3v : f (f (f v)) = l ^ 3 • v := by
      rw [← hl, map_smul, map_smul, ← hl, map_smul, ← hl, smul_smul, smul_smul,
        pow_succ, pow_succ, pow_one]
    have hsub : (l ^ 3 - (p : ℚ_[p]) ^ e) • v = 0 := by
      rw [sub_smul, ← hf3v, hf3 v, sub_self]
    exact hno_cube l (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv_ne))
  · -- `dim W = 2`: `Q = (Fin 3 → ℚ_[p]) ⧸ W` has `dim Q = 1`, so induced `f̄` on `Q` has eigenvalue `l` with `l^3 = p^e`.
    exfalso
    let Q := (Fin 3 → ℚ_[p]) ⧸ W
    have hdimQ : Module.finrank ℚ_[p] Q = 1 := by
      change Module.finrank ℚ_[p] ((Fin 3 → ℚ_[p]) ⧸ W) = 1
      have hadd := Submodule.finrank_quotient_add_finrank W
      have h3 : Module.finrank ℚ_[p] (Fin 3 → ℚ_[p]) = 3 := Module.finrank_fin_fun ℚ_[p]
      omega
    let fQ : Q →ₗ[ℚ_[p]] Q := Submodule.mapQ W W f (fun x hx => hW ⟨x, hx, rfl⟩)
    have hfQ3 : ∀ q : Q, fQ (fQ (fQ q)) = (p : ℚ_[p]) ^ e • q := by
      intro q
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective W q
      change W.mkQ (f (f (f x))) = (p : ℚ_[p]) ^ e • W.mkQ x
      rw [hf3 x, map_smul]
    have hQ_nt : Nontrivial Q := Module.nontrivial_of_finrank_eq_succ hdimQ
    obtain ⟨q, hq_ne⟩ := exists_ne (0 : Q)
    have hQ_span : Submodule.span ℚ_[p] {q} = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hq_ne, hdimQ])
    have hfq : fQ q ∈ Submodule.span ℚ_[p] {q} := hQ_span.symm ▸ Submodule.mem_top
    rcases Submodule.mem_span_singleton.mp hfq with ⟨l, hl⟩
    have hfQ3q : fQ (fQ (fQ q)) = l ^ 3 • q := by
      rw [← hl, map_smul, map_smul, ← hl, map_smul, ← hl, smul_smul, smul_smul,
        pow_succ, pow_succ, pow_one]
    have hsub : (l ^ 3 - (p : ℚ_[p]) ^ e) • q = 0 := by
      rw [sub_smul, ← hfQ3q, hfQ3 q, sub_self]
    exact hno_cube l (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hq_ne))
  · right
    exact Submodule.eq_top_of_finrank_eq (by
      have h3 : Module.finrank ℚ_[p] (Fin 3 → ℚ_[p]) = 3 := Module.finrank_fin_fun ℚ_[p]
      omega)

/-- **Rank-3 Irreducible Filtered `φ`-Module (`φ³ = p`, weights `0, 0, 1`)**:
3-dimensional over `ℚ_[p]` (for any odd prime `p ≥ 3`, i.e., `1 < p - 1`), with `Fil^1 = ℚ_[p] · e₂`
and Frobenius matrix `[[0, 0, p], [1, 0, 0], [0, 1, 0]]`. It is irreducible (`X³ - p` Eisenstein). -/
@[reducible]
def rankThreeIrredFilteredPhi (hp3 : 1 < p - 1) : FilteredPhiModule p where
  Carrier := Fin 3 → ℚ_[p]
  addCommGroup := inferInstance
  moduleQp := inferInstance
  moduleZp := inferInstance
  isScalarTower := inferInstance
  fil i := if i = 0 then ⊤ else if i = 1 then Submodule.span ℚ_[p] {Pi.single 2 1} else ⊥
  fil_zero := by simp
  fil_top := by
    have h0 : p - 1 ≠ 0 := by omega
    have h1 : p - 1 ≠ 1 := by omega
    simp [h0, h1]
  fil_antitone i j hij := by
    by_cases hi0 : i = 0
    · simp [hi0]
    · have hj0 : j ≠ 0 := by omega
      by_cases hj1 : j = 1
      · have hi1 : i = 1 := by omega
        simp [hi1, hj1]
      · simp [hi0, hj0, hj1]
  frob := Matrix.toLin' !![(0 : ℚ_[p]), 0, (p : ℚ_[p]) ^ 1; 1, 0, 0; 0, 1, 0]

/-- `rankThreeIrredFilteredPhi` is irreducible (no nonzero proper `φ`-stable subspace). -/
theorem rankThreeIrredFilteredPhi_irreducible (hp3 : 1 < p - 1)
    (W : Submodule ℚ_[p] (rankThreeIrredFilteredPhi p hp3).Carrier)
    (hW : Submodule.map (rankThreeIrredFilteredPhi p hp3).frob W ≤ W) :
    W = ⊥ ∨ W = ⊤ :=
  (companion3_no_proper_invariant p 1 (Or.inl rfl)).2 W hW

/-- `rankThreeIrredFilteredPhi` is weakly admissible. -/
theorem rankThreeIrredFilteredPhi_isWeaklyAdmissible (hp3 : 1 < p - 1) :
    (rankThreeIrredFilteredPhi p hp3).IsWeaklyAdmissible := by
  let D := rankThreeIrredFilteredPhi p hp3
  change D.IsWeaklyAdmissible
  have hcomp := companion3_no_proper_invariant p 1 (Or.inl rfl)
  have hdet_eq : LinearMap.det D.frob = (p : ℚ_[p]) ^ 1 := hcomp.1
  have hdet_ne : LinearMap.det D.frob ≠ 0 := by
    rw [hdet_eq, pow_one]; exact Nat.cast_ne_zero.mpr hp.out.ne_zero
  have htN_eq : D.tN = 1 := by
    rw [FilteredPhiModule.tN, hdet_eq, pow_one, Padic.valuation_p]
  have he2_ne : (Pi.single 2 (1 : ℚ_[p]) : Fin 3 → ℚ_[p]) ≠ 0 := by
    intro h0; have := congrFun h0 2; simp at this
  have hdim_line : Module.finrank ℚ_[p] (Submodule.span ℚ_[p] {(Pi.single 2 (1 : ℚ_[p]) : Fin 3 → ℚ_[p])}) = 1 :=
    finrank_span_singleton he2_ne
  have hdim_D : Module.finrank ℚ_[p] D.Carrier = 3 := Module.finrank_fin_fun ℚ_[p]
  have htH_eq : D.tH = 1 := by
    have hgr : ∀ i ∈ Finset.range (p - 1),
        i * Module.finrank ℚ_[p] (D.gr i) = if i = 1 then 1 else 0 := by
      intro i _
      have hadd := FilteredPhiModule.finrank_gr_add_finrank_fil (E := D) i
      by_cases hi0 : i = 0
      · subst hi0; simp
      · by_cases hi1 : i = 1
        · subst hi1
          have h1 : Module.finrank ℚ_[p] (D.fil 1) = 1 := by
            have : D.fil 1 = Submodule.span ℚ_[p] {Pi.single 2 1} := by simp [D, rankThreeIrredFilteredPhi]
            rw [this]; exact hdim_line
          have h2 : Module.finrank ℚ_[p] (D.fil (1 + 1)) = 0 := by
            have : D.fil (1 + 1) = ⊥ := by simp [D, rankThreeIrredFilteredPhi]
            rw [this, finrank_bot]
          simp only [↓reduceIte]; omega
        · have h1 : Module.finrank ℚ_[p] (D.fil i) = 0 := by
            have : D.fil i = ⊥ := by simp [D, rankThreeIrredFilteredPhi, hi0, hi1]
            rw [this, finrank_bot]
          have hgr0 : Module.finrank ℚ_[p] (D.gr i) = 0 := by omega
          simp [hi1, hgr0]
    rw [FilteredPhiModule.tH, Finset.sum_congr rfl hgr]
    simp [Finset.mem_range.mpr hp3]
  refine ⟨hdet_ne, by omega, fun W hW => ?_⟩
  rcases hcomp.2 W hW with rfl | rfl
  · -- `W = ⊥`
    have hsub : Subsingleton (D.restrict ⊥ hW).Carrier := inferInstance
    have htH0 : (D.restrict ⊥ hW).tH = 0 := by
      rw [FilteredPhiModule.tH]
      refine Finset.sum_eq_zero fun i _ => ?_
      have : Subsingleton ((D.restrict ⊥ hW).gr i) := inferInstance
      rw [Module.finrank_zero_of_subsingleton, mul_zero]
    have htN0 : (D.restrict ⊥ hW).tN = 0 := by
      rw [FilteredPhiModule.tN, LinearMap.det_eq_one_of_subsingleton, Padic.valuation_one]
    omega
  · -- `W = ⊤`
    let S := D.strictShortExact_restrict_quotient ⊤ hW
    obtain ⟨_, _, htN_add⟩ := S.tN_add hdet_ne
    have htH_add := S.tH_add
    have hQ_sub : Subsingleton (D.quotient ⊤ hW).Carrier :=
      Submodule.Quotient.subsingleton_iff.mpr rfl
    have htH_Q : (D.quotient ⊤ hW).tH = 0 := by
      rw [FilteredPhiModule.tH]
      refine Finset.sum_eq_zero fun i _ => ?_
      have : Subsingleton ((D.quotient ⊤ hW).gr i) := inferInstance
      rw [Module.finrank_zero_of_subsingleton, mul_zero]
    have htN_Q : (D.quotient ⊤ hW).tN = 0 := by
      rw [FilteredPhiModule.tN, LinearMap.det_eq_one_of_subsingleton, Padic.valuation_one]
    omega

/-- **Example 3 (Rank-3 Irreducible, `φ³ = p`)**:
For every odd prime `p ≥ 3`, the irreducible rank-3 crystalline filtered `φ`-module
`rankThreeIrredFilteredPhi` admits a strongly divisible full lattice `M ⊂ ℚ_[p]^3`. -/
theorem rankThreeIrredFilteredPhi_exists_stronglyDivisible (hp3 : 1 < p - 1) :
    ∃ M : Submodule ℤ_[p] (rankThreeIrredFilteredPhi p hp3).Carrier,
      (rankThreeIrredFilteredPhi p hp3).IsFullLattice M ∧
      (rankThreeIrredFilteredPhi p hp3).IsStronglyDivisibleLat M := by
  have hwa := rankThreeIrredFilteredPhi_isWeaklyAdmissible p hp3
  exact (rankThreeIrredFilteredPhi p hp3).exists_stronglyDivisible_of_isWeaklyAdmissible hwa.1 hwa

/-- **Rank-3 Irreducible Filtered `φ`-Module (`φ³ = p²`, weights `0, 1, 1`)**:
3-dimensional over `ℚ_[p]` (for any odd prime `p ≥ 3`), with `Fil^1 = span {e₁, e₂}` (`dim 2`)
and Frobenius matrix `[[0, 0, p²], [1, 0, 0], [0, 1, 0]]`. It is irreducible (`X³ - p²`). -/
@[reducible]
def rankThreeIrredWeightTwoFilteredPhi (hp3 : 1 < p - 1) : FilteredPhiModule p where
  Carrier := Fin 3 → ℚ_[p]
  addCommGroup := inferInstance
  moduleQp := inferInstance
  moduleZp := inferInstance
  isScalarTower := inferInstance
  fil i := if i = 0 then ⊤
    else if i = 1 then Submodule.span ℚ_[p] {Pi.single 1 1, Pi.single 2 1}
    else ⊥
  fil_zero := by simp
  fil_top := by
    have h0 : p - 1 ≠ 0 := by omega
    have h1 : p - 1 ≠ 1 := by omega
    simp [h0, h1]
  fil_antitone i j hij := by
    by_cases hi0 : i = 0
    · simp [hi0]
    · have hj0 : j ≠ 0 := by omega
      by_cases hj1 : j = 1
      · have hi1 : i = 1 := by omega
        simp [hi1, hj1]
      · simp [hi0, hj0, hj1]
  frob := Matrix.toLin' !![(0 : ℚ_[p]), 0, (p : ℚ_[p]) ^ 2; 1, 0, 0; 0, 1, 0]

/-- `rankThreeIrredWeightTwoFilteredPhi` is irreducible (no nonzero proper `φ`-stable subspace). -/
theorem rankThreeIrredWeightTwoFilteredPhi_irreducible (hp3 : 1 < p - 1)
    (W : Submodule ℚ_[p] (rankThreeIrredWeightTwoFilteredPhi p hp3).Carrier)
    (hW : Submodule.map (rankThreeIrredWeightTwoFilteredPhi p hp3).frob W ≤ W) :
    W = ⊥ ∨ W = ⊤ :=
  (companion3_no_proper_invariant p 2 (Or.inr rfl)).2 W hW

/-- `rankThreeIrredWeightTwoFilteredPhi` is weakly admissible. -/
theorem rankThreeIrredWeightTwoFilteredPhi_isWeaklyAdmissible (hp3 : 1 < p - 1) :
    (rankThreeIrredWeightTwoFilteredPhi p hp3).IsWeaklyAdmissible := by
  let D := rankThreeIrredWeightTwoFilteredPhi p hp3
  change D.IsWeaklyAdmissible
  have hcomp := companion3_no_proper_invariant p 2 (Or.inr rfl)
  have hdet_eq : LinearMap.det D.frob = (p : ℚ_[p]) ^ 2 := hcomp.1
  have hdet_ne : LinearMap.det D.frob ≠ 0 := by
    rw [hdet_eq]; exact pow_ne_zero 2 (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have htN_eq : D.tN = 2 := by
    rw [FilteredPhiModule.tN, hdet_eq, Padic.valuation_pow (p : ℚ_[p]) 2, Padic.valuation_p]
    norm_num
  have hdim_plane : Module.finrank ℚ_[p]
      (Submodule.span ℚ_[p] ({Pi.single 1 (1 : ℚ_[p]), Pi.single 2 (1 : ℚ_[p])} : Set (Fin 3 → ℚ_[p]))) = 2 := by
    let v : Fin 2 → (Fin 3 → ℚ_[p]) := ![Pi.single 1 1, Pi.single 2 1]
    have hv_li : LinearIndependent ℚ_[p] v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have h1 := congrFun hc 1
      have h2 := congrFun hc 2
      simp [v, Fin.sum_univ_two] at h1 h2
      intro i; fin_cases i <;> assumption
    have hrange : Set.range v = {Pi.single 1 1, Pi.single 2 1} := by
      ext x; simp [v, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [← hrange, finrank_span_eq_card hv_li, Fintype.card_fin]
  have htH_eq : D.tH = 2 := by
    have hgr : ∀ i ∈ Finset.range (p - 1),
        i * Module.finrank ℚ_[p] (D.gr i) = if i = 1 then 2 else 0 := by
      intro i _
      have hadd := FilteredPhiModule.finrank_gr_add_finrank_fil (E := D) i
      by_cases hi0 : i = 0
      · subst hi0; simp
      · by_cases hi1 : i = 1
        · subst hi1
          have h1 : Module.finrank ℚ_[p] (D.fil 1) = 2 := by
            have : D.fil 1 = Submodule.span ℚ_[p] {Pi.single 1 1, Pi.single 2 1} := by
              simp [D, rankThreeIrredWeightTwoFilteredPhi]
            rw [this]; exact hdim_plane
          have h2 : Module.finrank ℚ_[p] (D.fil (1 + 1)) = 0 := by
            have : D.fil (1 + 1) = ⊥ := by simp [D, rankThreeIrredWeightTwoFilteredPhi]
            rw [this, finrank_bot]
          simp only [↓reduceIte]; omega
        · have h1 : Module.finrank ℚ_[p] (D.fil i) = 0 := by
            have : D.fil i = ⊥ := by simp [D, rankThreeIrredWeightTwoFilteredPhi, hi0, hi1]
            rw [this, finrank_bot]
          have hgr0 : Module.finrank ℚ_[p] (D.gr i) = 0 := by omega
          simp [hi1, hgr0]
    rw [FilteredPhiModule.tH, Finset.sum_congr rfl hgr]
    simp [Finset.mem_range.mpr hp3]
  refine ⟨hdet_ne, by omega, fun W hW => ?_⟩
  rcases hcomp.2 W hW with rfl | rfl
  · have hsub : Subsingleton (D.restrict ⊥ hW).Carrier := inferInstance
    have htH0 : (D.restrict ⊥ hW).tH = 0 := by
      rw [FilteredPhiModule.tH]
      refine Finset.sum_eq_zero fun i _ => ?_
      have : Subsingleton ((D.restrict ⊥ hW).gr i) := inferInstance
      rw [Module.finrank_zero_of_subsingleton, mul_zero]
    have htN0 : (D.restrict ⊥ hW).tN = 0 := by
      rw [FilteredPhiModule.tN, LinearMap.det_eq_one_of_subsingleton, Padic.valuation_one]
    omega
  · let S := D.strictShortExact_restrict_quotient ⊤ hW
    obtain ⟨_, _, htN_add⟩ := S.tN_add hdet_ne
    have htH_add := S.tH_add
    have hQ_sub : Subsingleton (D.quotient ⊤ hW).Carrier :=
      Submodule.Quotient.subsingleton_iff.mpr rfl
    have htH_Q : (D.quotient ⊤ hW).tH = 0 := by
      rw [FilteredPhiModule.tH]
      refine Finset.sum_eq_zero fun i _ => ?_
      have : Subsingleton ((D.quotient ⊤ hW).gr i) := inferInstance
      rw [Module.finrank_zero_of_subsingleton, mul_zero]
    have htN_Q : (D.quotient ⊤ hW).tN = 0 := by
      rw [FilteredPhiModule.tN, LinearMap.det_eq_one_of_subsingleton, Padic.valuation_one]
    omega

/-- **Example 4 (Rank-3 Irreducible, `φ³ = p²`, weights `0, 1, 1`)**:
For every odd prime `p ≥ 3`, the irreducible rank-3 crystalline filtered `φ`-module
`rankThreeIrredWeightTwoFilteredPhi` admits a strongly divisible full lattice `M ⊂ ℚ_[p]^3`. -/
theorem rankThreeIrredWeightTwoFilteredPhi_exists_stronglyDivisible (hp3 : 1 < p - 1) :
    ∃ M : Submodule ℤ_[p] (rankThreeIrredWeightTwoFilteredPhi p hp3).Carrier,
      (rankThreeIrredWeightTwoFilteredPhi p hp3).IsFullLattice M ∧
      (rankThreeIrredWeightTwoFilteredPhi p hp3).IsStronglyDivisibleLat M := by
  have hwa := rankThreeIrredWeightTwoFilteredPhi_isWeaklyAdmissible p hp3
  exact (rankThreeIrredWeightTwoFilteredPhi p hp3).exists_stronglyDivisible_of_isWeaklyAdmissible
    hwa.1 hwa

end RankThreeRegressions

end New.Congruences.FontaineLaffaille
