/-
Copyright (c) 2026 Park Junhu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Park Junhu
-/
import New.Congruences.FontaineLaffaille.StronglyDivisibleLattice
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Laffaille (1980), Theorem 3.2 — Existence of Strongly Divisible Lattices

Formalizes Laffaille's theory of strongly divisible lattices in filtered `φ`-modules over `ℚ_[p]`
with Hodge–Tate weights in `[0, p - 2]`, and bridges directly to `IsStronglyDivisible` on `D_cris(ρ)`:

1. **Abstract Filtered `φ`-Modules & Laffaille Operator**:
   - `FilteredPhiModule p`: finite-dimensional `ℚ_[p]`-vector space with decreasing filtration in
     `[0, p - 2]` and `ℚ_[p]`-linear Frobenius `φ`.
   - `FilteredPhiModule.laffailleOp`: `ℒ(M) = ∑_{i < p - 1} p^{-i} φ(M ∩ Fil^i D)`, with
     monotonicity (`laffailleOp_mono`), scaling (`laffailleOp_scale`, `laffailleOp_scale_p_zpow`),
     and finite generation (`laffailleOp_fg`).

2. **Laffaille Stabilization Theorem**:
   - `FilteredPhiModule.laffailleChain`: ascending chain `M_{k+1} = M_k + ℒ(M_k)`.
   - `FilteredPhiModule.laffailleChain_stabilizes`: any bounded `ℒ`-chain stabilizes in finitely
     many steps by Noetherianity of finitely generated `ℤ_[p]`-submodules, yielding `ℒ(M) ≤ M`.

3. **Adapted Basis & Determinant Equality (`ℒ(M) ≤ M` + `t_N = t_H` ⟹ `ℒ(M) = M`)**:
   - Construction of an adapted `ℤ_[p]`-basis of any full lattice `M ⊂ D` splitting the filtration
     (`FilteredPhiModule.exists_adaptedBasis`).
   - `FilteredPhiModule.laffailleOp_eq_of_le_of_tN_eq_tH`: if `ℒ(M) ≤ M` and `t_N(D) = t_H(D)`,
     then `ℒ(M) = M` (strong divisibility).

4. **Weak Admissibility & Laffaille Existence Theorems**:
   - `FilteredPhiModule.tH`, `FilteredPhiModule.tN`, `FilteredPhiModule.IsWeaklyAdmissible`.
   - Existence for all rank-1 weakly admissible modules (`exists_stronglyDivisible_of_finrank_one`).
   - Closure under strict short exact extensions `0 → D₁ → D → D₂ → 0` (`StrictShortExact.exists_stronglyDivisible`).
   - Existence for all rank-2 weakly admissible modules, including irreducible ones,
     via Hensel's lemma (`exists_stronglyDivisible_of_finrank_two`).
   - General finite-dimensional existence from bounded `ℒ`-orbit (`exists_stronglyDivisible_of_bounded_chain`).

5. **Bridge to `D_cris(ρ)` & `StronglyDivisibleLattice.IsStronglyDivisible`**:
   - `Dcris.toFilteredPhiModule`: equips `D_cris(ρ)` (with weights in `[0, p - 2]`) with a
     `FilteredPhiModule p` structure.
   - `Dcris.isStronglyDivisible_of_laffailleOp_eq`: any `M` with `ℒ(M) = M` satisfies
     `IsStronglyDivisible (p := p) ρ M` (yielding `toFLModule`, `isSaturated_of_isIntegral`,
     and `modPow_gr_projective`).

6. **Concrete Nonzero Examples**:
   - Rank-1 cyclotomic filtered `φ`-module of weight `r < p - 1`.
   - Nontrivial rank-2 irreducible crystalline filtered `φ`-module (`φ^2 - a φ + p^r = 0`).
-/

noncomputable section

set_option synthInstance.maxHeartbeats 80000

namespace New.Congruences.FontaineLaffaille

open New New.Period Submodule Nat

/-! ============================================================================================
## Section 1: Abstract Filtered `φ`-Modules & The Laffaille Operator
============================================================================================ -/

/-- A filtered `φ`-module `(D, Fil• D, φ)` over `ℚ_[p]` with filtration jumps in `[0, p - 2]`. -/
structure FilteredPhiModule (p : ℕ) [hp : ThePrime p] where
  Carrier : Type*
  [addCommGroup : AddCommGroup Carrier]
  [moduleQp : Module ℚ_[p] Carrier]
  [moduleZp : Module ℤ_[p] Carrier]
  [isScalarTower : IsScalarTower ℤ_[p] ℚ_[p] Carrier]
  fil : ℕ → Submodule ℚ_[p] Carrier
  fil_zero : fil 0 = ⊤
  fil_top : fil (p - 1) = ⊥
  fil_antitone : Antitone fil
  frob : Carrier →ₗ[ℚ_[p]] Carrier

attribute [instance] FilteredPhiModule.addCommGroup FilteredPhiModule.moduleQp
  FilteredPhiModule.moduleZp FilteredPhiModule.isScalarTower

namespace FilteredPhiModule

variable {p : ℕ} [hp : ThePrime p] (D : FilteredPhiModule p)

lemma fil_eq_bot_of_ge {i : ℕ} (hi : p - 1 ≤ i) : D.fil i = ⊥ :=
  le_bot_iff.mp ((D.fil_antitone hi).trans_eq D.fil_top)

/-- The `i`-th filtration step viewed as a `ℤ_[p]`-submodule of `D`. -/
def filZp (i : ℕ) : Submodule ℤ_[p] D.Carrier :=
  (D.fil i).restrictScalars ℤ_[p]

/-- The divided Frobenius `d ↦ p^{-i} φ(d)` as a `ℤ_[p]`-linear endomorphism of `D`. -/
def divFrobMap (i : ℕ) : D.Carrier →ₗ[ℤ_[p]] D.Carrier where
  toFun d := ((p : ℚ_[p]) ^ i)⁻¹ • D.frob d
  map_add' x y := by rw [map_add, smul_add]
  map_smul' c x := by
    simp only [RingHom.id_apply]
    have h : c • x = (algebraMap ℤ_[p] ℚ_[p] c) • x := (algebraMap_smul ℚ_[p] c x).symm
    rw [h, map_smul, smul_comm, algebraMap_smul]

/-- **The Laffaille operator** on `ℤ_[p]`-submodules `M ⊂ D`:
`ℒ(M) = ∑_{i = 0}^{p - 2} p^{-i} φ(M ∩ Fil^i D)`. -/
def laffailleOp (M : Submodule ℤ_[p] D.Carrier) : Submodule ℤ_[p] D.Carrier :=
  ⨆ i : Fin (p - 1), Submodule.map (D.divFrobMap i.1) (M ⊓ D.filZp i.1)

/-- Characterization of `laffailleOp M` as a `Submodule.span`, matching
`IsStronglyDivisible.span_divFrob`. -/
lemma laffailleOp_eq_span (M : Submodule ℤ_[p] D.Carrier) :
    D.laffailleOp M =
      Submodule.span ℤ_[p]
        (⋃ i : Fin (p - 1),
          { y : D.Carrier |
            ∃ d ∈ M, d ∈ D.fil i.1 ∧
              y = ((p : ℚ_[p]) ^ i.1)⁻¹ • D.frob d }) := by
  rw [laffailleOp, ← Submodule.iSup_span]
  refine iSup_congr fun i => ?_
  apply le_antisymm
  · rintro _ ⟨d, ⟨hdM, hdFil⟩, rfl⟩
    exact Submodule.subset_span ⟨d, hdM, hdFil, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨d, hdM, hdFil, rfl⟩
    exact ⟨d, ⟨hdM, hdFil⟩, rfl⟩

/-- Monotonicity of the Laffaille operator: `M₁ ≤ M₂ → ℒ(M₁) ≤ ℒ(M₂)`. -/
lemma laffailleOp_mono : Monotone D.laffailleOp := by
  intro M₁ M₂ h
  exact iSup_mono fun i => Submodule.map_mono (inf_le_inf_right _ h)

/-- Scaling a `ℤ_[p]`-submodule `M ⊂ D` by `c : ℚ_[p]`. -/
def scaleLattice (c : ℚ_[p]) (M : Submodule ℤ_[p] D.Carrier) : Submodule ℤ_[p] D.Carrier :=
  Submodule.map
    ({ toFun := fun d => c • d
       map_add' := fun x y => smul_add c x y
       map_smul' := fun a x => by
         simp only [RingHom.id_apply]
         rw [← algebraMap_smul ℚ_[p] a, smul_comm, algebraMap_smul] } :
      D.Carrier →ₗ[ℤ_[p]] D.Carrier) M

lemma mem_scaleLattice {c : ℚ_[p]} {M : Submodule ℤ_[p] D.Carrier} {x : D.Carrier} :
    x ∈ D.scaleLattice c M ↔ ∃ m ∈ M, c • m = x :=
  Iff.rfl

lemma scaleLattice_mono (c : ℚ_[p]) : Monotone (D.scaleLattice c) :=
  fun _ _ h => Submodule.map_mono h

lemma scaleLattice_fg (c : ℚ_[p]) {M : Submodule ℤ_[p] D.Carrier} (hM : M.FG) :
    (D.scaleLattice c M).FG :=
  hM.map _

lemma scaleLattice_mul (c₁ c₂ : ℚ_[p]) (M : Submodule ℤ_[p] D.Carrier) :
    D.scaleLattice (c₁ * c₂) M = D.scaleLattice c₁ (D.scaleLattice c₂ M) := by
  ext x
  simp only [mem_scaleLattice]
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact ⟨c₂ • m, ⟨m, hm, rfl⟩, (mul_smul c₁ c₂ m).symm⟩
  · rintro ⟨_, ⟨m, hm, rfl⟩, rfl⟩
    exact ⟨m, hm, mul_smul c₁ c₂ m⟩

lemma scaleLattice_one (M : Submodule ℤ_[p] D.Carrier) :
    D.scaleLattice 1 M = M := by
  ext x
  simp [mem_scaleLattice]

/-- Scaling equivariance of the Laffaille operator: `ℒ(c • M) = c • ℒ(M)` for `c ≠ 0`. -/
lemma laffailleOp_scale {c : ℚ_[p]} (hc : c ≠ 0) (M : Submodule ℤ_[p] D.Carrier) :
    D.laffailleOp (D.scaleLattice c M) = D.scaleLattice c (D.laffailleOp M) := by
  rw [laffailleOp, laffailleOp, scaleLattice, scaleLattice, Submodule.map_iSup]
  refine iSup_congr fun i => ?_
  ext y
  simp only [Submodule.mem_map, Submodule.mem_inf, LinearMap.coe_mk, AddHom.coe_mk]
  constructor
  · rintro ⟨_, ⟨⟨m, hmM, rfl⟩, hcmFil⟩, rfl⟩
    have hmFil : m ∈ D.filZp i.1 := by
      have h1 := (D.fil i.1).smul_mem c⁻¹ hcmFil
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h1
    refine ⟨D.divFrobMap i.1 m, ⟨m, ⟨hmM, hmFil⟩, rfl⟩, ?_⟩
    change c • (((p : ℚ_[p]) ^ i.1)⁻¹ • D.frob m) = ((p : ℚ_[p]) ^ i.1)⁻¹ • D.frob (c • m)
    rw [map_smul, smul_comm]
  · rintro ⟨_, ⟨m, ⟨hmM, hmFil⟩, rfl⟩, rfl⟩
    refine ⟨c • m, ⟨⟨m, hmM, rfl⟩, (D.fil i.1).smul_mem c hmFil⟩, ?_⟩
    change ((p : ℚ_[p]) ^ i.1)⁻¹ • D.frob (c • m) = c • (((p : ℚ_[p]) ^ i.1)⁻¹ • D.frob m)
    rw [map_smul, smul_comm]

/-- Scaling by powers of `p`: `ℒ(p^k • M) = p^k • ℒ(M)` for all `k : ℤ`. -/
lemma laffailleOp_scale_p_zpow (k : ℤ) (M : Submodule ℤ_[p] D.Carrier) :
    D.laffailleOp (D.scaleLattice ((p : ℚ_[p]) ^ k) M) =
      D.scaleLattice ((p : ℚ_[p]) ^ k) (D.laffailleOp M) :=
  D.laffailleOp_scale (zpow_ne_zero k (Nat.cast_ne_zero.mpr hp.out.ne_zero)) M

/-- The Laffaille operator preserves finite generation over `ℤ_[p]`. -/
lemma laffailleOp_fg {M : Submodule ℤ_[p] D.Carrier} (hM : M.FG) :
    (D.laffailleOp M).FG := by
  rw [laffailleOp]
  refine @Submodule.fg_iSup ℤ_[p] D.Carrier _ _ _ (Fin (p - 1)) _
    (fun i => Submodule.map (D.divFrobMap i.1) (M ⊓ D.filZp i.1)) fun i => ?_
  have hNoeth : IsNoetherian ℤ_[p] M := isNoetherian_of_fg_of_noetherian M hM
  have hinf : (M ⊓ D.filZp i.1).FG := by
    have hsub : ((M ⊓ D.filZp i.1).comap M.subtype).FG :=
      IsNoetherian.noetherian _
    have hmap : Submodule.map M.subtype ((M ⊓ D.filZp i.1).comap M.subtype) = M ⊓ D.filZp i.1 := by
      rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr inf_le_left]
    rw [← hmap]
    exact hsub.map _
  exact hinf.map _

/-- A full `ℤ_[p]`-lattice in `D`: finitely generated over `ℤ_[p]` and spanning `D` over `ℚ_[p]`. -/
def IsFullLattice (M : Submodule ℤ_[p] D.Carrier) : Prop :=
  M.FG ∧ Submodule.span ℚ_[p] (M : Set D.Carrier) = ⊤

/-- A strongly divisible lattice in `D`: a full `ℤ_[p]`-lattice with `ℒ(M) = M`. -/
def IsStronglyDivisibleLat (M : Submodule ℤ_[p] D.Carrier) : Prop :=
  D.IsFullLattice M ∧ D.laffailleOp M = M

lemma IsFullLattice.scale {M : Submodule ℤ_[p] D.Carrier} (hM : D.IsFullLattice M)
    {c : ℚ_[p]} (hc : c ≠ 0) : D.IsFullLattice (D.scaleLattice c M) := by
  refine ⟨D.scaleLattice_fg c hM.1, ?_⟩
  rw [eq_top_iff]
  intro x _
  have hx : c⁻¹ • x ∈ Submodule.span ℚ_[p] (M : Set D.Carrier) := by
    rw [hM.2]; exact Submodule.mem_top
  have hcx : x = c • (c⁻¹ • x) := by rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
  rw [hcx]
  refine Submodule.span_induction
    (p := fun y _ => c • y ∈ Submodule.span ℚ_[p] ((D.scaleLattice c M : Submodule ℤ_[p] D.Carrier) : Set D.Carrier))
    ?_ (by rw [smul_zero]; exact Submodule.zero_mem _)
    (fun _ _ _ _ h₁ h₂ => by rw [smul_add]; exact Submodule.add_mem _ h₁ h₂)
    (fun q _ _ hy => by rw [smul_comm]; exact Submodule.smul_mem _ q hy) hx
  intro y hy
  exact Submodule.subset_span ⟨y, hy, rfl⟩

/-! ============================================================================================
## Section 2: Laffaille Stabilization Theorem
============================================================================================ -/

/-- The ascending Laffaille chain starting at `M₀`: `M_{k+1} = M_k + ℒ(M_k)`. -/
def laffailleChain (M₀ : Submodule ℤ_[p] D.Carrier) : ℕ → Submodule ℤ_[p] D.Carrier
  | 0 => M₀
  | k + 1 => laffailleChain M₀ k ⊔ D.laffailleOp (laffailleChain M₀ k)

lemma laffailleChain_mono (M₀ : Submodule ℤ_[p] D.Carrier) : Monotone (D.laffailleChain M₀) :=
  monotone_nat_of_le_succ fun _ => le_sup_left

lemma laffailleChain_le_of_stable {M₀ N : Submodule ℤ_[p] D.Carrier}
    (h0 : M₀ ≤ N) (hN : D.laffailleOp N ≤ N) :
    ∀ k, D.laffailleChain M₀ k ≤ N := by
  intro k
  induction k with
  | zero => exact h0
  | succ k ih => exact sup_le ih ((D.laffailleOp_mono ih).trans hN)

/-- **Laffaille Stabilization Theorem**:
If the ascending chain `M_{k+1} = M_k + ℒ(M_k)` is bounded above by a finitely generated
`ℤ_[p]`-submodule `N ⊂ D`, then by Noetherianity of `N` the chain stabilizes at some finite `k₀`,
yielding `ℒ(M_{k₀}) ≤ M_{k₀}` with `M₀ ≤ M_{k₀} ≤ N`. -/
theorem laffailleChain_stabilizes {M₀ N : Submodule ℤ_[p] D.Carrier}
    (hN : N.FG) (hbound : ∀ k, D.laffailleChain M₀ k ≤ N) :
    ∃ k₀ : ℕ,
      D.laffailleOp (D.laffailleChain M₀ k₀) ≤ D.laffailleChain M₀ k₀ ∧
      M₀ ≤ D.laffailleChain M₀ k₀ ∧
      D.laffailleChain M₀ k₀ ≤ N ∧
      (D.laffailleChain M₀ k₀).FG := by
  have hNoeth : IsNoetherian ℤ_[p] N := isNoetherian_of_fg_of_noetherian N hN
  let chainN : ℕ →o Submodule ℤ_[p] N :=
    ⟨fun k => (D.laffailleChain M₀ k).comap N.subtype,
     fun _ _ h => Submodule.comap_mono (D.laffailleChain_mono M₀ h)⟩
  obtain ⟨k₀, hk₀⟩ := monotone_stabilizes_iff_noetherian.mpr hNoeth chainN
  have hstep : D.laffailleChain M₀ (k₀ + 1) = D.laffailleChain M₀ k₀ := by
    have heq := hk₀ (k₀ + 1) (Nat.le_succ k₀)
    have hmap1 : Submodule.map N.subtype (chainN (k₀ + 1)) = D.laffailleChain M₀ (k₀ + 1) := by
      change Submodule.map N.subtype ((D.laffailleChain M₀ (k₀ + 1)).comap N.subtype) = _
      rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr (hbound (k₀ + 1))]
    have hmap0 : Submodule.map N.subtype (chainN k₀) = D.laffailleChain M₀ k₀ := by
      change Submodule.map N.subtype ((D.laffailleChain M₀ k₀).comap N.subtype) = _
      rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr (hbound k₀)]
    rw [← hmap1, ← heq, hmap0]
  have hstab : D.laffailleOp (D.laffailleChain M₀ k₀) ≤ D.laffailleChain M₀ k₀ := by
    have : D.laffailleChain M₀ k₀ ⊔ D.laffailleOp (D.laffailleChain M₀ k₀) =
        D.laffailleChain M₀ k₀ := hstep
    exact le_sup_right.trans_eq this
  have hfg : (D.laffailleChain M₀ k₀).FG := by
    have hsub : (chainN k₀).FG := IsNoetherian.noetherian _
    have hmap0 : Submodule.map N.subtype (chainN k₀) = D.laffailleChain M₀ k₀ := by
      change Submodule.map N.subtype ((D.laffailleChain M₀ k₀).comap N.subtype) = _
      rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr (hbound k₀)]
    rw [← hmap0]
    exact hsub.map _
  exact ⟨k₀, hstab, D.laffailleChain_mono M₀ (Nat.zero_le k₀), hbound k₀, hfg⟩

/-- Corollary: if `M₀` is a full lattice with a bounded `ℒ`-chain, the stabilized submodule
`M_{k₀}` is a full lattice satisfying `ℒ(M_{k₀}) ≤ M_{k₀}`. -/
theorem laffailleChain_stabilizes_fullLattice {M₀ N : Submodule ℤ_[p] D.Carrier}
    (hM₀ : D.IsFullLattice M₀) (hN : N.FG) (hbound : ∀ k, D.laffailleChain M₀ k ≤ N) :
    ∃ M : Submodule ℤ_[p] D.Carrier,
      D.IsFullLattice M ∧ D.laffailleOp M ≤ M ∧ M₀ ≤ M ∧ M ≤ N := by
  obtain ⟨k₀, hstab, hle0, hleN, hfg⟩ := D.laffailleChain_stabilizes hN hbound
  refine ⟨D.laffailleChain M₀ k₀, ⟨hfg, ?_⟩, hstab, hle0, hleN⟩
  rw [eq_top_iff, ← hM₀.2]
  exact Submodule.span_mono (fun x hx => hle0 hx)

/-! ============================================================================================
## Section 3: Hodge/Newton Numbers, Adapted Basis, and Determinant Equality
============================================================================================ -/

/-- The `i`-th graded piece `Fil^i D / Fil^{i+1} D` of a filtered `φ`-module. -/
abbrev gr (i : ℕ) : Type _ :=
  D.fil i ⧸ (D.fil (i + 1)).submoduleOf (D.fil i)

/-- The Hodge number `t_H(D) = ∑_{i = 0}^{p - 2} i · dim_{ℚ_p} gr^i D`. -/
def tH [FiniteDimensional ℚ_[p] D.Carrier] : ℕ :=
  ∑ i ∈ Finset.range (p - 1), i * Module.finrank ℚ_[p] (D.gr i)

/-- The Newton number `t_N(D) = v_p(det φ)` (meaningful when `det φ ≠ 0`). -/
def tN : ℤ :=
  Padic.valuation (LinearMap.det D.frob)

/-- Helper: every `q : ℚ_[p]` can be cleared into `ℤ_[p]` by multiplying by some `p ^ n`. -/
lemma exists_pow_p_mul_mem_zp (q : ℚ_[p]) :
    ∃ (n : ℕ) (z : ℤ_[p]), (p : ℚ_[p]) ^ n * q = algebraMap ℤ_[p] ℚ_[p] z := by
  by_cases hq : q = 0
  · exact ⟨0, 0, by simp [hq]⟩
  · set n : ℕ := (-Padic.valuation q).toNat
    have hval : 0 ≤ Padic.valuation ((p : ℚ_[p]) ^ n * q) := by
      have hp0 : (p : ℚ_[p]) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr hp.out.ne_zero)
      rw [Padic.valuation_mul hp0 hq, Padic.valuation_pow (p : ℚ_[p]) n,
        Padic.valuation_p]
      omega
    have hnorm : ‖(p : ℚ_[p]) ^ n * q‖ ≤ 1 := by
      rw [Padic.norm_le_one_iff_val_nonneg]
      exact hval
    exact ⟨n, ⟨(p : ℚ_[p]) ^ n * q, hnorm⟩, rfl⟩

/-- Helper: clearing denominators for a finite family of `p`-adic numbers. -/
lemma exists_pow_p_mul_mem_zp_fin {ι : Type*} [Fintype ι] (c : ι → ℚ_[p]) :
    ∃ (N : ℕ) (z : ι → ℤ_[p]), ∀ j, (p : ℚ_[p]) ^ N * c j = algebraMap ℤ_[p] ℚ_[p] (z j) := by
  classical
  have h1 : ∀ j, ∃ (n : ℕ) (z : ℤ_[p]), (p : ℚ_[p]) ^ n * c j = algebraMap ℤ_[p] ℚ_[p] z :=
    fun j => exists_pow_p_mul_mem_zp (p := p) (c j)
  choose n z hnz using h1
  let N : ℕ := Finset.univ.sup n
  refine ⟨N, fun j => (p : ℤ_[p]) ^ (N - n j) * z j, fun j => ?_⟩
  have hle : n j ≤ N := Finset.le_sup (f := n) (Finset.mem_univ j)
  rw [map_mul, map_pow, map_natCast, ← hnz j, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]

/-- Every `ℤ_[p]`-submodule of `D` is torsion-free over `ℤ_[p]`. -/
lemma submodule_torsionFree (L : Submodule ℤ_[p] D.Carrier) :
    Module.IsTorsionFree ℤ_[p] L := by
  refine ⟨fun c hc x y hxy => ?_⟩
  apply Subtype.ext
  have h0 : c • (x.1 - y.1) = 0 := by
    rw [smul_sub, sub_eq_zero]
    exact congrArg Subtype.val hxy
  rw [← algebraMap_smul ℚ_[p] c] at h0
  have hc_qp : algebraMap ℤ_[p] ℚ_[p] c ≠ 0 := by
    intro h
    exact hc.ne_zero (FaithfulSMul.algebraMap_injective ℤ_[p] ℚ_[p] (h.trans (map_zero _).symm))
  have hsub0 : x.1 - y.1 = 0 := (smul_eq_zero.mp h0).resolve_left hc_qp
  exact sub_eq_zero.mp hsub0

/-- For any `ℤ_[p]`-submodule `M ⊂ D`, the graded quotient `(M ∩ Fil^i) / (M ∩ Fil^{i+1})`
is torsion-free over `ℤ_[p]`. -/
lemma filQuot_torsionFree (M : Submodule ℤ_[p] D.Carrier) (i : ℕ) :
    Module.IsTorsionFree ℤ_[p]
      (↥(M ⊓ D.filZp i) ⧸ (M ⊓ D.filZp (i + 1)).submoduleOf (M ⊓ D.filZp i)) := by
  refine ⟨fun c hc x y hxy => ?_⟩
  induction x using Submodule.Quotient.induction_on with
  | H a =>
    induction y using Submodule.Quotient.induction_on with
    | H b =>
      rw [Submodule.Quotient.eq]
      have hsub : c • (Submodule.Quotient.mk (a - b) :
          ↥(M ⊓ D.filZp i) ⧸ (M ⊓ D.filZp (i + 1)).submoduleOf (M ⊓ D.filZp i)) = 0 := by
        rw [Submodule.Quotient.mk_sub, smul_sub, sub_eq_zero]
        exact hxy
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hsub
      have hfil : c • (a.1 - b.1) ∈ D.fil (i + 1) := hsub.2
      rw [← algebraMap_smul ℚ_[p] c] at hfil
      have hc_qp : algebraMap ℤ_[p] ℚ_[p] c ≠ 0 := by
        intro h
        exact hc.ne_zero (FaithfulSMul.algebraMap_injective ℤ_[p] ℚ_[p] (h.trans (map_zero _).symm))
      have hfil' : a.1 - b.1 ∈ D.fil (i + 1) := by
        have h1 := (D.fil (i + 1)).smul_mem (algebraMap ℤ_[p] ℚ_[p] c)⁻¹ hfil
        rwa [smul_smul, inv_mul_cancel₀ hc_qp, one_smul] at h1
      exact ⟨(a - b).2.1, hfil'⟩

/-- An adapted `ℤ_[p]`-basis of a lattice `M ⊂ D` splitting the filtration `M ∩ Fil^r D`. -/
structure AdaptedBasis (M : Submodule ℤ_[p] D.Carrier) where
  rank : ℕ
  basis : Module.Basis (Fin rank) ℤ_[p] M
  weight : Fin rank → ℕ
  weight_lt : ∀ j, weight j < p - 1
  fil_eq_span : ∀ r : ℕ,
    M ⊓ D.filZp r = Submodule.span ℤ_[p] ((fun j => (basis j : D.Carrier)) '' { j | r ≤ weight j })

/-- **Existence of an Adapted Basis** for any finitely generated `ℤ_[p]`-submodule `M ⊂ D`:
by descending induction on `r` from `p - 1` down to `0`, using freeness of the torsion-free
graded quotients `(M ∩ Fil^r) / (M ∩ Fil^{r+1})` over the PID `ℤ_[p]`. -/
theorem exists_adaptedBasis {M : Submodule ℤ_[p] D.Carrier} (hM : M.FG) :
    Nonempty (D.AdaptedBasis M) := by
  classical
  have hNoeth : IsNoetherian ℤ_[p] M := isNoetherian_of_fg_of_noetherian M hM
  have hfg_fil : ∀ r : ℕ, (M ⊓ D.filZp r).FG := fun r => by
    have hsub : ((M ⊓ D.filZp r).comap M.subtype).FG := IsNoetherian.noetherian _
    have hmap : Submodule.map M.subtype ((M ⊓ D.filZp r).comap M.subtype) = M ⊓ D.filZp r := by
      rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr inf_le_left]
    rw [← hmap]
    exact hsub.map _
  -- Induction on `k ≤ p - 1` building a basis for `M ⊓ D.filZp ((p - 1) - k)`.
  have hind : ∀ k : ℕ, k ≤ p - 1 →
      ∃ (d : ℕ) (b : Module.Basis (Fin d) ℤ_[p] ↥(M ⊓ D.filZp ((p - 1) - k))) (w : Fin d → ℕ),
        (∀ j, (p - 1) - k ≤ w j ∧ w j < p - 1) ∧
        (∀ r : ℕ, (p - 1) - k ≤ r →
          M ⊓ D.filZp r = Submodule.span ℤ_[p] ((fun j => (b j : D.Carrier)) '' { j | r ≤ w j })) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hbot : M ⊓ D.filZp (p - 1) = ⊥ := by
        rw [filZp, D.fil_top]
        exact inf_bot_eq M
      refine ⟨0, Module.Basis.mk (v := Fin.elim0) linearIndependent_empty_type ?_, Fin.elim0,
        fun j => Fin.elim0 j, fun r hr => ?_⟩
      · intro x _
        have hx0 : x = 0 := Subtype.ext ((Submodule.mem_bot ℤ_[p]).mp (hbot ▸ x.2))
        rw [hx0]; exact Submodule.zero_mem _
      · have hbot_r : M ⊓ D.filZp r = ⊥ := by
          rw [filZp, D.fil_eq_bot_of_ge (by omega)]
          exact inf_bot_eq M
        rw [hbot_r]
        symm
        rw [Submodule.span_eq_bot]
        rintro _ ⟨j, _, _⟩
        exact Fin.elim0 j
    | succ k ih =>
      intro hk
      obtain ⟨d₁, b₁, w₁, hw₁, hfil₁⟩ := ih (Nat.le_of_succ_le hk)
      set i : ℕ := (p - 1) - (k + 1)
      have hi_succ : i + 1 = (p - 1) - k := by omega
      have hle_sub : M ⊓ D.filZp (i + 1) ≤ M ⊓ D.filZp i :=
        inf_le_inf_left M (D.fil_antitone (Nat.le_succ i))
      -- Quotient `Q = (M ∩ Fil^i) / (M ∩ Fil^{i+1})` is finite free over `ℤ_[p]`.
      let K : Submodule ℤ_[p] ↥(M ⊓ D.filZp i) := (M ⊓ D.filZp (i + 1)).submoduleOf (M ⊓ D.filZp i)
      let Q := ↥(M ⊓ D.filZp i) ⧸ K
      have : Module.Finite ℤ_[p] ↥(M ⊓ D.filZp i) := Module.Finite.iff_fg.mpr (hfg_fil i)
      have : Module.Finite ℤ_[p] Q := Module.Finite.of_surjective K.mkQ (Submodule.mkQ_surjective K)
      have : Module.IsTorsionFree ℤ_[p] Q := D.filQuot_torsionFree M i
      have : Module.Free ℤ_[p] Q := Module.free_of_finite_type_torsion_free'
      have : Module.Projective ℤ_[p] Q := Module.Projective.of_free
      -- Split `0 → K → M ∩ Fil^i → Q → 0`.
      obtain ⟨s, hs⟩ := Module.projective_lifting_property K.mkQ LinearMap.id (Submodule.mkQ_surjective K)
      let qBasis := Module.Free.chooseBasis ℤ_[p] Q
      let ι₂ := Module.Free.ChooseBasisIndex ℤ_[p] Q
      let : Fintype ι₂ := Module.Free.ChooseBasisIndex.fintype ℤ_[p] Q
      let d₂ : ℕ := Fintype.card ι₂
      let e₂ : ι₂ ≃ Fin d₂ := Fintype.equivFin ι₂
      let qFin : Module.Basis (Fin d₂) ℤ_[p] Q := qBasis.reindex e₂
      -- Combine `b₁` (on `M ∩ Fil^{i+1}`) and `s ∘ qFin` (on `Q`) into a basis of `M ∩ Fil^i`.
      let ι₁₂ := Fin d₁ ⊕ Fin d₂
      let inc : ↥(M ⊓ D.filZp ((p - 1) - k)) →ₗ[ℤ_[p]] ↥(M ⊓ D.filZp i) :=
        Submodule.inclusion (by rw [← hi_succ]; exact hle_sub)
      let v : ι₁₂ → ↥(M ⊓ D.filZp i) := Sum.elim (fun j => inc (b₁ j)) (fun j => s (qFin j))
      have hv_indep : LinearIndependent ℤ_[p] v := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        -- Apply `K.mkQ` to kill the `Fin d₁` part and recover `g (Sum.inr _) = 0`.
        have hq0 : ∑ j : Fin d₂, g (Sum.inr j) • qFin j = 0 := by
          have h1 := congrArg K.mkQ hg
          rw [map_zero, map_sum, Fintype.sum_sum_type] at h1
          have hleft : ∑ j : Fin d₁, K.mkQ (g (Sum.inl j) • v (Sum.inl j)) = 0 := by
            refine Finset.sum_eq_zero fun j _ => ?_
            rw [map_smul]
            have hmem : v (Sum.inl j) ∈ K := by
              show (b₁ j : D.Carrier) ∈ M ⊓ D.filZp (i + 1)
              rw [hi_succ]
              exact (b₁ j).2
            rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero K).mpr hmem, smul_zero]
          rw [hleft, zero_add] at h1
          simpa only [v, Sum.elim_inr, map_smul, LinearMap.comp_apply,
            show ∀ x, K.mkQ (s x) = x from fun x => DFunLike.congr_fun hs x] using h1
        have hg_r : ∀ j : Fin d₂, g (Sum.inr j) = 0 :=
          Fintype.linearIndependent_iff.mp qFin.linearIndependent _ hq0
        have hl0 : ∑ j : Fin d₁, g (Sum.inl j) • b₁ j = 0 := by
          rw [Fintype.sum_sum_type] at hg
          have hright : ∑ j : Fin d₂, g (Sum.inr j) • v (Sum.inr j) = 0 :=
            Finset.sum_eq_zero fun j _ => by rw [hg_r j, zero_smul]
          rw [hright, add_zero] at hg
          apply Subtype.ext
          have hcoe := congrArg Subtype.val hg
          simpa only [v, Sum.elim_inl, inc, AddSubmonoidClass.coe_finsetSum,
            SetLike.val_smul, Submodule.coe_inclusion, ZeroMemClass.coe_zero] using hcoe
        have hg_l : ∀ j : Fin d₁, g (Sum.inl j) = 0 :=
          Fintype.linearIndependent_iff.mp b₁.linearIndependent _ hl0
        rintro (j | j)
        · exact hg_l j
        · exact hg_r j
      have hv_span : ⊤ ≤ Submodule.span ℤ_[p] (Set.range v) := by
        intro x _
        let y : ↥(M ⊓ D.filZp i) := x - s (K.mkQ x)
        have hyK : y ∈ K := by
          rw [← Submodule.Quotient.mk_eq_zero K, ← Submodule.mkQ_apply, map_sub,
            show K.mkQ (s (K.mkQ x)) = K.mkQ x from DFunLike.congr_fun hs (K.mkQ x), sub_self]
        let y' : ↥(M ⊓ D.filZp ((p - 1) - k)) := ⟨y.1, hi_succ ▸ hyK⟩
        have hy_span : y ∈ Submodule.span ℤ_[p] (Set.range v) := by
          have hy'_eq : y = inc y' := Subtype.ext rfl
          rw [hy'_eq, ← b₁.sum_repr y', map_sum]
          refine Submodule.sum_mem _ fun j _ => ?_
          rw [map_smul]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl j, rfl⟩)
        have hs_span : s (K.mkQ x) ∈ Submodule.span ℤ_[p] (Set.range v) := by
          rw [← qFin.sum_repr (K.mkQ x), map_sum]
          refine Submodule.sum_mem _ fun j _ => ?_
          rw [map_smul]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr j, rfl⟩)
        have hx_eq : x = y + s (K.mkQ x) := (sub_add_cancel x _).symm
        rw [hx_eq]
        exact Submodule.add_mem _ hy_span hs_span
      let bSum : Module.Basis ι₁₂ ℤ_[p] ↥(M ⊓ D.filZp i) := Module.Basis.mk hv_indep hv_span
      let eSum : ι₁₂ ≃ Fin (d₁ + d₂) := finSumFinEquiv
      let bNew : Module.Basis (Fin (d₁ + d₂)) ℤ_[p] ↥(M ⊓ D.filZp i) := bSum.reindex eSum
      let wNew : Fin (d₁ + d₂) → ℕ := fun j => Sum.elim w₁ (fun _ => i) (eSum.symm j)
      refine ⟨d₁ + d₂, bNew, wNew, ?_, ?_⟩
      · intro j
        rcases h : eSum.symm j with j₁ | j₂
        · simp only [wNew, h, Sum.elim_inl]
          have := hw₁ j₁
          omega
        · simp only [wNew, h, Sum.elim_inr]
          omega
      · intro r hr
        by_cases hri : r = i
        · subst hri
          apply le_antisymm
          · intro x hx
            have hx_eq : (⟨x, hx⟩ : ↥(M ⊓ D.filZp i)) = ∑ j, bNew.repr ⟨x, hx⟩ j • bNew j :=
              (bNew.sum_repr ⟨x, hx⟩).symm
            have hcoe : x = ∑ j, bNew.repr ⟨x, hx⟩ j • (bNew j : D.Carrier) := by
              have := congrArg Subtype.val hx_eq
              simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using this
            rw [hcoe]
            refine Submodule.sum_mem _ fun j _ => ?_
            refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, ?_, rfl⟩)
            show i ≤ wNew j
            rcases h : eSum.symm j with j₁ | j₂
            · simp only [wNew, h, Sum.elim_inl]
              have := hw₁ j₁
              omega
            · simp only [wNew, h, Sum.elim_inr]
              exact le_refl i
          · rw [Submodule.span_le]
            rintro _ ⟨j, _, rfl⟩
            exact (bNew j).2
        · have hr1 : (p - 1) - k ≤ r := by omega
          rw [hfil₁ r hr1]
          congr 1
          ext x
          simp only [Set.mem_image, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨j₁, hj₁, rfl⟩
            refine ⟨eSum (Sum.inl j₁), ?_, ?_⟩
            · simp only [wNew, Equiv.symm_apply_apply, Sum.elim_inl]
              exact hj₁
            · simp only [bNew, Module.Basis.reindex_apply, Equiv.symm_apply_apply,
                bSum, Module.Basis.coe_mk, v, Sum.elim_inl, inc, Submodule.coe_inclusion]
          · rintro ⟨j, hj, rfl⟩
            rcases h : eSum.symm j with j₁ | j₂
            · refine ⟨j₁, ?_, ?_⟩
              · simp only [wNew, h, Sum.elim_inl] at hj
                exact hj
              · simp only [bNew, Module.Basis.reindex_apply, h, bSum, Module.Basis.coe_mk,
                  v, Sum.elim_inl, inc, Submodule.coe_inclusion]
            · simp only [wNew, h, Sum.elim_inr] at hj
              omega
  obtain ⟨d, b, w, hw, hfil⟩ := hind (p - 1) (le_refl _)
  have hsub0 : (p - 1) - (p - 1) = 0 := Nat.sub_self (p - 1)
  have hM0 : M ⊓ D.filZp ((p - 1) - (p - 1)) = M := by
    rw [hsub0, filZp, D.fil_zero]
    exact inf_top_eq M
  let eM : ↥(M ⊓ D.filZp ((p - 1) - (p - 1))) ≃ₗ[ℤ_[p]] M := LinearEquiv.ofEq _ _ hM0
  refine ⟨⟨d, b.map eM, w, fun j => (hw j).2, fun r => ?_⟩⟩
  have hr := hfil r (by omega)
  rw [hr]
  congr 1

namespace AdaptedBasis

variable {D} {M : Submodule ℤ_[p] D.Carrier} (B : D.AdaptedBasis M)

/-- The `ℚ_[p]`-basis of `D` induced by an adapted `ℤ_[p]`-basis of a full lattice `M`. -/
def toQpBasis (hM : D.IsFullLattice M) : Module.Basis (Fin B.rank) ℚ_[p] D.Carrier :=
  Module.Basis.mk
    (by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      obtain ⟨N, z, hNz⟩ := exists_pow_p_mul_mem_zp_fin (p := p) c
      have hN_ne : (p : ℚ_[p]) ^ N ≠ 0 := pow_ne_zero N (Nat.cast_ne_zero.mpr hp.out.ne_zero)
      have hz_sum : ∑ j : Fin B.rank, z j • B.basis j = 0 := by
        apply Subtype.ext
        have h1 : (p : ℚ_[p]) ^ N • (∑ j : Fin B.rank, c j • (B.basis j : D.Carrier)) = 0 := by
          rw [hc, smul_zero]
        rw [Finset.smul_sum] at h1
        have h2 : ∑ j : Fin B.rank, (p : ℚ_[p]) ^ N • (c j • (B.basis j : D.Carrier)) =
            ∑ j : Fin B.rank, z j • (B.basis j : D.Carrier) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [smul_smul, hNz j, algebraMap_smul]
        rw [h2] at h1
        simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, ZeroMemClass.coe_zero] using h1
      have hz0 := Fintype.linearIndependent_iff.mp B.basis.linearIndependent z hz_sum
      intro j
      have hmul : (p : ℚ_[p]) ^ N * c j = 0 := by rw [hNz j, hz0 j, map_zero]
      exact (mul_eq_zero.mp hmul).resolve_left hN_ne)
    (by
      rw [← hM.2, Submodule.span_le]
      intro x hx
      have hx_eq : (⟨x, hx⟩ : M) = ∑ j, B.basis.repr ⟨x, hx⟩ j • B.basis j :=
        (B.basis.sum_repr ⟨x, hx⟩).symm
      have hcoe : x = ∑ j, (B.basis.repr ⟨x, hx⟩ j) • (B.basis j : D.Carrier) := by
        have := congrArg Subtype.val hx_eq
        simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using this
      rw [hcoe]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [← algebraMap_smul ℚ_[p]]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))

@[simp]
lemma toQpBasis_apply (hM : D.IsFullLattice M) (j : Fin B.rank) :
    B.toQpBasis hM j = (B.basis j : D.Carrier) := by
  simp [toQpBasis]

/-- For every `r : ℕ`, `Fil^r D` is the `ℚ_[p]`-span of the adapted basis vectors of weight `≥ r`. -/
lemma fil_eq_span_qp (hM : D.IsFullLattice M) (r : ℕ) :
    D.fil r = Submodule.span ℚ_[p] ((fun j => (B.basis j : D.Carrier)) '' { j | r ≤ B.weight j }) := by
  apply le_antisymm
  · intro x hx
    let c : Fin B.rank → ℚ_[p] := (B.toQpBasis hM).repr x
    obtain ⟨N, z, hNz⟩ := exists_pow_p_mul_mem_zp_fin (p := p) c
    have hN_ne : (p : ℚ_[p]) ^ N ≠ 0 := pow_ne_zero N (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    have hNx_M : (p : ℚ_[p]) ^ N • x ∈ M := by
      have hx_eq : x = ∑ j, c j • (B.basis j : D.Carrier) := by
        simpa only [toQpBasis_apply] using ((B.toQpBasis hM).sum_repr x).symm
      rw [hx_eq, Finset.smul_sum]
      refine Submodule.sum_mem M fun j _ => ?_
      rw [smul_smul, hNz j, algebraMap_smul]
      exact M.smul_mem (z j) (B.basis j).2
    have hNx_mem : (p : ℚ_[p]) ^ N • x ∈ M ⊓ D.filZp r :=
      ⟨hNx_M, (D.fil r).smul_mem ((p : ℚ_[p]) ^ N) hx⟩
    rw [B.fil_eq_span r] at hNx_mem
    have hNx_qp : (p : ℚ_[p]) ^ N • x ∈
        Submodule.span ℚ_[p] ((fun j => (B.basis j : D.Carrier)) '' { j | r ≤ B.weight j }) := by
      refine Submodule.span_induction
        (p := fun y _ => y ∈ Submodule.span ℚ_[p] ((fun j => (B.basis j : D.Carrier)) '' { j | r ≤ B.weight j }))
        (fun y hy => Submodule.subset_span hy) (Submodule.zero_mem _)
        (fun _ _ _ _ h₁ h₂ => Submodule.add_mem _ h₁ h₂)
        (fun a _ _ hy => by rw [← algebraMap_smul ℚ_[p] a]; exact Submodule.smul_mem _ _ hy)
        hNx_mem
    have hinv := Submodule.smul_mem _ ((p : ℚ_[p]) ^ N)⁻¹ hNx_qp
    rwa [smul_smul, inv_mul_cancel₀ hN_ne, one_smul] at hinv
  · rw [Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    have hmem : (B.basis j : D.Carrier) ∈ M ⊓ D.filZp r := by
      rw [B.fil_eq_span r]
      exact Submodule.subset_span ⟨j, hj, rfl⟩
    exact hmem.2

/-- Dimension of `Fil^r D` equals the number of adapted basis vectors of weight `≥ r`. -/
lemma finrank_fil (hM : D.IsFullLattice M) [FiniteDimensional ℚ_[p] D.Carrier] (r : ℕ) :
    Module.finrank ℚ_[p] (D.fil r) = (Finset.univ.filter (fun j => r ≤ B.weight j)).card := by
  classical
  let s : Set (Fin B.rank) := { j | r ≤ B.weight j }
  have hli : LinearIndependent ℚ_[p] (fun j : s => (B.toQpBasis hM) j.1) :=
    (B.toQpBasis hM).linearIndependent.comp Subtype.val Subtype.val_injective
  have hspan : D.fil r = Submodule.span ℚ_[p] (Set.range (fun j : s => (B.toQpBasis hM) j.1)) := by
    rw [B.fil_eq_span_qp hM r]
    congr 1
    ext x
    simp [s, toQpBasis_apply]
  rw [hspan, finrank_span_eq_card hli]
  simp [s, Fintype.card_subtype]

/-- The sum of adapted basis weights equals the Hodge number `t_H(D)`. -/
lemma sum_weight_eq_tH (hM : D.IsFullLattice M) [FiniteDimensional ℚ_[p] D.Carrier] :
    ∑ j : Fin B.rank, B.weight j = D.tH := by
  classical
  have hgr : ∀ i : ℕ, Module.finrank ℚ_[p] (D.gr i) =
      (Finset.univ.filter (fun j : Fin B.rank => B.weight j = i)).card := by
    intro i
    have hadd := Submodule.finrank_quotient_add_finrank ((D.fil (i + 1)).submoduleOf (D.fil i))
    have hsub_eq : Module.finrank ℚ_[p] ((D.fil (i + 1)).submoduleOf (D.fil i)) =
        Module.finrank ℚ_[p] (D.fil (i + 1)) := by
      have he : ((D.fil (i + 1)).submoduleOf (D.fil i)) ≃ₗ[ℚ_[p]] D.fil (i + 1) :=
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun y => ⟨⟨y.1, D.fil_antitone (Nat.le_succ i) y.2⟩, y.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact he.finrank_eq
    rw [hsub_eq, B.finrank_fil hM (i + 1), B.finrank_fil hM i] at hadd
    have hdisj : Disjoint (Finset.univ.filter (fun j : Fin B.rank => B.weight j = i))
        (Finset.univ.filter (fun j : Fin B.rank => i + 1 ≤ B.weight j)) := by
      rw [Finset.disjoint_filter]
      intro j _ h1 h2
      omega
    have hunion : Finset.univ.filter (fun j : Fin B.rank => i ≤ B.weight j) =
        Finset.univ.filter (fun j : Fin B.rank => B.weight j = i) ∪
          Finset.univ.filter (fun j : Fin B.rank => i + 1 ≤ B.weight j) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      omega
    rw [hunion, Finset.card_union_of_disjoint hdisj] at hadd
    change Module.finrank ℚ_[p] (D.gr i) + _ = _ at hadd
    omega
  rw [tH]
  calc ∑ j : Fin B.rank, B.weight j
      = ∑ i ∈ Finset.range (p - 1), ∑ j ∈ Finset.univ.filter (fun j => B.weight j = i), B.weight j := by
          symm
          exact Finset.sum_fiberwise_of_maps_to (fun j _ => Finset.mem_range.mpr (B.weight_lt j)) _
    _ = ∑ i ∈ Finset.range (p - 1), i * (Finset.univ.filter (fun j => B.weight j = i)).card := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_congr rfl (fun j hj => (Finset.mem_filter.mp hj).2),
            Finset.sum_const, smul_eq_mul, mul_comm]
    _ = ∑ i ∈ Finset.range (p - 1), i * Module.finrank ℚ_[p] (D.gr i) := by
          refine Finset.sum_congr rfl fun i _ => by rw [hgr i]

/-- **Adapted Basis Formula for `ℒ(M)`**:
`ℒ(M) = span_{ℤ_p} { p^{-w_j} φ(b_j) | j : Fin d }`. -/
lemma laffailleOp_eq_span :
    D.laffailleOp M =
      Submodule.span ℤ_[p]
        (Set.range (fun j : Fin B.rank => ((p : ℚ_[p]) ^ (B.weight j))⁻¹ • D.frob (B.basis j))) := by
  apply le_antisymm
  · rw [laffailleOp]
    refine iSup_le fun i => ?_
    rw [B.fil_eq_span i.1, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    change ((p : ℚ_[p]) ^ i.1)⁻¹ • D.frob (B.basis j) ∈ _
    have hpow : ((p : ℚ_[p]) ^ i.1)⁻¹ =
        algebraMap ℤ_[p] ℚ_[p] ((p : ℤ_[p]) ^ (B.weight j - i.1)) * ((p : ℚ_[p]) ^ (B.weight j))⁻¹ := by
      have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
      rw [map_pow, map_natCast,
        show (p : ℚ_[p]) ^ (B.weight j) = (p : ℚ_[p]) ^ (B.weight j - i.1) * (p : ℚ_[p]) ^ i.1 by
          rw [← pow_add, Nat.sub_add_cancel hj],
        mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hp0), one_mul]
    rw [hpow, mul_smul, algebraMap_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    rw [laffailleOp]
    refine Submodule.mem_iSup_of_mem ⟨B.weight j, B.weight_lt j⟩ ?_
    refine ⟨(B.basis j : D.Carrier), ?_, rfl⟩
    rw [B.fil_eq_span (B.weight j)]
    exact Submodule.subset_span ⟨j, show B.weight j ≤ B.weight j from le_refl _, rfl⟩

end AdaptedBasis

/-- **Laffaille Determinant Criterion (`ℒ(M) ≤ M` + `t_N = t_H` ⟹ `ℒ(M) = M`)**:
For any full `ℤ_[p]`-lattice `M ⊂ D` in a finite-dimensional filtered `φ`-module with `det φ ≠ 0`
and `t_N(D) = t_H(D)`, if `ℒ(M) ≤ M` then `ℒ(M) = M` (i.e. `M` is strongly divisible). -/
theorem laffailleOp_eq_of_le_of_tN_eq_tH [FiniteDimensional ℚ_[p] D.Carrier]
    {M : Submodule ℤ_[p] D.Carrier} (hM : D.IsFullLattice M)
    (hle : D.laffailleOp M ≤ M)
    (hdet : LinearMap.det D.frob ≠ 0)
    (ht : D.tN = (D.tH : ℤ)) :
    D.laffailleOp M = M := by
  classical
  obtain ⟨B⟩ := D.exists_adaptedBasis hM.1
  let bQ : Module.Basis (Fin B.rank) ℚ_[p] D.Carrier := B.toQpBasis hM
  let v : Fin B.rank → D.Carrier := fun j => ((p : ℚ_[p]) ^ (B.weight j))⁻¹ • D.frob (B.basis j)
  have hv_mem : ∀ j, v j ∈ M := fun j =>
    hle (B.laffailleOp_eq_span.symm ▸ Submodule.subset_span ⟨j, rfl⟩)
  -- Integral change-of-basis matrix `A ∈ M_d(ℤ_[p])` expressing `v_j = ∑_k A_{k j} b_k`.
  let A : Matrix (Fin B.rank) (Fin B.rank) ℤ_[p] :=
    fun k j => B.basis.repr ⟨v j, hv_mem j⟩ k
  -- Define `ψ : D →ₗ[ℚ_[p]] D` by `ψ(bQ j) = v j = D.frob (p^{-w_j} • bQ j)`.
  let diag : D.Carrier →ₗ[ℚ_[p]] D.Carrier :=
    bQ.constr ℚ_[p] (fun j => ((p : ℚ_[p]) ^ (B.weight j))⁻¹ • bQ j)
  let ψ : D.Carrier →ₗ[ℚ_[p]] D.Carrier := D.frob.comp diag
  have hψ_apply : ∀ j, ψ (bQ j) = v j := by
    intro j
    simp only [ψ, LinearMap.comp_apply, diag, Module.Basis.constr_basis, map_smul, v]
    dsimp only [bQ]
    rw [AdaptedBasis.toQpBasis_apply]
  -- `A.map (algebraMap ℤ_[p] ℚ_[p]) = LinearMap.toMatrix bQ bQ ψ`.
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
  -- Compute `det ψ = det φ · p^{-t_H(D)}`.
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
  -- Deduce `IsUnit A.det` in `ℤ_[p]` from `v_p(det A) = t_N(D) - t_H(D) = 0`.
  have hp_pow_ne : ((p : ℚ_[p]) ^ D.tH)⁻¹ ≠ 0 :=
    inv_ne_zero (pow_ne_zero D.tH (Nat.cast_ne_zero.mpr hp.out.ne_zero))
  have hdetA_ne : algebraMap ℤ_[p] ℚ_[p] A.det ≠ 0 := by
    rw [hdet_A]
    exact mul_ne_zero hdet hp_pow_ne
  have hval_A : Padic.valuation (algebraMap ℤ_[p] ℚ_[p] A.det) = 0 := by
    rw [hdet_A, Padic.valuation_mul hdet hp_pow_ne, Padic.valuation_inv,
      Padic.valuation_pow (p : ℚ_[p]) D.tH, Padic.valuation_p]
    change D.tN + -((D.tH : ℤ) * 1) = 0
    omega
  have hunit_det : IsUnit A.det := by
    rw [PadicInt.isUnit_iff]
    change ‖algebraMap ℤ_[p] ℚ_[p] A.det‖ = 1
    rw [Padic.norm_eq_zpow_neg_valuation hdetA_ne, hval_A, neg_zero, zpow_zero]
  -- Invert `A` in `M_d(ℤ_[p])` to express every `b_l` as a `ℤ_[p]`-linear combination of `v_j`.
  have hunit_A : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr hunit_det
  rcases hunit_A.exists_right_inv with ⟨C, hAC⟩
  apply le_antisymm hle
  intro x hx
  have hx_eq : (⟨x, hx⟩ : M) = ∑ l, B.basis.repr ⟨x, hx⟩ l • B.basis l :=
    (B.basis.sum_repr ⟨x, hx⟩).symm
  have hcoe : x = ∑ l, B.basis.repr ⟨x, hx⟩ l • (B.basis l : D.Carrier) := by
    have := congrArg Subtype.val hx_eq
    simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using this
  rw [hcoe]
  refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_
  -- Show `(B.basis l : D.Carrier) = ∑ j, C j l • v j ∈ ℒ(M)`.
  have hbl_eq : (B.basis l : D.Carrier) = ∑ j, C j l • v j := by
    have hsum : ∑ j, C j l • (⟨v j, hv_mem j⟩ : M) = B.basis l := by
      apply B.basis.repr.injective
      refine Finsupp.ext fun k => ?_
      simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply]
      have hAC_kl : (A * C) k l = (1 : Matrix (Fin B.rank) (Fin B.rank) ℤ_[p]) k l :=
        congrArg (fun M => M k l) hAC
      simp only [Matrix.mul_apply, Matrix.one_apply] at hAC_kl
      have hite : (if l = k then (1 : ℤ_[p]) else 0) = if k = l then 1 else 0 := by simp [eq_comm]
      rw [hite, ← hAC_kl]
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    have := congrArg Subtype.val hsum
    simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using this.symm
  rw [hbl_eq, B.laffailleOp_eq_span]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-! ============================================================================================
## Section 4: Weak Admissibility, General Bounded-Orbit Existence, Rank-1, and Extensions
============================================================================================ -/

/-- Restriction of a filtered `φ`-module `D` to a `φ`-stable `ℚ_[p]`-subspace `W ⊂ D`. -/
@[reducible]
def restrict (W : Submodule ℚ_[p] D.Carrier) (hW : Submodule.map D.frob W ≤ W) :
    FilteredPhiModule p where
  Carrier := W
  addCommGroup := inferInstance
  moduleQp := inferInstance
  moduleZp := inferInstance
  isScalarTower := inferInstance
  fil i := (D.fil i).submoduleOf W
  fil_zero := by
    ext x
    simp only [Submodule.mem_top, iff_true]
    show x.1 ∈ D.fil 0
    rw [D.fil_zero]
    exact Submodule.mem_top
  fil_top := by
    ext x
    simp only [Submodule.mem_bot]
    show x.1 ∈ D.fil (p - 1) ↔ x = 0
    rw [D.fil_top, Submodule.mem_bot, Subtype.ext_iff]
    rfl
  fil_antitone _ _ h _ hx := D.fil_antitone h hx
  frob := D.frob.restrict (fun x hx => hW ⟨x, hx, rfl⟩)

/-- **Weak Admissibility (Fontaine 1979 / Laffaille 1980)**:
A finite-dimensional filtered `φ`-module `D` is weakly admissible if `det φ ≠ 0`,
`t_N(D) = t_H(D)`, and `t_H(W) ≤ t_N(W)` for every `φ`-stable subspace `W ⊂ D`. -/
def IsWeaklyAdmissible [FiniteDimensional ℚ_[p] D.Carrier] : Prop :=
  LinearMap.det D.frob ≠ 0 ∧
  D.tN = (D.tH : ℤ) ∧
  ∀ (W : Submodule ℚ_[p] D.Carrier) (hW : Submodule.map D.frob W ≤ W),
    ((D.restrict W hW).tH : ℤ) ≤ (D.restrict W hW).tN

/-- **General Laffaille Existence (from Bounded `ℒ`-Chain)**:
If `D` is finite-dimensional with `det φ ≠ 0` and `t_N(D) = t_H(D)`, and some full lattice `M₀`
has its Laffaille chain `M_{k+1} = M_k + ℒ(M_k)` bounded above by a finitely generated
`ℤ_[p]`-submodule `N`, then `D` admits a strongly divisible lattice `M` with `M₀ ≤ M ≤ N`. -/
theorem exists_stronglyDivisible_of_bounded_chain [FiniteDimensional ℚ_[p] D.Carrier]
    (hdet : LinearMap.det D.frob ≠ 0) (ht : D.tN = (D.tH : ℤ))
    {M₀ N : Submodule ℤ_[p] D.Carrier} (hM₀ : D.IsFullLattice M₀) (hN : N.FG)
    (hbound : ∀ k, D.laffailleChain M₀ k ≤ N) :
    ∃ M : Submodule ℤ_[p] D.Carrier, D.IsStronglyDivisibleLat M ∧ M₀ ≤ M ∧ M ≤ N := by
  obtain ⟨M, hM, hle, h0, hN'⟩ := D.laffailleChain_stabilizes_fullLattice hM₀ hN hbound
  exact ⟨M, ⟨hM, D.laffailleOp_eq_of_le_of_tN_eq_tH hM hle hdet ht⟩, h0, hN'⟩

/-- **General Laffaille Existence (from `ℒ`-Stable Bounding Lattice)**:
If `D` is finite-dimensional with `det φ ≠ 0` and `t_N(D) = t_H(D)`, and `N` is a full lattice
with `ℒ(N) ≤ N`, then `N` itself is strongly divisible. -/
theorem isStronglyDivisible_of_le [FiniteDimensional ℚ_[p] D.Carrier]
    (hdet : LinearMap.det D.frob ≠ 0) (ht : D.tN = (D.tH : ℤ))
    {N : Submodule ℤ_[p] D.Carrier} (hN : D.IsFullLattice N) (hle : D.laffailleOp N ≤ N) :
    D.IsStronglyDivisibleLat N :=
  ⟨hN, D.laffailleOp_eq_of_le_of_tN_eq_tH hN hle hdet ht⟩

/-- **Rank-1 Laffaille Existence Theorem**:
Every 1-dimensional filtered `φ`-module `D` over `ℚ_[p]` with weights in `[0, p - 2]`,
`det φ ≠ 0`, and `t_N(D) = t_H(D)` (in particular, every rank-1 weakly admissible module)
admits a strongly divisible lattice. -/
theorem exists_stronglyDivisible_of_finrank_one [FiniteDimensional ℚ_[p] D.Carrier]
    (hdim : Module.finrank ℚ_[p] D.Carrier = 1)
    (hdet : LinearMap.det D.frob ≠ 0) (ht : D.tN = (D.tH : ℤ)) :
    ∃ M : Submodule ℤ_[p] D.Carrier, D.IsStronglyDivisibleLat M := by
  classical
  -- Pick a nonzero vector `e ∈ D` and form the full `ℤ_[p]`-lattice `M = ℤ_[p] · e`.
  have hnt : Nontrivial D.Carrier := Module.nontrivial_of_finrank_eq_succ hdim
  obtain ⟨e, he⟩ := exists_ne (0 : D.Carrier)
  let M : Submodule ℤ_[p] D.Carrier := Submodule.span ℤ_[p] {e}
  have hM_full : D.IsFullLattice M := by
    refine ⟨Submodule.fg_span_singleton e, ?_⟩
    have hsp_ne : Submodule.span ℚ_[p] (M : Set D.Carrier) ≠ ⊥ := by
      intro hbot
      have he_mem : e ∈ Submodule.span ℚ_[p] (M : Set D.Carrier) :=
        Submodule.subset_span (Submodule.subset_span (Set.mem_singleton e))
      rw [hbot, Submodule.mem_bot] at he_mem
      exact he he_mem
    have hfin_le : Module.finrank ℚ_[p] (Submodule.span ℚ_[p] (M : Set D.Carrier)) ≤ 1 := by
      rw [← hdim]
      exact Submodule.finrank_le _
    have hfin_pos : 0 < Module.finrank ℚ_[p] (Submodule.span ℚ_[p] (M : Set D.Carrier)) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr
        ⟨⟨e, Submodule.subset_span (Submodule.subset_span (Set.mem_singleton e))⟩,
         fun h => he (congrArg Subtype.val h)⟩
    exact Submodule.eq_top_of_finrank_eq (by omega)
  -- Use an adapted basis `B` of `M`; its rank is `1`, and its single weight equals `t_H(D)`.
  obtain ⟨B⟩ := D.exists_adaptedBasis hM_full.1
  let bQ : Module.Basis (Fin B.rank) ℚ_[p] D.Carrier := B.toQpBasis hM_full
  have hrank : B.rank = 1 := by
    have h1 := Module.finrank_eq_card_basis bQ
    rw [Fintype.card_fin] at h1
    omega
  -- Show `ℒ(M) ≤ M` using `det φ = eigenvalue`.
  have hle : D.laffailleOp M ≤ M := by
    rw [B.laffailleOp_eq_span, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have hj_unique : ∀ k : Fin B.rank, k = j := fun k => Fin.ext (by omega)
    have hw_eq : B.weight j = D.tH := by
      rw [← B.sum_weight_eq_tH hM_full]
      rw [Finset.sum_eq_single j (fun k _ hkj => absurd (hj_unique k) hkj) (fun h => absurd (Finset.mem_univ j) h)]
    -- In the 1-element basis `bQ`, `D.frob (bQ j) = (LinearMap.det D.frob) • bQ j`.
    have hfrob_eq : D.frob (bQ j) = (LinearMap.det D.frob) • bQ j := by
      have h1 : D.frob (bQ j) = ∑ k : Fin B.rank, (bQ.repr (D.frob (bQ j)) k) • bQ k :=
        (bQ.sum_repr (D.frob (bQ j))).symm
      rw [Finset.sum_eq_single j (fun k _ hkj => absurd (hj_unique k) hkj)
        (fun h => absurd (Finset.mem_univ j) h)] at h1
      have hdet_eq : LinearMap.det D.frob = bQ.repr (D.frob (bQ j)) j := by
        rw [← LinearMap.det_toMatrix bQ]
        have hperm : ∀ σ : Equiv.Perm (Fin B.rank), σ = 1 := fun σ => by
          ext k; exact congrArg Fin.val (hj_unique (σ k)) |>.trans (congrArg Fin.val (hj_unique k)).symm
        rw [Matrix.det_apply, Finset.sum_eq_single (1 : Equiv.Perm (Fin B.rank))
          (fun σ _ hσ => absurd (hperm σ) hσ) (fun h => absurd (Finset.mem_univ 1) h)]
        simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq]
        rw [Finset.prod_eq_single j (fun k _ hkj => absurd (hj_unique k) hkj)
          (fun h => absurd (Finset.mem_univ j) h)]
        exact LinearMap.toMatrix_apply bQ bQ D.frob j j
      rw [hdet_eq]
      exact h1
    -- Hence `((p : ℚ_[p]) ^ (B.weight j))⁻¹ • D.frob (B.basis j) = u • B.basis j` with `v_p(u) = 0`.
    let u : ℚ_[p] := ((p : ℚ_[p]) ^ D.tH)⁻¹ * LinearMap.det D.frob
    have hp_ne : ((p : ℚ_[p]) ^ D.tH)⁻¹ ≠ 0 :=
      inv_ne_zero (pow_ne_zero D.tH (Nat.cast_ne_zero.mpr hp.out.ne_zero))
    have hu_val : Padic.valuation u = 0 := by
      rw [Padic.valuation_mul hp_ne hdet, Padic.valuation_inv,
        Padic.valuation_pow (p : ℚ_[p]) D.tH, Padic.valuation_p]
      change -((D.tH : ℤ) * 1) + D.tN = 0
      omega
    have hu_norm : ‖u‖ ≤ 1 := by
      rw [Padic.norm_le_one_iff_val_nonneg]
      omega
    let uZp : ℤ_[p] := ⟨u, hu_norm⟩
    have hv_eq : ((p : ℚ_[p]) ^ (B.weight j))⁻¹ • D.frob (B.basis j) = uZp • (B.basis j : D.Carrier) := by
      rw [hw_eq, show (B.basis j : D.Carrier) = bQ j from (B.toQpBasis_apply hM_full j).symm,
        hfrob_eq, smul_smul, ← algebraMap_smul ℚ_[p] uZp]
      rfl
    dsimp only
    rw [hv_eq]
    exact M.smul_mem uZp (B.basis j).2
  exact ⟨M, D.isStronglyDivisible_of_le hdet ht hM_full hle⟩

/-- A strict short exact sequence `0 → D₁ → D → D₂ → 0` of filtered `φ`-modules over `ℚ_[p]`. -/
structure StrictShortExact (D₁ D D₂ : FilteredPhiModule p) where
  ι : D₁.Carrier →ₗ[ℚ_[p]] D.Carrier
  π : D.Carrier →ₗ[ℚ_[p]] D₂.Carrier
  inj : Function.Injective ι
  surj : Function.Surjective π
  exact : LinearMap.range ι = LinearMap.ker π
  comm_frob_ι : ∀ x, D.frob (ι x) = ι (D₁.frob x)
  comm_frob_π : ∀ x, D₂.frob (π x) = π (D.frob x)
  strict_ι : ∀ i : ℕ, Submodule.map ι (D₁.fil i) = D.fil i ⊓ LinearMap.range ι
  strict_π : ∀ i : ℕ, Submodule.map π (D.fil i) = D₂.fil i

/-- **Closure of Strongly Divisible Lattices Under Extensions (`0 → D₁ → D → D₂ → 0`)**:
If `D₁` and `D₂` admit strongly divisible lattices `M₁ ⊂ D₁` and `M₂ ⊂ D₂`, then any strict
extension `D` of `D₂` by `D₁` admits a strongly divisible lattice `M ⊂ D`. -/
theorem StrictShortExact.exists_stronglyDivisible {D₁ D D₂ : FilteredPhiModule p}
    (S : StrictShortExact D₁ D D₂)
    {M₁ : Submodule ℤ_[p] D₁.Carrier} (hM₁ : D₁.IsStronglyDivisibleLat M₁)
    {M₂ : Submodule ℤ_[p] D₂.Carrier} (hM₂ : D₂.IsStronglyDivisibleLat M₂) :
    ∃ M : Submodule ℤ_[p] D.Carrier, D.IsStronglyDivisibleLat M := by
  classical
  -- Step 1: Adapted basis `B₂` of `M₂`, lifted to `eLift j ∈ D.fil (w₂ j)` via `S.strict_π`.
  obtain ⟨B₂⟩ := D₂.exists_adaptedBasis hM₂.1.1
  have hlift : ∀ j : Fin B₂.rank, ∃ e : D.Carrier, e ∈ D.fil (B₂.weight j) ∧ S.π e = (B₂.basis j : D₂.Carrier) := by
    intro j
    have hmem : (B₂.basis j : D₂.Carrier) ∈ D₂.fil (B₂.weight j) := by
      have h1 : (B₂.basis j : D₂.Carrier) ∈ M₂ ⊓ D₂.filZp (B₂.weight j) := by
        rw [B₂.fil_eq_span (B₂.weight j)]
        exact Submodule.subset_span ⟨j, show B₂.weight j ≤ B₂.weight j from le_refl _, rfl⟩
      exact h1.2
    rw [← S.strict_π (B₂.weight j)] at hmem
    exact hmem
  choose eLift heLift_fil heLift_pi using hlift
  -- Define the `ℤ_[p]`-linear section `s : M₂ →ₗ[ℤ_[p]] D` sending `B₂.basis j ↦ eLift j`.
  let s : M₂ →ₗ[ℤ_[p]] D.Carrier := B₂.basis.constr ℤ_[p] eLift
  have hs_basis : ∀ j, s (B₂.basis j) = eLift j := fun j => B₂.basis.constr_basis ℤ_[p] eLift j
  have hpi_s : ∀ m : M₂, S.π (s m) = m.1 := by
    intro m
    rw [← B₂.basis.sum_repr m, map_sum]
    simp_rw [map_smul]
    have h1 : S.π (∑ j, B₂.basis.repr m j • s (B₂.basis j)) =
        ∑ j, B₂.basis.repr m j • (B₂.basis j : D₂.Carrier) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← algebraMap_smul ℚ_[p], map_smul, hs_basis j, heLift_pi j, algebraMap_smul]
    rw [h1]
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
  have hs_fil : ∀ (i : ℕ) (m : M₂), m.1 ∈ D₂.fil i → s m ∈ D.fil i := by
    intro i m hm
    have hm_span : m.1 ∈ Submodule.span ℤ_[p] ((fun j => (B₂.basis j : D₂.Carrier)) '' { j | i ≤ B₂.weight j }) := by
      rw [← B₂.fil_eq_span i]
      exact ⟨m.2, hm⟩
    -- Express `s m` by induction on `hm_span` via `s_of_mem`.
    have hmem : ∀ y ∈ Submodule.span ℤ_[p] ((fun j => (B₂.basis j : D₂.Carrier)) '' { j | i ≤ B₂.weight j }),
        ∀ hy : y ∈ M₂, s ⟨y, hy⟩ ∈ D.fil i := by
      intro y hy_span
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy_span
      · rintro _ ⟨j, hj, rfl⟩ hy
        have hsub : (⟨(B₂.basis j : D₂.Carrier), hy⟩ : M₂) = B₂.basis j := Subtype.ext rfl
        rw [hsub, hs_basis j]
        exact D.fil_antitone hj (heLift_fil j)
      · intro hy
        have hsub : (⟨0, hy⟩ : M₂) = 0 := Subtype.ext rfl
        rw [hsub, map_zero]
        exact Submodule.zero_mem _
      · intro y₁ y₂ hy₁ hy₂ ih₁ ih₂ hy12
        have hm1 : y₁ ∈ M₂ := (B₂.fil_eq_span i ▸ hy₁).1
        have hm2 : y₂ ∈ M₂ := (B₂.fil_eq_span i ▸ hy₂).1
        have hsub : (⟨y₁ + y₂, hy12⟩ : M₂) = ⟨y₁, hm1⟩ + ⟨y₂, hm2⟩ := Subtype.ext rfl
        rw [hsub, map_add]
        exact Submodule.add_mem _ (ih₁ hm1) (ih₂ hm2)
      · intro c y₁ hy₁ ih₁ hcy
        have hm1 : y₁ ∈ M₂ := (B₂.fil_eq_span i ▸ hy₁).1
        have hsub : (⟨c • y₁, hcy⟩ : M₂) = c • ⟨y₁, hm1⟩ := Subtype.ext rfl
        rw [hsub, map_smul, ← algebraMap_smul ℚ_[p] c]
        exact Submodule.smul_mem _ _ (ih₁ hm1)
    exact hmem m.1 hm_span m.2
  -- Step 2: Measure the Frobenius defect `err j ∈ ker π = range ι` on each basis vector `eLift j`.
  let v₂ : Fin B₂.rank → D₂.Carrier :=
    fun j => ((p : ℚ_[p]) ^ (B₂.weight j))⁻¹ • D₂.frob (B₂.basis j)
  have hv₂_mem : ∀ j, v₂ j ∈ M₂ := fun j => by
    rw [← hM₂.2, B₂.laffailleOp_eq_span]
    exact Submodule.subset_span ⟨j, rfl⟩
  let err : Fin B₂.rank → D.Carrier :=
    fun j => ((p : ℚ_[p]) ^ (B₂.weight j))⁻¹ • D.frob (eLift j) - s ⟨v₂ j, hv₂_mem j⟩
  have herr_ker : ∀ j, err j ∈ LinearMap.range S.ι := by
    intro j
    rw [S.exact, LinearMap.mem_ker, map_sub, map_smul, ← S.comm_frob_π, heLift_pi j, hpi_s]
    exact sub_self _
  choose u hu using herr_ker
  -- Since `M₁` spans `D₁` over `ℚ_[p]`, clear denominators for `u : Fin B₂.rank → D₁` into `M₁`.
  obtain ⟨B₁⟩ := D₁.exists_adaptedBasis hM₁.1.1
  let b₁Q : Module.Basis (Fin B₁.rank) ℚ_[p] D₁.Carrier := B₁.toQpBasis hM₁.1
  have hclear : ∃ k : ℕ, ∀ j : Fin B₂.rank, (p : ℚ_[p]) ^ k • u j ∈ M₁ := by
    have h1 : ∀ j : Fin B₂.rank, ∃ n : ℕ, (p : ℚ_[p]) ^ n • u j ∈ M₁ := by
      intro j
      obtain ⟨N, z, hNz⟩ := exists_pow_p_mul_mem_zp_fin (p := p) (b₁Q.repr (u j))
      refine ⟨N, ?_⟩
      have hu_eq : u j = ∑ l, b₁Q.repr (u j) l • (B₁.basis l : D₁.Carrier) := by
        simpa only [b₁Q, AdaptedBasis.toQpBasis_apply] using (b₁Q.sum_repr (u j)).symm
      rw [hu_eq, Finset.smul_sum]
      refine Submodule.sum_mem M₁ fun l _ => ?_
      rw [smul_smul, hNz l, algebraMap_smul]
      exact M₁.smul_mem (z l) (B₁.basis l).2
    choose n hn using h1
    refine ⟨Finset.univ.sup n, fun j => ?_⟩
    have hle : n j ≤ Finset.univ.sup n := Finset.le_sup (f := n) (Finset.mem_univ j)
    have hpow : (p : ℚ_[p]) ^ (Finset.univ.sup n) =
        algebraMap ℤ_[p] ℚ_[p] ((p : ℤ_[p]) ^ (Finset.univ.sup n - n j)) * (p : ℚ_[p]) ^ (n j) := by
      rw [map_pow, map_natCast, ← pow_add, Nat.sub_add_cancel hle]
    rw [hpow, mul_smul, algebraMap_smul]
    exact M₁.smul_mem _ (hn j)
  obtain ⟨k, hk⟩ := hclear
  -- Step 3: Define `M := p^{-k} • ι(M₁) ⊔ s(M₂)`.
  let ιZp : D₁.Carrier →ₗ[ℤ_[p]] D.Carrier := S.ι.restrictScalars ℤ_[p]
  let c : ℚ_[p] := ((p : ℚ_[p]) ^ k)⁻¹
  have hc_ne : c ≠ 0 := inv_ne_zero (pow_ne_zero k (Nat.cast_ne_zero.mpr hp.out.ne_zero))
  let M₁' : Submodule ℤ_[p] D.Carrier := D.scaleLattice c (Submodule.map ιZp M₁)
  let M₂' : Submodule ℤ_[p] D.Carrier := Submodule.map s ⊤
  let M : Submodule ℤ_[p] D.Carrier := M₁' ⊔ M₂'
  have herr_M₁' : ∀ j, err j ∈ M₁' := by
    intro j
    refine ⟨S.ι ((p : ℚ_[p]) ^ k • u j), ⟨(p : ℚ_[p]) ^ k • u j, hk j, rfl⟩, ?_⟩
    change c • S.ι ((p : ℚ_[p]) ^ k • u j) = err j
    rw [map_smul, hu j, smul_smul, inv_mul_cancel₀ (pow_ne_zero k (Nat.cast_ne_zero.mpr hp.out.ne_zero)),
      one_smul]
  -- Step 4: Verify `M` is a full lattice.
  have hM_full : D.IsFullLattice M := by
    refine ⟨?_, ?_⟩
    · refine Submodule.FG.sup (D.scaleLattice_fg c (hM₁.1.1.map _)) ?_
      have : Module.Finite ℤ_[p] M₂ := Module.Finite.iff_fg.mpr hM₂.1.1
      have htop : (⊤ : Submodule ℤ_[p] M₂).FG := Module.Finite.fg_top (R := ℤ_[p]) (M := M₂)
      exact htop.map s
    · rw [eq_top_iff]
      intro x _
      -- Write `S.π x` as a `ℚ_[p]`-linear combination of `M₂`, lift via `s`, then remainder lies in `range S.ι`.
      have hπx : S.π x ∈ Submodule.span ℚ_[p] (M₂ : Set D₂.Carrier) := by
        rw [hM₂.1.2]; exact Submodule.mem_top
      have hlift_span : ∀ y ∈ Submodule.span ℚ_[p] (M₂ : Set D₂.Carrier),
          ∃ z ∈ Submodule.span ℚ_[p] (M : Set D.Carrier), S.π z = y := by
        intro y hy
        refine Submodule.span_induction ?_ ⟨0, Submodule.zero_mem _, map_zero S.π⟩ ?_ ?_ hy
        · intro m hm
          refine ⟨s ⟨m, hm⟩, Submodule.subset_span (Submodule.mem_sup_right ⟨⟨m, hm⟩, trivial, rfl⟩), hpi_s ⟨m, hm⟩⟩
        · rintro _ _ _ _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, rfl⟩
          exact ⟨z₁ + z₂, Submodule.add_mem _ hz₁ hz₂, map_add S.π z₁ z₂⟩
        · rintro q _ _ ⟨z, hz, rfl⟩
          exact ⟨q • z, Submodule.smul_mem _ q hz, map_smul S.π q z⟩
      obtain ⟨z, hzM, hzπ⟩ := hlift_span (S.π x) hπx
      have hdiff_ker : x - z ∈ LinearMap.range S.ι := by
        rw [S.exact, LinearMap.mem_ker, map_sub, hzπ, sub_self]
      rcases hdiff_ker with ⟨d₁, hd₁⟩
      have hd₁_span : d₁ ∈ Submodule.span ℚ_[p] (M₁ : Set D₁.Carrier) := by
        rw [hM₁.1.2]; exact Submodule.mem_top
      have hι_span : S.ι d₁ ∈ Submodule.span ℚ_[p] (M : Set D.Carrier) := by
        refine Submodule.span_induction
          (p := fun w _ => S.ι w ∈ Submodule.span ℚ_[p] (M : Set D.Carrier))
          ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
          (fun _ _ _ _ h₁ h₂ => by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
          (fun q _ _ hw => by rw [map_smul]; exact Submodule.smul_mem _ q hw) hd₁_span
        intro m₁ hm₁
        have hcm₁ : c • S.ι m₁ ∈ M :=
          Submodule.mem_sup_left ⟨S.ι m₁, ⟨m₁, hm₁, rfl⟩, rfl⟩
        have h1 : S.ι m₁ = c⁻¹ • (c • S.ι m₁) := by
          rw [smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
        rw [h1]
        exact Submodule.smul_mem _ c⁻¹ (Submodule.subset_span hcm₁)
      have hx_eq : x = S.ι d₁ + z := by rw [hd₁, sub_add_cancel]
      rw [hx_eq]
      exact Submodule.add_mem _ hι_span hzM
  -- Step 5: Verify `ℒ(M) ≤ M`.
  have hle : D.laffailleOp M ≤ M := by
    rw [laffailleOp]
    refine iSup_le fun i => ?_
    rintro _ ⟨x, ⟨hxM, hxFil⟩, rfl⟩
    rcases Submodule.mem_sup.mp hxM with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
    rcases hx₁ with ⟨_, ⟨m₁, hm₁, rfl⟩, rfl⟩
    rcases hx₂ with ⟨m₂, -, rfl⟩
    -- Project to `D₂`: `m₂ = π(c • ι(m₁) + s(m₂)) ∈ D₂.fil i`.
    have hm₂_fil : m₂.1 ∈ D₂.fil i.1 := by
      have hpi_x : S.π (c • S.ι m₁ + s m₂) = m₂.1 := by
        rw [map_add, map_smul, show S.π (S.ι m₁) = 0 from
          LinearMap.mem_ker.mp (S.exact ▸ LinearMap.mem_range_self S.ι m₁),
          smul_zero, zero_add, hpi_s m₂]
      rw [← hpi_x, ← S.strict_π i.1]
      exact ⟨c • S.ι m₁ + s m₂, hxFil, rfl⟩
    have hs_m₂_fil : s m₂ ∈ D.fil i.1 := hs_fil i.1 m₂ hm₂_fil
    have hm₁_fil : m₁ ∈ D₁.fil i.1 := by
      have hcι_fil : c • S.ι m₁ ∈ D.fil i.1 := by
        have hsub : c • S.ι m₁ = (c • S.ι m₁ + s m₂) - s m₂ := (add_sub_cancel_right _ _).symm
        rw [hsub]
        exact Submodule.sub_mem _ hxFil hs_m₂_fil
      have hι_fil : S.ι m₁ ∈ D.fil i.1 ⊓ LinearMap.range S.ι := by
        refine ⟨?_, LinearMap.mem_range_self S.ι m₁⟩
        have h1 := (D.fil i.1).smul_mem c⁻¹ hcι_fil
        rwa [smul_smul, inv_mul_cancel₀ hc_ne, one_smul] at h1
      rw [← S.strict_ι i.1] at hι_fil
      rcases hι_fil with ⟨m₁', hm₁', heq⟩
      rwa [← S.inj heq]
    -- Apply `divFrobMap i.1` to `c • S.ι m₁ + s m₂`.
    rw [map_add]
    refine Submodule.add_mem M ?_ ?_
    · -- First term: `p^{-i} φ(c • ι(m₁)) = c • ι(p^{-i} φ(m₁)) ∈ M₁' ≤ M`.
      apply Submodule.mem_sup_left
      have hdiv₁ : D₁.divFrobMap i.1 m₁ ∈ M₁ := by
        rw [← hM₁.2, laffailleOp]
        exact Submodule.mem_iSup_of_mem i ⟨m₁, ⟨hm₁, hm₁_fil⟩, rfl⟩
      refine ⟨S.ι (D₁.divFrobMap i.1 m₁), ⟨D₁.divFrobMap i.1 m₁, hdiv₁, rfl⟩, ?_⟩
      change c • S.ι (((p : ℚ_[p]) ^ i.1)⁻¹ • D₁.frob m₁) =
        ((p : ℚ_[p]) ^ i.1)⁻¹ • D.frob (c • S.ι m₁)
      rw [map_smul, map_smul, S.comm_frob_ι, smul_comm]
    · -- Second term: `p^{-i} φ(s m₂) ∈ M` by adapted basis expansion of `m₂ ∈ M₂ ⊓ D₂.filZp i.1`.
      have hm₂_span : m₂.1 ∈ Submodule.span ℤ_[p]
          ((fun j => (B₂.basis j : D₂.Carrier)) '' { j | i.1 ≤ B₂.weight j }) := by
        rw [← B₂.fil_eq_span i.1]
        exact ⟨m₂.2, hm₂_fil⟩
      have hdiv_s : ∀ y ∈ Submodule.span ℤ_[p]
          ((fun j => (B₂.basis j : D₂.Carrier)) '' { j | i.1 ≤ B₂.weight j }),
          ∀ hy : y ∈ M₂, D.divFrobMap i.1 (s ⟨y, hy⟩) ∈ M := by
        intro y hy_span
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hy_span
        · rintro _ ⟨j, hj, rfl⟩ hy
          have hsub : (⟨(B₂.basis j : D₂.Carrier), hy⟩ : M₂) = B₂.basis j := Subtype.ext rfl
          rw [hsub, hs_basis j]
          change ((p : ℚ_[p]) ^ i.1)⁻¹ • D.frob (eLift j) ∈ M
          have hpow : ((p : ℚ_[p]) ^ i.1)⁻¹ =
              algebraMap ℤ_[p] ℚ_[p] ((p : ℤ_[p]) ^ (B₂.weight j - i.1)) *
                ((p : ℚ_[p]) ^ (B₂.weight j))⁻¹ := by
            have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
            rw [map_pow, map_natCast,
              show (p : ℚ_[p]) ^ (B₂.weight j) =
                  (p : ℚ_[p]) ^ (B₂.weight j - i.1) * (p : ℚ_[p]) ^ i.1 by
                rw [← pow_add, Nat.sub_add_cancel hj],
              mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hp0), one_mul]
          rw [hpow, mul_smul, algebraMap_smul]
          refine M.smul_mem _ ?_
          have hsplit : ((p : ℚ_[p]) ^ (B₂.weight j))⁻¹ • D.frob (eLift j) =
              err j + s ⟨v₂ j, hv₂_mem j⟩ := (sub_add_cancel _ _).symm
          rw [hsplit]
          exact Submodule.add_mem M (Submodule.mem_sup_left (herr_M₁' j))
            (Submodule.mem_sup_right ⟨⟨v₂ j, hv₂_mem j⟩, trivial, rfl⟩)
        · intro hy
          have hsub : (⟨0, hy⟩ : M₂) = 0 := Subtype.ext rfl
          rw [hsub, map_zero, map_zero]
          exact Submodule.zero_mem M
        · intro y₁ y₂ hy₁ hy₂ ih₁ ih₂ hy12
          have hm1 : y₁ ∈ M₂ := (B₂.fil_eq_span i.1 ▸ hy₁).1
          have hm2 : y₂ ∈ M₂ := (B₂.fil_eq_span i.1 ▸ hy₂).1
          have hsub : (⟨y₁ + y₂, hy12⟩ : M₂) = ⟨y₁, hm1⟩ + ⟨y₂, hm2⟩ := Subtype.ext rfl
          rw [hsub, map_add, map_add]
          exact Submodule.add_mem M (ih₁ hm1) (ih₂ hm2)
        · intro a y₁ hy₁ ih₁ hay
          have hm1 : y₁ ∈ M₂ := (B₂.fil_eq_span i.1 ▸ hy₁).1
          have hsub : (⟨a • y₁, hay⟩ : M₂) = a • ⟨y₁, hm1⟩ := Subtype.ext rfl
          rw [hsub, map_smul, map_smul]
          exact M.smul_mem a (ih₁ hm1)
      exact hdiv_s m₂.1 hm₂_span m₂.2
  -- Step 6: Verify `M ≤ ℒ(M)` directly.
  have hge : M ≤ D.laffailleOp M := by
    refine sup_le ?_ ?_
    · -- `M₁' = c • ι(M₁) = c • ι(ℒ(M₁)) ≤ ℒ(M)`.
      rintro _ ⟨_, ⟨m₁, hm₁, rfl⟩, rfl⟩
      rw [← hM₁.2, laffailleOp_eq_span] at hm₁
      refine Submodule.span_induction
        (p := fun w _ => c • S.ι w ∈ D.laffailleOp M)
        ?_ (by rw [map_zero, smul_zero]; exact Submodule.zero_mem _)
        (fun _ _ _ _ h₁ h₂ => by rw [map_add, smul_add]; exact Submodule.add_mem _ h₁ h₂)
        (fun a _ _ hw => by
          rw [← algebraMap_smul ℚ_[p] a, map_smul, smul_comm, algebraMap_smul]
          exact Submodule.smul_mem _ a hw) hm₁
      rintro _ ⟨_, ⟨i, rfl⟩, ⟨d₁, hd₁M, hd₁Fil, rfl⟩⟩
      rw [laffailleOp]
      refine Submodule.mem_iSup_of_mem i ?_
      refine ⟨c • S.ι d₁, ⟨Submodule.mem_sup_left ⟨S.ι d₁, ⟨d₁, hd₁M, rfl⟩, rfl⟩, ?_⟩, ?_⟩
      · change c • S.ι d₁ ∈ D.fil i.1
        have hι_fil : S.ι d₁ ∈ D.fil i.1 := by
          have hmem : S.ι d₁ ∈ D.fil i.1 ⊓ LinearMap.range S.ι := by
            rw [← S.strict_ι i.1]
            exact ⟨d₁, hd₁Fil, rfl⟩
          exact hmem.1
        exact (D.fil i.1).smul_mem c hι_fil
      · change ((p : ℚ_[p]) ^ i.1)⁻¹ • D.frob (c • S.ι d₁) =
          c • S.ι (((p : ℚ_[p]) ^ i.1)⁻¹ • D₁.frob d₁)
        rw [map_smul, map_smul, S.comm_frob_ι, smul_comm]
    · -- `M₂' = s(M₂) ≤ ℒ(M)` since `M₂ = ℒ(M₂) = span { v₂ j }` and `s(v₂ j) = p^{-w_j} φ(eLift j) - err j`.
      rintro _ ⟨m₂, -, rfl⟩
      have hm₂_span : m₂.1 ∈ Submodule.span ℤ_[p] (Set.range v₂) := by
        rw [← B₂.laffailleOp_eq_span, hM₂.2]
        exact m₂.2
      have hM₁'_le : M₁' ≤ D.laffailleOp M := by
        rintro _ ⟨_, ⟨m₁, hm₁, rfl⟩, rfl⟩
        rw [← hM₁.2, laffailleOp_eq_span] at hm₁
        refine Submodule.span_induction
          (p := fun w _ => c • S.ι w ∈ D.laffailleOp M)
          ?_ (by rw [map_zero, smul_zero]; exact Submodule.zero_mem _)
          (fun _ _ _ _ h₁ h₂ => by rw [map_add, smul_add]; exact Submodule.add_mem _ h₁ h₂)
          (fun a _ _ hw => by
            rw [← algebraMap_smul ℚ_[p] a, map_smul, smul_comm, algebraMap_smul]
            exact Submodule.smul_mem _ a hw) hm₁
        rintro _ ⟨_, ⟨i, rfl⟩, ⟨d₁, hd₁M, hd₁Fil, rfl⟩⟩
        rw [laffailleOp]
        refine Submodule.mem_iSup_of_mem i ?_
        refine ⟨c • S.ι d₁, ⟨Submodule.mem_sup_left ⟨S.ι d₁, ⟨d₁, hd₁M, rfl⟩, rfl⟩, ?_⟩, ?_⟩
        · change c • S.ι d₁ ∈ D.fil i.1
          have hι_fil : S.ι d₁ ∈ D.fil i.1 := by
            have hmem : S.ι d₁ ∈ D.fil i.1 ⊓ LinearMap.range S.ι := by
              rw [← S.strict_ι i.1]
              exact ⟨d₁, hd₁Fil, rfl⟩
            exact hmem.1
          exact (D.fil i.1).smul_mem c hι_fil
        · change ((p : ℚ_[p]) ^ i.1)⁻¹ • D.frob (c • S.ι d₁) =
            c • S.ι (((p : ℚ_[p]) ^ i.1)⁻¹ • D₁.frob d₁)
          rw [map_smul, map_smul, S.comm_frob_ι, smul_comm]
      have hs_mem : ∀ y ∈ Submodule.span ℤ_[p] (Set.range v₂),
          ∀ hy : y ∈ M₂, s ⟨y, hy⟩ ∈ D.laffailleOp M := by
        intro y hy_span
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hy_span
        · rintro _ ⟨j, rfl⟩ hy
          have hsub : s ⟨v₂ j, hy⟩ = ((p : ℚ_[p]) ^ (B₂.weight j))⁻¹ • D.frob (eLift j) - err j := by
            simp only [err, sub_sub_cancel]
          rw [hsub]
          refine Submodule.sub_mem _ ?_ (hM₁'_le (herr_M₁' j))
          rw [laffailleOp]
          refine Submodule.mem_iSup_of_mem ⟨B₂.weight j, B₂.weight_lt j⟩ ?_
          refine ⟨eLift j, ⟨Submodule.mem_sup_right ⟨B₂.basis j, trivial, hs_basis j⟩, heLift_fil j⟩, rfl⟩
        · intro hy
          have hsub : (⟨0, hy⟩ : M₂) = 0 := Subtype.ext rfl
          rw [hsub, map_zero]
          exact Submodule.zero_mem _
        · intro y₁ y₂ hy₁ hy₂ ih₁ ih₂ hy12
          have hm1 : y₁ ∈ M₂ := hM₂.2 ▸ (B₂.laffailleOp_eq_span.symm ▸ hy₁)
          have hm2 : y₂ ∈ M₂ := hM₂.2 ▸ (B₂.laffailleOp_eq_span.symm ▸ hy₂)
          have hsub : (⟨y₁ + y₂, hy12⟩ : M₂) = ⟨y₁, hm1⟩ + ⟨y₂, hm2⟩ := Subtype.ext rfl
          rw [hsub, map_add]
          exact Submodule.add_mem _ (ih₁ hm1) (ih₂ hm2)
        · intro a y₁ hy₁ ih₁ hay
          have hm1 : y₁ ∈ M₂ := hM₂.2 ▸ (B₂.laffailleOp_eq_span.symm ▸ hy₁)
          have hsub : (⟨a • y₁, hay⟩ : M₂) = a • ⟨y₁, hm1⟩ := Subtype.ext rfl
          rw [hsub, map_smul]
          exact Submodule.smul_mem _ a (ih₁ hm1)
      exact hs_mem m₂.1 hm₂_span m₂.2
  exact ⟨M, hM_full, le_antisymm hle hge⟩

/-! ============================================================================================
## Section 5: Rank-2 Laffaille Existence from Weak Admissibility (via Hensel)
============================================================================================ -/

/-- **Hensel's Lemma for `p`-adic Quadratics**:
If `a, b ∈ ℚ_[p]ˣ` satisfy `2 v_p(a) < v_p(b)`, then `X^2 - a X + b = 0` has a root `λ ∈ ℚ_[p]`
with `v_p(λ) = v_p(a)`. -/
lemma exists_root_quadratic_of_val_lt {a b : ℚ_[p]} (ha : a ≠ 0) (hb : b ≠ 0)
    (hval : 2 * Padic.valuation a < Padic.valuation b) :
    ∃ l : ℚ_[p], l ^ 2 - a * l + b = 0 ∧ Padic.valuation l = Padic.valuation a := by
  let c : ℚ_[p] := b / a ^ 2
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  have hc_ne : c ≠ 0 := div_ne_zero hb ha2
  have hc_val : 0 < Padic.valuation c := by
    change 0 < Padic.valuation (b / a ^ 2)
    rw [div_eq_mul_inv, Padic.valuation_mul hb (inv_ne_zero ha2), Padic.valuation_inv,
      Padic.valuation_pow a 2]
    omega
  have hc_norm_lt : ‖c‖ < 1 := by
    rw [Padic.norm_eq_zpow_neg_valuation hc_ne]
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
    exact zpow_lt_one_of_neg₀ hp1 (by omega)
  let cZp : ℤ_[p] := ⟨c, le_of_lt hc_norm_lt⟩
  let F : Polynomial ℤ_[p] := Polynomial.X ^ 2 - Polynomial.X + Polynomial.C cZp
  have hFa : F.aeval (1 : ℤ_[p]) = cZp := by simp [F]
  have hFder : F.derivative.aeval (1 : ℤ_[p]) = 1 := by
    have hd : F.derivative = 2 * Polynomial.X - 1 := by
      simp [F, Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_pow]
      rfl
    rw [hd]
    simp only [map_sub, map_mul, map_ofNat, Polynomial.aeval_X, map_one, mul_one]
    norm_num
  have hnorm : ‖F.aeval (1 : ℤ_[p])‖ < ‖F.derivative.aeval (1 : ℤ_[p])‖ ^ 2 := by
    rw [hFa, hFder, norm_one, one_pow]
    exact hc_norm_lt
  obtain ⟨z, hz_root, hz_dist, -, -⟩ := hensels_lemma hnorm
  have hz_norm : ‖z‖ = 1 := by
    rw [hFder, norm_one] at hz_dist
    have h1 : ‖(1 : ℤ_[p]) + (z - 1)‖ = max ‖(1 : ℤ_[p])‖ ‖z - 1‖ :=
      PadicInt.norm_add_eq_max_of_ne (by rw [norm_one]; exact ne_of_gt hz_dist)
    rw [add_sub_cancel, norm_one, max_eq_left (le_of_lt hz_dist)] at h1
    exact h1
  have hz_ne : (z : ℚ_[p]) ≠ 0 := by
    intro h0
    have : ‖z‖ = 0 := by change ‖(z : ℚ_[p])‖ = 0; rw [h0, norm_zero]
    linarith
  have hz_val : Padic.valuation (z : ℚ_[p]) = 0 := by
    have h1 : ‖(z : ℚ_[p])‖ = 1 := hz_norm
    rw [Padic.norm_eq_zpow_neg_valuation hz_ne] at h1
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : ((p : ℝ) ^ (-Padic.valuation (z : ℚ_[p]))) > 1 :=
        one_lt_zpow₀ hp1 (by omega)
      linarith
    · have : ((p : ℝ) ^ (-Padic.valuation (z : ℚ_[p]))) < 1 :=
        zpow_lt_one_of_neg₀ hp1 (by omega)
      linarith
  refine ⟨a * (z : ℚ_[p]), ?_, ?_⟩
  · have hzeq : (z : ℚ_[p]) ^ 2 - (z : ℚ_[p]) + c = 0 := by
      have h1 : (F.aeval z : ℚ_[p]) = 0 := by rw [hz_root]; rfl
      have h2 : (F.aeval z : ℚ_[p]) = (z : ℚ_[p]) ^ 2 - (z : ℚ_[p]) + c := by
        simp only [F, map_add, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
        change (z ^ 2 - z + cZp : ℤ_[p]) = (z : ℚ_[p]) ^ 2 - (z : ℚ_[p]) + c
        simp only [PadicInt.coe_add, PadicInt.coe_sub, PadicInt.coe_pow]
        rfl
      rwa [← h2]
    have hmul := congrArg (a ^ 2 * ·) hzeq
    simp only [mul_zero] at hmul
    have hre : a ^ 2 * ((z : ℚ_[p]) ^ 2 - (z : ℚ_[p]) + c) = (a * (z : ℚ_[p])) ^ 2 - a * (a * (z : ℚ_[p])) + b := by
      dsimp only [c]
      field_simp [ha]
    rwa [hre] at hmul
  · rw [Padic.valuation_mul ha hz_ne, hz_val, add_zero]

/-- **2×2 Cayley–Hamilton Identity**:
For any endomorphism `f` of a 2-dimensional `ℚ_[p]`-vector space `V`,
`f (f x) - (tr f) • f x + (det f) • x = 0` for all `x ∈ V`. -/
lemma cayley_hamilton_two {V : Type*} [AddCommGroup V] [Module ℚ_[p] V]
    (b : Module.Basis (Fin 2) ℚ_[p] V) (f : V →ₗ[ℚ_[p]] V) (x : V) :
    f (f x) - (LinearMap.trace ℚ_[p] V f) • f x + (LinearMap.det f) • x = 0 := by
  let M : Matrix (Fin 2) (Fin 2) ℚ_[p] := LinearMap.toMatrix b b f
  have htr : LinearMap.trace ℚ_[p] V f = M 0 0 + M 1 1 := by
    rw [LinearMap.trace_eq_matrix_trace ℚ_[p] b f]
    simp [M, Matrix.trace, Fin.sum_univ_two]
  have hdet : LinearMap.det f = M 0 0 * M 1 1 - M 0 1 * M 1 0 := by
    rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  have hf_apply : ∀ j : Fin 2, f (b j) = M 0 j • b 0 + M 1 j • b 1 := fun j => by
    have h := (b.sum_repr (f (b j))).symm
    rw [Fin.sum_univ_two] at h
    simpa only [M, LinearMap.toMatrix_apply] using h
  have hbase : ∀ j : Fin 2, f (f (b j)) - (M 0 0 + M 1 1) • f (b j) + (M 0 0 * M 1 1 - M 0 1 * M 1 0) • b j = 0 := by
    intro j
    fin_cases j
    · change f (f (b 0)) - (M 0 0 + M 1 1) • f (b 0) + (M 0 0 * M 1 1 - M 0 1 * M 1 0) • b 0 = 0
      rw [hf_apply 0, map_add, map_smul, map_smul, hf_apply 0, hf_apply 1]
      module
    · change f (f (b 1)) - (M 0 0 + M 1 1) • f (b 1) + (M 0 0 * M 1 1 - M 0 1 * M 1 0) • b 1 = 0
      rw [hf_apply 1, map_add, map_smul, map_smul, hf_apply 0, hf_apply 1]
      module
  rw [htr, hdet, ← b.sum_repr x, Fin.sum_univ_two]
  simp only [map_add, map_smul, smul_add]
  have h0 := congrArg (b.repr x 0 • ·) (hbase 0)
  have h1 := congrArg (b.repr x 1 • ·) (hbase 1)
  simp only [smul_zero, smul_add, smul_sub, smul_smul] at h0 h1
  have hsum : (b.repr x 0 • f (f (b 0)) - (b.repr x 0 * (M 0 0 + M 1 1)) • f (b 0) +
      (b.repr x 0 * (M 0 0 * M 1 1 - M 0 1 * M 1 0)) • b 0) +
      (b.repr x 1 • f (f (b 1)) - (b.repr x 1 * (M 0 0 + M 1 1)) • f (b 1) +
      (b.repr x 1 * (M 0 0 * M 1 1 - M 0 1 * M 1 0)) • b 1) = 0 := by
    rw [h0, h1, add_zero]
  rw [← hsum]
  module

/-- Any root `l` of `X^2 - (tr f) X + (det f) = 0` on a 2-dimensional space `V` is an
eigenvalue of `f`, yielding a nonzero eigenvector `v` with `f v = l • v`. -/
lemma exists_eigenvector_of_quadratic_root {V : Type*} [AddCommGroup V] [Module ℚ_[p] V]
    [FiniteDimensional ℚ_[p] V] (b : Module.Basis (Fin 2) ℚ_[p] V) (f : V →ₗ[ℚ_[p]] V)
    {l : ℚ_[p]} (hl : l ^ 2 - (LinearMap.trace ℚ_[p] V f) * l + LinearMap.det f = 0) :
    ∃ v : V, v ≠ 0 ∧ f v = l • v := by
  let g : V →ₗ[ℚ_[p]] V := f - l • LinearMap.id
  let M : Matrix (Fin 2) (Fin 2) ℚ_[p] := LinearMap.toMatrix b b f
  have htr : LinearMap.trace ℚ_[p] V f = M 0 0 + M 1 1 := by
    rw [LinearMap.trace_eq_matrix_trace ℚ_[p] b f]
    simp [M, Matrix.trace, Fin.sum_univ_two]
  have hdet : LinearMap.det f = M 0 0 * M 1 1 - M 0 1 * M 1 0 := by
    rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  have hdet_g : LinearMap.det g = 0 := by
    rw [← LinearMap.det_toMatrix b]
    have hgM : LinearMap.toMatrix b b g = M - l • (1 : Matrix (Fin 2) (Fin 2) ℚ_[p]) := by
      simp [g, M, map_sub, map_smul]
    rw [hgM, Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      ↓reduceIte, mul_one, Fin.isValue, show ((0 : Fin 2) = 1) = False by decide,
      show ((1 : Fin 2) = 0) = False by decide, mul_zero, sub_zero]
    rw [htr, hdet] at hl
    linear_combination hl
  have hker_ne : LinearMap.ker g ≠ ⊥ := by
    intro hker
    have hinj : Function.Injective g := LinearMap.ker_eq_bot.mp hker
    have hbij : Function.Bijective g :=
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    have hdet_ne : LinearMap.det g ≠ 0 := by
      let e : V ≃ₗ[ℚ_[p]] V := LinearEquiv.ofBijective g hbij
      have h1 : LinearMap.det (e.toLinearMap.comp e.symm.toLinearMap) = 1 := by
        simp
      rw [LinearMap.det_comp] at h1
      exact left_ne_zero_of_mul_eq_one h1
    exact hdet_ne hdet_g
  obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  refine ⟨v, hv_ne, ?_⟩
  rw [LinearMap.mem_ker] at hv_ker
  exact sub_eq_zero.mp hv_ker

/-- Helper: on a 1-dimensional `φ`-stable subspace `W = span {v}` with `frob v = l • v`,
`t_N(D.restrict W) = Padic.valuation l`. -/
lemma restrict_span_singleton_tN {v : D.Carrier} (hv : v ≠ 0) {l : ℚ_[p]}
    (hfl : D.frob v = l • v) :
    let W := Submodule.span ℚ_[p] {v}
    have hW : Submodule.map D.frob W ≤ W := by
      rw [Submodule.map_span, Set.image_singleton, hfl, Submodule.span_le, Set.singleton_subset_iff]
      exact Submodule.smul_mem W l (Submodule.subset_span (Set.mem_singleton v))
    (D.restrict W hW).tN = Padic.valuation l := by
  intro W hW
  have hvW : v ∈ W := Submodule.subset_span (Set.mem_singleton v)
  let b : Module.Basis (Fin 1) ℚ_[p] W :=
    Module.Basis.mk (v := fun _ : Fin 1 => (⟨v, hvW⟩ : W))
      (by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have h0 : c 0 • v = 0 := by
          have := congrArg Subtype.val hc
          simpa only [Fin.sum_univ_one, SetLike.val_smul, ZeroMemClass.coe_zero] using this
        have hc0 : c 0 = 0 := (smul_eq_zero.mp h0).resolve_right hv
        intro i; fin_cases i; exact hc0)
      (by
        intro x _
        rcases Submodule.mem_span_singleton.mp x.2 with ⟨c, hc⟩
        have hx : x = c • (⟨v, hvW⟩ : W) := Subtype.ext hc.symm
        rw [hx]
        exact Submodule.smul_mem _ c (Submodule.subset_span ⟨0, rfl⟩))
  have hdet_eq : LinearMap.det (D.restrict W hW).frob = l := by
    rw [← LinearMap.det_toMatrix b, Matrix.det_fin_one]
    have happly : (D.restrict W hW).frob (b 0) = l • b 0 := by
      apply Subtype.ext
      simp only [b, Module.Basis.coe_mk]
      exact hfl
    rw [LinearMap.toMatrix_apply, happly, map_smul, Module.Basis.repr_self]
    simp
  rw [tN, hdet_eq]

/-- Helper: if `D.fil r = ⊤`, then for any 1-dimensional `φ`-stable subspace `W`,
`r ≤ (D.restrict W hW).tH`. -/
lemma le_restrict_tH_of_fil_eq_top [FiniteDimensional ℚ_[p] D.Carrier]
    {W : Submodule ℚ_[p] D.Carrier} (hW : Submodule.map D.frob W ≤ W)
    (hW_dim : Module.finrank ℚ_[p] W = 1) {r : ℕ} (hr : D.fil r = ⊤) :
    r ≤ (D.restrict W hW).tH := by
  have hW_nt : Nontrivial W := Module.nontrivial_of_finrank_eq_succ hW_dim
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  let M : Submodule ℤ_[p] (D.restrict W hW).Carrier := Submodule.span ℤ_[p] {w}
  have hM_full : (D.restrict W hW).IsFullLattice M := by
    refine ⟨Submodule.fg_span_singleton w, ?_⟩
    have hfin_le : Module.finrank ℚ_[p] (Submodule.span ℚ_[p] (M : Set W)) ≤ 1 := by
      rw [← hW_dim]; exact Submodule.finrank_le _
    have hfin_pos : 0 < Module.finrank ℚ_[p] (Submodule.span ℚ_[p] (M : Set W)) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr
        ⟨⟨w, Submodule.subset_span (Submodule.subset_span (Set.mem_singleton w))⟩,
         fun h => hw (congrArg Subtype.val h)⟩
    exact Submodule.eq_top_of_finrank_eq (by change Module.finrank ℚ_[p] (Submodule.span ℚ_[p] (M : Set W)) = Module.finrank ℚ_[p] W; omega)
  obtain ⟨B⟩ := (D.restrict W hW).exists_adaptedBasis hM_full.1
  let bQ := B.toQpBasis hM_full
  have hrank : B.rank = 1 := by
    have h1 : Module.finrank ℚ_[p] W = Fintype.card (Fin B.rank) := Module.finrank_eq_card_basis bQ
    rw [Fintype.card_fin] at h1
    omega
  let j0 : Fin B.rank := ⟨0, by omega⟩
  have hj_unique : ∀ k : Fin B.rank, k = j0 := fun k => Fin.ext (by omega)
  have htH_eq : (D.restrict W hW).tH = B.weight j0 := by
    rw [← B.sum_weight_eq_tH hM_full,
      Finset.sum_eq_single j0 (fun k _ hkj => absurd (hj_unique k) hkj)
        (fun h => absurd (Finset.mem_univ j0) h)]
  rw [htH_eq]
  -- Since `D.fil r = ⊤`, `(D.restrict W hW).fil r = ⊤`, so `finrank (fil r) = 1`, hence `r ≤ B.weight j0`.
  have hfil_top : (D.restrict W hW).fil r = ⊤ := by
    ext x
    simp only [Submodule.mem_top, iff_true]
    show x.1 ∈ D.fil r
    rw [hr]; exact Submodule.mem_top
  have hcard := B.finrank_fil hM_full r
  rw [hfil_top, finrank_top] at hcard
  have hne : (Finset.univ.filter (fun j : Fin B.rank => r ≤ B.weight j)).Nonempty := by
    rw [← Finset.card_pos]
    change Module.finrank ℚ_[p] W = _ at hcard
    omega
  obtain ⟨j, hj⟩ := hne
  rw [hj_unique j] at hj
  exact (Finset.mem_filter.mp hj).2

/-- **Quotient of a Filtered `φ`-Module by a `φ`-Stable Subspace `W`**, forming a
`StrictShortExact` sequence `0 → D.restrict W → D → D / W → 0`. -/
@[reducible]
def quotient (W : Submodule ℚ_[p] D.Carrier) (hW : Submodule.map D.frob W ≤ W) :
    FilteredPhiModule p where
  Carrier := D.Carrier ⧸ W
  addCommGroup := inferInstance
  moduleQp := inferInstance
  moduleZp := inferInstance
  isScalarTower := inferInstance
  fil i := Submodule.map W.mkQ (D.fil i)
  fil_zero := by
    rw [D.fil_zero, Submodule.map_top, LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective W)]
  fil_top := by
    rw [D.fil_top, Submodule.map_bot]
  fil_antitone _ _ h := Submodule.map_mono (D.fil_antitone h)
  frob := Submodule.mapQ W W D.frob (fun x hx => hW ⟨x, hx, rfl⟩)

/-- Canonical `StrictShortExact` sequence `0 → D.restrict W → D → D.quotient W → 0`. -/
def strictShortExact_restrict_quotient (W : Submodule ℚ_[p] D.Carrier)
    (hW : Submodule.map D.frob W ≤ W) :
    StrictShortExact (D.restrict W hW) D (D.quotient W hW) where
  ι := W.subtype
  π := W.mkQ
  inj := Subtype.val_injective
  surj := Submodule.mkQ_surjective W
  exact := by rw [Submodule.range_subtype, Submodule.ker_mkQ]
  comm_frob_ι _ := rfl
  comm_frob_π _ := rfl
  strict_ι i := by
    ext x
    simp only [Submodule.mem_map, Submodule.mem_inf, Submodule.range_subtype]
    constructor
    · rintro ⟨⟨y, hyW⟩, hyFil, rfl⟩
      exact ⟨hyFil, hyW⟩
    · rintro ⟨hxFil, hxW⟩
      exact ⟨⟨x, hxW⟩, hxFil, rfl⟩
  strict_π _ := rfl

/-- **Rank-2 Laffaille Existence Theorem (Laffaille 1980, Thm. 3.2 for `dim = 2`)**:
every 2-dimensional weakly admissible filtered `φ`-module `D` over `ℚ_[p]` with weights in
`[0, p - 2]` (whether reducible or irreducible) admits a strongly divisible lattice `M ⊂ D`. -/
theorem exists_stronglyDivisible_of_finrank_two [FiniteDimensional ℚ_[p] D.Carrier]
    (hdim : Module.finrank ℚ_[p] D.Carrier = 2)
    (hwa : D.IsWeaklyAdmissible) :
    ∃ M : Submodule ℤ_[p] D.Carrier, D.IsStronglyDivisibleLat M := by
  classical
  -- Step 1: Extract the two Hodge weights `w_lo ≤ w_hi < p - 1` via an adapted basis of an auxiliary lattice.
  let bInit : Module.Basis (Fin 2) ℚ_[p] D.Carrier :=
    (Module.finBasisOfFinrankEq ℚ_[p] D.Carrier hdim)
  let M₀ : Submodule ℤ_[p] D.Carrier := Submodule.span ℤ_[p] {bInit 0, bInit 1}
  have hM₀_full : D.IsFullLattice M₀ := by
    refine ⟨Submodule.fg_span (Set.toFinite _), ?_⟩
    rw [eq_top_iff, ← bInit.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact Submodule.subset_span (Submodule.subset_span (by simp))
    · exact Submodule.subset_span (Submodule.subset_span (by simp))
  obtain ⟨B⟩ := D.exists_adaptedBasis hM₀_full.1
  let bQ : Module.Basis (Fin B.rank) ℚ_[p] D.Carrier := B.toQpBasis hM₀_full
  have hrank : B.rank = 2 := by
    have h1 := Module.finrank_eq_card_basis bQ
    rw [Fintype.card_fin] at h1
    omega
  let eRank : Fin 2 ≃ Fin B.rank := finCongr hrank.symm
  let b2 : Module.Basis (Fin 2) ℚ_[p] D.Carrier := bQ.reindex eRank.symm
  let w0 : ℕ := B.weight (eRank 0)
  let w1 : ℕ := B.weight (eRank 1)
  let w_lo : ℕ := min w0 w1
  let w_hi : ℕ := max w0 w1
  have hw_lt : w_hi < p - 1 := max_lt (B.weight_lt (eRank 0)) (B.weight_lt (eRank 1))
  have hw_le : w_lo ≤ w_hi := min_le_max
  have hw_sum : w_lo + w_hi = D.tH := by
    have hsum : ∑ j : Fin B.rank, B.weight j = w0 + w1 := by
      rw [← Equiv.sum_comp eRank, Fin.sum_univ_two]
    rw [← B.sum_weight_eq_tH hM₀_full, hsum]
    exact min_add_max w0 w1
  have hfil_lo : D.fil w_lo = ⊤ := by
    have hcard := B.finrank_fil hM₀_full w_lo
    have hall : Finset.univ.filter (fun j : Fin B.rank => w_lo ≤ B.weight j) = Finset.univ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have hj : j = eRank 0 ∨ j = eRank 1 := by
        have h := eRank.apply_symm_apply j
        have h01 : (eRank.symm j).1 = 0 ∨ (eRank.symm j).1 = 1 := by omega
        rcases h01 with h' | h'
        · left; rw [← h, show eRank.symm j = 0 from Fin.ext h']
        · right; rw [← h, show eRank.symm j = 1 from Fin.ext h']
      rcases hj with rfl | rfl
      · exact min_le_left w0 w1
      · exact min_le_right w0 w1
    rw [hall, Finset.card_univ, Fintype.card_fin, hrank] at hcard
    exact Submodule.eq_top_of_finrank_eq (by omega)
  have hfil_hi_succ : D.fil (w_hi + 1) = ⊥ := by
    have hcard := B.finrank_fil hM₀_full (w_hi + 1)
    have hempty : Finset.univ.filter (fun j : Fin B.rank => w_hi + 1 ≤ B.weight j) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro j _
      have hj : j = eRank 0 ∨ j = eRank 1 := by
        have h := eRank.apply_symm_apply j
        have h01 : (eRank.symm j).1 = 0 ∨ (eRank.symm j).1 = 1 := by omega
        rcases h01 with h' | h'
        · left; rw [← h, show eRank.symm j = 0 from Fin.ext h']
        · right; rw [← h, show eRank.symm j = 1 from Fin.ext h']
      rcases hj with rfl | rfl
      · have := le_max_left w0 w1; omega
      · have := le_max_right w0 w1; omega
    rw [hempty, Finset.card_empty] at hcard
    exact Submodule.finrank_eq_zero.mp hcard
  -- Pick a nonzero vector `f₂ ∈ D.fil w_hi`.
  have hfil_hi_pos : 0 < Module.finrank ℚ_[p] (D.fil w_hi) := by
    have hcard := B.finrank_fil hM₀_full w_hi
    rw [hcard, Finset.card_pos]
    by_cases h01 : w0 ≤ w1
    · exact ⟨eRank 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [w_hi, w0, w1, h01]⟩⟩
    · exact ⟨eRank 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [w_hi, w0, w1, le_of_not_ge h01]⟩⟩
  obtain ⟨⟨f₂, hf₂_fil⟩, hf₂_ne_sub⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hfil_hi_pos
  have hf₂_ne : f₂ ≠ 0 := fun h => hf₂_ne_sub (Subtype.ext h)
  -- Step 2: Key trace valuation bound from weak admissibility + Hensel's lemma.
  let a : ℚ_[p] := LinearMap.trace ℚ_[p] D.Carrier D.frob
  let b : ℚ_[p] := LinearMap.det D.frob
  have hb_ne : b ≠ 0 := hwa.1
  have hb_val : Padic.valuation b = (w_lo : ℤ) + (w_hi : ℤ) := by
    have h := hwa.2.1
    change Padic.valuation b = (D.tH : ℤ) at h
    omega
  have ha_val : a ≠ 0 → (w_lo : ℤ) ≤ Padic.valuation a := by
    intro ha_ne
    by_contra hlt
    have h2 : 2 * Padic.valuation a < Padic.valuation b := by omega
    obtain ⟨l, hl_root, hl_val⟩ := exists_root_quadratic_of_val_lt ha_ne hb_ne h2
    obtain ⟨v, hv_ne, hfv⟩ := exists_eigenvector_of_quadratic_root b2 D.frob hl_root
    let W := Submodule.span ℚ_[p] {v}
    have hW : Submodule.map D.frob W ≤ W := by
      rw [Submodule.map_span, Set.image_singleton, hfv, Submodule.span_le, Set.singleton_subset_iff]
      exact Submodule.smul_mem W l (Submodule.subset_span (Set.mem_singleton v))
    have hW_dim : Module.finrank ℚ_[p] W = 1 := finrank_span_singleton hv_ne
    have htN_W : (D.restrict W hW).tN = Padic.valuation l :=
      D.restrict_span_singleton_tN hv_ne hfv
    have htH_W : w_lo ≤ (D.restrict W hW).tH :=
      D.le_restrict_tH_of_fil_eq_top hW hW_dim hfil_lo
    have hwa_W := hwa.2.2 W hW
    omega
  -- Step 3: Split into Case A (`f₂` is not an eigenvector) vs Case B (`f₂` is an eigenvector).
  by_cases heig : ∃ l : ℚ_[p], D.frob f₂ = l • f₂
  · -- **Case B: `f₂ ∈ Fil^{w_hi} D` is an eigenvector of `φ` with eigenvalue `l₁`**.
    rcases heig with ⟨l₁, hl₁⟩
    let W₁ := Submodule.span ℚ_[p] {f₂}
    have hW₁ : Submodule.map D.frob W₁ ≤ W₁ := by
      rw [Submodule.map_span, Set.image_singleton, hl₁, Submodule.span_le, Set.singleton_subset_iff]
      exact Submodule.smul_mem W₁ l₁ (Submodule.subset_span (Set.mem_singleton f₂))
    have hW₁_dim : Module.finrank ℚ_[p] W₁ = 1 := finrank_span_singleton hf₂_ne
    -- Extend `f₂` to a basis `(f₂, e₂)` of `D` to relate `a, b, l₁` and compute the quotient `D / W₁`.
    obtain ⟨e₂, he₂_not⟩ : ∃ e₂ : D.Carrier, e₂ ∉ W₁ := by
      by_contra hall
      push Not at hall
      have htop : W₁ = ⊤ := eq_top_iff.mpr fun x _ => hall x
      have hfin : Module.finrank ℚ_[p] W₁ = Module.finrank ℚ_[p] (⊤ : Submodule ℚ_[p] D.Carrier) := by
        rw [htop]
      rw [hW₁_dim, finrank_top, hdim] at hfin
      omega
    have hli_f2e2 : LinearIndependent ℚ_[p] ![f₂, e₂] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      rw [Fin.sum_univ_two] at hc
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
      have hc1 : c 1 = 0 := by
        by_contra h1
        have he2_mem : e₂ ∈ W₁ := by
          have : e₂ = (-(c 1)⁻¹ * c 0) • f₂ := by
            have h := congrArg ((c 1)⁻¹ • ·) hc
            rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ h1, one_smul, smul_zero] at h
            have h' : e₂ = -(((c 1)⁻¹ * c 0) • f₂) := eq_neg_of_add_eq_zero_right h
            rw [h', ← neg_smul, neg_mul]
          rw [this]
          exact Submodule.smul_mem W₁ _ (Submodule.subset_span (Set.mem_singleton f₂))
        exact he₂_not he2_mem
      rw [hc1, zero_smul, add_zero] at hc
      have hc0 : c 0 = 0 := (smul_eq_zero.mp hc).resolve_right hf₂_ne
      intro i; fin_cases i <;> assumption
    let bExt : Module.Basis (Fin 2) ℚ_[p] D.Carrier :=
      basisOfLinearIndependentOfCardEqFinrank hli_f2e2 (by rw [Fintype.card_fin, hdim])
    have hbExt0 : bExt 0 = f₂ := by
      simp [bExt, coe_basisOfLinearIndependentOfCardEqFinrank]
    have hbExt1 : bExt 1 = e₂ := by
      simp [bExt, coe_basisOfLinearIndependentOfCardEqFinrank]
    let l₂ : ℚ_[p] := bExt.repr (D.frob e₂) 1
    have hmat_frob : LinearMap.toMatrix bExt bExt D.frob =
        !![l₁, bExt.repr (D.frob e₂) 0; 0, l₂] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
      · rw [LinearMap.toMatrix_apply, hbExt0, hl₁, ← hbExt0, map_smul, Module.Basis.repr_self]
        simp
      · rw [LinearMap.toMatrix_apply, hbExt1]
        rfl
      · rw [LinearMap.toMatrix_apply, hbExt0, hl₁, ← hbExt0, map_smul, Module.Basis.repr_self]
        simp
      · rw [LinearMap.toMatrix_apply, hbExt1]
        rfl
    have hb_eq : b = l₁ * l₂ := by
      change LinearMap.det D.frob = l₁ * l₂
      rw [← LinearMap.det_toMatrix bExt, hmat_frob, Matrix.det_fin_two]
      simp
    have ha_eq : a = l₁ + l₂ := by
      change LinearMap.trace ℚ_[p] D.Carrier D.frob = l₁ + l₂
      rw [LinearMap.trace_eq_matrix_trace ℚ_[p] bExt D.frob, hmat_frob]
      simp [Matrix.trace, Fin.sum_univ_two]
    have hl₁_ne : l₁ ≠ 0 := left_ne_zero_of_mul (hb_eq ▸ hb_ne)
    have hl₂_ne : l₂ ≠ 0 := right_ne_zero_of_mul (hb_eq ▸ hb_ne)
    -- Compute `t_H(W₁) = w_hi` (since `f₂ ∈ Fil^{w_hi}` and `Fil^{w_hi+1} = ⊥`) and `t_N(W₁) = v_p(l₁)`.
    have htN_W₁ : (D.restrict W₁ hW₁).tN = Padic.valuation l₁ :=
      D.restrict_span_singleton_tN hf₂_ne hl₁
    have htH_W₁ : (D.restrict W₁ hW₁).tH = w_hi := by
      have hfil_W₁_hi : (D.restrict W₁ hW₁).fil w_hi = ⊤ := by
        ext ⟨x, hx⟩
        simp only [Submodule.mem_top, iff_true]
        rcases Submodule.mem_span_singleton.mp hx with ⟨q, rfl⟩
        exact (D.fil w_hi).smul_mem q hf₂_fil
      have hfil_W₁_succ : (D.restrict W₁ hW₁).fil (w_hi + 1) = ⊥ := by
        ext ⟨x, hx⟩
        simp only [Submodule.mem_bot]
        show x ∈ D.fil (w_hi + 1) ↔ (⟨x, hx⟩ : W₁) = 0
        rw [hfil_hi_succ, Submodule.mem_bot, Subtype.ext_iff]
        rfl
      have hgr_eq : ∀ i ∈ Finset.range (p - 1),
          Module.finrank ℚ_[p] ((D.restrict W₁ hW₁).gr i) = if i = w_hi then 1 else 0 := by
        intro i _
        have hadd := Submodule.finrank_quotient_add_finrank
          (((D.restrict W₁ hW₁).fil (i + 1)).submoduleOf ((D.restrict W₁ hW₁).fil i))
        have hsub_eq : Module.finrank ℚ_[p]
            (((D.restrict W₁ hW₁).fil (i + 1)).submoduleOf ((D.restrict W₁ hW₁).fil i)) =
            Module.finrank ℚ_[p] ((D.restrict W₁ hW₁).fil (i + 1)) := by
          have he : (((D.restrict W₁ hW₁).fil (i + 1)).submoduleOf ((D.restrict W₁ hW₁).fil i)) ≃ₗ[ℚ_[p]]
              ((D.restrict W₁ hW₁).fil (i + 1)) :=
            { toFun := fun x => ⟨x.1.1, x.2⟩
              invFun := fun y => ⟨⟨y.1, (D.restrict W₁ hW₁).fil_antitone (Nat.le_succ i) y.2⟩, y.2⟩
              left_inv := fun _ => rfl, right_inv := fun _ => rfl
              map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
          exact he.finrank_eq
        rw [hsub_eq] at hadd
        change Module.finrank ℚ_[p] ((D.restrict W₁ hW₁).gr i) +
            Module.finrank ℚ_[p] ((D.restrict W₁ hW₁).fil (i + 1)) =
          Module.finrank ℚ_[p] ((D.restrict W₁ hW₁).fil i) at hadd
        by_cases hi : i = w_hi
        · subst hi
          have h1 : Module.finrank ℚ_[p] ((D.restrict W₁ hW₁).fil w_hi) = 1 := by
            rw [hfil_W₁_hi, finrank_top]; exact hW₁_dim
          have h2 : Module.finrank ℚ_[p] ((D.restrict W₁ hW₁).fil (w_hi + 1)) = 0 := by
            rw [hfil_W₁_succ, finrank_bot]
          simp only [↓reduceIte]; omega
        · by_cases hlt : i < w_hi
          · have h1_eq : (D.restrict W₁ hW₁).fil i = ⊤ :=
              top_unique (hfil_W₁_hi ▸ (D.restrict W₁ hW₁).fil_antitone (le_of_lt hlt))
            have h2_eq : (D.restrict W₁ hW₁).fil (i + 1) = ⊤ :=
              top_unique (hfil_W₁_hi ▸ (D.restrict W₁ hW₁).fil_antitone (by omega))
            have h1 : Module.finrank ℚ_[p] ((D.restrict W₁ hW₁).fil i) = 1 := by
              rw [h1_eq, finrank_top]; exact hW₁_dim
            have h2 : Module.finrank ℚ_[p] ((D.restrict W₁ hW₁).fil (i + 1)) = 1 := by
              rw [h2_eq, finrank_top]; exact hW₁_dim
            simp only [hi, ↓reduceIte]; omega
          · have h1 : Module.finrank ℚ_[p] ((D.restrict W₁ hW₁).fil i) = 0 := by
              rw [le_bot_iff.mp (((D.restrict W₁ hW₁).fil_antitone (by omega)).trans_eq hfil_W₁_succ), finrank_bot]
            have h2 : Module.finrank ℚ_[p] ((D.restrict W₁ hW₁).fil (i + 1)) = 0 := by
              rw [le_bot_iff.mp (((D.restrict W₁ hW₁).fil_antitone (by omega)).trans_eq hfil_W₁_succ), finrank_bot]
            simp only [hi, ↓reduceIte]; omega
      rw [tH, Finset.sum_congr rfl (fun i hi => by rw [hgr_eq i hi])]
      simp [Finset.mem_range.mpr hw_lt]
    have hl₁_val_ge : (w_hi : ℤ) ≤ Padic.valuation l₁ := by
      have h := hwa.2.2 W₁ hW₁
      omega
    have hl₂_root : l₂ ^ 2 - a * l₂ + b = 0 := by rw [ha_eq, hb_eq]; ring
    have hl₂_val_ge : (w_lo : ℤ) ≤ Padic.valuation l₂ := by
      obtain ⟨v₂, hv₂_ne, hfv₂⟩ := exists_eigenvector_of_quadratic_root bExt D.frob hl₂_root
      let W₂ := Submodule.span ℚ_[p] {v₂}
      have hW₂ : Submodule.map D.frob W₂ ≤ W₂ := by
        rw [Submodule.map_span, Set.image_singleton, hfv₂, Submodule.span_le, Set.singleton_subset_iff]
        exact Submodule.smul_mem W₂ l₂ (Submodule.subset_span (Set.mem_singleton v₂))
      have hW₂_dim : Module.finrank ℚ_[p] W₂ = 1 := finrank_span_singleton hv₂_ne
      have htN_W₂ : (D.restrict W₂ hW₂).tN = Padic.valuation l₂ :=
        D.restrict_span_singleton_tN hv₂_ne hfv₂
      have htH_W₂ : w_lo ≤ (D.restrict W₂ hW₂).tH :=
        D.le_restrict_tH_of_fil_eq_top hW₂ hW₂_dim hfil_lo
      have hwa_W₂ := hwa.2.2 W₂ hW₂
      omega
    have hl_sum : Padic.valuation l₁ + Padic.valuation l₂ = (w_lo : ℤ) + (w_hi : ℤ) := by
      rw [← Padic.valuation_mul hl₁_ne hl₂_ne, ← hb_eq, hb_val]
    have hl₁_val : Padic.valuation l₁ = (w_hi : ℤ) := by omega
    have hl₂_val : Padic.valuation l₂ = (w_lo : ℤ) := by omega
    -- Now `D.restrict W₁ hW₁` and `D.quotient W₁ hW₁` are both 1-dimensional with `t_N = t_H`.
    have hdet_W₁ : LinearMap.det (D.restrict W₁ hW₁).frob ≠ 0 := by
      have hdet_l1 : LinearMap.det (D.restrict W₁ hW₁).frob = l₁ := by
        have hvW : f₂ ∈ W₁ := Submodule.subset_span (Set.mem_singleton f₂)
        let b1 : Module.Basis (Fin 1) ℚ_[p] W₁ :=
          Module.Basis.mk (v := fun _ : Fin 1 => (⟨f₂, hvW⟩ : W₁))
            (by
              rw [Fintype.linearIndependent_iff]; intro c hc
              have h0' : c 0 • f₂ = 0 := by
                have := congrArg Subtype.val hc
                simpa only [Fin.sum_univ_one, SetLike.val_smul, ZeroMemClass.coe_zero] using this
              intro i; fin_cases i; exact (smul_eq_zero.mp h0').resolve_right hf₂_ne)
            (by
              intro x _; rcases Submodule.mem_span_singleton.mp x.2 with ⟨q, hq⟩
              rw [show x = q • (⟨f₂, hvW⟩ : W₁) from Subtype.ext hq.symm]
              exact Submodule.smul_mem _ q (Submodule.subset_span ⟨0, rfl⟩))
        rw [← LinearMap.det_toMatrix b1, Matrix.det_fin_one, LinearMap.toMatrix_apply]
        have happly : (D.restrict W₁ hW₁).frob (b1 0) = l₁ • b1 0 := by
          apply Subtype.ext
          simp only [b1, Module.Basis.coe_mk]
          exact hl₁
        rw [happly, map_smul, Module.Basis.repr_self]; simp
      rw [hdet_l1]; exact hl₁_ne
    obtain ⟨M₁, hM₁⟩ := (D.restrict W₁ hW₁).exists_stronglyDivisible_of_finrank_one
      hW₁_dim hdet_W₁ (by omega)
    -- Compute `finrank`, `det`, and `tH` of `D.quotient W₁ hW₁`.
    let Q := D.quotient W₁ hW₁
    have hQ_dim : Module.finrank ℚ_[p] Q.Carrier = 1 := by
      have hadd := Submodule.finrank_quotient_add_finrank W₁
      change Module.finrank ℚ_[p] (D.Carrier ⧸ W₁) = 1
      omega
    have hq_ne : W₁.mkQ e₂ ≠ 0 := by
      intro h0
      exact he₂_not ((Submodule.Quotient.mk_eq_zero W₁).mp h0)
    have hQ_frob : Q.frob (W₁.mkQ e₂) = l₂ • W₁.mkQ e₂ := by
      change W₁.mkQ (D.frob e₂) = l₂ • W₁.mkQ e₂
      have he2_eq : D.frob e₂ = bExt.repr (D.frob e₂) 0 • f₂ + l₂ • e₂ := by
        have h := (bExt.sum_repr (D.frob e₂)).symm
        rw [Fin.sum_univ_two, hbExt0, hbExt1] at h
        exact h
      rw [he2_eq, map_add, map_smul, map_smul,
        show W₁.mkQ f₂ = 0 from (Submodule.Quotient.mk_eq_zero W₁).mpr
          (Submodule.subset_span (Set.mem_singleton f₂)),
        smul_zero, zero_add]
    have hdet_Q : LinearMap.det Q.frob = l₂ := by
      let bQ1 : Module.Basis (Fin 1) ℚ_[p] Q.Carrier :=
        Module.Basis.mk (v := fun _ : Fin 1 => W₁.mkQ e₂)
          (by
            rw [Fintype.linearIndependent_iff]; intro c hc
            rw [Fin.sum_univ_one] at hc
            intro i; fin_cases i; exact (smul_eq_zero.mp hc).resolve_right hq_ne)
          (by
            have hfin_pos : 0 < Module.finrank ℚ_[p] (Submodule.span ℚ_[p] (Set.range (fun _ : Fin 1 => W₁.mkQ e₂))) :=
              Module.finrank_pos_iff_exists_ne_zero.mpr
                ⟨⟨W₁.mkQ e₂, Submodule.subset_span ⟨0, rfl⟩⟩, fun h => hq_ne (congrArg Subtype.val h)⟩
            have hfin_le : Module.finrank ℚ_[p] (Submodule.span ℚ_[p] (Set.range (fun _ : Fin 1 => W₁.mkQ e₂))) ≤ 1 := by
              rw [← hQ_dim]; exact Submodule.finrank_le _
            exact (Submodule.eq_top_of_finrank_eq
              (by change Module.finrank ℚ_[p] (Submodule.span ℚ_[p] (Set.range (fun _ : Fin 1 => W₁.mkQ e₂))) =
                    Module.finrank ℚ_[p] Q.Carrier; omega)).ge)
      rw [← LinearMap.det_toMatrix bQ1, Matrix.det_fin_one, LinearMap.toMatrix_apply]
      have happly : Q.frob (bQ1 0) = l₂ • bQ1 0 := by
        simp only [bQ1, Module.Basis.coe_mk]
        exact hQ_frob
      rw [happly, map_smul, Module.Basis.repr_self]; simp
    have htN_Q : Q.tN = (w_lo : ℤ) := by rw [tN, hdet_Q, hl₂_val]
    have htH_Q : Q.tH = w_lo := by
      have hQ_fil_lo : Q.fil w_lo = ⊤ := by
        change Submodule.map W₁.mkQ (D.fil w_lo) = ⊤
        rw [hfil_lo, Submodule.map_top, LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective W₁)]
      have hQ_fil_succ : Q.fil (w_lo + 1) = ⊥ := by
        change Submodule.map W₁.mkQ (D.fil (w_lo + 1)) = ⊥
        by_cases hweq : w_lo = w_hi
        · rw [hweq, hfil_hi_succ, Submodule.map_bot]
        · have hle_w1 : W₁ ≤ D.fil (w_lo + 1) := by
            rw [Submodule.span_le, Set.singleton_subset_iff]
            exact D.fil_antitone (by omega) hf₂_fil
          have hdim_succ : Module.finrank ℚ_[p] (D.fil (w_lo + 1)) = 1 := by
            have hcard := B.finrank_fil hM₀_full (w_lo + 1)
            rw [hcard, ← Finset.card_map eRank.symm.toEmbedding]
            have hfin2 : (Finset.univ.filter (fun j : Fin B.rank => w_lo + 1 ≤ B.weight j)).map
                eRank.symm.toEmbedding =
                Finset.univ.filter (fun i : Fin 2 => w_lo + 1 ≤ B.weight (eRank i)) := by
              ext i
              simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
                Equiv.toEmbedding_apply]
              constructor
              · rintro ⟨j, hj, rfl⟩; simpa using hj
              · intro hi; exact ⟨eRank i, hi, eRank.symm_apply_apply i⟩
            rw [hfin2]
            by_cases h01 : w0 ≤ w1
            · have hset : Finset.univ.filter (fun i : Fin 2 => w_lo + 1 ≤ B.weight (eRank i)) = {1} := by
                ext i; fin_cases i <;> simp [w_lo, w0, w1] <;> omega
              rw [hset]; rfl
            · have hset : Finset.univ.filter (fun i : Fin 2 => w_lo + 1 ≤ B.weight (eRank i)) = {0} := by
                ext i; fin_cases i <;> simp [w_lo, w0, w1] <;> omega
              rw [hset]; rfl
          have heq_W₁ : W₁ = D.fil (w_lo + 1) :=
            Submodule.eq_of_le_of_finrank_eq hle_w1 (by omega)
          rw [← heq_W₁, eq_bot_iff]
          rintro _ ⟨x, hx, rfl⟩
          exact (Submodule.Quotient.mk_eq_zero W₁).mpr hx
      have hgr_eq : ∀ i ∈ Finset.range (p - 1),
          Module.finrank ℚ_[p] (Q.gr i) = if i = w_lo then 1 else 0 := by
        intro i _
        have hadd := Submodule.finrank_quotient_add_finrank ((Q.fil (i + 1)).submoduleOf (Q.fil i))
        have hsub_eq : Module.finrank ℚ_[p] ((Q.fil (i + 1)).submoduleOf (Q.fil i)) =
            Module.finrank ℚ_[p] (Q.fil (i + 1)) := by
          have he : ((Q.fil (i + 1)).submoduleOf (Q.fil i)) ≃ₗ[ℚ_[p]] Q.fil (i + 1) :=
            { toFun := fun x => ⟨x.1.1, x.2⟩
              invFun := fun y => ⟨⟨y.1, Q.fil_antitone (Nat.le_succ i) y.2⟩, y.2⟩
              left_inv := fun _ => rfl, right_inv := fun _ => rfl
              map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
          exact he.finrank_eq
        rw [hsub_eq] at hadd
        change Module.finrank ℚ_[p] (Q.gr i) + Module.finrank ℚ_[p] (Q.fil (i + 1)) =
          Module.finrank ℚ_[p] (Q.fil i) at hadd
        by_cases hi : i = w_lo
        · subst hi
          have h1 : Module.finrank ℚ_[p] (Q.fil w_lo) = 1 := by
            rw [hQ_fil_lo, finrank_top]; exact hQ_dim
          have h2 : Module.finrank ℚ_[p] (Q.fil (w_lo + 1)) = 0 := by
            rw [hQ_fil_succ, finrank_bot]
          simp only [↓reduceIte]; omega
        · by_cases hlt : i < w_lo
          · have h1_eq : Q.fil i = ⊤ := top_unique (hQ_fil_lo ▸ Q.fil_antitone (le_of_lt hlt))
            have h2_eq : Q.fil (i + 1) = ⊤ := top_unique (hQ_fil_lo ▸ Q.fil_antitone (by omega))
            have h1 : Module.finrank ℚ_[p] (Q.fil i) = 1 := by rw [h1_eq, finrank_top]; exact hQ_dim
            have h2 : Module.finrank ℚ_[p] (Q.fil (i + 1)) = 1 := by rw [h2_eq, finrank_top]; exact hQ_dim
            simp only [hi, ↓reduceIte]; omega
          · have h1 : Module.finrank ℚ_[p] (Q.fil i) = 0 := by
              rw [le_bot_iff.mp ((Q.fil_antitone (by omega)).trans_eq hQ_fil_succ), finrank_bot]
            have h2 : Module.finrank ℚ_[p] (Q.fil (i + 1)) = 0 := by
              rw [le_bot_iff.mp ((Q.fil_antitone (by omega)).trans_eq hQ_fil_succ), finrank_bot]
            simp only [hi, ↓reduceIte]; omega
      rw [tH, Finset.sum_congr rfl (fun i hi => by rw [hgr_eq i hi])]
      simp [Finset.mem_range.mpr (lt_of_le_of_lt hw_le hw_lt)]
    obtain ⟨M₂, hM₂⟩ := Q.exists_stronglyDivisible_of_finrank_one hQ_dim (hdet_Q ▸ hl₂_ne) (by omega)
    exact (D.strictShortExact_restrict_quotient W₁ hW₁).exists_stronglyDivisible hM₁ hM₂
  · -- **Case A: `f₂ ∈ Fil^{w_hi} D` is not an eigenvector of `φ`**
    -- Set `f₁ := p^{-w_hi} φ(f₂)` and `M := ℤ_[p] · f₁ + ℤ_[p] · f₂`.
    push Not at heig
    let f₁ : D.Carrier := ((p : ℚ_[p]) ^ w_hi)⁻¹ • D.frob f₂
    have hli : LinearIndependent ℚ_[p] ![f₁, f₂] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      rw [Fin.sum_univ_two] at hc
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
      have hc0 : c 0 = 0 := by
        by_contra h0
        have hfrob_eq : D.frob f₂ = (-(c 0)⁻¹ * (p : ℚ_[p]) ^ w_hi * c 1) • f₂ := by
          have h1 : f₁ = (-(c 0)⁻¹ * c 1) • f₂ := by
            have h := congrArg ((c 0)⁻¹ • ·) hc
            rw [smul_add, smul_smul, inv_mul_cancel₀ h0, one_smul, smul_smul, smul_zero] at h
            have h' : f₁ = -(((c 0)⁻¹ * c 1) • f₂) := eq_neg_of_add_eq_zero_left h
            rw [h', ← neg_smul, neg_mul]
          have h2 := congrArg ((p : ℚ_[p]) ^ w_hi • ·) h1
          dsimp only [f₁] at h2
          rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero w_hi (Nat.cast_ne_zero.mpr hp.out.ne_zero)),
            one_smul, smul_smul] at h2
          rw [h2]
          congr 1; ring
        exact heig _ hfrob_eq
      rw [hc0, zero_smul, zero_add] at hc
      have hc1 : c 1 = 0 := (smul_eq_zero.mp hc).resolve_right hf₂_ne
      intro i; fin_cases i <;> assumption
    let bM : Module.Basis (Fin 2) ℚ_[p] D.Carrier :=
      basisOfLinearIndependentOfCardEqFinrank hli (by rw [Fintype.card_fin, hdim])
    let M : Submodule ℤ_[p] D.Carrier := Submodule.span ℤ_[p] {f₁, f₂}
    have hM_full : D.IsFullLattice M := by
      refine ⟨Submodule.fg_span (Set.toFinite _), ?_⟩
      rw [eq_top_iff, ← bM.span_eq, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact Submodule.subset_span (Submodule.subset_span (by simp [bM]))
      · exact Submodule.subset_span (Submodule.subset_span (by simp [bM]))
    -- Key Cayley–Hamilton formula: `p^{-w_lo} φ(f₁) = (p^{-w_lo} a) • f₁ - (p^{-(w_lo+w_hi)} b) • f₂ ∈ M`.
    have hdiv_f1 : ((p : ℚ_[p]) ^ w_lo)⁻¹ • D.frob f₁ ∈ M := by
      have hch := cayley_hamilton_two bM D.frob f₂
      have hff : D.frob (D.frob f₂) = a • D.frob f₂ - b • f₂ := by
        rw [← sub_eq_zero]
        have hch' : D.frob (D.frob f₂) - a • D.frob f₂ + b • f₂ = 0 := hch
        rw [← hch']
        module
      have hf1_frob : D.frob f₁ = a • f₁ - (((p : ℚ_[p]) ^ w_hi)⁻¹ * b) • f₂ := by
        dsimp only [f₁]
        rw [map_smul, hff, smul_sub, smul_comm, smul_smul, smul_smul]
      have hdiv_eq : ((p : ℚ_[p]) ^ w_lo)⁻¹ • D.frob f₁ =
          (((p : ℚ_[p]) ^ w_lo)⁻¹ * a) • f₁ - (((p : ℚ_[p]) ^ (w_lo + w_hi))⁻¹ * b) • f₂ := by
        rw [hf1_frob, smul_sub, smul_smul, smul_smul, smul_smul,
          show ((p : ℚ_[p]) ^ w_lo)⁻¹ * (((p : ℚ_[p]) ^ w_hi)⁻¹ * b) =
              ((p : ℚ_[p]) ^ (w_lo + w_hi))⁻¹ * b by
            rw [pow_add, mul_inv, mul_assoc]]
      rw [hdiv_eq]
      have hca_norm : ‖((p : ℚ_[p]) ^ w_lo)⁻¹ * a‖ ≤ 1 := by
        by_cases ha0 : a = 0
        · simp [ha0]
        · rw [Padic.norm_le_one_iff_val_nonneg,
            Padic.valuation_mul (inv_ne_zero (pow_ne_zero w_lo (Nat.cast_ne_zero.mpr hp.out.ne_zero))) ha0,
            Padic.valuation_inv, Padic.valuation_pow (p : ℚ_[p]) w_lo, Padic.valuation_p]
          have := ha_val ha0
          omega
      have hcb_norm : ‖((p : ℚ_[p]) ^ (w_lo + w_hi))⁻¹ * b‖ ≤ 1 := by
        rw [Padic.norm_le_one_iff_val_nonneg,
          Padic.valuation_mul (inv_ne_zero (pow_ne_zero (w_lo + w_hi) (Nat.cast_ne_zero.mpr hp.out.ne_zero))) hb_ne,
          Padic.valuation_inv, Padic.valuation_pow (p : ℚ_[p]) (w_lo + w_hi), Padic.valuation_p]
        omega
      let caZp : ℤ_[p] := ⟨((p : ℚ_[p]) ^ w_lo)⁻¹ * a, hca_norm⟩
      let cbZp : ℤ_[p] := ⟨((p : ℚ_[p]) ^ (w_lo + w_hi))⁻¹ * b, hcb_norm⟩
      have h1 : (((p : ℚ_[p]) ^ w_lo)⁻¹ * a) • f₁ = caZp • f₁ := algebraMap_smul ℚ_[p] caZp f₁
      have h2 : (((p : ℚ_[p]) ^ (w_lo + w_hi))⁻¹ * b) • f₂ = cbZp • f₂ := algebraMap_smul ℚ_[p] cbZp f₂
      rw [h1, h2]
      exact Submodule.sub_mem M
        (M.smul_mem caZp (Submodule.subset_span (by simp)))
        (M.smul_mem cbZp (Submodule.subset_span (by simp)))
    have hdiv_f2 : ((p : ℚ_[p]) ^ w_hi)⁻¹ • D.frob f₂ ∈ M :=
      Submodule.subset_span (by simp [f₁])
    -- Now verify `D.laffailleOp M ≤ M` for all `i < p - 1`.
    have hle : D.laffailleOp M ≤ M := by
      rw [laffailleOp]
      refine iSup_le fun i => ?_
      rintro _ ⟨x, ⟨hxM, hxFil⟩, rfl⟩
      by_cases hi_lo : i.1 ≤ w_lo
      · -- `i ≤ w_lo`: `M = ℤ_[p] f₁ + ℤ_[p] f₂`, both `p^{-i} φ(f₁), p^{-i} φ(f₂) ∈ M`.
        refine Submodule.span_induction
          (p := fun y _ => D.divFrobMap i.1 y ∈ M)
          ?_ (by rw [map_zero]; exact Submodule.zero_mem M)
          (fun _ _ _ _ h₁ h₂ => by rw [map_add]; exact Submodule.add_mem M h₁ h₂)
          (fun c _ _ hy => by rw [map_smul]; exact M.smul_mem c hy) hxM
        intro y hy
        rcases hy with hy1 | hy2
        · rw [hy1]
          change ((p : ℚ_[p]) ^ i.1)⁻¹ • D.frob f₁ ∈ M
          have hpow : ((p : ℚ_[p]) ^ i.1)⁻¹ =
              algebraMap ℤ_[p] ℚ_[p] ((p : ℤ_[p]) ^ (w_lo - i.1)) * ((p : ℚ_[p]) ^ w_lo)⁻¹ := by
            have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
            rw [map_pow, map_natCast,
              show (p : ℚ_[p]) ^ w_lo = (p : ℚ_[p]) ^ (w_lo - i.1) * (p : ℚ_[p]) ^ i.1 by
                rw [← pow_add, Nat.sub_add_cancel hi_lo],
              mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hp0), one_mul]
          rw [hpow, mul_smul, algebraMap_smul]
          exact M.smul_mem _ hdiv_f1
        · rw [hy2]
          change ((p : ℚ_[p]) ^ i.1)⁻¹ • D.frob f₂ ∈ M
          have hi_hi : i.1 ≤ w_hi := le_trans hi_lo hw_le
          have hpow : ((p : ℚ_[p]) ^ i.1)⁻¹ =
              algebraMap ℤ_[p] ℚ_[p] ((p : ℤ_[p]) ^ (w_hi - i.1)) * ((p : ℚ_[p]) ^ w_hi)⁻¹ := by
            have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
            rw [map_pow, map_natCast,
              show (p : ℚ_[p]) ^ w_hi = (p : ℚ_[p]) ^ (w_hi - i.1) * (p : ℚ_[p]) ^ i.1 by
                rw [← pow_add, Nat.sub_add_cancel hi_hi],
              mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hp0), one_mul]
          rw [hpow, mul_smul, algebraMap_smul]
          exact M.smul_mem _ hdiv_f2
      · by_cases hi_hi : i.1 ≤ w_hi
        · -- `w_lo < i ≤ w_hi`: `dim (D.fil i) = 1`, so `D.fil i = ℚ_[p] · f₂`, hence `x ∈ ℤ_[p] · f₂`.
          have hdim_i : Module.finrank ℚ_[p] (D.fil i.1) = 1 := by
            have hcard := B.finrank_fil hM₀_full i.1
            rw [hcard, ← Finset.card_map eRank.symm.toEmbedding]
            have hfin2 : (Finset.univ.filter (fun j : Fin B.rank => i.1 ≤ B.weight j)).map
                eRank.symm.toEmbedding =
                Finset.univ.filter (fun k : Fin 2 => i.1 ≤ B.weight (eRank k)) := by
              ext k
              simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
                Equiv.toEmbedding_apply]
              constructor
              · rintro ⟨j, hj, rfl⟩; simpa using hj
              · intro hk; exact ⟨eRank k, hk, eRank.symm_apply_apply k⟩
            rw [hfin2]
            by_cases h01 : w0 ≤ w1
            · have hset : Finset.univ.filter (fun k : Fin 2 => i.1 ≤ B.weight (eRank k)) = {1} := by
                ext k; fin_cases k <;> simp <;> omega
              rw [hset]; rfl
            · have hset : Finset.univ.filter (fun k : Fin 2 => i.1 ≤ B.weight (eRank k)) = {0} := by
                ext k; fin_cases k <;> simp <;> omega
              rw [hset]; rfl
          have hfil_eq : Submodule.span ℚ_[p] {f₂} = D.fil i.1 :=
            Submodule.eq_of_le_of_finrank_eq
              (by rw [Submodule.span_le, Set.singleton_subset_iff]; exact D.fil_antitone hi_hi hf₂_fil)
              (by rw [finrank_span_singleton hf₂_ne, hdim_i])
          have hx_sp : x ∈ Submodule.span ℚ_[p] {f₂} := hfil_eq.symm ▸ hxFil
          rcases Submodule.mem_span_singleton.mp hx_sp with ⟨q, rfl⟩
          -- Since `q • f₂ ∈ M = ℤ_[p] f₁ + ℤ_[p] f₂` and `(f₁, f₂)` is linearly independent, `q ∈ ℤ_[p]`.
          have hq_zp : ∃ z : ℤ_[p], algebraMap ℤ_[p] ℚ_[p] z = q := by
            have hmem : q • f₂ ∈ Submodule.span ℤ_[p] {f₁, f₂} := hxM
            rw [Submodule.mem_span_pair] at hmem
            rcases hmem with ⟨z₁, z₂, hz⟩
            have hlin : (algebraMap ℤ_[p] ℚ_[p] z₁) • f₁ + (algebraMap ℤ_[p] ℚ_[p] z₂ - q) • f₂ = 0 := by
              rw [sub_smul, algebraMap_smul, algebraMap_smul, ← add_sub_assoc, hz, sub_self]
            have h0 := Fintype.linearIndependent_iff.mp hli
              ![algebraMap ℤ_[p] ℚ_[p] z₁, algebraMap ℤ_[p] ℚ_[p] z₂ - q] (by
                rw [Fin.sum_univ_two]
                simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] using hlin) 1
            exact ⟨z₂, sub_eq_zero.mp h0⟩
          rcases hq_zp with ⟨z, rfl⟩
          rw [algebraMap_smul, map_smul]
          refine M.smul_mem z ?_
          change ((p : ℚ_[p]) ^ i.1)⁻¹ • D.frob f₂ ∈ M
          have hpow : ((p : ℚ_[p]) ^ i.1)⁻¹ =
              algebraMap ℤ_[p] ℚ_[p] ((p : ℤ_[p]) ^ (w_hi - i.1)) * ((p : ℚ_[p]) ^ w_hi)⁻¹ := by
            have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
            rw [map_pow, map_natCast,
              show (p : ℚ_[p]) ^ w_hi = (p : ℚ_[p]) ^ (w_hi - i.1) * (p : ℚ_[p]) ^ i.1 by
                rw [← pow_add, Nat.sub_add_cancel hi_hi],
              mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hp0), one_mul]
          rw [hpow, mul_smul, algebraMap_smul]
          exact M.smul_mem _ hdiv_f2
        · -- `i > w_hi`: `D.fil i = ⊥`, so `x = 0`.
          have hbot : D.fil i.1 = ⊥ :=
            le_bot_iff.mp ((D.fil_antitone (by omega)).trans_eq hfil_hi_succ)
          have hx0 : x = 0 := (Submodule.mem_bot ℚ_[p]).mp (hbot ▸ hxFil)
          rw [hx0, map_zero]
          exact Submodule.zero_mem M
    exact ⟨M, D.isStronglyDivisible_of_le hwa.1 hwa.2.1 hM_full hle⟩

end FilteredPhiModule

/-! ============================================================================================
## Section 6: Bridge to `D_cris(ρ)` and `StronglyDivisibleLattice.IsStronglyDivisible`
============================================================================================ -/

section DcrisBridge

variable {p : ℕ} [hp : ThePrime p] {Γ : Type*} [Group Γ] [OverGp Γ p]
  {T : Type*} [AddCommGroup T] [Module ℤ_[p] T]

/-- Equip `D_cris(ρ)` (with Hodge–Tate weights in `[0, p - 2]`) with its canonical
`FilteredPhiModule p` structure over `ℚ_[p]`, using the canonical `ℤ_[p]`-action (which agrees
with `Dcris.moduleCoeff (R := ℤ_[p]) ρ` by `Dcris.coeffAction_algebraMap_zp`), `Dcris.hodgeFil`
as the filtration, and `Dcris.frobQp` as Frobenius. -/
@[reducible]
def Dcris.toFilteredPhiModule (ρ : Representation ℤ_[p] Γ T)
    (hfil_zero : Dcris.hodgeFil (p := p) ρ 0 = ⊤)
    (hfil_top : Dcris.hodgeFil (p := p) ρ ((p - 1 : ℕ) : ℤ) = ⊥) :
    FilteredPhiModule p where
  Carrier := Dcris (p := p) ρ
  addCommGroup := inferInstance
  moduleQp := inferInstance
  moduleZp := inferInstance
  isScalarTower := inferInstance
  fil i := (Dcris.hodgeFil (p := p) ρ (i : ℤ)).restrictScalars ℚ_[p]
  fil_zero := by
    ext d
    simp only [Submodule.mem_top, iff_true]
    change d ∈ Dcris.hodgeFil (p := p) ρ 0
    rw [hfil_zero]; exact Submodule.mem_top
  fil_top := by
    ext d
    simp only [Submodule.mem_bot]
    change d ∈ Dcris.hodgeFil (p := p) ρ ((p - 1 : ℕ) : ℤ) ↔ d = 0
    rw [hfil_top, Submodule.mem_bot]
  fil_antitone _ _ h _ hd := Dcris.hodgeFil_antitone (p := p) ρ (Int.ofNat_le.mpr h) hd
  frob := Dcris.frobQp (p := p) ρ

/-- The `ℤ_[p]`-action `Dcris.coeffAction` agrees with the canonical `ℤ_[p]`-action on `D_cris(ρ)`. -/
private lemma Dcris.coeffAction_zp_eq_smul (ρ : Representation ℤ_[p] Γ T) (c : ℤ_[p]) (d : Dcris (p := p) ρ) :
    Dcris.coeffAction (p := p) ρ c d = c • d := by
  have h := Dcris.coeffAction_algebraMap_zp (p := p) ρ c d
  change Dcris.coeffAction (p := p) ρ c d = (algebraMap ℤ_[p] ℚ_[p] c) • d at h
  rw [h, algebraMap_smul]

/-- Transport a `ℤ_[p]`-submodule `M ⊂ D_cris(ρ)` from the canonical `ℤ_[p]`-module structure
to the `Dcris.moduleCoeff (R := ℤ_[p]) ρ` module structure (same carrier, since the two actions
agree by `Dcris.coeffAction_zp_eq_smul`). -/
def Dcris.toCoeffSubmodule (ρ : Representation ℤ_[p] Γ T)
    (M : Submodule ℤ_[p] (Dcris (p := p) ρ)) :
    @Submodule ℤ_[p] (Dcris (p := p) ρ) _ _ (Dcris.moduleCoeff (p := p) ρ) :=
  letI : Module ℤ_[p] (Dcris (p := p) ρ) := Dcris.moduleCoeff (p := p) ρ
  { carrier := M.carrier
    add_mem' := M.add_mem'
    zero_mem' := M.zero_mem'
    smul_mem' := fun c {d} hd => by
      change Dcris.coeffAction (p := p) ρ c d ∈ M
      rw [Dcris.coeffAction_zp_eq_smul]
      exact M.smul_mem c hd }

lemma Dcris.mem_toCoeffSubmodule (ρ : Representation ℤ_[p] Γ T)
    (M : Submodule ℤ_[p] (Dcris (p := p) ρ)) (d : Dcris (p := p) ρ) :
    d ∈ Dcris.toCoeffSubmodule (p := p) ρ M ↔ d ∈ M := Iff.rfl

/-- `Submodule.span` under `Dcris.moduleCoeff ρ` agrees with `toCoeffSubmodule` of the canonical
`ℤ_[p]`-span. -/
lemma Dcris.span_toCoeffSubmodule (ρ : Representation ℤ_[p] Γ T) (s : Set (Dcris (p := p) ρ)) :
    @Submodule.span ℤ_[p] (Dcris (p := p) ρ) _ _ (Dcris.moduleCoeff (p := p) ρ) s =
      Dcris.toCoeffSubmodule (p := p) ρ (Submodule.span ℤ_[p] s) := by
  apply le_antisymm
  · refine (@Submodule.span_le ℤ_[p] (Dcris (p := p) ρ) _ _ (Dcris.moduleCoeff (p := p) ρ) s _).mpr ?_
    intro x hx
    exact Submodule.subset_span hx
  · intro x hx
    rw [Dcris.mem_toCoeffSubmodule] at hx
    let S := @Submodule.span ℤ_[p] (Dcris (p := p) ρ) _ _ (Dcris.moduleCoeff (p := p) ρ) s
    refine Submodule.span_induction (p := fun y _ => y ∈ S)
      (fun y hy => @Submodule.subset_span ℤ_[p] (Dcris (p := p) ρ) _ _ (Dcris.moduleCoeff (p := p) ρ) s y hy)
      S.zero_mem (fun _ _ _ _ h₁ h₂ => S.add_mem h₁ h₂)
      (fun c y _ hy => by
        rw [← Dcris.coeffAction_zp_eq_smul (p := p) ρ c y]
        exact S.smul_mem c hy) hx

lemma Dcris.toCoeffSubmodule_fg (ρ : Representation ℤ_[p] Γ T)
    {M : Submodule ℤ_[p] (Dcris (p := p) ρ)} (hM : M.FG) :
    let _ : Module ℤ_[p] (Dcris (p := p) ρ) := Dcris.moduleCoeff (p := p) ρ
    (Dcris.toCoeffSubmodule (p := p) ρ M).FG := by
  rcases hM with ⟨s, hs⟩
  refine ⟨s, ?_⟩
  rw [Dcris.span_toCoeffSubmodule, hs]

/-- **Bridge Theorem**: Any `ℤ_[p]`-submodule `M ⊂ D_cris(ρ)` fixed by the Laffaille operator
`ℒ(M) = M` satisfies `StronglyDivisibleLattice.IsStronglyDivisible (p := p) ρ (toCoeffSubmodule ρ M)`. -/
theorem Dcris.isStronglyDivisible_of_laffailleOp_eq (ρ : Representation ℤ_[p] Γ T)
    (hfil_zero : Dcris.hodgeFil (p := p) ρ 0 = ⊤)
    (hfil_top : Dcris.hodgeFil (p := p) ρ ((p - 1 : ℕ) : ℤ) = ⊥)
    (M : Submodule ℤ_[p] (Dcris (p := p) ρ))
    (hL : (Dcris.toFilteredPhiModule (p := p) ρ hfil_zero hfil_top).laffailleOp M = M) :
    IsStronglyDivisible (p := p) ρ (Dcris.toCoeffSubmodule (p := p) ρ M) where
  fil_zero d _ := by rw [hfil_zero]; exact Submodule.mem_top
  fil_top d _ hd := by rw [hfil_top, Submodule.mem_bot] at hd; exact hd
  divFrob_mem i d hdM hdFil := by
    rw [Dcris.mem_toCoeffSubmodule] at hdM ⊢
    by_cases hi : i < p - 1
    · rw [← hL, FilteredPhiModule.laffailleOp]
      exact Submodule.mem_iSup_of_mem ⟨i, hi⟩ ⟨d, ⟨hdM, hdFil⟩, rfl⟩
    · have hge : ((p - 1 : ℕ) : ℤ) ≤ (i : ℤ) := Int.ofNat_le.mpr (by omega)
      have hd0 : d = 0 := by
        have hbot := Dcris.hodgeFil_antitone (p := p) ρ hge hdFil
        rw [hfil_top, Submodule.mem_bot] at hbot
        exact hbot
      rw [hd0, map_zero, smul_zero]
      exact M.zero_mem
  span_divFrob := by
    rw [Dcris.span_toCoeffSubmodule]
    congr 1
    have hspan := (Dcris.toFilteredPhiModule (p := p) ρ hfil_zero hfil_top).laffailleOp_eq_span M
    rw [hL] at hspan
    exact hspan.symm

/-- **Existence of `IsStronglyDivisible` in `D_cris(ρ)` from Bounded `ℒ`-Chain**:
Yields `M` with `IsStronglyDivisible (p := p) ρ (toCoeffSubmodule ρ M)` (and hence `hM.toFLModule`,
`hM.isSaturated_of_isIntegral`, and `hM.modPow_gr_projective`). -/
theorem Dcris.exists_isStronglyDivisible_of_bounded_chain (ρ : Representation ℤ_[p] Γ T)
    (hfil_zero : Dcris.hodgeFil (p := p) ρ 0 = ⊤)
    (hfil_top : Dcris.hodgeFil (p := p) ρ ((p - 1 : ℕ) : ℤ) = ⊥)
    [FiniteDimensional ℚ_[p] (Dcris (p := p) ρ)]
    (hdet : LinearMap.det (Dcris.toFilteredPhiModule (p := p) ρ hfil_zero hfil_top).frob ≠ 0)
    (ht : (Dcris.toFilteredPhiModule (p := p) ρ hfil_zero hfil_top).tN =
      ((Dcris.toFilteredPhiModule (p := p) ρ hfil_zero hfil_top).tH : ℤ))
    {M₀ N : Submodule ℤ_[p] (Dcris (p := p) ρ)}
    (hM₀ : (Dcris.toFilteredPhiModule (p := p) ρ hfil_zero hfil_top).IsFullLattice M₀)
    (hN : N.FG)
    (hbound : ∀ k, (Dcris.toFilteredPhiModule (p := p) ρ hfil_zero hfil_top).laffailleChain M₀ k ≤ N) :
    ∃ M : Submodule ℤ_[p] (Dcris (p := p) ρ),
      IsStronglyDivisible (p := p) ρ (Dcris.toCoeffSubmodule (p := p) ρ M) ∧ M.FG := by
  let D := Dcris.toFilteredPhiModule (p := p) ρ hfil_zero hfil_top
  obtain ⟨M, ⟨hM_full, hM_eq⟩, -, -⟩ := D.exists_stronglyDivisible_of_bounded_chain hdet ht hM₀ hN hbound
  exact ⟨M, Dcris.isStronglyDivisible_of_laffailleOp_eq ρ hfil_zero hfil_top M hM_eq, hM_full.1⟩

/-- **Rank-1 Existence in `D_cris(ρ)`**:
Every 1-dimensional `D_cris(ρ)` with weights in `[0, p - 2]`, `det φ ≠ 0`, and `t_N = t_H`
admits a finitely generated strongly divisible lattice `M ⊂ D_cris(ρ)` satisfying
`IsStronglyDivisible (p := p) ρ (toCoeffSubmodule ρ M)`. -/
theorem Dcris.exists_isStronglyDivisible_of_finrank_one (ρ : Representation ℤ_[p] Γ T)
    (hfil_zero : Dcris.hodgeFil (p := p) ρ 0 = ⊤)
    (hfil_top : Dcris.hodgeFil (p := p) ρ ((p - 1 : ℕ) : ℤ) = ⊥)
    [FiniteDimensional ℚ_[p] (Dcris (p := p) ρ)]
    (hdim : Module.finrank ℚ_[p] (Dcris (p := p) ρ) = 1)
    (hdet : LinearMap.det (Dcris.toFilteredPhiModule (p := p) ρ hfil_zero hfil_top).frob ≠ 0)
    (ht : (Dcris.toFilteredPhiModule (p := p) ρ hfil_zero hfil_top).tN =
      ((Dcris.toFilteredPhiModule (p := p) ρ hfil_zero hfil_top).tH : ℤ)) :
    ∃ M : Submodule ℤ_[p] (Dcris (p := p) ρ),
      IsStronglyDivisible (p := p) ρ (Dcris.toCoeffSubmodule (p := p) ρ M) ∧ M.FG := by
  let D := Dcris.toFilteredPhiModule (p := p) ρ hfil_zero hfil_top
  obtain ⟨M, hM_full, hM_eq⟩ := D.exists_stronglyDivisible_of_finrank_one hdim hdet ht
  exact ⟨M, Dcris.isStronglyDivisible_of_laffailleOp_eq ρ hfil_zero hfil_top M hM_eq, hM_full.1⟩

/-- **Rank-2 Existence in `D_cris(ρ)`**:
Every 2-dimensional weakly admissible `D_cris(ρ)` with weights in `[0, p - 2]` admits a finitely
generated strongly divisible lattice `M ⊂ D_cris(ρ)` satisfying
`IsStronglyDivisible (p := p) ρ (toCoeffSubmodule ρ M)` (and therefore gets
`hM.toFLModule`, `hM.isSaturated_of_isIntegral`, and `hM.modPow_gr_projective`). -/
theorem Dcris.exists_isStronglyDivisible_of_finrank_two (ρ : Representation ℤ_[p] Γ T)
    (hfil_zero : Dcris.hodgeFil (p := p) ρ 0 = ⊤)
    (hfil_top : Dcris.hodgeFil (p := p) ρ ((p - 1 : ℕ) : ℤ) = ⊥)
    [FiniteDimensional ℚ_[p] (Dcris (p := p) ρ)]
    (hdim : Module.finrank ℚ_[p] (Dcris (p := p) ρ) = 2)
    (hwa : (Dcris.toFilteredPhiModule (p := p) ρ hfil_zero hfil_top).IsWeaklyAdmissible) :
    ∃ M : Submodule ℤ_[p] (Dcris (p := p) ρ),
      IsStronglyDivisible (p := p) ρ (Dcris.toCoeffSubmodule (p := p) ρ M) ∧ M.FG := by
  let D := Dcris.toFilteredPhiModule (p := p) ρ hfil_zero hfil_top
  obtain ⟨M, hM_full, hM_eq⟩ := D.exists_stronglyDivisible_of_finrank_two hdim hwa
  exact ⟨M, Dcris.isStronglyDivisible_of_laffailleOp_eq ρ hfil_zero hfil_top M hM_eq, hM_full.1⟩

/-- **From `D_cris(ρ)` to `FLModule` + Saturated + Projective `gr^i (M / p^n M)`**:
Any finitely generated `M ⊂ D_cris(ρ)` with `ℒ(M) = M` yields a saturated `FLModule ℤ_[p] id p`
whose mod-`p^n` graded pieces are projective over `ℤ_[p] / p^n`. -/
theorem Dcris.modPow_gr_projective_of_laffailleOp_eq (ρ : Representation ℤ_[p] Γ T)
    (hfil_zero : Dcris.hodgeFil (p := p) ρ 0 = ⊤)
    (hfil_top : Dcris.hodgeFil (p := p) ρ ((p - 1 : ℕ) : ℤ) = ⊥)
    (M : Submodule ℤ_[p] (Dcris (p := p) ρ))
    (hfg : M.FG)
    (hL : (Dcris.toFilteredPhiModule (p := p) ρ hfil_zero hfil_top).laffailleOp M = M)
    (n i : ℕ) :
    let hM := Dcris.isStronglyDivisible_of_laffailleOp_eq ρ hfil_zero hfil_top M hL
    Module.Projective (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ n})
      (((hM.toFLModule).modPow
        (fun j x hx => hM.isSaturated_of_isIntegral j (p : ℤ_[p]) x
          (Nat.cast_ne_zero.mpr hp.out.ne_zero) hx) n).gr i) := by
  intro hM
  let _ : Module ℤ_[p] (Dcris (p := p) ρ) := Dcris.moduleCoeff (p := p) ρ
  have : Module.Finite ℤ_[p] (hM.toFLModule).Carrier :=
    Module.Finite.iff_fg.mpr (Dcris.toCoeffSubmodule_fg ρ hfg)
  exact hM.modPow_gr_projective (Nat.cast_ne_zero.mpr hp.out.ne_zero) n i

end DcrisBridge

/-! ============================================================================================
## Section 7: Concrete Nonzero Examples (Rank-1 & Rank-2 Crystalline Examples)
============================================================================================ -/

section Regressions

variable (p : ℕ) [hp : ThePrime p]

/-- **Concrete Rank-1 Crystalline Filtered `φ`-Module `D_{r, u}`**:
1-dimensional over `ℚ_[p]`, Hodge jump at `r < p - 1`, Frobenius `φ(x) = (p^r · u) x`
for any unit `u : ℤ_[p]ˣ`. -/
@[reducible]
def rankOneFilteredPhi (r : ℕ) (hr : r < p - 1) (u : ℤ_[p]ˣ) : FilteredPhiModule p where
  Carrier := ℚ_[p]
  addCommGroup := inferInstance
  moduleQp := inferInstance
  moduleZp := inferInstance
  isScalarTower := inferInstance
  fil i := if i ≤ r then ⊤ else ⊥
  fil_zero := by simp
  fil_top := by
    have hnot : ¬ (p - 1 ≤ r) := by omega
    simp [hnot]
  fil_antitone i j hij := by
    by_cases hj : j ≤ r
    · have hi : i ≤ r := le_trans hij hj
      simp [hi, hj]
    · simp [hj]
  frob := ((p : ℚ_[p]) ^ r * (u.val : ℚ_[p])) • LinearMap.id

theorem rankOneFilteredPhi_isWeaklyAdmissible (r : ℕ) (hr : r < p - 1) (u : ℤ_[p]ˣ) :
    (rankOneFilteredPhi p r hr u).IsWeaklyAdmissible := by
  let D := rankOneFilteredPhi p r hr u
  change D.IsWeaklyAdmissible
  have hu_ne : (u.val : ℚ_[p]) ≠ 0 := by
    intro h0
    have : u.val = 0 := Subtype.ext h0
    exact u.ne_zero this
  have hpr_ne : (p : ℚ_[p]) ^ r ≠ 0 := pow_ne_zero r (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have hu_val : Padic.valuation (u.val : ℚ_[p]) = 0 := by
    have hnorm : ‖(u.val : ℚ_[p])‖ = 1 := PadicInt.isUnit_iff.mp u.isUnit
    rw [Padic.norm_eq_zpow_neg_valuation hu_ne] at hnorm
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : ((p : ℝ) ^ (-Padic.valuation (u.val : ℚ_[p]))) > 1 := one_lt_zpow₀ hp1 (by omega)
      linarith
    · have : ((p : ℝ) ^ (-Padic.valuation (u.val : ℚ_[p]))) < 1 := zpow_lt_one_of_neg₀ hp1 (by omega)
      linarith
  have hdet_eq : LinearMap.det D.frob = (p : ℚ_[p]) ^ r * (u.val : ℚ_[p]) := by
    change LinearMap.det (((p : ℚ_[p]) ^ r * (u.val : ℚ_[p])) • (LinearMap.id : ℚ_[p] →ₗ[ℚ_[p]] ℚ_[p])) = _
    rw [LinearMap.det_smul, LinearMap.det_id, Module.finrank_self, pow_one, mul_one]
  have hdet_ne : LinearMap.det D.frob ≠ 0 := by rw [hdet_eq]; exact mul_ne_zero hpr_ne hu_ne
  have htN_eq : D.tN = (r : ℤ) := by
    rw [FilteredPhiModule.tN, hdet_eq, Padic.valuation_mul hpr_ne hu_ne,
      Padic.valuation_pow (p : ℚ_[p]) r, Padic.valuation_p, hu_val]
    ring
  have htH_eq : D.tH = r := by
    have hgr : ∀ i ∈ Finset.range (p - 1), Module.finrank ℚ_[p] (D.gr i) = if i = r then 1 else 0 := by
      intro i _
      have hadd := Submodule.finrank_quotient_add_finrank ((D.fil (i + 1)).submoduleOf (D.fil i))
      have hsub_eq : Module.finrank ℚ_[p] ((D.fil (i + 1)).submoduleOf (D.fil i)) =
          Module.finrank ℚ_[p] (D.fil (i + 1)) := by
        have he : ((D.fil (i + 1)).submoduleOf (D.fil i)) ≃ₗ[ℚ_[p]] D.fil (i + 1) :=
          { toFun := fun x => ⟨x.1.1, x.2⟩
            invFun := fun y => ⟨⟨y.1, D.fil_antitone (Nat.le_succ i) y.2⟩, y.2⟩
            left_inv := fun _ => rfl, right_inv := fun _ => rfl
            map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        exact he.finrank_eq
      rw [hsub_eq] at hadd
      change Module.finrank ℚ_[p] (D.gr i) + Module.finrank ℚ_[p] (D.fil (i + 1)) =
        Module.finrank ℚ_[p] (D.fil i) at hadd
      by_cases hi : i = r
      · subst i
        have h1 : Module.finrank ℚ_[p] (D.fil r) = 1 := by
          have : D.fil r = ⊤ := by simp [D, rankOneFilteredPhi]
          rw [this, finrank_top, Module.finrank_self]
        have h2 : Module.finrank ℚ_[p] (D.fil (r + 1)) = 0 := by
          have : D.fil (r + 1) = ⊥ := by simp [D, rankOneFilteredPhi]
          rw [this, finrank_bot]
        simp only [↓reduceIte]; omega
      · by_cases hlt : i < r
        · have h1 : Module.finrank ℚ_[p] (D.fil i) = 1 := by
            have : D.fil i = ⊤ := by simp [D, rankOneFilteredPhi, le_of_lt hlt]
            rw [this, finrank_top, Module.finrank_self]
          have h2 : Module.finrank ℚ_[p] (D.fil (i + 1)) = 1 := by
            have : D.fil (i + 1) = ⊤ := by simp [D, rankOneFilteredPhi, show i + 1 ≤ r by omega]
            rw [this, finrank_top, Module.finrank_self]
          simp only [hi, ↓reduceIte]; omega
        · have h1 : Module.finrank ℚ_[p] (D.fil i) = 0 := by
            have : D.fil i = ⊥ := by simp [D, rankOneFilteredPhi, show ¬ (i ≤ r) by omega]
            rw [this, finrank_bot]
          have h2 : Module.finrank ℚ_[p] (D.fil (i + 1)) = 0 := by
            have : D.fil (i + 1) = ⊥ := by simp [D, rankOneFilteredPhi, show ¬ (i + 1 ≤ r) by omega]
            rw [this, finrank_bot]
          simp only [hi, ↓reduceIte]; omega
    rw [FilteredPhiModule.tH, Finset.sum_congr rfl (fun i hi => by rw [hgr i hi])]
    simp [Finset.mem_range.mpr hr]
  refine ⟨hdet_ne, by omega, fun W hW => ?_⟩
  by_cases hWbot : W = ⊥
  · -- `W = ⊥`: `tH = 0` and `tN = 0`.
    have hW_sub : Subsingleton (D.restrict W hW).Carrier := by
      refine ⟨fun x y => Subtype.ext ?_⟩
      have hx : x.1 = 0 := (Submodule.mem_bot ℚ_[p]).mp (hWbot ▸ x.2)
      have hy : y.1 = 0 := (Submodule.mem_bot ℚ_[p]).mp (hWbot ▸ y.2)
      rw [hx, hy]
    have htH0 : (D.restrict W hW).tH = 0 := by
      rw [FilteredPhiModule.tH]
      refine Finset.sum_eq_zero fun i _ => ?_
      have : Subsingleton ((D.restrict W hW).gr i) := inferInstance
      rw [Module.finrank_zero_of_subsingleton, mul_zero]
    have htN0 : (D.restrict W hW).tN = 0 := by
      rw [FilteredPhiModule.tN, LinearMap.det_eq_one_of_subsingleton, Padic.valuation_one]
    omega
  · -- `W ≠ ⊥`: since `dim ℚ_[p] = 1`, `W = ⊤`, so `tH(W) = r = tN(W)`.
    have hW_top : W = ⊤ := by
      obtain ⟨x, hxW, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWbot
      rw [eq_top_iff]
      intro y _
      have hy : y = (y * x⁻¹) • x := by simp [smul_eq_mul, inv_mul_cancel_right₀ hx0]
      rw [hy]
      exact W.smul_mem _ hxW
    have htN_W : (D.restrict W hW).tN = (r : ℤ) := by
      have h1 : (1 : ℚ_[p]) ∈ W := by rw [hW_top]; exact Submodule.mem_top
      have hW_eq : W = Submodule.span ℚ_[p] {(1 : ℚ_[p])} := by
        rw [hW_top]
        symm
        rw [eq_top_iff]
        intro y _
        exact Submodule.mem_span_singleton.mpr ⟨y, mul_one y⟩
      have hf1 : D.frob 1 = ((p : ℚ_[p]) ^ r * (u.val : ℚ_[p])) • (1 : ℚ_[p]) := by
        simp [D, rankOneFilteredPhi]
      have hsub := D.restrict_span_singleton_tN (one_ne_zero) hf1
      have hcongr : (D.restrict W hW).tN = (D.restrict (Submodule.span ℚ_[p] {(1 : ℚ_[p])})
          (by rw [← hW_eq]; exact hW)).tN := by
        subst hW_eq; rfl
      rw [hcongr, hsub, Padic.valuation_mul hpr_ne hu_ne,
        Padic.valuation_pow (p : ℚ_[p]) r, Padic.valuation_p, hu_val]
      ring
    have htH_W : (D.restrict W hW).tH ≤ r := by
      have hW_dim : Module.finrank ℚ_[p] W = 1 := by rw [hW_top, finrank_top, Module.finrank_self]
      have hgr_le : ∀ i ∈ Finset.range (p - 1),
          i * Module.finrank ℚ_[p] ((D.restrict W hW).gr i) ≤ if i = r then r else 0 := by
        intro i _
        have hadd := Submodule.finrank_quotient_add_finrank
          (((D.restrict W hW).fil (i + 1)).submoduleOf ((D.restrict W hW).fil i))
        have hsub_eq : Module.finrank ℚ_[p]
            (((D.restrict W hW).fil (i + 1)).submoduleOf ((D.restrict W hW).fil i)) =
            Module.finrank ℚ_[p] ((D.restrict W hW).fil (i + 1)) := by
          have he : (((D.restrict W hW).fil (i + 1)).submoduleOf ((D.restrict W hW).fil i)) ≃ₗ[ℚ_[p]]
              ((D.restrict W hW).fil (i + 1)) :=
            { toFun := fun x => ⟨x.1.1, x.2⟩
              invFun := fun y => ⟨⟨y.1, (D.restrict W hW).fil_antitone (Nat.le_succ i) y.2⟩, y.2⟩
              left_inv := fun _ => rfl, right_inv := fun _ => rfl
              map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
          exact he.finrank_eq
        rw [hsub_eq] at hadd
        change Module.finrank ℚ_[p] ((D.restrict W hW).gr i) +
            Module.finrank ℚ_[p] ((D.restrict W hW).fil (i + 1)) =
          Module.finrank ℚ_[p] ((D.restrict W hW).fil i) at hadd
        by_cases hi : i = r
        · subst i
          have h1 : Module.finrank ℚ_[p] ((D.restrict W hW).fil r) ≤ 1 := by
            rw [← hW_dim]; exact Submodule.finrank_le _
          simp only [↓reduceIte]
          nlinarith
        · by_cases hlt : i < r
          · have h1_eq : (D.restrict W hW).fil i = ⊤ := by
              ext x; simp only [Submodule.mem_top, iff_true]
              show x.1 ∈ D.fil i; simp [D, rankOneFilteredPhi, le_of_lt hlt]
            have h2_eq : (D.restrict W hW).fil (i + 1) = ⊤ := by
              ext x; simp only [Submodule.mem_top, iff_true]
              show x.1 ∈ D.fil (i + 1); simp [D, rankOneFilteredPhi, show i + 1 ≤ r by omega]
            have h1 : Module.finrank ℚ_[p] ((D.restrict W hW).fil i) = 1 := by
              rw [h1_eq, finrank_top]; exact hW_dim
            have h2 : Module.finrank ℚ_[p] ((D.restrict W hW).fil (i + 1)) = 1 := by
              rw [h2_eq, finrank_top]; exact hW_dim
            have hgr0 : Module.finrank ℚ_[p] ((D.restrict W hW).gr i) = 0 := by omega
            simp only [hi, ↓reduceIte, hgr0, mul_zero, le_refl]
          · have h1_eq : (D.restrict W hW).fil i = ⊥ := by
              ext x; simp only [Submodule.mem_bot]
              show x.1 ∈ D.fil i ↔ x = 0
              simp only [D, rankOneFilteredPhi, show ¬ (i ≤ r) by omega, ↓reduceIte,
                Submodule.mem_bot, Subtype.ext_iff]
              rfl
            have h1 : Module.finrank ℚ_[p] ((D.restrict W hW).fil i) = 0 := by
              rw [h1_eq, finrank_bot]
            have hgr0 : Module.finrank ℚ_[p] ((D.restrict W hW).gr i) = 0 := by omega
            simp only [hi, ↓reduceIte, hgr0, mul_zero, le_refl]
      calc (D.restrict W hW).tH
          ≤ ∑ i ∈ Finset.range (p - 1), (if i = r then r else 0) :=
              Finset.sum_le_sum hgr_le
        _ = r := by simp [Finset.mem_range.mpr hr]
    omega

/-- **Example 1**: Every rank-1 crystalline filtered `φ`-module `D_{r, u}` (`r < p - 1`, `u ∈ ℤ_[p]ˣ`)
admits a strongly divisible lattice. -/
theorem rankOneFilteredPhi_exists_stronglyDivisible (r : ℕ) (hr : r < p - 1) (u : ℤ_[p]ˣ) :
    ∃ M : Submodule ℤ_[p] (rankOneFilteredPhi p r hr u).Carrier,
      (rankOneFilteredPhi p r hr u).IsStronglyDivisibleLat M := by
  have hwa := rankOneFilteredPhi_isWeaklyAdmissible p r hr u
  exact (rankOneFilteredPhi p r hr u).exists_stronglyDivisible_of_finrank_one
    (Module.finrank_self ℚ_[p]) hwa.1 hwa.2.1

/-- **Concrete Nontrivial Rank-2 Modular Filtered `φ`-Module `D_{r, a}`**:
2-dimensional over `ℚ_[p]` with Hodge weights `0 < r < p - 1`, `Fil^i = ℚ_[p] · e_1` for
`0 < i ≤ r`, and Frobenius matrix `[[0, -p^r], [1, a]]` (`φ^2 - a φ + p^r = 0`) for any
`a : ℤ_[p]` (covering supersingular `a = 0`, non-ordinary `p ∣ a`, and ordinary `a ∈ ℤ_[p]ˣ`). -/
@[reducible]
def rankTwoModularFilteredPhi (r : ℕ) (hr_pos : 0 < r) (hr : r < p - 1) (a : ℤ_[p]) :
    FilteredPhiModule p where
  Carrier := Fin 2 → ℚ_[p]
  addCommGroup := inferInstance
  moduleQp := inferInstance
  moduleZp := inferInstance
  isScalarTower := inferInstance
  fil i := if i = 0 then ⊤ else if i ≤ r then Submodule.span ℚ_[p] {Pi.single 1 1} else ⊥
  fil_zero := by simp
  fil_top := by
    have h0 : p - 1 ≠ 0 := by omega
    have hle : ¬ (p - 1 ≤ r) := by omega
    simp [h0, hle]
  fil_antitone i j hij := by
    by_cases hi0 : i = 0
    · simp [hi0]
    · have hj0 : j ≠ 0 := by omega
      by_cases hjr : j ≤ r
      · have hir : i ≤ r := le_trans hij hjr
        simp [hi0, hj0, hir, hjr]
      · simp [hi0, hj0, hjr]
  frob := Matrix.toLin' !![(0 : ℚ_[p]), -((p : ℚ_[p]) ^ r); 1, (a : ℚ_[p])]

theorem rankTwoModularFilteredPhi_isWeaklyAdmissible (r : ℕ) (hr_pos : 0 < r) (hr : r < p - 1)
    (a : ℤ_[p]) :
    (rankTwoModularFilteredPhi p r hr_pos hr a).IsWeaklyAdmissible := by
  let D := rankTwoModularFilteredPhi p r hr_pos hr a
  change D.IsWeaklyAdmissible
  let mat : Matrix (Fin 2) (Fin 2) ℚ_[p] := !![(0 : ℚ_[p]), -((p : ℚ_[p]) ^ r); 1, (a : ℚ_[p])]
  have hpr_ne : (p : ℚ_[p]) ^ r ≠ 0 := pow_ne_zero r (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have hdet_eq : LinearMap.det D.frob = (p : ℚ_[p]) ^ r := by
    change LinearMap.det (Matrix.toLin' mat) = (p : ℚ_[p]) ^ r
    rw [LinearMap.det_toLin', Matrix.det_fin_two]
    simp [mat]
  have hdet_ne : LinearMap.det D.frob ≠ 0 := hdet_eq ▸ hpr_ne
  have htN_eq : D.tN = (r : ℤ) := by
    rw [FilteredPhiModule.tN, hdet_eq, Padic.valuation_pow (p : ℚ_[p]) r, Padic.valuation_p]
    ring
  have he1_ne : (Pi.single 1 (1 : ℚ_[p]) : Fin 2 → ℚ_[p]) ≠ 0 := by
    intro h0
    have := congrFun h0 1
    simp at this
  have hdim_line : Module.finrank ℚ_[p] (Submodule.span ℚ_[p] {(Pi.single 1 (1 : ℚ_[p]) : Fin 2 → ℚ_[p])}) = 1 :=
    finrank_span_singleton he1_ne
  have hdim_D : Module.finrank ℚ_[p] D.Carrier = 2 := by
    change Module.finrank ℚ_[p] (Fin 2 → ℚ_[p]) = 2
    rw [Module.finrank_fin_fun]
  have htH_eq : D.tH = r := by
    have hgr : ∀ i ∈ Finset.range (p - 1),
        Module.finrank ℚ_[p] (D.gr i) = if i = 0 ∨ i = r then 1 else 0 := by
      intro i _
      have hadd := Submodule.finrank_quotient_add_finrank ((D.fil (i + 1)).submoduleOf (D.fil i))
      have hsub_eq : Module.finrank ℚ_[p] ((D.fil (i + 1)).submoduleOf (D.fil i)) =
          Module.finrank ℚ_[p] (D.fil (i + 1)) := by
        have he : ((D.fil (i + 1)).submoduleOf (D.fil i)) ≃ₗ[ℚ_[p]] D.fil (i + 1) :=
          { toFun := fun x => ⟨x.1.1, x.2⟩
            invFun := fun y => ⟨⟨y.1, D.fil_antitone (Nat.le_succ i) y.2⟩, y.2⟩
            left_inv := fun _ => rfl, right_inv := fun _ => rfl
            map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        exact he.finrank_eq
      rw [hsub_eq] at hadd
      change Module.finrank ℚ_[p] (D.gr i) + Module.finrank ℚ_[p] (D.fil (i + 1)) =
        Module.finrank ℚ_[p] (D.fil i) at hadd
      by_cases hi0 : i = 0
      · subst hi0
        have h1 : Module.finrank ℚ_[p] (D.fil 0) = 2 := by
          rw [D.fil_zero, finrank_top]; exact hdim_D
        have h2 : Module.finrank ℚ_[p] (D.fil 1) = 1 := by
          have : D.fil 1 = Submodule.span ℚ_[p] {Pi.single 1 1} := by
            simp [D, rankTwoModularFilteredPhi, show 1 ≤ r by omega]
          rw [this]; exact hdim_line
        change Module.finrank ℚ_[p] (D.gr 0) + Module.finrank ℚ_[p] (D.fil 1) =
          Module.finrank ℚ_[p] (D.fil 0) at hadd
        simp only [true_or, ↓reduceIte]; omega
      · by_cases hir : i = r
        · subst i
          have h1 : Module.finrank ℚ_[p] (D.fil r) = 1 := by
            have : D.fil r = Submodule.span ℚ_[p] {Pi.single 1 1} := by
              simp [D, rankTwoModularFilteredPhi, hi0]
            rw [this]; exact hdim_line
          have h2 : Module.finrank ℚ_[p] (D.fil (r + 1)) = 0 := by
            have : D.fil (r + 1) = ⊥ := by
              simp [D, rankTwoModularFilteredPhi]
            rw [this, finrank_bot]
          simp only [or_true, ↓reduceIte]; omega
        · by_cases hlt : i < r
          · have h1 : Module.finrank ℚ_[p] (D.fil i) = 1 := by
              have : D.fil i = Submodule.span ℚ_[p] {Pi.single 1 1} := by
                simp [D, rankTwoModularFilteredPhi, hi0, le_of_lt hlt]
              rw [this]; exact hdim_line
            have h2 : Module.finrank ℚ_[p] (D.fil (i + 1)) = 1 := by
              have : D.fil (i + 1) = Submodule.span ℚ_[p] {Pi.single 1 1} := by
                simp [D, rankTwoModularFilteredPhi, show i + 1 ≤ r by omega]
              rw [this]; exact hdim_line
            simp only [hi0, hir, or_self, ↓reduceIte]; omega
          · have h1 : Module.finrank ℚ_[p] (D.fil i) = 0 := by
              have : D.fil i = ⊥ := by
                simp [D, rankTwoModularFilteredPhi, hi0, show ¬ (i ≤ r) by omega]
              rw [this, finrank_bot]
            have h2 : Module.finrank ℚ_[p] (D.fil (i + 1)) = 0 := by
              have : D.fil (i + 1) = ⊥ := by
                simp [D, rankTwoModularFilteredPhi, show ¬ (i + 1 ≤ r) by omega]
              rw [this, finrank_bot]
            simp only [hi0, hir, or_self, ↓reduceIte]; omega
    rw [FilteredPhiModule.tH, Finset.sum_congr rfl (fun i hi => by rw [hgr i hi])]
    have hsimp : ∀ i ∈ Finset.range (p - 1),
        i * (if i = 0 ∨ i = r then 1 else 0) = if i = r then r else 0 := by
      intro i _
      by_cases hi0 : i = 0
      · subst hi0; simp [show (0 : ℕ) ≠ r by omega]
      · by_cases hir : i = r
        · subst i; simp
        · simp [hi0, hir]
    rw [Finset.sum_congr rfl hsimp]
    simp [Finset.mem_range.mpr hr]
  -- Verify `t_H(W) ≤ t_N(W)` for every `φ`-stable subspace `W ⊂ D`.
  refine ⟨hdet_ne, by omega, fun W hW => ?_⟩
  have hW_le2 : Module.finrank ℚ_[p] W ≤ 2 := by rw [← hdim_D]; exact Submodule.finrank_le W
  interval_cases hW_dim : Module.finrank ℚ_[p] W
  · -- `dim W = 0`: `t_H(W) = 0 = t_N(W)`.
    have hWbot : W = ⊥ := Submodule.finrank_eq_zero.mp hW_dim
    have hW_sub : Subsingleton (D.restrict W hW).Carrier := by
      refine ⟨fun x y => Subtype.ext ?_⟩
      have hx : x.1 = 0 := (Submodule.mem_bot ℚ_[p]).mp (hWbot ▸ x.2)
      have hy : y.1 = 0 := (Submodule.mem_bot ℚ_[p]).mp (hWbot ▸ y.2)
      rw [hx, hy]
    have htH0 : (D.restrict W hW).tH = 0 := by
      rw [FilteredPhiModule.tH]
      refine Finset.sum_eq_zero fun i _ => ?_
      have : Subsingleton ((D.restrict W hW).gr i) := inferInstance
      rw [Module.finrank_zero_of_subsingleton, mul_zero]
    have htN0 : (D.restrict W hW).tN = 0 := by
      rw [FilteredPhiModule.tN, LinearMap.det_eq_one_of_subsingleton, Padic.valuation_one]
    omega
  · -- `dim W = 1`: `W ≠ Fil^1` (since `e_1` is not an eigenvector), so `t_H(W) = 0 ≤ t_N(W)`.
    have hW_nt : Nontrivial W := Module.nontrivial_of_finrank_eq_succ hW_dim
    obtain ⟨⟨v, hvW⟩, hv_ne_sub⟩ := exists_ne (0 : W)
    have hv_ne : v ≠ 0 := fun h => hv_ne_sub (Subtype.ext h)
    have hW_span : W = Submodule.span ℚ_[p] {v} :=
      (Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvW))
        (by rw [finrank_span_singleton hv_ne, hW_dim])).symm
    have hfv_mem : D.frob v ∈ Submodule.span ℚ_[p] {v} := by
      rw [← hW_span]; exact hW ⟨v, hvW, rfl⟩
    rcases Submodule.mem_span_singleton.mp hfv_mem with ⟨l, hl⟩
    have hfv : D.frob v = l • v := hl.symm
    -- Show `v ∉ Fil^1 D` (since `D.frob e_1 = -p^r e_0 + a e_1` is not a multiple of `e_1`).
    have hv_not_fil1 : v ∉ D.fil 1 := by
      intro hv1
      have hfil1_eq : D.fil 1 = Submodule.span ℚ_[p] {Pi.single 1 1} := by
        simp [D, rankTwoModularFilteredPhi, show 1 ≤ r by omega]
      rw [hfil1_eq, Submodule.mem_span_singleton] at hv1
      rcases hv1 with ⟨c, rfl⟩
      have hc0 : c ≠ 0 := fun h => hv_ne (by simp [h])
      have h0_coord := congrFun hfv 0
      change (Matrix.mulVec mat (c • Pi.single 1 1)) 0 = (l • (c • Pi.single 1 1)) 0 at h0_coord
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mat, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Pi.smul_apply, Pi.single_apply, smul_eq_mul, Fin.isValue,
        show ((0 : Fin 2) = 1) = False by decide, ↓reduceIte, mul_zero, zero_add, mul_one] at h0_coord
      simp at h0_coord
      rcases h0_coord with ⟨hp0, _⟩ | hc
      · exact hp.out.ne_zero hp0
      · exact hc0 hc
    -- Hence `(D.restrict W hW).fil 1 = ⊥`, so `(D.restrict W hW).tH = 0`.
    have hW_fil1 : (D.restrict W hW).fil 1 = ⊥ := by
      rw [eq_bot_iff]
      rintro ⟨x, hxW⟩ hx1
      rw [hW_span, Submodule.mem_span_singleton] at hxW
      rcases hxW with ⟨q, rfl⟩
      by_cases hq : q = 0
      · subst hq; simp
      · exfalso
        have hx1' : q • v ∈ D.fil 1 := hx1
        have hv1 : v ∈ D.fil 1 := by
          have := (D.fil 1).smul_mem q⁻¹ hx1'
          rwa [smul_smul, inv_mul_cancel₀ hq, one_smul] at this
        exact hv_not_fil1 hv1
    have htH_W0 : (D.restrict W hW).tH = 0 := by
      rw [FilteredPhiModule.tH]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi0 : i = 0
      · subst hi0; simp
      · have hbot : (D.restrict W hW).fil i = ⊥ :=
          le_bot_iff.mp (((D.restrict W hW).fil_antitone (by omega)).trans_eq hW_fil1)
        have hadd := Submodule.finrank_quotient_add_finrank
          (((D.restrict W hW).fil (i + 1)).submoduleOf ((D.restrict W hW).fil i))
        have h1 : Module.finrank ℚ_[p] ((D.restrict W hW).fil i) = 0 := by
          rw [hbot, finrank_bot]
        change Module.finrank ℚ_[p] ((D.restrict W hW).gr i) + _ =
          Module.finrank ℚ_[p] ((D.restrict W hW).fil i) at hadd
        have h0 : Module.finrank ℚ_[p] ((D.restrict W hW).gr i) = 0 := by omega
        rw [h0, mul_zero]
    -- Show `0 ≤ Padic.valuation l = t_N(W)` (since `l^2 - a * l + p^r = 0` with `a, p^r ∈ ℤ_[p]`).
    have htN_W : (D.restrict W hW).tN = Padic.valuation l := by
      have hsub := D.restrict_span_singleton_tN hv_ne hfv
      have hcongr : (D.restrict W hW).tN =
          (D.restrict (Submodule.span ℚ_[p] {v}) (by rw [← hW_span]; exact hW)).tN := by
        subst hW_span; rfl
      rw [hcongr, hsub]
    have hl_poly : l ^ 2 - (a : ℚ_[p]) * l + (p : ℚ_[p]) ^ r = 0 := by
      have h0 := congrFun hfv 0
      have h1 := congrFun hfv 1
      change (Matrix.mulVec mat v) 0 = l * v 0 at h0
      change (Matrix.mulVec mat v) 1 = l * v 1 at h1
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mat, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        zero_mul, zero_add, one_mul] at h0 h1
      have hv1_ne : v 1 ≠ 0 := by
        intro hv10
        have hv00 : v 0 = 0 := by
          rw [hv10, mul_zero, mul_zero, add_zero] at h1
          exact h1
        apply hv_ne
        ext i; fin_cases i <;> assumption
      have hmul : (l ^ 2 - (a : ℚ_[p]) * l + (p : ℚ_[p]) ^ r) * v 1 = 0 := by
        linear_combination -l * h1 - h0
      exact (mul_eq_zero.mp hmul).resolve_right hv1_ne
    have hl_val_nonneg : 0 ≤ Padic.valuation l := by
      by_contra hneg
      have hl_ne : l ≠ 0 := by
        intro h0; rw [h0, Padic.valuation_zero] at hneg; omega
      have hnorm_gt : 1 < ‖l‖ := by
        rw [Padic.norm_eq_zpow_neg_valuation hl_ne]
        have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
        exact one_lt_zpow₀ hp1 (by omega)
      have hl2_eq : l ^ 2 = (a : ℚ_[p]) * l - (p : ℚ_[p]) ^ r := by linear_combination hl_poly
      have hnorm_l2 : ‖l ^ 2‖ = ‖l‖ * ‖l‖ := by rw [norm_pow, sq]
      have hnorm_rhs : ‖(a : ℚ_[p]) * l - (p : ℚ_[p]) ^ r‖ ≤ max ‖(a : ℚ_[p]) * l‖ ‖(p : ℚ_[p]) ^ r‖ := by
        rw [sub_eq_add_neg, ← norm_neg ((p : ℚ_[p]) ^ r)]
        exact Padic.nonarchimedean _ _
      have ha_le1 : ‖(a : ℚ_[p])‖ ≤ 1 := a.2
      have hpr_le1 : ‖(p : ℚ_[p]) ^ r‖ ≤ 1 := by
        rw [Padic.norm_le_one_iff_val_nonneg, Padic.valuation_pow (p : ℚ_[p]) r, Padic.valuation_p]
        omega
      have h1 : ‖(a : ℚ_[p]) * l‖ ≤ ‖l‖ := by
        rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg l) ha_le1
      have h2 : ‖(p : ℚ_[p]) ^ r‖ ≤ ‖l‖ := le_trans hpr_le1 (le_of_lt hnorm_gt)
      have hmax : max ‖(a : ℚ_[p]) * l‖ ‖(p : ℚ_[p]) ^ r‖ ≤ ‖l‖ := max_le h1 h2
      have hle : ‖l‖ * ‖l‖ ≤ ‖l‖ := by rw [← hnorm_l2, hl2_eq]; exact le_trans hnorm_rhs hmax
      nlinarith
    omega
  · -- `dim W = 2`: `W = ⊤`, so `t_H(W) = r = t_N(W)`.
    have hW_top : W = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
    let e : (D.restrict W hW).Carrier ≃ₗ[ℚ_[p]] D.Carrier :=
      (LinearEquiv.ofEq W ⊤ hW_top).trans Submodule.topEquiv
    have he_frob : ∀ x, e ((D.restrict W hW).frob x) = D.frob (e x) := fun _ => rfl
    have hdet_W : LinearMap.det (D.restrict W hW).frob = LinearMap.det D.frob := by
      have hconj : (D.restrict W hW).frob = e.symm.toLinearMap.comp (D.frob.comp e.toLinearMap) := by
        ext x
        rfl
      rw [hconj]
      exact LinearMap.det_conj D.frob e.symm
    have htN_W : (D.restrict W hW).tN = (r : ℤ) := by rw [FilteredPhiModule.tN, hdet_W, ← FilteredPhiModule.tN, htN_eq]
    have htH_W : (D.restrict W hW).tH = r := by
      have hgr_eq : ∀ i : ℕ, Module.finrank ℚ_[p] ((D.restrict W hW).gr i) = Module.finrank ℚ_[p] (D.gr i) := by
        intro i
        have hfil_eq : ∀ k : ℕ, Module.finrank ℚ_[p] ((D.restrict W hW).fil k) = Module.finrank ℚ_[p] (D.fil k) := by
          intro k
          have hek : (D.restrict W hW).fil k ≃ₗ[ℚ_[p]] D.fil k :=
            { toFun := fun x => ⟨x.1.1, x.2⟩
              invFun := fun y => ⟨⟨y.1, hW_top.symm ▸ trivial⟩, y.2⟩
              left_inv := fun _ => rfl, right_inv := fun _ => rfl
              map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
          exact hek.finrank_eq
        have hadd1 := Submodule.finrank_quotient_add_finrank
          (((D.restrict W hW).fil (i + 1)).submoduleOf ((D.restrict W hW).fil i))
        have hadd2 := Submodule.finrank_quotient_add_finrank ((D.fil (i + 1)).submoduleOf (D.fil i))
        have hsub1 : Module.finrank ℚ_[p]
            (((D.restrict W hW).fil (i + 1)).submoduleOf ((D.restrict W hW).fil i)) =
            Module.finrank ℚ_[p] ((D.restrict W hW).fil (i + 1)) := by
          have he1 : (((D.restrict W hW).fil (i + 1)).submoduleOf ((D.restrict W hW).fil i)) ≃ₗ[ℚ_[p]]
              ((D.restrict W hW).fil (i + 1)) :=
            { toFun := fun x => ⟨x.1.1, x.2⟩
              invFun := fun y => ⟨⟨y.1, (D.restrict W hW).fil_antitone (Nat.le_succ i) y.2⟩, y.2⟩
              left_inv := fun _ => rfl, right_inv := fun _ => rfl
              map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
          exact he1.finrank_eq
        have hsub2 : Module.finrank ℚ_[p] ((D.fil (i + 1)).submoduleOf (D.fil i)) =
            Module.finrank ℚ_[p] (D.fil (i + 1)) := by
          have he2 : ((D.fil (i + 1)).submoduleOf (D.fil i)) ≃ₗ[ℚ_[p]] D.fil (i + 1) :=
            { toFun := fun x => ⟨x.1.1, x.2⟩
              invFun := fun y => ⟨⟨y.1, D.fil_antitone (Nat.le_succ i) y.2⟩, y.2⟩
              left_inv := fun _ => rfl, right_inv := fun _ => rfl
              map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
          exact he2.finrank_eq
        rw [hsub1, hfil_eq i, hfil_eq (i + 1)] at hadd1
        rw [hsub2] at hadd2
        change Module.finrank ℚ_[p] ((D.restrict W hW).gr i) + _ = _ at hadd1
        change Module.finrank ℚ_[p] (D.gr i) + _ = _ at hadd2
        omega
      rw [FilteredPhiModule.tH, Finset.sum_congr rfl (fun i _ => by rw [hgr_eq i])]
      exact htH_eq
    omega

/-- **Example 2**: Every nontrivial rank-2 modular filtered `φ`-module `D_{r, a}`
(`0 < r < p - 1`, any `a : ℤ_[p]`, including supersingular `a = 0`) admits a strongly divisible
lattice `M ⊂ D_{r, a}`. -/
theorem rankTwoModularFilteredPhi_exists_stronglyDivisible (r : ℕ) (hr_pos : 0 < r)
    (hr : r < p - 1) (a : ℤ_[p]) :
    ∃ M : Submodule ℤ_[p] (rankTwoModularFilteredPhi p r hr_pos hr a).Carrier,
      (rankTwoModularFilteredPhi p r hr_pos hr a).IsStronglyDivisibleLat M :=
  (rankTwoModularFilteredPhi p r hr_pos hr a).exists_stronglyDivisible_of_finrank_two
    (by change Module.finrank ℚ_[p] (Fin 2 → ℚ_[p]) = 2; rw [Module.finrank_fin_fun])
    (rankTwoModularFilteredPhi_isWeaklyAdmissible p r hr_pos hr a)

end Regressions

end New.Congruences.FontaineLaffaille
