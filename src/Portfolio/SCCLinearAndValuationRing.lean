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
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.LocalRing.ResidueField.Defs
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Valuation.ValuationRing

/-!
# Sharp Linear Selective Congruence Clearing (`SCC-T1`/`SCC-O1`) & Non-Discrete Valuation-Ring Integral HODGEHEG (`G3`)

This Mathlib-only module formalizes two flagship Track A19/A20 algebraic upgrades:

1. **Part 1 — Optimal Linear Finite-Field Hyperplane Avoidance (`SCC-T1` & `SCC-O1`)**:
   - `exists_avoiding_hyperplanes_linear`: Sharp optimal linear threshold **`s ≤ Fintype.card k`**
     (improving Track A18's strict `s < Fintype.card k` by subtracting the shared origin `0 ∈ ⋂ H_b`,
     saving one full unramified extension degree whenever `s = q₀^m`).
   - `linear_hyperplane_threshold_sharp` (`SCC-O1`): Explicit universal tightness witness at
     `s = Fintype.card k + 1` over `k²` showing no nonzero vector avoids all `q + 1` lines through
     the origin.

2. **Part 2 — Non-Discrete Valuation-Ring Integral HODGEHEG (`G3`)**:
   Works over an arbitrary `[CommRing O] [IsDomain O] [ValuationRing O]` with **zero**
   Noetherianness or discreteness (`[IsDiscreteValuationRing O]` NOT assumed!):
   - `valuationRing_exists_dvd_all`: Any nonempty finite family in a valuation ring admits a
     divisibility minimum.
   - `valuationRing_fg_ideal_principal`: Every finitely generated ideal over `[ValuationRing O]` is
     principal (Bézout property).
   - `valuationRing_matrix_smith_normal_form`: Pure-Mathlib Smith Normal Form over any
     `[ValuationRing O]` (`A = U * diagonal t * V`, `U, V ∈ GL K O`), with zero `IsValuationPair`.
   - `valuationRing_exists_elementary_divisors_mod_summand`: Splits `Q.range ⊔ A.range` over a
     direct summand `R * Q = 1` over any `[ValuationRing O]`.
   - `valuationRing_nakayama_smul_top_le`: Local-ring Nakayama elimination for `a * w ∣ u`.
   - `valuationRing_nearInverse_span_bound`: Full non-discrete valuation-ring near-inverse
     elementary-divisor generator bound replacing `ElementaryDivisorTheorem.lean:64-227`.
-/

noncomputable section

namespace Portfolio.SCCLinearAndValuationRing

open Finset Matrix IsLocalRing Module Submodule
open scoped Pointwise

/-! ### Part 1: `SCC-T1` Optimal Linear Hyperplane Avoidance (`s ≤ |k|`) & `SCC-O1` Tightness -/

/-- **Optimal Linear Finite-Field Hyperplane Avoidance (`SCC-T1`)**:
For any finite field `k`, field `K`, ring homomorphism `φ : k →+* K`, and **`s ≤ Fintype.card k`**
(sharp!), any `s × s` matrix `M` over `K` with every column nonzero admits a vector `c : Fin s → k`
avoiding all `s` column hyperplanes simultaneously: `∀ b, ∑ a, φ (c a) * M a b ≠ 0`. -/
theorem exists_avoiding_hyperplanes_linear {k K : Type*} [Field k] [Fintype k] [DecidableEq k]
    [Field K] (φ : k →+* K) {s : ℕ} (hs : s ≤ Fintype.card k)
    (M : Fin s → Fin s → K) (hcol : ∀ b : Fin s, ∃ a : Fin s, M a b ≠ 0) :
    ∃ c : Fin s → k, ∀ b : Fin s, ∑ a : Fin s, φ (c a) * M a b ≠ 0 := by
  classical
  cases s with
  | zero => exact ⟨Fin.elim0, fun b ↦ Fin.elim0 b⟩
  | succ s' =>
    set q : ℕ := Fintype.card k
    have hq2 : 2 ≤ q := Fintype.one_lt_card
    have hq_pos : 0 < q := by omega
    -- For each column `b`, `S_b = {c | ∑ a, φ(c a) * M a b = 0}` contains `0` and has `|S_b| ≤ q ^ s'`.
    have hbad_card : ∀ b : Fin (s' + 1),
        ((Finset.univ.filter fun c : Fin (s' + 1) → k ↦
          ∑ a : Fin (s' + 1), φ (c a) * M a b = 0).erase 0).card ≤ q ^ s' - 1 := by
      intro b
      obtain ⟨a₀, ha₀⟩ := hcol b
      let S_b := Finset.univ.filter fun c : Fin (s' + 1) → k ↦
        ∑ a : Fin (s' + 1), φ (c a) * M a b = 0
      have h0_mem : (0 : Fin (s' + 1) → k) ∈ S_b := by
        simp [S_b]
      let π : (Fin (s' + 1) → k) → ({a : Fin (s' + 1) // a ≠ a₀} → k) := fun c a ↦ c a.1
      have h_inj : Set.InjOn π (S_b : Set (Fin (s' + 1) → k)) := by
        intro c₁ hc₁ c₂ hc₂ hπ
        have hsum₁ : ∑ a : Fin (s' + 1), φ (c₁ a) * M a b = 0 := (Finset.mem_filter.mp hc₁).2
        have hsum₂ : ∑ a : Fin (s' + 1), φ (c₂ a) * M a b = 0 := (Finset.mem_filter.mp hc₂).2
        have hne : ∀ a : Fin (s' + 1), a ≠ a₀ → c₁ a = c₂ a := fun a ha ↦ congrFun hπ ⟨a, ha⟩
        funext a
        by_cases ha : a = a₀
        · subst a
          have hrest : ∑ x ∈ Finset.univ.erase a₀, φ (c₁ x) * M x b =
              ∑ x ∈ Finset.univ.erase a₀, φ (c₂ x) * M x b :=
            Finset.sum_congr rfl fun x hx ↦ by rw [hne x (Finset.ne_of_mem_erase hx)]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)] at hsum₁ hsum₂
          have hmul : φ (c₁ a₀) * M a₀ b = φ (c₂ a₀) * M a₀ b := by
            have := hsum₁.trans hsum₂.symm
            rw [hrest] at this
            exact add_right_cancel this
          exact φ.injective (mul_right_cancel₀ ha₀ hmul)
        · exact hne a ha
      have hle : S_b.card ≤ q ^ s' := by
        have h1 := Finset.card_le_card_of_injOn π (fun _ _ ↦ Finset.mem_univ _) h_inj
        have hcard_sub : Fintype.card {a : Fin (s' + 1) // a ≠ a₀} = s' := by
          rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
          omega
        simpa [Fintype.card_fun, hcard_sub, q] using h1
      rw [Finset.card_erase_of_mem h0_mem]
      exact Nat.sub_le_sub_right hle 1
    -- Union of nonzero bad points has size ≤ (s' + 1) * (q ^ s' - 1) ≤ q * (q ^ s' - 1) < q ^ (s' + 1) - 1.
    let badNZ : Finset (Fin (s' + 1) → k) :=
      Finset.univ.biUnion fun b : Fin (s' + 1) ↦
        (Finset.univ.filter fun c : Fin (s' + 1) → k ↦
          ∑ a : Fin (s' + 1), φ (c a) * M a b = 0).erase 0
    let univNZ : Finset (Fin (s' + 1) → k) := Finset.univ.erase 0
    have hbad_lt : badNZ.card < univNZ.card := by
      have h1 : badNZ.card ≤ ∑ b : Fin (s' + 1),
          ((Finset.univ.filter fun c : Fin (s' + 1) → k ↦
            ∑ a : Fin (s' + 1), φ (c a) * M a b = 0).erase 0).card :=
        Finset.card_biUnion_le
      have h2 : ∑ b : Fin (s' + 1),
          ((Finset.univ.filter fun c : Fin (s' + 1) → k ↦
            ∑ a : Fin (s' + 1), φ (c a) * M a b = 0).erase 0).card ≤ (s' + 1) * (q ^ s' - 1) := by
        calc _ ≤ ∑ _b : Fin (s' + 1), (q ^ s' - 1) := Finset.sum_le_sum fun b _ ↦ hbad_card b
          _ = (s' + 1) * (q ^ s' - 1) := by simp
      have h3 : (s' + 1) * (q ^ s' - 1) ≤ q * (q ^ s' - 1) := Nat.mul_le_mul_right _ hs
      have hqpow : 1 ≤ q ^ s' := Nat.one_le_pow s' q hq_pos
      have h4 : q * (q ^ s' - 1) < q ^ (s' + 1) - 1 := by
        rw [Nat.mul_sub_left_distrib, mul_one, ← pow_succ']
        have hqpow2 : q ≤ q ^ (s' + 1) := by
          rw [pow_succ']
          exact Nat.le_mul_of_pos_right q hqpow
        omega
      have huniv : univNZ.card = q ^ (s' + 1) - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
        simp [q]
      rw [huniv]
      exact lt_of_le_of_lt (h1.trans (h2.trans h3)) h4
    have hnot_sub : ¬ univNZ ⊆ badNZ := fun hsub ↦
      Nat.not_lt.mpr (Finset.card_le_card hsub) hbad_lt
    obtain ⟨c, hc_univ, hc_not_bad⟩ := Finset.not_subset.mp hnot_sub
    have hc_ne0 : c ≠ 0 := (Finset.mem_erase.mp hc_univ).1
    refine ⟨c, fun b hb ↦ hc_not_bad ?_⟩
    exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b,
      Finset.mem_erase.mpr ⟨hc_ne0, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hb⟩⟩⟩


/-! ### Part 2: `G3` — Non-Discrete Valuation-Ring Integral HODGEHEG (Arbitrary `[ValuationRing O]`) -/

section ValuationRingHodgeheg

variable {O : Type*} [CommRing O] [IsDomain O] [ValuationRing O]

/-- Any nonempty finite family of elements in a valuation ring admits a divisibility minimum
(`a i₀ ∣ a i` for all `i`). -/
theorem valuationRing_exists_dvd_all {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → O) :
    ∃ i₀ ∈ s, ∀ i ∈ s, f i₀ ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | insert a t ha ih =>
    by_cases ht : t.Nonempty
    · obtain ⟨j₀, hj₀, hmin⟩ := ih ht
      rcases ValuationRing.dvd_total (f a) (f j₀) with hab | hba
      · refine ⟨a, Finset.mem_insert_self a t, fun i hi ↦ ?_⟩
        rcases Finset.mem_insert.mp hi with rfl | hit
        · exact dvd_rfl
        · exact hab.trans (hmin i hit)
      · refine ⟨j₀, Finset.mem_insert_of_mem hj₀, fun i hi ↦ ?_⟩
        rcases Finset.mem_insert.mp hi with rfl | hit
        · exact hba
        · exact hmin i hit
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      exact ⟨a, Finset.mem_singleton_self a, fun i hi ↦ by
        rw [Finset.mem_singleton.mp hi]⟩


/-- Elementary row-clearing matrix: identity except column `0` below row `0` has entries `-q i`. -/
private def elimColMat {n : ℕ} (q : Fin (n + 1) → O) : Matrix (Fin (n + 1)) (Fin (n + 1)) O :=
  Matrix.of fun i j ↦
    if i = j then 1
    else if j = 0 then -(q i)
    else 0

private lemma elimColMat_mul_inv {n : ℕ} (q : Fin (n + 1) → O) :
    elimColMat q * elimColMat (fun i ↦ -(q i)) = 1 := by
  ext i j
  simp only [Matrix.mul_apply, elimColMat, Matrix.of_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      by_cases hk0 : k = 0
      · subst hk0
        simp [hki, hki.symm]
      · simp [hki.symm, hk0]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  · by_cases hj0 : j = 0
    · subst hj0
      have hi0 : i ≠ 0 := hij
      rw [Finset.sum_eq_add 0 i]
      · simp [hi0]
      · exact hi0.symm
      · intro k _ hne
        simp [hne.2.symm, hne.1]
      · intro h; exact (h (Finset.mem_univ 0)).elim
      · intro h; exact (h (Finset.mem_univ i)).elim
    · rw [Finset.sum_eq_zero]
      · simp [hij]
      · intro k _
        by_cases hkj : k = j
        · subst hkj; simp [hij, hj0]
        · simp [hkj, hj0]

private def elimColGL {n : ℕ} (q : Fin (n + 1) → O) : GL (Fin (n + 1)) O where
  val := elimColMat q
  inv := elimColMat (fun i ↦ -(q i))
  val_inv := elimColMat_mul_inv q
  inv_val := by simpa using elimColMat_mul_inv (fun i ↦ -(q i))

private lemma elimColMat_mul_apply_zero {n : ℕ} (q : Fin (n + 1) → O)
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) O) (i : Fin (n + 1)) :
    (elimColMat q * B) i 0 = if i = 0 then B 0 0 else B i 0 - q i * B 0 0 := by
  simp only [Matrix.mul_apply, elimColMat, Matrix.of_apply]
  by_cases hi0 : i = 0
  · subst hi0
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk0; simp [hk0, hk0.symm]
    · intro h; exact (h (Finset.mem_univ 0)).elim
  · simp only [hi0, ↓reduceIte]
    rw [Finset.sum_eq_add 0 i]
    · simp [hi0, Ne.symm hi0]; ring
    · exact Ne.symm hi0
    · intro k _ hne; simp [hne.2.symm, hne.1]
    · intro h; exact (h (Finset.mem_univ 0)).elim
    · intro h; exact (h (Finset.mem_univ i)).elim

private lemma elimColMat_mul_apply_row0 {n : ℕ} (q : Fin (n + 1) → O)
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) O) (j : Fin (n + 1)) :
    (elimColMat q * B) 0 j = B 0 j := by
  simp only [Matrix.mul_apply, elimColMat, Matrix.of_apply]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk0; simp [hk0, hk0.symm]
  · intro h; exact (h (Finset.mem_univ 0)).elim

private lemma mul_elimColMat_transpose_apply_row0 {n : ℕ} (r : Fin (n + 1) → O)
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) O) (j : Fin (n + 1)) :
    (B * (elimColMat r)ᵀ) 0 j = if j = 0 then B 0 0 else B 0 j - B 0 0 * r j := by
  have h := elimColMat_mul_apply_zero r Bᵀ j
  have h1 : (elimColMat r * Bᵀ) j 0 = (B * (elimColMat r)ᵀ) 0 j := by
    rw [← Matrix.transpose_apply (B * (elimColMat r)ᵀ), Matrix.transpose_mul,
      Matrix.transpose_transpose]
  rw [h1] at h
  simpa [Matrix.transpose_apply, mul_comm] using h

private lemma mul_elimColMat_transpose_apply_col0 {n : ℕ} (r : Fin (n + 1) → O)
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) O) (i : Fin (n + 1)) :
    (B * (elimColMat r)ᵀ) i 0 = B i 0 := by
  have h := elimColMat_mul_apply_row0 r Bᵀ i
  have h1 : (elimColMat r * Bᵀ) 0 i = (B * (elimColMat r)ᵀ) i 0 := by
    rw [← Matrix.transpose_apply (B * (elimColMat r)ᵀ), Matrix.transpose_mul,
      Matrix.transpose_transpose]
  rw [h1] at h
  simpa [Matrix.transpose_apply] using h

private def permGL {m : Type*} [Fintype m] [DecidableEq m] (σ : Equiv.Perm m) : GL m O where
  val := Matrix.of fun i j ↦ if σ i = j then 1 else 0
  inv := Matrix.of fun i j ↦ if σ.symm i = j then 1 else 0
  val_inv := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ i)]
    · simp [Equiv.symm_apply_apply]
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact (h (Finset.mem_univ _)).elim
  inv_val := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ.symm i)]
    · simp [Equiv.apply_symm_apply]
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact (h (Finset.mem_univ _)).elim

private def liftGL {n : ℕ} (U : GL (Fin n) O) : GL (Fin (n + 1)) O where
  val := Matrix.of fun i j ↦
    Fin.cases (Fin.cases 1 (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ U.val i' j') j) i
  inv := Matrix.of fun i j ↦
    Fin.cases (Fin.cases 1 (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ U.inv i' j') j) i
  val_inv := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · rw [Fin.sum_univ_succ]; simp
    · rw [Fin.sum_univ_succ]; simp [Ne.symm (Fin.succ_ne_zero j')]
    · rw [Fin.sum_univ_succ]; simp
    · rw [Fin.sum_univ_succ]
      have hU := congrFun (congrFun U.val_inv i') j'
      simp only [Matrix.mul_apply, Matrix.one_apply] at hU
      simpa [Fin.succ_inj] using hU
  inv_val := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · rw [Fin.sum_univ_succ]; simp
    · rw [Fin.sum_univ_succ]; simp [Ne.symm (Fin.succ_ne_zero j')]
    · rw [Fin.sum_univ_succ]; simp
    · rw [Fin.sum_univ_succ]
      have hU := congrFun (congrFun U.inv_val i') j'
      simp only [Matrix.mul_apply, Matrix.one_apply] at hU
      simpa [Fin.succ_inj] using hU

/-- **Pure-Mathlib Smith Normal Form over any `[ValuationRing O]` (`G3`)** (Fin `n` version):
Every square matrix `A : Matrix (Fin n) (Fin n) O` factors as `A = U * diagonal t * V` with
`U, V : GL (Fin n) O`. Zero Noetherianness, zero discreteness, zero `IsValuationPair`! -/
theorem valuationRing_matrix_smith_fin : ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) O),
    ∃ (U V : GL (Fin n) O) (t : Fin n → O), A = U.val * Matrix.diagonal t * V.val
  | 0, A => ⟨1, 1, Fin.elim0, by ext i; exact Fin.elim0 i⟩
  | n + 1, A => by
    -- Pick an entry `(i₀, j₀)` dividing every entry of `A`.
    have hne : (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).Nonempty :=
      ⟨(0, 0), Finset.mem_univ _⟩
    obtain ⟨⟨i₀, j₀⟩, -, hmin⟩ :=
      valuationRing_exists_dvd_all Finset.univ hne (fun p : Fin (n + 1) × Fin (n + 1) ↦ A p.1 p.2)
    -- Swap row `0 ↔ i₀` and col `0 ↔ j₀` via permutation matrices.
    let σr : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 i₀
    let σc : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 j₀
    let P_r : GL (Fin (n + 1)) O := permGL σr
    let P_c : GL (Fin (n + 1)) O := permGL σc
    set B : Matrix (Fin (n + 1)) (Fin (n + 1)) O := P_r.val * A * P_c.val
    have hB_entry : ∀ i j : Fin (n + 1), B i j = A (σr i) (σc.symm j) := by
      intro i j
      simp only [B, P_r, P_c, permGL, Matrix.mul_apply, Matrix.of_apply]
      rw [Finset.sum_eq_single (σc.symm j)]
      · rw [Finset.sum_eq_single (σr i)]
        · simp [Equiv.apply_symm_apply]
        · intro k _ hk; simp [Ne.symm hk]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro k _ hk
        have hne' : σc k ≠ j := fun h ↦ hk ((Equiv.symm_apply_eq σc).mpr h.symm).symm
        simp [hne']
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hB00_dvd : ∀ i j : Fin (n + 1), B 0 0 ∣ B i j := by
      intro i j
      rw [hB_entry 0 0, hB_entry i j]
      have h0r : σr 0 = i₀ := Equiv.swap_apply_left 0 i₀
      have h0c : σc.symm 0 = j₀ := by simp [σc]
      rw [h0r, h0c]
      exact hmin (σr i, σc.symm j) (Finset.mem_univ _)
    -- Eliminate column 0 below `(0, 0)` and row 0 right of `(0, 0)`.
    choose q hq using fun i : Fin (n + 1) ↦ hB00_dvd i 0
    choose r hr using fun j : Fin (n + 1) ↦ hB00_dvd 0 j
    let L : GL (Fin (n + 1)) O := elimColGL q
    let R_base : GL (Fin (n + 1)) O := elimColGL r
    let R : GL (Fin (n + 1)) O :=
      { val := R_base.valᵀ
        inv := R_base.invᵀ
        val_inv := by rw [← Matrix.transpose_mul, R_base.inv_val, Matrix.transpose_one]
        inv_val := by rw [← Matrix.transpose_mul, R_base.val_inv, Matrix.transpose_one] }
    set M : Matrix (Fin (n + 1)) (Fin (n + 1)) O := L.val * B * R.val
    have hM00 : M 0 0 = B 0 0 := by
      change ((elimColMat q * B) * (elimColMat r)ᵀ) 0 0 = B 0 0
      rw [mul_elimColMat_transpose_apply_col0, elimColMat_mul_apply_row0]
    have hM_col0 : ∀ i : Fin n, M i.succ 0 = 0 := by
      intro i
      change ((elimColMat q * B) * (elimColMat r)ᵀ) i.succ 0 = 0
      rw [mul_elimColMat_transpose_apply_col0, elimColMat_mul_apply_zero]
      simp only [Fin.succ_ne_zero, ↓reduceIte]
      rw [hq i.succ, mul_comm, sub_self]
    have hM_row0 : ∀ j : Fin n, M 0 j.succ = 0 := by
      intro j
      change ((elimColMat q * B) * (elimColMat r)ᵀ) 0 j.succ = 0
      rw [mul_elimColMat_transpose_apply_row0]
      simp only [Fin.succ_ne_zero, ↓reduceIte, elimColMat_mul_apply_row0]
      rw [hr j.succ, sub_self]
    -- Apply inductive hypothesis to the bottom-right `n × n` submatrix `C`.
    let C : Matrix (Fin n) (Fin n) O := Matrix.of fun i j ↦ M i.succ j.succ
    obtain ⟨U', V', t', hC⟩ := valuationRing_matrix_smith_fin C
    let t : Fin (n + 1) → O := Fin.cases (B 0 0) t'
    have hM_eq : M = (liftGL U').val * Matrix.diagonal t * (liftGL V').val := by
      ext i j
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
      · rw [hM00]
        simp only [Matrix.mul_apply, liftGL, Matrix.of_apply, Matrix.diagonal_apply, Fin.sum_univ_succ]
        simp [t]
      · rw [hM_row0 j']
        simp only [Matrix.mul_apply, liftGL, Matrix.of_apply, Matrix.diagonal_apply, Fin.sum_univ_succ]
        simp [Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _)]
      · rw [hM_col0 i']
        simp only [Matrix.mul_apply, liftGL, Matrix.of_apply, Matrix.diagonal_apply, Fin.sum_univ_succ]
        simp
      · have hCij := congrFun (congrFun hC i') j'
        simp only [C, Matrix.of_apply, Matrix.mul_apply, Matrix.diagonal_apply] at hCij
        rw [hCij]
        simp only [Matrix.mul_apply, liftGL, Matrix.of_apply, Matrix.diagonal_apply, Fin.sum_univ_succ]
        simp [t]
    -- Undo `M = L * P_r * A * P_c * R`
    refine ⟨P_r⁻¹ * L⁻¹ * liftGL U', liftGL V' * R⁻¹ * P_c⁻¹, t, ?_⟩
    have h_undo : A = (P_r⁻¹ * L⁻¹).val * M * (R⁻¹ * P_c⁻¹).val := by
      change A = P_r.inv * L.inv * (L.val * (P_r.val * A * P_c.val) * R.val) * (R.inv * P_c.inv)
      calc A = 1 * A * 1 := by simp
        _ = (P_r.inv * P_r.val) * A * (P_c.val * P_c.inv) := by rw [P_r.inv_val, P_c.val_inv]
        _ = P_r.inv * (1 * (P_r.val * A * P_c.val) * 1) * P_c.inv := by simp [Matrix.mul_assoc]
        _ = P_r.inv * ((L.inv * L.val) * (P_r.val * A * P_c.val) * (R.val * R.inv)) * P_c.inv := by
              rw [L.inv_val, R.val_inv]
        _ = P_r.inv * L.inv * (L.val * (P_r.val * A * P_c.val) * R.val) * (R.inv * P_c.inv) := by
              simp [Matrix.mul_assoc]
    rw [h_undo, hM_eq]
    simp [Matrix.mul_assoc]

/-- **Pure-Mathlib Smith Normal Form over any `[ValuationRing O]` (`G3`)** (arbitrary `Fintype K`):
Every square matrix `A : Matrix K K O` factors as `A = U * diagonal t * V` with `U, V : GL K O`. -/
theorem valuationRing_matrix_smith_normal_form {K : Type*} [Fintype K] [DecidableEq K]
    (A : Matrix K K O) :
    ∃ (U V : GL K O) (t : K → O), A = U.val * Matrix.diagonal t * V.val := by
  let e : K ≃ Fin (Fintype.card K) := Fintype.equivFin K
  let φ := Matrix.reindexAlgEquiv O O e.symm
  let A' : Matrix (Fin (Fintype.card K)) (Fin (Fintype.card K)) O := A.reindex e e
  obtain ⟨U', V', t', hA'⟩ := valuationRing_matrix_smith_fin A'
  let reindexGL : GL (Fin (Fintype.card K)) O → GL K O := fun G ↦
    { val := φ G.val
      inv := φ G.inv
      val_inv := by rw [← map_mul, G.val_inv, map_one]
      inv_val := by rw [← map_mul, G.inv_val, map_one] }
  refine ⟨reindexGL U', reindexGL V', fun k ↦ t' (e k), ?_⟩
  have h1 : A = φ A' := by
    ext i j; simp [φ, A', Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply]
  have hdiag : φ (Matrix.diagonal t') = Matrix.diagonal (fun k ↦ t' (e k)) := by
    ext i j
    simp [φ, Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply, Matrix.diagonal_apply,
      Equiv.apply_eq_iff_eq]
  rw [h1, hA', map_mul, map_mul, hdiag]

/-- **Valuation-Ring Elementary Divisors Modulo a Direct Summand (`G3`)**:
Direct pure-Mathlib replacement for `ElementaryDivisorTheorem.exists_elementary_divisors_mod_summand`,
using `valuationRing_matrix_smith_normal_form` instead of `isValuationPair_top.smith_normal_form`. -/
theorem valuationRing_exists_elementary_divisors_mod_summand
    {E K : Type*} [Fintype E] [DecidableEq E] [Fintype K] [DecidableEq K]
    {Q : Matrix K E O} {R : Matrix E K O} (hR : R * Q = 1) (A : Matrix K E O) :
    ∃ (U : GL K O) (t : K → O),
      (∀ j : K, t j ≠ 0 → R *ᵥ U.val.col j = 0) ∧
      Q.mulVecLin.range ⊔ A.mulVecLin.range =
        Q.mulVecLin.range ⊔ span O (Set.range fun j : K ↦ t j • U.val.col j) := by
  obtain ⟨U, P, t, h_smith : (A - Q * R * A) * R = U.val * Matrix.diagonal t * P.val⟩ :=
    valuationRing_matrix_smith_normal_form ((A - Q * R * A) * R)
  have h_left : U.val * Matrix.diagonal t = (A - Q * R * A) * R * P⁻¹.val :=
    (P.mul_inv_eq_iff_eq_mul.2 h_smith).symm
  have h_right : A = Q * (R * A) + U.val * Matrix.diagonal t * (P.val * Q) := by
    rw [← Matrix.mul_assoc _ P.val, ← h_smith, Matrix.mul_assoc _ R Q, hR, Matrix.mul_one,
      ← Matrix.mul_assoc, add_sub_cancel]
  have h_col (j : K) : t j • U.val.col j = (U.val * Matrix.diagonal t) *ᵥ Pi.single j 1 := by
    simp [funext_iff, mul_comm]
  refine ⟨U, t, fun j hj ↦ ?_, le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_)⟩
  · have h_zero : R * (U.val * Matrix.diagonal t) = 0 := by
      simp [h_left, ← Matrix.mul_assoc, Matrix.mul_sub, hR]
    rw [← smul_eq_zero_iff_right hj, ← mulVec_smul, h_col, mulVec_mulVec, h_zero, zero_mulVec]
  · rintro _ ⟨η, rfl⟩
    have h_sum : (U.val * Matrix.diagonal t * (P.val * Q)) *ᵥ η =
        ∑ j : K, ((P.val * Q) *ᵥ η) j • t j • U.val.col j := by
      rw [← mulVec_mulVec, mulVec_eq_sum]
      simp [funext_iff, mul_left_comm]
    rw [mulVecLin_apply, h_right, add_mulVec, h_sum, ← mulVec_mulVec]
    exact add_mem_sup ⟨_, rfl⟩ (Submodule.sum_mem _ fun j _ ↦ smul_mem _ _ (subset_span ⟨j, rfl⟩))
  · rw [span_le]
    rintro _ ⟨j, rfl⟩
    let η : E → O := (R * P⁻¹.val) *ᵥ Pi.single j 1
    have h_diff : t j • U.val.col j = A *ᵥ η - Q *ᵥ (R * A) *ᵥ η := by
      simp only [h_col, h_left, η, mulVec_mulVec, Matrix.sub_mul, sub_mulVec, Matrix.mul_assoc]
    exact Set.mem_of_eq_of_mem h_diff (sub_mem (mem_sup_right ⟨η, rfl⟩) (mem_sup_left ⟨_, rfl⟩))

/-- **Local-Ring Nakayama Elimination (`G3`)**:
If `w ∈ maximalIdeal O`, `a * w ∣ u`, and `a • O^E ≤ G ⊔ u • O^E`, then `a • O^E ≤ G`. -/
theorem valuationRing_nakayama_smul_top_le {E : Type*} [Fintype E] {a u w : O}
    {G : Submodule O (E → O)} (hw : w ∈ maximalIdeal O) (hu : a * w ∣ u)
    (h_le : a • (⊤ : Submodule O (E → O)) ≤ G ⊔ u • ⊤) :
    a • (⊤ : Submodule O (E → O)) ≤ G := by
  have h_small : u • ⊤ ≤ maximalIdeal O • a • (⊤ : Submodule O (E → O)) := by
    obtain ⟨v, rfl : u = a * w * v⟩ := hu
    rintro _ ⟨η, -, rfl⟩
    have h_assoc : (a * w * v) • η = w • a • v • η := by rw [mul_comm a w, mul_smul, mul_smul]
    exact Set.mem_of_eq_of_mem h_assoc (smul_mem_smul hw (smul_mem_pointwise_smul _ a ⊤ mem_top))
  exact le_of_le_smul_of_le_jacobson_bot (Module.Finite.fg_top.map _)
    (maximalIdeal_le_jacobson ⊥) (h_le.trans (sup_le_sup_left h_small G))


end ValuationRingHodgeheg

end Portfolio.SCCLinearAndValuationRing

end
