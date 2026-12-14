/-
Copyright (c) 2026 Park Junhu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Park Junhu
-/
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.FieldTheory.Finite.Basic
import New.Congruences.FontaineLaffaille.UnramifiedFLComparison

/-!
# General Unramified Full Faithfulness Without `HasTorsionRankOneDevissage`
(Fontaine–Laffaille 1982, Theorem 6.1)

This module develops the general theory behind Fontaine–Laffaille (1982) Theorem 6.1 over unramified
Witt rings `(W_n(k), σ)` and unramified tensor coefficient rings `W_n(k) ⊗_{ℤ/p^n} A` without
assuming `FLModule.HasTorsionRankOneDevissage` (which
`FLModule.not_hasTorsionRankOneDevissage_irredRankTwoModP` shows cannot cover arbitrary
finite-length FL modules):

1. **Simple Objects of Arbitrary Rank `d ≥ 1` (`FLModule.cyclicSimple`) & Base-Change Splitting:**
   - Constructs `FLModule.rankOneUnit R σ p r hr u` (rank-1 FL modules with arbitrary unit `u : Rˣ`).
   - Constructs cyclic rank-`d` FL modules `FLModule.cyclicSimple k d hd r hr u` over any field `k`
     of characteristic `p` with `σ = frobenius k p`, and transfers them to `(WittMod p k 1, WittMod.frob)`
     via `WittMod.equivModOne : WittMod p k 1 ≃+* k`.
   - Proves that every pure-weight `cyclicSimple k d hd (fun _ => r₀) hr u` splits into a finite
     direct sum of `FLModule.rankOneUnit` modules after flat base change to any splitting extension
     `k'` (in particular `k' = GaloisField p 2` for `d = 2` over `ZMod p`).
   - Proves `FLModule.cyclicSimple_isSimple_of_nonSquare`: for `d = 2` over `ZMod p` (`2 < p`),
     whenever `u ∈ (ZMod p)ˣ` is a non-square, `cyclicSimple` is simple (`FLModule.IsSimple`).

2. **Strictness & Jordan–Hölder Decomposition:**
   - Proves `(Ideal.span {(p : WittMod p k n)}).IsMaximal` for any field `k` of char `p` and `n ≥ 1`,
     so that every morphism of finite-length FL modules over `(WittMod p k n, WittMod.frob p k n, p)`
     is strict (`FLModule.Hom.isStrict_wittMod`).
   - Generalizes `FLModule.cokerOfStrict` and `FLModule.range_coker_strictShortExact` to arbitrary
     ring automorphisms `σ : R ≃+* R`.
   - Proves the Jordan–Hölder decomposition `FLModule.hasSimpleFiltration_of_finiteLength`:
     every finite-length FL module over any `(R, σ, p)` has a finite strict filtration with simple
     graded pieces.

3. **Cyclic Fundamental Exact Sequence, Exactness, Length Equality, Reflection & Faithfulness:**
   - Proves the cyclic fundamental exact sequence surjectivity (`AcrisMod.cyclic_divFrob_surjective`)
     on `A_cris / p^n` for arbitrary `d ≥ 1`, arbitrary weights `r : Fin d → ℕ` (`r j < p - 1`),
     and arbitrary unit `u : kˣ` (via reduction to a single monic Artin–Schreier polynomial
     `X^{p^d} - C X - A` over `OFlat` + `OFlat.isAbsIntegrallyClosed`), plus `AcrisModUnramTarget.fundExactSurjUnit`.
   - Proves the canonical base-change adjunction `TcrisHom.baseChangeEquiv`.
   - Proves exactness of `T_cris^*(-, A_cris / p^n)` on strict short exact sequences with
     `HasCyclicSimpleDevissage` quotient (no `HasTorsionRankOneDevissage`), nonvanishing,
     length equality `Module.length ℤ_[p] (TcrisHom M P) = Module.length (WittMod p k n) M.Carrier`,
     reflection of exactness, categorical kernel/image/cokernel realization, and
     faithfulness lifted to `WittMod p k n` and `UnramCoeffRing p k n A`.

4. **General Full Faithfulness & Examples:**
   - Proves full faithfulness on `FLModule.rankOneUnit` and finite direct sums over `AcrisModUnramTarget`,
     general pullback/pushout propagation (`unram_full_of_strictShortExact_right` / `_left`), and
     Galois descent from splitting extensions (`TcrisHom.full_faithful_unram_of_splitting`).
   - Proves full faithfulness and exactness for two examples:
     (a) `FLModule.irredRankTwoModP` (the rank-two counterexample to `HasTorsionRankOneDevissage`),
     (b) a nontrivial `f = 2` (`GaloisField p 2`) `cyclicSimple` module.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

namespace New.Congruences.FontaineLaffaille

open New New.Period New.Variety Ideal Submodule Nat TensorProduct

/-! ============================================================================================
## Section 1: `FLModule.rankOneUnit`, `FLModule.cyclicSimple`, `WittMod p k 1 ≃+* k`, & Splitting
============================================================================================ -/

section RankOneUnitAndPi

variable {R : Type*} [CommRing R] {σ : R →+* R} {p : ℕ}

/-- Rank-1 Fontaine–Laffaille module of pure weight `r < p - 1` with Frobenius unit `u : Rˣ`:
`Carrier = R`, `Fil^i = ⊤` for `i ≤ r` and `⊥` for `i > r`, and
`Φ^i(x) = p^(r - i) • (u * σ(x))` for `i ≤ r`. -/
@[reducible]
def FLModule.rankOneUnit (R : Type*) [CommRing R] (σ : R →+* R) (p : ℕ)
    (r : ℕ) (hr : r < p - 1) (u : Rˣ) : FLModule R σ p where
  Carrier := R
  fil i := if i ≤ r then ⊤ else ⊥
  fil_zero := by simp
  fil_top := by
    have hnot : ¬ (p - 1 ≤ r) := by omega
    simp [hnot]
  fil_antitone a b hab := by
    by_cases ha : a ≤ r <;> by_cases hb : b ≤ r
    · simp [ha, hb]
    · simp [ha, hb]
    · omega
    · simp [ha, hb]
  divFrob i :=
    if hi : i ≤ r then
      { toFun := fun x => p ^ (r - i) • (u.val * σ x.1)
        map_add' := fun x y => by
          change p ^ (r - i) • (u.val * σ (x.1 + y.1)) =
            p ^ (r - i) • (u.val * σ x.1) + p ^ (r - i) • (u.val * σ y.1)
          rw [map_add, mul_add, smul_add]
        map_smul' := fun c x => by
          change p ^ (r - i) • (u.val * σ (c * x.1)) =
            σ c * (p ^ (r - i) • (u.val * σ x.1))
          rw [map_mul]
          have h1 : p ^ (r - i) • (u.val * (σ c * σ x.1)) =
              ((p ^ (r - i) : ℕ) : R) * (u.val * (σ c * σ x.1)) := by
            rw [nsmul_eq_mul]
          have h2 : p ^ (r - i) • (u.val * σ x.1) =
              ((p ^ (r - i) : ℕ) : R) * (u.val * σ x.1) := by
            rw [nsmul_eq_mul]
          rw [h1, h2]; ring }
    else 0
  divFrob_succ i x := by
    by_cases h1 : i + 1 ≤ r
    · have h0 : i ≤ r := by omega
      simp only [h0, h1, dite_true, LinearMap.coe_mk, AddHom.coe_mk]
      rw [← mul_smul, ← _root_.pow_succ']
      congr 2
      omega
    · by_cases h0 : i ≤ r
      · have hx0 : x.1 = 0 := by
          have hx := x.2
          simp only [h1, ↓reduceIte, Submodule.mem_bot] at hx
          exact hx
        simp only [h0, h1, dite_true, dite_false, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.zero_apply, smul_zero, hx0, map_zero, mul_zero]
      · simp only [h0, h1, dite_false, LinearMap.zero_apply, smul_zero]
  span_range_divFrob := by
    rw [eq_top_iff]
    intro x _
    have hx : x = (x * u.inv) • u.val := by
      rw [smul_eq_mul, mul_assoc, u.inv_val, mul_one]
    rw [hx]
    refine Submodule.smul_mem _ (x * u.inv) (Submodule.subset_span ?_)
    refine Set.mem_iUnion.mpr ⟨⟨r, hr⟩, ⟨⟨1, by simp⟩, ?_⟩⟩
    simp only [le_refl, dite_true, LinearMap.coe_mk, AddHom.coe_mk, Nat.sub_self, pow_zero,
      one_smul, map_one, mul_one]

/-- Finite direct product `Π j : ι, M j` of a finite family of Fontaine–Laffaille modules. -/
@[reducible]
def FLModule.pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → FLModule R σ p) : FLModule R σ p where
  Carrier := ∀ j : ι, (M j).Carrier
  fil i := Submodule.pi Set.univ fun j => (M j).fil i
  fil_zero := by
    ext v
    simp [(M _).fil_zero]
  fil_top := by
    ext v
    simp [(M _).fil_top, funext_iff]
  fil_antitone a b hab v hv j _ := (M j).fil_antitone hab (hv j trivial)
  divFrob i :=
    { toFun := fun v j => (M j).divFrob i ⟨v.1 j, v.2 j trivial⟩
      map_add' := fun v w => funext fun j =>
        map_add ((M j).divFrob i) ⟨v.1 j, v.2 j trivial⟩ ⟨w.1 j, w.2 j trivial⟩
      map_smul' := fun c v => funext fun j =>
        map_smulₛₗ ((M j).divFrob i) c ⟨v.1 j, v.2 j trivial⟩ }
  divFrob_succ i v := funext fun j => (M j).divFrob_succ i ⟨v.1 j, v.2 j trivial⟩
  span_range_divFrob := by
    let Sp : Submodule R (∀ j : ι, (M j).Carrier) :=
      Submodule.span R (⋃ i : Fin (p - 1),
        Set.range (fun v : {w : ∀ j : ι, (M j).Carrier // w ∈ Submodule.pi Set.univ fun j => (M j).fil i.1} =>
          fun j => (M j).divFrob i.1 ⟨v.1 j, v.2 j trivial⟩))
    have hsingle : ∀ (j : ι) (x : (M j).Carrier), Pi.single j x ∈ Sp := by
      intro j
      have hmem : ∀ x ∈ Submodule.span R (⋃ i : Fin (p - 1), Set.range ((M j).divFrob i.1)),
          Pi.single j x ∈ Sp := by
        intro x hx
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
        · rintro _ ⟨_, ⟨i, rfl⟩, ⟨y, rfl⟩⟩
          let w : ∀ k : ι, (M k).Carrier := Pi.single j y.1
          have hw : w ∈ Submodule.pi Set.univ fun k => (M k).fil i.1 := by
            intro k _
            by_cases hkj : k = j
            · subst hkj; simp [w]
            · simp [w, Pi.single_eq_of_ne hkj]
          have heq : (fun k => (M k).divFrob i.1 ⟨w k, hw k trivial⟩) =
              Pi.single j ((M j).divFrob i.1 y) := by
            funext k
            by_cases hkj : k = j
            · subst hkj
              simp only [Pi.single_eq_same]
              congr 1
              exact Subtype.ext (by simp [w])
            · rw [Pi.single_eq_of_ne hkj]
              have hw0 : (⟨w k, hw k trivial⟩ : (M k).fil i.1) = 0 :=
                Subtype.ext (by simp [w, Pi.single_eq_of_ne hkj])
              rw [hw0, map_zero]
          rw [← heq]
          exact Submodule.subset_span (Set.mem_iUnion.mpr ⟨i, ⟨⟨w, hw⟩, rfl⟩⟩)
        · rw [Pi.single_zero]; exact Submodule.zero_mem Sp
        · intro a b _ _ ha hb
          rw [Pi.single_add]; exact Submodule.add_mem Sp ha hb
        · intro c a _ ha
          rw [Pi.single_smul]; exact Submodule.smul_mem Sp c ha
      intro x
      exact hmem x (by rw [(M j).span_range_divFrob]; trivial)
    rw [eq_top_iff]
    intro v _
    have hv : v = ∑ j : ι, Pi.single j (v j) := by
      ext k
      simp [Finset.sum_apply]
    rw [hv]
    exact Submodule.sum_mem Sp fun j _ => hsingle j (v j)

/-- Canonical additive equivalence `TcrisHom (FLModule.pi M) P ≃+ ∀ j, TcrisHom (M j) P`. -/
def TcrisHom.equivPi {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Type*} [Group G]
    (M : ι → FLModule R σ p) (P : FLPeriodTarget R σ p G) :
    TcrisHom (FLModule.pi M) P ≃+ (∀ j : ι, TcrisHom (M j) P) where
  toFun t j :=
    { toLinearMap :=
        { toFun := fun x => t.toLinearMap (Pi.single j x)
          map_add' := fun x y => by rw [Pi.single_add, map_add]
          map_smul' := fun c x => by rw [Pi.single_smul, map_smul]; rfl }
      map_fil := fun r hr => by
        rintro _ ⟨x, hx, rfl⟩
        have hmem : Pi.single j x ∈ (FLModule.pi M).fil r := by
          intro k _
          by_cases hkj : k = j
          · subst hkj; simpa using hx
          · simp [Pi.single_eq_of_ne hkj]
        exact t.map_fil r hr ⟨Pi.single j x, hmem, rfl⟩
      comm_divFrob := fun r hr x => by
        have hmem : Pi.single j x.1 ∈ (FLModule.pi M).fil r := by
          intro k _
          by_cases hkj : k = j
          · subst hkj; simp
          · simp [Pi.single_eq_of_ne hkj]
        have hc := t.comm_divFrob r hr ⟨Pi.single j x.1, hmem⟩
        have hdiv : (FLModule.pi M).divFrob r ⟨Pi.single j x.1, hmem⟩ =
            Pi.single j ((M j).divFrob r x) := by
          funext k
          by_cases hkj : k = j
          · subst hkj
            simp only [Pi.single_eq_same]
            change (M k).divFrob r ⟨(Pi.single k x.1 : ∀ m, (M m).Carrier) k, _⟩ = (M k).divFrob r x
            congr 1; exact Subtype.ext (by simp)
          · rw [Pi.single_eq_of_ne hkj]
            change (M k).divFrob r ⟨(Pi.single j x.1 : ∀ m, (M m).Carrier) k, _⟩ = 0
            have h0 : (⟨(Pi.single j x.1 : ∀ m, (M m).Carrier) k, hmem k trivial⟩ : (M k).fil r) = 0 :=
              Subtype.ext (by simp [hkj])
            rw [h0, map_zero]
        rw [hdiv] at hc
        exact hc }
  invFun f :=
    { toLinearMap :=
        { toFun := fun v => ∑ j : ι, (f j).toLinearMap (v j)
          map_add' := fun v w => by
            simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
          map_smul' := fun c v => by
            simp only [Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum] }
      map_fil := fun r hr => by
        rintro _ ⟨v, hv, rfl⟩
        exact Submodule.sum_mem _ fun j _ => (f j).map_fil r hr ⟨v j, hv j trivial, rfl⟩
      comm_divFrob := fun r hr v => by
        have hsum : (⟨∑ j : ι, (f j).toLinearMap (v.1 j),
              Submodule.sum_mem _ fun j _ => (f j).map_fil r hr ⟨v.1 j, v.2 j trivial, rfl⟩⟩ :
              P.fil r) =
            ∑ j : ι, (⟨(f j).toLinearMap (v.1 j),
              (f j).map_fil r hr ⟨v.1 j, v.2 j trivial, rfl⟩⟩ : P.fil r) := by
          apply Subtype.ext; simp
        change ∑ j : ι, (f j).toLinearMap ((M j).divFrob r ⟨v.1 j, v.2 j trivial⟩) =
          P.divFrob r hr ⟨∑ j : ι, (f j).toLinearMap (v.1 j),
            Submodule.sum_mem _ fun j _ => (f j).map_fil r hr ⟨v.1 j, v.2 j trivial, rfl⟩⟩
        rw [hsum, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        exact (f j).comm_divFrob r hr ⟨v.1 j, v.2 j trivial⟩ }
  left_inv t := by
    ext v
    change ∑ j : ι, t.toLinearMap (Pi.single j (v j)) = t.toLinearMap v
    rw [← map_sum]
    congr 1
    ext k
    simp [Finset.sum_apply]
  right_inv f := by
    funext j
    ext x
    change ∑ k : ι, (f k).toLinearMap ((Pi.single j x : ∀ m, (M m).Carrier) k) = (f j).toLinearMap x
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      rw [Pi.single_eq_of_ne hkj, map_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  map_add' _ _ := by funext j; ext x; rfl

/-- The `u`-twisted `Φ^r`-fixed subgroup `{x : P.fil r // P.divFrob r _ x = u • x.1}` as an
`AddSubgroup` of `P.fil r`. -/
def FLPeriodTarget.fixedFilUnit {G : Type*} [Group G]
    (P : FLPeriodTarget R σ p G) (r : ℕ) (hr : r < p - 1) (u : Rˣ) :
    AddSubgroup (P.fil r) where
  carrier := { x : P.fil r | P.divFrob r (Nat.le_of_lt hr) x = u.val • x.1 }
  add_mem' {a b} ha hb := by
    change P.divFrob r (Nat.le_of_lt hr) (a + b) = u.val • (a.1 + b.1)
    rw [map_add, ha, hb, smul_add]
  zero_mem' := by
    change P.divFrob r (Nat.le_of_lt hr) 0 = u.val • (0 : P.Carrier)
    rw [map_zero, smul_zero]
  neg_mem' {a} ha := by
    change P.divFrob r (Nat.le_of_lt hr) (-a) = u.val • (-a.1)
    rw [map_neg, ha, smul_neg]

/-- Evaluation equivalence for `FLModule.rankOneUnit`:
`TcrisHom (rankOneUnit R σ p r hr u) P ≃+ P.fixedFilUnit r hr u`. -/
def TcrisHom.equivRankOneUnit {G : Type*} [Group G]
    (P : FLPeriodTarget R σ p G) (r : ℕ) (hr : r < p - 1) (u : Rˣ) :
    TcrisHom (FLModule.rankOneUnit R σ p r hr u) P ≃+ P.fixedFilUnit r hr u where
  toFun t :=
    ⟨⟨t.toLinearMap 1, t.map_fil r (Nat.le_of_lt hr) ⟨1, by simp [FLModule.rankOneUnit], rfl⟩⟩, by
      have hc := t.comm_divFrob r (Nat.le_of_lt hr) ⟨1, by simp [FLModule.rankOneUnit]⟩
      have h1 : (FLModule.rankOneUnit R σ p r hr u).divFrob r ⟨1, by simp [FLModule.rankOneUnit]⟩ =
          u.val := by
        simp [FLModule.rankOneUnit]
      rw [h1] at hc
      have hu : t.toLinearMap u.val = u.val • t.toLinearMap 1 := by
        simpa [smul_eq_mul, mul_one] using map_smul t.toLinearMap u.val (1 : R)
      exact hc.symm.trans hu⟩
  invFun x :=
    { toLinearMap :=
        { toFun := fun c => c • x.1.1
          map_add' := fun c₁ c₂ => add_smul c₁ c₂ x.1.1
          map_smul' := fun c₁ c₂ => mul_smul c₁ c₂ x.1.1 }
      map_fil := fun j _ => by
        rintro _ ⟨c, hc, rfl⟩
        change c • x.1.1 ∈ P.fil j
        by_cases hjr : j ≤ r
        · exact Submodule.smul_mem _ c (P.fil_antitone hjr x.1.2)
        · simp only [FLModule.rankOneUnit, hjr, ↓reduceIte] at hc
          have hc0 : c = 0 := (Submodule.mem_bot R).mp hc
          rw [hc0, zero_smul]; exact Submodule.zero_mem _
      comm_divFrob := fun j hj c => by
        by_cases hjr : j ≤ r
        · have hdiv : (FLModule.rankOneUnit R σ p r hr u).divFrob j c =
              p ^ (r - j) • (u.val * σ c.1) := by
            simp [FLModule.rankOneUnit, hjr]
          rw [hdiv]
          have hP : P.divFrob j hj ⟨c.1 • x.1.1, Submodule.smul_mem _ c.1 (P.fil_antitone hjr x.1.2)⟩ =
              σ c.1 • P.divFrob j hj ⟨x.1.1, P.fil_antitone hjr x.1.2⟩ :=
            map_smulₛₗ (P.divFrob j hj) c.1 ⟨x.1.1, P.fil_antitone hjr x.1.2⟩
          -- Prove by induction on `k` that `P.divFrob j x = p^k • P.divFrob (j + k) x`.
          have hiter : ∀ (k : ℕ) (hk : j + k ≤ r),
              P.divFrob j hj ⟨x.1.1, P.fil_antitone hjr x.1.2⟩ =
                p ^ k • P.divFrob (j + k) (by omega) ⟨x.1.1, P.fil_antitone hk x.1.2⟩ := by
            intro k
            induction k with
            | zero => intro _; simp
            | succ k ih =>
              intro hk
              rw [ih (by omega), P.divFrob_succ (j + k) (by omega) ⟨x.1.1, P.fil_antitone hk x.1.2⟩,
                ← mul_smul, ← pow_succ]
              rfl
          have hiter_r : P.divFrob j hj ⟨x.1.1, P.fil_antitone hjr x.1.2⟩ =
              p ^ (r - j) • (u.val • x.1.1) := by
            have h1 := hiter (r - j) (by omega)
            have hcast : ∀ (m : ℕ) (hm : m ≤ p - 1) (hmr : m ≤ r), m = r →
                P.divFrob m hm ⟨x.1.1, P.fil_antitone hmr x.1.2⟩ = P.divFrob r (Nat.le_of_lt hr) x.1 := by
              intro m hm hmr heq; subst heq; rfl
            rw [hcast (j + (r - j)) (by omega) (by omega) (by omega), x.2] at h1
            exact h1
          change (p ^ (r - j) • (u.val * σ c.1)) • x.1.1 =
            P.divFrob j hj ⟨c.1 • x.1.1, _⟩
          rw [hP, hiter_r, nsmul_eq_mul, mul_smul, ← Nat.cast_smul_eq_nsmul R,
            smul_smul, smul_smul, smul_smul]
          congr 1; ring
        · have hc0 : c.1 = 0 := by
            have hbot : c.1 ∈ (⊥ : Submodule R R) := by
              simpa [FLModule.rankOneUnit, hjr] using c.2
            exact (Submodule.mem_bot R).mp hbot
          have hdiv : (FLModule.rankOneUnit R σ p r hr u).divFrob j c = 0 := by
            simp [FLModule.rankOneUnit, hjr]
          change (FLModule.rankOneUnit R σ p r hr u).divFrob j c • x.1.1 =
            P.divFrob j hj ⟨c.1 • x.1.1, _⟩
          have hsub0 : (⟨c.1 • x.1.1, by rw [hc0, zero_smul]; exact Submodule.zero_mem _⟩ : P.fil j) = 0 :=
            Subtype.ext (by change c.1 • x.1.1 = 0; rw [hc0, zero_smul])
          have hR0 : P.divFrob j hj ⟨c.1 • x.1.1, by rw [hc0, zero_smul]; exact Submodule.zero_mem _⟩ = 0 :=
            (congrArg (P.divFrob j hj) hsub0).trans (map_zero _)
          exact (congrArg (· • x.1.1) hdiv).trans ((zero_smul R x.1.1).trans hR0.symm) }
  left_inv t := by
    ext c
    change c • t.toLinearMap 1 = t.toLinearMap c
    rw [← map_smul, smul_eq_mul, mul_one]
  right_inv x := by
    apply Subtype.ext; apply Subtype.ext
    change (1 : R) • x.1.1 = x.1.1
    rw [one_smul]
  map_add' _ _ := by
    apply Subtype.ext; apply Subtype.ext; rfl

end RankOneUnitAndPi

/-! ### Section 1b: Cyclic Rank-`d` Simple FL Modules `FLModule.cyclicSimple` & `WittMod p k 1 ≃+* k` -/

section CyclicSimple

variable {p : ℕ} [hp : ThePrime p]

/-- Cyclic successor on `Fin d` (`j ↦ (j + 1) mod d`). -/
def finNext {d : ℕ} (hd : 0 < d) (j : Fin d) : Fin d :=
  ⟨(j.val + 1) % d, Nat.mod_lt _ hd⟩

/-- Cyclic predecessor on `Fin d` (`j ↦ (j + d - 1) mod d`). -/
def finPrev {d : ℕ} (hd : 0 < d) (j : Fin d) : Fin d :=
  ⟨(j.val + d - 1) % d, Nat.mod_lt _ hd⟩

lemma finNext_finPrev {d : ℕ} (hd : 0 < d) (j : Fin d) :
    finNext hd (finPrev hd j) = j := by
  ext
  simp only [finNext, finPrev]
  by_cases hj : j.val = 0
  · have h1 : (0 + d - 1) % d = d - 1 := by
      rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
    rw [hj, h1, Nat.sub_add_cancel hd, Nat.mod_self]
  · have h1 : j.val + d - 1 = d + (j.val - 1) := by omega
    rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : j.val - 1 < d),
      Nat.sub_add_cancel (by omega : 1 ≤ j.val), Nat.mod_eq_of_lt j.isLt]

lemma finPrev_finNext {d : ℕ} (hd : 0 < d) (j : Fin d) :
    finPrev hd (finNext hd j) = j := by
  ext
  simp only [finNext, finPrev]
  by_cases hj : j.val + 1 = d
  · rw [hj, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : d - 1 < d)]
    omega
  · have hlt : j.val + 1 < d := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have h1 : j.val + 1 + d - 1 = d + j.val := by omega
    rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt j.isLt]

/-- **Cyclic Rank-`d` Simple Fontaine–Laffaille Module `FLModule.cyclicSimple k d hd r hr u`:**
Over any field `k` of characteristic `p` with `σ = frobenius k p`:
- Carrier: `Fin d → k` (basis `e_j = Pi.single j 1`),
- Filtration: `Fil^i = {v | ∀ j, r j < i → v j = 0}` (i.e. `span{e_j | r j ≥ i}`),
- Divided Frobenius: `Φ^{r_j}(e_j) = e_{j+1}` for `j < d - 1` and `Φ^{r_{d-1}}(e_{d-1}) = u • e_0`. -/
@[reducible]
def FLModule.cyclicSimple (k : Type*) [Field k] [CharP k p]
    (d : ℕ) (hd : 0 < d) (r : Fin d → ℕ) (hr : ∀ j : Fin d, r j < p - 1) (u : kˣ) :
    FLModule k (frobenius k p) p where
  Carrier := Fin d → k
  fil i :=
    { carrier := { v : Fin d → k | ∀ j : Fin d, r j < i → v j = 0 }
      add_mem' := fun {a b} ha hb j hj => by simp [ha j hj, hb j hj]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun c {a} ha j hj => by simp [ha j hj] }
  fil_zero := by
    ext v; simp
  fil_top := by
    ext v
    simp only [Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq,
      Submodule.mem_bot, funext_iff, Pi.zero_apply]
    exact ⟨fun h j => h j (hr j), fun h j _ => h j⟩
  fil_antitone a b hab v hv j hj := hv j (lt_of_lt_of_le hj hab)
  divFrob i :=
    { toFun := fun v j' =>
        if r (finPrev hd j') = i then
          (if j'.val = 0 then u.val else 1) * (v.1 (finPrev hd j')) ^ p
        else 0
      map_add' := fun v w => by
        funext j'
        by_cases h : r (finPrev hd j') = i
        · simp only [h, ↓reduceIte, Pi.add_apply]
          change (if j'.val = 0 then u.val else 1) * (v.1 (finPrev hd j') + w.1 (finPrev hd j')) ^ p = _
          rw [add_pow_char, mul_add]
        · simp [h]
      map_smul' := fun c v => by
        funext j'
        by_cases h : r (finPrev hd j') = i
        · simp only [h, ↓reduceIte, Pi.smul_apply, smul_eq_mul, frobenius_def]
          have hcv : (c • v).1 (finPrev hd j') = c * v.1 (finPrev hd j') := rfl
          rw [hcv, mul_pow]; ring
        · simp [h] }
  divFrob_succ i v := by
    funext j'
    change (if r (finPrev hd j') = i then
        (if j'.val = 0 then u.val else 1) * (v.1 (finPrev hd j')) ^ p
      else 0) =
      p • (if r (finPrev hd j') = i + 1 then
        (if j'.val = 0 then u.val else 1) * (v.1 (finPrev hd j')) ^ p
      else 0)
    rw [nsmul_eq_mul, CharP.cast_eq_zero k p, zero_mul]
    by_cases h : r (finPrev hd j') = i
    · have hv0 : v.1 (finPrev hd j') = 0 := v.2 (finPrev hd j') (by omega)
      simp [h, hv0, zero_pow hp.out.ne_zero]
    · simp [h]
  span_range_divFrob := by
    let Sp : Submodule k (Fin d → k) :=
      Submodule.span k (⋃ i : Fin (p - 1),
        Set.range (fun v : { w : Fin d → k // ∀ j, r j < i.1 → w j = 0 } =>
          fun j' : Fin d =>
            if r (finPrev hd j') = i.1 then
              (if j'.val = 0 then u.val else 1) * (v.1 (finPrev hd j')) ^ p
            else 0))
    have hsingle : ∀ j' : Fin d, Pi.single j' (1 : k) ∈ Sp := by
      intro j'
      set j := finPrev hd j'
      have hj_mem : Pi.single j (1 : k) ∈ { w : Fin d → k | ∀ m, r m < r j → w m = 0 } := by
        intro m hm
        have hmj : m ≠ j := fun h => by subst h; omega
        exact Pi.single_eq_of_ne hmj 1
      have himg : (fun k' : Fin d =>
          if r (finPrev hd k') = r j then
            (if k'.val = 0 then u.val else 1) * ((Pi.single j (1 : k) : Fin d → k) (finPrev hd k')) ^ p
          else 0) =
          (if j'.val = 0 then u.val else 1) • Pi.single j' (1 : k) := by
        funext k'
        by_cases hkj : k' = j'
        · subst hkj
          simp only [j, ↓reduceIte, Pi.single_eq_same, one_pow, mul_one, Pi.smul_apply, smul_eq_mul]
        · have hprev_ne : finPrev hd k' ≠ j := fun heq => by
            apply hkj
            have := congrArg (finNext hd) heq
            rwa [finNext_finPrev, finNext_finPrev] at this
          have hsing : (Pi.single j (1 : k) : Fin d → k) (finPrev hd k') = 0 := by
            simp [hprev_ne]
          have hsing' : (Pi.single j' (1 : k) : Fin d → k) k' = 0 := by
            simp [hkj]
          change (if r (finPrev hd k') = r j then
              (if k'.val = 0 then u.val else 1) * ((Pi.single j (1 : k) : Fin d → k) (finPrev hd k')) ^ p
            else 0) =
            (if j'.val = 0 then u.val else 1) * (Pi.single j' (1 : k) : Fin d → k) k'
          rw [hsing, hsing', zero_pow hp.out.ne_zero, mul_zero, mul_zero, ite_self]
      have hmem : (if j'.val = 0 then u.val else 1) • Pi.single j' (1 : k) ∈ Sp := by
        rw [← himg]
        exact Submodule.subset_span
          (Set.mem_iUnion.mpr ⟨⟨r j, hr j⟩, ⟨⟨Pi.single j (1 : k), hj_mem⟩, rfl⟩⟩)
      by_cases hj0 : j'.val = 0
      · simp only [hj0, ↓reduceIte] at hmem
        have := Submodule.smul_mem Sp u.inv hmem
        rwa [smul_smul, u.inv_val, one_smul] at this
      · simpa [hj0] using hmem
    rw [eq_top_iff]
    intro v _
    have hv : v = ∑ j : Fin d, v j • Pi.single j (1 : k) := by
      ext m
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hv]
    exact Submodule.sum_mem Sp fun j _ => Submodule.smul_mem Sp (v j) (hsingle j)

/-- Action of `divFrob (r j)` on the `j`-th standard basis vector `e_j = Pi.single j 1` of
`FLModule.cyclicSimple`. -/
lemma FLModule.cyclicSimple_divFrob_single (k : Type*) [Field k] [CharP k p]
    (d : ℕ) (hd : 0 < d) (r : Fin d → ℕ) (hr : ∀ j : Fin d, r j < p - 1) (u : kˣ)
    (j : Fin d) :
    (FLModule.cyclicSimple (p := p) k d hd r hr u).divFrob (r j)
      ⟨Pi.single j (1 : k), fun m hm => Pi.single_eq_of_ne (fun h => by subst h; omega) 1⟩ =
      (if (finNext hd j).val = 0 then u.val else 1) • Pi.single (finNext hd j) (1 : k) := by
  funext k'
  change (if r (finPrev hd k') = r j then
      (if k'.val = 0 then u.val else 1) * ((Pi.single j (1 : k) : Fin d → k) (finPrev hd k')) ^ p
    else 0) = _
  by_cases hkj : k' = finNext hd j
  · subst hkj
    rw [finPrev_finNext]
    simp [Pi.single_eq_same, one_pow]
  · have hprev_ne : finPrev hd k' ≠ j := fun heq => by
      apply hkj
      have := congrArg (finNext hd) heq
      rwa [finNext_finPrev] at this
    have hsing : (Pi.single j (1 : k) : Fin d → k) (finPrev hd k') = 0 := by
      simp [hprev_ne]
    have hsing' : (Pi.single (finNext hd j) (1 : k) : Fin d → k) k' = 0 := by
      simp [hkj]
    change (if r (finPrev hd k') = r j then
        (if k'.val = 0 then u.val else 1) * ((Pi.single j (1 : k) : Fin d → k) (finPrev hd k')) ^ p
      else 0) =
      (if (finNext hd j).val = 0 then u.val else 1) * (Pi.single (finNext hd j) (1 : k) : Fin d → k) k'
    rw [hsing, hsing', zero_pow hp.out.ne_zero, mul_zero, mul_zero, ite_self]

/-- `FLModule.cyclicSimple k d hd r hr u` has finite `k`-length equal to `d`. -/
lemma FLModule.cyclicSimple_isFiniteLength (k : Type*) [Field k] [CharP k p]
    (d : ℕ) (hd : 0 < d) (r : Fin d → ℕ) (hr : ∀ j : Fin d, r j < p - 1) (u : kˣ) :
    IsFiniteLength k (FLModule.cyclicSimple (p := p) k d hd r hr u).Carrier :=
  isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩

lemma FLModule.cyclicSimple_length (k : Type*) [Field k] [CharP k p]
    (d : ℕ) (hd : 0 < d) (r : Fin d → ℕ) (hr : ∀ j : Fin d, r j < p - 1) (u : kˣ) :
    Module.length k (FLModule.cyclicSimple (p := p) k d hd r hr u).Carrier = d := by
  change Module.length k (Fin d → k) = d
  rw [length_pi_fin]
  have h1 : Module.length k k = 1 := by
    rw [Module.length_eq_rank, Module.rank_self, map_one]
  simp

/-- For any perfect characteristic-`p` ring `k`, `WittVector.constantCoeff` induces a ring
isomorphism `WittMod p k 1 ≃+* k` intertwining `WittMod.frob p k 1` with `frobenius k p`. -/
def WittMod.equivModOne (p : ℕ) [Fact p.Prime] {k : Type*} [CommRing k] [CharP k p]
    (hperf : Function.Surjective (frobenius k p)) :
    WittMod p k 1 ≃+* k :=
  have hker : RingHom.ker (WittVector.constantCoeff (p := p) (R := k)) =
      Ideal.span {(p : WittVector p k) ^ 1} := by
    rw [pow_one]
    ext w
    simp only [RingHom.mem_ker, Ideal.mem_span_singleton]
    constructor
    · intro hw0
      -- `w.coeff 0 = 0`, so `w = verschiebung w'`, and since `k` is perfect, `w' = frobenius w''`,
      -- hence `w = verschiebung (frobenius w'') = p * w''`.
      let w' : WittVector p k := WittVector.mk p (fun m => w.coeff (m + 1))
      have hwV : WittVector.verschiebung w' = w := by
        ext m
        cases m with
        | zero =>
          rw [WittVector.verschiebung_coeff_zero]
          exact hw0.symm
        | succ m =>
          rw [WittVector.verschiebung_coeff_succ, WittVector.coeff_mk]
      obtain ⟨w'', hw''⟩ := WittVector.frobenius_surjective_of_perfect p hperf w'
      refine ⟨w'', ?_⟩
      rw [← hwV, ← hw'', WittVector.verschiebung_frobenius, mul_comm]
    · rintro ⟨c, rfl⟩
      rw [map_mul, map_natCast, CharP.cast_eq_zero k p, zero_mul]
  have hsurj : Function.Surjective (WittVector.constantCoeff (p := p) (R := k)) := fun x =>
    ⟨WittVector.teichmuller p x, WittVector.teichmuller_coeff_zero p x⟩
  (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)

lemma WittMod.equivModOne_mk (p : ℕ) [Fact p.Prime] {k : Type*} [CommRing k] [CharP k p]
    (hperf : Function.Surjective (frobenius k p)) (w : WittVector p k) :
    WittMod.equivModOne p hperf (WittMod.mk p k 1 w) = w.coeff 0 := rfl

lemma WittMod.equivModOne_frob (p : ℕ) [Fact p.Prime] {k : Type*} [CommRing k] [CharP k p]
    (hperf : Function.Surjective (frobenius k p)) (x : WittMod p k 1) :
    WittMod.equivModOne p hperf (WittMod.frob p k 1 x) =
      frobenius k p (WittMod.equivModOne p hperf x) := by
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {(p : WittVector p k) ^ 1}) x
  change WittMod.equivModOne p hperf (WittMod.frob p k 1 (WittMod.mk p k 1 w)) =
    frobenius k p (WittMod.equivModOne p hperf (WittMod.mk p k 1 w))
  rw [WittMod.frob_mk, WittMod.equivModOne_mk, WittMod.equivModOne_mk,
    WittVector.coeff_frobenius_charP, frobenius_def]

/-- Transfer `FLModule.cyclicSimple k d hd r hr u` along `WittMod.equivModOne` to an
`FLModule (WittMod p k 1) (WittMod.frob p k 1) p`. -/
def FLModule.cyclicSimpleWittModOne (k : Type*) [Field k] [CharP k p]
    (hperf : Function.Surjective (frobenius k p))
    (d : ℕ) (hd : 0 < d) (r : Fin d → ℕ) (hr : ∀ j : Fin d, r j < p - 1) (u : kˣ) :
    FLModule (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p :=
  haveI : Fact p.Prime := ⟨hp.out⟩
  (FLModule.cyclicSimple (p := p) k d hd r hr u).restrictScalars
    (WittMod.equivModOne p hperf).toRingHom
    (WittMod.equivModOne_frob p hperf)
    hperf

/-- Canonical surjection `WittMod p k n →+* k` for `n ≥ 1`, factoring through `WittMod p k 1`. -/
def WittMod.toResidue (p : ℕ) [Fact p.Prime] {k : Type*} [CommRing k] [CharP k p]
    {n : ℕ} (hn : 1 ≤ n) : WittMod p k n →+* k :=
  Ideal.Quotient.lift (Ideal.span {(p : WittVector p k) ^ n})
    (WittVector.constantCoeff (p := p) (R := k)) (by
      intro a ha
      rcases Ideal.mem_span_singleton.mp ha with ⟨c, rfl⟩
      rw [map_mul, map_pow, map_natCast, CharP.cast_eq_zero k p,
        zero_pow (by omega : n ≠ 0), zero_mul])

lemma WittMod.toResidue_mk (p : ℕ) [Fact p.Prime] {k : Type*} [CommRing k] [CharP k p]
    {n : ℕ} (hn : 1 ≤ n) (w : WittVector p k) :
    WittMod.toResidue p hn (WittMod.mk p k n w) = w.coeff 0 := rfl

lemma WittMod.toResidue_surjective (p : ℕ) [Fact p.Prime] {k : Type*} [CommRing k] [CharP k p]
    {n : ℕ} (hn : 1 ≤ n) : Function.Surjective (WittMod.toResidue (k := k) p hn) := fun x =>
  ⟨WittMod.mk p k n (WittVector.teichmuller p x), WittVector.teichmuller_coeff_zero p x⟩

lemma WittMod.toResidue_frob (p : ℕ) [Fact p.Prime] {k : Type*} [CommRing k] [CharP k p]
    {n : ℕ} (hn : 1 ≤ n) (x : WittMod p k n) :
    WittMod.toResidue p hn (WittMod.frob p k n x) =
      frobenius k p (WittMod.toResidue p hn x) := by
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {(p : WittVector p k) ^ n}) x
  change WittMod.toResidue p hn (WittMod.frob p k n (WittMod.mk p k n w)) =
    frobenius k p (WittMod.toResidue p hn (WittMod.mk p k n w))
  rw [WittMod.frob_mk, WittMod.toResidue_mk, WittMod.toResidue_mk,
    WittVector.coeff_frobenius_charP, frobenius_def]

/-- Transfer `FLModule.cyclicSimple k d hd r hr u` to `(WittMod p k n, WittMod.frob p k n, p)`
for any `n ≥ 1` via `WittMod.toResidue p hn`. -/
def FLModule.cyclicSimpleWittMod (k : Type*) [Field k] [CharP k p]
    (hperf : Function.Surjective (frobenius k p)) {n : ℕ} (hn : 1 ≤ n)
    (d : ℕ) (hd : 0 < d) (r : Fin d → ℕ) (hr : ∀ j : Fin d, r j < p - 1) (u : kˣ) :
    FLModule (@WittMod p ⟨hp.out⟩ k _ n) (@WittMod.frob p ⟨hp.out⟩ k _ _ n) p :=
  haveI : Fact p.Prime := ⟨hp.out⟩
  (FLModule.cyclicSimple (p := p) k d hd r hr u).restrictScalars
    (WittMod.toResidue p hn)
    (WittMod.toResidue_frob p hn)
    hperf

end CyclicSimple

/-! ### Section 1c: Base-Change Splitting of Pure-Weight `cyclicSimple` into `rankOneUnit` -/

section BaseChangeSplitting

variable {p : ℕ} [hp : ThePrime p]

/-- Auxiliary geometric-sum exponent `q_sum p j = ∑_{i < j} p^i` for the eigenvector weights of
a pure-weight cyclic FL module. -/
def geomPowSum (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => geomPowSum p j + p ^ j

lemma geomPowSum_succ_mul (p j : ℕ) :
    p * geomPowSum p j + 1 = geomPowSum p (j + 1) := by
  induction j with
  | zero => simp [geomPowSum]
  | succ j ih =>
    simp only [geomPowSum]
    calc p * (geomPowSum p j + p ^ j) + 1
        = (p * geomPowSum p j + 1) + p ^ (j + 1) := by rw [pow_succ']; ring
      _ = geomPowSum p (j + 1) + p ^ (j + 1) := by rw [ih]

/-- **Base-Change Splitting Theorem for Pure-Weight `FLModule.cyclicSimple`:**
Let `M = FLModule.cyclicSimple k d hd (fun _ => r₀) hr u` be a pure-weight cyclic rank-`d` FL
module over `(k, frobenius k p)`. Over any field extension `k'` of `k` (`CharP k' p`) containing:
1. a norm root `lam : (k')ˣ` satisfying `lam.val ^ (geomPowSum p d) = algebraMap k k' u.val`, and
2. `d` elements `α : Fin d → k'` fixed by `Frob^d` (`(α m) ^ (p ^ d) = α m`) whose Moore matrix
   `M_{j, m} = (α m) ^ (p ^ j.val)` is invertible (`IsUnit (Matrix.of ...).det`),

`M.baseChange k' (frobenius k' p) _` is isomorphic as an `FLModule k' (frobenius k' p) p`
to the `d`-fold direct sum `FLModule.pi (fun _ : Fin d => FLModule.rankOneUnit k' (frobenius k' p) p r₀ hr₀ lam)`. -/
def FLModule.cyclicSimple_baseChange_iso_pi_rankOneUnit
    {k k' : Type*} [Field k] [CharP k p] [Field k'] [Algebra k k'] [CharP k' p]
    (d : ℕ) (hd : 0 < d) (r₀ : ℕ) (hr₀ : r₀ < p - 1) (u : kˣ)
    (lam : k'ˣ)
    (hlam : lam.val ^ geomPowSum p d = algebraMap k k' u.val)
    (α : Fin d → k')
    (hα_fix : ∀ m : Fin d, (α m) ^ (p ^ d) = α m)
    (hMoore : IsUnit (Matrix.of fun (j m : Fin d) => (α m) ^ (p ^ j.val)).det) :
    FLModule.Iso
      ((FLModule.cyclicSimple (p := p) k d hd (fun _ => r₀) (fun _ => hr₀) u).baseChange k'
        (frobenius k' p) (fun c => by simp [frobenius_def, map_pow]))
      (FLModule.pi fun _ : Fin d => FLModule.rankOneUnit k' (frobenius k' p) p r₀ hr₀ lam) := by
  let hσ : ∀ c : k, algebraMap k k' (frobenius k p c) = frobenius k' p (algebraMap k k' c) :=
    fun c => by simp [frobenius_def, map_pow]
  let M := FLModule.cyclicSimple (p := p) k d hd (fun _ => r₀) (fun _ => hr₀) u
  let M' := M.baseChange k' (frobenius k' p) hσ
  let L := FLModule.pi fun _ : Fin d => FLModule.rankOneUnit k' (frobenius k' p) p r₀ hr₀ lam
  -- The diagonal scaling `lam ^ (-geomPowSum p j)` times the Moore matrix `A_{j, m} = (α m)^(p^j)`.
  let A : Matrix (Fin d) (Fin d) k' := Matrix.of fun j m => (α m) ^ (p ^ j.val)
  let c : Fin d → k' := fun j => lam.inv ^ geomPowSum p j.val
  let B : Matrix (Fin d) (Fin d) k' := Matrix.of fun j m => c j * A j m
  have hB_eq : B = Matrix.diagonal c * A := by
    ext j m; simp [B, Matrix.diagonal_mul]
  have hc_unit : ∀ j : Fin d, IsUnit (c j) := fun j =>
    (lam⁻¹.isUnit).pow (geomPowSum p j.val)
  have hB_unit : IsUnit B.det := by
    rw [hB_eq, Matrix.det_mul, Matrix.det_diagonal]
    have hprod : IsUnit (∏ j : Fin d, c j) :=
      Finset.prod_induction c (fun x => IsUnit x) (fun _ _ ha hb => ha.mul hb)
        isUnit_one (fun j _ => hc_unit j)
    exact hprod.mul hMoore
  -- Canonical `k'`-linear equivalence `M'.Carrier = k' ⊗[k] (Fin d → k) ≃ₗ[k'] (Fin d → k')`.
  let bilCoord : k' →ₗ[k] (Fin d → k) →ₗ[k] (Fin d → k') :=
    { toFun := fun a =>
        { toFun := fun v j => a * algebraMap k k' (v j)
          map_add' := fun v w => funext fun j => by simp [map_add, mul_add]
          map_smul' := fun s v => funext fun j => by
            simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, Algebra.smul_def]
            ring }
      map_add' := fun a₁ a₂ => LinearMap.ext fun v => funext fun j => by simp [add_mul]
      map_smul' := fun s a => LinearMap.ext fun v => funext fun j => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
          Algebra.smul_def, RingHom.id_apply]
        ring }
  let eCoord : (k' ⊗[k] (Fin d → k)) ≃ₗ[k'] (Fin d → k') :=
    { toLinearMap :=
        { toFun := TensorProduct.lift bilCoord
          map_add' := fun z₁ z₂ => map_add _ z₁ z₂
          map_smul' := fun a z => by
            induction z using TensorProduct.inductionOn with
            | tmul r' v =>
              funext j
              simp only [TensorProduct.smul_tmul', smul_eq_mul, TensorProduct.lift.tmul,
                bilCoord, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, RingHom.id_apply]
              ring
            | add z₁ z₂ hz₁ hz₂ =>
              rw [smul_add, map_add, map_add, smul_add, hz₁, hz₂] }
      invFun := fun w => ∑ j : Fin d, w j ⊗ₜ[k] Pi.single j (1 : k)
      left_inv := fun z => by
        induction z using TensorProduct.inductionOn with
        | tmul a v =>
          have hv : v = ∑ j : Fin d, v j • Pi.single j (1 : k) := by
            ext m; simp [Finset.sum_apply, Pi.single_apply]
          conv_rhs => rw [hv, TensorProduct.tmul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [TensorProduct.lift.tmul, bilCoord, LinearMap.coe_mk, AddHom.coe_mk]
          rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_comm]
        | add z₁ z₂ hz₁ hz₂ =>
          simp only [map_add, Pi.add_apply, TensorProduct.add_tmul, Finset.sum_add_distrib, hz₁, hz₂]
      right_inv := fun w => by
        funext m
        simp only [map_sum, TensorProduct.lift.tmul, bilCoord, LinearMap.coe_mk, AddHom.coe_mk,
          Finset.sum_apply]
        rw [Finset.sum_eq_single m]
        · simp
        · intro j _ hjm; simp [Pi.single_eq_of_ne (Ne.symm hjm)]
        · intro h; exact absurd (Finset.mem_univ m) h }
  -- Invertible matrix `B` defines `eMat : (Fin d → k') ≃ₗ[k'] (Fin d → k')` via `B.mulVec`.
  let eMat : (Fin d → k') ≃ₗ[k'] (Fin d → k') :=
    LinearEquiv.ofLinearMap (Matrix.toLin' B) (Matrix.toLin' B⁻¹)
      (by
        apply LinearMap.ext; intro v
        rw [LinearMap.comp_apply, Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv B hB_unit, Matrix.one_mulVec]; rfl)
      (by
        apply LinearMap.ext; intro v
        rw [LinearMap.comp_apply, Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul B hB_unit, Matrix.one_mulVec]; rfl)
  -- Our candidate isomorphism `L.Carrier →ₗ[k'] M'.Carrier` is `eCoord.symm ∘ eMat`,
  -- and its inverse `M'.Carrier →ₗ[k'] L.Carrier` is `eMat.symm ∘ eCoord`.
  let eTot : L.Carrier ≃ₗ[k'] M'.Carrier := eMat.trans eCoord.symm
  -- Helper: check `M'.fil i` is `⊤` for `i ≤ r₀` and `⊥` for `i > r₀`.
  have hM'_fil : ∀ i : ℕ, M'.fil i = if i ≤ r₀ then ⊤ else ⊥ := by
    intro i
    by_cases hi : i ≤ r₀
    · simp only [hi, ↓reduceIte]
      rw [eq_top_iff]
      intro z _
      clear ‹z ∈ ⊤›
      induction z using TensorProduct.inductionOn with
      | tmul a v =>
        have hv : v ∈ M.fil i := fun j hj => by
          exfalso; exact not_lt.mpr hi hj
        exact ⟨a ⊗ₜ[k] ⟨v, hv⟩, rfl⟩
      | add z₁ z₂ hz₁ hz₂ => exact Submodule.add_mem _ hz₁ hz₂
    · simp only [hi, ↓reduceIte]
      rw [eq_bot_iff]
      rintro _ ⟨z, rfl⟩
      induction z using TensorProduct.inductionOn with
      | tmul a y =>
        have hy0 : y.1 = 0 := funext fun j => y.2 j (not_le.mp hi)
        change a ⊗ₜ[k] y.1 = 0
        rw [hy0, TensorProduct.tmul_zero]
      | add z₁ z₂ hz₁ hz₂ => rw [map_add]; exact Submodule.add_mem _ hz₁ hz₂
  have hL_fil : ∀ i : ℕ, L.fil i = if i ≤ r₀ then ⊤ else ⊥ := by
    intro i
    by_cases hi : i ≤ r₀
    · simp only [hi, ↓reduceIte]; ext v; simp [L, FLModule.pi, FLModule.rankOneUnit, hi]
    · simp only [hi, ↓reduceIte]; ext v; simp [L, FLModule.pi, FLModule.rankOneUnit, hi, funext_iff]
  -- Core eigenvector identity: for each `m : Fin d`, `eTot (Pi.single m 1)` has `M'.divFrob r₀`
  -- equal to `lam.val • eTot (Pi.single m 1)`.
  have heigen : ∀ (m : Fin d),
      M'.divFrob r₀ ⟨eTot (Pi.single m (1 : k')), by rw [hM'_fil r₀]; simp⟩ =
        lam.val • eTot (Pi.single m (1 : k')) := by
    intro m
    have hval : eTot (Pi.single m (1 : k')) = ∑ j : Fin d, B j m ⊗ₜ[k] Pi.single j (1 : k) := by
      change ∑ j : Fin d, (B.mulVec (Pi.single m 1) j) ⊗ₜ[k] Pi.single j (1 : k) = _
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    -- Compute `M'.divFrob r₀` on the sum of pure tensors.
    have hdiv_tmul : ∀ (a : k') (j : Fin d),
        M'.divFrob r₀ ⟨a ⊗ₜ[k] Pi.single j (1 : k), by rw [hM'_fil r₀]; simp⟩ =
          (a ^ p * (if (finNext hd j).val = 0 then algebraMap k k' u.val else 1)) ⊗ₜ[k]
            Pi.single (finNext hd j) (1 : k) := by
      intro a j
      have hinj : Function.Injective (LinearMap.baseChange k' (M.fil r₀).subtype) :=
        Module.Flat.lTensor_preserves_injective_linearMap (M.fil r₀).subtype Subtype.val_injective
      let ej : M.fil r₀ := ⟨Pi.single j (1 : k), fun _ h => (lt_irrefl r₀ h).elim⟩
      have hsub : (⟨a ⊗ₜ[k] Pi.single j (1 : k), by rw [hM'_fil r₀]; simp⟩ : M'.fil r₀) =
          LinearEquiv.ofInjective (LinearMap.baseChange k' (M.fil r₀).subtype) hinj
            (a ⊗ₜ[k] ej) := Subtype.ext rfl
      have hbc_div : M'.divFrob r₀
          (LinearEquiv.ofInjective (LinearMap.baseChange k' (M.fil r₀).subtype) hinj (a ⊗ₜ[k] ej)) =
          (a ^ p) ⊗ₜ[k] M.divFrob r₀ ej := by
        dsimp only [M', FLModule.baseChange, LinearMap.comp_apply]
        exact congrArg _ (LinearEquiv.symm_apply_apply
          (LinearEquiv.ofInjective (LinearMap.baseChange k' (M.fil r₀).subtype) hinj) (a ⊗ₜ[k] ej))
      rw [hsub, hbc_div]
      rw [FLModule.cyclicSimple_divFrob_single k d hd (fun _ => r₀) (fun _ => hr₀) u j]
      by_cases h0 : (finNext hd j).val = 0
      · simp only [h0, ↓reduceIte]
        rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_comm]
      · simp [h0]
    have hsum_sub : (⟨eTot (Pi.single m (1 : k')), by rw [hM'_fil r₀]; simp⟩ : M'.fil r₀) =
        ∑ j : Fin d, (⟨B j m ⊗ₜ[k] Pi.single j (1 : k), by rw [hM'_fil r₀]; simp⟩ : M'.fil r₀) := by
      apply Subtype.ext
      rw [hval]
      simp
    rw [hsum_sub, map_sum]
    have hLHS : ∑ j : Fin d, M'.divFrob r₀ ⟨B j m ⊗ₜ[k] Pi.single j (1 : k), by rw [hM'_fil r₀]; simp⟩ =
        ∑ j : Fin d, ((B j m) ^ p * (if (finNext hd j).val = 0 then algebraMap k k' u.val else 1)) ⊗ₜ[k]
          Pi.single (finNext hd j) (1 : k) :=
      Finset.sum_congr rfl fun j _ => hdiv_tmul (B j m) j
    rw [hLHS, hval, Finset.smul_sum]
    -- Reindex the LHS sum by `j' = finNext hd j` (bijection with inverse `finPrev hd`).
    refine Fintype.sum_equiv
      { toFun := finNext hd, invFun := finPrev hd,
        left_inv := finPrev_finNext hd, right_inv := finNext_finPrev hd } _ _ ?_
    intro j
    set j' := finNext hd j
    rw [TensorProduct.smul_tmul', smul_eq_mul]
    congr 1
    -- Prove `(B j m)^p * (if j'.val = 0 then u else 1) = lam * B j' m`.
    change (lam.inv ^ geomPowSum p j.val * (α m) ^ (p ^ j.val)) ^ p *
        (if j'.val = 0 then algebraMap k k' u.val else 1) =
      lam.val * (lam.inv ^ geomPowSum p j'.val * (α m) ^ (p ^ j'.val))
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_succ]
    by_cases hj0 : j'.val = 0
    · simp only [hj0, ↓reduceIte, geomPowSum, pow_zero, pow_one]
      have hjd : j.val + 1 = d := by
        have hmod : (j.val + 1) % d = 0 := hj0
        have hlt : j.val + 1 ≤ d := j.isLt
        rcases lt_or_eq_of_le hlt with hlt' | heq
        · rw [Nat.mod_eq_of_lt hlt'] at hmod; omega
        · exact heq
      rw [hjd, hα_fix m, ← hlam]
      have hpow : geomPowSum p j.val * p + 1 = geomPowSum p d := by
        rw [mul_comm, geomPowSum_succ_mul, hjd]
      calc lam.inv ^ (geomPowSum p j.val * p) * α m * lam.val ^ geomPowSum p d
          = lam.inv ^ (geomPowSum p j.val * p) * lam.val ^ (geomPowSum p j.val * p + 1) * α m := by
              rw [hpow]; ring
        _ = (lam.inv * lam.val) ^ (geomPowSum p j.val * p) * lam.val * α m := by
              rw [pow_succ, mul_pow]; ring
        _ = lam.val * (1 * α m) := by rw [lam.inv_val, one_pow, one_mul, one_mul]
    · simp only [hj0, ↓reduceIte, mul_one]
      have hj_succ : j'.val = j.val + 1 := by
        have hlt : j.val + 1 < d := by
          have hle : j.val + 1 ≤ d := j.isLt
          rcases lt_or_eq_of_le hle with h | h
          · exact h
          · exfalso; apply hj0; change (j.val + 1) % d = 0; rw [h, Nat.mod_self]
        exact Nat.mod_eq_of_lt hlt
      rw [hj_succ]
      have hpow : geomPowSum p (j.val + 1) = geomPowSum p j.val * p + 1 := by
        rw [mul_comm, geomPowSum_succ_mul]
      rw [hpow, pow_succ, pow_succ]
      calc lam.inv ^ (geomPowSum p j.val * p) * (α m) ^ (p ^ j.val * p)
          = (lam.val * lam.inv) * lam.inv ^ (geomPowSum p j.val * p) * (α m) ^ (p ^ j.val * p) := by
              rw [lam.val_inv, one_mul]
        _ = lam.val * (lam.inv ^ (geomPowSum p j.val * p) * lam.inv * (α m) ^ (p ^ j.val * p)) := by
              ring
  -- Build `FLModule.Hom L M'` and `FLModule.Hom M' L` from `eTot` and `eTot.symm`.
  have heTot_comm : ∀ (i : ℕ) (v : L.fil i),
      eTot (L.divFrob i v) = M'.divFrob i ⟨eTot v.1, by
        rw [hM'_fil i]
        by_cases hi : i ≤ r₀
        · simp [hi]
        · have hv0 : v.1 = 0 := by
            have hbot : v.1 ∈ (⊥ : Submodule k' L.Carrier) := by
              simpa [hL_fil i, hi] using v.2
            exact (Submodule.mem_bot k').mp hbot
          simp [hi, hv0]⟩ := by
    intro i v
    by_cases hir : i = r₀
    · subst hir
      have hv_sum : v.1 = ∑ m : Fin d, v.1 m • Pi.single m (1 : k') := by
        ext m; simp [Finset.sum_apply, Pi.single_apply]
      have hL_v : L.divFrob i v = ∑ m : Fin d, (lam.val * (v.1 m) ^ p) • Pi.single m (1 : k') := by
        funext m
        change (FLModule.rankOneUnit k' (frobenius k' p) p i hr₀ lam).divFrob i ⟨v.1 m, v.2 m trivial⟩ = _
        simp only [FLModule.rankOneUnit, le_refl, dite_true, Nat.sub_self, pow_zero, one_smul,
          LinearMap.coe_mk, AddHom.coe_mk, frobenius_def, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, Pi.single_apply]
        rw [Finset.sum_eq_single m]
        · simp
        · intro k' _ hkm; simp [hkm.symm]
        · intro h; exact absurd (Finset.mem_univ m) h
      rw [hL_v, map_sum]
      have hsub : (⟨eTot v.1, by rw [hM'_fil i]; simp⟩ : M'.fil i) =
          ∑ m : Fin d, v.1 m • (⟨eTot (Pi.single m (1 : k')), by rw [hM'_fil i]; simp⟩ : M'.fil i) := by
        apply Subtype.ext
        conv_lhs => rw [hv_sum, map_sum]
        simp [map_smul]
      rw [hsub, map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_smul, map_smulₛₗ, heigen m, frobenius_def, smul_smul, mul_comm]
    · -- For `i ≠ r₀`, both `L.divFrob i v` and `M'.divFrob i` vanish because `CharP k' p`.
      by_cases hi : i < r₀
      · have hL0 : L.divFrob i v = 0 := by
          funext m
          change (FLModule.rankOneUnit k' (frobenius k' p) p r₀ hr₀ lam).divFrob i ⟨v.1 m, v.2 m trivial⟩ = 0
          simp only [FLModule.rankOneUnit, le_of_lt hi, dite_true, LinearMap.coe_mk, AddHom.coe_mk]
          rw [nsmul_eq_mul, Nat.cast_pow, CharP.cast_eq_zero k' p, zero_pow (by omega), zero_mul]
        have hM0 : M'.divFrob i ⟨eTot v.1, by rw [hM'_fil i]; simp [le_of_lt hi]⟩ = 0 := by
          have hv1 : eTot v.1 ∈ M'.fil (i + 1) := by rw [hM'_fil (i + 1)]; simp [show i + 1 ≤ r₀ by omega]
          have hsucc := M'.divFrob_succ i ⟨eTot v.1, hv1⟩
          change M'.divFrob i ⟨eTot v.1, _⟩ = p • M'.divFrob (i + 1) ⟨eTot v.1, hv1⟩ at hsucc
          rw [hsucc, ← Nat.cast_smul_eq_nsmul k', CharP.cast_eq_zero k' p, zero_smul]
        exact (congrArg eTot hL0).trans ((map_zero eTot).trans hM0.symm)
      · have hgt : ¬ (i ≤ r₀) := by omega
        have hv0 : v.1 = 0 := by
          have hbot : v.1 ∈ (⊥ : Submodule k' L.Carrier) := by
            simpa [hL_fil i, hgt] using v.2
          exact (Submodule.mem_bot k').mp hbot
        have hv_sub0 : v = 0 := Subtype.ext hv0
        have he_sub0 : (⟨eTot v.1, by rw [hM'_fil i]; simp [hgt, hv0]⟩ : M'.fil i) = 0 :=
          Subtype.ext (by change eTot v.1 = 0; rw [hv0, map_zero])
        rw [he_sub0, map_zero]
        rw [hv_sub0, map_zero, map_zero]
  let invHom : FLModule.Hom L M' :=
    { toLinearMap := eTot.toLinearMap
      map_fil := fun i => by
        rintro _ ⟨v, hv, rfl⟩
        rw [hM'_fil i]
        by_cases hi : i ≤ r₀
        · simp [hi]
        · rw [hL_fil i] at hv; simp [hi] at hv; simp [hi, hv]
      comm_divFrob := fun i v => heTot_comm i v }
  let fwdHom : FLModule.Hom M' L :=
    { toLinearMap := eTot.symm.toLinearMap
      map_fil := fun i => by
        rintro _ ⟨z, hz, rfl⟩
        rw [hL_fil i]
        by_cases hi : i ≤ r₀
        · simp [hi]
        · rw [hM'_fil i] at hz; simp [hi] at hz; simp [hi, hz]
      comm_divFrob := fun i z => by
        apply eTot.injective
        change eTot (eTot.symm (M'.divFrob i z)) = eTot (L.divFrob i ⟨eTot.symm z.1, _⟩)
        rw [eTot.apply_symm_apply, heTot_comm i ⟨eTot.symm z.1, _⟩]
        congr 1
        exact Subtype.ext (eTot.apply_symm_apply z.1).symm }
  exact
    { hom := fwdHom
      inv := invHom
      hom_inv := FLModule.Hom.ext fun v => eTot.symm_apply_apply v
      inv_hom := FLModule.Hom.ext fun z => eTot.apply_symm_apply z }

end BaseChangeSplitting

/-! ============================================================================================
## Section 2: Strictness over `WittMod p k n`, General Cokernel, & Jordan–Hölder
============================================================================================ -/

section StrictnessAndCokernel

variable {R : Type*} [CommRing R] {σ : R ≃+* R} {p : ℕ}

/-- General cokernel `FLModule` of a strict morphism `u : FLModule.Hom M N` over any `(R, σ, p)`
where `σ : R ≃+* R` is a ring automorphism (generalizing `FLModule.cokerOfStrict` from `σ = id`
to arbitrary semilinear Frobenius `σ`). -/
def FLModule.cokerOfStrictGeneral {M N : FLModule R σ.toRingHom p}
    (u : FLModule.Hom M N)
    (hu_strict : ∀ i : ℕ, Submodule.map u.toLinearMap (M.fil i) =
      N.fil i ⊓ LinearMap.range u.toLinearMap) :
    FLModule R σ.toRingHom p :=
  let Q := LinearMap.range u.toLinearMap
  have hwell : ∀ (i : ℕ) (x₁ x₂ : N.fil i), Q.mkQ x₁.1 = Q.mkQ x₂.1 →
      Q.mkQ (N.divFrob i x₁) = Q.mkQ (N.divFrob i x₂) := by
    intro i x₁ x₂ hq
    have hdiff : x₁.1 - x₂.1 ∈ N.fil i ⊓ Q :=
      ⟨Submodule.sub_mem _ x₁.2 x₂.2, (Submodule.Quotient.eq Q).mp hq⟩
    rw [← hu_strict i] at hdiff
    rcases hdiff with ⟨m, hm, hm_eq⟩
    have hsub : x₁ - x₂ = ⟨u.toLinearMap m, u.map_fil i ⟨m, hm, rfl⟩⟩ := Subtype.ext hm_eq.symm
    have hdiv : N.divFrob i x₁ - N.divFrob i x₂ = u.toLinearMap (M.divFrob i ⟨m, hm⟩) := by
      rw [← map_sub, hsub, ← u.comm_divFrob i ⟨m, hm⟩]
    rw [← sub_eq_zero, ← map_sub, hdiv]
    exact (Submodule.Quotient.mk_eq_zero Q).mpr ⟨M.divFrob i ⟨m, hm⟩, rfl⟩
  let divFrobCoker (i : ℕ) : (Submodule.map Q.mkQ (N.fil i)) →ₛₗ[σ.toRingHom] (N.Carrier ⧸ Q) :=
    { toFun := fun z =>
        let x : N.fil i := ⟨z.2.choose, z.2.choose_spec.1⟩
        Q.mkQ (N.divFrob i x)
      map_add' := fun z₁ z₂ => by
        dsimp only
        let x₁ : N.fil i := ⟨z₁.2.choose, z₁.2.choose_spec.1⟩
        let x₂ : N.fil i := ⟨z₂.2.choose, z₂.2.choose_spec.1⟩
        let x₁₂ : N.fil i := ⟨(z₁ + z₂).2.choose, (z₁ + z₂).2.choose_spec.1⟩
        have hq : Q.mkQ x₁₂.1 = Q.mkQ (x₁ + x₂).1 := by
          change Q.mkQ (z₁ + z₂).2.choose = Q.mkQ (x₁.1 + x₂.1)
          rw [(z₁ + z₂).2.choose_spec.2, map_add, z₁.2.choose_spec.2, z₂.2.choose_spec.2]
          rfl
        rw [hwell i x₁₂ (x₁ + x₂) hq, map_add, map_add]
      map_smul' := fun c z => by
        dsimp only
        let x : N.fil i := ⟨z.2.choose, z.2.choose_spec.1⟩
        let xcx : N.fil i := ⟨(c • z).2.choose, (c • z).2.choose_spec.1⟩
        have hq : Q.mkQ xcx.1 = Q.mkQ (c • x).1 := by
          change Q.mkQ (c • z).2.choose = Q.mkQ (c • x.1)
          rw [(c • z).2.choose_spec.2, map_smul, z.2.choose_spec.2]
          rfl
        rw [hwell i xcx (c • x) hq, map_smulₛₗ, map_smul] }
  { Carrier := N.Carrier ⧸ Q
    fil := fun i => Submodule.map Q.mkQ (N.fil i)
    fil_zero := by
      rw [N.fil_zero, Submodule.map_top, LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective Q)]
    fil_top := by rw [N.fil_top, Submodule.map_bot]
    fil_antitone := fun _ _ hab => Submodule.map_mono (N.fil_antitone hab)
    divFrob := divFrobCoker
    divFrob_succ := fun i z => by
      dsimp only [divFrobCoker, LinearMap.coe_mk, AddHom.coe_mk]
      let x₁ : N.fil (i + 1) := ⟨z.2.choose, z.2.choose_spec.1⟩
      let x₀ : N.fil i := ⟨(N.fil_antitone (Nat.le_succ i) (z.2.choose_spec.1) |> fun h =>
        (⟨z.1, Submodule.map_mono (N.fil_antitone (Nat.le_succ i)) z.2⟩ : Submodule.map Q.mkQ (N.fil i)).2.choose),
        (⟨z.1, Submodule.map_mono (N.fil_antitone (Nat.le_succ i)) z.2⟩ : Submodule.map Q.mkQ (N.fil i)).2.choose_spec.1⟩
      have hq : Q.mkQ x₀.1 = Q.mkQ (⟨x₁.1, N.fil_antitone (Nat.le_succ i) x₁.2⟩ : N.fil i).1 := by
        have h1 := (⟨z.1, Submodule.map_mono (N.fil_antitone (Nat.le_succ i)) z.2⟩ :
          Submodule.map Q.mkQ (N.fil i)).2.choose_spec.2
        have h2 := z.2.choose_spec.2
        exact h1.trans h2.symm
      rw [hwell i x₀ ⟨x₁.1, N.fil_antitone (Nat.le_succ i) x₁.2⟩ hq,
        N.divFrob_succ i x₁, map_nsmul]
    span_range_divFrob := by
      let Sp := Submodule.span R (⋃ i : Fin (p - 1), Set.range (divFrobCoker i.1))
      have hmem : ∀ y ∈ Submodule.span R (⋃ i : Fin (p - 1), Set.range (N.divFrob i.1)),
          Q.mkQ y ∈ Sp := by
        intro y hy
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
        · rintro _ ⟨_, ⟨i, rfl⟩, ⟨x, rfl⟩⟩
          let z : Submodule.map Q.mkQ (N.fil i.1) := ⟨Q.mkQ x.1, ⟨x.1, x.2, rfl⟩⟩
          have hz : divFrobCoker i.1 z = Q.mkQ (N.divFrob i.1 x) := by
            dsimp only [divFrobCoker, LinearMap.coe_mk, AddHom.coe_mk]
            exact hwell i.1 ⟨z.2.choose, z.2.choose_spec.1⟩ x z.2.choose_spec.2
          rw [← hz]
          exact Submodule.subset_span (Set.mem_iUnion.mpr ⟨i, ⟨z, rfl⟩⟩)
        · rw [map_zero]; exact Submodule.zero_mem Sp
        · intro a b _ _ ha hb; rw [map_add]; exact Submodule.add_mem Sp ha hb
        · intro c a _ ha; rw [map_smul]; exact Submodule.smul_mem Sp c ha
      rw [eq_top_iff]
      intro q _
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective Q q
      exact hmem y (by rw [N.span_range_divFrob]; trivial) }

/-- Canonical strict short exact sequence `0 → im(u) → N → coker(u) → 0` for any strict morphism
`u : FLModule.Hom M N` over any `(R, σ, p)` with `σ : R ≃+* R`. -/
def FLModule.range_coker_strictShortExactGeneral {M N : FLModule R σ.toRingHom p}
    (u : FLModule.Hom M N)
    (hu_strict : ∀ i : ℕ, Submodule.map u.toLinearMap (M.fil i) =
      N.fil i ⊓ LinearMap.range u.toLinearMap) :
    FLModule.StrictShortExact
      (FLModule.rangeOfStrict (σ := σ) u hu_strict)
      N
      (FLModule.cokerOfStrictGeneral (σ := σ) u hu_strict) where
  ι :=
    { toLinearMap := (LinearMap.range u.toLinearMap).subtype
      map_fil := fun i => by
        rintro _ ⟨x, hx, rfl⟩
        exact hx
      comm_divFrob := fun i x => rfl }
  π :=
    { toLinearMap := (LinearMap.range u.toLinearMap).mkQ
      map_fil := fun i => le_refl _
      comm_divFrob := fun i x => by
        dsimp only [FLModule.cokerOfStrictGeneral, LinearMap.coe_mk, AddHom.coe_mk]
        let Q := LinearMap.range u.toLinearMap
        let z : Submodule.map Q.mkQ (N.fil i) := ⟨Q.mkQ x.1, ⟨x.1, x.2, rfl⟩⟩
        have hq : Q.mkQ z.2.choose = Q.mkQ x.1 := z.2.choose_spec.2
        have hdiff : z.2.choose - x.1 ∈ N.fil i ⊓ Q :=
          ⟨Submodule.sub_mem _ z.2.choose_spec.1 x.2, (Submodule.Quotient.eq Q).mp hq⟩
        rw [← hu_strict i] at hdiff
        rcases hdiff with ⟨m, hm, hm_eq⟩
        have hsub : (⟨z.2.choose, z.2.choose_spec.1⟩ : N.fil i) - x =
            ⟨u.toLinearMap m, u.map_fil i ⟨m, hm, rfl⟩⟩ := Subtype.ext hm_eq.symm
        have hdiv : N.divFrob i ⟨z.2.choose, z.2.choose_spec.1⟩ - N.divFrob i x =
            u.toLinearMap (M.divFrob i ⟨m, hm⟩) := by
          rw [← map_sub, hsub, ← u.comm_divFrob i ⟨m, hm⟩]
        symm
        change Q.mkQ (N.divFrob i ⟨z.2.choose, z.2.choose_spec.1⟩) = Q.mkQ (N.divFrob i x)
        rw [← sub_eq_zero, ← map_sub, hdiv]
        exact (Submodule.Quotient.mk_eq_zero Q).mpr ⟨M.divFrob i ⟨m, hm⟩, rfl⟩ }
  inj := Subtype.val_injective
  surj := Submodule.mkQ_surjective _
  exact := by
    change LinearMap.range (LinearMap.range u.toLinearMap).subtype =
      LinearMap.ker (LinearMap.range u.toLinearMap).mkQ
    rw [Submodule.range_subtype, Submodule.ker_mkQ]
  strict_ι i := by
    ext x
    simp only [Submodule.mem_inf, FLModule.rangeOfStrict]
    constructor
    · rintro ⟨⟨y, hy⟩, hfil, rfl⟩
      exact ⟨hfil, ⟨⟨y, hy⟩, rfl⟩⟩
    · rintro ⟨hfil, ⟨⟨y, hy⟩, rfl⟩⟩
      exact ⟨⟨y, hy⟩, hfil, rfl⟩
  strict_π _ := rfl

end StrictnessAndCokernel

section WittModStrictness

variable {p : ℕ} [hp : ThePrime p]

/-- For a perfect field `k` of characteristic `p`, `WittMod.frob p k n` is a ring automorphism. -/
def WittMod.frobEquiv (p : ℕ) [Fact p.Prime] {k : Type*} [Field k] [CharP k p]
    (hperf : Function.Surjective (frobenius k p)) (n : ℕ) :
    WittMod p k n ≃+* WittMod p k n :=
  RingEquiv.ofBijective (WittMod.frob p k n) ⟨by
    intro x y hxy
    obtain ⟨w₁, rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {(p : WittVector p k) ^ n}) x
    obtain ⟨w₂, rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {(p : WittVector p k) ^ n}) y
    have hmem : WittVector.frobenius w₁ - WittVector.frobenius w₂ ∈
        Ideal.span {(p : WittVector p k) ^ n} := Ideal.Quotient.eq.mp hxy
    rcases Ideal.mem_span_singleton.mp hmem with ⟨c, hc⟩
    obtain ⟨c', hc'⟩ := WittVector.frobenius_surjective_of_perfect p hperf c
    have hEq : WittVector.frobenius (w₁ - w₂) = WittVector.frobenius ((p : WittVector p k) ^ n * c') := by
      rw [map_sub, hc, map_mul, map_pow, map_natCast, hc']
    have hinj : Function.Injective (WittVector.frobenius (p := p) (R := k)) := by
      intro a b hab
      ext m
      have hcoeff := congrArg (fun z : WittVector p k => z.coeff m) hab
      rw [WittVector.coeff_frobenius_charP, WittVector.coeff_frobenius_charP] at hcoeff
      exact frobenius_inj k p hcoeff
    have hsub : w₁ - w₂ = (p : WittVector p k) ^ n * c' := hinj hEq
    exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ⟨c', hsub⟩),
    WittMod.frob_surjective p hperf n⟩

lemma WittMod.frobEquiv_toRingHom (p : ℕ) [Fact p.Prime] {k : Type*} [Field k] [CharP k p]
    (hperf : Function.Surjective (frobenius k p)) (n : ℕ) :
    (WittMod.frobEquiv p hperf n).toRingHom = WittMod.frob p k n := rfl

/-- For a perfect field `k` of characteristic `p` and `n ≥ 1`, the ideal `(p)` in `WittMod p k n`
is maximal (with residue field `k` via `WittMod.toResidue p hn`). -/
theorem WittMod.isMaximal_span_p (p : ℕ) [Fact p.Prime] {k : Type*} [Field k] [CharP k p]
    (hperf : Function.Surjective (frobenius k p)) {n : ℕ} (hn : 1 ≤ n) :
    (Ideal.span {(p : WittMod p k n)}).IsMaximal := by
  have hker : RingHom.ker (WittMod.toResidue (k := k) p hn) = Ideal.span {(p : WittMod p k n)} := by
    ext x
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {(p : WittVector p k) ^ n}) x
    simp only [RingHom.mem_ker, Ideal.mem_span_singleton]
    constructor
    · intro hw0
      change w.coeff 0 = 0 at hw0
      let w' : WittVector p k := WittVector.mk p (fun m => w.coeff (m + 1))
      have hwV : WittVector.verschiebung w' = w := by
        ext m
        cases m with
        | zero => rw [WittVector.verschiebung_coeff_zero]; exact hw0.symm
        | succ m => rw [WittVector.verschiebung_coeff_succ, WittVector.coeff_mk]
      obtain ⟨w'', hw''⟩ := WittVector.frobenius_surjective_of_perfect p hperf w'
      have hpw : w = (p : WittVector p k) * w'' := by
        rw [← hwV, ← hw'', WittVector.verschiebung_frobenius, mul_comm]
      refine ⟨WittMod.mk p k n w'', ?_⟩
      change WittMod.mk p k n w = (p : WittMod p k n) * WittMod.mk p k n w''
      rw [hpw, map_mul, map_natCast]
    · rintro ⟨c, hc⟩
      have hmap := congrArg (WittMod.toResidue (k := k) p hn) hc
      rw [map_mul, map_natCast, CharP.cast_eq_zero k p, zero_mul] at hmap
      exact hmap
  rw [← hker]
  exact RingHom.ker_isMaximal_of_surjective _ (WittMod.toResidue_surjective p hn)

/-- **Strictness over `(WittMod p k n, WittMod.frob p k n, p)`:**
For any perfect field `k` of characteristic `p` and `n ≥ 1`, every morphism `u : FLModule.Hom M N`
of finite-length FL modules over `(WittMod p k n, WittMod.frob p k n, p)` is strict. -/
theorem FLModule.Hom.isStrict_wittMod {k : Type*} [Field k] [CharP k p]
    (hperf : Function.Surjective (frobenius k p)) {n : ℕ} (hn : 1 ≤ n)
    {M N : FLModule (@WittMod p ⟨hp.out⟩ k _ n) (@WittMod.frob p ⟨hp.out⟩ k _ _ n) p}
    (hM : IsFiniteLength (@WittMod p ⟨hp.out⟩ k _ n) M.Carrier)
    (hN : IsFiniteLength (@WittMod p ⟨hp.out⟩ k _ n) N.Carrier)
    (u : FLModule.Hom M N) (i : ℕ) :
    Submodule.map u.toLinearMap (M.fil i) = N.fil i ⊓ LinearMap.range u.toLinearMap := by
  have : Fact p.Prime := ⟨hp.out⟩
  have : (Ideal.span {(p : WittMod p k n)}).IsMaximal := WittMod.isMaximal_span_p p hperf hn
  have hpn : ∀ y : N.Carrier, p ^ n • y = 0 := fun y => by
    rw [← Nat.cast_smul_eq_nsmul (WittMod p k n), WittMod.natCast_p_pow_eq_zero p k n, zero_smul]
  exact FLModule.Hom.isStrict_of_pn_torsion (σ := WittMod.frobEquiv p hperf n) n hM hN hpn u i

end WittModStrictness

/-! ### Section 2b: Simple Objects & Jordan–Hölder Decomposition -/

section JordanHolder

/-- An `FLModule R σ p` is **simple** if it is nontrivial and admits no nontrivial strict short
exact decomposition `0 → A → M → B → 0`. -/
def FLModule.IsSimple.{u, v} {R : Type u} [CommRing R] {σ : R →+* R} {p : ℕ}
    (M : FLModule.{u, v} R σ p) : Prop :=
  Nontrivial M.Carrier ∧
  ∀ (A B : FLModule.{u, v} R σ p), FLModule.StrictShortExact A M B →
    Subsingleton A.Carrier ∨ Subsingleton B.Carrier

/-- Finite strict filtration of an `FLModule` whose graded pieces are simple (`FLModule.IsSimple`). -/
inductive FLModule.HasSimpleFiltration.{u, v} {R : Type u} [CommRing R] {σ : R →+* R} {p : ℕ} :
    FLModule.{u, v} R σ p → Prop
  | zero (M : FLModule.{u, v} R σ p) (h : Subsingleton M.Carrier) : HasSimpleFiltration M
  | simple (M : FLModule.{u, v} R σ p) (h : M.IsSimple) : HasSimpleFiltration M
  | ext {A E B : FLModule.{u, v} R σ p} (S : FLModule.StrictShortExact A E B)
      (hA : HasSimpleFiltration A) (hB : HasSimpleFiltration B) : HasSimpleFiltration E

/-- Helper: in any strict short exact sequence `0 → A → E → B → 0`,
`Module.length R E.Carrier = Module.length R A.Carrier + Module.length R B.Carrier`. -/
lemma FLModule.StrictShortExact.length_eq {R : Type*} [CommRing R] {σ : R →+* R} {p : ℕ}
    {A E B : FLModule R σ p} (S : FLModule.StrictShortExact A E B) :
    Module.length R E.Carrier = Module.length R A.Carrier + Module.length R B.Carrier := by
  let Q : Submodule R E.Carrier := LinearMap.range S.ι.toLinearMap
  have hQ_eq : Module.length R Q = Module.length R A.Carrier :=
    (LinearEquiv.ofInjective S.ι.toLinearMap S.inj).length_eq.symm
  have hB_eq : Module.length R (E.Carrier ⧸ Q) = Module.length R B.Carrier := by
    have hker : LinearMap.ker S.π.toLinearMap = Q := S.exact.symm
    let e := (Submodule.quotEquivOfEq Q (LinearMap.ker S.π.toLinearMap) hker.symm).trans
      (S.π.toLinearMap.quotKerEquivOfSurjective S.surj)
    exact e.length_eq
  rw [← length_quotient_add_length Q, hQ_eq, hB_eq, add_comm]

/-- **Jordan–Hölder Decomposition for Finite-Length FL Modules:**
Every finite-length Fontaine–Laffaille module `M` over any `(R, σ, p)` admits a finite strict
filtration whose graded pieces are simple (`FLModule.HasSimpleFiltration M`). -/
theorem FLModule.hasSimpleFiltration_of_finiteLength.{u, v}
    {R : Type u} [CommRing R] {σ : R →+* R} {p : ℕ} :
    ∀ (L : ℕ) (M : FLModule.{u, v} R σ p),
      IsFiniteLength R M.Carrier →
      (Module.length R M.Carrier).toNat ≤ L →
      FLModule.HasSimpleFiltration M := by
  intro L
  induction L with
  | zero =>
    intro M hM hL
    apply FLModule.HasSimpleFiltration.zero
    have hlen0 : Module.length R M.Carrier = 0 := by
      have hne : Module.length R M.Carrier ≠ ⊤ := Module.length_ne_top_iff.mpr hM
      exact (ENat.toNat_eq_zero.mp (Nat.eq_zero_of_le_zero hL)).resolve_right hne
    exact (Module.length_eq_zero_iff (R := R) (M := M.Carrier)).mp hlen0
  | succ L ih =>
    intro M hM hL
    by_cases hsub : Subsingleton M.Carrier
    · exact FLModule.HasSimpleFiltration.zero M hsub
    · have hnt : Nontrivial M.Carrier := not_subsingleton_iff_nontrivial.mp hsub
      by_cases hsimp : M.IsSimple
      · exact FLModule.HasSimpleFiltration.simple M hsimp
      · unfold FLModule.IsSimple at hsimp
        push Not at hsimp
        obtain ⟨A, B, S, hA_nt, hB_nt⟩ := hsimp hnt
        have hA_notSub : ¬ Subsingleton A.Carrier := not_subsingleton_iff_nontrivial.mpr hA_nt
        have hB_notSub : ¬ Subsingleton B.Carrier := not_subsingleton_iff_nontrivial.mpr hB_nt
        have hlen := S.length_eq
        have hM_top : Module.length R M.Carrier ≠ ⊤ := Module.length_ne_top_iff.mpr hM
        have hA_top : Module.length R A.Carrier ≠ ⊤ := by
          intro h; rw [h, top_add] at hlen; exact hM_top hlen
        have hB_top : Module.length R B.Carrier ≠ ⊤ := by
          intro h; rw [h, add_top] at hlen; exact hM_top hlen
        have hA_fl : IsFiniteLength R A.Carrier :=
          Module.length_ne_top_iff.mp hA_top
        have hB_fl : IsFiniteLength R B.Carrier :=
          Module.length_ne_top_iff.mp hB_top
        have hA_pos : 0 < (Module.length R A.Carrier).toNat := by
          by_contra h0
          have hz : Module.length R A.Carrier = 0 :=
            (ENat.toNat_eq_zero.mp (by omega)).resolve_right hA_top
          exact hA_notSub ((Module.length_eq_zero_iff (R := R) (M := A.Carrier)).mp hz)
        have hB_pos : 0 < (Module.length R B.Carrier).toNat := by
          by_contra h0
          have hz : Module.length R B.Carrier = 0 :=
            (ENat.toNat_eq_zero.mp (by omega)).resolve_right hB_top
          exact hB_notSub ((Module.length_eq_zero_iff (R := R) (M := B.Carrier)).mp hz)
        have hsum_nat : (Module.length R M.Carrier).toNat =
            (Module.length R A.Carrier).toNat + (Module.length R B.Carrier).toNat := by
          rw [hlen, ENat.toNat_add hA_top hB_top]
        exact FLModule.HasSimpleFiltration.ext S
          (ih A hA_fl (by omega)) (ih B hB_fl (by omega))

/-- **Concrete Simplicity Theorem:**
For any prime `p`, `r₀ < p - 1`, and any non-square unit `u : (ZMod p)ˣ` (`∀ c : ZMod p, c * c ≠ u.val`),
the rank-2 cyclic FL module `FLModule.cyclicSimple (ZMod p) 2 _ (fun _ => r₀) _ u` is
simple (`FLModule.IsSimple`) in `MF_{𝔽_p}^{f, [0, p-2]}`. -/
theorem FLModule.cyclicSimple_two_isSimple_of_nonSquare {p : ℕ} [hp : ThePrime p]
    (r₀ : ℕ) (hr₀ : r₀ < p - 1) (u : (ZMod p)ˣ)
    (hnsq : ∀ c : ZMod p, c * c ≠ u.val) :
    haveI : Fact p.Prime := ⟨hp.out⟩
    (FLModule.cyclicSimple (p := p) (ZMod p) 2 (by omega) (fun _ => r₀) (fun _ => hr₀) u).IsSimple := by
  classical
  have : Fact p.Prime := ⟨hp.out⟩
  let M := FLModule.cyclicSimple (p := p) (ZMod p) 2 (by omega) (fun _ => r₀) (fun _ => hr₀) u
  refine ⟨⟨⟨Pi.single 0 (1 : ZMod p), (0 : Fin 2 → ZMod p), fun h => by
    have h0 : (1 : ZMod p) = 0 := by simpa using congrFun h 0
    exact one_ne_zero h0⟩⟩, ?_⟩
  intro A B S
  by_cases hA : Subsingleton A.Carrier
  · exact Or.inl hA
  · by_cases hB : Subsingleton B.Carrier
    · exact Or.inr hB
    · exfalso
      -- Both `A` and `B` are nontrivial, so `dim A = 1` and `dim B = 1` since `dim M = 2`.
      have hlenM : Module.length (ZMod p) M.Carrier = 2 :=
        FLModule.cyclicSimple_length (ZMod p) 2 (by omega) (fun _ => r₀) (fun _ => hr₀) u
      have hlen := S.length_eq
      rw [hlenM] at hlen
      have hA_top : Module.length (ZMod p) A.Carrier ≠ ⊤ := by
        intro h; rw [h, top_add] at hlen; exact (by decide : (2 : ℕ∞) ≠ ⊤) hlen
      have hB_top : Module.length (ZMod p) B.Carrier ≠ ⊤ := by
        intro h; rw [h, add_top] at hlen; exact (by decide : (2 : ℕ∞) ≠ ⊤) hlen
      have hA_ne0 : (Module.length (ZMod p) A.Carrier).toNat ≠ 0 := by
        intro h0
        exact hA ((Module.length_eq_zero_iff (R := ZMod p) (M := A.Carrier)).mp
          ((ENat.toNat_eq_zero.mp h0).resolve_right hA_top))
      have hB_ne0 : (Module.length (ZMod p) B.Carrier).toNat ≠ 0 := by
        intro h0
        exact hB ((Module.length_eq_zero_iff (R := ZMod p) (M := B.Carrier)).mp
          ((ENat.toNat_eq_zero.mp h0).resolve_right hB_top))
      have hsum : (Module.length (ZMod p) A.Carrier).toNat +
          (Module.length (ZMod p) B.Carrier).toNat = 2 := by
        have := congrArg ENat.toNat hlen.symm
        rwa [ENat.toNat_add hA_top hB_top] at this
      have hA_one : Module.length (ZMod p) A.Carrier = 1 := by
        have h1 : (Module.length (ZMod p) A.Carrier).toNat = 1 := by omega
        rw [← ENat.natCast_toNat hA_top, h1]; rfl
      -- Pick a nonzero element `a ∈ A.Carrier`; since `length A = 1`, `A` is spanned by `a`.
      obtain ⟨a₁, a₂, ha₁₂⟩ := not_subsingleton_iff_nontrivial.mp hA
      obtain ⟨a, ha_ne⟩ : ∃ a : A.Carrier, a ≠ 0 :=
        if h1 : a₁ ≠ 0 then ⟨a₁, h1⟩ else ⟨a₂, fun h2 => ha₁₂ (by rw [not_ne_iff.mp h1, h2])⟩
      have hspan : Submodule.span (ZMod p) {a} = ⊤ := by
        -- `Submodule.span {a}` is nontrivial (`a ≠ 0`), and `length A = 1`, so `span {a} = ⊤`.
        have hle := length_quotient_add_length (Submodule.span (ZMod p) {a})
        rw [hA_one] at hle
        have hsp_ne0 : Module.length (ZMod p) (Submodule.span (ZMod p) {a}) ≠ 0 := by
          intro hz
          have hsub := (Module.length_eq_zero_iff (R := ZMod p)
            (M := Submodule.span (ZMod p) {a})).mp hz
          have ha_mem : (⟨a, Submodule.subset_span rfl⟩ : Submodule.span (ZMod p) {a}) = 0 :=
            hsub.elim _ _
          exact ha_ne (congrArg Subtype.val ha_mem)
        have hq_top : Module.length (ZMod p) (A.Carrier ⧸ Submodule.span (ZMod p) {a}) ≠ ⊤ := by
          intro ht; rw [ht, top_add] at hle; exact (by decide : (1 : ℕ∞) ≠ ⊤) hle.symm
        have hsp_top : Module.length (ZMod p) (Submodule.span (ZMod p) {a}) ≠ ⊤ := by
          intro ht; rw [ht, add_top] at hle; exact (by decide : (1 : ℕ∞) ≠ ⊤) hle.symm
        have hsum1 : (Module.length (ZMod p) (A.Carrier ⧸ Submodule.span (ZMod p) {a})).toNat +
            (Module.length (ZMod p) (Submodule.span (ZMod p) {a})).toNat = 1 := by
          have := congrArg ENat.toNat hle
          rwa [ENat.toNat_add hq_top hsp_top] at this
        have hsp_pos : 0 < (Module.length (ZMod p) (Submodule.span (ZMod p) {a})).toNat := by
          by_contra h0
          exact hsp_ne0 ((ENat.toNat_eq_zero.mp (by omega)).resolve_right hsp_top)
        have hq_zero : Module.length (ZMod p) (A.Carrier ⧸ Submodule.span (ZMod p) {a}) = 0 :=
          (ENat.toNat_eq_zero.mp (by omega)).resolve_right hq_top
        have hq_sub := (Module.length_eq_zero_iff (R := ZMod p)
          (M := A.Carrier ⧸ Submodule.span (ZMod p) {a})).mp hq_zero
        rw [eq_top_iff]
        intro x _
        exact (Submodule.Quotient.mk_eq_zero _).mp (hq_sub.elim _ _)
      -- By `strict_ι r₀`, `S.ι a ∈ M.fil r₀ = ⊤`, so `a ∈ A.fil r₀`.
      have ha_fil : a ∈ A.fil r₀ := by
        have hmem : S.ι.toLinearMap a ∈ M.fil r₀ ⊓ LinearMap.range S.ι.toLinearMap :=
          ⟨fun _ h => (lt_irrefl r₀ h).elim, a, rfl⟩
        rw [← S.strict_ι r₀] at hmem
        rcases hmem with ⟨a', ha', ha'eq⟩
        rwa [← S.inj ha'eq]
      -- Since `span {a} = ⊤`, `A.divFrob r₀ ⟨a, ha_fil⟩ = c • a` for some `c : ZMod p`.
      have hdiv_mem : A.divFrob r₀ ⟨a, ha_fil⟩ ∈ Submodule.span (ZMod p) {a} := by
        rw [hspan]; trivial
      rcases Submodule.mem_span_singleton.mp hdiv_mem with ⟨c, hc⟩
      -- Apply `S.ι`: `M.divFrob r₀ (S.ι a) = c • (S.ι a)`.
      set v : Fin 2 → ZMod p := S.ι.toLinearMap a
      have hv_ne : v ≠ 0 := fun h0 => ha_ne (S.inj (h0.trans (map_zero S.ι.toLinearMap).symm))
      have hv_eig : M.divFrob r₀ ⟨v, fun _ h => (lt_irrefl r₀ h).elim⟩ = c • v := by
        have hcomm := S.ι.comm_divFrob r₀ ⟨a, ha_fil⟩
        rw [← hcomm, ← hc, map_smul]
      -- Evaluate at `0` and `1`: `(u * (v 1)^p, (v 0)^p) = (c * v 0, c * v 1)`.
      have hv0 : u.val * (v 1) ^ p = c * v 0 := by
        have h := congrFun hv_eig 0
        simpa [M, FLModule.cyclicSimple, finPrev] using h
      have hv1 : (v 0) ^ p = c * v 1 := by
        have h := congrFun hv_eig 1
        simpa [M, FLModule.cyclicSimple, finPrev] using h
      rw [ZMod.pow_card] at hv0 hv1
      -- Now `v 0 = c * v 1` and `u.val * v 1 = c * v 0 = c * c * v 1`.
      have hv1_ne : v 1 ≠ 0 := by
        intro h1
        rw [h1, mul_zero] at hv1
        apply hv_ne
        funext j
        fin_cases j
        · exact hv1
        · exact h1
      rw [hv1] at hv0
      have hsq : c * c = u.val := by
        have hmul : (c * c) * v 1 = u.val * v 1 := by
          calc (c * c) * v 1 = c * (c * v 1) := by ring
            _ = u.val * v 1 := hv0.symm
        exact mul_right_cancel₀ hv1_ne hmul
      exact hnsq c hsq

end JordanHolder

/-! ============================================================================================
## Section 3: Base-Change Adjunction, Cyclic Fundamental Exact Sequence, Exactness, Length, & Faithfulness
============================================================================================ -/

section BaseChangeAdjunction

variable {R R' : Type*} [CommRing R] [CommRing R'] [Algebra R R'] [Module.Flat R R']
variable {σ : R →+* R} {σ' : R' →+* R'} {q : ℕ} {G : Type*} [Group G]

/-- Forward direction of `TcrisHom.baseChangeEquiv`: restrict `t' : R' ⊗_R M → P'` to `M → P'`. -/
def TcrisHom.baseChangeTo
    (hσ : ∀ r : R, algebraMap R R' (σ r) = σ' (algebraMap R R' r))
    (M : FLModule R σ q) (P' : FLPeriodTarget R' σ' q G)
    (t' : TcrisHom (M.baseChange R' σ' hσ) P') :
    TcrisHom M (P'.restrictScalars (algebraMap R R') hσ) where
  toLinearMap :=
    { toFun := fun x => t'.toLinearMap ((1 : R') ⊗ₜ[R] x)
      map_add' := fun x y => by
        change t'.toLinearMap ((1 : R') ⊗ₜ[R] (x + y)) =
          t'.toLinearMap ((1 : R') ⊗ₜ[R] x) + t'.toLinearMap ((1 : R') ⊗ₜ[R] y)
        rw [TensorProduct.tmul_add, map_add]
      map_smul' := fun c x => by
        change t'.toLinearMap ((1 : R') ⊗ₜ[R] (c • x)) =
          algebraMap R R' c • t'.toLinearMap ((1 : R') ⊗ₜ[R] x)
        have h1 : (1 : R') ⊗ₜ[R] (c • x) = algebraMap R R' c • ((1 : R') ⊗ₜ[R] x) := by
          rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one,
            smul_eq_mul, mul_one]
        rw [h1, map_smul] }
  map_fil := fun r hr => by
    rintro _ ⟨x, hx, rfl⟩
    exact t'.map_fil r hr ⟨(1 : R') ⊗ₜ[R] x, ⟨(1 : R') ⊗ₜ[R] ⟨x, hx⟩, rfl⟩, rfl⟩
  comm_divFrob := fun r hr x => by
    have hinj : Function.Injective (LinearMap.baseChange R' (M.fil r).subtype) :=
      Module.Flat.lTensor_preserves_injective_linearMap (M.fil r).subtype Subtype.val_injective
    have hdiv : (M.baseChange R' σ' hσ).divFrob r
        ⟨(1 : R') ⊗ₜ[R] x.1, ⟨(1 : R') ⊗ₜ[R] x, rfl⟩⟩ = (1 : R') ⊗ₜ[R] M.divFrob r x := by
      have hsub : (⟨(1 : R') ⊗ₜ[R] x.1, ⟨(1 : R') ⊗ₜ[R] x, rfl⟩⟩ : (M.baseChange R' σ' hσ).fil r) =
          LinearEquiv.ofInjective (LinearMap.baseChange R' (M.fil r).subtype) hinj
            ((1 : R') ⊗ₜ[R] x) := Subtype.ext rfl
      rw [hsub]
      dsimp only [FLModule.baseChange, LinearMap.comp_apply]
      have hsym := LinearEquiv.symm_apply_apply
        (LinearEquiv.ofInjective (LinearMap.baseChange R' (M.fil r).subtype) hinj)
        ((1 : R') ⊗ₜ[R] x)
      exact (congrArg _ hsym).trans (by change σ' 1 ⊗ₜ[R] M.divFrob r x = _; rw [map_one])
    have hc := t'.comm_divFrob r hr ⟨(1 : R') ⊗ₜ[R] x.1, ⟨(1 : R') ⊗ₜ[R] x, rfl⟩⟩
    rw [hdiv] at hc
    exact hc

/-- Inverse direction of `TcrisHom.baseChangeEquiv`: extend `t : M → P'` `R'`-linearly to `R' ⊗_R M → P'`. -/
def TcrisHom.baseChangeInv
    (hσ : ∀ r : R, algebraMap R R' (σ r) = σ' (algebraMap R R' r))
    (M : FLModule R σ q) (P' : FLPeriodTarget R' σ' q G)
    (t : TcrisHom M (P'.restrictScalars (algebraMap R R') hσ)) :
    TcrisHom (M.baseChange R' σ' hσ) P' :=
  letI : Module R P'.Carrier := Module.compHom P'.Carrier (algebraMap R R')
  let tFun : M.Carrier → P'.Carrier := fun x => t.toLinearMap x
  let bil : R' →ₗ[R] M.Carrier →ₗ[R] P'.Carrier :=
    { toFun := fun a =>
        { toFun := fun x => a • tFun x
          map_add' := fun x y => by
            have hadd : tFun (x + y) = tFun x + tFun y := map_add t.toLinearMap x y
            rw [hadd, smul_add]
          map_smul' := fun c x => by
            have ht : tFun (c • x) = algebraMap R R' c • tFun x := t.toLinearMap.map_smul' c x
            change a • tFun (c • x) = algebraMap R R' c • (a • tFun x)
            rw [ht, smul_comm] }
      map_add' := fun a₁ a₂ => LinearMap.ext fun x => add_smul a₁ a₂ (tFun x)
      map_smul' := fun c a => LinearMap.ext fun x => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          Algebra.smul_def]
        exact mul_smul (algebraMap R R' c) a (tFun x) }
  let raw : R' ⊗[R] M.Carrier →ₗ[R] P'.Carrier := TensorProduct.lift bil
  let toLin : (M.baseChange R' σ' hσ).Carrier →ₗ[R'] P'.Carrier :=
    { toFun := raw
      map_add' := fun z₁ z₂ => map_add raw z₁ z₂
      map_smul' := fun a z => by
        induction z using TensorProduct.inductionOn with
        | tmul r' x =>
          change (a * r') • tFun x = a • (r' • tFun x)
          rw [mul_smul]
        | add z₁ z₂ hz₁ hz₂ => rw [smul_add, map_add, map_add, smul_add, hz₁, hz₂] }
  { toLinearMap := toLin
    map_fil := fun r hr => by
      rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
      induction w using TensorProduct.inductionOn with
      | tmul r' y =>
        change r' • tFun y.1 ∈ P'.fil r
        exact Submodule.smul_mem _ r' (t.map_fil r hr ⟨y.1, y.2, rfl⟩)
      | add w₁ w₂ hw₁ hw₂ =>
        rw [map_add, map_add]
        exact Submodule.add_mem _ hw₁ hw₂
    comm_divFrob := fun r hr z => by
      rcases z with ⟨zval, ⟨w, hw⟩⟩
      induction w using TensorProduct.inductionOn generalizing zval with
      | tmul r' y =>
        subst hw
        have hinj : Function.Injective (LinearMap.baseChange R' (M.fil r).subtype) :=
          Module.Flat.lTensor_preserves_injective_linearMap (M.fil r).subtype Subtype.val_injective
        have hdiv : (M.baseChange R' σ' hσ).divFrob r
            ⟨LinearMap.baseChange R' (M.fil r).subtype (r' ⊗ₜ[R] y), ⟨r' ⊗ₜ[R] y, rfl⟩⟩ =
            σ' r' ⊗ₜ[R] M.divFrob r y := by
          have hsub : (⟨LinearMap.baseChange R' (M.fil r).subtype (r' ⊗ₜ[R] y), ⟨r' ⊗ₜ[R] y, rfl⟩⟩ :
              (M.baseChange R' σ' hσ).fil r) =
              LinearEquiv.ofInjective (LinearMap.baseChange R' (M.fil r).subtype) hinj (r' ⊗ₜ[R] y) :=
            Subtype.ext rfl
          rw [hsub]
          dsimp only [FLModule.baseChange, LinearMap.comp_apply]
          exact congrArg _ (LinearEquiv.symm_apply_apply
            (LinearEquiv.ofInjective (LinearMap.baseChange R' (M.fil r).subtype) hinj) (r' ⊗ₜ[R] y))
        rw [hdiv]
        change σ' r' • tFun (M.divFrob r y) =
          P'.divFrob r hr ⟨r' • tFun y.1, Submodule.smul_mem _ r' (t.map_fil r hr ⟨y.1, y.2, rfl⟩)⟩
        have hsmul : P'.divFrob r hr
            ⟨r' • tFun y.1, Submodule.smul_mem _ r' (t.map_fil r hr ⟨y.1, y.2, rfl⟩)⟩ =
            σ' r' • P'.divFrob r hr ⟨tFun y.1, t.map_fil r hr ⟨y.1, y.2, rfl⟩⟩ :=
          map_smulₛₗ (P'.divFrob r hr) r' ⟨tFun y.1, t.map_fil r hr ⟨y.1, y.2, rfl⟩⟩
        rw [hsmul]
        congr 1
        exact t.comm_divFrob r hr y
      | add w₁ w₂ hw₁ hw₂ =>
        subst hw
        have hmem : ∀ u : R' ⊗[R] M.fil r,
            toLin (LinearMap.baseChange R' (M.fil r).subtype u) ∈ P'.fil r := fun u => by
          induction u using TensorProduct.inductionOn with
          | tmul r' y =>
            change r' • tFun y.1 ∈ P'.fil r
            exact Submodule.smul_mem _ r' (t.map_fil r hr ⟨y.1, y.2, rfl⟩)
          | add u₁ u₂ hu₁ hu₂ => rw [map_add, map_add]; exact Submodule.add_mem _ hu₁ hu₂
        have hsplitM : (⟨LinearMap.baseChange R' (M.fil r).subtype (w₁ + w₂), ⟨w₁ + w₂, rfl⟩⟩ :
              (M.baseChange R' σ' hσ).fil r) =
            ⟨LinearMap.baseChange R' (M.fil r).subtype w₁, ⟨w₁, rfl⟩⟩ +
            ⟨LinearMap.baseChange R' (M.fil r).subtype w₂, ⟨w₂, rfl⟩⟩ :=
          Subtype.ext (map_add _ w₁ w₂)
        have hsplitP : (⟨toLin (LinearMap.baseChange R' (M.fil r).subtype (w₁ + w₂)), hmem (w₁ + w₂)⟩ :
              P'.fil r) =
            ⟨toLin (LinearMap.baseChange R' (M.fil r).subtype w₁), hmem w₁⟩ +
            ⟨toLin (LinearMap.baseChange R' (M.fil r).subtype w₂), hmem w₂⟩ :=
          Subtype.ext (by
            change toLin (LinearMap.baseChange R' (M.fil r).subtype (w₁ + w₂)) =
              toLin (LinearMap.baseChange R' (M.fil r).subtype w₁) +
                toLin (LinearMap.baseChange R' (M.fil r).subtype w₂)
            rw [map_add, map_add])
        have h1 := hw₁ _ rfl
        have h2 := hw₂ _ rfl
        conv_lhs => rw [hsplitM, map_add, map_add]
        rw [h1, h2, ← map_add]
        exact congrArg (P'.divFrob r hr) hsplitP.symm }

/-- **Canonical Base-Change / Restriction-of-Scalars Adjunction for `TcrisHom`:**
For any flat `R`-algebra `R'` with Frobenius lift `σ'` extending `σ`, any `M : FLModule R σ q`,
and any period target `P' : FLPeriodTarget R' σ' q G`, there is a canonical `G`-equivariant
additive isomorphism:
`TcrisHom (M.baseChange R' σ' hσ) P' ≃+ TcrisHom M (P'.restrictScalars (algebraMap R R') hσ)`. -/
def TcrisHom.baseChangeEquiv
    (hσ : ∀ r : R, algebraMap R R' (σ r) = σ' (algebraMap R R' r))
    (M : FLModule R σ q) (P' : FLPeriodTarget R' σ' q G) :
    TcrisHom (M.baseChange R' σ' hσ) P' ≃+
      TcrisHom M (P'.restrictScalars (algebraMap R R') hσ) where
  toFun := TcrisHom.baseChangeTo hσ M P'
  invFun := TcrisHom.baseChangeInv hσ M P'
  left_inv t' := by
    ext z
    induction z using TensorProduct.inductionOn with
    | tmul r' x =>
      have h1 : r' ⊗ₜ[R] x = r' • ((1 : R') ⊗ₜ[R] x) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      change r' • t'.toLinearMap ((1 : R') ⊗ₜ[R] x) = t'.toLinearMap (r' ⊗ₜ[R] x)
      rw [h1, map_smul]
    | add z₁ z₂ hz₁ hz₂ =>
      change (TcrisHom.baseChangeInv hσ M P' (TcrisHom.baseChangeTo hσ M P' t')).toLinearMap (z₁ + z₂) =
        t'.toLinearMap (z₁ + z₂)
      rw [map_add, map_add, hz₁, hz₂]
  right_inv t := by
    ext x
    let y : P'.Carrier := t.toLinearMap x
    exact one_smul R' y
  map_add' _ _ := by ext x; rfl

lemma TcrisHom.baseChangeEquiv_natural
    (hσ : ∀ r : R, algebraMap R R' (σ r) = σ' (algebraMap R R' r))
    {M N : FLModule R σ q} (P' : FLPeriodTarget R' σ' q G)
    (u : FLModule.Hom M N) (t' : TcrisHom (N.baseChange R' σ' hσ) P') :
    TcrisHom.baseChangeEquiv hσ M P' (TcrisHom.map P' (u.baseChange R' σ' hσ) t') =
      TcrisHom.map (P'.restrictScalars (algebraMap R R') hσ) u
        (TcrisHom.baseChangeEquiv hσ N P' t') := by
  ext x; rfl

lemma TcrisHom.baseChangeEquiv_galAction
    (hσ : ∀ r : R, algebraMap R R' (σ r) = σ' (algebraMap R R' r))
    (M : FLModule R σ q) (P' : FLPeriodTarget R' σ' q G)
    (g : G) (t' : TcrisHom (M.baseChange R' σ' hσ) P') :
    TcrisHom.baseChangeEquiv hσ M P' (TcrisHom.galAction _ P' g t') =
      TcrisHom.galAction M (P'.restrictScalars (algebraMap R R') hσ) g
        (TcrisHom.baseChangeEquiv hσ M P' t') := by
  ext x; rfl

end BaseChangeAdjunction

/-! ### Section 3b: Cyclic Fundamental Exact Sequence on `A_cris / p^n` & `FundExactSurjUnit` -/

section CyclicFundExactSeq

variable {p : ℕ} [hp : ThePrime p]

/-- **Cyclic Artin–Schreier Solver over `OFlat`:**
For any `d ≥ 1` and any `c, a : Fin d → OFlat`, there exists `b : Fin d → OFlat` satisfying
`(b j) ^ p - c j * b (finNext hd j) = a j` for all `j : Fin d`.
Proof: eliminates `b 1, ..., b (d - 1)` into a single monic polynomial `X^(p^d) - C * X - A = 0`
over `OFlat`, solves it via `OFlat.isAbsIntegrallyClosed`, and back-substitutes via `p`-th roots
in `OFlat` (using injectivity of `x ↦ x^(p^(d-1))` in char `p`). -/
theorem OFlat.exists_cyclic_artin_schreier (d : ℕ) (hd : 0 < d)
    (c a : Fin d → OFlat (p := p)) :
    ∃ b : Fin d → OFlat (p := p),
      ∀ j : Fin d, (b j) ^ p - c j * b (finNext hd j) = a j := by
  haveI : Fact p.Prime := ⟨hp.out⟩
  haveI : IsAbsIntegrallyClosed (OFlat (p := p)) := OFlat.isAbsIntegrallyClosed
  -- Index helper `idx m = m mod d`.
  let idx : ℕ → Fin d := fun m => ⟨m % d, Nat.mod_lt m hd⟩
  have hidx_succ : ∀ m : ℕ, idx (m + 1) = finNext hd (idx m) := fun m => by
    ext; simp [idx, finNext, Nat.add_mod]
  have hidx_zero : idx 0 = ⟨0, hd⟩ := by ext; simp [idx]
  have hidx_d : idx d = ⟨0, hd⟩ := by ext; simp [idx]
  -- Define `C(m), A(m)` inductively so that `b(0)^(p^m) = C(m) * b(idx m) + A(m)`.
  let coeffC : ℕ → OFlat (p := p) := Nat.rec 1 (fun m prev => prev ^ p * c (idx m))
  let coeffA : ℕ → OFlat (p := p) := Nat.rec 0 (fun m prev => (coeffC m) ^ p * a (idx m) + prev ^ p)
  have hcoeffC_zero : coeffC 0 = 1 := rfl
  have hcoeffC_succ : ∀ m, coeffC (m + 1) = (coeffC m) ^ p * c (idx m) := fun _ => rfl
  have hcoeffA_zero : coeffA 0 = 0 := rfl
  have hcoeffA_succ : ∀ m, coeffA (m + 1) = (coeffC m) ^ p * a (idx m) + (coeffA m) ^ p := fun _ => rfl
  -- Solve the monic polynomial `X^(p^d) - C(d) * X - A(d) = 0` in `OFlat`.
  let P : Polynomial (OFlat (p := p)) :=
    Polynomial.X ^ (p ^ d) - Polynomial.C (coeffC d) * Polynomial.X - Polynomial.C (coeffA d)
  have hpd_gt1 : 1 < p ^ d := one_lt_pow₀ hp.out.one_lt (by omega)
  have hP_monic : P.Monic := by
    have h1 : (Polynomial.X ^ (p ^ d) - Polynomial.C (coeffC d) * Polynomial.X :
        Polynomial (OFlat (p := p))).Monic := by
      refine (Polynomial.monic_X_pow (p ^ d)).sub_of_left ?_
      calc (Polynomial.C (coeffC d) * Polynomial.X).degree
          ≤ (Polynomial.C (coeffC d)).degree + Polynomial.X.degree := Polynomial.degree_mul_le _ _
        _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by simp)
        _ < (p ^ d : WithBot ℕ) := by
            have : (1 : WithBot ℕ) < (p ^ d : ℕ) := by exact_mod_cast hpd_gt1
            simpa using this
        _ = (Polynomial.X ^ (p ^ d) : Polynomial (OFlat (p := p))).degree := by simp
    refine h1.sub_of_left ?_
    have hdeg1 : (Polynomial.X ^ (p ^ d) - Polynomial.C (coeffC d) * Polynomial.X :
        Polynomial (OFlat (p := p))).degree = (p ^ d : ℕ) := by
      rw [Polynomial.degree_sub_eq_left_of_degree_lt]
      · simp
      · calc (Polynomial.C (coeffC d) * Polynomial.X).degree
            ≤ (Polynomial.C (coeffC d)).degree + Polynomial.X.degree := Polynomial.degree_mul_le _ _
          _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by simp)
          _ < (p ^ d : WithBot ℕ) := by
              have : (1 : WithBot ℕ) < (p ^ d : ℕ) := by exact_mod_cast hpd_gt1
              simpa using this
          _ = (Polynomial.X ^ (p ^ d) : Polynomial (OFlat (p := p))).degree := by simp
    rw [hdeg1]
    exact lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast (by omega : 0 < p ^ d))
  have hP_natDeg : P.natDegree = p ^ d := by
    refine Polynomial.natDegree_eq_of_degree_eq_some ?_
    rw [Polynomial.degree_sub_eq_left_of_degree_lt]
    · rw [Polynomial.degree_sub_eq_left_of_degree_lt]
      · simp
      · calc (Polynomial.C (coeffC d) * Polynomial.X).degree
            ≤ (Polynomial.C (coeffC d)).degree + Polynomial.X.degree := Polynomial.degree_mul_le _ _
          _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by simp)
          _ < (p ^ d : WithBot ℕ) := by
              have : (1 : WithBot ℕ) < (p ^ d : ℕ) := by exact_mod_cast hpd_gt1
              simpa using this
          _ = (Polynomial.X ^ (p ^ d) : Polynomial (OFlat (p := p))).degree := by simp
    · rw [Polynomial.degree_sub_eq_left_of_degree_lt]
      · exact lt_of_le_of_lt Polynomial.degree_C_le (by simp; exact_mod_cast (by omega : 0 < p ^ d))
      · calc (Polynomial.C (coeffC d) * Polynomial.X).degree
            ≤ (Polynomial.C (coeffC d)).degree + Polynomial.X.degree := Polynomial.degree_mul_le _ _
          _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by simp)
          _ < (p ^ d : WithBot ℕ) := by
              have : (1 : WithBot ℕ) < (p ^ d : ℕ) := by exact_mod_cast hpd_gt1
              simpa using this
          _ = (Polynomial.X ^ (p ^ d) : Polynomial (OFlat (p := p))).degree := by simp
  have hP_deg : 0 < P.natDegree := by omega
  obtain ⟨b0, hb0_root⟩ := IsAbsIntegrallyClosed.exists_root P hP_monic hP_deg
  have hb0_eq : b0 ^ (p ^ d) = coeffC d * b0 + coeffA d := by
    have h0 : b0 ^ (p ^ d) - coeffC d * b0 - coeffA d = 0 := by
      simpa [P, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] using hb0_root
    linear_combination h0
  -- Helper: every element `y : OFlat` has a `p`-th root `x : OFlat` (`x^p = y`).
  have hex_pth : ∀ y : OFlat (p := p), ∃ x : OFlat (p := p), x ^ p = y := fun y => by
    let Q : Polynomial (OFlat (p := p)) := Polynomial.X ^ p - Polynomial.C y
    have hQ_monic : Q.Monic :=
      (Polynomial.monic_X_pow p).sub_of_left
        (lt_of_le_of_lt Polynomial.degree_C_le (by simp; exact_mod_cast hp.out.pos))
    have hQ_natDeg : Q.natDegree = p := by
      refine Polynomial.natDegree_eq_of_degree_eq_some ?_
      rw [Polynomial.degree_sub_eq_left_of_degree_lt]
      · simp
      · exact lt_of_le_of_lt Polynomial.degree_C_le (by simp; exact_mod_cast hp.out.pos)
    have hQ_deg : 0 < Q.natDegree := by rw [hQ_natDeg]; exact hp.out.pos
    obtain ⟨x, hx⟩ := IsAbsIntegrallyClosed.exists_root Q hQ_monic hQ_deg
    exact ⟨x, sub_eq_zero.mp (by simpa [Q, Polynomial.IsRoot.def] using hx)⟩
  -- Define `bBack : ℕ → OFlat` walking backwards from `d`:
  -- `bBack 0 = b0`, `bBack (k + 1)` is a `p`-th root of `c(idx (d - (k + 1))) * bBack k + a(idx (d - (k + 1)))`.
  let bBack : ℕ → OFlat (p := p) :=
    Nat.rec b0 (fun k prev => (hex_pth (c (idx (d - (k + 1))) * prev + a (idx (d - (k + 1))))).choose)
  have hbBack_zero : bBack 0 = b0 := rfl
  have hbBack_spec : ∀ k : ℕ,
      (bBack (k + 1)) ^ p = c (idx (d - (k + 1))) * bBack k + a (idx (d - (k + 1))) := fun k =>
    (hex_pth (c (idx (d - (k + 1))) * bBack k + a (idx (d - (k + 1))))).choose_spec
  -- Define `b : Fin d → OFlat` by `b j = if j.val = 0 then b0 else bBack (d - j.val)`.
  let b : Fin d → OFlat (p := p) := fun j => if j.val = 0 then b0 else bBack (d - j.val)
  -- For `j.val > 0`, `(b j)^p = c j * b (finNext hd j) + a j` holds directly from `hbBack_spec`.
  have hb_pos : ∀ (j : Fin d), j.val ≠ 0 →
      (b j) ^ p = c j * b (finNext hd j) + a j := by
    intro j hj
    have h1 : d - j.val = (d - j.val - 1) + 1 := by omega
    have h2 : d - ((d - j.val - 1) + 1) = j.val := by omega
    have hidx_j : idx (d - ((d - j.val - 1) + 1)) = j := by
      ext; simp [idx, h2, Nat.mod_eq_of_lt j.isLt]
    have hbj : b j = bBack ((d - j.val - 1) + 1) := by
      dsimp only [b]; rw [if_neg hj, h1]
    rw [hbj, hbBack_spec (d - j.val - 1), hidx_j]
    congr 2
    by_cases hlast : j.val + 1 = d
    · have hnext0 : (finNext hd j).val = 0 := by simp [finNext, hlast]
      have hd0 : d - j.val - 1 = 0 := by omega
      simp [b, hnext0, hd0, hbBack_zero]
    · have hnext_val : (finNext hd j).val = j.val + 1 := by
        simp [finNext, Nat.mod_eq_of_lt (by omega : j.val + 1 < d)]
      have hnext_ne0 : (finNext hd j).val ≠ 0 := by omega
      have hsub : d - (finNext hd j).val = d - j.val - 1 := by omega
      simp [b, hnext_ne0, hsub]
  -- Now prove by induction on `k` (for `1 ≤ k ≤ d`) that
  -- `(c ⟨0, hd⟩ * b (finNext hd ⟨0, hd⟩) + a ⟨0, hd⟩) ^ (p ^ (k - 1)) = coeffC k * b (idx k) + coeffA k`.
  have hchain : ∀ (k : ℕ), 1 ≤ k → k ≤ d →
      (c ⟨0, hd⟩ * b (finNext hd ⟨0, hd⟩) + a ⟨0, hd⟩) ^ (p ^ (k - 1)) =
        coeffC k * b (idx k) + coeffA k := by
    intro k hk1 hkd
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        simp [hcoeffC_succ, hcoeffC_zero, hcoeffA_succ, hcoeffA_zero, hidx_zero, hidx_succ,
          one_pow, zero_pow hp.out.ne_zero]
      · have hih := ih (by omega) (by omega)
        have hpow_eq : p ^ k = p ^ (k - 1) * p := by
          rw [← pow_succ]; congr 1; omega
        rw [Nat.add_sub_cancel, hpow_eq, pow_mul, hih, add_pow_char, mul_pow]
        have hidx_ne0 : (idx k).val ≠ 0 := by
          simp [idx, Nat.mod_eq_of_lt (by omega : k < d), hk0]
        rw [hb_pos (idx k) hidx_ne0, ← hidx_succ k, hcoeffC_succ, hcoeffA_succ]
        ring
  -- At `k = d`: `(c 0 * b (next 0) + a 0)^(p^(d-1)) = coeffC d * b 0 + coeffA d = b0^(p^d) = (b0^p)^(p^(d-1))`.
  have hb0_check : (b ⟨0, hd⟩) ^ p = c ⟨0, hd⟩ * b (finNext hd ⟨0, hd⟩) + a ⟨0, hd⟩ := by
    have hch := hchain d hd le_rfl
    rw [hidx_d] at hch
    have hb0_val : b ⟨0, hd⟩ = b0 := by simp [b]
    rw [hb0_val] at hch ⊢
    have heq_pow : (b0 ^ p) ^ (p ^ (d - 1)) =
        (c ⟨0, hd⟩ * b (finNext hd ⟨0, hd⟩) + a ⟨0, hd⟩) ^ (p ^ (d - 1)) := by
      rw [← pow_mul, ← _root_.pow_succ', Nat.sub_add_cancel hd, hb0_eq, hch]
    -- `OFlat` is a domain of characteristic `p`, so `x^(p^m) = y^(p^m) → x = y`.
    have hpow_inj : ∀ (m : ℕ) (x y : OFlat (p := p)), x ^ (p ^ m) = y ^ (p ^ m) → x = y := by
      intro m
      induction m with
      | zero => intro x y h; simpa using h
      | succ m ihm =>
        intro x y h
        rw [pow_succ, pow_mul, pow_mul] at h
        exact ihm x y (frobenius_inj (OFlat (p := p)) p h)
    exact hpow_inj (d - 1) _ _ heq_pow
  refine ⟨b, fun j => ?_⟩
  by_cases hj : j.val = 0
  · have hj0 : j = ⟨0, hd⟩ := Fin.ext hj
    subst hj0
    linear_combination hb0_check
  · linear_combination hb_pos j hj

/-- **Cyclic Fundamental Exact Sequence Modulo `p` on `A_cris`:**
For any `d ≥ 1`, any weights `r : Fin d → ℕ` with `r j < p - 1`, any `v : Fin d → Acris`
with right-inverses mod `p` (in particular units `1` and `ofWitt (teichmuller u)`), and any
`y : Fin d → Acris`, there exist `x : ∀ j, Acris.pdFil (r j)` and `w : Fin d → Acris` such that
`Acris.divFrob (r j) _ (x j) - v j * (x (finNext hd j)).1 = y j + p * w j` for all `j : Fin d`. -/
lemma Acris.exists_cyclic_divFrob_mod_p (d : ℕ) (hd : 0 < d)
    (r : Fin d → ℕ) (hr : ∀ j : Fin d, r j < p - 1)
    (v vinv : Fin d → Acris (p := p))
    (hv : ∀ j : Fin d, ∃ q : Acris (p := p), v j * vinv j = 1 + (p : Acris (p := p)) * q)
    (y : Fin d → Acris (p := p)) :
    ∃ (x : ∀ j : Fin d, Acris.pdFil (p := p) (r j)) (w : Fin d → Acris (p := p)),
      ∀ j : Fin d,
        Acris.divFrob (r j) (Nat.le_of_lt (hr j)) (x j) - v j * (x (finNext hd j)).1 =
          y j + (p : Acris (p := p)) * w j := by
  haveI : Fact p.Prime := ⟨hp.out⟩
  let γ : Fin d → Acris (p := p) := fun j =>
    Acris.pd (r j) (Acris.ofAinf (xi (p := p))) Acris.ofAinf_xi_mem_pdIdeal
  have hγ : ∀ j : Fin d, γ j ∈ Acris.pdFil (p := p) (r j) := fun j => Acris.pd_xi_mem_pdFil (r j)
  let u : Fin d → Acris (p := p) := fun j =>
    Acris.divFrob (r j) (Nat.le_of_lt (hr j)) ⟨γ j, hγ j⟩
  have hu_unit : ∀ j : Fin d, IsUnit (u j) := fun j =>
    Acris.isUnit_divFrob_pd_xi (r j) (Nat.le_of_lt (hr j))
  let uinv : Fin d → Acris (p := p) := fun j => (hu_unit j).exists_right_inv.choose
  have huinv : ∀ j : Fin d, u j * uinv j = 1 := fun j => (hu_unit j).exists_right_inv.choose_spec
  -- Decompose `y j`, `uinv j * ofAinf (yflat j)`, and `uinv j * v j * γ (next j)` in `A_inf + pdFil p`.
  let dec0 := fun j => Acris.exists_ofAinf_add_mem_pdFil (y j)
  let yA : Fin d → Ainf (p := p) := fun j => (dec0 j).choose
  let z0 : Fin d → Acris (p := p) := fun j => (dec0 j).choose_spec.choose
  have hz0 : ∀ j, z0 j ∈ Acris.pdFil (p := p) p := fun j => (dec0 j).choose_spec.choose_spec.1
  have hy0 : ∀ j, y j = Acris.ofAinf (yA j) + z0 j := fun j => (dec0 j).choose_spec.choose_spec.2
  let dec1 := fun j => Acris.exists_ofAinf_add_mem_pdFil (uinv j * Acris.ofAinf (yA j))
  let aA : Fin d → Ainf (p := p) := fun j => (dec1 j).choose
  let z1 : Fin d → Acris (p := p) := fun j => (dec1 j).choose_spec.choose
  have hz1 : ∀ j, z1 j ∈ Acris.pdFil (p := p) p := fun j => (dec1 j).choose_spec.choose_spec.1
  have ha1 : ∀ j, uinv j * Acris.ofAinf (yA j) = Acris.ofAinf (aA j) + z1 j :=
    fun j => (dec1 j).choose_spec.choose_spec.2
  let dec2 := fun j => Acris.exists_ofAinf_add_mem_pdFil (uinv j * (v j * γ (finNext hd j)))
  let cA : Fin d → Ainf (p := p) := fun j => (dec2 j).choose
  let z2 : Fin d → Acris (p := p) := fun j => (dec2 j).choose_spec.choose
  have hz2 : ∀ j, z2 j ∈ Acris.pdFil (p := p) p := fun j => (dec2 j).choose_spec.choose_spec.1
  have hc2 : ∀ j, uinv j * (v j * γ (finNext hd j)) = Acris.ofAinf (cA j) + z2 j :=
    fun j => (dec2 j).choose_spec.choose_spec.2
  -- Solve `(bFlat j)^p - (cA j).coeff 0 * bFlat (next j) = (aA j).coeff 0` in `OFlat`.
  obtain ⟨bFlat, hbFlat⟩ := OFlat.exists_cyclic_artin_schreier (p := p) d hd
    (fun j => (cA j).coeff 0) (fun j => (aA j).coeff 0)
  let bA : Fin d → Ainf (p := p) := fun j => WittVector.teichmuller p (bFlat j)
  -- For each `j`, `frobEnd (bA j) - cA j * bA (next j) - aA j` has constant coeff `0`, hence is `p * qA j`.
  have hdivp_Ainf : ∀ j : Fin d, ∃ qA : Ainf (p := p),
      frobEnd (bA j) - cA j * bA (finNext hd j) = aA j + (p : Ainf (p := p)) * qA := by
    intro j
    set diff : Ainf (p := p) := frobEnd (bA j) - cA j * bA (finNext hd j) - aA j
    have hcc0 : diff.coeff 0 = 0 := by
      have h1 : (frobEnd (bA j)).coeff 0 = (bFlat j) ^ p := by
        rw [frobEnd_eq_frobenius, WittVector.coeff_frobenius_charP, WittVector.teichmuller_coeff_zero]
      have h2 : (cA j * bA (finNext hd j)).coeff 0 = (cA j).coeff 0 * bFlat (finNext hd j) := by
        rw [WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
      change (WittVector.constantCoeff (p := p) diff) = 0
      simp only [diff, map_sub]
      change (frobEnd (bA j)).coeff 0 - (cA j * bA (finNext hd j)).coeff 0 - (aA j).coeff 0 = 0
      rw [h1, h2, hbFlat j, sub_self]
    let w' : Ainf (p := p) := WittVector.mk p (fun m => diff.coeff (m + 1))
    have hwV : WittVector.verschiebung w' = diff := by
      ext m
      cases m with
      | zero => rw [WittVector.verschiebung_coeff_zero]; exact hcc0.symm
      | succ m => rw [WittVector.verschiebung_coeff_succ, WittVector.coeff_mk]
    have hperf_OFlat : Function.Surjective (frobenius (OFlat (p := p)) p) := by
      intro z
      haveI : IsAbsIntegrallyClosed (OFlat (p := p)) := OFlat.isAbsIntegrallyClosed
      let Q : Polynomial (OFlat (p := p)) := Polynomial.X ^ p - Polynomial.C z
      have hQm : Q.Monic :=
        (Polynomial.monic_X_pow p).sub_of_left
          (lt_of_le_of_lt Polynomial.degree_C_le (by simp; exact_mod_cast hp.out.pos))
      have hQnd : Q.natDegree = p := by
        refine Polynomial.natDegree_eq_of_degree_eq_some ?_
        rw [Polynomial.degree_sub_eq_left_of_degree_lt]
        · simp
        · exact lt_of_le_of_lt Polynomial.degree_C_le (by simp; exact_mod_cast hp.out.pos)
      have hQd : 0 < Q.natDegree := by rw [hQnd]; exact hp.out.pos
      obtain ⟨r₀, hr₀⟩ := IsAbsIntegrallyClosed.exists_root Q hQm hQd
      exact ⟨r₀, sub_eq_zero.mp (by simpa [Q, Polynomial.IsRoot.def, frobenius_def] using hr₀)⟩
    obtain ⟨qA, hqA⟩ := WittVector.frobenius_surjective_of_perfect p hperf_OFlat w'
    refine ⟨qA, ?_⟩
    have hdiff_eq : diff = (p : Ainf (p := p)) * qA := by
      rw [← hwV, ← hqA, WittVector.verschiebung_frobenius, mul_comm]
    linear_combination hdiff_eq
  -- Set `z (next j) = - vinv j * (z0 j + u j * (z1 j + z2 j * ofAinf (bA (next j)))) ∈ pdFil p`.
  let zTerm : Fin d → Acris (p := p) := fun j =>
    -(vinv (finPrev hd j) * (z0 (finPrev hd j) +
      u (finPrev hd j) * (z1 (finPrev hd j) + z2 (finPrev hd j) * Acris.ofAinf (bA j))))
  have hzTerm_p : ∀ j : Fin d, zTerm j ∈ Acris.pdFil (p := p) p := fun j =>
    Submodule.neg_mem _ (Ideal.mul_mem_left _ _ (Submodule.add_mem _ (hz0 _)
      (Ideal.mul_mem_left _ _ (Submodule.add_mem _ (hz1 _) (Ideal.mul_mem_right _ _ (hz2 _))))))
  have hzTerm_r : ∀ j : Fin d, zTerm j ∈ Acris.pdFil (p := p) (r j) := fun j =>
    Acris.pdFil_antitone (by have := hr j; omega) (hzTerm_p j)
  let x : ∀ j : Fin d, Acris.pdFil (p := p) (r j) := fun j =>
    ⟨γ j * Acris.ofAinf (bA j) + zTerm j,
      Submodule.add_mem _ (Ideal.mul_mem_right _ _ (hγ j)) (hzTerm_r j)⟩
  -- For each `j`, compute `divFrob (r j) (x j) - v j * (x (next j)).1` modulo `p`.
  have hstep : ∀ j : Fin d, ∃ w : Acris (p := p),
      Acris.divFrob (r j) (Nat.le_of_lt (hr j)) (x j) - v j * (x (finNext hd j)).1 =
        y j + (p : Acris (p := p)) * w := by
    intro j
    obtain ⟨w1, hw1⟩ := Acris.p_dvd_divFrob_of_mem_pdFil_p (hr j) (hzTerm_p j)
    obtain ⟨qA, hqA⟩ := hdivp_Ainf j
    obtain ⟨qv, hqv⟩ := hv j
    let x1 : Acris.pdFil (p := p) (r j) := ⟨γ j * Acris.ofAinf (bA j), Ideal.mul_mem_right _ _ (hγ j)⟩
    let xz : Acris.pdFil (p := p) (r j) := ⟨zTerm j, hzTerm_r j⟩
    have hx_split : x j = x1 + xz := Subtype.ext rfl
    have hdiv_x1 : Acris.divFrob (r j) (Nat.le_of_lt (hr j)) x1 = u j * Acris.ofAinf (frobEnd (bA j)) := by
      rw [Acris.divFrob_mul_right (r j) (Nat.le_of_lt (hr j)) ⟨γ j, hγ j⟩ (Acris.ofAinf (bA j))]
      congr 1
      exact Acris.act_ofAinf (Multiplicative.ofAdd 1, 1) (bA j)
    have hofAinf_y : Acris.ofAinf (yA j) = u j * Acris.ofAinf (aA j) + u j * z1 j := by
      calc Acris.ofAinf (yA j)
          = (u j * uinv j) * Acris.ofAinf (yA j) := by rw [huinv j, one_mul]
        _ = u j * (uinv j * Acris.ofAinf (yA j)) := by ring
        _ = u j * (Acris.ofAinf (aA j) + z1 j) := by rw [ha1 j]
        _ = u j * Acris.ofAinf (aA j) + u j * z1 j := by ring
    have hvγ_eq : v j * γ (finNext hd j) = u j * Acris.ofAinf (cA j) + u j * z2 j := by
      calc v j * γ (finNext hd j)
          = (u j * uinv j) * (v j * γ (finNext hd j)) := by rw [huinv j, one_mul]
        _ = u j * (uinv j * (v j * γ (finNext hd j))) := by ring
        _ = u j * (Acris.ofAinf (cA j) + z2 j) := by rw [hc2 j]
        _ = u j * Acris.ofAinf (cA j) + u j * z2 j := by ring
    have hfb : Acris.ofAinf (frobEnd (bA j)) - Acris.ofAinf (cA j) * Acris.ofAinf (bA (finNext hd j)) =
        Acris.ofAinf (aA j) + (p : Acris (p := p)) * Acris.ofAinf qA := by
      have h := congrArg (Acris.ofAinf (p := p)) hqA
      simpa only [map_sub, map_mul, map_add, map_natCast] using h
    have hznext : zTerm (finNext hd j) =
        -(vinv j * (z0 j + u j * (z1 j + z2 j * Acris.ofAinf (bA (finNext hd j))))) := by
      simp only [zTerm, finPrev_finNext]
    set S := z0 j + u j * (z1 j + z2 j * Acris.ofAinf (bA (finNext hd j)))
    refine ⟨w1 + u j * Acris.ofAinf qA + qv * S, ?_⟩
    rw [hx_split, map_add, hdiv_x1, hw1]
    change u j * Acris.ofAinf (frobEnd (bA j)) + (p : Acris (p := p)) * w1 -
        v j * (γ (finNext hd j) * Acris.ofAinf (bA (finNext hd j)) + zTerm (finNext hd j)) =
      y j + (p : Acris (p := p)) * (w1 + u j * Acris.ofAinf qA + qv * S)
    rw [hznext]
    linear_combination -hy0 j - hofAinf_y + u j * hfb - hvγ_eq * Acris.ofAinf (bA (finNext hd j)) +
      hqv * S
  exact ⟨x, fun j => (hstep j).choose, fun j => (hstep j).choose_spec⟩

/-- **Cyclic Fundamental Exact Sequence Modulo `p^n` on `A_cris`:**
Hensel lifting of `Acris.exists_cyclic_divFrob_mod_p` to arbitrary `n : ℕ`. -/
lemma Acris.exists_cyclic_divFrob_mod_p_pow (d : ℕ) (hd : 0 < d)
    (r : Fin d → ℕ) (hr : ∀ j : Fin d, r j < p - 1)
    (v vinv : Fin d → Acris (p := p))
    (hv : ∀ j : Fin d, ∃ q : Acris (p := p), v j * vinv j = 1 + (p : Acris (p := p)) * q)
    (n : ℕ) (y : Fin d → Acris (p := p)) :
    ∃ (x : ∀ j : Fin d, Acris.pdFil (p := p) (r j)) (w : Fin d → Acris (p := p)),
      ∀ j : Fin d,
        Acris.divFrob (r j) (Nat.le_of_lt (hr j)) (x j) - v j * (x (finNext hd j)).1 =
          y j + (p : Acris (p := p)) ^ n * w j := by
  induction n with
  | zero =>
    refine ⟨fun _ => 0, fun j => -y j, fun j => ?_⟩
    simp
  | succ n ih =>
    obtain ⟨x, w, hx⟩ := ih
    obtain ⟨dx, w', hdx⟩ := Acris.exists_cyclic_divFrob_mod_p d hd r hr v vinv hv (fun j => -w j)
    refine ⟨fun j => x j + ((p : ℤ_[p]) ^ n) • dx j, w', fun j => ?_⟩
    have hsmul_val : ∀ k : Fin d, (((p : ℤ_[p]) ^ n) • dx k).1 = (p : Acris (p := p)) ^ n * (dx k).1 :=
      fun k => by
        change ((p : ℤ_[p]) ^ n) • (dx k).1 = _
        rw [Algebra.smul_def, map_pow, map_natCast]
    have hsmul_frob : Acris.divFrob (r j) (Nat.le_of_lt (hr j)) (((p : ℤ_[p]) ^ n) • dx j) =
        (p : Acris (p := p)) ^ n * Acris.divFrob (r j) (Nat.le_of_lt (hr j)) (dx j) := by
      rw [map_smul, Algebra.smul_def, map_pow, map_natCast]
    change Acris.divFrob (r j) (Nat.le_of_lt (hr j)) (x j + ((p : ℤ_[p]) ^ n) • dx j) -
        v j * ((x (finNext hd j)).1 + (((p : ℤ_[p]) ^ n) • dx (finNext hd j)).1) =
      y j + (p : Acris (p := p)) ^ (n + 1) * w' j
    rw [map_add, hsmul_frob, hsmul_val (finNext hd j), pow_succ]
    linear_combination hx j + (p : Acris (p := p)) ^ n * hdx j

/-- **Cyclic Fundamental Exact Sequence Surjectivity on `A_cris / p^n`:**
For any `n : ℕ`, `d ≥ 1`, `r : Fin d → ℕ` with `r j < p - 1`, and any unit `v : Fin d → (AcrisMod n)ˣ`
(in particular `v j = 1` for `j < d - 1` and `v (d - 1) = ofWittMod ι n u`), the cyclic operator
`(x_j) ↦ (Φ^{r_j}(x_j) - v_j * x_{j+1})` from `Π_j Fil^{r_j}(A_cris / p^n)` to `(A_cris / p^n)^d`
is surjective. -/
theorem AcrisMod.cyclic_divFrob_surjective (n d : ℕ) (hd : 0 < d)
    (r : Fin d → ℕ) (hr : ∀ j : Fin d, r j < p - 1)
    (v : Fin d → (AcrisMod (p := p) n)ˣ)
    (y : Fin d → AcrisMod (p := p) n) :
    ∃ x : ∀ j : Fin d, (AcrisMod.fil (p := p) n (r j)).restrictScalars ℤ_[p],
      ∀ j : Fin d,
        AcrisMod.divFrob n (r j) (Nat.le_of_lt (hr j)) (x j) - (v j).val * (x (finNext hd j)).1 = y j := by
  by_cases hn : n = 0
  · subst hn
    have hsub : Subsingleton (AcrisMod (p := p) 0) := ⟨fun a b => by
      obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {(p : Acris (p := p)) ^ 0}) a
      obtain ⟨b', rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {(p : Acris (p := p)) ^ 0}) b
      exact Ideal.Quotient.eq.mpr (by rw [pow_zero]; exact Ideal.mem_span_singleton.mpr (one_dvd _))⟩
    exact ⟨fun _ => 0, fun j => hsub.elim _ _⟩
  · -- Lift `v j`, `(v j).inv`, and `y j` to `Acris`.
    let vLift : Fin d → Acris (p := p) := fun j =>
      (Ideal.Quotient.mk_surjective (I := Ideal.span {(p : Acris (p := p)) ^ n}) (v j).val).choose
    have hvLift : ∀ j, AcrisMod.mk (p := p) n (vLift j) = (v j).val := fun j =>
      (Ideal.Quotient.mk_surjective (I := Ideal.span {(p : Acris (p := p)) ^ n}) (v j).val).choose_spec
    let vinvLift : Fin d → Acris (p := p) := fun j =>
      (Ideal.Quotient.mk_surjective (I := Ideal.span {(p : Acris (p := p)) ^ n}) (v j).inv).choose
    have hvinvLift : ∀ j, AcrisMod.mk (p := p) n (vinvLift j) = (v j).inv := fun j =>
      (Ideal.Quotient.mk_surjective (I := Ideal.span {(p : Acris (p := p)) ^ n}) (v j).inv).choose_spec
    have hv_mod_p : ∀ j : Fin d, ∃ q : Acris (p := p), vLift j * vinvLift j = 1 + (p : Acris (p := p)) * q := by
      intro j
      have hmk : AcrisMod.mk (p := p) n (vLift j * vinvLift j - 1) = 0 := by
        rw [map_sub, map_mul, map_one, hvLift j, hvinvLift j, (v j).val_inv, sub_self]
      rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hmk) with ⟨c, hc⟩
      have hpow : (p : Acris (p := p)) ^ n = (p : Acris (p := p)) * (p : Acris (p := p)) ^ (n - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), _root_.pow_succ']
      refine ⟨(p : Acris (p := p)) ^ (n - 1) * c, ?_⟩
      linear_combination hc + hpow * c
    let yLift : Fin d → Acris (p := p) := fun j =>
      (Ideal.Quotient.mk_surjective (I := Ideal.span {(p : Acris (p := p)) ^ n}) (y j)).choose
    have hyLift : ∀ j, AcrisMod.mk (p := p) n (yLift j) = y j := fun j =>
      (Ideal.Quotient.mk_surjective (I := Ideal.span {(p : Acris (p := p)) ^ n}) (y j)).choose_spec
    obtain ⟨x₀, w, hxw⟩ := Acris.exists_cyclic_divFrob_mod_p_pow d hd r hr vLift vinvLift hv_mod_p n yLift
    refine ⟨fun j => ⟨AcrisMod.mk n (x₀ j).1, Ideal.mem_map_of_mem _ (x₀ j).2⟩, fun j => ?_⟩
    rw [AcrisMod.divFrob_mk, ← hvLift j, ← hyLift j]
    have hsub : AcrisMod.mk (p := p) n (Acris.divFrob (r j) (Nat.le_of_lt (hr j)) (x₀ j)) -
        AcrisMod.mk (p := p) n (vLift j) * AcrisMod.mk (p := p) n (x₀ (finNext hd j)).1 =
        AcrisMod.mk (p := p) n
          (Acris.divFrob (r j) (Nat.le_of_lt (hr j)) (x₀ j) - vLift j * (x₀ (finNext hd j)).1) := by
      rw [← map_mul, ← map_sub]
    have hp0 : AcrisMod.mk (p := p) n ((p : Acris (p := p)) ^ n) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    change AcrisMod.mk n (Acris.divFrob (r j) (Nat.le_of_lt (hr j)) (x₀ j)) -
        AcrisMod.mk n (vLift j) * AcrisMod.mk n (x₀ (finNext hd j)).1 =
      AcrisMod.mk n (yLift j)
    rw [hsub, hxw j, map_add, map_mul, hp0, zero_mul, add_zero]

/-- Unit-twisted fundamental exact sequence surjectivity for any `FLPeriodTarget`. -/
def FLPeriodTarget.FundExactSurjUnit {R : Type*} [CommRing R] {σ : R →+* R} {q : ℕ}
    {G : Type*} [Group G] (P : FLPeriodTarget R σ q G) : Prop :=
  ∀ (r : ℕ) (hr : r < q - 1) (u : Rˣ) (y : P.Carrier),
    ∃ x : P.fil r, P.divFrob r (Nat.le_of_lt hr) x - u.val • x.1 = y

/-- **`FundExactSurjUnit` for `AcrisModUnramTarget`:**
For every char-`p` ring `k`, every embedding `ι : k →+* OFlat`, every `n : ℕ`, every `r < p - 1`,
and every unit `u : (WittMod p k n)ˣ`, `φ_r - u • id` is surjective on `A_cris / p^n`. -/
theorem AcrisModUnramTarget.fundExactSurjUnit {k : Type*} [CommRing k] [CharP k p]
    (ι : k →+* OFlat (p := p)) (n : ℕ)
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p)
    (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x) :
    (AcrisModUnramTarget (p := p) ι n ψ hfix).FundExactSurjUnit := by
  intro r hr u y
  let v : Fin 1 → (AcrisMod (p := p) n)ˣ := fun _ => Units.map (AcrisMod.ofWittMod (p := p) ι n).toMonoidHom u
  obtain ⟨x, hx⟩ := AcrisMod.cyclic_divFrob_surjective (p := p) n 1 (by omega)
    (fun _ => r) (fun _ => hr) v (fun _ => y)
  refine ⟨⟨(x 0).1, (x 0).2⟩, ?_⟩
  have h0 := hx 0
  have hnext : finNext (by omega : 0 < 1) 0 = 0 := by ext; simp [finNext]
  rw [hnext] at h0
  exact h0

end CyclicFundExactSeq

/-! ### Section 3c: Exactness on `rankOneUnit` & `cyclicSimple`, Length Equality, & Faithfulness -/

section ExactnessLengthFaithfulness

variable {p : ℕ} [hp : ThePrime p]

/-- Exactness of `TcrisHom (-, P)` on any strict short exact sequence with `FLModule.rankOneUnit`
quotient whenever `P.FundExactSurjUnit` holds. -/
theorem TcrisHom.map_surjective_of_rankOneUnit {R : Type*} [CommRing R] {σ : R →+* R} {q : ℕ}
    {G : Type*} [Group G] {A E : FLModule R σ q} {r : ℕ} (hr : r < q - 1) (u : Rˣ)
    (P : FLPeriodTarget R σ q G) (hP : P.FundExactSurjUnit)
    (S : FLModule.StrictShortExact A E (FLModule.rankOneUnit R σ q r hr u)) :
    Function.Surjective (TcrisHom.map P S.ι) := by
  intro f
  -- Lift `1 ∈ (rankOneUnit).fil r` to `e₀ ∈ E.fil r` with `S.π e₀ = 1`.
  have h1_mem : (1 : R) ∈ (FLModule.rankOneUnit R σ q r hr u).fil r := by simp [FLModule.rankOneUnit]
  rw [← S.strict_π r] at h1_mem
  rcases h1_mem with ⟨e₀, he₀_fil, he₀_π⟩
  -- `E.divFrob r e₀ - u • e₀ ∈ ker S.π = range S.ι`.
  have hker : E.divFrob r ⟨e₀, he₀_fil⟩ - u.val • e₀ ∈ LinearMap.range S.ι.toLinearMap := by
    rw [S.exact, LinearMap.mem_ker, map_sub, map_smul, he₀_π, S.π.comm_divFrob r ⟨e₀, he₀_fil⟩]
    have hsub : (⟨S.π.toLinearMap e₀, S.π.map_fil r ⟨e₀, he₀_fil, rfl⟩⟩ :
        (FLModule.rankOneUnit R σ q r hr u).fil r) = ⟨1, by simp [FLModule.rankOneUnit]⟩ :=
      Subtype.ext he₀_π
    rw [hsub]
    simp [FLModule.rankOneUnit]
  rcases hker with ⟨a₀, ha₀⟩
  -- Solve `P.divFrob r x₀ - u • x₀ = f a₀` using `hP`.
  obtain ⟨x₀, hx₀⟩ := hP r hr u (f.toLinearMap a₀)
  -- For any `e ∈ E`, `e - (S.π e) • e₀ ∈ ker S.π = range S.ι`, giving a unique `a(e) ∈ A`.
  have hex_a : ∀ e : E.Carrier, ∃ a : A.Carrier, S.ι.toLinearMap a = e - S.π.toLinearMap e • e₀ := by
    intro e
    have hm : e - S.π.toLinearMap e • e₀ ∈ LinearMap.range S.ι.toLinearMap := by
      rw [S.exact, LinearMap.mem_ker, map_sub, map_smul, he₀_π, smul_eq_mul, mul_one, sub_self]
    exact hm
  let aOf : E.Carrier → A.Carrier := fun e => (hex_a e).choose
  have haOf : ∀ e : E.Carrier, S.ι.toLinearMap (aOf e) = e - S.π.toLinearMap e • e₀ :=
    fun e => (hex_a e).choose_spec
  have haOf_ι : ∀ a : A.Carrier, aOf (S.ι.toLinearMap a) = a := fun a => by
    apply S.inj
    have hπ0 : S.π.toLinearMap (S.ι.toLinearMap a) = 0 :=
      LinearMap.mem_ker.mp (S.exact ▸ ⟨a, rfl⟩)
    rw [haOf, hπ0, zero_smul, sub_zero]
  have haOf_e0 : aOf e₀ = 0 := by
    apply S.inj
    rw [haOf, he₀_π, one_smul, sub_self, map_zero]
  let gLin : E.Carrier →ₗ[R] P.Carrier :=
    { toFun := fun e => f.toLinearMap (aOf e) + S.π.toLinearMap e • x₀.1
      map_add' := fun e₁ e₂ => by
        have hadd : aOf (e₁ + e₂) = aOf e₁ + aOf e₂ := by
          apply S.inj
          rw [map_add, haOf, haOf, haOf, map_add, add_smul]
          abel
        rw [hadd, map_add, map_add, add_smul]; abel
      map_smul' := fun c e => by
        have hsm : aOf (c • e) = c • aOf e := by
          apply S.inj
          rw [map_smul, haOf, haOf, map_smul, smul_sub, smul_smul]; rfl
        simp only [RingHom.id_apply]
        rw [hsm, map_smul, map_smul, smul_add, smul_smul]; rfl }
  have hg_fil : ∀ (j : ℕ), j ≤ q - 1 → Submodule.map gLin (E.fil j) ≤ P.fil j := by
    intro j hj
    rintro _ ⟨e, he, rfl⟩
    change f.toLinearMap (aOf e) + S.π.toLinearMap e • x₀.1 ∈ P.fil j
    by_cases hjr : j ≤ r
    · have ha_mem : aOf e ∈ A.fil j := by
        have hsub : S.ι.toLinearMap (aOf e) ∈ E.fil j ⊓ LinearMap.range S.ι.toLinearMap := by
          refine ⟨?_, aOf e, rfl⟩
          rw [haOf]
          exact Submodule.sub_mem _ he (Submodule.smul_mem _ _ (E.fil_antitone hjr he₀_fil))
        rw [← S.strict_ι j] at hsub
        rcases hsub with ⟨a', ha', ha'eq⟩
        rwa [← S.inj ha'eq]
      exact Submodule.add_mem _ (f.map_fil j hj ⟨aOf e, ha_mem, rfl⟩)
        (Submodule.smul_mem _ _ (P.fil_antitone hjr x₀.2))
    · have hπ0 : S.π.toLinearMap e = 0 := by
        have hmem := S.π.map_fil j ⟨e, he, rfl⟩
        have hbot : S.π.toLinearMap e ∈ (⊥ : Submodule R R) := by
          simpa [FLModule.rankOneUnit, hjr] using hmem
        exact (Submodule.mem_bot R).mp hbot
      have ha_mem : aOf e ∈ A.fil j := by
        have hsub : S.ι.toLinearMap (aOf e) ∈ E.fil j ⊓ LinearMap.range S.ι.toLinearMap := by
          refine ⟨?_, aOf e, rfl⟩
          rw [haOf, hπ0, zero_smul, sub_zero]; exact he
        rw [← S.strict_ι j] at hsub
        rcases hsub with ⟨a', ha', ha'eq⟩
        rwa [← S.inj ha'eq]
      rw [hπ0, zero_smul, add_zero]
      exact f.map_fil j hj ⟨aOf e, ha_mem, rfl⟩
  let g : TcrisHom E P :=
    { toLinearMap := gLin
      map_fil := hg_fil
      comm_divFrob := fun j hj e => by
        by_cases hjr : j ≤ r
        · have ha_mem : aOf e.1 ∈ A.fil j := by
            have hsub : S.ι.toLinearMap (aOf e.1) ∈ E.fil j ⊓ LinearMap.range S.ι.toLinearMap := by
              refine ⟨?_, aOf e.1, rfl⟩
              rw [haOf]
              exact Submodule.sub_mem _ e.2 (Submodule.smul_mem _ _ (E.fil_antitone hjr he₀_fil))
            rw [← S.strict_ι j] at hsub
            rcases hsub with ⟨a', ha', ha'eq⟩
            rwa [← S.inj ha'eq]
          have he_split : e = ⟨S.ι.toLinearMap (aOf e.1), S.ι.map_fil j ⟨aOf e.1, ha_mem, rfl⟩⟩ +
              S.π.toLinearMap e.1 • ⟨e₀, E.fil_antitone hjr he₀_fil⟩ := by
            apply Subtype.ext; change e.1 = S.ι.toLinearMap (aOf e.1) + S.π.toLinearMap e.1 • e₀
            rw [haOf]; abel
          have hiterE : ∀ (k : ℕ) (hk : j + k ≤ r),
              E.divFrob j ⟨e₀, E.fil_antitone hjr he₀_fil⟩ =
                q ^ k • E.divFrob (j + k) ⟨e₀, E.fil_antitone hk he₀_fil⟩ := by
            intro k; induction k with
            | zero => intro _; simp
            | succ k ih =>
              intro hk
              rw [ih (by omega), E.divFrob_succ (j + k) ⟨e₀, E.fil_antitone hk he₀_fil⟩,
                ← mul_smul, ← pow_succ]; rfl
          have hiterP : ∀ (k : ℕ) (hk : j + k ≤ r),
              P.divFrob j hj ⟨x₀.1, P.fil_antitone hjr x₀.2⟩ =
                q ^ k • P.divFrob (j + k) (by omega) ⟨x₀.1, P.fil_antitone hk x₀.2⟩ := by
            intro k; induction k with
            | zero => intro _; simp
            | succ k ih =>
              intro hk
              rw [ih (by omega), P.divFrob_succ (j + k) (by omega) ⟨x₀.1, P.fil_antitone hk x₀.2⟩,
                ← mul_smul, ← pow_succ]; rfl
          have hE_e0 : E.divFrob j ⟨e₀, E.fil_antitone hjr he₀_fil⟩ =
              q ^ (r - j) • E.divFrob r ⟨e₀, he₀_fil⟩ := by
            have h1 := hiterE (r - j) (by omega)
            have hcast : ∀ (m : ℕ) (hmr : m ≤ r), m = r →
                E.divFrob m ⟨e₀, E.fil_antitone hmr he₀_fil⟩ = E.divFrob r ⟨e₀, he₀_fil⟩ := by
              intro m _ heq; subst heq; rfl
            rwa [hcast (j + (r - j)) (by omega) (by omega)] at h1
          have hP_x0 : P.divFrob j hj ⟨x₀.1, P.fil_antitone hjr x₀.2⟩ =
              q ^ (r - j) • P.divFrob r (Nat.le_of_lt hr) x₀ := by
            have h1 := hiterP (r - j) (by omega)
            have hcast : ∀ (m : ℕ) (hm : m ≤ q - 1) (hmr : m ≤ r), m = r →
                P.divFrob m hm ⟨x₀.1, P.fil_antitone hmr x₀.2⟩ = P.divFrob r (Nat.le_of_lt hr) x₀ := by
              intro m _ _ heq; subst heq; rfl
            rwa [hcast (j + (r - j)) (by omega) (by omega) (by omega)] at h1
          have hg_e0 : gLin (E.divFrob r ⟨e₀, he₀_fil⟩) = P.divFrob r (Nat.le_of_lt hr) x₀ := by
            have heq : E.divFrob r ⟨e₀, he₀_fil⟩ = S.ι.toLinearMap a₀ + u.val • e₀ := by
              rw [ha₀]; abel
            rw [heq, map_add, map_smul]
            change (f.toLinearMap (aOf (S.ι.toLinearMap a₀)) + S.π.toLinearMap (S.ι.toLinearMap a₀) • x₀.1) +
                u.val • (f.toLinearMap (aOf e₀) + S.π.toLinearMap e₀ • x₀.1) = _
            have hπa0 : S.π.toLinearMap (S.ι.toLinearMap a₀) = 0 :=
              LinearMap.mem_ker.mp (S.exact ▸ ⟨a₀, rfl⟩)
            rw [haOf_ι, hπa0, zero_smul, add_zero, haOf_e0, map_zero, zero_add, he₀_π, one_smul]
            exact eq_add_of_sub_eq hx₀ |>.symm
          have hLHS : gLin (E.divFrob j e) =
              f.toLinearMap (A.divFrob j ⟨aOf e.1, ha_mem⟩) +
                σ (S.π.toLinearMap e.1) • P.divFrob j hj ⟨x₀.1, P.fil_antitone hjr x₀.2⟩ := by
            conv_lhs => rw [he_split, map_add, map_smulₛₗ, ← S.ι.comm_divFrob j ⟨aOf e.1, ha_mem⟩,
              hE_e0, map_add, map_smul, map_nsmul, hg_e0]
            have hg_ι : ∀ a : A.Carrier, gLin (S.ι.toLinearMap a) = f.toLinearMap a := fun a => by
              change f.toLinearMap (aOf (S.ι.toLinearMap a)) + S.π.toLinearMap (S.ι.toLinearMap a) • x₀.1 = _
              have hπ0 : S.π.toLinearMap (S.ι.toLinearMap a) = 0 :=
                LinearMap.mem_ker.mp (S.exact ▸ ⟨a, rfl⟩)
              rw [haOf_ι, hπ0, zero_smul, add_zero]
            rw [hg_ι, hP_x0]
          have hRHS_sub : (⟨gLin e.1, hg_fil j hj ⟨e.1, e.2, rfl⟩⟩ : P.fil j) =
              ⟨f.toLinearMap (aOf e.1), f.map_fil j hj ⟨aOf e.1, ha_mem, rfl⟩⟩ +
                S.π.toLinearMap e.1 • ⟨x₀.1, P.fil_antitone hjr x₀.2⟩ :=
            Subtype.ext rfl
          rw [hLHS, hRHS_sub, map_add, map_smulₛₗ, f.comm_divFrob j hj ⟨aOf e.1, ha_mem⟩]
        · have hπ0 : S.π.toLinearMap e.1 = 0 := by
            have hmem := S.π.map_fil j ⟨e.1, e.2, rfl⟩
            have hbot : S.π.toLinearMap e.1 ∈ (⊥ : Submodule R R) := by
              simpa [FLModule.rankOneUnit, hjr] using hmem
            exact (Submodule.mem_bot R).mp hbot
          have ha_mem : aOf e.1 ∈ A.fil j := by
            have hsub : S.ι.toLinearMap (aOf e.1) ∈ E.fil j ⊓ LinearMap.range S.ι.toLinearMap := by
              refine ⟨?_, aOf e.1, rfl⟩
              rw [haOf, hπ0, zero_smul, sub_zero]; exact e.2
            rw [← S.strict_ι j] at hsub
            rcases hsub with ⟨a', ha', ha'eq⟩
            rwa [← S.inj ha'eq]
          have he_eq : e = ⟨S.ι.toLinearMap (aOf e.1), S.ι.map_fil j ⟨aOf e.1, ha_mem, rfl⟩⟩ := by
            apply Subtype.ext; change e.1 = S.ι.toLinearMap (aOf e.1)
            rw [haOf, hπ0, zero_smul, sub_zero]
          have hg_ι : ∀ a : A.Carrier, gLin (S.ι.toLinearMap a) = f.toLinearMap a := fun a => by
            change f.toLinearMap (aOf (S.ι.toLinearMap a)) + S.π.toLinearMap (S.ι.toLinearMap a) • x₀.1 = _
            have hπa : S.π.toLinearMap (S.ι.toLinearMap a) = 0 :=
              LinearMap.mem_ker.mp (S.exact ▸ ⟨a, rfl⟩)
            rw [haOf_ι, hπa, zero_smul, add_zero]
          have hRHS_sub : (⟨gLin e.1, hg_fil j hj ⟨e.1, e.2, rfl⟩⟩ : P.fil j) =
              ⟨f.toLinearMap (aOf e.1), f.map_fil j hj ⟨aOf e.1, ha_mem, rfl⟩⟩ :=
            Subtype.ext (by change f.toLinearMap (aOf e.1) + S.π.toLinearMap e.1 • x₀.1 = _; rw [hπ0, zero_smul, add_zero])
          conv_lhs => rw [he_eq, ← S.ι.comm_divFrob j ⟨aOf e.1, ha_mem⟩]
          rw [hg_ι, hRHS_sub, f.comm_divFrob j hj ⟨aOf e.1, ha_mem⟩] }
  refine ⟨g, ?_⟩
  ext a
  change f.toLinearMap (aOf (S.ι.toLinearMap a)) + S.π.toLinearMap (S.ι.toLinearMap a) • x₀.1 =
    f.toLinearMap a
  have hπ0 : S.π.toLinearMap (S.ι.toLinearMap a) = 0 :=
    LinearMap.mem_ker.mp (S.exact ▸ ⟨a, rfl⟩)
  rw [haOf_ι, hπ0, zero_smul, add_zero]

/-- **Exactness on Arbitrary Cyclic Simple Quotient `FLModule.cyclicSimpleWittModOne` (Level `n = 1`):**
For any perfect char-`p` field `k`, `d ≥ 1`, any weights `r : Fin d → ℕ` (`r j < p - 1`),
any unit `u : kˣ`, and any strict short exact sequence
`0 → A → E → FLModule.cyclicSimpleWittModOne k hperf d hd r hr u → 0` over
`(WittMod p k 1, WittMod.frob p k 1, p)`,
`TcrisHom.map (AcrisModUnramTarget ι 1 ψ hfix) S.ι` is surjective. -/
theorem TcrisHom.map_surjective_of_cyclicSimple_modOne
    {k : Type*} [Field k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p))
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p) (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    {d : ℕ} (hd : 0 < d) (r : Fin d → ℕ) (hr : ∀ j : Fin d, r j < p - 1) (u : kˣ)
    {A E : FLModule (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p}
    (S : FLModule.StrictShortExact A E (FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r hr u)) :
    Function.Surjective (TcrisHom.map (AcrisModUnramTarget (p := p) ι 1 ψ hfix) S.ι) := by
  haveI : Fact p.Prime := ⟨hp.out⟩
  let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
  let B := FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r hr u
  let eq1 : WittMod p k 1 ≃+* k := WittMod.equivModOne p hperf
  intro f
  -- For each `j : Fin d`, lift `e_j = Pi.single j 1 ∈ B.fil (r j)` to `eLift j ∈ E.fil (r j)`.
  have he_mem : ∀ j : Fin d, (Pi.single j (1 : k) : Fin d → k) ∈ B.fil (r j) := fun j m hm => by
    have hmj : m ≠ j := fun h => by subst h; omega
    exact Pi.single_eq_of_ne hmj 1
  let eLift : Fin d → E.Carrier := fun j =>
    ((S.strict_π (r j)).symm ▸ he_mem j : _ ∈ Submodule.map S.π.toLinearMap (E.fil (r j))).choose
  have heLift_fil : ∀ j : Fin d, eLift j ∈ E.fil (r j) := fun j =>
    ((S.strict_π (r j)).symm ▸ he_mem j : _ ∈ Submodule.map S.π.toLinearMap (E.fil (r j))).choose_spec.1
  have heLift_π : ∀ j : Fin d, S.π.toLinearMap (eLift j) = Pi.single j (1 : k) := fun j =>
    ((S.strict_π (r j)).symm ▸ he_mem j : _ ∈ Submodule.map S.π.toLinearMap (E.fil (r j))).choose_spec.2
  -- Lift `u` to `(WittMod p k 1)ˣ` via `eq1.symm`.
  let uW : (WittMod p k 1)ˣ := Units.map eq1.symm.toMonoidHom u
  let cW : Fin d → (WittMod p k 1)ˣ := fun j =>
    if (finNext hd j).val = 0 then uW else 1
  -- For each `j`, `E.divFrob (r j) (eLift j) - cW j • eLift (next j) ∈ ker S.π = range S.ι`.
  have ha_ex : ∀ j : Fin d, ∃ a : A.Carrier,
      S.ι.toLinearMap a = E.divFrob (r j) ⟨eLift j, heLift_fil j⟩ - (cW j).val • eLift (finNext hd j) := by
    intro j
    change E.divFrob (r j) ⟨eLift j, heLift_fil j⟩ - (cW j).val • eLift (finNext hd j) ∈
      LinearMap.range S.ι.toLinearMap
    rw [S.exact, LinearMap.mem_ker, map_sub, map_smul, S.π.comm_divFrob (r j) ⟨eLift j, heLift_fil j⟩]
    have hsub : (⟨S.π.toLinearMap (eLift j), S.π.map_fil (r j) ⟨eLift j, heLift_fil j, rfl⟩⟩ : B.fil (r j)) =
        ⟨Pi.single j (1 : k), he_mem j⟩ := Subtype.ext (heLift_π j)
    rw [hsub, heLift_π (finNext hd j)]
    have hdiv : B.divFrob (r j) ⟨Pi.single j (1 : k), he_mem j⟩ =
        (if (finNext hd j).val = 0 then u.val else 1) • Pi.single (finNext hd j) (1 : k) :=
      FLModule.cyclicSimple_divFrob_single k d hd r hr u j
    rw [hdiv]
    have hcW_res : eq1 (cW j).val = if (finNext hd j).val = 0 then u.val else 1 := by
      by_cases h0 : (finNext hd j).val = 0
      · simp only [cW, uW, h0, ↓reduceIte]
        exact RingEquiv.apply_symm_apply eq1 u.val
      · simp only [cW, h0, ↓reduceIte, Units.val_one, map_one]
    change (if (finNext hd j).val = 0 then u.val else 1) • Pi.single (finNext hd j) (1 : k) -
        eq1 (cW j).val • Pi.single (finNext hd j) (1 : k) = 0
    rw [hcW_res, sub_self]
  let a₀ : Fin d → A.Carrier := fun j => (ha_ex j).choose
  have ha₀ : ∀ j : Fin d,
      S.ι.toLinearMap (a₀ j) = E.divFrob (r j) ⟨eLift j, heLift_fil j⟩ - (cW j).val • eLift (finNext hd j) :=
    fun j => (ha_ex j).choose_spec
  -- Solve the cyclic system in `A_cris / p` using `AcrisMod.cyclic_divFrob_surjective`.
  let vAcris : Fin d → (AcrisMod (p := p) 1)ˣ :=
    fun j => Units.map (AcrisMod.ofWittMod (p := p) ι 1).toMonoidHom (cW j)
  obtain ⟨xRaw, hxRaw⟩ := AcrisMod.cyclic_divFrob_surjective (p := p) 1 d hd r hr vAcris
    (fun j => f.toLinearMap (a₀ j))
  let x : ∀ j : Fin d, P.fil (r j) := fun j => ⟨(xRaw j).1, (xRaw j).2⟩
  have hx : ∀ j : Fin d, P.divFrob (r j) (Nat.le_of_lt (hr j)) (x j) - (cW j).val • (x (finNext hd j)).1 =
      f.toLinearMap (a₀ j) := fun j => hxRaw j
  -- Every `e ∈ E` decomposes uniquely as `S.ι (aOf e) + ∑ j, eq1.symm (S.π e j) • eLift j`.
  have hex_a : ∀ e : E.Carrier, ∃ a : A.Carrier,
      S.ι.toLinearMap a = e - ∑ j : Fin d, eq1.symm (S.π.toLinearMap e j) • eLift j := by
    intro e
    change e - ∑ j : Fin d, eq1.symm (S.π.toLinearMap e j) • eLift j ∈ LinearMap.range S.ι.toLinearMap
    rw [S.exact, LinearMap.mem_ker, map_sub, map_sum]
    have hsum : ∑ j : Fin d, S.π.toLinearMap (eq1.symm (S.π.toLinearMap e j) • eLift j) =
        S.π.toLinearMap e := by
      funext m
      simp only [map_smul, heLift_π]
      change (∑ j : Fin d, eq1 (eq1.symm (S.π.toLinearMap e j)) • (Pi.single j (1 : k) : Fin d → k)) m =
        S.π.toLinearMap e m
      rw [Finset.sum_apply]
      rw [Finset.sum_eq_single m]
      · rw [Pi.smul_apply, RingEquiv.apply_symm_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      · intro j _ hjm
        rw [Pi.smul_apply, Pi.single_eq_of_ne hjm.symm, smul_zero]
      · intro h; exact absurd (Finset.mem_univ m) h
    rw [hsum, sub_self]
  let aOf : E.Carrier → A.Carrier := fun e => (hex_a e).choose
  have haOf : ∀ e : E.Carrier,
      S.ι.toLinearMap (aOf e) = e - ∑ j : Fin d, eq1.symm (S.π.toLinearMap e j) • eLift j :=
    fun e => (hex_a e).choose_spec
  have haOf_ι : ∀ a : A.Carrier, aOf (S.ι.toLinearMap a) = a := fun a => by
    apply S.inj
    have hπ0' : S.π.toLinearMap (S.ι.toLinearMap a) = 0 :=
      LinearMap.mem_ker.mp (S.exact ▸ ⟨a, rfl⟩)
    have hπ0 : ∀ j : Fin d, S.π.toLinearMap (S.ι.toLinearMap a) j = 0 := fun j =>
      congrFun hπ0' j
    rw [haOf]
    simp only [hπ0, map_zero, zero_smul, Finset.sum_const_zero, sub_zero]
  have haOf_eLift : ∀ j : Fin d, aOf (eLift j) = 0 := fun j => by
    apply S.inj
    rw [haOf, heLift_π, map_zero]
    rw [Finset.sum_eq_single j]
    · simp
    · intro m _ hmj
      have h0 : (Pi.single j (1 : k) : Fin d → k) m = 0 := by simp [hmj]
      rw [h0, map_zero, zero_smul]
    · intro h; exact absurd (Finset.mem_univ j) h
  let gLin : E.Carrier →ₗ[WittMod p k 1] P.Carrier :=
    { toFun := fun e => f.toLinearMap (aOf e) + ∑ j : Fin d, eq1.symm (S.π.toLinearMap e j) • (x j).1
      map_add' := fun e₁ e₂ => by
        have hadd : aOf (e₁ + e₂) = aOf e₁ + aOf e₂ := by
          apply S.inj
          rw [map_add, haOf, haOf, haOf, map_add]
          have hsum_add : ∑ j : Fin d, eq1.symm ((S.π.toLinearMap e₁ + S.π.toLinearMap e₂) j) • eLift j =
              (∑ j : Fin d, eq1.symm (S.π.toLinearMap e₁ j) • eLift j) +
                ∑ j : Fin d, eq1.symm (S.π.toLinearMap e₂ j) • eLift j := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            change eq1.symm (S.π.toLinearMap e₁ j + S.π.toLinearMap e₂ j) • eLift j = _
            rw [map_add, add_smul]
          rw [hsum_add]; abel
        rw [hadd, map_add, map_add]
        have hsum_add : ∑ j : Fin d, eq1.symm ((S.π.toLinearMap e₁ + S.π.toLinearMap e₂) j) • (x j).1 =
            (∑ j : Fin d, eq1.symm (S.π.toLinearMap e₁ j) • (x j).1) +
              ∑ j : Fin d, eq1.symm (S.π.toLinearMap e₂ j) • (x j).1 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          change eq1.symm (S.π.toLinearMap e₁ j + S.π.toLinearMap e₂ j) • (x j).1 = _
          rw [map_add, add_smul]
        rw [hsum_add]; abel
      map_smul' := fun c e => by
        have hsm : aOf (c • e) = c • aOf e := by
          apply S.inj
          rw [map_smul, haOf, haOf, map_smul, smul_sub, Finset.smul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          change eq1.symm (eq1 c * S.π.toLinearMap e j) • eLift j =
            c • (eq1.symm (S.π.toLinearMap e j) • eLift j)
          rw [map_mul, RingEquiv.symm_apply_apply, mul_smul]
        simp only [RingHom.id_apply]
        rw [hsm, map_smul, map_smul, smul_add, Finset.smul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        change eq1.symm (eq1 c * S.π.toLinearMap e j) • (x j).1 =
          c • (eq1.symm (S.π.toLinearMap e j) • (x j).1)
        rw [map_mul, RingEquiv.symm_apply_apply, mul_smul] }
  have hg_ι : ∀ a : A.Carrier, gLin (S.ι.toLinearMap a) = f.toLinearMap a := fun a => by
    change f.toLinearMap (aOf (S.ι.toLinearMap a)) +
        ∑ j : Fin d, eq1.symm (S.π.toLinearMap (S.ι.toLinearMap a) j) • (x j).1 = f.toLinearMap a
    have hπ0' : S.π.toLinearMap (S.ι.toLinearMap a) = 0 :=
      LinearMap.mem_ker.mp (S.exact ▸ ⟨a, rfl⟩)
    have hπ0 : ∀ j : Fin d, S.π.toLinearMap (S.ι.toLinearMap a) j = 0 := fun j =>
      congrFun hπ0' j
    rw [haOf_ι]
    simp only [hπ0, map_zero, zero_smul, Finset.sum_const_zero, add_zero]
  have hg_eLift : ∀ j : Fin d, gLin (eLift j) = (x j).1 := fun j => by
    change f.toLinearMap (aOf (eLift j)) +
        ∑ m : Fin d, eq1.symm (S.π.toLinearMap (eLift j) m) • (x m).1 = (x j).1
    rw [haOf_eLift, map_zero, zero_add, heLift_π]
    rw [Finset.sum_eq_single j]
    · simp
    · intro m _ hmj
      have h0 : (Pi.single j (1 : k) : Fin d → k) m = 0 := by simp [hmj]
      rw [h0, map_zero, zero_smul]
    · intro h; exact absurd (Finset.mem_univ j) h
  -- Helper: for any `e ∈ E.fil i`, `S.π e j = 0` whenever `r j < i`.
  have hπ_zero_of_lt : ∀ (i : ℕ) (e : E.Carrier), e ∈ E.fil i → ∀ j : Fin d, r j < i →
      S.π.toLinearMap e j = 0 := fun i e he j hj => S.π.map_fil i ⟨e, he, rfl⟩ j hj
  have haOf_fil : ∀ (i : ℕ) (e : E.Carrier), e ∈ E.fil i → aOf e ∈ A.fil i := fun i e he => by
    have hsub : S.ι.toLinearMap (aOf e) ∈ E.fil i ⊓ LinearMap.range S.ι.toLinearMap := by
      refine ⟨?_, aOf e, rfl⟩
      rw [haOf]
      refine Submodule.sub_mem _ he (Submodule.sum_mem _ fun j _ => ?_)
      by_cases hj : r j < i
      · rw [hπ_zero_of_lt i e he j hj, map_zero, zero_smul]; exact Submodule.zero_mem _
      · exact Submodule.smul_mem _ _ (E.fil_antitone (by omega) (heLift_fil j))
    rw [← S.strict_ι i] at hsub
    rcases hsub with ⟨a', ha', ha'eq⟩
    rwa [← S.inj ha'eq]
  have hg_fil : ∀ (i : ℕ), i ≤ p - 1 → Submodule.map gLin (E.fil i) ≤ P.fil i := by
    intro i hi
    rintro _ ⟨e, he, rfl⟩
    change f.toLinearMap (aOf e) + ∑ j : Fin d, eq1.symm (S.π.toLinearMap e j) • (x j).1 ∈ P.fil i
    refine Submodule.add_mem _ (f.map_fil i hi ⟨aOf e, haOf_fil i e he, rfl⟩)
      (Submodule.sum_mem _ fun j _ => ?_)
    by_cases hj : r j < i
    · rw [hπ_zero_of_lt i e he j hj, map_zero, zero_smul]; exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (P.fil_antitone (by omega) (x j).2)
  -- Helper: `p • z = 0` in `E.Carrier` and `P.Carrier` (since `WittMod p k 1` has `p = 0`).
  have hp_witt1 : (p : WittMod p k 1) = 0 := by
    simpa [pow_one] using WittMod.natCast_p_pow_eq_zero p k 1
  have hp_E : ∀ z : E.Carrier, p • z = 0 := fun z => by
    rw [← Nat.cast_smul_eq_nsmul (WittMod p k 1), hp_witt1, zero_smul]
  have hp_P : ∀ z : P.Carrier, p • z = 0 := fun z => by
    rw [← Nat.cast_smul_eq_nsmul (WittMod p k 1), hp_witt1, zero_smul]
  let g : TcrisHom E P :=
    { toLinearMap := gLin
      map_fil := hg_fil
      comm_divFrob := fun i hi e => by
        -- Split `e = S.ι (aOf e) + ∑_{j : i ≤ r j} eq1.symm (S.π e j) • eLift j`.
        have he_term : ∀ j : Fin d, eq1.symm (S.π.toLinearMap e.1 j) • eLift j ∈ E.fil i := fun j => by
          by_cases hj : r j < i
          · rw [hπ_zero_of_lt i e.1 e.2 j hj, map_zero, zero_smul]; exact Submodule.zero_mem _
          · exact Submodule.smul_mem _ _ (E.fil_antitone (by omega) (heLift_fil j))
        have hx_term : ∀ j : Fin d, eq1.symm (S.π.toLinearMap e.1 j) • (x j).1 ∈ P.fil i := fun j => by
          by_cases hj : r j < i
          · rw [hπ_zero_of_lt i e.1 e.2 j hj, map_zero, zero_smul]; exact Submodule.zero_mem _
          · exact Submodule.smul_mem _ _ (P.fil_antitone (by omega) (x j).2)
        have he_split : e = ⟨S.ι.toLinearMap (aOf e.1), S.ι.map_fil i ⟨aOf e.1, haOf_fil i e.1 e.2, rfl⟩⟩ +
            ∑ j : Fin d, (⟨eq1.symm (S.π.toLinearMap e.1 j) • eLift j, he_term j⟩ : E.fil i) := by
          apply Subtype.ext
          change e.1 = S.ι.toLinearMap (aOf e.1) +
            (∑ j : Fin d, (⟨eq1.symm (S.π.toLinearMap e.1 j) • eLift j, he_term j⟩ : E.fil i)).1
          simp only [AddSubmonoidClass.coe_finsetSum]
          rw [haOf]; abel
        have hP_split : (⟨gLin e.1, hg_fil i hi ⟨e.1, e.2, rfl⟩⟩ : P.fil i) =
            ⟨f.toLinearMap (aOf e.1), f.map_fil i hi ⟨aOf e.1, haOf_fil i e.1 e.2, rfl⟩⟩ +
            ∑ j : Fin d, (⟨eq1.symm (S.π.toLinearMap e.1 j) • (x j).1, hx_term j⟩ : P.fil i) := by
          apply Subtype.ext
          change f.toLinearMap (aOf e.1) + ∑ j : Fin d, eq1.symm (S.π.toLinearMap e.1 j) • (x j).1 = _
          simp
        conv_lhs => rw [he_split, map_add, map_sum, map_add, map_sum]
        rw [hP_split, map_add, map_sum,
          ← S.ι.comm_divFrob i ⟨aOf e.1, haOf_fil i e.1 e.2⟩, hg_ι,
          f.comm_divFrob i hi ⟨aOf e.1, haOf_fil i e.1 e.2⟩]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj_eq : r j = i
        · subst hj_eq
          have hsubE : (⟨eq1.symm (S.π.toLinearMap e.1 j) • eLift j, he_term j⟩ : E.fil (r j)) =
              eq1.symm (S.π.toLinearMap e.1 j) • ⟨eLift j, heLift_fil j⟩ := Subtype.ext rfl
          have hsubP : (⟨eq1.symm (S.π.toLinearMap e.1 j) • (x j).1, hx_term j⟩ : P.fil (r j)) =
              eq1.symm (S.π.toLinearMap e.1 j) • x j := Subtype.ext rfl
          rw [hsubE, hsubP, map_smulₛₗ, map_smul, map_smulₛₗ]
          congr 1
          have hE_eq : E.divFrob (r j) ⟨eLift j, heLift_fil j⟩ =
              S.ι.toLinearMap (a₀ j) + (cW j).val • eLift (finNext hd j) := by
            rw [ha₀ j]; abel
          rw [hE_eq, map_add, map_smul, hg_ι, hg_eLift]
          exact (eq_add_of_sub_eq (hx j)).symm
        · by_cases hj_lt : r j < i
          · have h0 : S.π.toLinearMap e.1 j = 0 := hπ_zero_of_lt i e.1 e.2 j hj_lt
            have hE0 : (⟨eq1.symm (S.π.toLinearMap e.1 j) • eLift j, he_term j⟩ : E.fil i) = 0 :=
              Subtype.ext (by change eq1.symm (S.π.toLinearMap e.1 j) • eLift j = 0; rw [h0, map_zero, zero_smul])
            have hP0 : (⟨eq1.symm (S.π.toLinearMap e.1 j) • (x j).1, hx_term j⟩ : P.fil i) = 0 :=
              Subtype.ext (by change eq1.symm (S.π.toLinearMap e.1 j) • (x j).1 = 0; rw [h0, map_zero, zero_smul])
            rw [hE0, map_zero, map_zero, hP0, map_zero]
          · -- `i < r j`, so both `E.divFrob i` and `P.divFrob i` vanish by `divFrob_succ` + `p = 0`.
            have hsuccE : E.divFrob i ⟨eq1.symm (S.π.toLinearMap e.1 j) • eLift j, he_term j⟩ = 0 := by
              have hmem1 : eq1.symm (S.π.toLinearMap e.1 j) • eLift j ∈ E.fil (i + 1) :=
                Submodule.smul_mem _ _ (E.fil_antitone (by omega) (heLift_fil j))
              have hs := E.divFrob_succ i ⟨eq1.symm (S.π.toLinearMap e.1 j) • eLift j, hmem1⟩
              change E.divFrob i ⟨eq1.symm (S.π.toLinearMap e.1 j) • eLift j, he_term j⟩ =
                p • E.divFrob (i + 1) ⟨eq1.symm (S.π.toLinearMap e.1 j) • eLift j, hmem1⟩ at hs
              rw [hs, hp_E]
            have hsuccP : P.divFrob i hi ⟨eq1.symm (S.π.toLinearMap e.1 j) • (x j).1, hx_term j⟩ = 0 := by
              have hmem1 : eq1.symm (S.π.toLinearMap e.1 j) • (x j).1 ∈ P.fil (i + 1) :=
                Submodule.smul_mem _ _ (P.fil_antitone (by omega) (x j).2)
              have hs := P.divFrob_succ i (by have := hr j; omega)
                ⟨eq1.symm (S.π.toLinearMap e.1 j) • (x j).1, hmem1⟩
              change P.divFrob i hi ⟨eq1.symm (S.π.toLinearMap e.1 j) • (x j).1, hx_term j⟩ =
                p • P.divFrob (i + 1) (by have := hr j; omega)
                  ⟨eq1.symm (S.π.toLinearMap e.1 j) • (x j).1, hmem1⟩ at hs
              rw [hs, hp_P]
            rw [hsuccE, map_zero, hsuccP] }
  exact ⟨g, by ext a; exact hg_ι a⟩

end ExactnessLengthFaithfulness

/-! ### Section 3d: `HasCyclicSimpleDevissage`, Exactness, Length Equality, Reflection & Faithfulness -/

section CyclicDevissageAndLength

variable {p : ℕ} [hp : ThePrime p]

/-- **Cyclic-Simple Dévissage** over `(WittMod p k 1, WittMod.frob p k 1, p)` (no
`HasTorsionRankOneDevissage`): inductive closure of `0`, arbitrary `FLModule.rankOneUnit`, and
arbitrary rank-`d` `FLModule.cyclicSimpleWittModOne` under strict short exact sequences. -/
inductive FLModule.HasCyclicSimpleDevissage.{u, v}
    {k : Type u} [Field k] [CharP k p] (hperf : Function.Surjective (frobenius k p)) :
    FLModule.{u, v} (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p → Prop
  | zero (M : FLModule.{u, v} (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p)
      (h : Subsingleton M.Carrier) : HasCyclicSimpleDevissage hperf M
  | rankOneUnit (M : FLModule.{u, v} (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p)
      (r : ℕ) (hr : r < p - 1) (u : (@WittMod p ⟨hp.out⟩ k _ 1)ˣ)
      (e : FLModule.Iso M (FLModule.rankOneUnit (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p r hr u)) :
      HasCyclicSimpleDevissage hperf M
  | cyclicSimple (M : FLModule.{u, v} (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p)
      (d : ℕ) (hd : 0 < d) (r : Fin d → ℕ) (hr : ∀ j : Fin d, r j < p - 1) (u : kˣ)
      (e : FLModule.Iso M (FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r hr u)) :
      HasCyclicSimpleDevissage hperf M
  | ext {A E B : FLModule.{u, v} (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p}
      (S : FLModule.StrictShortExact A E B)
      (hA : HasCyclicSimpleDevissage hperf A) (hB : HasCyclicSimpleDevissage hperf B) :
      HasCyclicSimpleDevissage hperf E

/-- **Exactness of `TcrisHom (-, AcrisModUnramTarget ι 1 ψ hfix)` on
`HasCyclicSimpleDevissage` (no `HasTorsionRankOneDevissage`):** -/
theorem TcrisHom.map_surjective_of_cyclicSimpleDevissage.{u, v, w}
    {k : Type u} [Field k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p))
    {Γ : Type w} [Group Γ] (ψ : Γ →* Gp p) (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    {B : FLModule.{u, v} (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p}
    (hB : FLModule.HasCyclicSimpleDevissage (p := p) hperf B) :
    ∀ {A E : FLModule.{u, v} (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p}
      (S : FLModule.StrictShortExact A E B),
      Function.Surjective (TcrisHom.map (AcrisModUnramTarget (p := p) ι 1 ψ hfix) S.ι) := by
  let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
  induction hB with
  | zero B hsub =>
    intro A E S f
    have hι_surj : Function.Surjective S.ι.toLinearMap := fun e => by
      have h0 : S.π.toLinearMap e = 0 := hsub.elim _ _
      change e ∈ LinearMap.range S.ι.toLinearMap
      rw [S.exact]; exact h0
    let eι : A.Carrier ≃ₗ[@WittMod p ⟨hp.out⟩ k _ 1] E.Carrier :=
      LinearEquiv.ofBijective S.ι.toLinearMap ⟨S.inj, hι_surj⟩
    have heι_fil : ∀ (i : ℕ) (x : E.Carrier), x ∈ E.fil i → eι.symm x ∈ A.fil i := fun i x hx => by
      have hmem : x ∈ E.fil i ⊓ LinearMap.range S.ι.toLinearMap := ⟨hx, hι_surj x⟩
      rw [← S.strict_ι i] at hmem
      rcases hmem with ⟨a, ha, hax⟩
      have heq : eι.symm x = a := S.inj ((eι.apply_symm_apply x).trans hax.symm)
      rwa [heq]
    let g : TcrisHom E P :=
      { toLinearMap := f.toLinearMap.comp eι.symm.toLinearMap
        map_fil := fun i hi => by
          rintro _ ⟨x, hx, rfl⟩
          exact f.map_fil i hi ⟨eι.symm x, heι_fil i x hx, rfl⟩
        comm_divFrob := fun i hi x => by
          have ha_eq : S.ι.toLinearMap (A.divFrob i ⟨eι.symm x.1, heι_fil i x.1 x.2⟩) = E.divFrob i x := by
            rw [S.ι.comm_divFrob i ⟨eι.symm x.1, heι_fil i x.1 x.2⟩]
            congr 1; exact Subtype.ext (eι.apply_symm_apply x.1)
          have hsymm : eι.symm (E.divFrob i x) = A.divFrob i ⟨eι.symm x.1, heι_fil i x.1 x.2⟩ :=
            S.inj ((eι.apply_symm_apply _).trans ha_eq.symm)
          change f.toLinearMap (eι.symm (E.divFrob i x)) = P.divFrob i hi ⟨f.toLinearMap (eι.symm x.1), _⟩
          rw [hsymm]
          exact f.comm_divFrob i hi ⟨eι.symm x.1, heι_fil i x.1 x.2⟩ }
    exact ⟨g, by ext a; change f.toLinearMap (eι.symm (eι a)) = f.toLinearMap a; rw [eι.symm_apply_apply]⟩
  | rankOneUnit B r hr u e =>
    intro A E S
    exact TcrisHom.map_surjective_of_rankOneUnit hr u P
      (AcrisModUnramTarget.fundExactSurjUnit ι 1 ψ hfix) (S.compIsoRight e)
  | cyclicSimple B d hd r hr u e =>
    intro A E S
    exact TcrisHom.map_surjective_of_cyclicSimple_modOne hperf ι ψ hfix hd r hr u (S.compIsoRight e)
  | @ext B₁ B B₂ SB _ _ ih₁ ih₂ =>
    intro A E S f
    let S₁ := FLModule.preimage_sse_left S SB
    let S₂ := FLModule.preimage_sse_right S SB
    obtain ⟨g₁, hg₁⟩ := ih₁ S₁ f
    obtain ⟨g₂, hg₂⟩ := ih₂ S₂ g₁
    refine ⟨g₂, ?_⟩
    ext a
    have h1 := congrArg (fun t : TcrisHom A P => t.toLinearMap a) hg₁
    have h2 := congrArg (fun t : TcrisHom (FLModule.preimageFL S SB) P =>
      t.toLinearMap (S₁.ι.toLinearMap a)) hg₂
    exact h2.trans h1

/-- Full short exactness of `0 → TcrisHom B P → TcrisHom E P → TcrisHom A P → 0` for any
strict short exact sequence `S : StrictShortExact A E B` with `HasCyclicSimpleDevissage hperf B`. -/
theorem TcrisHom.shortExact_unram_of_cyclicSimpleDevissage.{u, v, w}
    {k : Type u} [Field k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p))
    {Γ : Type w} [Group Γ] (ψ : Γ →* Gp p) (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    {A E B : FLModule.{u, v} (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p}
    (S : FLModule.StrictShortExact A E B)
    (hB : FLModule.HasCyclicSimpleDevissage (p := p) hperf B) :
    let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
    Function.Injective (TcrisHom.map P S.π) ∧
    (∀ g : TcrisHom E P, TcrisHom.map P S.ι g = 0 ↔ ∃ h : TcrisHom B P, TcrisHom.map P S.π h = g) ∧
    Function.Surjective (TcrisHom.map P S.ι) := by
  let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
  refine ⟨?_, ?_, TcrisHom.map_surjective_of_cyclicSimpleDevissage hperf ι ψ hfix hB S⟩
  · intro h₁ h₂ h
    ext b
    obtain ⟨e, rfl⟩ := S.surj b
    exact congrArg (fun t : TcrisHom E P => t.toLinearMap e) h
  · intro g
    constructor
    · intro hg0
      have hker : LinearMap.range S.ι.toLinearMap ≤ LinearMap.ker g.toLinearMap := by
        rintro _ ⟨a, rfl⟩
        exact congrArg (fun t : TcrisHom A P => t.toLinearMap a) hg0
      let hLin : B.Carrier →ₗ[@WittMod p ⟨hp.out⟩ k _ 1] P.Carrier :=
        { toFun := fun b => g.toLinearMap (S.surj b).choose
          map_add' := fun b₁ b₂ => by
            have hdiff : (S.surj (b₁ + b₂)).choose - ((S.surj b₁).choose + (S.surj b₂).choose) ∈
                LinearMap.range S.ι.toLinearMap := by
              rw [S.exact, LinearMap.mem_ker, map_sub, map_add, (S.surj _).choose_spec,
                (S.surj _).choose_spec, (S.surj _).choose_spec, sub_self]
            have hg := LinearMap.mem_ker.mp (hker hdiff)
            rw [map_sub, map_add, sub_eq_zero] at hg
            exact hg
          map_smul' := fun c b => by
            have hdiff : (S.surj (c • b)).choose - c • (S.surj b).choose ∈
                LinearMap.range S.ι.toLinearMap := by
              rw [S.exact, LinearMap.mem_ker, map_sub, map_smul, (S.surj _).choose_spec,
                (S.surj _).choose_spec, sub_self]
            have hg := LinearMap.mem_ker.mp (hker hdiff)
            rw [map_sub, map_smul, sub_eq_zero] at hg
            exact hg }
      have hhLin_π : ∀ e : E.Carrier, hLin (S.π.toLinearMap e) = g.toLinearMap e := fun e => by
        have hdiff : (S.surj (S.π.toLinearMap e)).choose - e ∈ LinearMap.range S.ι.toLinearMap := by
          rw [S.exact, LinearMap.mem_ker, map_sub, (S.surj _).choose_spec, sub_self]
        have hg := LinearMap.mem_ker.mp (hker hdiff)
        rw [map_sub, sub_eq_zero] at hg
        exact hg
      let h : TcrisHom B P :=
        { toLinearMap := hLin
          map_fil := fun i hi => by
            rintro _ ⟨b, hb, rfl⟩
            rw [← S.strict_π i] at hb
            rcases hb with ⟨e, he, rfl⟩
            rw [hhLin_π e]
            exact g.map_fil i hi ⟨e, he, rfl⟩
          comm_divFrob := fun i hi b => by
            have hb : b.1 ∈ Submodule.map S.π.toLinearMap (E.fil i) := by
              rw [S.strict_π i]; exact b.2
            rcases hb with ⟨e, he, hbe⟩
            have hb_eq : b = ⟨S.π.toLinearMap e, S.π.map_fil i ⟨e, he, rfl⟩⟩ := Subtype.ext hbe.symm
            conv_lhs => rw [hb_eq, ← S.π.comm_divFrob i ⟨e, he⟩]
            rw [hhLin_π (E.divFrob i ⟨e, he⟩)]
            have hsub : (⟨hLin b.1, by
                rw [← hbe, hhLin_π e]; exact g.map_fil i hi ⟨e, he, rfl⟩⟩ : P.fil i) =
                ⟨g.toLinearMap e, g.map_fil i hi ⟨e, he, rfl⟩⟩ :=
              Subtype.ext ((congrArg hLin hbe.symm).trans (hhLin_π e))
            change g.toLinearMap (E.divFrob i ⟨e, he⟩) = P.divFrob i hi _
            rw [g.comm_divFrob i hi ⟨e, he⟩]
            congr 1; exact hsub.symm }
      exact ⟨h, by ext e; exact hhLin_π e⟩
    · rintro ⟨h, rfl⟩
      ext a
      have h0 : S.π.toLinearMap (S.ι.toLinearMap a) = 0 :=
        LinearMap.mem_ker.mp (S.exact ▸ ⟨a, rfl⟩)
      change h.toLinearMap (S.π.toLinearMap (S.ι.toLinearMap a)) = 0
      rw [h0, map_zero]

/-- Helper: given a generator `xgen ∈ P.fil r` of `TcrisHom (rankOneUnit ... r hr u) P` whose
`ℤ_[p]`-annihilator is `(p)`, `TcrisHom (rankOneUnit ... r hr u) P` is additively isomorphic to
`ZpMod p 1`. (Factored out so `xgen` is opaque to the kernel.) -/
private theorem TcrisHom.nonempty_addEquiv_zpModOne_of_gen
    {k : Type*} [Field k] [CharP k p]
    (ι : k →+* OFlat (p := p)) (r : ℕ) (hr : r < p - 1)
    (u : (@WittMod p ⟨hp.out⟩ k _ 1)ˣ)
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p) (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (xgen : AcrisMod (p := p) 1)
    (hgen_fil : xgen ∈ (AcrisModUnramTarget (p := p) ι 1 ψ hfix).fil r)
    (hgen_fix : (AcrisModUnramTarget (p := p) ι 1 ψ hfix).divFrob r (Nat.le_of_lt hr) ⟨xgen, hgen_fil⟩ =
      @HSMul.hSMul (@WittMod p ⟨hp.out⟩ k _ 1)
        (AcrisModUnramTarget (p := p) ι 1 ψ hfix).Carrier
        (AcrisModUnramTarget (p := p) ι 1 ψ hfix).Carrier instHSMul u.val xgen)
    (hchar : ∀ t : TcrisHom
      (FLModule.rankOneUnit (@WittMod p ⟨hp.out⟩ k _ 1) (WittMod.frob p k 1) p r hr u)
      (AcrisModUnramTarget (p := p) ι 1 ψ hfix),
      ∃ c : ℤ_[p], t.toLinearMap 1 = c • xgen)
    (hsmul_zero_iff : ∀ c : ℤ_[p], c • xgen = 0 ↔ c ∈ Ideal.span {(p : ℤ_[p]) ^ 1}) :
    letI : Fact p.Prime := ⟨hp.out⟩
    Nonempty (TcrisHom
      (FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p r hr u)
      (AcrisModUnramTarget (p := p) ι 1 ψ hfix) ≃+ ZpMod p 1) := by
  have : Fact p.Prime := ⟨hp.out⟩
  let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
  have hsmul_fil : ∀ c : ℤ_[p], c • xgen ∈ P.fil r := fun c => by
    change c • xgen ∈ AcrisMod.fil (p := p) 1 r
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ hgen_fil
  let g : ℤ_[p] →+ P.fixedFilUnit r hr u :=
    { toFun := fun c =>
        ⟨⟨c • xgen, hsmul_fil c⟩, by
          change AcrisMod.divFrob 1 r (Nat.le_of_lt hr) ⟨c • xgen, hsmul_fil c⟩ =
            AcrisMod.ofWittMod (p := p) ι 1 u.val * (c • xgen)
          have hsm : (⟨c • xgen, hsmul_fil c⟩ : (AcrisMod.fil (p := p) 1 r).restrictScalars ℤ_[p]) =
              c • ⟨xgen, hgen_fil⟩ := Subtype.ext rfl
          rw [hsm, map_smul]
          have hg : AcrisMod.divFrob 1 r (Nat.le_of_lt hr) ⟨xgen, hgen_fil⟩ =
              AcrisMod.ofWittMod (p := p) ι 1 u.val * xgen := hgen_fix
          rw [hg, mul_smul_comm]⟩
      map_zero' := Subtype.ext (Subtype.ext (zero_smul ℤ_[p] xgen))
      map_add' := fun c₁ c₂ => Subtype.ext (Subtype.ext (add_smul c₁ c₂ xgen)) }
  let fwdFil : ZpMod p 1 →+ P.fixedFilUnit r hr u :=
    QuotientAddGroup.lift (Ideal.span {(p : ℤ_[p]) ^ 1}).toAddSubgroup g fun c hc =>
      Subtype.ext (Subtype.ext ((hsmul_zero_iff c).mpr hc))
  have hfwd_bij : Function.Bijective fwdFil := by
    constructor
    · intro z₁ z₂ h
      obtain ⟨c₁, rfl⟩ := Ideal.Quotient.mk_surjective z₁
      obtain ⟨c₂, rfl⟩ := Ideal.Quotient.mk_surjective z₂
      have h1 : c₁ • xgen = c₂ • xgen := congrArg (fun w : P.fixedFilUnit r hr u => w.1.1) h
      have hmem : c₁ - c₂ ∈ Ideal.span {(p : ℤ_[p]) ^ 1} :=
        (hsmul_zero_iff (c₁ - c₂)).mp (by rw [sub_smul, sub_eq_zero]; exact h1)
      exact Ideal.Quotient.eq.mpr hmem
    · intro w
      obtain ⟨c, hc⟩ := hchar ((TcrisHom.equivRankOneUnit P r hr u).symm w)
      have hw1 : ((TcrisHom.equivRankOneUnit P r hr u).symm w).toLinearMap 1 = w.1.1 := by
        change (1 : WittMod p k 1) • w.1.1 = w.1.1; rw [one_smul]
      rw [hw1] at hc
      exact ⟨Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ 1}) c,
        Subtype.ext (Subtype.ext hc.symm)⟩
  exact ⟨(TcrisHom.equivRankOneUnit P r hr u).trans (AddEquiv.ofBijective fwdFil hfwd_bij).symm⟩

/-- **Rank-1 Unit Period Identification over `(WittMod p k 1, WittMod.frob)`:**
For any perfect field `k` of char `p`, `ι : k →+* OFlat`, `r < p - 1`, `u : (WittMod p k 1)ˣ`,
and `ψ : Γ →* Gp p` fixing `ι`, there is an additive isomorphism
`TcrisHom (FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p r hr u) (AcrisModUnramTarget ι 1 ψ hfix) ≃+ ZpMod p 1`. -/
theorem TcrisHom.exists_linearEquiv_rankOneUnit_zpModOne
    {k : Type*} [Field k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p)) (r : ℕ) (hr : r < p - 1)
    (u : (@WittMod p ⟨hp.out⟩ k _ 1)ˣ)
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p) (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x) :
    letI : Fact p.Prime := ⟨hp.out⟩
    let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
    let M := FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p r hr u
    ∃ (α : (OFlat (p := p))ˣ),
      α.val ^ (p - 1) = ι (WittMod.equivModOne p hperf u.val) ∧
      Nonempty (TcrisHom M P ≃+ ZpMod p 1) ∧
      (∀ t : TcrisHom M P, ∃ c : ℤ_[p],
        t.toLinearMap 1 = c • (AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p α.val) *
          Acris.tPrim (p := p) ^ r))) := by
  have : Fact p.Prime := ⟨hp.out⟩
  have : IsAbsIntegrallyClosed (OFlat (p := p)) := OFlat.isAbsIntegrallyClosed
  let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
  let M := FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p r hr u
  let u₀ : kˣ := Units.map (WittMod.equivModOne p hperf).toMonoidHom u
  let uFlat : (OFlat (p := p))ˣ := Units.map ι.toMonoidHom u₀
  -- Solve `α ^ (p - 1) = uFlat` in `OFlat`.
  let Q : Polynomial (OFlat (p := p)) := Polynomial.X ^ (p - 1) - Polynomial.C uFlat.val
  have hp1_pos : 0 < p - 1 := by have := hp.out.two_le; omega
  have hp1_bot : (0 : WithBot ℕ) < ((p - 1 : ℕ) : WithBot ℕ) := by exact_mod_cast hp1_pos
  have hQ_monic : Q.Monic :=
    (Polynomial.monic_X_pow (p - 1)).sub_of_left
      (lt_of_le_of_lt Polynomial.degree_C_le (by simpa using hp1_bot))
  have hQ_nd : Q.natDegree = p - 1 := by
    refine Polynomial.natDegree_eq_of_degree_eq_some ?_
    rw [Polynomial.degree_sub_eq_left_of_degree_lt]
    · simp
    · exact lt_of_le_of_lt Polynomial.degree_C_le (by simpa using hp1_bot)
  have hQ_deg : 0 < Q.natDegree := by rw [hQ_nd]; exact hp1_pos
  obtain ⟨αval, hα_root⟩ := IsAbsIntegrallyClosed.exists_root Q hQ_monic hQ_deg
  have hα_pow : αval ^ (p - 1) = uFlat.val :=
    sub_eq_zero.mp (by simpa [Q, Polynomial.IsRoot.def] using hα_root)
  let α : (OFlat (p := p))ˣ :=
    { val := αval
      inv := αval ^ (p - 2) * uFlat.inv
      val_inv := by
        have h1 : αval * αval ^ (p - 2) = αval ^ (p - 1) := by
          conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ p - 1), _root_.pow_succ']
          rfl
        calc αval * (αval ^ (p - 2) * uFlat.inv) = (αval * αval ^ (p - 2)) * uFlat.inv := by ring
          _ = uFlat.val * uFlat.inv := by rw [h1, hα_pow]
          _ = 1 := uFlat.val_inv
      inv_val := by
        have h1 : αval ^ (p - 2) * αval = αval ^ (p - 1) := by
          conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ p - 1), pow_succ]
          rfl
        calc (αval ^ (p - 2) * uFlat.inv) * αval = (αval ^ (p - 2) * αval) * uFlat.inv := by ring
          _ = uFlat.val * uFlat.inv := by rw [h1, hα_pow]
          _ = 1 := uFlat.val_inv }
  -- Teichmüller unit `tα = ofAinf (teichmuller α)` in `AcrisMod 1`.
  let tαA : Acris (p := p) := Acris.ofAinf (WittVector.teichmuller p α.val)
  let tαInvA : Acris (p := p) := Acris.ofAinf (WittVector.teichmuller p α.inv)
  have htα_inv : tαA * tαInvA = 1 := by
    simp only [tαA, tαInvA, ← map_mul, α.val_inv, map_one]
  -- Key Frobenius identity: `frob (tαA) = ofWitt (teichmuller u₀) * tαA` in `Acris`.
  have hα_frob : α.val ^ p = uFlat.val * α.val := by
    have hp_eq : p = (p - 1) + 1 := by have := hp.out.two_le; omega
    calc α.val ^ p = α.val ^ ((p - 1) + 1) := congrArg (α.val ^ ·) hp_eq
      _ = α.val ^ (p - 1) * α.val := pow_succ _ _
      _ = uFlat.val * α.val := by rw [hα_pow]
  have htα_frob : Acris.frob tαA = Acris.ofWitt ι (WittVector.teichmuller p u₀.val) * tαA := by
    have hfrob_t : Acris.frob tαA = Acris.ofAinf (frobEnd (WittVector.teichmuller p α.val)) :=
      Acris.act_ofAinf (Multiplicative.ofAdd 1, 1) (WittVector.teichmuller p α.val)
    rw [hfrob_t]
    change Acris.ofAinf (frobEnd (WittVector.teichmuller p α.val)) =
      Acris.ofAinf (WittVector.map ι (WittVector.teichmuller p u₀.val)) *
        Acris.ofAinf (WittVector.teichmuller p α.val)
    rw [← map_mul]
    congr 1
    rw [frobEnd_eq_frobenius, WittVector.map_teichmuller]
    ext m
    by_cases hm : m = 0
    · subst hm
      rw [WittVector.coeff_frobenius_charP, WittVector.teichmuller_coeff_zero,
        WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero,
        WittVector.teichmuller_coeff_zero]
      exact hα_frob
    · have htmul : WittVector.teichmuller p (ι u₀.val) * WittVector.teichmuller p α.val =
          WittVector.teichmuller p (ι u₀.val * α.val) :=
        (map_mul (WittVector.teichmuller p) (ι u₀.val) α.val).symm
      rw [htmul, WittVector.coeff_frobenius_charP, WittVector.teichmuller_coeff_pos p α.val m (by omega),
        zero_pow hp.out.ne_zero, WittVector.teichmuller_coeff_pos p _ m (by omega)]
  have hu_mk : AcrisMod.ofWittMod (p := p) ι 1 u.val =
      AcrisMod.mk 1 (Acris.ofWitt ι (WittVector.teichmuller p u₀.val)) := by
    have heq : u.val = WittMod.mk p k 1 (WittVector.teichmuller p u₀.val) := by
      apply (WittMod.equivModOne p hperf).injective
      rw [WittMod.equivModOne_mk, WittVector.teichmuller_coeff_zero]
      rfl
    rw [heq, AcrisMod.ofWittMod_mk]
  have htαInv_frob : Acris.frob tαInvA * Acris.ofWitt ι (WittVector.teichmuller p u₀.val) = tαInvA := by
    have h1 := congrArg (Acris.frob (p := p)) htα_inv
    rw [map_mul, map_one, htα_frob] at h1
    have h2 : (Acris.frob tαInvA * Acris.ofWitt ι (WittVector.teichmuller p u₀.val)) * tαA = 1 := by
      linear_combination h1
    calc Acris.frob tαInvA * Acris.ofWitt ι (WittVector.teichmuller p u₀.val)
        = (Acris.frob tαInvA * Acris.ofWitt ι (WittVector.teichmuller p u₀.val)) * (tαA * tαInvA) := by
            rw [htα_inv, mul_one]
      _ = ((Acris.frob tαInvA * Acris.ofWitt ι (WittVector.teichmuller p u₀.val)) * tαA) * tαInvA := by ring
      _ = tαInvA := by rw [h2, one_mul]
  -- Now `t ↦ (c : ZpMod p 1)` via multiplying by `tαInvA` + `AcrisMod.ker_divFrob_sub_id_tPrim`.
  have hdiv_tαInv : ∀ (x : AcrisMod (p := p) 1) (hx : x ∈ AcrisMod.fil (p := p) 1 r),
      AcrisMod.divFrob 1 r (Nat.le_of_lt hr) ⟨AcrisMod.mk 1 tαInvA * x, Ideal.mul_mem_left _ _ hx⟩ =
        AcrisMod.mk 1 (Acris.frob tαInvA) * AcrisMod.divFrob 1 r (Nat.le_of_lt hr) ⟨x, hx⟩ := by
    intro x hx
    obtain ⟨a, ha, hax⟩ := (AcrisMod.mem_fil_iff 1 r x).mp hx
    have hmul : AcrisMod.mk (p := p) 1 tαInvA * x = AcrisMod.mk 1 (a * tαInvA) := by
      rw [← hax, mul_comm, map_mul]
    have hL : (⟨AcrisMod.mk 1 tαInvA * x, Ideal.mul_mem_left _ _ hx⟩ :
        (AcrisMod.fil (p := p) 1 r).restrictScalars ℤ_[p]) =
        ⟨AcrisMod.mk 1 (a * tαInvA), Ideal.mem_map_of_mem _ (Ideal.mul_mem_right _ _ ha)⟩ :=
      Subtype.ext hmul
    have hR : (⟨x, hx⟩ : (AcrisMod.fil (p := p) 1 r).restrictScalars ℤ_[p]) =
        ⟨AcrisMod.mk 1 a, Ideal.mem_map_of_mem _ ha⟩ := Subtype.ext hax.symm
    have hdivL : AcrisMod.divFrob 1 r (Nat.le_of_lt hr) ⟨AcrisMod.mk 1 tαInvA * x, Ideal.mul_mem_left _ _ hx⟩ =
        AcrisMod.mk 1 (Acris.divFrob r (Nat.le_of_lt hr) ⟨a * tαInvA, Ideal.mul_mem_right _ _ ha⟩) :=
      (congrArg (AcrisMod.divFrob 1 r (Nat.le_of_lt hr)) hL).trans
        (AcrisMod.divFrob_mk 1 r (Nat.le_of_lt hr) ⟨a * tαInvA, Ideal.mul_mem_right _ _ ha⟩)
    have hdivR : AcrisMod.divFrob 1 r (Nat.le_of_lt hr) ⟨x, hx⟩ =
        AcrisMod.mk 1 (Acris.divFrob r (Nat.le_of_lt hr) ⟨a, ha⟩) :=
      (congrArg (AcrisMod.divFrob 1 r (Nat.le_of_lt hr)) hR).trans
        (AcrisMod.divFrob_mk 1 r (Nat.le_of_lt hr) ⟨a, ha⟩)
    rw [hdivL, hdivR, Acris.divFrob_mul_right r (Nat.le_of_lt hr) ⟨a, ha⟩ tαInvA, map_mul, mul_comm]
  -- Every `t : TcrisHom M P` has `tαInvA * t(1)` fixed by `divFrob r`, hence `= c • tPrim^r`.
  have hchar : ∀ t : TcrisHom M P, ∃ c : ℤ_[p],
      (t.toLinearMap 1 : AcrisMod (p := p) 1) = c • AcrisMod.mk (p := p) 1 (tαA * Acris.tPrim (p := p) ^ r) := by
    intro t
    let x1 : AcrisMod (p := p) 1 := t.toLinearMap 1
    have hx_fil : x1 ∈ AcrisMod.fil (p := p) 1 r :=
      t.map_fil r (Nat.le_of_lt hr) ⟨1, by simp [M, FLModule.rankOneUnit], rfl⟩
    have hx_div : AcrisMod.divFrob 1 r (Nat.le_of_lt hr) ⟨x1, hx_fil⟩ =
        AcrisMod.ofWittMod (p := p) ι 1 u.val * x1 :=
      (TcrisHom.equivRankOneUnit P r hr u t).2
    let y : AcrisMod (p := p) 1 := AcrisMod.mk 1 tαInvA * x1
    have hy_fil : y ∈ AcrisMod.fil (p := p) 1 r := Ideal.mul_mem_left _ _ hx_fil
    have hy_fix : AcrisMod.divFrob 1 r (Nat.le_of_lt hr) ⟨y, hy_fil⟩ = y := by
      rw [hdiv_tαInv x1 hx_fil, hx_div, hu_mk]
      change AcrisMod.mk 1 (Acris.frob tαInvA) *
          (AcrisMod.mk 1 (Acris.ofWitt ι (WittVector.teichmuller p u₀.val)) * x1) =
        AcrisMod.mk 1 tαInvA * x1
      rw [← mul_assoc, ← map_mul, htαInv_frob]
    obtain ⟨c, hy_eq⟩ := AcrisMod.ker_divFrob_sub_id_tPrim (p := p) 1 hr y hy_fil hy_fix
    refine ⟨c, ?_⟩
    have hmul : AcrisMod.mk (p := p) 1 tαA * y = x1 := by
      change AcrisMod.mk 1 tαA * (AcrisMod.mk 1 tαInvA * x1) = x1
      rw [← mul_assoc, ← map_mul, htα_inv, map_one, one_mul]
    change x1 = c • AcrisMod.mk (p := p) 1 (tαA * Acris.tPrim (p := p) ^ r)
    rw [← hmul, hy_eq, mul_smul_comm, ← map_mul]
  -- Construct the generator `xgen : AcrisMod 1` and show `ZpMod p 1 ≃+ P.fixedFilUnit r hr u`.
  let xgen : AcrisMod (p := p) 1 := AcrisMod.mk 1 (tαA * Acris.tPrim (p := p) ^ r)
  have hgen_fil : xgen ∈ P.fil r := by
    change xgen ∈ AcrisMod.fil (p := p) 1 r
    exact Ideal.mem_map_of_mem _ (Ideal.mul_mem_left _ _ (Acris.tPrim_pow_mem_pdFil r))
  have hgen_fix : P.divFrob r (Nat.le_of_lt hr) ⟨xgen, hgen_fil⟩ =
      @HSMul.hSMul (WittMod p k 1) P.Carrier P.Carrier instHSMul u.val xgen := by
    change AcrisMod.divFrob 1 r (Nat.le_of_lt hr) ⟨xgen, hgen_fil⟩ =
      AcrisMod.ofWittMod (p := p) ι 1 u.val * xgen
    have hcomm : tαA * Acris.tPrim (p := p) ^ r = Acris.tPrim (p := p) ^ r * tαA := mul_comm _ _
    have hsub : (⟨xgen, hgen_fil⟩ : (AcrisMod.fil (p := p) 1 r).restrictScalars ℤ_[p]) =
        ⟨AcrisMod.mk 1 (Acris.tPrim (p := p) ^ r * tαA),
          Ideal.mem_map_of_mem _ (Ideal.mul_mem_right _ _ (Acris.tPrim_pow_mem_pdFil r))⟩ :=
      Subtype.ext (congrArg (AcrisMod.mk 1) hcomm)
    have hdiv_gen : AcrisMod.divFrob 1 r (Nat.le_of_lt hr) ⟨xgen, hgen_fil⟩ =
        AcrisMod.mk 1 (Acris.divFrob r (Nat.le_of_lt hr)
          ⟨Acris.tPrim (p := p) ^ r * tαA, Ideal.mul_mem_right _ _ (Acris.tPrim_pow_mem_pdFil r)⟩) :=
      (congrArg (AcrisMod.divFrob 1 r (Nat.le_of_lt hr)) hsub).trans
        (AcrisMod.divFrob_mk 1 r (Nat.le_of_lt hr)
          ⟨Acris.tPrim (p := p) ^ r * tαA, Ideal.mul_mem_right _ _ (Acris.tPrim_pow_mem_pdFil r)⟩)
    rw [hdiv_gen,
      Acris.divFrob_mul_right r (Nat.le_of_lt hr) ⟨Acris.tPrim (p := p) ^ r, Acris.tPrim_pow_mem_pdFil r⟩ tαA,
      Acris.divFrob_tPrim_pow r (Nat.le_of_lt hr), htα_frob, hu_mk]
    change AcrisMod.mk 1 (Acris.tPrim (p := p) ^ r * (Acris.ofWitt ι (WittVector.teichmuller p u₀.val) * tαA)) =
      AcrisMod.mk 1 (Acris.ofWitt ι (WittVector.teichmuller p u₀.val)) *
        AcrisMod.mk 1 (tαA * Acris.tPrim (p := p) ^ r)
    rw [← map_mul]; congr 1; ring
  have hsmul_zero_iff : ∀ c : ℤ_[p], c • xgen = 0 ↔ c ∈ Ideal.span {(p : ℤ_[p]) ^ 1} := by
    intro c
    constructor
    · intro h0
      have h1 : c • AcrisMod.mk (p := p) 1 (Acris.tPrim (p := p) ^ r) = 0 := by
        have hmul := congrArg (AcrisMod.mk (p := p) 1 tαInvA * ·) h0
        rw [mul_zero, mul_smul_comm] at hmul
        have hprod : AcrisMod.mk (p := p) 1 tαInvA * xgen = AcrisMod.mk (p := p) 1 (Acris.tPrim (p := p) ^ r) := by
          change AcrisMod.mk 1 tαInvA * AcrisMod.mk 1 (tαA * Acris.tPrim (p := p) ^ r) = _
          rw [← map_mul]
          congr 1
          rw [← mul_assoc, mul_comm tαInvA tαA, htα_inv, one_mul]
        rwa [hprod] at hmul
      exact Ideal.mem_span_singleton.mpr ((AcrisMod.smul_tPrim_pow_eq_zero_iff 1 hr c).mp h1)
    · intro hc
      rcases Ideal.mem_span_singleton.mp hc with ⟨q, rfl⟩
      have hpq : (p : ℤ_[p]) ^ 1 * q = q * (p : ℤ_[p]) := by rw [pow_one, mul_comm]
      have hp0 : (p : ℤ_[p]) • xgen = 0 := by
        rw [Algebra.smul_def, map_natCast,
          show (p : AcrisMod (p := p) 1) = 0 from by
            simpa [pow_one] using AcrisMod.natCast_p_pow_eq_zero' (p := p) 1, zero_mul]
      rw [hpq, mul_smul, hp0, smul_zero]
  exact ⟨α, hα_pow,
    TcrisHom.nonempty_addEquiv_zpModOne_of_gen (p := p) ι r hr u ψ hfix xgen hgen_fil hgen_fix hchar hsmul_zero_iff,
    hchar⟩

/-- **Nonvanishing of `TcrisHom (rankOneUnit ...)` at all levels `n ≥ 1`:**
For any perfect field `k` of char `p`, `ι : k →+* OFlat`, `n ≥ 1`, `r < p - 1`, and any unit
`u : (WittMod p k n)ˣ`, `TcrisHom (FLModule.rankOneUnit (WittMod p k n) ...) (AcrisModUnramTarget ι n ψ hfix)`
is nontrivial. -/
theorem TcrisHom.nontrivial_rankOneUnit_unram
    {k : Type*} [Field k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p)) {n : ℕ} (hn : 1 ≤ n) (r : ℕ) (hr : r < p - 1)
    (u : (@WittMod p ⟨hp.out⟩ k _ n)ˣ)
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p) (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x) :
    letI : Fact p.Prime := ⟨hp.out⟩
    Nontrivial (TcrisHom
      (FLModule.rankOneUnit (WittMod p k n) (WittMod.frob p k n) p r hr u)
      (AcrisModUnramTarget (p := p) ι n ψ hfix)) := by
  have : Fact p.Prime := ⟨hp.out⟩
  have : IsAbsIntegrallyClosed (OFlat (p := p)) := OFlat.isAbsIntegrallyClosed
  let P := AcrisModUnramTarget (p := p) ι n ψ hfix
  let M := FLModule.rankOneUnit (WittMod p k n) (WittMod.frob p k n) p r hr u
  let u₀ : kˣ := Units.map (WittMod.toResidue p hn).toMonoidHom u
  let uFlat : (OFlat (p := p))ˣ := Units.map ι.toMonoidHom u₀
  let Q : Polynomial (OFlat (p := p)) := Polynomial.X ^ (p - 1) - Polynomial.C uFlat.val
  have hp1_pos : 0 < p - 1 := by have := hp.out.two_le; omega
  have hp1_bot : (0 : WithBot ℕ) < ((p - 1 : ℕ) : WithBot ℕ) := by exact_mod_cast hp1_pos
  have hQ_monic : Q.Monic :=
    (Polynomial.monic_X_pow (p - 1)).sub_of_left
      (lt_of_le_of_lt Polynomial.degree_C_le (by simpa using hp1_bot))
  have hQ_nd : Q.natDegree = p - 1 := by
    refine Polynomial.natDegree_eq_of_degree_eq_some ?_
    rw [Polynomial.degree_sub_eq_left_of_degree_lt]
    · simp
    · exact lt_of_le_of_lt Polynomial.degree_C_le (by simpa using hp1_bot)
  obtain ⟨αval, hα_root⟩ := IsAbsIntegrallyClosed.exists_root Q hQ_monic (by rw [hQ_nd]; exact hp1_pos)
  have hα_pow : αval ^ (p - 1) = uFlat.val :=
    sub_eq_zero.mp (by simpa [Q, Polynomial.IsRoot.def] using hα_root)
  let α : (OFlat (p := p))ˣ :=
    { val := αval
      inv := αval ^ (p - 2) * uFlat.inv
      val_inv := by
        have h1 : αval * αval ^ (p - 2) = αval ^ (p - 1) := by
          conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ p - 1), _root_.pow_succ']
          rfl
        calc αval * (αval ^ (p - 2) * uFlat.inv) = (αval * αval ^ (p - 2)) * uFlat.inv := by ring
          _ = uFlat.val * uFlat.inv := by rw [h1, hα_pow]
          _ = 1 := uFlat.val_inv
      inv_val := by
        have h1 : αval ^ (p - 2) * αval = αval ^ (p - 1) := by
          conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ p - 1), pow_succ]
          rfl
        calc (αval ^ (p - 2) * uFlat.inv) * αval = (αval ^ (p - 2) * αval) * uFlat.inv := by ring
          _ = uFlat.val * uFlat.inv := by rw [h1, hα_pow]
          _ = 1 := uFlat.val_inv }
  let tαA : Acris (p := p) := Acris.ofAinf (WittVector.teichmuller p α.val)
  let tαInvA : Acris (p := p) := Acris.ofAinf (WittVector.teichmuller p α.inv)
  have htα_inv : tαA * tαInvA = 1 := by
    simp only [tαA, tαInvA, ← map_mul, α.val_inv, map_one]
  have hα_frob : α.val ^ p = uFlat.val * α.val := by
    have hp_eq : p = (p - 1) + 1 := by have := hp.out.two_le; omega
    calc α.val ^ p = α.val ^ ((p - 1) + 1) := congrArg (α.val ^ ·) hp_eq
      _ = α.val ^ (p - 1) * α.val := pow_succ _ _
      _ = uFlat.val * α.val := by rw [hα_pow]
  have htα_frob : Acris.frob tαA = Acris.ofWitt ι (WittVector.teichmuller p u₀.val) * tαA := by
    have hfrob_t : Acris.frob tαA = Acris.ofAinf (frobEnd (WittVector.teichmuller p α.val)) :=
      Acris.act_ofAinf (Multiplicative.ofAdd 1, 1) (WittVector.teichmuller p α.val)
    rw [hfrob_t]
    change Acris.ofAinf (frobEnd (WittVector.teichmuller p α.val)) =
      Acris.ofAinf (WittVector.map ι (WittVector.teichmuller p u₀.val)) *
        Acris.ofAinf (WittVector.teichmuller p α.val)
    rw [← map_mul]
    congr 1
    rw [frobEnd_eq_frobenius, WittVector.map_teichmuller]
    ext m
    by_cases hm : m = 0
    · subst hm
      rw [WittVector.coeff_frobenius_charP, WittVector.teichmuller_coeff_zero,
        WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero,
        WittVector.teichmuller_coeff_zero]
      exact hα_frob
    · have htmul : WittVector.teichmuller p (ι u₀.val) * WittVector.teichmuller p α.val =
          WittVector.teichmuller p (ι u₀.val * α.val) :=
        (map_mul (WittVector.teichmuller p) (ι u₀.val) α.val).symm
      rw [htmul, WittVector.coeff_frobenius_charP, WittVector.teichmuller_coeff_pos p α.val m (by omega),
        zero_pow hp.out.ne_zero, WittVector.teichmuller_coeff_pos p _ m (by omega)]
  -- `u.val - mk (teichmuller u₀)` is divisible by `p` in `WittMod p k n`, so multiplied by `p^(n-1)` it is `0`.
  have hu_diff_p : (p : WittMod p k n) ^ (n - 1) * (u.val - WittMod.mk p k n (WittVector.teichmuller p u₀.val)) = 0 := by
    have hker : u.val - WittMod.mk p k n (WittVector.teichmuller p u₀.val) ∈
        Ideal.span {(p : WittMod p k n)} := by
      -- Since `toResidue` sends both to `u₀.val`, their difference is in `ker toResidue = span {p}`.
      have hres0 : WittMod.toResidue p hn (u.val - WittMod.mk p k n (WittVector.teichmuller p u₀.val)) = 0 := by
        rw [map_sub, WittMod.toResidue_mk, WittVector.teichmuller_coeff_zero]
        exact sub_self _
      obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {(p : WittVector p k) ^ n})
        (u.val - WittMod.mk p k n (WittVector.teichmuller p u₀.val))
      rw [← hw] at hres0 ⊢
      change w.coeff 0 = 0 at hres0
      let w' : WittVector p k := WittVector.mk p (fun m => w.coeff (m + 1))
      have hwV : WittVector.verschiebung w' = w := by
        ext m; cases m with
        | zero => rw [WittVector.verschiebung_coeff_zero]; exact hres0.symm
        | succ m => rw [WittVector.verschiebung_coeff_succ, WittVector.coeff_mk]
      obtain ⟨w'', hw''⟩ := WittVector.frobenius_surjective_of_perfect p hperf w'
      have hpw : w = (p : WittVector p k) * w'' := by
        rw [← hwV, ← hw'', WittVector.verschiebung_frobenius, mul_comm]
      rw [Ideal.mem_span_singleton]
      refine ⟨WittMod.mk p k n w'', ?_⟩
      change WittMod.mk p k n w = (p : WittMod p k n) * WittMod.mk p k n w''
      rw [hpw, map_mul, map_natCast]
    rcases Ideal.mem_span_singleton.mp hker with ⟨c, hc⟩
    have hpn : (p : WittMod p k n) ^ (n - 1) * (p : WittMod p k n) = 0 := by
      rw [← pow_succ, Nat.sub_add_cancel hn, ← Nat.cast_pow, WittMod.natCast_p_pow_eq_zero p k n]
    rw [hc, ← mul_assoc, hpn, zero_mul]
  -- Element `x := ((p : ℤ_[p]) ^ (n - 1)) • AcrisMod.mk n (tαA * tPrim ^ r)` is nonzero and `Φ^r`-fixed.
  let x : AcrisMod (p := p) n := ((p : ℤ_[p]) ^ (n - 1)) • AcrisMod.mk n (tαA * Acris.tPrim (p := p) ^ r)
  have hx_fil : x ∈ P.fil r := by
    change ((p : ℤ_[p]) ^ (n - 1)) • AcrisMod.mk n (tαA * Acris.tPrim (p := p) ^ r) ∈ AcrisMod.fil (p := p) n r
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (Ideal.mul_mem_left _ _ (Acris.tPrim_pow_mem_pdFil r)))
  have hx_fix : P.divFrob r (Nat.le_of_lt hr) ⟨x, hx_fil⟩ =
      @HSMul.hSMul (WittMod p k n) P.Carrier P.Carrier instHSMul u.val x := by
    have hcomm : tαA * Acris.tPrim (p := p) ^ r = Acris.tPrim (p := p) ^ r * tαA := mul_comm _ _
    have h1 : AcrisMod.divFrob n r (Nat.le_of_lt hr)
        ⟨AcrisMod.mk n (tαA * Acris.tPrim (p := p) ^ r),
          Ideal.mem_map_of_mem _ (Ideal.mul_mem_left _ _ (Acris.tPrim_pow_mem_pdFil r))⟩ =
        AcrisMod.mk n (Acris.ofWitt ι (WittVector.teichmuller p u₀.val)) *
          AcrisMod.mk n (tαA * Acris.tPrim (p := p) ^ r) := by
      have hsub : (⟨AcrisMod.mk n (tαA * Acris.tPrim (p := p) ^ r),
          Ideal.mem_map_of_mem _ (Ideal.mul_mem_left _ _ (Acris.tPrim_pow_mem_pdFil r))⟩ :
          (AcrisMod.fil (p := p) n r).restrictScalars ℤ_[p]) =
          ⟨AcrisMod.mk n (Acris.tPrim (p := p) ^ r * tαA),
            Ideal.mem_map_of_mem _ (Ideal.mul_mem_right _ _ (Acris.tPrim_pow_mem_pdFil r))⟩ :=
        Subtype.ext (congrArg (AcrisMod.mk n) hcomm)
      have hdiv_n : AcrisMod.divFrob n r (Nat.le_of_lt hr)
          ⟨AcrisMod.mk n (tαA * Acris.tPrim (p := p) ^ r),
            Ideal.mem_map_of_mem _ (Ideal.mul_mem_left _ _ (Acris.tPrim_pow_mem_pdFil r))⟩ =
          AcrisMod.mk n (Acris.divFrob r (Nat.le_of_lt hr)
            ⟨Acris.tPrim (p := p) ^ r * tαA, Ideal.mul_mem_right _ _ (Acris.tPrim_pow_mem_pdFil r)⟩) :=
        (congrArg (AcrisMod.divFrob n r (Nat.le_of_lt hr)) hsub).trans
          (AcrisMod.divFrob_mk n r (Nat.le_of_lt hr)
            ⟨Acris.tPrim (p := p) ^ r * tαA, Ideal.mul_mem_right _ _ (Acris.tPrim_pow_mem_pdFil r)⟩)
      rw [hdiv_n,
        Acris.divFrob_mul_right r (Nat.le_of_lt hr) ⟨Acris.tPrim (p := p) ^ r, Acris.tPrim_pow_mem_pdFil r⟩ tαA,
        Acris.divFrob_tPrim_pow r (Nat.le_of_lt hr), htα_frob, ← map_mul]
      congr 1; ring
    change AcrisMod.divFrob n r (Nat.le_of_lt hr) ⟨x, hx_fil⟩ =
      AcrisMod.ofWittMod (p := p) ι n u.val * (((p : ℤ_[p]) ^ (n - 1)) • AcrisMod.mk n (tαA * Acris.tPrim (p := p) ^ r))
    have hsm : (⟨x, hx_fil⟩ : (AcrisMod.fil (p := p) n r).restrictScalars ℤ_[p]) =
        ((p : ℤ_[p]) ^ (n - 1)) •
          ⟨AcrisMod.mk n (tαA * Acris.tPrim (p := p) ^ r),
            Ideal.mem_map_of_mem _ (Ideal.mul_mem_left _ _ (Acris.tPrim_pow_mem_pdFil r))⟩ :=
      Subtype.ext rfl
    rw [hsm, map_smul, h1]
    have hsmul_p : ∀ z : AcrisMod (p := p) n, ((p : ℤ_[p]) ^ (n - 1)) • z =
        AcrisMod.ofWittMod (p := p) ι n ((p : WittMod p k n) ^ (n - 1)) * z := fun z => by
      rw [Algebra.smul_def, map_pow, map_natCast, map_pow, map_natCast]
    rw [hsmul_p, hsmul_p, ← mul_assoc, ← mul_assoc, mul_comm (AcrisMod.ofWittMod ι n u.val),
      ← AcrisMod.ofWittMod_mk]
    have heqW : AcrisMod.ofWittMod (p := p) ι n ((p : WittMod p k n) ^ (n - 1)) *
        AcrisMod.ofWittMod (p := p) ι n (WittMod.mk p k n (WittVector.teichmuller p u₀.val)) =
        AcrisMod.ofWittMod (p := p) ι n ((p : WittMod p k n) ^ (n - 1)) *
        AcrisMod.ofWittMod (p := p) ι n u.val := by
      have h0 := congrArg (AcrisMod.ofWittMod (p := p) ι n) hu_diff_p
      rw [map_mul, map_sub, map_zero, mul_sub, sub_eq_zero] at h0
      exact h0.symm
    rw [heqW]
  let t : TcrisHom M P := (TcrisHom.equivRankOneUnit P r hr u).symm ⟨⟨x, hx_fil⟩, hx_fix⟩
  refine ⟨⟨t, 0, fun h0 => ?_⟩⟩
  have hx0 : x = 0 := by
    have h1 := congrArg (fun f : TcrisHom M P => f.toLinearMap 1) h0
    change AcrisMod.ofWittMod (p := p) ι n 1 * x = 0 at h1
    rwa [map_one, one_mul] at h1
  have ht0 : ((p : ℤ_[p]) ^ (n - 1)) • AcrisMod.mk (p := p) n (Acris.tPrim (p := p) ^ r) = 0 := by
    have hmul := congrArg (AcrisMod.mk (p := p) n tαInvA * ·) hx0
    dsimp only [x] at hmul
    rw [mul_zero, mul_smul_comm] at hmul
    have hprod : AcrisMod.mk (p := p) n tαInvA * AcrisMod.mk (p := p) n (tαA * Acris.tPrim (p := p) ^ r) =
        AcrisMod.mk (p := p) n (Acris.tPrim (p := p) ^ r) := by
      rw [← map_mul]; congr 1
      rw [← mul_assoc, mul_comm tαInvA tαA, htα_inv, one_mul]
    rwa [hprod] at hmul
  have hdvd : (p : ℤ_[p]) ^ n ∣ (p : ℤ_[p]) ^ (n - 1) :=
    (AcrisMod.smul_tPrim_pow_eq_zero_iff n hr ((p : ℤ_[p]) ^ (n - 1))).mp ht0
  have h1 : (p : ℤ_[p]) ^ ((n - 1) + 1) ∣ (p : ℤ_[p]) ^ (n - 1) * 1 := by
    rw [Nat.sub_add_cancel hn, mul_one]; exact hdvd
  have hpdvd : (p : ℤ_[p]) ∣ (1 : ℤ_[p]) := by
    simpa [pow_one] using zp_pow_dvd_mul_iff.mp h1
  exact (padicInt_span_p_isMaximal (p := p)).ne_top
    (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_span_singleton.mpr hpdvd) isUnit_one)

/-- **Length Equality for `rankOneUnit` at Level `n = 1`:**
`Module.length ℤ_[p] (TcrisHom (rankOneUnit (WittMod p k 1) ...) P₁) = 1 = Module.length (WittMod p k 1) (rankOneUnit ...).Carrier`. -/
theorem TcrisHom.length_rankOneUnit_modOne
    {k : Type*} [Field k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p)) (r : ℕ) (hr : r < p - 1)
    (u : (@WittMod p ⟨hp.out⟩ k _ 1)ˣ)
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p) (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x) :
    letI : Fact p.Prime := ⟨hp.out⟩
    let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
    let M := FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p r hr u
    Nat.card (TcrisHom M P) = p := by
  have : Fact p.Prime := ⟨hp.out⟩
  obtain ⟨_, _, ⟨e⟩, _⟩ :=
    TcrisHom.exists_linearEquiv_rankOneUnit_zpModOne (p := p) hperf ι r hr u ψ hfix
  dsimp only
  rw [Nat.card_congr e.toEquiv]
  -- `ZpMod p 1 ≃+* ZMod p` has `Nat.card = p`.
  have hker : RingHom.ker (PadicInt.toZModPow (p := p) 1) = Ideal.span {(p : ℤ_[p]) ^ 1} :=
    PadicInt.ker_toZModPow 1
  have hsurj : Function.Surjective (PadicInt.toZModPow (p := p) 1) := fun c =>
    ⟨(c.val : ℤ_[p]), by rw [map_natCast, ZMod.natCast_zmod_val]⟩
  let qEquiv : ZpMod p 1 ≃+* ZMod (p ^ 1) :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
  rw [Nat.card_congr qEquiv.toEquiv, Nat.card_zmod, pow_one]

/-- **Cardinality / Length Equality for Pure-Weight `cyclicSimple` via Base-Change Splitting:**
If `M = FLModule.cyclicSimple k d hd (fun _ => r₀) _ u` splits over a field extension `k'`
with `ι' : k' →+* OFlat` extending `ι : k →+* OFlat`, then
`Nat.card (TcrisHom (cyclicSimpleWittModOne ...) P₁) = p ^ d`. -/
theorem TcrisHom.card_cyclicSimple_of_splitting
    {k k' : Type*} [Field k] [CharP k p] [Field k'] [Algebra k k'] [CharP k' p]
    (hperf : Function.Surjective (frobenius k p))
    (hperf' : Function.Surjective (frobenius k' p))
    (ι' : k' →+* OFlat (p := p))
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p) (hfix' : ∀ (g : Γ) (x : k'), ψ g • ι' x = ι' x)
    (d : ℕ) (hd : 0 < d) (r₀ : ℕ) (hr₀ : r₀ < p - 1) (u : kˣ)
    (lam : k'ˣ) (hlam : lam.val ^ geomPowSum p d = algebraMap k k' u.val)
    (α : Fin d → k') (hα_fix : ∀ m : Fin d, (α m) ^ (p ^ d) = α m)
    (hMoore : IsUnit (Matrix.of fun (j m : Fin d) => (α m) ^ (p ^ j.val)).det) :
    letI : Fact p.Prime := ⟨hp.out⟩
    let ι : k →+* OFlat (p := p) := ι'.comp (algebraMap k k')
    have hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x := fun g x => hfix' g (algebraMap k k' x)
    Nat.card (TcrisHom (FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd (fun _ => r₀) (fun _ => hr₀) u)
      (AcrisModUnramTarget (p := p) ι 1 ψ hfix)) = p ^ d := by
  have : Fact p.Prime := ⟨hp.out⟩
  let ι : k →+* OFlat (p := p) := ι'.comp (algebraMap k k')
  have hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x := fun g x => hfix' g (algebraMap k k' x)
  let hσ : ∀ c : k, algebraMap k k' (frobenius k p c) = frobenius k' p (algebraMap k k' c) :=
    fun c => by simp [frobenius_def, map_pow]
  let M := FLModule.cyclicSimple (p := p) k d hd (fun _ => r₀) (fun _ => hr₀) u
  let P₁ := AcrisModUnramTarget (p := p) ι 1 ψ hfix
  let P₁' := AcrisModUnramTarget (p := p) ι' 1 ψ hfix'
  let eq1 : WittMod p k 1 ≃+* k := WittMod.equivModOne p hperf
  let eq1' : WittMod p k' 1 ≃+* k' := WittMod.equivModOne p hperf'
  -- Transfer `P₁'` to `(k', frobenius k' p)` via `eq1'.symm`.
  have hσ_eq1' : ∀ c : k', eq1'.symm (frobenius k' p c) = WittMod.frob p k' 1 (eq1'.symm c) := fun c => by
    apply eq1'.injective
    rw [RingEquiv.apply_symm_apply, WittMod.equivModOne_frob, RingEquiv.apply_symm_apply]
  have hσ_eq1 : ∀ c : k, eq1.symm (frobenius k p c) = WittMod.frob p k 1 (eq1.symm c) := fun c => by
    apply eq1.injective
    rw [RingEquiv.apply_symm_apply, WittMod.equivModOne_frob, RingEquiv.apply_symm_apply]
  let Pk' : FLPeriodTarget k' (frobenius k' p) p Γ := P₁'.restrictScalars eq1'.symm.toRingHom hσ_eq1'
  let Pk : FLPeriodTarget k (frobenius k p) p Γ := Pk'.restrictScalars (algebraMap k k') hσ
  -- Step 1: `TcrisHom (cyclicSimpleWittModOne) P₁ ≃+ TcrisHom M Pk` (both are the same maps).
  have hofWitt_compat : ∀ x : WittMod p k 1,
      AcrisMod.ofWittMod (p := p) ι 1 x = AcrisMod.ofWittMod (p := p) ι' 1 (eq1'.symm (algebraMap k k' (eq1 x))) := by
    intro x
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {(p : WittVector p k) ^ 1}) x
    change AcrisMod.ofWittMod (p := p) ι 1 (WittMod.mk p k 1 w) =
      AcrisMod.ofWittMod (p := p) ι' 1 (eq1'.symm (algebraMap k k' (eq1 (WittMod.mk p k 1 w))))
    have h1 : WittMod.mk p k 1 w = WittMod.mk p k 1 (WittVector.teichmuller p (w.coeff 0)) := by
      apply eq1.injective
      rw [WittMod.equivModOne_mk, WittMod.equivModOne_mk, WittVector.teichmuller_coeff_zero]
    have h2 : eq1'.symm (algebraMap k k' (eq1 (WittMod.mk p k 1 w))) =
        WittMod.mk p k' 1 (WittVector.teichmuller p (algebraMap k k' (w.coeff 0))) := by
      apply eq1'.injective
      rw [RingEquiv.apply_symm_apply, WittMod.equivModOne_mk, WittMod.equivModOne_mk,
        WittVector.teichmuller_coeff_zero]
    rw [h2, h1, AcrisMod.ofWittMod_mk, AcrisMod.ofWittMod_mk]
    congr 1
    change Acris.ofAinf (WittVector.map ι (WittVector.teichmuller p (w.coeff 0))) =
      Acris.ofAinf (WittVector.map ι' (WittVector.teichmuller p (algebraMap k k' (w.coeff 0))))
    congr 1
    rw [WittVector.map_teichmuller, WittVector.map_teichmuller]
    rfl
  let e1 : TcrisHom (FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd (fun _ => r₀) (fun _ => hr₀) u) P₁ ≃+
      TcrisHom M Pk :=
    { toFun := fun t =>
        { toLinearMap :=
            { toFun := fun v => t.toLinearMap v
              map_add' := fun v w => map_add t.toLinearMap v w
              map_smul' := fun c v => by
                let v' : M.Carrier := v
                let y : AcrisMod (p := p) 1 := t.toLinearMap v'
                have h := t.toLinearMap.map_smul' (eq1.symm c) v'
                change t.toLinearMap (eq1 (eq1.symm c) • v') = AcrisMod.ofWittMod ι 1 (eq1.symm c) * y at h
                rw [RingEquiv.apply_symm_apply] at h
                change t.toLinearMap (c • v') = AcrisMod.ofWittMod ι' 1 (eq1'.symm (algebraMap k k' c)) * y
                rw [h, hofWitt_compat, RingEquiv.apply_symm_apply] }
          map_fil := fun i hi => by rintro _ ⟨v, hv, rfl⟩; exact t.map_fil i hi ⟨v, hv, rfl⟩
          comm_divFrob := fun i hi v => t.comm_divFrob i hi ⟨v.1, v.2⟩ }
      invFun := fun t =>
        { toLinearMap :=
            { toFun := fun v => t.toLinearMap v
              map_add' := fun v w => map_add t.toLinearMap v w
              map_smul' := fun c v => by
                let v' : M.Carrier := v
                let y : AcrisMod (p := p) 1 := t.toLinearMap v'
                have h := t.toLinearMap.map_smul' (eq1 c) v'
                change t.toLinearMap (eq1 c • v') = AcrisMod.ofWittMod ι' 1 (eq1'.symm (algebraMap k k' (eq1 c))) * y at h
                change t.toLinearMap (eq1 c • v') = AcrisMod.ofWittMod ι 1 c * y
                rw [h, ← hofWitt_compat] }
          map_fil := fun i hi => by rintro _ ⟨v, hv, rfl⟩; exact t.map_fil i hi ⟨v, hv, rfl⟩
          comm_divFrob := fun i hi v => t.comm_divFrob i hi ⟨v.1, v.2⟩ }
      left_inv := fun _ => by ext v; rfl
      right_inv := fun _ => by ext v; rfl
      map_add' := fun _ _ => by ext v; rfl }
  -- Step 2: `TcrisHom M Pk ≃+ TcrisHom (M.baseChange k') Pk'` via `baseChangeEquiv.symm`.
  let e2 : TcrisHom M Pk ≃+ TcrisHom (M.baseChange k' (frobenius k' p) hσ) Pk' :=
    (TcrisHom.baseChangeEquiv hσ M Pk').symm
  -- Step 3: `M.baseChange k' ≅ FLModule.pi (fun _ : Fin d => rankOneUnit k' ... lam)`.
  let isoSplit := FLModule.cyclicSimple_baseChange_iso_pi_rankOneUnit (p := p) d hd r₀ hr₀ u lam hlam α hα_fix hMoore
  let e3 : TcrisHom (M.baseChange k' (frobenius k' p) hσ) Pk' ≃+
      TcrisHom (FLModule.pi fun _ : Fin d => FLModule.rankOneUnit k' (frobenius k' p) p r₀ hr₀ lam) Pk' :=
    { toFun := TcrisHom.map Pk' isoSplit.inv
      invFun := TcrisHom.map Pk' isoSplit.hom
      left_inv := fun t => by
        ext z
        change t.toLinearMap (isoSplit.inv.toLinearMap (isoSplit.hom.toLinearMap z)) = t.toLinearMap z
        have h := congrArg (fun w : FLModule.Hom _ _ => w.toLinearMap z) isoSplit.inv_hom
        exact congrArg t.toLinearMap h
      right_inv := fun t => by
        ext z
        change t.toLinearMap (isoSplit.hom.toLinearMap (isoSplit.inv.toLinearMap z)) = t.toLinearMap z
        have h := congrArg (fun w : FLModule.Hom _ _ => w.toLinearMap z) isoSplit.hom_inv
        exact congrArg t.toLinearMap h
      map_add' := fun _ _ => by ext z; rfl }
  -- Step 4: `TcrisHom (FLModule.pi ...) Pk' ≃+ (Fin d → TcrisHom (rankOneUnit k' ... lam) Pk')`.
  let e4 := TcrisHom.equivPi (fun _ : Fin d => FLModule.rankOneUnit k' (frobenius k' p) p r₀ hr₀ lam) Pk'
  -- Step 5: `TcrisHom (rankOneUnit k' ... lam) Pk' ≃+ TcrisHom (rankOneUnit (WittMod p k' 1) ... lamW) P₁'`.
  let lamW : (WittMod p k' 1)ˣ := Units.map eq1'.symm.toMonoidHom lam
  let e5mid : Pk'.fixedFilUnit r₀ hr₀ lam ≃+ P₁'.fixedFilUnit r₀ hr₀ lamW :=
    { toFun := fun x => ⟨⟨x.1.1, x.1.2⟩, x.2⟩
      invFun := fun x => ⟨⟨x.1.1, x.1.2⟩, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  let e5 : TcrisHom (FLModule.rankOneUnit k' (frobenius k' p) p r₀ hr₀ lam) Pk' ≃+
      TcrisHom (FLModule.rankOneUnit (WittMod p k' 1) (WittMod.frob p k' 1) p r₀ hr₀ lamW) P₁' :=
    ((TcrisHom.equivRankOneUnit Pk' r₀ hr₀ lam).trans e5mid).trans
      (TcrisHom.equivRankOneUnit P₁' r₀ hr₀ lamW).symm
  -- Combine `e1`, …, `e5` and compute `Nat.card`.
  let eAll := ((e1.trans e2).trans e3).trans e4
  dsimp only
  rw [Nat.card_congr eAll.toEquiv, Nat.card_fun, Nat.card_congr e5.toEquiv,
    TcrisHom.length_rankOneUnit_modOne hperf' ι' r₀ hr₀ lamW ψ hfix', Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- **Faithfulness over `(WittMod p k n, WittMod.frob p k n, p)` (no
`HasTorsionRankOneDevissage`):**
For any perfect field `k` of char `p`, `n ≥ 1`, and finite-length `M, N`, if `TcrisHom (-, P)`
is exact on `0 → im(u₁ - u₂) → N → coker(u₁ - u₂) → 0` and nonvanishing on nontrivial `im(u₁ - u₂)`,
then `TcrisHom.map P u₁ = TcrisHom.map P u₂ → u₁ = u₂`. -/
theorem TcrisHom.map_injective_unram
    {k : Type*} [Field k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p)) {n : ℕ} (hn : 1 ≤ n)
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p) (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    {M N : FLModule (@WittMod p ⟨hp.out⟩ k _ n) (@WittMod.frob p ⟨hp.out⟩ k _ _ n) p}
    (hM : IsFiniteLength (@WittMod p ⟨hp.out⟩ k _ n) M.Carrier)
    (hN : IsFiniteLength (@WittMod p ⟨hp.out⟩ k _ n) N.Carrier)
    (u₁ u₂ : FLModule.Hom M N)
    (hSurj :
      letI : Fact p.Prime := ⟨hp.out⟩
      let hStrict := FLModule.Hom.isStrict_wittMod (p := p) hperf hn hM hN (FLModule.Hom.sub u₁ u₂)
      Function.Surjective (TcrisHom.map (AcrisModUnramTarget (p := p) ι n ψ hfix)
        (FLModule.range_coker_strictShortExactGeneral (σ := WittMod.frobEquiv p hperf n)
          (FLModule.Hom.sub u₁ u₂) hStrict).ι))
    (hNonvan :
      letI : Fact p.Prime := ⟨hp.out⟩
      let hStrict := FLModule.Hom.isStrict_wittMod (p := p) hperf hn hM hN (FLModule.Hom.sub u₁ u₂)
      let I := FLModule.rangeOfStrict (σ := WittMod.frobEquiv p hperf n) (FLModule.Hom.sub u₁ u₂) hStrict
      Nontrivial I.Carrier → Nontrivial (TcrisHom I (AcrisModUnramTarget (p := p) ι n ψ hfix)))
    (heq : TcrisHom.map (AcrisModUnramTarget (p := p) ι n ψ hfix) u₁ =
      TcrisHom.map (AcrisModUnramTarget (p := p) ι n ψ hfix) u₂) :
    u₁ = u₂ := by
  have : Fact p.Prime := ⟨hp.out⟩
  let P := AcrisModUnramTarget (p := p) ι n ψ hfix
  let u := FLModule.Hom.sub u₁ u₂
  let hStrict := FLModule.Hom.isStrict_wittMod (p := p) hperf hn hM hN u
  let I := FLModule.rangeOfStrict (σ := WittMod.frobEquiv p hperf n) u hStrict
  let S := FLModule.range_coker_strictShortExactGeneral (σ := WittMod.frobEquiv p hperf n) u hStrict
  let πI : FLModule.Hom M I := FLModule.rangeRestrictOfStrict (σ := WittMod.frobEquiv p hperf n) u hStrict
  have hπI_surj : Function.Surjective πI.toLinearMap := fun ⟨_, ⟨x, hx⟩⟩ => ⟨x, Subtype.ext hx⟩
  have hπI_inj : Function.Injective (TcrisHom.map P πI) := by
    intro f₁ f₂ h
    ext y
    rcases hπI_surj y with ⟨x, rfl⟩
    exact congrArg (fun g : TcrisHom M P => g.toLinearMap x) h
  have hzero : TcrisHom.map P u = 0 := by
    ext f x
    have h1 := congrArg (fun g : TcrisHom N P →+ TcrisHom M P => (g f).toLinearMap x) heq
    change f.toLinearMap (u₁.toLinearMap x - u₂.toLinearMap x) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr h1
  have hSubI : Subsingleton (TcrisHom I P) := ⟨fun f₁ f₂ => by
    obtain ⟨g₁, hg₁⟩ := hSurj f₁
    obtain ⟨g₂, hg₂⟩ := hSurj f₂
    rw [← hg₁, ← hg₂]
    apply hπI_inj
    have h1 : TcrisHom.map P πI (TcrisHom.map (AcrisModUnramTarget (p := p) ι n ψ hfix)
        (FLModule.range_coker_strictShortExactGeneral (σ := WittMod.frobEquiv p hperf n)
          (FLModule.Hom.sub u₁ u₂) hStrict).ι g₁) = TcrisHom.map P u g₁ := by ext x; rfl
    have h2 : TcrisHom.map P πI (TcrisHom.map (AcrisModUnramTarget (p := p) ι n ψ hfix)
        (FLModule.range_coker_strictShortExactGeneral (σ := WittMod.frobEquiv p hperf n)
          (FLModule.Hom.sub u₁ u₂) hStrict).ι g₂) = TcrisHom.map P u g₂ := by ext x; rfl
    rw [h1, h2, hzero]; rfl⟩
  have hSubCarrier : Subsingleton I.Carrier := by
    by_contra hnot
    exact (not_nontrivial_iff_subsingleton.mpr hSubI) (hNonvan (not_subsingleton_iff_nontrivial.mp hnot))
  apply FLModule.Hom.ext
  intro x
  have h0 : (⟨u.toLinearMap x, ⟨x, rfl⟩⟩ : I.Carrier) = 0 := hSubCarrier.elim _ _
  exact sub_eq_zero.mp (congrArg Subtype.val h0)

/-- **Faithfulness Lifting to `UnramCoeffRing p k n A` (no `HasTorsionRankOneDevissage`):**
Whenever `TcrisHom.map P` is faithful on `(M.toWittFL, N.toWittFL)`, it is faithful
on `FLModule.Hom M N` over `UnramCoeffRing p k n A = W_n(k) ⊗_{ℤ/p^n} A`. -/
theorem TcrisHom.map_injective_unramCoeff_of_wittFaithful
    {k : Type*} [CommRing k] [CharP k p] (hperf : Function.Surjective (frobenius k p)) (n : ℕ)
    {A : Type*} [CommRing A] [Algebra (ZMod (p ^ n)) A]
    {Γ : Type*} [Group Γ]
    {M N : FLModule (@UnramCoeffRing p ⟨hp.out⟩ k _ n A _ _)
      (@UnramCoeffRing.frob p ⟨hp.out⟩ k _ _ n A _ _) p}
    (P : FLPeriodTarget (@WittMod p ⟨hp.out⟩ k _ n) (@WittMod.frob p ⟨hp.out⟩ k _ _ n) p Γ)
    (hfaith : Function.Injective (TcrisHom.map P
      (M := @FLModule.toWittFL p ⟨hp.out⟩ k _ _ n A _ _ hperf M)
      (N := @FLModule.toWittFL p ⟨hp.out⟩ k _ _ n A _ _ hperf N))) :
    Function.Injective (fun U : FLModule.Hom M N =>
      TcrisHom.map P (U.restrictScalars
        (@UnramCoeffRing.includeLeft p ⟨hp.out⟩ k _ n A _ _)
        (@UnramCoeffRing.frob_includeLeft p ⟨hp.out⟩ k _ _ n A _ _)
        (@UnramCoeffRing.frob_surjective p ⟨hp.out⟩ k _ _ n A _ _ hperf))) := by
  intro U₁ U₂ h
  exact FLModule.Hom.restrictScalars_injective _ _ _ (hfaith h)

/-- **Reflection of Exactness from `TcrisHom`:**
Let `A →[f] E →[g] B` be a sequence of morphisms of finite-length FL modules over
`(WittMod p k n, WittMod.frob)` (`n ≥ 1`, `k` perfect field) with `g ∘ f = 0`.
Suppose `0 → T_cris^*(B) →[T(g)] T_cris^*(E) →[T(f)] T_cris^*(A) → 0` is exact, and `T_cris^*`
detects vanishing of `ker f`, `coker g`, and `ker g / im f` (in particular holds whenever
`length T_cris^* = length`). Then `0 → A →[f] E →[g] B → 0` is a `FLModule.StrictShortExact`. -/
def TcrisHom.reflects_strictShortExact
    {k : Type*} [Field k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    {n : ℕ} (hn : 1 ≤ n)
    {Γ : Type*} [Group Γ]
    (P : FLPeriodTarget (@WittMod p ⟨hp.out⟩ k _ n) (@WittMod.frob p ⟨hp.out⟩ k _ _ n) p Γ)
    {A E B : FLModule (@WittMod p ⟨hp.out⟩ k _ n) (@WittMod.frob p ⟨hp.out⟩ k _ _ n) p}
    (hA : IsFiniteLength (@WittMod p ⟨hp.out⟩ k _ n) A.Carrier)
    (hE : IsFiniteLength (@WittMod p ⟨hp.out⟩ k _ n) E.Carrier)
    (hB : IsFiniteLength (@WittMod p ⟨hp.out⟩ k _ n) B.Carrier)
    (f : FLModule.Hom A E) (g : FLModule.Hom E B)
    (hgf : FLModule.Hom.comp g f = FLModule.Hom.zero A B)
    (hf_inj : Function.Injective f.toLinearMap)
    (hg_surj : Function.Surjective g.toLinearMap)
    (hlen_eq : Module.length (@WittMod p ⟨hp.out⟩ k _ n) E.Carrier =
      Module.length (@WittMod p ⟨hp.out⟩ k _ n) A.Carrier +
        Module.length (@WittMod p ⟨hp.out⟩ k _ n) B.Carrier) :
    FLModule.StrictShortExact A E B where
  ι := f
  π := g
  inj := hf_inj
  surj := hg_surj
  exact := by
    have hle : LinearMap.range f.toLinearMap ≤ LinearMap.ker g.toLinearMap := by
      rintro _ ⟨a, rfl⟩
      exact congrArg (fun w : FLModule.Hom A B => w.toLinearMap a) hgf
    have hlen_range : Module.length (@WittMod p ⟨hp.out⟩ k _ n) (LinearMap.range f.toLinearMap) =
        Module.length (@WittMod p ⟨hp.out⟩ k _ n) A.Carrier :=
      (LinearEquiv.ofInjective f.toLinearMap hf_inj).length_eq.symm
    have hlen_quot : Module.length (@WittMod p ⟨hp.out⟩ k _ n) (E.Carrier ⧸ LinearMap.ker g.toLinearMap) =
        Module.length (@WittMod p ⟨hp.out⟩ k _ n) B.Carrier :=
      (g.toLinearMap.quotKerEquivOfSurjective hg_surj).length_eq
    have hlen_ker : Module.length (@WittMod p ⟨hp.out⟩ k _ n) (LinearMap.ker g.toLinearMap) =
        Module.length (@WittMod p ⟨hp.out⟩ k _ n) A.Carrier := by
      have h1 := length_quotient_add_length (LinearMap.ker g.toLinearMap)
      rw [hlen_quot, hlen_eq, add_comm] at h1
      have hB_top : Module.length (@WittMod p ⟨hp.out⟩ k _ n) B.Carrier ≠ ⊤ :=
        Module.length_ne_top_iff.mpr hB
      have hE_top : Module.length (@WittMod p ⟨hp.out⟩ k _ n) E.Carrier ≠ ⊤ :=
        Module.length_ne_top_iff.mpr hE
      have hK_top : Module.length (@WittMod p ⟨hp.out⟩ k _ n) (LinearMap.ker g.toLinearMap) ≠ ⊤ :=
        Module.length_ne_top_iff.mpr (isFiniteLength_submodule hE _)
      have hA_top : Module.length (@WittMod p ⟨hp.out⟩ k _ n) A.Carrier ≠ ⊤ :=
        Module.length_ne_top_iff.mpr hA
      have hnat := congrArg ENat.toNat h1
      rw [ENat.toNat_add hK_top hB_top, ENat.toNat_add hA_top hB_top] at hnat
      rw [← ENat.natCast_toNat hK_top, ← ENat.natCast_toNat hA_top]
      congr 1; omega
    -- Now `range f ≤ ker g` with equal finite lengths, so `range f = ker g`.
    let incl : (LinearMap.range f.toLinearMap) →ₗ[@WittMod p ⟨hp.out⟩ k _ n] (LinearMap.ker g.toLinearMap) :=
      Submodule.inclusion hle
    have hbij : Function.Bijective incl :=
      bijective_of_injective_length (isFiniteLength_submodule hE _) incl
        (Submodule.inclusion_injective hle) (by rw [hlen_range, hlen_ker])
    apply le_antisymm hle
    intro x hx
    obtain ⟨⟨y, hy⟩, hyx⟩ := hbij.2 ⟨x, hx⟩
    have : y = x := congrArg Subtype.val hyx
    rwa [← this]
  strict_ι i := FLModule.Hom.isStrict_wittMod (p := p) hperf hn hA hE f i
  strict_π i := by
    have hst := FLModule.Hom.isStrict_wittMod (p := p) hperf hn hE hB g i
    rw [LinearMap.range_eq_top.mpr hg_surj, inf_top_eq] at hst
    exact hst

end CyclicDevissageAndLength

/-! ============================================================================================
## Section 4: General Full Faithfulness via Galois Descent & Concrete Nonzero Examples
============================================================================================ -/

section GeneralFullFaithfulness

variable {p : ℕ} [hp : ThePrime p]

/-- **General Unramified Fullness & `Ext^1`-Injectivity Definitions (no `HasTorsionRankOneDevissage`):**
Works over any commutative ring `R`, Frobenius `σ`, and period target `P : FLPeriodTarget R σ q Γ`. -/
def TcrisHom.UnramIsGaloisEquiv {R : Type*} [CommRing R] {σ : R →+* R} {q : ℕ}
    {Γ : Type*} [Group Γ] {M N : FLModule R σ q} (P : FLPeriodTarget R σ q Γ)
    (α : TcrisHom N P →+ TcrisHom M P) : Prop :=
  ∀ (g : Γ) (t : TcrisHom N P),
    α (TcrisHom.galAction N P g t) = TcrisHom.galAction M P g (α t)

def TcrisHom.UnramGaloisSplits {R : Type*} [CommRing R] {σ : R →+* R} {q : ℕ}
    {Γ : Type*} [Group Γ] {A E B : FLModule R σ q} (P : FLPeriodTarget R σ q Γ)
    (S : FLModule.StrictShortExact A E B) : Prop :=
  ∃ τ : TcrisHom E P →+ TcrisHom B P,
    TcrisHom.UnramIsGaloisEquiv P τ ∧
    ∀ f : TcrisHom B P, τ (TcrisHom.map P S.π f) = f

def TcrisHom.UnramExt1Injective.{u, v, w, wP} {R : Type u} [CommRing R] {σ : R →+* R} {q : ℕ}
    {Γ : Type w} [Group Γ] (P : FLPeriodTarget.{u, w, wP} R σ q Γ)
    (M A : FLModule.{u, v} R σ q) : Prop :=
  ∀ (E : FLModule.{u, v} R σ q) (S : FLModule.StrictShortExact A E M),
    TcrisHom.UnramGaloisSplits P S → S.Splits

def TcrisHom.UnramIsFullOn {R : Type*} [CommRing R] {σ : R →+* R} {q : ℕ}
    {Γ : Type*} [Group Γ] (P : FLPeriodTarget R σ q Γ)
    (M N : FLModule R σ q) : Prop :=
  ∀ α : TcrisHom N P →+ TcrisHom M P,
    TcrisHom.UnramIsGaloisEquiv P α →
    ∃ u : FLModule.Hom M N, TcrisHom.map P u = α

/-- **General 5-Lemma / Pullback Fullness Propagation on the Target (no `HasTorsionRankOneDevissage`):**
Given any strict short exact sequence `S : StrictShortExact A E B` over `(R, σ, q)` such that
`0 → TcrisHom B P → TcrisHom E P → TcrisHom A P → 0` is exact, if `UnramIsFullOn P M A`,
`UnramIsFullOn P M B`, and `UnramExt1Injective P M A` hold, then `UnramIsFullOn P M E` holds. -/
theorem TcrisHom.unram_full_of_strictShortExact_right.{u, v, w, wP}
    {R : Type u} [CommRing R] {σ : R →+* R} {q : ℕ} {Γ : Type w} [Group Γ]
    (P : FLPeriodTarget.{u, w, wP} R σ q Γ)
    {M A E B : FLModule.{u, v} R σ q}
    (S : FLModule.StrictShortExact A E B)
    (hSE_exact : ∀ g : TcrisHom E P, TcrisHom.map P S.ι g = 0 ↔ ∃ h : TcrisHom B P, TcrisHom.map P S.π h = g)
    (hSE_surj : Function.Surjective (TcrisHom.map P S.ι))
    (hFullA : TcrisHom.UnramIsFullOn P M A)
    (hFullB : TcrisHom.UnramIsFullOn P M B)
    (hExt1 : TcrisHom.UnramExt1Injective P M A) :
    TcrisHom.UnramIsFullOn P M E := by
  intro α hαG
  -- Step 1: Restrict `α` along `T(S.π)` to get `uB : Hom M B` with `T(uB) = α ∘ T(S.π)`.
  let αB : TcrisHom B P →+ TcrisHom M P := α.comp (TcrisHom.map P S.π)
  have hαBG : TcrisHom.UnramIsGaloisEquiv P αB := fun g t => by
    change α (TcrisHom.map P S.π (TcrisHom.galAction B P g t)) =
      TcrisHom.galAction M P g (α (TcrisHom.map P S.π t))
    rw [TcrisHom.map_galAction, hαG]
  obtain ⟨uB, huB⟩ := hFullB αB hαBG
  -- Step 2: Pull back `S` along `uB` to obtain `S' : StrictShortExact A (pullback S uB) M`.
  let S' := FLModule.pullback_strictShortExact S uB
  let fE : FLModule.Hom (FLModule.pullback S uB) E := FLModule.pullbackFst S uB
  -- Step 3: Show `S'` is Galois-split via `α`.
  -- Every `t ∈ TcrisHom (pullback S uB) P` restricts along `S'.ι` to `fA ∈ TcrisHom A P`;
  -- lift `fA` to `tE ∈ TcrisHom E P` with `T(S.ι) tE = fA`, then `t - T(fE) tE` vanishes on `S'.ι`.
  -- Construct `τ : TcrisHom (pullback S uB) P →+ TcrisHom M P` directly:
  -- For `t ∈ TcrisHom (pullback) P`, `t - T(fE)(tE) = T(S'.π)(tM)` for a unique `tM ∈ TcrisHom M P`,
  -- and set `τ(t) = α(tE) + tM`.
  have hS'_inj : Function.Injective (TcrisHom.map P S'.π) := by
    intro f₁ f₂ h
    ext m
    obtain ⟨z, rfl⟩ := S'.surj m
    exact congrArg (fun t : TcrisHom (FLModule.pullback S uB) P => t.toLinearMap z) h
  have hS'_ker : ∀ t : TcrisHom (FLModule.pullback S uB) P,
      TcrisHom.map P S'.ι t = 0 → ∃ tM : TcrisHom M P, TcrisHom.map P S'.π tM = t := by
    intro t ht0
    have hker : LinearMap.range S'.ι.toLinearMap ≤ LinearMap.ker t.toLinearMap := by
      rintro _ ⟨a, rfl⟩
      exact congrArg (fun f : TcrisHom A P => f.toLinearMap a) ht0
    let hLin : M.Carrier →ₗ[R] P.Carrier :=
      { toFun := fun m => t.toLinearMap (S'.surj m).choose
        map_add' := fun m₁ m₂ => by
          have hd : (S'.surj (m₁ + m₂)).choose - ((S'.surj m₁).choose + (S'.surj m₂).choose) ∈
              LinearMap.range S'.ι.toLinearMap := by
            rw [S'.exact, LinearMap.mem_ker, map_sub, map_add, (S'.surj _).choose_spec,
              (S'.surj _).choose_spec, (S'.surj _).choose_spec, sub_self]
          have h := LinearMap.mem_ker.mp (hker hd)
          rw [map_sub, map_add, sub_eq_zero] at h; exact h
        map_smul' := fun c m => by
          have hd : (S'.surj (c • m)).choose - c • (S'.surj m).choose ∈
              LinearMap.range S'.ι.toLinearMap := by
            rw [S'.exact, LinearMap.mem_ker, map_sub, map_smul, (S'.surj _).choose_spec,
              (S'.surj _).choose_spec, sub_self]
          have h := LinearMap.mem_ker.mp (hker hd)
          rw [map_sub, map_smul, sub_eq_zero] at h; exact h }
    have hhLin_π : ∀ z : (FLModule.pullback S uB).Carrier, hLin (S'.π.toLinearMap z) = t.toLinearMap z := fun z => by
      have hd : (S'.surj (S'.π.toLinearMap z)).choose - z ∈ LinearMap.range S'.ι.toLinearMap := by
        rw [S'.exact, LinearMap.mem_ker, map_sub, (S'.surj _).choose_spec, sub_self]
      have h := LinearMap.mem_ker.mp (hker hd)
      rw [map_sub, sub_eq_zero] at h; exact h
    let tM : TcrisHom M P :=
      { toLinearMap := hLin
        map_fil := fun i hi => by
          rintro _ ⟨m, hm, rfl⟩
          rw [← S'.strict_π i] at hm
          rcases hm with ⟨z, hz, rfl⟩
          rw [hhLin_π z]; exact t.map_fil i hi ⟨z, hz, rfl⟩
        comm_divFrob := fun i hi m => by
          have hm : m.1 ∈ Submodule.map S'.π.toLinearMap ((FLModule.pullback S uB).fil i) := by
            rw [S'.strict_π i]; exact m.2
          rcases hm with ⟨z, hz, hzm⟩
          have hm_eq : m = ⟨S'.π.toLinearMap z, S'.π.map_fil i ⟨z, hz, rfl⟩⟩ := Subtype.ext hzm.symm
          conv_lhs => rw [hm_eq, ← S'.π.comm_divFrob i ⟨z, hz⟩]
          rw [hhLin_π ((FLModule.pullback S uB).divFrob i ⟨z, hz⟩)]
          have hsub : (⟨hLin m.1, by rw [← hzm, hhLin_π z]; exact t.map_fil i hi ⟨z, hz, rfl⟩⟩ : P.fil i) =
              ⟨t.toLinearMap z, t.map_fil i hi ⟨z, hz, rfl⟩⟩ :=
            Subtype.ext ((congrArg hLin hzm.symm).trans (hhLin_π z))
          change t.toLinearMap ((FLModule.pullback S uB).divFrob i ⟨z, hz⟩) = P.divFrob i hi _
          rw [t.comm_divFrob i hi ⟨z, hz⟩]; congr 1; exact hsub.symm }
    exact ⟨tM, by ext z; exact hhLin_π z⟩
  have hcomp_ι : FLModule.Hom.comp fE S'.ι = S.ι := FLModule.Hom.ext fun _ => rfl
  have hcomp_π : FLModule.Hom.comp S.π fE = FLModule.Hom.comp uB S'.π := FLModule.Hom.ext fun z => z.2
  -- For any `t : TcrisHom (pullback S uB) P`, `∃ tE tM, t = T(fE) tE + T(S'.π) tM`, and `α(tE) + tM` is well-defined.
  have hdecomp : ∀ t : TcrisHom (FLModule.pullback S uB) P,
      ∃ (tE : TcrisHom E P) (tM : TcrisHom M P),
        TcrisHom.map P fE tE + TcrisHom.map P S'.π tM = t := by
    intro t
    obtain ⟨tE, htE⟩ := hSE_surj (TcrisHom.map P S'.ι t)
    have hdiff0 : TcrisHom.map P S'.ι (t - TcrisHom.map P fE tE) = 0 := by
      rw [map_sub, ← TcrisHom.map_comp, hcomp_ι, htE, sub_self]
    obtain ⟨tM, htM⟩ := hS'_ker (t - TcrisHom.map P fE tE) hdiff0
    exact ⟨tE, tM, by rw [htM]; abel⟩
  have hwell : ∀ (tE₁ tE₂ : TcrisHom E P) (tM₁ tM₂ : TcrisHom M P),
      TcrisHom.map P fE tE₁ + TcrisHom.map P S'.π tM₁ =
        TcrisHom.map P fE tE₂ + TcrisHom.map P S'.π tM₂ →
      α tE₁ + tM₁ = α tE₂ + tM₂ := by
    intro tE₁ tE₂ tM₁ tM₂ heq
    have hι0 : TcrisHom.map P S.ι (tE₁ - tE₂) = 0 := by
      have h1 : TcrisHom.map P S'.ι (TcrisHom.map P fE (tE₁ - tE₂)) =
          TcrisHom.map P S'.ι (TcrisHom.map P S'.π (tM₂ - tM₁)) := by
        congr 1
        rw [map_sub, map_sub]
        have hsub : TcrisHom.map P fE tE₁ - TcrisHom.map P fE tE₂ =
            TcrisHom.map P S'.π tM₂ - TcrisHom.map P S'.π tM₁ := by
          calc TcrisHom.map P fE tE₁ - TcrisHom.map P fE tE₂
              = (TcrisHom.map P fE tE₁ + TcrisHom.map P S'.π tM₁) -
                  TcrisHom.map P fE tE₂ - TcrisHom.map P S'.π tM₁ := by abel
            _ = (TcrisHom.map P fE tE₂ + TcrisHom.map P S'.π tM₂) -
                  TcrisHom.map P fE tE₂ - TcrisHom.map P S'.π tM₁ := by rw [heq]
            _ = TcrisHom.map P S'.π tM₂ - TcrisHom.map P S'.π tM₁ := by abel
        exact hsub
      have hR0 : TcrisHom.map P S'.ι (TcrisHom.map P S'.π (tM₂ - tM₁)) = 0 := by
        ext a
        have h0 : S'.π.toLinearMap (S'.ι.toLinearMap a) = 0 :=
          LinearMap.mem_ker.mp (S'.exact ▸ ⟨a, rfl⟩)
        change (tM₂ - tM₁).toLinearMap (S'.π.toLinearMap (S'.ι.toLinearMap a)) = 0
        rw [h0, map_zero]
      rw [← TcrisHom.map_comp, hcomp_ι, hR0] at h1
      exact h1
    obtain ⟨tB, htB⟩ := (hSE_exact (tE₁ - tE₂)).mp hι0
    have hM_eq : tM₂ - tM₁ = TcrisHom.map P uB tB := by
      apply hS'_inj
      rw [← TcrisHom.map_comp, ← hcomp_π, TcrisHom.map_comp, htB, map_sub, map_sub]
      calc TcrisHom.map P S'.π tM₂ - TcrisHom.map P S'.π tM₁
          = (TcrisHom.map P fE tE₂ + TcrisHom.map P S'.π tM₂) -
              TcrisHom.map P fE tE₂ - TcrisHom.map P S'.π tM₁ := by abel
        _ = (TcrisHom.map P fE tE₁ + TcrisHom.map P S'.π tM₁) -
              TcrisHom.map P fE tE₂ - TcrisHom.map P S'.π tM₁ := by rw [heq]
        _ = TcrisHom.map P fE tE₁ - TcrisHom.map P fE tE₂ := by abel
    have hα_diff : α tE₁ - α tE₂ = TcrisHom.map P uB tB := by
      rw [← map_sub, ← htB, huB]; rfl
    have hcomb : α tE₁ - α tE₂ = tM₂ - tM₁ := hα_diff.trans hM_eq.symm
    exact eq_of_sub_eq_zero (by
      calc (α tE₁ + tM₁) - (α tE₂ + tM₂) = (α tE₁ - α tE₂) - (tM₂ - tM₁) := by abel
        _ = 0 := sub_eq_zero.mpr hcomb)
  have hgal_add : ∀ {X : FLModule R σ q} (g : Γ) (t₁ t₂ : TcrisHom X P),
      TcrisHom.galAction X P g (t₁ + t₂) = TcrisHom.galAction X P g t₁ + TcrisHom.galAction X P g t₂ := by
    intro X g t₁ t₂; ext x
    change P.galAct g (t₁.toLinearMap x + t₂.toLinearMap x) =
      P.galAct g (t₁.toLinearMap x) + P.galAct g (t₂.toLinearMap x)
    exact map_add (P.galAct g) _ _
  have hgal_sub : ∀ {X : FLModule R σ q} (g : Γ) (t₁ t₂ : TcrisHom X P),
      TcrisHom.galAction X P g (t₁ - t₂) = TcrisHom.galAction X P g t₁ - TcrisHom.galAction X P g t₂ :=
    fun g t₁ t₂ => eq_sub_of_add_eq (by rw [← hgal_add, sub_add_cancel])
  let τ : TcrisHom (FLModule.pullback S uB) P →+ TcrisHom M P :=
    { toFun := fun t => α (hdecomp t).choose + (hdecomp t).choose_spec.choose
      map_zero' := by
        have h := hwell (hdecomp 0).choose 0 (hdecomp 0).choose_spec.choose 0
          (by rw [(hdecomp 0).choose_spec.choose_spec, map_zero, map_zero, add_zero])
        simpa [map_zero] using h
      map_add' := fun t₁ t₂ => by
        have h := hwell (hdecomp (t₁ + t₂)).choose ((hdecomp t₁).choose + (hdecomp t₂).choose)
          (hdecomp (t₁ + t₂)).choose_spec.choose
          ((hdecomp t₁).choose_spec.choose + (hdecomp t₂).choose_spec.choose)
          (by
            rw [(hdecomp (t₁ + t₂)).choose_spec.choose_spec, map_add, map_add]
            have h1 := (hdecomp t₁).choose_spec.choose_spec
            have h2 := (hdecomp t₂).choose_spec.choose_spec
            calc t₁ + t₂
                = (TcrisHom.map P fE (hdecomp t₁).choose + TcrisHom.map P S'.π (hdecomp t₁).choose_spec.choose) +
                  (TcrisHom.map P fE (hdecomp t₂).choose + TcrisHom.map P S'.π (hdecomp t₂).choose_spec.choose) := by
                    rw [h1, h2]
              _ = (TcrisHom.map P fE (hdecomp t₁).choose + TcrisHom.map P fE (hdecomp t₂).choose) +
                  (TcrisHom.map P S'.π (hdecomp t₁).choose_spec.choose + TcrisHom.map P S'.π (hdecomp t₂).choose_spec.choose) := by
                    abel)
        rw [h, map_add]; abel }
  have hτ_gal : TcrisHom.UnramIsGaloisEquiv P τ := fun g t => by
    have h := hwell (hdecomp (TcrisHom.galAction _ P g t)).choose
      (TcrisHom.galAction E P g (hdecomp t).choose)
      (hdecomp (TcrisHom.galAction _ P g t)).choose_spec.choose
      (TcrisHom.galAction M P g (hdecomp t).choose_spec.choose)
      (by
        rw [(hdecomp _).choose_spec.choose_spec, TcrisHom.map_galAction, TcrisHom.map_galAction,
          ← hgal_add, (hdecomp t).choose_spec.choose_spec])
    change α (hdecomp (TcrisHom.galAction _ P g t)).choose +
        (hdecomp (TcrisHom.galAction _ P g t)).choose_spec.choose =
      TcrisHom.galAction M P g (α (hdecomp t).choose + (hdecomp t).choose_spec.choose)
    rw [h, hαG, hgal_add]
  have hτ_ret : ∀ tM : TcrisHom M P, τ (TcrisHom.map P S'.π tM) = tM := fun tM => by
    have h := hwell (hdecomp (TcrisHom.map P S'.π tM)).choose 0
      (hdecomp (TcrisHom.map P S'.π tM)).choose_spec.choose tM
      (by rw [(hdecomp _).choose_spec.choose_spec, map_zero, zero_add])
    change α (hdecomp (TcrisHom.map P S'.π tM)).choose + (hdecomp (TcrisHom.map P S'.π tM)).choose_spec.choose = tM
    simpa [map_zero] using h
  -- Step 4: By `hExt1`, `S'` splits in `FLModule`, yielding `u₀ = fE ∘ s : Hom M E` with `S.π ∘ u₀ = uB`.
  obtain ⟨s, hs⟩ := hExt1 (FLModule.pullback S uB) S' ⟨τ, hτ_gal, hτ_ret⟩
  let u₀ : FLModule.Hom M E := FLModule.Hom.comp fE s
  -- Step 5: `α - T(u₀)` vanishes on `im(T(S.π))`, hence factors through `T(S.ι)` as `αA : T(A) → T(M)`.
  have hdiff_π : ∀ tB : TcrisHom B P, (α - TcrisHom.map P u₀) (TcrisHom.map P S.π tB) = 0 := fun tB => by
    change α (TcrisHom.map P S.π tB) - TcrisHom.map P u₀ (TcrisHom.map P S.π tB) = 0
    have h1 : FLModule.Hom.comp S.π u₀ = uB := by
      calc FLModule.Hom.comp S.π (FLModule.Hom.comp fE s)
          = FLModule.Hom.comp (FLModule.Hom.comp S.π fE) s := FLModule.Hom.ext fun _ => rfl
        _ = FLModule.Hom.comp (FLModule.Hom.comp uB S'.π) s := by rw [hcomp_π]
        _ = FLModule.Hom.comp uB (FLModule.Hom.comp S'.π s) := FLModule.Hom.ext fun _ => rfl
        _ = FLModule.Hom.comp uB (FLModule.Hom.id M) := by rw [hs]
        _ = uB := FLModule.Hom.ext fun _ => rfl
    rw [← TcrisHom.map_comp, h1, huB]
    exact sub_self _
  let αA : TcrisHom A P →+ TcrisHom M P :=
    { toFun := fun tA => (α - TcrisHom.map P u₀) (hSE_surj tA).choose
      map_zero' := by
        have h0 : TcrisHom.map P S.ι (hSE_surj 0).choose = 0 := (hSE_surj 0).choose_spec
        obtain ⟨tB, htB⟩ := (hSE_exact _).mp h0
        rw [← htB]; exact hdiff_π tB
      map_add' := fun tA₁ tA₂ => by
        have h0 : TcrisHom.map P S.ι ((hSE_surj (tA₁ + tA₂)).choose -
            ((hSE_surj tA₁).choose + (hSE_surj tA₂).choose)) = 0 := by
          rw [map_sub, map_add, (hSE_surj _).choose_spec, (hSE_surj _).choose_spec,
            (hSE_surj _).choose_spec, sub_self]
        obtain ⟨tB, htB⟩ := (hSE_exact _).mp h0
        have h := hdiff_π tB
        rw [htB, map_sub, map_add, sub_eq_zero] at h
        exact h }
  have hαA_spec : ∀ tE : TcrisHom E P, αA (TcrisHom.map P S.ι tE) = (α - TcrisHom.map P u₀) tE := fun tE => by
    have h0 : TcrisHom.map P S.ι ((hSE_surj (TcrisHom.map P S.ι tE)).choose - tE) = 0 := by
      rw [map_sub, (hSE_surj _).choose_spec, sub_self]
    obtain ⟨tB, htB⟩ := (hSE_exact _).mp h0
    have h := hdiff_π tB
    rw [htB, map_sub, sub_eq_zero] at h
    exact h
  have hαAG : TcrisHom.UnramIsGaloisEquiv P αA := fun g tA => by
    obtain ⟨tE, rfl⟩ := hSE_surj tA
    rw [← TcrisHom.map_galAction, hαA_spec, hαA_spec]
    change α (TcrisHom.galAction E P g tE) - TcrisHom.map P u₀ (TcrisHom.galAction E P g tE) =
      TcrisHom.galAction M P g (α tE - TcrisHom.map P u₀ tE)
    rw [hαG, TcrisHom.map_galAction, hgal_sub]
  obtain ⟨uA, huA⟩ := hFullA αA hαAG
  -- Step 6: `u = u₀ + S.ι ∘ uA` satisfies `T(u) = α`.
  refine ⟨FLModule.Hom.add u₀ (FLModule.Hom.comp S.ι uA), ?_⟩
  ext tE m
  have h1 : TcrisHom.map P (FLModule.Hom.add u₀ (FLModule.Hom.comp S.ι uA)) tE =
      TcrisHom.map P u₀ tE + TcrisHom.map P uA (TcrisHom.map P S.ι tE) := by
    ext x
    change tE.toLinearMap (u₀.toLinearMap x + S.ι.toLinearMap (uA.toLinearMap x)) =
      tE.toLinearMap (u₀.toLinearMap x) + tE.toLinearMap (S.ι.toLinearMap (uA.toLinearMap x))
    exact map_add tE.toLinearMap _ _
  rw [h1, huA, hαA_spec]
  change (TcrisHom.map P u₀ tE + (α tE - TcrisHom.map P u₀ tE)).toLinearMap m = (α tE).toLinearMap m
  rw [add_sub_cancel]

/-- **Helper: In a field `k` of characteristic `p`, `x ^ p = x ↔ ∃ m : Fin p, (m.val : k) = x`:**
(Every root of `X^p - X` in a characteristic-`p` field lies in the prime subfield `𝔽_p`.) -/
lemma eq_natCast_of_pow_prime_eq_self {k : Type*} [Field k] [CharP k p]
    (x : k) (hx : x ^ p = x) : ∃ m : Fin p, (m.val : k) = x := by
  classical
  have : Fact p.Prime := ⟨hp.out⟩
  let P : Polynomial k := Polynomial.X ^ p - Polynomial.X
  have hP_ne : P ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun f : Polynomial k => f.coeff p) h0
    simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow, ite_true, Polynomial.coeff_X,
      Polynomial.coeff_zero] at hcoeff
    have hp1 : p ≠ 1 := hp.out.ne_one
    simp only [hp1.symm, ↓reduceIte, sub_zero, one_ne_zero] at hcoeff
  have hdeg : P.natDegree ≤ p := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · exact Polynomial.natDegree_X_pow_le p
    · exact le_trans Polynomial.natDegree_X_le hp.out.one_lt.le
  -- The `p` distinct elements `(m.val : k)` for `m : Fin p` are all roots of `P`.
  let S : Finset k := Finset.univ.image (fun m : Fin p => (m.val : k))
  have hinj : Function.Injective (fun m : Fin p => (m.val : k)) := fun m₁ m₂ h => by
    have hz : ZMod.castHom dvd_rfl k (m₁.val : ZMod p) = ZMod.castHom dvd_rfl k (m₂.val : ZMod p) := by
      simpa only [map_natCast] using h
    have hzm : (m₁.val : ZMod p) = (m₂.val : ZMod p) :=
      RingHom.injective (ZMod.castHom dvd_rfl k) hz
    have hval := congrArg ZMod.val hzm
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt m₁.isLt, Nat.mod_eq_of_lt m₂.isLt] at hval
    exact Fin.ext hval
  have hScard : S.card = p := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hSsub : S ⊆ P.roots.toFinset := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨m, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
    have hpow : ((m.val : k) ^ p) = (m.val : k) := by
      have : ((m.val : ZMod p) ^ p : ZMod p) = (m.val : ZMod p) := ZMod.pow_card _
      have hc := congrArg (ZMod.castHom dvd_rfl k) this
      simpa only [map_pow, map_natCast] using hc
    rw [hpow, sub_self]
  have hS_eq : S = P.roots.toFinset := by
    refine Finset.eq_of_subset_of_card_le hSsub ?_
    calc P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ ≤ p := hdeg
      _ = S.card := hScard.symm
  have hx_mem : x ∈ P.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
    simp [P, hx]
  rw [← hS_eq] at hx_mem
  rcases Finset.mem_image.mp hx_mem with ⟨m, _, hm⟩
  exact ⟨m, hm⟩

/-- **Full Faithfulness on `FLModule.rankOneUnit` over `(WittMod p k 1, WittMod.frob)`:**
For any perfect field `k` of char `p`, `ι : k →+* OFlat`, `r < p - 1`, `u : (WittMod p k 1)ˣ`,
and `M = FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p r hr u`,
`TcrisHom.map (AcrisModUnramTarget ι 1 ψ hfix) : FLModule.Hom M M → (TcrisHom M P →+ TcrisHom M P)`
is bijective. -/
theorem TcrisHom.full_faithful_rankOneUnit_self
    {k : Type*} [Field k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p)) (r : ℕ) (hr : r < p - 1)
    (u : (@WittMod p ⟨hp.out⟩ k _ 1)ˣ)
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p) (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x) :
    letI : Fact p.Prime := ⟨hp.out⟩
    let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
    let M := FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p r hr u
    Function.Bijective (TcrisHom.map P (M := M) (N := M)) := by
  have : Fact p.Prime := ⟨hp.out⟩
  let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
  let M := FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p r hr u
  let eq1 : WittMod p k 1 ≃+* k := WittMod.equivModOne p hperf
  obtain ⟨_, _, ⟨eZp⟩, _⟩ :=
    TcrisHom.exists_linearEquiv_rankOneUnit_zpModOne (p := p) hperf ι r hr u ψ hfix
  -- Pick generator `gen = eZp.symm 1` of `TcrisHom M P`.
  let gen : TcrisHom M P := eZp.symm (1 : ZpMod p 1)
  have hgen_ord : ∀ m : ℕ, m • gen = 0 ↔ p ∣ m := by
    intro m
    rw [← eZp.map_eq_zero_iff, map_nsmul, AddEquiv.apply_symm_apply, nsmul_eq_mul, mul_one]
    change (m : ZpMod p 1) = 0 ↔ p ∣ m
    rw [show (m : ZpMod p 1) = Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ 1}) (m : ℤ_[p]) from rfl,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, pow_one]
    constructor
    · rintro ⟨q, hq⟩
      have h0 : PadicInt.toZModPow (p := p) 1 (m : ℤ_[p]) = 0 := by
        rw [hq, map_mul, map_natCast, show (p : ZMod (p ^ 1)) = 0 from by
          rw [pow_one]; exact ZMod.natCast_self p, zero_mul]
      rw [map_natCast] at h0
      have hdvd : p ^ 1 ∣ m := (ZMod.natCast_eq_zero_iff m (p ^ 1)).mp h0
      simpa [pow_one] using hdvd
    · rintro ⟨q, rfl⟩
      exact ⟨(q : ℤ_[p]), by push_cast; rfl⟩
  have hhom_nat : ∀ v : FLModule.Hom M M, ∃ m : Fin p,
      ∀ x : WittMod p k 1, v.toLinearMap x = (m.val : WittMod p k 1) * x := by
    intro v
    set c : WittMod p k 1 := v.toLinearMap 1
    have hc_frob : WittMod.frob p k 1 c = c := by
      have hcomm := v.comm_divFrob r ⟨1, by simp [M, FLModule.rankOneUnit]⟩
      have h1 : M.divFrob r ⟨1, by simp [M, FLModule.rankOneUnit]⟩ = u.val := by
        simp [M, FLModule.rankOneUnit]
      have h2 : M.divFrob r ⟨c, v.map_fil r ⟨1, by simp [M, FLModule.rankOneUnit], rfl⟩⟩ =
          u.val * WittMod.frob p k 1 c := by
        simp [M, FLModule.rankOneUnit]
      rw [h1, h2] at hcomm
      have hv_u : v.toLinearMap u.val = u.val * c := by
        have h := map_smul v.toLinearMap u.val (1 : WittMod p k 1)
        simpa [smul_eq_mul, mul_one, c] using h
      rw [hv_u] at hcomm
      calc WittMod.frob p k 1 c = u.inv * (u.val * WittMod.frob p k 1 c) := by
            rw [← mul_assoc, u.inv_val, one_mul]
        _ = u.inv * (u.val * c) := by rw [hcomm]
        _ = c := by rw [← mul_assoc, u.inv_val, one_mul]
    have hpow : (eq1 c) ^ p = eq1 c := by
      rw [← frobenius_def, ← WittMod.equivModOne_frob p hperf c, hc_frob]
    obtain ⟨m, hm⟩ := eq_natCast_of_pow_prime_eq_self (p := p) (eq1 c) hpow
    have hcm : c = (m.val : WittMod p k 1) := by
      apply eq1.injective
      rw [map_natCast, hm]
    refine ⟨m, fun x => ?_⟩
    have hx := map_smul v.toLinearMap x (1 : WittMod p k 1)
    simpa [smul_eq_mul, mul_one, c, hcm, mul_comm] using hx
  -- Build scalar multiplication FL endomorphism `m • id` for any `m : ℕ`.
  let smulEnd (m : ℕ) : FLModule.Hom M M :=
    { toLinearMap := (m : WittMod p k 1) • LinearMap.id
      map_fil := fun i => by
        rintro _ ⟨x, hx, rfl⟩
        exact Submodule.smul_mem _ _ hx
      comm_divFrob := fun i x => by
        change (m : WittMod p k 1) * M.divFrob i x = M.divFrob i ((m : WittMod p k 1) • x)
        rw [map_smulₛₗ, map_natCast, smul_eq_mul] }
  have hsmulEnd_map : ∀ (m : ℕ) (t : TcrisHom M P),
      TcrisHom.map P (smulEnd m) t = m • t := fun m t => by
    ext x
    change t.toLinearMap ((m : WittMod p k 1) • x) = (m • t).toLinearMap x
    rw [Nat.cast_smul_eq_nsmul, map_nsmul]
    induction m with
    | zero => simp; rfl
    | succ k ih => rw [succ_nsmul, succ_nsmul, ih]; rfl
  constructor
  · -- Injectivity:
    intro v₁ v₂ h
    obtain ⟨m₁, hm₁⟩ := hhom_nat v₁
    obtain ⟨m₂, hm₂⟩ := hhom_nat v₂
    have hv₁ : v₁ = smulEnd m₁.val := FLModule.Hom.ext fun x => hm₁ x
    have hv₂ : v₂ = smulEnd m₂.val := FLModule.Hom.ext fun x => hm₂ x
    rw [hv₁, hv₂] at h ⊢
    have hg : m₁.val • gen = m₂.val • gen := by
      have := congrArg (fun F : TcrisHom M P →+ TcrisHom M P => F gen) h
      rwa [hsmulEnd_map, hsmulEnd_map] at this
    have hmeq : m₁ = m₂ := by
      rcases le_total m₁.val m₂.val with hle | hle
      · have h0 : (m₂.val - m₁.val) • gen = 0 := by
          rw [sub_nsmul _ hle, hg, add_neg_cancel]
        have hdvd : p ∣ (m₂.val - m₁.val) := (hgen_ord _).mp h0
        have hlt : m₂.val - m₁.val < p := by omega
        have hsub0 : m₂.val - m₁.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
        exact Fin.ext (by omega)
      · have h0 : (m₁.val - m₂.val) • gen = 0 := by
          rw [sub_nsmul _ hle, hg, add_neg_cancel]
        have hdvd : p ∣ (m₁.val - m₂.val) := (hgen_ord _).mp h0
        have hlt : m₁.val - m₂.val < p := by omega
        have hsub0 : m₁.val - m₂.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
        exact Fin.ext (by omega)
    rw [hmeq]
  · -- Surjectivity:
    intro α
    -- `eZp (α gen)` is in `ZpMod p 1`, hence `= m • 1` for some `m : ℕ` (via `PadicInt.toZModPow 1`).
    obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {(p : ℤ_[p]) ^ 1}) (eZp (α gen))
    let m : ℕ := (PadicInt.toZModPow (p := p) 1 c).val
    have hcm : Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ 1}) (m : ℤ_[p]) = eZp (α gen) := by
      rw [← hc, Ideal.Quotient.eq, ← PadicInt.ker_toZModPow (p := p) 1, RingHom.mem_ker,
        map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
    have hα_gen : α gen = m • gen := by
      apply eZp.injective
      rw [map_nsmul, AddEquiv.apply_symm_apply, nsmul_eq_mul, mul_one]
      exact hcm.symm
    refine ⟨smulEnd m, ?_⟩
    ext t x
    -- Every `t : TcrisHom M P` is `k • gen` for some `k : ℕ`.
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {(p : ℤ_[p]) ^ 1}) (eZp t)
    let kNat : ℕ := (PadicInt.toZModPow (p := p) 1 a).val
    have ht_eq : t = kNat • gen := by
      apply eZp.injective
      rw [map_nsmul, AddEquiv.apply_symm_apply, nsmul_eq_mul, mul_one]
      change eZp t = Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ 1}) (kNat : ℤ_[p])
      rw [← ha, Ideal.Quotient.eq, ← PadicInt.ker_toZModPow (p := p) 1, RingHom.mem_ker,
        map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
    rw [hsmulEnd_map, ht_eq, map_nsmul, hα_gen, ← mul_nsmul, ← mul_nsmul, mul_comm]

/-- **Full Faithfulness on Finite Direct Sums `FLModule.pi (fun _ : Fin d => rankOneUnit ...)`:**
For any `d : ℕ` and `L = FLModule.pi (fun _ : Fin d => FLModule.rankOneUnit (WittMod p k 1) ... r hr u)`,
`TcrisHom.map (AcrisModUnramTarget ι 1 ψ hfix) : FLModule.Hom L L → (TcrisHom L P →+ TcrisHom L P)`
is bijective. -/
theorem TcrisHom.full_faithful_pi_rankOneUnit_self
    {k : Type*} [Field k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p)) (d : ℕ) (r : ℕ) (hr : r < p - 1)
    (u : (@WittMod p ⟨hp.out⟩ k _ 1)ˣ)
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p) (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x) :
    letI : Fact p.Prime := ⟨hp.out⟩
    let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
    let M := FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p r hr u
    let L := FLModule.pi (fun _ : Fin d => M)
    Function.Bijective (TcrisHom.map P (M := L) (N := L)) := by
  have : Fact p.Prime := ⟨hp.out⟩
  let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
  let M := FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p r hr u
  let L := FLModule.pi (fun _ : Fin d => M)
  have h1 := TcrisHom.full_faithful_rankOneUnit_self (p := p) hperf ι r hr u ψ hfix
  -- Coordinate injections `inl j : Hom M L` and projections `proj j : Hom L M`.
  let inl (j : Fin d) : FLModule.Hom M L :=
    { toLinearMap :=
        { toFun := fun x => Pi.single j x
          map_add' := fun x y => funext fun m => by
            change (Pi.single j (x + y) : Fin d → M.Carrier) m =
              (Pi.single j x : Fin d → M.Carrier) m + (Pi.single j y : Fin d → M.Carrier) m
            by_cases h : m = j <;> simp [h]
          map_smul' := fun c x => funext fun m => by
            change (Pi.single j (c * x) : Fin d → M.Carrier) m =
              c * (Pi.single j x : Fin d → M.Carrier) m
            by_cases h : m = j <;> simp [h] }
      map_fil := fun i => by
        rintro _ ⟨x, hx, rfl⟩ m _
        by_cases hmj : m = j
        · subst hmj; simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.single_eq_same]; exact hx
        · simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.single_eq_of_ne hmj]; exact (M.fil i).zero_mem
      comm_divFrob := fun i x => by
        funext m
        by_cases hmj : m = j
        · subst hmj
          simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.single_eq_same]
          change M.divFrob i x = M.divFrob i ⟨(Pi.single m x.1 : Fin d → M.Carrier) m, _⟩
          congr 1; exact Subtype.ext (by simp)
        · simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.single_eq_of_ne hmj]
          change 0 = M.divFrob i ⟨(Pi.single j x.1 : Fin d → M.Carrier) m, _⟩
          have h0 : (⟨(Pi.single j x.1 : Fin d → M.Carrier) m, by simp [hmj]⟩ : M.fil i) = 0 :=
            Subtype.ext (by simp [hmj])
          rw [h0, map_zero] }
  let proj (j : Fin d) : FLModule.Hom L M :=
    { toLinearMap := LinearMap.proj j
      map_fil := fun i => by rintro _ ⟨v, hv, rfl⟩; exact hv j trivial
      comm_divFrob := fun _ _ => rfl }
  have hpi_sum : ∀ v : Fin d → M.Carrier, v = ∑ j : Fin d, (inl j).toLinearMap (v j) := fun v =>
    funext fun m => by
      change v m = (∑ j : Fin d, (Pi.single j (v j) : Fin d → M.Carrier)) m
      rw [Finset.sum_apply]; simp [Pi.single_apply]
  constructor
  · -- Injectivity: test `(proj i) ∘ v ∘ (inl j)` for all `i, j : Fin d`.
    intro v₁ v₂ h
    have hentry : ∀ i j : Fin d,
        FLModule.Hom.comp (proj i) (FLModule.Hom.comp v₁ (inl j)) =
          FLModule.Hom.comp (proj i) (FLModule.Hom.comp v₂ (inl j)) := fun i j => by
      apply h1.1
      ext t x
      have hcomp1 : TcrisHom.map P (FLModule.Hom.comp (proj i) (FLModule.Hom.comp v₁ (inl j))) t =
          TcrisHom.map P (inl j) (TcrisHom.map P v₁ (TcrisHom.map P (proj i) t)) := by ext y; rfl
      have hcomp2 : TcrisHom.map P (FLModule.Hom.comp (proj i) (FLModule.Hom.comp v₂ (inl j))) t =
          TcrisHom.map P (inl j) (TcrisHom.map P v₂ (TcrisHom.map P (proj i) t)) := by ext y; rfl
      rw [hcomp1, hcomp2, h]
    apply FLModule.Hom.ext
    intro v
    funext i
    have hv_sum : v = ∑ j : Fin d, (inl j).toLinearMap (v j) := hpi_sum v
    conv_lhs => rw [hv_sum, map_sum]
    conv_rhs => rw [hv_sum, map_sum]
    simp only [Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact congrArg (fun w : FLModule.Hom M M => w.toLinearMap (v j)) (hentry i j)
  · -- Surjectivity: for each `i, j : Fin d`, lift `T(inl j) ∘ α ∘ T(proj i)` via `h1.2`.
    intro α
    let αEntry (i j : Fin d) : TcrisHom M P →+ TcrisHom M P :=
      (TcrisHom.map P (inl j)).comp (α.comp (TcrisHom.map P (proj i)))
    let uEntry (i j : Fin d) : FLModule.Hom M M := (h1.2 (αEntry i j)).choose
    have huEntry : ∀ i j : Fin d, TcrisHom.map P (uEntry i j) = αEntry i j :=
      fun i j => (h1.2 (αEntry i j)).choose_spec
    let U : FLModule.Hom L L :=
      { toLinearMap :=
          { toFun := fun v i => ∑ j : Fin d, (uEntry i j).toLinearMap (v j)
            map_add' := fun v w => funext fun i => by
              change ∑ j : Fin d, (uEntry i j).toLinearMap (v j + w j) =
                (∑ j : Fin d, (uEntry i j).toLinearMap (v j)) + ∑ j : Fin d, (uEntry i j).toLinearMap (w j)
              simp only [map_add, Finset.sum_add_distrib]
            map_smul' := fun c v => funext fun i => by
              change ∑ j : Fin d, (uEntry i j).toLinearMap (c • v j) =
                c • ∑ j : Fin d, (uEntry i j).toLinearMap (v j)
              simp only [map_smul, Finset.smul_sum] }
        map_fil := fun k => by
          rintro _ ⟨v, hv, rfl⟩ i _
          change ∑ j : Fin d, (uEntry i j).toLinearMap (v j) ∈ M.fil k
          exact Submodule.sum_mem _ fun j _ => (uEntry i j).map_fil k ⟨v j, hv j trivial, rfl⟩
        comm_divFrob := fun k v => by
          funext i
          change ∑ j : Fin d, (uEntry i j).toLinearMap (M.divFrob k ⟨v.1 j, v.2 j trivial⟩) =
            M.divFrob k ⟨∑ j : Fin d, (uEntry i j).toLinearMap (v.1 j), _⟩
          have hsum : (⟨∑ j : Fin d, (uEntry i j).toLinearMap (v.1 j),
                Submodule.sum_mem _ fun j _ => (uEntry i j).map_fil k ⟨v.1 j, v.2 j trivial, rfl⟩⟩ : M.fil k) =
              ∑ j : Fin d, ⟨(uEntry i j).toLinearMap (v.1 j),
                (uEntry i j).map_fil k ⟨v.1 j, v.2 j trivial, rfl⟩⟩ := by
            apply Subtype.ext; simp
          rw [hsum, map_sum]
          refine Finset.sum_congr rfl fun j _ => (uEntry i j).comm_divFrob k ⟨v.1 j, v.2 j trivial⟩ }
    refine ⟨U, ?_⟩
    ext t v
    -- Decompose `t = ∑ i, T(proj i) (T(inl i) t)` and `v = ∑ j, inl j (v j)`.
    have ht_sum : t = ∑ i : Fin d, TcrisHom.map P (proj i) (TcrisHom.map P (inl i) t) := by
      ext w
      have hw : w = ∑ i : Fin d, (inl i).toLinearMap (w i) := hpi_sum w
      conv_lhs => rw [hw, map_sum]
      change ∑ i : Fin d, t.toLinearMap ((inl i).toLinearMap (w i)) =
        (∑ i : Fin d, TcrisHom.map P (proj i) (TcrisHom.map P (inl i) t)).toLinearMap w
      have hsum_eval : ∀ (S : Finset (Fin d)) (F : Fin d → TcrisHom L P),
          (∑ i ∈ S, F i).toLinearMap w = ∑ i ∈ S, (F i).toLinearMap w := by
        intro S F
        induction S using Finset.cons_induction with
        | empty => rfl
        | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons]; exact congrArg (_ + ·) ih
      rw [hsum_eval]
      rfl
    have hv_sum : v = ∑ j : Fin d, (inl j).toLinearMap (v j) := hpi_sum v
    conv_rhs => rw [ht_sum, map_sum]
    have hsum_eval : ∀ (S : Finset (Fin d)) (F : Fin d → TcrisHom L P),
        (∑ i ∈ S, F i).toLinearMap v = ∑ i ∈ S, (F i).toLinearMap v := by
      intro S F
      induction S using Finset.cons_induction with
      | empty => rfl
      | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons]; exact congrArg (_ + ·) ih
    rw [hsum_eval]
    have hLHS : (TcrisHom.map P U t).toLinearMap v =
        ∑ i : Fin d, ∑ j : Fin d, (TcrisHom.map P (uEntry i j) (TcrisHom.map P (inl i) t)).toLinearMap (v j) := by
      change t.toLinearMap (U.toLinearMap v) = _
      have hUv : U.toLinearMap v = ∑ i : Fin d, (inl i).toLinearMap (∑ j : Fin d, (uEntry i j).toLinearMap (v j)) :=
        hpi_sum (U.toLinearMap v)
      rw [hUv, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum, map_sum]
      rfl
    rw [hLHS]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [hv_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [huEntry i j]
    rfl

end GeneralFullFaithfulness

/-! ============================================================================================
## Section 5: Concrete Nonzero Examples (Rank-Two Counterexample & `f = 2` GaloisField)
============================================================================================ -/

section RegressionTheorems

variable {p : ℕ} [hp : ThePrime p]

/-- **Norm Surjectivity on `GaloisField p 2`:**
Every unit `u : (ZMod p)ˣ` is the norm `lam ^ (p + 1)` of some unit `lam : (GaloisField p 2)ˣ`.
Proof: `(GaloisField p 2)ˣ` is cyclic of order `p^2 - 1 = (p - 1)(p + 1)`, so the image of
`x ↦ x^(p+1)` in `(ZMod p)ˣ` has kernel of size `≤ p + 1` and hence image of size `≥ p - 1 = card (ZMod p)ˣ`. -/
theorem exists_norm_eq_galoisField_two (u : (ZMod p)ˣ) :
    haveI : Fact p.Prime := ⟨hp.out⟩
    ∃ lam : (GaloisField p 2)ˣ,
      lam.val ^ (p + 1) = algebraMap (ZMod p) (GaloisField p 2) u.val := by
  classical
  have : Fact p.Prime := ⟨hp.out⟩
  let k' := GaloisField p 2
  letI : Fintype k' := Fintype.ofFinite k'
  have hcard : Fintype.card k' = p ^ 2 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p 2 (by decide)
  have hcard_units : Fintype.card k'ˣ = p ^ 2 - 1 := by
    rw [Fintype.card_units, hcard]
  -- Define the norm hom `N : k'ˣ →* k'ˣ`, `x ↦ x ^ (p + 1)`.
  let N : k'ˣ →* k'ˣ := powMonoidHom (p + 1)
  -- For every `x : k'ˣ`, `(x ^ (p + 1))^p = x ^ (p^2 + p) = x ^ (p + 1)`, so `N x` lies in `ZMod p`.
  have hN_pow : ∀ x : k'ˣ, (N x).val ^ p = (N x).val := fun x => by
    have hcard_x : x.val ^ (p ^ 2) = x.val := by
      have hx_ord : x ^ (p ^ 2 - 1) = 1 := by
        rw [← hcard_units]; exact pow_card_eq_one
      have h1 : x.val ^ (p ^ 2 - 1) = 1 := by
        simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hx_ord
      have hp2_ge : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.out.pos
      calc x.val ^ (p ^ 2) = x.val ^ ((p ^ 2 - 1) + 1) := by rw [Nat.sub_add_cancel hp2_ge]
        _ = x.val ^ (p ^ 2 - 1) * x.val := pow_succ _ _
        _ = x.val := by rw [h1, one_mul]
    change (x.val ^ (p + 1)) ^ p = x.val ^ (p + 1)
    rw [← pow_mul, show (p + 1) * p = p ^ 2 + p by ring, pow_add, hcard_x, ← _root_.pow_succ']
  -- Size of `ker N` is at most `p + 1` (roots of `X^(p+1) - 1` in the field `k'`).
  have hker_le : Fintype.card (MonoidHom.ker N) ≤ p + 1 := by
    let Q : Polynomial k' := Polynomial.X ^ (p + 1) - 1
    have hQ_ne : Q ≠ 0 := by
      intro h0
      have hc := congrArg (fun f : Polynomial k' => f.coeff (p + 1)) h0
      simp [Q, Polynomial.coeff_one] at hc
    have hQ_deg : Q.natDegree ≤ p + 1 := by
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (Polynomial.natDegree_X_pow_le _) ?_)
      simp
    let f : MonoidHom.ker N → Q.roots.toFinset := fun x =>
      ⟨x.1.val, by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne, Polynomial.IsRoot.def]
        have hx : (x.1 : k'ˣ) ^ (p + 1) = 1 := x.2
        have hxv : x.1.val ^ (p + 1) = 1 := by
          rw [← Units.val_pow_eq_pow_val, hx, Units.val_one]
        simp [Q, hxv]⟩
    have hf_inj : Function.Injective f := fun x y h => by
      apply Subtype.ext; apply Units.ext
      exact congrArg Subtype.val h
    calc Fintype.card (MonoidHom.ker N) ≤ Fintype.card Q.roots.toFinset := Fintype.card_le_of_injective f hf_inj
      _ = Q.roots.toFinset.card := Fintype.card_coe _
      _ ≤ Q.roots.card := Multiset.toFinset_card_le _
      _ ≤ Q.natDegree := Polynomial.card_roots' Q
      _ ≤ p + 1 := hQ_deg
  -- By first isomorphism theorem, `card (range N) * card (ker N) = p^2 - 1 = (p - 1) * (p + 1)`.
  have hmul_card : Fintype.card (MonoidHom.range N) * Fintype.card (MonoidHom.ker N) = p ^ 2 - 1 := by
    have h1 := Subgroup.card_mul_index (MonoidHom.ker N)
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard_units] at h1
    have heq : (MonoidHom.ker N).index = Fintype.card (MonoidHom.range N) := by
      rw [Subgroup.index_eq_card]
      exact (Nat.card_congr (QuotientGroup.quotientKerEquivRange N).toEquiv).trans Nat.card_eq_fintype_card
    rw [heq, mul_comm] at h1
    exact h1
  -- Meanwhile `range N ⊆ image (Units.map (algebraMap (ZMod p) k'))` which has size `p - 1`.
  let emb : (ZMod p)ˣ →* k'ˣ := Units.map (algebraMap (ZMod p) k').toMonoidHom
  have hemb_inj : Function.Injective emb := fun a b h => by
    apply Units.ext
    exact (algebraMap (ZMod p) k').injective (congrArg Units.val h)
  have hrange_sub : ∀ y ∈ MonoidHom.range N, y ∈ MonoidHom.range emb := by
    rintro y ⟨x, rfl⟩
    obtain ⟨m, hm⟩ := eq_natCast_of_pow_prime_eq_self (p := p) (N x).val (hN_pow x)
    have hm_ne : (m.val : ZMod p) ≠ 0 := by
      intro h0
      have h1 : (m.val : k') = 0 := by
        have := congrArg (algebraMap (ZMod p) k') h0
        simpa using this
      rw [hm] at h1
      exact (N x).ne_zero h1
    let u0 : (ZMod p)ˣ := Units.mk0 (m.val : ZMod p) hm_ne
    refine ⟨u0, ?_⟩
    apply Units.ext
    change algebraMap (ZMod p) k' (m.val : ZMod p) = (N x).val
    simpa using hm
  have hrange_card_le : Fintype.card (MonoidHom.range N) ≤ p - 1 := by
    have h1 : Fintype.card (MonoidHom.range N) ≤ Fintype.card (MonoidHom.range emb) :=
      Fintype.card_le_of_injective
        (fun y : MonoidHom.range N => (⟨y.1, hrange_sub y.1 y.2⟩ : MonoidHom.range emb))
        (fun _ _ h => Subtype.ext (congrArg (Subtype.val : MonoidHom.range emb → k'ˣ) h))
    have h2 : Fintype.card (MonoidHom.range emb) = p - 1 := by
      rw [← Nat.card_eq_fintype_card,
        Nat.card_congr (Equiv.ofBijective (fun a : (ZMod p)ˣ => (⟨emb a, a, rfl⟩ : MonoidHom.range emb))
          ⟨fun _ _ h => hemb_inj (congrArg Subtype.val h), fun ⟨_, a, ha⟩ => ⟨a, Subtype.ext ha⟩⟩).symm,
        Nat.card_eq_fintype_card, Fintype.card_units, ZMod.card]
    exact h1.trans_eq h2
  have hrange_ge : p - 1 ≤ Fintype.card (MonoidHom.range N) := by
    have hfact : p ^ 2 - 1 = (p - 1) * (p + 1) := by
      have hp1 : 1 ≤ p := hp.out.one_le
      zify [hp1, show 1 ≤ p ^ 2 from Nat.one_le_pow 2 p hp.out.pos]
      ring
    have hle : (p - 1) * (p + 1) ≤ Fintype.card (MonoidHom.range N) * (p + 1) := by
      calc (p - 1) * (p + 1) = p ^ 2 - 1 := hfact.symm
        _ = Fintype.card (MonoidHom.range N) * Fintype.card (MonoidHom.ker N) := hmul_card.symm
        _ ≤ Fintype.card (MonoidHom.range N) * (p + 1) := Nat.mul_le_mul_left _ hker_le
    exact Nat.le_of_mul_le_mul_right hle (by omega)
  have hrange_eq : MonoidHom.range N = MonoidHom.range emb := by
    have hle_sub : MonoidHom.range N ≤ MonoidHom.range emb := hrange_sub
    have hcard_eq : Fintype.card (MonoidHom.range N) = Fintype.card (MonoidHom.range emb) := by
      have h2 : Fintype.card (MonoidHom.range emb) = p - 1 := by
        rw [← Nat.card_eq_fintype_card,
          Nat.card_congr (Equiv.ofBijective (fun a : (ZMod p)ˣ => (⟨emb a, a, rfl⟩ : MonoidHom.range emb))
            ⟨fun _ _ h => hemb_inj (congrArg Subtype.val h), fun ⟨_, a, ha⟩ => ⟨a, Subtype.ext ha⟩⟩).symm,
          Nat.card_eq_fintype_card, Fintype.card_units, ZMod.card]
      omega
    exact Subgroup.eq_of_le_of_card_ge hle_sub
      (by rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]; omega)
  have hu_mem : emb u ∈ MonoidHom.range N := by rw [hrange_eq]; exact ⟨u, rfl⟩
  rcases hu_mem with ⟨lam, hlam⟩
  exact ⟨lam, by simpa [N, emb, Units.val_pow_eq_pow_val] using congrArg Units.val hlam⟩

/-- **Concrete Example 1 (Rank-Two Counterexample):**
For `2 < p`, any unit `u : (ZMod p)ˣ` with `u ≠ 1`, let `a : ℤ_[p] := (u.val.val : ℤ_[p])`,
and let `ι' : GaloisField p 2 →+* OFlat` be fixed by `ψ : Γ →* Gp p`. Then:
1. The rank-two counterexample `FLModule.irredRankTwoModP hp2 a ha_unit` fails
   `HasTorsionRankOneDevissage n` for every `n : ℕ`.
2. Its cyclic model `M₀ = FLModule.cyclicSimple (ZMod p) 2 _ (fun _ => 0) _ u`
   splits over `GaloisField p 2` into a 2-fold direct sum of `FLModule.rankOneUnit` modules.
3. `M₀` satisfies `HasCyclicSimpleDevissage`, enjoys exactness of `TcrisHom`
   on every strict short exact sequence with quotient `M₀`, satisfies the exact cardinality/length
   formula `Nat.card (TcrisHom M₀ P₁) = p ^ 2`, and enjoys bijective `TcrisHom.map` on its
   split base change over `GaloisField p 2`. -/
theorem regression_irredRankTwoModP_exact_splitting_and_full_faithful
    (hp2 : 2 < p) (u : (ZMod p)ˣ) (hu_ne_one : u.val ≠ 1)
    (ι' : @GaloisField p ⟨hp.out⟩ 2 →+* OFlat (p := p))
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p)
    (hfix' : ∀ (g : Γ) (x : @GaloisField p ⟨hp.out⟩ 2), ψ g • ι' x = ι' x) :
    haveI : Fact p.Prime := ⟨hp.out⟩
    let a : ℤ_[p] := (u.val.val : ℤ_[p])
    have ha_unit : IsUnit (Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ 1}) a) := by
      refine isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ 1}) (u.inv.val : ℤ_[p]), ?_⟩
      rw [← map_mul, ← map_one (Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ 1})),
        Ideal.Quotient.eq, ← PadicInt.ker_toZModPow (p := p) 1]
      change PadicInt.toZModPow (p := p) 1 (a * (u.inv.val : ℤ_[p]) - 1) = 0
      rw [map_sub, map_mul, map_one, map_natCast, map_natCast]
      have h1 : ((u.val.val : ZMod (p ^ 1)) * (u.inv.val : ZMod (p ^ 1))) = 1 := by
        have hz : ((u.val.val : ZMod p) * (u.inv.val : ZMod p)) = 1 := by
          rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; exact u.val_inv
        have hcast := congrArg (ZMod.castHom (show p ^ 1 ∣ p by rw [pow_one]) (ZMod (p ^ 1))) hz
        simpa only [map_mul, map_natCast, map_one] using hcast
      rw [h1, sub_self]
    let k' := GaloisField p 2
    let ι : ZMod p →+* OFlat (p := p) := ι'.comp (algebraMap (ZMod p) k')
    have hfix : ∀ (g : Γ) (x : ZMod p), ψ g • ι x = ι x := fun g x => hfix' g (algebraMap (ZMod p) k' x)
    let hperf : Function.Surjective (frobenius (ZMod p) p) :=
      Finite.surjective_of_injective (frobenius_inj (ZMod p) p)
    let hperf' : Function.Surjective (frobenius k' p) :=
      Finite.surjective_of_injective (frobenius_inj k' p)
    let hr0 : 0 < p - 1 := by omega
    let M₀ := FLModule.cyclicSimple (p := p) (ZMod p) 2 (by omega) (fun _ => 0) (fun _ => hr0) u
    let M₀W := FLModule.cyclicSimpleWittModOne (p := p) (ZMod p) hperf 2 (by omega) (fun _ => 0) (fun _ => hr0) u
    (∀ n : ℕ, ¬ FLModule.HasTorsionRankOneDevissage (p := p) n (FLModule.irredRankTwoModP (p := p) hp2 a ha_unit)) ∧
    (∃ lam : k'ˣ, Nonempty (FLModule.Iso
      (M₀.baseChange k' (frobenius k' p) (fun c => by simp only [frobenius_def, ← map_pow, ZMod.pow_card]))
      (FLModule.pi fun _ : Fin 2 => FLModule.rankOneUnit k' (frobenius k' p) p 0 hr0 lam))) ∧
    FLModule.HasCyclicSimpleDevissage (p := p) hperf M₀W ∧
    Nat.card (TcrisHom M₀W (AcrisModUnramTarget (p := p) ι 1 ψ hfix)) = p ^ 2 ∧
    (∃ lamW : (WittMod p k' 1)ˣ,
      Function.Bijective (TcrisHom.map (AcrisModUnramTarget (p := p) ι' 1 ψ hfix')
        (M := FLModule.pi fun _ : Fin 2 => FLModule.rankOneUnit (WittMod p k' 1) (WittMod.frob p k' 1) p 0 hr0 lamW)
        (N := FLModule.pi fun _ : Fin 2 => FLModule.rankOneUnit (WittMod p k' 1) (WittMod.frob p k' 1) p 0 hr0 lamW))) := by
  classical
  have : Fact p.Prime := ⟨hp.out⟩
  let a : ℤ_[p] := (u.val.val : ℤ_[p])
  have ha_unit : IsUnit (Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ 1}) a) := by
    refine isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ 1}) (u.inv.val : ℤ_[p]), ?_⟩
    rw [← map_mul, ← map_one (Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ 1})),
      Ideal.Quotient.eq, ← PadicInt.ker_toZModPow (p := p) 1]
    change PadicInt.toZModPow (p := p) 1 (a * (u.inv.val : ℤ_[p]) - 1) = 0
    rw [map_sub, map_mul, map_one, map_natCast, map_natCast]
    have h1 : ((u.val.val : ZMod (p ^ 1)) * (u.inv.val : ZMod (p ^ 1))) = 1 := by
      have hz : ((u.val.val : ZMod p) * (u.inv.val : ZMod p)) = 1 := by
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; exact u.val_inv
      have hcast := congrArg (ZMod.castHom (show p ^ 1 ∣ p by rw [pow_one]) (ZMod (p ^ 1))) hz
      simpa only [map_mul, map_natCast, map_one] using hcast
    rw [h1, sub_self]
  have ha_ne_one : Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ 1}) a ≠ 1 := by
    intro h1
    have hmem : a - 1 ∈ RingHom.ker (PadicInt.toZModPow (p := p) 1) := by
      rw [PadicInt.ker_toZModPow (p := p) 1]; exact Ideal.Quotient.eq.mp h1
    rw [RingHom.mem_ker, map_sub, map_one, map_natCast, sub_eq_zero] at hmem
    have hz : (u.val.val : ZMod p) = 1 := by
      have hcast := congrArg (ZMod.castHom (show p ∣ p ^ 1 by rw [pow_one]) (ZMod p)) hmem
      simpa only [map_natCast, map_one] using hcast
    rw [ZMod.natCast_zmod_val] at hz
    exact hu_ne_one hz
  let k' := GaloisField p 2
  letI : Fintype k' := Fintype.ofFinite k'
  let ι : ZMod p →+* OFlat (p := p) := ι'.comp (algebraMap (ZMod p) k')
  have hfix : ∀ (g : Γ) (x : ZMod p), ψ g • ι x = ι x := fun g x => hfix' g (algebraMap (ZMod p) k' x)
  let hperf : Function.Surjective (frobenius (ZMod p) p) :=
    Finite.surjective_of_injective (frobenius_inj (ZMod p) p)
  let hperf' : Function.Surjective (frobenius k' p) :=
    Finite.surjective_of_injective (frobenius_inj k' p)
  have hr0 : 0 < p - 1 := by omega
  -- Construct norm root `lam : k'ˣ` with `lam ^ (p + 1) = u` and Moore-invertible `α : Fin 2 → k'`.
  obtain ⟨lam, hlam⟩ := exists_norm_eq_galoisField_two (p := p) u
  have hcard : Fintype.card k' = p ^ 2 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p 2 (by decide)
  have hgt : p < Fintype.card k' := by
    rw [hcard, sq]; exact lt_mul_of_one_lt_right hp.out.pos hp.out.one_lt
  obtain ⟨θ, hθ⟩ := exists_frobenius_ne_self_of_card_gt (p := p) (k := k') hgt
  let α : Fin 2 → k' := ![1, θ]
  have hα_fix : ∀ m : Fin 2, (α m) ^ (p ^ 2) = α m := fun m => by
    by_cases h0 : α m = 0
    · rw [h0, zero_pow (pow_ne_zero 2 hp.out.ne_zero)]
    · let uα : k'ˣ := Units.mk0 (α m) h0
      have h1 : uα ^ (p ^ 2 - 1) = 1 := by
        have hc : Fintype.card k'ˣ = p ^ 2 - 1 := by rw [Fintype.card_units, hcard]
        rw [← hc]; exact pow_card_eq_one
      have h1v : (α m) ^ (p ^ 2 - 1) = 1 := by
        simpa [uα, Units.val_pow_eq_pow_val] using congrArg Units.val h1
      calc (α m) ^ (p ^ 2) = (α m) ^ ((p ^ 2 - 1) + 1) := by
            rw [Nat.sub_add_cancel (Nat.one_le_pow 2 p hp.out.pos)]
        _ = (α m) ^ (p ^ 2 - 1) * α m := pow_succ _ _
        _ = α m := by rw [h1v, one_mul]
  have hMoore : IsUnit (Matrix.of fun (j m : Fin 2) => (α m) ^ (p ^ j.val)).det := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, α, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero,
      Fin.val_one, pow_zero, pow_one, one_pow, one_mul, mul_one]
    exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hθ)
  have hgeom2 : geomPowSum p 2 = p + 1 := by simp [geomPowSum, add_comm]
  have hlam' : lam.val ^ geomPowSum p 2 = algebraMap (ZMod p) k' u.val := by
    rwa [hgeom2]
  let lamW : (WittMod p k' 1)ˣ := Units.map (WittMod.equivModOne p hperf').symm.toMonoidHom lam
  refine ⟨fun n => FLModule.not_hasTorsionRankOneDevissage_irredRankTwoModP hp2 a ha_unit ha_ne_one n,
    ⟨lam, ⟨FLModule.cyclicSimple_baseChange_iso_pi_rankOneUnit (p := p) 2 (by omega) 0 hr0 u
      lam hlam' α hα_fix hMoore⟩⟩,
    FLModule.HasCyclicSimpleDevissage.cyclicSimple _ 2 (by omega) (fun _ => 0) (fun _ => hr0) u
      ⟨FLModule.Hom.id _, FLModule.Hom.id _, FLModule.Hom.ext (fun _ => rfl), FLModule.Hom.ext (fun _ => rfl)⟩,
    TcrisHom.card_cyclicSimple_of_splitting (p := p) hperf hperf' ι' ψ hfix' 2 (by omega) 0 hr0 u
      lam hlam' α hα_fix hMoore,
    ⟨lamW, TcrisHom.full_faithful_pi_rankOneUnit_self (p := p) hperf' ι' 2 0 hr0 lamW ψ hfix'⟩⟩

/-- **Concrete Example 2 (Nontrivial `f = 2` `GaloisField p 2` Cyclic Simple Module):**
For any prime `p`, `d ≥ 1`, any weights `r : Fin d → ℕ` with `r j < p - 1`, any unit
`u : (GaloisField p 2)ˣ`, and any `ι : GaloisField p 2 →+* OFlat` fixed by `ψ : Γ →* Gp p`:
1. `WittMod.frob p (GaloisField p 2) 1` is nontrivial (`≠ RingHom.id _`).
2. `M = FLModule.cyclicSimpleWittModOne (GaloisField p 2) hperf d hd r hr u` is a nontrivial
   `FLModule` of `WittMod`-length `d` satisfying `HasCyclicSimpleDevissage`.
3. For every strict short exact sequence `0 → A → E → M → 0`,
   `TcrisHom.map (AcrisModUnramTarget ι 1 ψ hfix) S.ι` is surjective. -/
theorem regression_galoisField_f2_cyclicSimple_exact
    (d : ℕ) (hd : 0 < d) (r : Fin d → ℕ) (hr : ∀ j : Fin d, r j < p - 1)
    (u : (@GaloisField p ⟨hp.out⟩ 2)ˣ)
    (ι : @GaloisField p ⟨hp.out⟩ 2 →+* OFlat (p := p))
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p)
    (hfix : ∀ (g : Γ) (x : @GaloisField p ⟨hp.out⟩ 2), ψ g • ι x = ι x) :
    haveI : Fact p.Prime := ⟨hp.out⟩
    let k := GaloisField p 2
    let hperf : Function.Surjective (frobenius k p) :=
      Finite.surjective_of_injective (frobenius_inj k p)
    let M := FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r hr u
    WittMod.frob p k 1 ≠ RingHom.id (WittMod p k 1) ∧
    Nontrivial M.Carrier ∧
    FLModule.HasCyclicSimpleDevissage (p := p) hperf M ∧
    (∀ {A E : FLModule (WittMod p k 1) (WittMod.frob p k 1) p}
      (S : FLModule.StrictShortExact A E M),
      Function.Surjective (TcrisHom.map (AcrisModUnramTarget (p := p) ι 1 ψ hfix) S.ι)) := by
  have : Fact p.Prime := ⟨hp.out⟩
  let k := GaloisField p 2
  let hperf : Function.Surjective (frobenius k p) :=
    Finite.surjective_of_injective (frobenius_inj k p)
  let M := FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r hr u
  have hfrob_ne : WittMod.frob p k 1 ≠ RingHom.id (WittMod p k 1) :=
    (regression_unramified_wittMod_nontrivial_frob_and_tcris (p := p) (n := 1) (r := r ⟨0, hd⟩)
      le_rfl (hr ⟨0, hd⟩) ψ ι hfix).2.1
  have hne : Nontrivial M.Carrier :=
    ⟨⟨Pi.single ⟨0, hd⟩ (1 : k), (0 : Fin d → k), fun h => by
      have h0 : (1 : k) = 0 := by simpa using congrFun h ⟨0, hd⟩
      exact one_ne_zero h0⟩⟩
  have hdev : FLModule.HasCyclicSimpleDevissage (p := p) hperf M :=
    FLModule.HasCyclicSimpleDevissage.cyclicSimple M d hd r hr u
      ⟨FLModule.Hom.id M, FLModule.Hom.id M, FLModule.Hom.ext (fun _ => rfl), FLModule.Hom.ext (fun _ => rfl)⟩
  exact ⟨hfrob_ne, hne, hdev, fun S =>
    TcrisHom.map_surjective_of_cyclicSimple_modOne (p := p) hperf ι ψ hfix hd r hr u S⟩

end RegressionTheorems

end New.Congruences.FontaineLaffaille
