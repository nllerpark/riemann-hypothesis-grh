/-
Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
-/
import New.Congruences.FontaineLaffaille.CyclicTamePeriods
import New.Congruences.FontaineLaffaille.O3FiniteLevelRealization

/-!
# Mixed-weight `Ext¹`-injectivity for two cyclic objects over a finite field

Let `M` be a cyclic Fontaine–Laffaille object of period `d₁` and weights `r`, and `A` one of
period `d₂` and weights `s`, over a finite field `k`. The nodes of the weight grid are the pairs
`(j, l)`; a node is *bad* if `s l < r j` and *equal* if `s l = r j`, and the diagonal step is
`(j, l) ↦ (j + 1, l + 1)`.

* `sum_pow_twist_eq_ite` is the orthogonality of twisted power sums over the field with
  `p ^ d₂` elements.
* `TcrisHom.exists_teich_scale_eq_of_cyclic`: the periods of `A` form a line over that field,
  acting through Teichmüller representatives.
* `TcrisHom.cyclic_defect_eq_zero_of_chain`: for a Frobenius defect tuple with an equivariant
  period system, the eigen-projections of the system along the line of periods satisfy the
  hypotheses of the tame same-character chain obstruction; hence the defect vanishes at a bad
  node reached through a chain of equal nodes from a node with distinct weights.
* `FLModule.cyclicSimpleWittModOne_exists_cochain_of_no_equal_diagonal` and
  `FLModule.cyclicSimpleWittModOne_exists_cochain_of_hom_matrix_eq_zero` normalize a defect
  tuple by a coboundary so that it is supported at bad nodes: the first when no diagonal
  consists of equal nodes only, the second over a finite field when there is no nonzero
  morphism from the quotient to the kernel (in coordinates).
* `TcrisHom.unram_ext1Injective_CC_of_cochain` deduces the `Ext¹`-injectivity from such a
  normalization when all weights are at most `p - 3`. Its consequences are
  `TcrisHom.unram_ext1Injective_CC_of_hom_matrix_eq_zero`,
  `TcrisHom.unram_ext1Injective_CC_of_no_equal_diagonal`,
  `TcrisHom.unram_ext1Injective_CC_of_disjoint_weights`,
  `TcrisHom.unram_ext1Injective_CC_of_primitive_of_period_ne` and
  `TcrisHom.unram_ext1Injective_CC_of_not_shift`.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

namespace New.Congruences.FontaineLaffaille

open New New.Period New.Variety Ideal Submodule Module Nat Polynomial

universe u w

variable {p : ℕ} [hp : ThePrime p]

/-! ### Twisted power sums over a finite field -/

omit hp in
private lemma pow_add_one_lt_pow_cte (hp3 : 3 ≤ p) {d a : ℕ} (ha : a < d) :
    p ^ a + 1 < p ^ d := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  have h1 : p ^ a ≤ p ^ d' := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : 1 ≤ p ^ d' := Nat.one_le_pow _ _ (by omega)
  have h3 : p ^ d' * 3 ≤ p ^ d' * p := Nat.mul_le_mul_left _ hp3
  rw [pow_succ]
  omega

omit hp in
/-- Over a field with `p ^ d` elements, the `p`-th power of `x ^ (p ^ d - 1 - p ^ i)` is
`x ^ (p ^ d - 1 - p ^ i')` with `i'` the cyclic successor of `i`. -/
lemma pow_twist_pow_eq {K : Type*} [Field K] [Fintype K] (hp3 : 3 ≤ p)
    {d : ℕ} (hd : 0 < d) (hcard : Fintype.card K = p ^ d) (i : Fin d) (x : K) :
    (x ^ (p ^ d - 1 - p ^ i.val)) ^ p = x ^ (p ^ d - 1 - p ^ (finNext hd i).val) := by
  have hp0 : p ≠ 0 := by omega
  set a : ℕ := (finNext hd i).val with ha_def
  have ha_lt : a < d := (finNext hd i).isLt
  have hia := pow_add_one_lt_pow_cte hp3 i.isLt
  have haa := pow_add_one_lt_pow_cte hp3 ha_lt
  have hunit : ∀ x : K, x ≠ 0 → x ^ (p ^ d - 1) = 1 := fun x hx => by
    rw [← hcard]; exact FiniteField.pow_card_sub_one_eq_one x hx
  have hfrob : ∀ x : K, x ^ (p ^ d) = x := fun x => by
    rw [← hcard]; exact FiniteField.pow_card x
  have hnext : x ^ (p ^ (i.val + 1)) = x ^ (p ^ a) := by
    by_cases hi : i.val + 1 < d
    · have hval : a = i.val + 1 := Nat.mod_eq_of_lt hi
      rw [hval]
    · have hid : i.val + 1 = d := by have := i.isLt; omega
      have hval : a = 0 := by
        change (i.val + 1) % d = 0
        rw [hid, Nat.mod_self]
      rw [hval, hid, hfrob, pow_zero, pow_one]
  by_cases hx : x = 0
  · rw [hx, zero_pow (by omega), zero_pow hp0, zero_pow (by omega)]
  · have hz : x ^ (p ^ a) ≠ 0 := pow_ne_zero _ hx
    apply mul_right_cancel₀ hz
    have h1 : (x ^ (p ^ d - 1 - p ^ i.val)) ^ p * x ^ (p ^ a) = 1 := by
      rw [← hnext, ← pow_mul, ← pow_add, pow_succ]
      have hexp : (p ^ d - 1 - p ^ i.val) * p + p ^ i.val * p = (p ^ d - 1) * p := by
        rw [← Nat.add_mul]
        congr 1
        omega
      rw [hexp, pow_mul, hunit x hx, one_pow]
    have h2 : x ^ (p ^ d - 1 - p ^ a) * x ^ (p ^ a) = 1 := by
      rw [← pow_add]
      have hexp : p ^ d - 1 - p ^ a + p ^ a = p ^ d - 1 := by omega
      rw [hexp, hunit x hx]
    rw [h1, h2]

omit hp in
/-- **Orthogonality of twisted power sums.** Over a field `K` with `p ^ d` elements, the sum of
`(x ^ (p ^ d - 1 - p ^ i)) ^ p * x ^ (p ^ l)` over `x` is `-1` if `l` is the cyclic successor
of `i` and `0` otherwise. -/
lemma sum_pow_twist_eq_ite {K : Type*} [Field K] [Fintype K] [DecidableEq K] (hp3 : 3 ≤ p)
    {d : ℕ} (hd : 0 < d) (hcard : Fintype.card K = p ^ d) (i l : Fin d) :
    ∑ x : K, (x ^ (p ^ d - 1 - p ^ i.val)) ^ p * x ^ (p ^ l.val) =
      if l = finNext hd i then -1 else 0 := by
  have hp0 : p ≠ 0 := by omega
  set a : ℕ := (finNext hd i).val with ha_def
  have ha_lt : a < d := (finNext hd i).isLt
  have hia := pow_add_one_lt_pow_cte hp3 i.isLt
  have haa := pow_add_one_lt_pow_cte hp3 ha_lt
  have hla := pow_add_one_lt_pow_cte hp3 l.isLt
  have hunit : ∀ x : K, x ≠ 0 → x ^ (p ^ d - 1) = 1 := fun x hx => by
    rw [← hcard]; exact FiniteField.pow_card_sub_one_eq_one x hx
  have hfrob : ∀ x : K, x ^ (p ^ d) = x := fun x => by
    rw [← hcard]; exact FiniteField.pow_card x
  have hnext : ∀ x : K, x ^ (p ^ (i.val + 1)) = x ^ (p ^ a) := by
    intro x
    by_cases hi : i.val + 1 < d
    · have hval : a = i.val + 1 := Nat.mod_eq_of_lt hi
      rw [hval]
    · have hid : i.val + 1 = d := by have := i.isLt; omega
      have hval : a = 0 := by
        change (i.val + 1) % d = 0
        rw [hid, Nat.mod_self]
      rw [hval, hid, hfrob, pow_zero, pow_one]
  have hstep : ∀ x : K, (x ^ (p ^ d - 1 - p ^ i.val)) ^ p = x ^ (p ^ d - 1 - p ^ a) := by
    intro x
    by_cases hx : x = 0
    · rw [hx, zero_pow (by omega), zero_pow hp0, zero_pow (by omega)]
    · have hz : x ^ (p ^ a) ≠ 0 := pow_ne_zero _ hx
      apply mul_right_cancel₀ hz
      have h1 : (x ^ (p ^ d - 1 - p ^ i.val)) ^ p * x ^ (p ^ a) = 1 := by
        rw [← hnext x, ← pow_mul, ← pow_add, pow_succ]
        have hexp : (p ^ d - 1 - p ^ i.val) * p + p ^ i.val * p = (p ^ d - 1) * p := by
          rw [← Nat.add_mul]
          congr 1
          omega
        rw [hexp, pow_mul, hunit x hx, one_pow]
      have h2 : x ^ (p ^ d - 1 - p ^ a) * x ^ (p ^ a) = 1 := by
        rw [← pow_add]
        have hexp : p ^ d - 1 - p ^ a + p ^ a = p ^ d - 1 := by omega
        rw [hexp, hunit x hx]
      rw [h1, h2]
  have hsum : ∑ x : K, (x ^ (p ^ d - 1 - p ^ i.val)) ^ p * x ^ (p ^ l.val) =
      ∑ x : K, x ^ (p ^ d - 1 - p ^ a + p ^ l.val) :=
    Finset.sum_congr rfl fun x _ => by rw [hstep x, ← pow_add]
  rw [hsum]
  split_ifs with hl
  · have hla' : l.val = a := congrArg Fin.val hl
    have hexp : p ^ d - 1 - p ^ a + p ^ l.val = p ^ d - 1 := by rw [hla']; omega
    rw [hexp]
    have hterm : ∀ x : K, x ^ (p ^ d - 1) = 1 - if x = 0 then 1 else 0 := by
      intro x
      by_cases hx : x = 0
      · simp [hx, show p ^ d - 1 ≠ 0 by omega]
      · simp [hx, hunit x hx]
    rw [Finset.sum_congr rfl fun x _ => hterm x, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one, FiniteField.cast_card_eq_zero, zero_sub]
    simp
  · have hla' : l.val ≠ a := fun h => hl (Fin.ext h)
    have hpne : p ^ l.val ≠ p ^ a := fun h => hla' (Nat.pow_right_injective (by omega) h)
    rcases Nat.lt_or_gt_of_ne hpne with hlt | hgt
    · exact FiniteField.sum_pow_lt_card_sub_one K _ (by rw [hcard]; omega)
    · have hterm : ∀ x : K, x ^ (p ^ d - 1 - p ^ a + p ^ l.val) = x ^ (p ^ l.val - p ^ a) := by
        intro x
        by_cases hx : x = 0
        · rw [hx, zero_pow (by omega), zero_pow (by omega)]
        · have hexp : p ^ d - 1 - p ^ a + p ^ l.val = (p ^ d - 1) + (p ^ l.val - p ^ a) := by omega
          rw [hexp, pow_add, hunit x hx, one_mul]
      rw [Finset.sum_congr rfl fun x _ => hterm x]
      exact FiniteField.sum_pow_lt_card_sub_one K _ (by rw [hcard]; omega)

/-! ### The realization of a cyclic kernel is a line over the field with `p ^ d` elements -/

/-- **The periods of a cyclic object form a line.** Let `θ` embed the field with `p ^ d`
elements in the tilt and let `t₀` be a nonzero crystalline period of a cyclic object of period
`d` over a finite field. Every period `t` is a Teichmüller multiple of `t₀`: there is `x` with
`t e_l = [θ x ^ (p ^ l)] * t₀ e_l` for every basis vector. -/
theorem TcrisHom.exists_teich_scale_eq_of_cyclic
    {k : Type*} [Field k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p))
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p) (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    {d : ℕ} (hd : 0 < d) (s : Fin d → ℕ) (hs : ∀ l, s l < p - 1) (v : kˣ)
    (θ : @GaloisField p ⟨hp.out⟩ d →+* OFlat (p := p))
    (t₀ : TcrisHom (FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd s hs v)
      (AcrisModUnramTarget (p := p) ι 1 ψ hfix)) (ht₀ : t₀ ≠ 0)
    (t : TcrisHom (FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd s hs v)
      (AcrisModUnramTarget (p := p) ι 1 ψ hfix)) :
    ∃ x : @GaloisField p ⟨hp.out⟩ d, ∀ (l : Fin d) (τ : AcrisMod (p := p) 1),
      τ = t₀.toLinearMap (Pi.single l (1 : k) : Fin d → k) →
      t.toLinearMap (Pi.single l (1 : k) : Fin d → k) = AcrisMod.teich (θ x ^ (p ^ l.val)) * τ := by
  classical
  have : Fact p.Prime := ⟨hp.out⟩
  let K := GaloisField p d
  let M := FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd s hs v
  let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
  let _ : Fintype K := Fintype.ofFinite K
  have hcardK : Nat.card K = p ^ d := GaloisField.card p d hd.ne'
  have hfrobK : ∀ x : K, x ^ (p ^ d) = x := by
    intro x
    have h := FiniteField.pow_card x
    rwa [← Nat.card_eq_fintype_card, hcardK] at h
  have hθpow : ∀ x : K, θ x ^ (p ^ d) = θ x := fun x => by rw [← map_pow, hfrobK]
  have hperfK : Function.Surjective (frobenius K p) :=
    Finite.surjective_of_injective (frobenius_inj K p)
  have hstar : ∀ x : K, ∃ t' : TcrisHom M P, ∀ (l : Fin d) (τ : AcrisMod (p := p) 1),
      τ = t₀.toLinearMap (Pi.single l (1 : k) : Fin d → k) →
      t'.toLinearMap (Pi.single l (1 : k) : Fin d → k) =
        AcrisMod.teich (θ x ^ (p ^ l.val)) * τ :=
    fun x => TcrisHom.exists_cyclic_teich_scale hperf ι ψ hfix hd s hs v (θ x) (hθpow x) t₀
  choose star hstar_spec using hstar
  have hinj : Function.Injective star := by
    intro x y hxy
    by_contra hne
    let l₀ : Fin d := ⟨0, hd⟩
    let τ₀ : AcrisMod (p := p) 1 := t₀.toLinearMap (Pi.single l₀ (1 : k) : Fin d → k)
    have h1 := hstar_spec x l₀ τ₀ rfl
    have h2 := hstar_spec y l₀ τ₀ rfl
    rw [hxy] at h1
    have h3 : AcrisMod.teich (θ x) * τ₀ = AcrisMod.teich (θ y) * τ₀ := by
      have h4 := h1.symm.trans h2
      simp only [l₀, pow_zero, pow_one] at h4
      exact h4
    have h5 : (AcrisMod.teich (θ x) - AcrisMod.teich (θ y)) * τ₀ = 0 := by
      rw [sub_mul, h3, sub_self]
    have h6 : AcrisMod.teich (θ x) - AcrisMod.teich (θ y) =
        AcrisMod.ofWittMod (p := p) θ 1 ((WittMod.equivModOne p hperfK).symm (x - y)) := by
      rw [map_sub, map_sub, AcrisMod.ofWittMod_equivModOne_symm hperfK θ x,
        AcrisMod.ofWittMod_equivModOne_symm hperfK θ y]
    have hunit : IsUnit (AcrisMod.ofWittMod (p := p) θ 1
        ((WittMod.equivModOne p hperfK).symm (x - y))) :=
      ((IsUnit.mk0 (x - y) (sub_ne_zero.mpr hne)).map
        (WittMod.equivModOne p hperfK).symm).map (AcrisMod.ofWittMod (p := p) θ 1)
    rw [h6] at h5
    have hτ₀ : τ₀ = 0 := hunit.mul_right_eq_zero.mp h5
    apply ht₀
    have hmem : t₀.toLinearMap (Pi.single l₀ (1 : k)) ∈ P.fil (s l₀ + 1) := by
      change τ₀ ∈ P.fil (s l₀ + 1)
      rw [hτ₀]
      exact Submodule.zero_mem _
    have hall := TcrisHom.cyclic_apply_single_eq_zero_of_mem_fil_succ hperf hd s hs v P t₀ l₀ hmem
    exact TcrisHom.cyclic_ext hperf hd s hs v P t₀ 0 (fun l => (hall l).trans rfl)
  obtain ⟨hfinT, hcardT⟩ := TcrisHom.finite_and_natCard_cyclicSimple_modOne (p := p) hperf ι ψ
    hfix d hd s hs v
  have hbij : Function.Bijective star :=
    hinj.bijective_of_nat_card_le (by rw [hcardT, hcardK])
  obtain ⟨x, hx⟩ := hbij.surjective t
  exact ⟨x, fun l τ hτ => by rw [← hx]; exact hstar_spec x l τ hτ⟩

/-! ### Auxiliary identities for the eigen-projection -/

/-- The divided Frobenius of a Teichmüller combination. -/
lemma AcrisMod.divFrob_sum_teich_mul {r : ℕ} (hr : r ≤ p - 1) {X : Type*} [Fintype X]
    (μ : X → OFlat (p := p)) (y : X → AcrisMod (p := p) 1)
    (hy : ∀ x, y x ∈ AcrisMod.fil (p := p) 1 r)
    (hsum : ∑ x, AcrisMod.teich (μ x) * y x ∈ AcrisMod.fil (p := p) 1 r) :
    AcrisMod.divFrob (p := p) 1 r hr ⟨∑ x, AcrisMod.teich (μ x) * y x, hsum⟩ =
      ∑ x, AcrisMod.teich (μ x ^ p) * AcrisMod.divFrob (p := p) 1 r hr ⟨y x, hy x⟩ := by
  have hsub : (⟨∑ x, AcrisMod.teich (μ x) * y x, hsum⟩ :
      (AcrisMod.fil (p := p) 1 r).restrictScalars ℤ_[p]) =
      ∑ x, ⟨AcrisMod.teich (μ x) * y x, Ideal.mul_mem_left _ _ (hy x)⟩ := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
  rw [hsub, map_sum]
  exact Finset.sum_congr rfl fun x _ => AcrisMod.divFrob_teich_mul hr (μ x) (hy x)

/-- A crystalline period of a cyclic object is the combination of its values on the basis. -/
theorem TcrisHom.cyclic_apply_eq_sum
    {k : Type*} [Field k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    {d : ℕ} (hd : 0 < d) (s : Fin d → ℕ) (hs : ∀ l, s l < p - 1) (v : kˣ)
    {Γ : Type*} [Group Γ]
    (P : FLPeriodTarget (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p Γ)
    (t : TcrisHom (FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd s hs v) P)
    (x : (FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd s hs v).Carrier) :
    t.toLinearMap x = ∑ l : Fin d, (WittMod.equivModOne p hperf).symm (x l) •
      t.toLinearMap (Pi.single l (1 : k)) := by
  classical
  have : Fact p.Prime := ⟨hp.out⟩
  let M := FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd s hs v
  let eW := WittMod.equivModOne p hperf
  let e (j : Fin d) : M.Carrier := Pi.single j (1 : k)
  have hdecomp : x = ∑ j : Fin d, eW.symm (x j) • e j := by
    funext m
    have hsum : ∀ S : Finset (Fin d),
        ((∑ j ∈ S, eW.symm (x j) • e j : M.Carrier) : Fin d → k) m =
        ∑ j ∈ S, x j * (if m = j then 1 else 0) := by
      intro S
      induction S using Finset.cons_induction with
      | empty => rfl
      | cons a S ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        change ((eW.symm (x a) • e a : M.Carrier) : Fin d → k) m +
          ((∑ j ∈ S, eW.symm (x j) • e j : M.Carrier) : Fin d → k) m = _
        rw [ih]; congr 1
        change eW (eW.symm (x a)) * (Pi.single a (1 : k) : Fin d → k) m = _
        rw [eW.apply_symm_apply, Pi.single_apply]
    rw [hsum]
    simp only [mul_ite, mul_one, mul_zero]
    exact ((Finset.sum_ite_eq Finset.univ m x).trans (by simp)).symm
  conv_lhs => rw [hdecomp]
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => map_smul _ _ _

private lemma inv_pow_sub_eq_pow_cte {K : Type*} [Field K] {ω : K} (hω : ω ≠ 0) {N a : ℕ}
    (ha : a ≤ N) (hN : ω ^ N = 1) : (ω⁻¹) ^ (N - a) = ω ^ a := by
  have hz : ω ^ (N - a) ≠ 0 := pow_ne_zero _ hω
  apply mul_right_cancel₀ hz
  rw [inv_pow, inv_mul_cancel₀ hz, ← pow_add, Nat.add_sub_cancel' ha, hN]

/-! ### Basis values of a period of a cyclic kernel -/

/-- Scalars of the unramified period target act through Teichmüller representatives. -/
lemma AcrisModUnramTarget.equivModOne_symm_smul
    {k : Type*} [Field k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p))
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p) (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (a : k) (y : (AcrisModUnramTarget (p := p) ι 1 ψ hfix).Carrier) (y' : AcrisMod (p := p) 1)
    (hy : y' = y) :
    (WittMod.equivModOne p hperf).symm a • y = AcrisMod.teich (ι a) * y' := by
  subst hy
  rw [← AcrisMod.ofWittMod_equivModOne_symm hperf ι a]
  rfl

/-- The values of a period of a cyclic object on the basis: filtration and divided Frobenius. -/
theorem TcrisHom.cyclic_basis_divFrob
    {k : Type*} [Field k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p))
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p) (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    {d : ℕ} (hd : 0 < d) (s : Fin d → ℕ) (hs : ∀ l, s l < p - 1) (v : kˣ)
    (t : TcrisHom (FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd s hs v)
      (AcrisModUnramTarget (p := p) ι 1 ψ hfix)) (l : Fin d) (τ τ' : AcrisMod (p := p) 1)
    (hτ : τ = t.toLinearMap (Pi.single l (1 : k) : Fin d → k))
    (hτ' : τ' = t.toLinearMap (Pi.single (finNext hd l) (1 : k) : Fin d → k)) :
    ∃ h : τ ∈ AcrisMod.fil (p := p) 1 (s l),
      AcrisMod.divFrob (p := p) 1 (s l) (Nat.le_of_lt (hs l)) ⟨τ, h⟩ =
        AcrisMod.teich (ι (if (finNext hd l).val = 0 then v.val else 1)) * τ' := by
  classical
  have : Fact p.Prime := ⟨hp.out⟩
  subst hτ hτ'
  let M := FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd s hs v
  let eW := WittMod.equivModOne p hperf
  let q (j : Fin d) := eW.symm (if (finNext hd j).val = 0 then v.val else 1)
  let e (j : Fin d) : M.Carrier := Pi.single j (1 : k)
  have he (j : Fin d) : e j ∈ M.fil (s j) :=
    fun m hm => Pi.single_eq_of_ne (fun h => by subst h; omega) 1
  have hφ (j : Fin d) : M.divFrob (s j) ⟨e j, he j⟩ = q j • e (finNext hd j) := by
    change (FLModule.cyclicSimple (p := p) k d hd s hs v).divFrob (s j) _ =
      eW (eW.symm _) • _
    rw [eW.apply_symm_apply]
    exact FLModule.cyclicSimple_divFrob_single (p := p) k d hd s hs v j
  refine ⟨t.map_fil (s l) (Nat.le_of_lt (hs l)) ⟨e l, he l, rfl⟩, ?_⟩
  have h1 := t.comm_divFrob (s l) (Nat.le_of_lt (hs l)) ⟨e l, he l⟩
  rw [hφ l, map_smul] at h1
  exact h1.symm.trans (AcrisModUnramTarget.equivModOne_symm_smul hperf ι ψ hfix _ _ _ rfl)

/-! ### The eigen-projection of a period system -/

set_option maxHeartbeats 3200000 in
/-- **Vanishing of the defect at a bad node.** Let `(c, Y)` be a Frobenius defect tuple with an
equivariant period system for a cyclic quotient of weights `r` and a cyclic kernel of weights
`s` over a finite field. Consider a diagonal chain of nodes `(j₀ + m, i₀ + m)`, `0 ≤ m ≤ n + 1`,
whose first node has distinct weights at most `p - 3`, whose intermediate nodes have equal
weights, and whose last node is bad (`s < r`). If the defect vanishes along the chain before
the last step, then it vanishes at the last step as well. -/
theorem TcrisHom.cyclic_defect_eq_zero_of_chain (hp5 : 5 ≤ p)
    {k : Type u} [Field k] [CharP k p] [Fintype k]
    (hperf : Function.Surjective (frobenius k p)) (ι : k →+* OFlat (p := p))
    {Γ : Type w} [Group Γ] (ψ : Γ →* Gp p) (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (hψ_K0 : ∀ g : Gp p, (∀ x : k, g • ι x = ι x) → g ∈ Set.range ψ)
    {d₁ : ℕ} (hd₁ : 0 < d₁) (r : Fin d₁ → ℕ) (hr : ∀ j, r j < p - 1) (u : kˣ)
    {d₂ : ℕ} (hd₂ : 0 < d₂) (s : Fin d₂ → ℕ) (hs : ∀ l, s l < p - 1) (v : kˣ)
    (c : Fin d₁ → (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₂ hd₂ s hs v).Carrier)
    (Y : Fin d₁ → (TcrisHom (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₂ hd₂ s hs v)
        (AcrisModUnramTarget (p := p) ι 1 ψ hfix) →+
      (AcrisModUnramTarget (p := p) ι 1 ψ hfix).Carrier))
    (hY : ∀ j t, Y j t ∈ (AcrisModUnramTarget (p := p) ι 1 ψ hfix).fil (r j))
    (hdiv : ∀ j t, (AcrisModUnramTarget (p := p) ι 1 ψ hfix).divFrob (r j) (Nat.le_of_lt (hr j))
        ⟨Y j t, hY j t⟩ =
      (WittMod.equivModOne p hperf).symm (if (finNext hd₁ j).val = 0 then u.val else 1) •
        Y (finNext hd₁ j) t + t.toLinearMap (c j))
    (hequiv : ∀ (g : Γ) (j : Fin d₁)
        (t : TcrisHom (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₂ hd₂ s hs v)
          (AcrisModUnramTarget (p := p) ι 1 ψ hfix)),
      Y j (TcrisHom.galAction _ _ g t) = (AcrisModUnramTarget (p := p) ι 1 ψ hfix).galAct g (Y j t))
    (j₀ : Fin d₁) (i₀ : Fin d₂) (n : ℕ)
    (hne : r j₀ ≠ s i₀) (hr0 : r j₀ + 2 < p) (hs0 : s i₀ + 2 < p)
    (heq : ∀ m, 1 ≤ m → m ≤ n → r ((finNext hd₁)^[m] j₀) = s ((finNext hd₂)^[m] i₀))
    (hzero : ∀ m, m < n → c ((finNext hd₁)^[m] j₀) ((finNext hd₂)^[m + 1] i₀) = 0)
    (hbad : s ((finNext hd₂)^[n + 1] i₀) < r ((finNext hd₁)^[n + 1] j₀)) :
    c ((finNext hd₁)^[n] j₀) ((finNext hd₂)^[n + 1] i₀) = 0 := by
  classical
  have : Fact p.Prime := ⟨hp.out⟩
  have hp3 : 3 ≤ p := by omega
  have hp0 : p ≠ 0 := by omega
  by_contra hcne
  let A := FLModule.cyclicSimpleWittModOne (p := p) k hperf d₂ hd₂ s hs v
  let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
  let eW := WittMod.equivModOne p hperf
  let K := GaloisField p d₂
  let _ : Fintype K := Fintype.ofFinite K
  have hcardK : Fintype.card K = p ^ d₂ := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p d₂ hd₂.ne'
  have hfrobK : ∀ x : K, x ^ (p ^ d₂) = x := fun x => by
    rw [← hcardK]; exact FiniteField.pow_card x
  have hunitK : ∀ x : K, x ≠ 0 → x ^ (p ^ d₂ - 1) = 1 := fun x hx => by
    rw [← hcardK]; exact FiniteField.pow_card_sub_one_eq_one x hx
  have hperfK : Function.Surjective (frobenius K p) :=
    Finite.surjective_of_injective (frobenius_inj K p)
  -- a nonzero period of the kernel
  obtain ⟨hfinT, hcardT⟩ := TcrisHom.finite_and_natCard_cyclicSimple_modOne (p := p) hperf ι ψ
    hfix d₂ hd₂ s hs v
  have hnontriv : Nontrivial (TcrisHom A P) := by
    rw [← Finite.one_lt_card_iff_nontrivial, hcardT]
    exact Nat.one_lt_pow hd₂.ne' hp.out.one_lt
  obtain ⟨t₀, ht₀⟩ := exists_ne (0 : TcrisHom A P)
  -- a finite field containing `k` and `K`
  obtain ⟨k', hk'F, hk'C, hk'Ft, ι', jk, jK, hjk⟩ :=
    exists_finiteField_oflat_extension (p := p) ι d₂
  let θ : K →+* OFlat (p := p) := ι'.comp jK
  have hθpow : ∀ x : K, θ x ^ (p ^ d₂) = θ x := fun x => by rw [← map_pow, hfrobK]
  let ρ : K →+* AcrisMod (p := p) 1 :=
    (AcrisMod.ofWittMod (p := p) θ 1).comp
      ((WittMod.equivModOne p hperfK).symm : K →+* WittMod p K 1)
  have hρ : ∀ y : K, AcrisMod.teich (θ y) = ρ y := fun y =>
    (AcrisMod.ofWittMod_equivModOne_symm hperfK θ y).symm
  let ρk : k →+* AcrisMod (p := p) 1 :=
    (AcrisMod.ofWittMod (p := p) ι 1).comp (eW.symm : k →+* WittMod p k 1)
  have hρk : ∀ y : k, AcrisMod.teich (ι y) = ρk y := fun y =>
    (AcrisMod.ofWittMod_equivModOne_symm hperf ι y).symm
  -- scalars of the two cyclic objects
  let qsc : Fin d₁ → k := fun j => if (finNext hd₁ j).val = 0 then u.val else 1
  let vsc : Fin d₂ → k := fun l => if (finNext hd₂ l).val = 0 then v.val else 1
  have hqsc : ∀ j, qsc j ≠ 0 := fun j => by
    change (if (finNext hd₁ j).val = 0 then u.val else 1) ≠ 0
    split_ifs
    · exact u.ne_zero
    · exact one_ne_zero
  have hvsc : ∀ l, vsc l ≠ 0 := fun l => by
    change (if (finNext hd₂ l).val = 0 then v.val else 1) ≠ 0
    split_ifs
    · exact v.ne_zero
    · exact one_ne_zero
  -- basis values of the chosen period
  let τ : Fin d₂ → AcrisMod (p := p) 1 := fun l =>
    t₀.toLinearMap (Pi.single l (1 : k) : Fin d₂ → k)
  have hτ : ∀ l, τ l ∈ AcrisMod.fil (p := p) 1 (s l) := fun l =>
    (TcrisHom.cyclic_basis_divFrob hperf ι ψ hfix hd₂ s hs v t₀ l (τ l) (τ (finNext hd₂ l))
      rfl rfl).1
  have hdivτ : ∀ l, AcrisMod.divFrob (p := p) 1 (s l) (Nat.le_of_lt (hs l)) ⟨τ l, hτ l⟩ =
      AcrisMod.teich (ι (vsc l)) * τ (finNext hd₂ l) :=
    fun l => (TcrisHom.cyclic_basis_divFrob hperf ι ψ hfix hd₂ s hs v t₀ l (τ l)
      (τ (finNext hd₂ l)) rfl rfl).2
  -- the line of periods
  have hstar := fun x : K =>
    TcrisHom.exists_cyclic_teich_scale hperf ι ψ hfix hd₂ s hs v (θ x) (hθpow x) t₀
  choose star hstar_spec using hstar
  have hstar_τ : ∀ (x : K) (l : Fin d₂),
      AcrisMod.teich (θ x ^ (p ^ l.val)) * τ l =
        (star x).toLinearMap (Pi.single l (1 : k) : Fin d₂ → k) :=
    fun x l => (hstar_spec x l (τ l) rfl).symm
  -- the eigen-projections
  let Yv : Fin d₁ → TcrisHom A P → AcrisMod (p := p) 1 := fun j t => Y j t
  have hYfil : ∀ j t, Yv j t ∈ AcrisMod.fil (p := p) 1 (r j) := fun j t => hY j t
  let a : Fin d₂ → K → K := fun i x => x ^ (p ^ d₂ - 1 - p ^ i.val)
  have ha_step : ∀ i x, (a i x) ^ p = a (finNext hd₂ i) x := fun i x =>
    pow_twist_pow_eq hp3 hd₂ hcardK i x
  let H : Fin d₁ → Fin d₂ → AcrisMod (p := p) 1 := fun j i =>
    ∑ x : K, AcrisMod.teich (θ (a i x)) * Yv j (star x)
  have hH : ∀ j i, H j i ∈ AcrisMod.fil (p := p) 1 (r j) := fun j i =>
    Ideal.sum_mem _ fun x _ => Ideal.mul_mem_left _ _ (hYfil j (star x))
  -- the divided Frobenius of the projections
  have hterm : ∀ (j : Fin d₁) (x : K),
      AcrisMod.divFrob (p := p) 1 (r j) (Nat.le_of_lt (hr j)) ⟨Yv j (star x), hYfil j (star x)⟩ =
        AcrisMod.teich (ι (qsc j)) * Yv (finNext hd₁ j) (star x) +
          ∑ l : Fin d₂, AcrisMod.teich (ι (c j l)) *
            (AcrisMod.teich (θ x ^ (p ^ l.val)) * τ l) := by
    intro j x
    have h2 := TcrisHom.cyclic_apply_eq_sum hperf hd₂ s hs v P (star x) (c j)
    have h3 : (WittMod.equivModOne p hperf).symm (qsc j) • Y (finNext hd₁ j) (star x) =
        AcrisMod.teich (ι (qsc j)) * Yv (finNext hd₁ j) (star x) :=
      AcrisModUnramTarget.equivModOne_symm_smul hperf ι ψ hfix _ _ _ rfl
    have h4 : (∑ l : Fin d₂, AcrisMod.teich (ι (c j l)) *
        (AcrisMod.teich (θ x ^ (p ^ l.val)) * τ l)) = (star x).toLinearMap (c j) := by
      refine Eq.symm (h2.trans ?_)
      exact Finset.sum_congr rfl fun l _ =>
        AcrisModUnramTarget.equivModOne_symm_smul hperf ι ψ hfix _ _ _ (hstar_τ x l)
    refine (hdiv j (star x)).trans ?_
    rw [h4]
    exact congrArg (· + _) h3
  have hEP : ∀ (j : Fin d₁) (i : Fin d₂),
      AcrisMod.divFrob (p := p) 1 (r j) (Nat.le_of_lt (hr j)) ⟨H j i, hH j i⟩ =
        AcrisMod.teich (ι (qsc j)) * H (finNext hd₁ j) (finNext hd₂ i) +
          AcrisMod.teich (ι (-(c j (finNext hd₂ i)))) * τ (finNext hd₂ i) := by
    intro j i
    have key := AcrisMod.divFrob_sum_teich_mul (Nat.le_of_lt (hr j)) (fun x => θ (a i x))
      (fun x => Yv j (star x)) (fun x => hYfil j (star x)) (hH j i)
    have hexp : ∀ x : K, θ (a i x) ^ p = θ (a (finNext hd₂ i) x) := fun x => by
      rw [← map_pow, ha_step]
    have hsum : ∑ x : K, AcrisMod.teich (θ (a i x) ^ p) *
          AcrisMod.divFrob (p := p) 1 (r j) (Nat.le_of_lt (hr j))
            ⟨Yv j (star x), hYfil j (star x)⟩ =
        ∑ x : K, (AcrisMod.teich (θ (a (finNext hd₂ i) x)) *
            (AcrisMod.teich (ι (qsc j)) * Yv (finNext hd₁ j) (star x)) +
          AcrisMod.teich (θ (a (finNext hd₂ i) x)) *
            ∑ l : Fin d₂, AcrisMod.teich (ι (c j l)) *
              (AcrisMod.teich (θ x ^ (p ^ l.val)) * τ l)) :=
      Finset.sum_congr rfl fun x _ => by rw [hexp x, hterm j x, mul_add]
    refine key.trans (hsum.trans ?_)
    rw [Finset.sum_add_distrib]
    congr 1
    · change _ = AcrisMod.teich (ι (qsc j)) *
        ∑ x : K, AcrisMod.teich (θ (a (finNext hd₂ i) x)) * Yv (finNext hd₁ j) (star x)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => mul_left_comm _ _ _
    · have hinner : ∀ l : Fin d₂,
          ∑ x : K, AcrisMod.teich (θ (a (finNext hd₂ i) x)) *
            AcrisMod.teich (θ x ^ (p ^ l.val)) =
            if l = finNext hd₂ i then -1 else 0 := by
        intro l
        have h1 : ∀ x : K, AcrisMod.teich (θ (a (finNext hd₂ i) x)) *
            AcrisMod.teich (θ x ^ (p ^ l.val)) = ρ ((a i x) ^ p * x ^ (p ^ l.val)) := fun x => by
          rw [← map_pow θ x, hρ, hρ, ← map_mul, ha_step]
        rw [Finset.sum_congr rfl fun x _ => h1 x, ← map_sum,
          sum_pow_twist_eq_ite hp3 hd₂ hcardK i l]
        split_ifs
        · rw [map_neg, map_one]
        · rw [map_zero]
      have hswap : ∑ x : K, AcrisMod.teich (θ (a (finNext hd₂ i) x)) *
            ∑ l : Fin d₂, AcrisMod.teich (ι (c j l)) *
              (AcrisMod.teich (θ x ^ (p ^ l.val)) * τ l) =
          ∑ l : Fin d₂, AcrisMod.teich (ι (c j l)) *
            ((∑ x : K, AcrisMod.teich (θ (a (finNext hd₂ i) x)) *
              AcrisMod.teich (θ x ^ (p ^ l.val))) * τ l) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun x _ => ?_
        ring
      rw [hswap, Finset.sum_eq_single (finNext hd₂ i)]
      · simp only [hinner, ↓reduceIte]
        rw [hρk, hρk, map_neg]
        ring
      · intro l _ hl
        simp only [hinner, hl, ↓reduceIte, zero_mul, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
  -- the Galois action
  have hgalinv : ∀ (g : Gp p) (y : AcrisMod (p := p) 1),
      AcrisMod.galAct (p := p) 1 g⁻¹ (AcrisMod.galAct (p := p) 1 g y) = y := by
    intro g y
    have h := AcrisMod.galAct_mul (p := p) 1 g⁻¹ g
    rw [inv_mul_cancel, AcrisMod.galAct_one] at h
    exact (congrArg (fun f : AcrisMod (p := p) 1 →ₐ[ℤ_[p]] AcrisMod (p := p) 1 => f y) h).symm
  have hgal : ∀ g : Gp p, (∀ x : k', g • ι' x = ι' x) →
      ∀ (j : Fin d₁) (i : Fin d₂), ∃ ω' : OFlat (p := p),
        AcrisMod.galAct (p := p) 1 g (H j i) = AcrisMod.teich ω' * H j i ∧
        AcrisMod.galAct (p := p) 1 g (τ i) = AcrisMod.teich ω' * τ i := by
    intro g hg j i
    have hgk : ∀ x : k, g • ι x = ι x := fun x => by rw [← hjk x]; exact hg (jk x)
    obtain ⟨γ, rfl⟩ := hψ_K0 g hgk
    have hgθ : ∀ y : K, ψ γ • θ y = θ y := fun y => hg (jK y)
    have hfixθ : ∀ (y : K) (m : ℕ), ψ γ • (θ y ^ m) = θ y ^ m := fun y m => by
      rw [← map_pow]; exact hgθ _
    obtain ⟨ω, hω⟩ := TcrisHom.exists_teich_scale_eq_of_cyclic hperf ι ψ hfix hd₂ s hs v θ t₀ ht₀
      (TcrisHom.galAction A P γ t₀)
    have hgτ : ∀ l : Fin d₂, AcrisMod.galAct (p := p) 1 (ψ γ) (τ l) =
        AcrisMod.teich (θ ω ^ (p ^ l.val)) * τ l := fun l => hω l (τ l) rfl
    have hω0 : ω ≠ 0 := by
      intro h0
      apply ht₀
      refine TcrisHom.cyclic_ext hperf hd₂ s hs v P t₀ 0 (fun l => ?_)
      have h1 := hgτ l
      rw [h0, map_zero, zero_pow (pow_ne_zero _ hp0), AcrisMod.teich_zero, zero_mul] at h1
      have h2 := hgalinv (ψ γ) (τ l)
      rw [h1, map_zero] at h2
      exact h2.symm
    have hωN : ω ^ (p ^ d₂ - 1) = 1 := hunitK ω hω0
    have hγstar : ∀ x : K, TcrisHom.galAction A P γ (star x) = star (ω * x) := by
      intro x
      refine TcrisHom.cyclic_ext hperf hd₂ s hs v P _ _ (fun l => ?_)
      have h1 : AcrisMod.galAct (p := p) 1 (ψ γ) (AcrisMod.teich (θ x ^ (p ^ l.val)) * τ l) =
          AcrisMod.teich (θ (ω * x) ^ (p ^ l.val)) * τ l := by
        rw [map_mul (AcrisMod.galAct (p := p) 1 (ψ γ)), AcrisMod.galAct_teich, hfixθ, hgτ l,
          map_mul θ, mul_pow, AcrisMod.teich_mul]
        ring
      have h2 : AcrisMod.galAct (p := p) 1 (ψ γ) (AcrisMod.teich (θ x ^ (p ^ l.val)) * τ l) =
          (TcrisHom.galAction A P γ (star x)).toLinearMap (Pi.single l (1 : k) : Fin d₂ → k) :=
        congrArg (AcrisMod.galAct (p := p) 1 (ψ γ)) (hstar_τ x l)
      exact h2.symm.trans (h1.trans (hstar_τ (ω * x) l))
    have hY1 : ∀ x : K,
        AcrisMod.galAct (p := p) 1 (ψ γ) (Yv j (star x)) = Yv j (star (ω * x)) := fun x =>
      (hequiv γ j (star x)).symm.trans (congrArg (Y j) (hγstar x))
    have hai : ∀ x : K, a i (ω⁻¹ * x) = ω ^ (p ^ i.val) * a i x := by
      intro x
      change (ω⁻¹ * x) ^ (p ^ d₂ - 1 - p ^ i.val) =
        ω ^ (p ^ i.val) * x ^ (p ^ d₂ - 1 - p ^ i.val)
      rw [mul_pow, inv_pow_sub_eq_pow_cte hω0
        (by have := pow_add_one_lt_pow_cte hp3 i.isLt; omega) hωN]
    have hHgal : AcrisMod.galAct (p := p) 1 (ψ γ) (H j i) =
        AcrisMod.teich (θ ω ^ (p ^ i.val)) * H j i := by
      calc AcrisMod.galAct (p := p) 1 (ψ γ) (H j i)
          = ∑ x : K, AcrisMod.teich (θ (a i x)) * Yv j (star (ω * x)) := by
            change AcrisMod.galAct (p := p) 1 (ψ γ)
              (∑ x : K, AcrisMod.teich (θ (a i x)) * Yv j (star x)) = _
            rw [map_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [map_mul (AcrisMod.galAct (p := p) 1 (ψ γ)), AcrisMod.galAct_teich, hgθ, hY1]
        _ = ∑ y : K, AcrisMod.teich (θ (a i (ω⁻¹ * y))) * Yv j (star y) := by
            refine Fintype.sum_equiv (Equiv.mulLeft₀ ω hω0) _ _ fun x => ?_
            change _ = AcrisMod.teich (θ (a i (ω⁻¹ * (ω * x)))) * Yv j (star (ω * x))
            rw [inv_mul_cancel_left₀ hω0]
        _ = AcrisMod.teich (θ ω ^ (p ^ i.val)) * H j i := by
            change _ = AcrisMod.teich (θ ω ^ (p ^ i.val)) *
              ∑ x : K, AcrisMod.teich (θ (a i x)) * Yv j (star x)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [hai y, map_mul θ, map_pow θ ω, AcrisMod.teich_mul, mul_assoc]
    exact ⟨θ ω ^ (p ^ i.val), hHgal, hgτ i⟩
  -- the chain obstruction
  let J : ℕ → Fin d₁ := fun m => (finNext hd₁)^[m] j₀
  let I : ℕ → Fin d₂ := fun m => (finNext hd₂)^[m] i₀
  have hJ : ∀ m, J (m + 1) = finNext hd₁ (J m) := fun m => Function.iterate_succ_apply' _ _ _
  have hI : ∀ m, I (m + 1) = finNext hd₂ (I m) := fun m => Function.iterate_succ_apply' _ _ _
  have hunitι : ∀ y : k, y ≠ 0 → IsUnit (ι y) := fun y hy => (IsUnit.mk0 y hy).map ι
  refine AcrisMod.false_of_divFrob_chain_of_same_character hp5 ι' n
    (fun m => r (J m)) (fun m => s (I m)) (fun m => hr (J m)) (fun m => hs (I m))
    (fun m => H (J m) (I m)) (fun m => τ (I m))
    (fun m => hH (J m) (I m)) (fun m => hτ (I m))
    (fun m => ι (qsc (J m))) (fun m => ι (vsc (I m))) (ι (-(c (J n) (I (n + 1)))))
    (fun m _ => hunitι _ (hqsc _)) (fun m _ => hunitι _ (hvsc _))
    (hunitι _ (neg_ne_zero.mpr hcne))
    (fun m hm => ?_) ?_ (fun m _ => ?_) heq hbad ?_ hne hr0 hs0
    (fun g hg => hgal g hg j₀ i₀)
  · have h := hEP (J m) (I m)
    rw [← hJ, ← hI] at h
    have hz : c (J m) (I (m + 1)) = 0 := hzero m hm
    rw [hz, neg_zero, map_zero, AcrisMod.teich_zero, zero_mul, add_zero] at h
    exact h
  · have h := hEP (J n) (I n)
    rw [← hJ, ← hI] at h
    exact h
  · have h := hdivτ (I m)
    rw [← hI] at h
    exact h
  · exact TcrisHom.cyclic_apply_single_not_mem_fil_succ hperf hd₂ s hs v P t₀ ht₀ (I (n + 1))

/-! ### Diagonals of the weight grid -/

private lemma finNext_iterate_mul_cte {d : ℕ} (hd : 0 < d) (m : ℕ) (j : Fin d) :
    (finNext hd)^[d * m] j = j := by
  apply Fin.ext
  rw [finNext_iterate_val, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]

/-- A node whose diagonal contains a node with distinct weights is reached, in at least one
diagonal step, from a node with distinct weights. -/
private lemma exists_diag_origin_cte {d₁ d₂ : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (r : Fin d₁ → ℕ) (s : Fin d₂ → ℕ)
    (j : Fin d₁) (l : Fin d₂)
    (hdiag : ∃ i : ℕ, r ((finNext hd₁)^[i] j) ≠ s ((finNext hd₂)^[i] l)) :
    ∃ n : ℕ, ∃ (j₀ : Fin d₁) (i₀ : Fin d₂), 1 ≤ n ∧ r j₀ ≠ s i₀ ∧
      (finNext hd₁)^[n] j₀ = j ∧ (finNext hd₂)^[n] i₀ = l := by
  obtain ⟨i₁, hi₁⟩ := hdiag
  have hD : 1 ≤ d₁ * d₂ := Nat.mul_pos hd₁ hd₂
  have hle : i₁ + 1 ≤ d₁ * d₂ * (i₁ + 1) := Nat.le_mul_of_pos_left _ hD
  refine ⟨d₁ * d₂ * (i₁ + 1) - i₁, (finNext hd₁)^[i₁] j, (finNext hd₂)^[i₁] l, by omega, hi₁,
    ?_, ?_⟩
  · rw [← Function.iterate_add_apply]
    have h1 : d₁ * d₂ * (i₁ + 1) - i₁ + i₁ = d₁ * (d₂ * (i₁ + 1)) := by
      rw [← Nat.mul_assoc]; omega
    rw [h1, finNext_iterate_mul_cte]
  · rw [← Function.iterate_add_apply]
    have h1 : d₁ * d₂ * (i₁ + 1) - i₁ + i₁ = d₂ * (d₁ * (i₁ + 1)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm d₂ d₁]; omega
    rw [h1, finNext_iterate_mul_cte]

/-- The shortest diagonal chain ending at a given node: it starts at a node with distinct
weights and its intermediate nodes have equal weights. -/
private lemma exists_diag_chain_cte {d₁ d₂ : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (r : Fin d₁ → ℕ) (s : Fin d₂ → ℕ)
    (j : Fin d₁) (l : Fin d₂)
    (hdiag : ∃ i : ℕ, r ((finNext hd₁)^[i] j) ≠ s ((finNext hd₂)^[i] l)) :
    ∃ (n : ℕ) (j₀ : Fin d₁) (i₀ : Fin d₂), r j₀ ≠ s i₀ ∧
      (finNext hd₁)^[n + 1] j₀ = j ∧ (finNext hd₂)^[n + 1] i₀ = l ∧
      ∀ m, 1 ≤ m → m ≤ n → r ((finNext hd₁)^[m] j₀) = s ((finNext hd₂)^[m] i₀) := by
  classical
  have hex := exists_diag_origin_cte hd₁ hd₂ r s j l hdiag
  obtain ⟨j₀, i₀, hN1, hne, hj, hl⟩ := Nat.find_spec hex
  have hmin : ∀ m, m < Nat.find hex → ¬ ∃ (j₀ : Fin d₁) (i₀ : Fin d₂), 1 ≤ m ∧ r j₀ ≠ s i₀ ∧
      (finNext hd₁)^[m] j₀ = j ∧ (finNext hd₂)^[m] i₀ = l := fun m hm => Nat.find_min hex hm
  obtain ⟨n, hn⟩ : ∃ n, Nat.find hex = n + 1 := ⟨Nat.find hex - 1, by omega⟩
  rw [hn] at hj hl hmin
  refine ⟨n, j₀, i₀, hne, hj, hl, fun m hm1 hmn => ?_⟩
  by_contra hmne
  apply hmin (n + 1 - m) (by omega)
  have hsum : n + 1 - m + m = n + 1 := by omega
  refine ⟨(finNext hd₁)^[m] j₀, (finNext hd₂)^[m] i₀, by omega, hmne, ?_, ?_⟩
  · rw [← Function.iterate_add_apply, hsum]; exact hj
  · rw [← Function.iterate_add_apply, hsum]; exact hl

/-! ### Normalization of a Frobenius defect tuple -/

/-- **Normalization of defect tuples.** Let `r` and `s` be the weights of a cyclic quotient and
of a cyclic kernel `A`, and assume that no diagonal of the weight grid consists of equal nodes
only. Every tuple `c` of elements of `A` differs from the coboundary of a filtered tuple `b`
only at the coordinates `(j, l)` whose head node `(j + 1, l)` is bad (`s l < r (j + 1)`). -/
theorem FLModule.cyclicSimpleWittModOne_exists_cochain_of_no_equal_diagonal
    {k : Type*} [Field k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    {d₁ : ℕ} (hd₁ : 0 < d₁) (r : Fin d₁ → ℕ) (u : kˣ)
    {d₂ : ℕ} (hd₂ : 0 < d₂) (s : Fin d₂ → ℕ) (hs : ∀ l, s l < p - 1) (v : kˣ)
    (hdiag : ∀ (j : Fin d₁) (l : Fin d₂), ∃ i : ℕ,
      r ((finNext hd₁)^[i] j) ≠ s ((finNext hd₂)^[i] l))
    (c : Fin d₁ → (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₂ hd₂ s hs v).Carrier) :
    ∃ b : (j : Fin d₁) → (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₂ hd₂ s hs v).fil (r j),
      ∀ (j : Fin d₁) (l : Fin d₂), ¬ s l < r (finNext hd₁ j) →
        ((WittMod.equivModOne p hperf).symm (if (finNext hd₁ j).val = 0 then u.val else 1) •
          (b (finNext hd₁ j)).val -
          (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₂ hd₂ s hs v).divFrob (r j) (b j)) l =
        c j l := by
  classical
  have : Fact p.Prime := ⟨hp.out⟩
  let A := FLModule.cyclicSimpleWittModOne (p := p) k hperf d₂ hd₂ s hs v
  let eW := WittMod.equivModOne p hperf
  let qsc : Fin d₁ → k := fun j => if (finNext hd₁ j).val = 0 then u.val else 1
  let vc : Fin d₂ → k := fun l => if l.val = 0 then v.val else 1
  have hqsc : ∀ j, qsc j ≠ 0 := fun j => by
    change (if (finNext hd₁ j).val = 0 then u.val else 1) ≠ 0
    split_ifs
    · exact u.ne_zero
    · exact one_ne_zero
  let step : (Fin d₁ → Fin d₂ → k) → Fin d₁ → Fin d₂ → k := fun β j' l =>
    if s l < r j' then 0 else
      (qsc (finPrev hd₁ j'))⁻¹ * (c (finPrev hd₁ j') l +
        (if s (finPrev hd₂ l) = r (finPrev hd₁ j') then
          vc l * (β (finPrev hd₁ j') (finPrev hd₂ l)) ^ p else 0))
  let B : ℕ → Fin d₁ → Fin d₂ → k := fun m => step^[m] (fun _ _ => 0)
  have hB_succ : ∀ m j' l, B (m + 1) j' l =
      if s l < r j' then 0 else
        (qsc (finPrev hd₁ j'))⁻¹ * (c (finPrev hd₁ j') l +
          (if s (finPrev hd₂ l) = r (finPrev hd₁ j') then
            vc l * (B m (finPrev hd₁ j') (finPrev hd₂ l)) ^ p else 0)) := fun m j' l =>
    congrFun (congrFun (Function.iterate_succ_apply' step m (fun _ _ => 0)) j') l
  -- the iteration is stationary along diagonals
  have hstab : ∀ m i, 1 ≤ i → i ≤ m → ∀ (j₀ : Fin d₁) (i₀ : Fin d₂), r j₀ ≠ s i₀ →
      B (m + 1) ((finNext hd₁)^[i] j₀) ((finNext hd₂)^[i] i₀) =
        B m ((finNext hd₁)^[i] j₀) ((finNext hd₂)^[i] i₀) := by
    intro m
    induction m with
    | zero => intro i h1 h2; omega
    | succ m ih =>
      intro i h1 h2 j₀ i₀ hne
      obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      have hJ' : finPrev hd₁ ((finNext hd₁)^[i' + 1] j₀) = (finNext hd₁)^[i'] j₀ := by
        rw [Function.iterate_succ_apply', finPrev_finNext]
      have hI' : finPrev hd₂ ((finNext hd₂)^[i' + 1] i₀) = (finNext hd₂)^[i'] i₀ := by
        rw [Function.iterate_succ_apply', finPrev_finNext]
      rw [hB_succ (m + 1) ((finNext hd₁)^[i' + 1] j₀) ((finNext hd₂)^[i' + 1] i₀),
        hB_succ m ((finNext hd₁)^[i' + 1] j₀) ((finNext hd₂)^[i' + 1] i₀), hJ', hI']
      by_cases hi' : i' = 0
      · subst hi'
        have hne' : ¬ s ((finNext hd₂)^[0] i₀) = r ((finNext hd₁)^[0] j₀) := fun h => hne h.symm
        simp only [hne', ↓reduceIte]
      · rw [ih i' (by omega) (by omega) j₀ i₀ hne]
  -- a uniform bound for the lengths of the chains
  have hrep := fun (j' : Fin d₁) (l : Fin d₂) =>
    exists_diag_origin_cte hd₁ hd₂ r s j' l (hdiag j' l)
  choose nf j₀f i₀f hnf1 hnfne hnfj hnfl using hrep
  let Mb : ℕ := Finset.univ.sup fun j' : Fin d₁ => Finset.univ.sup fun l : Fin d₂ => nf j' l
  have hMb : ∀ j' l, nf j' l ≤ Mb := fun j' l =>
    le_trans (Finset.le_sup (f := fun l : Fin d₂ => nf j' l) (Finset.mem_univ l))
      (Finset.le_sup (f := fun j' : Fin d₁ => Finset.univ.sup fun l : Fin d₂ => nf j' l)
        (Finset.mem_univ j'))
  let β : Fin d₁ → Fin d₂ → k := B Mb
  have hβ : ∀ j' l, β j' l =
      if s l < r j' then 0 else
        (qsc (finPrev hd₁ j'))⁻¹ * (c (finPrev hd₁ j') l +
          (if s (finPrev hd₂ l) = r (finPrev hd₁ j') then
            vc l * (β (finPrev hd₁ j') (finPrev hd₂ l)) ^ p else 0)) := by
    intro j' l
    have h1 := hstab Mb (nf j' l) (hnf1 j' l) (hMb j' l) (j₀f j' l) (i₀f j' l) (hnfne j' l)
    rw [hnfj j' l, hnfl j' l] at h1
    exact h1.symm.trans (hB_succ Mb j' l)
  have hβfil : ∀ (j' : Fin d₁) (l : Fin d₂), s l < r j' → β j' l = 0 := fun j' l hl => by
    rw [hβ j' l]; simp only [hl, ↓reduceIte]
  refine ⟨fun j' => ⟨fun l => β j' l, fun l hl => hβfil j' l hl⟩, fun j l hnb => ?_⟩
  change eW (eW.symm (qsc j)) * β (finNext hd₁ j) l -
    (if s (finPrev hd₂ l) = r j then vc l * (β j (finPrev hd₂ l)) ^ p else 0) = c j l
  rw [eW.apply_symm_apply, hβ (finNext hd₁ j) l]
  simp only [hnb, ↓reduceIte]
  rw [finPrev_finNext, mul_inv_cancel_left₀ (hqsc j), add_sub_cancel_right]

/-- A filtered matrix which is compatible with the divided Frobenii at the nodes that are not
bad is compatible with them at every node. -/
private lemma hom_matrix_eq_of_eq_at_good_heads_cte
    {k : Type*} [Field k] [CharP k p]
    {d₁ : ℕ} (hd₁ : 0 < d₁) (r : Fin d₁ → ℕ) (u : kˣ)
    {d₂ : ℕ} (hd₂ : 0 < d₂) (s : Fin d₂ → ℕ) (v : kˣ)
    (β : Fin d₁ → Fin d₂ → k) (hβfil : ∀ j l, s l < r j → β j l = 0)
    (hβ : ∀ (j : Fin d₁) (l : Fin d₂), ¬ s l < r (finNext hd₁ j) →
      (if (finNext hd₁ j).val = 0 then u.val else 1) * β (finNext hd₁ j) l =
        if s (finPrev hd₂ l) = r j then
          (if l.val = 0 then v.val else 1) * (β j (finPrev hd₂ l)) ^ p else 0)
    (j : Fin d₁) (l : Fin d₂) :
    (if (finNext hd₁ j).val = 0 then u.val else 1) * β (finNext hd₁ j) l =
      if s (finPrev hd₂ l) = r j then
        (if l.val = 0 then v.val else 1) * (β j (finPrev hd₂ l)) ^ p else 0 := by
  have hp0 : p ≠ 0 := hp.out.ne_zero
  have hqsc : ∀ j : Fin d₁, (if (finNext hd₁ j).val = 0 then u.val else 1) ≠ 0 := fun j => by
    split_ifs
    · exact u.ne_zero
    · exact one_ne_zero
  by_cases hbad : s l < r (finNext hd₁ j)
  swap
  · exact hβ j l hbad
  rw [hβfil _ _ hbad, mul_zero]
  by_cases heq : s (finPrev hd₂ l) = r j
  swap
  · simp only [heq, ↓reduceIte]
  -- the tail node is equal and its successor is bad: go back to a node with distinct weights
  obtain ⟨n, j₀, i₀, hne, hj, hl, hchain⟩ := exists_diag_chain_cte hd₁ hd₂ r s j (finPrev hd₂ l)
    ⟨1, by
      change r (finNext hd₁ j) ≠ s (finNext hd₂ (finPrev hd₂ l))
      rw [finNext_finPrev]
      omega⟩
  -- all nodes of the chain after the first one have equal weights
  have hequal : ∀ m, 1 ≤ m → m ≤ n + 1 →
      r ((finNext hd₁)^[m] j₀) = s ((finNext hd₂)^[m] i₀) := by
    intro m hm1 hmn
    by_cases hm : m = n + 1
    · rw [hm, hj, hl]; exact heq.symm
    · exact hchain m hm1 (by omega)
  have hzero : ∀ m, m ≤ n → β ((finNext hd₁)^[m + 1] j₀) ((finNext hd₂)^[m + 1] i₀) = 0 := by
    intro m
    induction m with
    | zero =>
      intro _
      have hJ : (finNext hd₁)^[0 + 1] j₀ = finNext hd₁ j₀ := rfl
      have hI' : finPrev hd₂ ((finNext hd₂)^[0 + 1] i₀) = i₀ := finPrev_finNext hd₂ i₀
      have hnb : ¬ s ((finNext hd₂)^[0 + 1] i₀) < r (finNext hd₁ j₀) := by
        rw [← hJ, hequal (0 + 1) le_rfl (by omega)]
        exact lt_irrefl _
      have h := hβ j₀ ((finNext hd₂)^[0 + 1] i₀) hnb
      have hne' : ¬ s i₀ = r j₀ := fun h => hne h.symm
      rw [hI'] at h
      simp only [hne', ↓reduceIte] at h
      rw [hJ]
      exact (mul_eq_zero.mp h).resolve_left (hqsc j₀)
    | succ m ih =>
      intro hm
      have ih' := ih (by omega)
      have hJ : (finNext hd₁)^[m + 1 + 1] j₀ = finNext hd₁ ((finNext hd₁)^[m + 1] j₀) :=
        Function.iterate_succ_apply' _ _ _
      have hI' : finPrev hd₂ ((finNext hd₂)^[m + 1 + 1] i₀) = (finNext hd₂)^[m + 1] i₀ := by
        rw [Function.iterate_succ_apply', finPrev_finNext]
      have hnb : ¬ s ((finNext hd₂)^[m + 1 + 1] i₀) <
          r (finNext hd₁ ((finNext hd₁)^[m + 1] j₀)) := by
        rw [← hJ, hequal (m + 1 + 1) (by omega) (by omega)]
        exact lt_irrefl _
      have h := hβ ((finNext hd₁)^[m + 1] j₀) ((finNext hd₂)^[m + 1 + 1] i₀) hnb
      rw [hI', ih', zero_pow hp0, mul_zero, ite_self] at h
      rw [hJ]
      exact (mul_eq_zero.mp h).resolve_left (hqsc _)
  have hfin := hzero n le_rfl
  rw [hj, hl] at hfin
  rw [hfin, zero_pow hp0, mul_zero, ite_self]

/-- **Normalization of defect tuples over a finite field.** Let `r` and `s` be the weights of
a cyclic quotient and of a cyclic kernel `A` over a finite field, and assume that every filtered
matrix `β` compatible with the divided Frobenii vanishes (there is no nonzero morphism from the
quotient to the kernel, in coordinates). Every tuple `c` of elements of `A` differs from the
coboundary of a filtered tuple `b` only at the coordinates `(j, l)` whose head node `(j + 1, l)`
is bad. -/
theorem FLModule.cyclicSimpleWittModOne_exists_cochain_of_hom_matrix_eq_zero
    {k : Type*} [Field k] [CharP k p] [Finite k] (hperf : Function.Surjective (frobenius k p))
    {d₁ : ℕ} (hd₁ : 0 < d₁) (r : Fin d₁ → ℕ) (u : kˣ)
    {d₂ : ℕ} (hd₂ : 0 < d₂) (s : Fin d₂ → ℕ) (hs : ∀ l, s l < p - 1) (v : kˣ)
    (hhom : ∀ β : Fin d₁ → Fin d₂ → k, (∀ j l, s l < r j → β j l = 0) →
      (∀ (j : Fin d₁) (l : Fin d₂),
        (if (finNext hd₁ j).val = 0 then u.val else 1) * β (finNext hd₁ j) l =
          if s (finPrev hd₂ l) = r j then
            (if l.val = 0 then v.val else 1) * (β j (finPrev hd₂ l)) ^ p else 0) →
      ∀ j l, β j l = 0)
    (c : Fin d₁ → (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₂ hd₂ s hs v).Carrier) :
    ∃ b : (j : Fin d₁) → (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₂ hd₂ s hs v).fil (r j),
      ∀ (j : Fin d₁) (l : Fin d₂), ¬ s l < r (finNext hd₁ j) →
        ((WittMod.equivModOne p hperf).symm (if (finNext hd₁ j).val = 0 then u.val else 1) •
          (b (finNext hd₁ j)).val -
          (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₂ hd₂ s hs v).divFrob (r j) (b j)) l =
        c j l := by
  classical
  have : Fact p.Prime := ⟨hp.out⟩
  let A := FLModule.cyclicSimpleWittModOne (p := p) k hperf d₂ hd₂ s hs v
  let eW := WittMod.equivModOne p hperf
  let qsc : Fin d₁ → k := fun j => if (finNext hd₁ j).val = 0 then u.val else 1
  let vc : Fin d₂ → k := fun l => if l.val = 0 then v.val else 1
  -- the nodes which are not bad
  let G := {g : Fin d₁ × Fin d₂ // ¬ s g.2 < r g.1}
  let ext : (G → k) → Fin d₁ → Fin d₂ → k := fun β j l =>
    if h : ¬ s l < r j then β ⟨(j, l), h⟩ else 0
  have hext_bad : ∀ (β : G → k) (j : Fin d₁) (l : Fin d₂), s l < r j → ext β j l = 0 :=
    fun β j l hl => dite_eq_right (fun h => h hl)
  have hext_good : ∀ (β : G → k) (j : Fin d₁) (l : Fin d₂) (h : ¬ s l < r j),
      ext β j l = β ⟨(j, l), h⟩ := fun β j l h => dite_eq_left h
  let T : (G → k) → G → k := fun β g =>
    qsc (finPrev hd₁ g.val.1) * β g -
      (if s (finPrev hd₂ g.val.2) = r (finPrev hd₁ g.val.1) then
        vc g.val.2 * (ext β (finPrev hd₁ g.val.1) (finPrev hd₂ g.val.2)) ^ p else 0)
  have hT : ∀ (β : G → k) (j : Fin d₁) (l : Fin d₂) (h : ¬ s l < r (finNext hd₁ j)),
      T β ⟨(finNext hd₁ j, l), h⟩ = qsc j * ext β (finNext hd₁ j) l -
        (if s (finPrev hd₂ l) = r j then vc l * (ext β j (finPrev hd₂ l)) ^ p else 0) := by
    intro β j l h
    change qsc (finPrev hd₁ (finNext hd₁ j)) * β ⟨(finNext hd₁ j, l), h⟩ -
      (if s (finPrev hd₂ l) = r (finPrev hd₁ (finNext hd₁ j)) then
        vc l * (ext β (finPrev hd₁ (finNext hd₁ j)) (finPrev hd₂ l)) ^ p else 0) = _
    rw [finPrev_finNext, hext_good β (finNext hd₁ j) l h]
  have hinj : Function.Injective T := by
    intro β₁ β₂ h12
    have hδfil : ∀ (j : Fin d₁) (l : Fin d₂), s l < r j → ext β₁ j l - ext β₂ j l = 0 :=
      fun j l hl => by rw [hext_bad β₁ j l hl, hext_bad β₂ j l hl, sub_zero]
    have hδ := hhom (fun j l => ext β₁ j l - ext β₂ j l) hδfil
      (hom_matrix_eq_of_eq_at_good_heads_cte hd₁ r u hd₂ s v
        (fun j l => ext β₁ j l - ext β₂ j l) hδfil
        (fun j l hnb => by
          have h1 := congrFun h12 ⟨(finNext hd₁ j, l), hnb⟩
          rw [hT β₁ j l hnb, hT β₂ j l hnb] at h1
          change qsc j * (ext β₁ (finNext hd₁ j) l - ext β₂ (finNext hd₁ j) l) =
            if s (finPrev hd₂ l) = r j then
              vc l * (ext β₁ j (finPrev hd₂ l) - ext β₂ j (finPrev hd₂ l)) ^ p else 0
          by_cases heq : s (finPrev hd₂ l) = r j
          · simp only [heq, ↓reduceIte] at h1 ⊢
            rw [sub_pow_char]
            linear_combination h1
          · simp only [heq, ↓reduceIte, sub_zero] at h1 ⊢
            linear_combination h1))
    funext g
    have h2 : ext β₁ g.val.1 g.val.2 - ext β₂ g.val.1 g.val.2 = 0 := hδ g.val.1 g.val.2
    rw [hext_good β₁ g.val.1 g.val.2 g.property, hext_good β₂ g.val.1 g.val.2 g.property] at h2
    exact sub_eq_zero.mp h2
  obtain ⟨β, hβ⟩ := (Finite.injective_iff_surjective.mp hinj)
    (fun g : G => c (finPrev hd₁ g.val.1) g.val.2)
  refine ⟨fun j' => ⟨fun l => ext β j' l, fun l hl => hext_bad β j' l hl⟩, fun j l hnb => ?_⟩
  have h1 := congrFun hβ ⟨(finNext hd₁ j, l), hnb⟩
  rw [hT β j l hnb] at h1
  have h2 : c (finPrev hd₁ (finNext hd₁ j)) l = c j l := by rw [finPrev_finNext]
  change eW (eW.symm (qsc j)) * ext β (finNext hd₁ j) l -
    (if s (finPrev hd₂ l) = r j then vc l * (ext β j (finPrev hd₂ l)) ^ p else 0) = c j l
  rw [eW.apply_symm_apply]
  exact h1.trans h2

/-! ### `Ext¹`-injectivity for two cyclic objects -/

set_option maxHeartbeats 1600000 in
/-- **Mixed-weight `Ext¹`-injectivity from a normalization of defect tuples.** Let `k` be a
finite field and `p ≥ 5`. Consider a cyclic quotient of weights `r` and a cyclic kernel `A` of
weights `s`, all weights being at most `p - 3`. If every tuple of elements of `A` differs from a
coboundary only at the coordinates whose head node is bad, then every extension whose
crystalline realization splits Galois-equivariantly is split. -/
theorem TcrisHom.unram_ext1Injective_CC_of_cochain (hp5 : 5 ≤ p)
    {k : Type u} [Field k] [CharP k p] [Fintype k]
    (hperf : Function.Surjective (frobenius k p)) (ι : k →+* OFlat (p := p))
    {Γ : Type w} [Group Γ] (ψ : Γ →* Gp p) (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (hψ_K0 : ∀ g : Gp p, (∀ x : k, g • ι x = ι x) → g ∈ Set.range ψ)
    {d₁ : ℕ} (hd₁ : 0 < d₁) (r : Fin d₁ → ℕ) (hr : ∀ j, r j < p - 1) (u : kˣ)
    {d₂ : ℕ} (hd₂ : 0 < d₂) (s : Fin d₂ → ℕ) (hs : ∀ l, s l < p - 1) (v : kˣ)
    (hr2 : ∀ j, r j + 2 < p) (hs2 : ∀ l, s l + 2 < p)
    (hnorm : ∀ c : Fin d₁ →
        (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₂ hd₂ s hs v).Carrier,
      ∃ b : (j : Fin d₁) →
          (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₂ hd₂ s hs v).fil (r j),
        ∀ (j : Fin d₁) (l : Fin d₂), ¬ s l < r (finNext hd₁ j) →
          ((WittMod.equivModOne p hperf).symm (if (finNext hd₁ j).val = 0 then u.val else 1) •
            (b (finNext hd₁ j)).val -
            (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₂ hd₂ s hs v).divFrob (r j)
              (b j)) l = c j l) :
    letI : Fact p.Prime := ⟨hp.out⟩
    TcrisHom.UnramExt1Injective (AcrisModUnramTarget (p := p) ι 1 ψ hfix)
      (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₁ hd₁ r hr u)
      (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₂ hd₂ s hs v) := by
  classical
  have : Fact p.Prime := ⟨hp.out⟩
  refine TcrisHom.unram_ext1Injective_cyclic_of_period_system hperf ι ψ hfix hd₁ r hr u _ ?_
  intro c Y hY hdiv hequiv
  let A := FLModule.cyclicSimpleWittModOne (p := p) k hperf d₂ hd₂ s hs v
  let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
  let eW := WittMod.equivModOne p hperf
  let qW : Fin d₁ → WittMod p k 1 := fun j =>
    eW.symm (if (finNext hd₁ j).val = 0 then u.val else 1)
  obtain ⟨b, hb⟩ := hnorm c
  refine ⟨b, fun j => ?_⟩
  -- the normalized period system
  let ev : A.Carrier → (TcrisHom A P →+ P.Carrier) := fun x =>
    AddMonoidHom.mk' (fun t => t.toLinearMap x) (fun _ _ => rfl)
  let c' : Fin d₁ → A.Carrier := fun j =>
    c j - (qW j • (b (finNext hd₁ j)).val - A.divFrob (r j) (b j))
  let Y' : Fin d₁ → (TcrisHom A P →+ P.Carrier) := fun j => Y j + ev (b j).val
  have hbt : ∀ (j : Fin d₁) (t : TcrisHom A P), t.toLinearMap (b j).val ∈ P.fil (r j) :=
    fun j t => t.map_fil (r j) (Nat.le_of_lt (hr j)) ⟨(b j).val, (b j).property, rfl⟩
  have hY' : ∀ j t, Y' j t ∈ P.fil (r j) := fun j t => (P.fil (r j)).add_mem (hY j t) (hbt j t)
  have hdiv' : ∀ j t, P.divFrob (r j) (Nat.le_of_lt (hr j)) ⟨Y' j t, hY' j t⟩ =
      qW j • Y' (finNext hd₁ j) t + t.toLinearMap (c' j) := by
    intro j t
    calc P.divFrob (r j) (Nat.le_of_lt (hr j)) ⟨Y' j t, hY' j t⟩
        = P.divFrob (r j) (Nat.le_of_lt (hr j)) ⟨Y j t, hY j t⟩ +
            P.divFrob (r j) (Nat.le_of_lt (hr j)) ⟨t.toLinearMap (b j).val, hbt j t⟩ :=
          map_add (P.divFrob (r j) (Nat.le_of_lt (hr j))) ⟨Y j t, hY j t⟩
            ⟨t.toLinearMap (b j).val, hbt j t⟩
      _ = (qW j • Y (finNext hd₁ j) t + t.toLinearMap (c j)) +
            t.toLinearMap (A.divFrob (r j) (b j)) :=
          congrArg₂ (· + ·) (hdiv j t)
            (t.comm_divFrob (r j) (Nat.le_of_lt (hr j)) (b j)).symm
      _ = qW j • (Y (finNext hd₁ j) t + t.toLinearMap (b (finNext hd₁ j)).val) +
            t.toLinearMap (c j - (qW j • (b (finNext hd₁ j)).val - A.divFrob (r j) (b j))) := by
          rw [smul_add, map_sub, map_sub, map_smul]
          abel
  have hequiv' : ∀ (g : Γ) (j : Fin d₁) (t : TcrisHom A P),
      Y' j (TcrisHom.galAction A P g t) = P.galAct g (Y' j t) := fun g j t =>
    (congrArg (· + (TcrisHom.galAction A P g t).toLinearMap (b j).val) (hequiv g j t)).trans
      (map_add (P.galAct g) (Y j t) (t.toLinearMap (b j).val)).symm
  -- the normalized defect vanishes
  have hc'_good : ∀ (j : Fin d₁) (l : Fin d₂), ¬ s l < r (finNext hd₁ j) → c' j l = 0 := by
    intro j l hnb
    change c j l - (qW j • (b (finNext hd₁ j)).val - A.divFrob (r j) (b j)) l = 0
    rw [hb j l hnb, sub_self]
  have hc'0 : ∀ (j : Fin d₁) (l : Fin d₂), c' j l = 0 := by
    intro j l
    by_cases hbad : s l < r (finNext hd₁ j)
    · obtain ⟨n, j₀, i₀, hne, hj, hl, hchain⟩ :=
        exists_diag_chain_cte hd₁ hd₂ r s (finNext hd₁ j) l
          ⟨0, fun h => by
            have h' : r (finNext hd₁ j) = s l := h
            omega⟩
      have hjn : (finNext hd₁)^[n] j₀ = j := by
        have h1 : finNext hd₁ ((finNext hd₁)^[n] j₀) = finNext hd₁ j :=
          (Function.iterate_succ_apply' (finNext hd₁) n j₀).symm.trans hj
        have h2 := congrArg (finPrev hd₁) h1
        rwa [finPrev_finNext, finPrev_finNext] at h2
      have hkey := TcrisHom.cyclic_defect_eq_zero_of_chain hp5 hperf ι ψ hfix hψ_K0 hd₁ r hr u
        hd₂ s hs v c' Y' hY' hdiv' hequiv' j₀ i₀ n hne (hr2 j₀) (hs2 i₀) hchain
        (fun m hm => by
          have heqm := hchain (m + 1) (by omega) (by omega)
          refine hc'_good _ _ ?_
          rw [← Function.iterate_succ_apply' (finNext hd₁) m j₀, heqm]
          exact lt_irrefl _)
        (by rw [hj, hl]; exact hbad)
      rw [hjn, hl] at hkey
      exact hkey
    · exact hc'_good j l hbad
  funext l
  have h := hc'0 j l
  change c j l - (qW j • (b (finNext hd₁ j)).val - A.divFrob (r j) (b j)) l = 0 at h
  exact (sub_eq_zero.mp h).symm

/-- **Mixed-weight `Ext¹`-injectivity for two cyclic objects.** Let `k` be a finite field and
`p ≥ 5`. Consider a cyclic quotient of weights `r` and a cyclic kernel of weights `s`, all
weights being at most `p - 3`. If no diagonal of the weight grid `(j, l) ↦ (r j, s l)` consists
of equal nodes only, then every extension whose crystalline realization splits
Galois-equivariantly is split. -/
theorem TcrisHom.unram_ext1Injective_CC_of_no_equal_diagonal (hp5 : 5 ≤ p)
    {k : Type u} [Field k] [CharP k p] [Fintype k]
    (hperf : Function.Surjective (frobenius k p)) (ι : k →+* OFlat (p := p))
    {Γ : Type w} [Group Γ] (ψ : Γ →* Gp p) (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (hψ_K0 : ∀ g : Gp p, (∀ x : k, g • ι x = ι x) → g ∈ Set.range ψ)
    {d₁ : ℕ} (hd₁ : 0 < d₁) (r : Fin d₁ → ℕ) (hr : ∀ j, r j < p - 1) (u : kˣ)
    {d₂ : ℕ} (hd₂ : 0 < d₂) (s : Fin d₂ → ℕ) (hs : ∀ l, s l < p - 1) (v : kˣ)
    (hr2 : ∀ j, r j + 2 < p) (hs2 : ∀ l, s l + 2 < p)
    (hdiag : ∀ (j : Fin d₁) (l : Fin d₂), ∃ i : ℕ,
      r ((finNext hd₁)^[i] j) ≠ s ((finNext hd₂)^[i] l)) :
    letI : Fact p.Prime := ⟨hp.out⟩
    TcrisHom.UnramExt1Injective (AcrisModUnramTarget (p := p) ι 1 ψ hfix)
      (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₁ hd₁ r hr u)
      (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₂ hd₂ s hs v) :=
  TcrisHom.unram_ext1Injective_CC_of_cochain hp5 hperf ι ψ hfix hψ_K0 hd₁ r hr u hd₂ s hs v
    hr2 hs2 (FLModule.cyclicSimpleWittModOne_exists_cochain_of_no_equal_diagonal hperf hd₁ r u
      hd₂ s hs v hdiag)

/-- **Mixed-weight `Ext¹`-injectivity for two cyclic objects without morphisms.** Let `k` be a
finite field and `p ≥ 5`. Consider a cyclic quotient of weights `r` and a cyclic kernel of
weights `s`, all weights being at most `p - 3`. Assume that every filtered matrix `β` which is
compatible with the divided Frobenii vanishes, i.e. that there is no nonzero morphism from the
quotient to the kernel, in coordinates. Then every extension whose crystalline realization
splits Galois-equivariantly is split. -/
theorem TcrisHom.unram_ext1Injective_CC_of_hom_matrix_eq_zero (hp5 : 5 ≤ p)
    {k : Type u} [Field k] [CharP k p] [Fintype k]
    (hperf : Function.Surjective (frobenius k p)) (ι : k →+* OFlat (p := p))
    {Γ : Type w} [Group Γ] (ψ : Γ →* Gp p) (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (hψ_K0 : ∀ g : Gp p, (∀ x : k, g • ι x = ι x) → g ∈ Set.range ψ)
    {d₁ : ℕ} (hd₁ : 0 < d₁) (r : Fin d₁ → ℕ) (hr : ∀ j, r j < p - 1) (u : kˣ)
    {d₂ : ℕ} (hd₂ : 0 < d₂) (s : Fin d₂ → ℕ) (hs : ∀ l, s l < p - 1) (v : kˣ)
    (hr2 : ∀ j, r j + 2 < p) (hs2 : ∀ l, s l + 2 < p)
    (hhom : ∀ β : Fin d₁ → Fin d₂ → k, (∀ j l, s l < r j → β j l = 0) →
      (∀ (j : Fin d₁) (l : Fin d₂),
        (if (finNext hd₁ j).val = 0 then u.val else 1) * β (finNext hd₁ j) l =
          if s (finPrev hd₂ l) = r j then
            (if l.val = 0 then v.val else 1) * (β j (finPrev hd₂ l)) ^ p else 0) →
      ∀ j l, β j l = 0) :
    letI : Fact p.Prime := ⟨hp.out⟩
    TcrisHom.UnramExt1Injective (AcrisModUnramTarget (p := p) ι 1 ψ hfix)
      (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₁ hd₁ r hr u)
      (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₂ hd₂ s hs v) :=
  TcrisHom.unram_ext1Injective_CC_of_cochain hp5 hperf ι ψ hfix hψ_K0 hd₁ r hr u hd₂ s hs v
    hr2 hs2 (FLModule.cyclicSimpleWittModOne_exists_cochain_of_hom_matrix_eq_zero hperf hd₁ r u
      hd₂ s hs v hhom)

/-- **Mixed-weight `Ext¹`-injectivity for cyclic objects with disjoint weights.** Over a finite
field and for `p ≥ 5`, an extension of a cyclic object by a cyclic object, with weights at most
`p - 3` and no weight in common, splits as soon as its crystalline realization splits
Galois-equivariantly. -/
theorem TcrisHom.unram_ext1Injective_CC_of_disjoint_weights (hp5 : 5 ≤ p)
    {k : Type u} [Field k] [CharP k p] [Fintype k]
    (hperf : Function.Surjective (frobenius k p)) (ι : k →+* OFlat (p := p))
    {Γ : Type w} [Group Γ] (ψ : Γ →* Gp p) (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (hψ_K0 : ∀ g : Gp p, (∀ x : k, g • ι x = ι x) → g ∈ Set.range ψ)
    {d₁ : ℕ} (hd₁ : 0 < d₁) (r : Fin d₁ → ℕ) (hr : ∀ j, r j < p - 1) (u : kˣ)
    {d₂ : ℕ} (hd₂ : 0 < d₂) (s : Fin d₂ → ℕ) (hs : ∀ l, s l < p - 1) (v : kˣ)
    (hr2 : ∀ j, r j + 2 < p) (hs2 : ∀ l, s l + 2 < p)
    (hdisj : ∀ (j : Fin d₁) (l : Fin d₂), r j ≠ s l) :
    letI : Fact p.Prime := ⟨hp.out⟩
    TcrisHom.UnramExt1Injective (AcrisModUnramTarget (p := p) ι 1 ψ hfix)
      (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₁ hd₁ r hr u)
      (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₂ hd₂ s hs v) :=
  TcrisHom.unram_ext1Injective_CC_of_no_equal_diagonal hp5 hperf ι ψ hfix hψ_K0 hd₁ r hr u
    hd₂ s hs v hr2 hs2 (fun j l => ⟨0, hdisj j l⟩)

/-! ### Primitive weights -/

/-- If a diagonal of the weight grid consists of equal nodes only and `r` is primitive, then the
period of `r` divides the period of `s`. -/
private lemma mod_eq_zero_of_equal_diagonal_cte {d₁ d₂ : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (r : Fin d₁ → ℕ) (s : Fin d₂ → ℕ) (hprim : IsPrimitivePeriod hd₁ r)
    (j : Fin d₁) (l : Fin d₂)
    (hall : ∀ i : ℕ, r ((finNext hd₁)^[i] j) = s ((finNext hd₂)^[i] l)) : d₂ % d₁ = 0 := by
  have hl : (finNext hd₂)^[d₂] l = l := by simpa using finNext_iterate_mul_cte hd₂ 1 l
  have hper : ∀ i, r ((finNext hd₁)^[i + d₂] j) = r ((finNext hd₁)^[i] j) := by
    intro i
    rw [hall (i + d₂), hall i, Function.iterate_add_apply, hl]
  refine hprim ⟨d₂ % d₁, Nat.mod_lt _ hd₁⟩ (fun x => ?_)
  have h := hper (x.val + d₁ - j.val)
  have e1 : (finNext hd₁)^[x.val + d₁ - j.val] j = x := by
    apply Fin.ext
    rw [finNext_iterate_val]
    have h1 : j.val + (x.val + d₁ - j.val) = x.val + d₁ := by have := j.isLt; omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
  have e2 : (finNext hd₁)^[x.val + d₁ - j.val + d₂] j =
      ⟨(x.val + d₂ % d₁) % d₁, Nat.mod_lt _ hd₁⟩ := by
    apply Fin.ext
    rw [finNext_iterate_val]
    change (j.val + (x.val + d₁ - j.val + d₂)) % d₁ = (x.val + d₂ % d₁) % d₁
    have h1 : j.val + (x.val + d₁ - j.val + d₂) = x.val + d₂ + d₁ := by have := j.isLt; omega
    rw [h1, Nat.add_mod_right, Nat.add_mod_mod]
  rw [e1, e2] at h
  exact h

/-- **Mixed-weight `Ext¹`-injectivity for primitive cyclic objects of different periods.** Over
a finite field and for `p ≥ 5`, an extension of a primitive cyclic object by a primitive cyclic
object of a different period, with weights at most `p - 3`, splits as soon as its crystalline
realization splits Galois-equivariantly. -/
theorem TcrisHom.unram_ext1Injective_CC_of_primitive_of_period_ne (hp5 : 5 ≤ p)
    {k : Type u} [Field k] [CharP k p] [Fintype k]
    (hperf : Function.Surjective (frobenius k p)) (ι : k →+* OFlat (p := p))
    {Γ : Type w} [Group Γ] (ψ : Γ →* Gp p) (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (hψ_K0 : ∀ g : Gp p, (∀ x : k, g • ι x = ι x) → g ∈ Set.range ψ)
    {d₁ : ℕ} (hd₁ : 0 < d₁) (r : Fin d₁ → ℕ) (hr : ∀ j, r j < p - 1) (u : kˣ)
    {d₂ : ℕ} (hd₂ : 0 < d₂) (s : Fin d₂ → ℕ) (hs : ∀ l, s l < p - 1) (v : kˣ)
    (hr2 : ∀ j, r j + 2 < p) (hs2 : ∀ l, s l + 2 < p)
    (hprim₁ : IsPrimitivePeriod hd₁ r) (hprim₂ : IsPrimitivePeriod hd₂ s) (hdne : d₁ ≠ d₂) :
    letI : Fact p.Prime := ⟨hp.out⟩
    TcrisHom.UnramExt1Injective (AcrisModUnramTarget (p := p) ι 1 ψ hfix)
      (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₁ hd₁ r hr u)
      (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₂ hd₂ s hs v) := by
  refine TcrisHom.unram_ext1Injective_CC_of_no_equal_diagonal hp5 hperf ι ψ hfix hψ_K0 hd₁ r hr u
    hd₂ s hs v hr2 hs2 (fun j l => ?_)
  by_contra hcon
  push Not at hcon
  have h1 := mod_eq_zero_of_equal_diagonal_cte hd₁ hd₂ r s hprim₁ j l hcon
  have h2 := mod_eq_zero_of_equal_diagonal_cte hd₂ hd₁ s r hprim₂ l j (fun i => (hcon i).symm)
  exact hdne (Nat.dvd_antisymm (Nat.dvd_of_mod_eq_zero h1) (Nat.dvd_of_mod_eq_zero h2))

/-- **Mixed-weight `Ext¹`-injectivity for cyclic objects of the same period.** Over a finite
field and for `p ≥ 5`, an extension of a cyclic object of weights `r` by a cyclic object of the
same period and of weights `s`, with weights at most `p - 3`, splits as soon as its crystalline
realization splits Galois-equivariantly, provided that `r` is not a cyclic shift of `s`. -/
theorem TcrisHom.unram_ext1Injective_CC_of_not_shift (hp5 : 5 ≤ p)
    {k : Type u} [Field k] [CharP k p] [Fintype k]
    (hperf : Function.Surjective (frobenius k p)) (ι : k →+* OFlat (p := p))
    {Γ : Type w} [Group Γ] (ψ : Γ →* Gp p) (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (hψ_K0 : ∀ g : Gp p, (∀ x : k, g • ι x = ι x) → g ∈ Set.range ψ)
    {d : ℕ} (hd : 0 < d) (r s : Fin d → ℕ) (hr : ∀ j, r j < p - 1) (hs : ∀ l, s l < p - 1)
    (u v : kˣ) (hr2 : ∀ j, r j + 2 < p) (hs2 : ∀ l, s l + 2 < p)
    (hns : ∀ a : Fin d, ∃ j : Fin d, r j ≠ s ⟨(j.val + a.val) % d, Nat.mod_lt _ hd⟩) :
    letI : Fact p.Prime := ⟨hp.out⟩
    TcrisHom.UnramExt1Injective (AcrisModUnramTarget (p := p) ι 1 ψ hfix)
      (FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r hr u)
      (FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd s hs v) := by
  refine TcrisHom.unram_ext1Injective_CC_of_no_equal_diagonal hp5 hperf ι ψ hfix hψ_K0 hd r hr u
    hd s hs v hr2 hs2 (fun j l => ?_)
  by_contra hcon
  push Not at hcon
  obtain ⟨x, hx⟩ := hns ⟨(l.val + d - j.val) % d, Nat.mod_lt _ hd⟩
  apply hx
  have h := hcon (x.val + d - j.val)
  have e1 : (finNext hd)^[x.val + d - j.val] j = x := by
    apply Fin.ext
    rw [finNext_iterate_val]
    have h1 : j.val + (x.val + d - j.val) = x.val + d := by have := j.isLt; omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
  have e2 : (finNext hd)^[x.val + d - j.val] l =
      ⟨(x.val + (l.val + d - j.val) % d) % d, Nat.mod_lt _ hd⟩ := by
    apply Fin.ext
    rw [finNext_iterate_val]
    change (l.val + (x.val + d - j.val)) % d = (x.val + (l.val + d - j.val) % d) % d
    have h1 : l.val + (x.val + d - j.val) = x.val + (l.val + d - j.val) := by
      have := j.isLt; omega
    rw [h1, Nat.add_mod_mod]
  rw [e1, e2] at h
  exact h

end New.Congruences.FontaineLaffaille
