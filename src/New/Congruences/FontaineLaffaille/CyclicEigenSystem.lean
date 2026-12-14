/-
Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
-/
import New.Congruences.FontaineLaffaille.CyclicTameExt

/-!
# The eigen-projections of a period system of a cyclic kernel

Let `(c, Y)` be a Frobenius defect tuple with an equivariant period system for a cyclic quotient
of weights `r` and a cyclic kernel of weights `s` over a finite field `k`. The periods of the
kernel form a line over the field `K` with `p ^ d₂` elements; projecting the period system to
the eigen-lines of `K` gives elements `H j i` of `A_cris / p`, one for every node `(j, i)` of
the weight grid, next to the basis values `τ i` of one nonzero period.

`TcrisHom.exists_cyclic_eigen_system` records what is used about them:

* `H j i ∈ Fil^{r j}`, `τ i ∈ Fil^{s i}` and `τ i ∉ Fil^{s i + 1}`;
* the divided Frobenius maps `H j i` to `[q j] H (j + 1) (i + 1) - [c j (i + 1)] τ (i + 1)` and
  `τ i` to `[v i] τ (i + 1)`;
* every Galois element `g` which fixes `ι k` and acts on a finite field `k'` containing `k` and
  `K` through a power of the Frobenius multiplies `H j i` and `τ i` by one common unit
  Teichmüller scalar. The elements fixing `k'` are the case of the trivial power; a power of a
  Frobenius lift fixing `k` permutes the eigen-lines, and the reindexed sum is again an
  eigenvector.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

namespace New.Congruences.FontaineLaffaille

open New New.Period New.Variety Ideal Submodule Module Nat Polynomial

universe u w

variable {p : ℕ} [hp : ThePrime p]

omit hp in
private lemma pow_add_one_lt_pow_es (hp3 : 3 ≤ p) {d a : ℕ} (ha : a < d) :
    p ^ a + 1 < p ^ d := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  have h1 : p ^ a ≤ p ^ d' := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : 1 ≤ p ^ d' := Nat.one_le_pow _ _ (by omega)
  have h3 : p ^ d' * 3 ≤ p ^ d' * p := Nat.mul_le_mul_left _ hp3
  rw [pow_succ]
  omega

private lemma inv_pow_sub_eq_pow_es {K : Type*} [Field K] {ω : K} (hω : ω ≠ 0) {N a : ℕ}
    (ha : a ≤ N) (hN : ω ^ N = 1) : (ω⁻¹) ^ (N - a) = ω ^ a := by
  have hz : ω ^ (N - a) ≠ 0 := pow_ne_zero _ hω
  apply mul_right_cancel₀ hz
  rw [inv_pow, inv_mul_cancel₀ hz, ← pow_add, Nat.add_sub_cancel' ha, hN]

set_option maxHeartbeats 3200000 in
/-- **The eigen-projections of a period system.** Let `(c, Y)` be a Frobenius defect tuple with
an equivariant period system for a cyclic quotient of weights `r` and a cyclic kernel of weights
`s` over a finite field `k`. There are a finite field `k'` containing `k`, with an embedding
`ι'` in the tilt extending `ι`, elements `H j i ∈ Fil^{r j}` and `τ i ∈ Fil^{s i}` of
`A_cris / p` with `τ i ∉ Fil^{s i + 1}`, such that the divided Frobenius maps `H j i` to
`[q j] H (j + 1) (i + 1) + [-c j (i + 1)] τ (i + 1)` and `τ i` to `[v i] τ (i + 1)`, and such
that every Galois element fixing `ι k` and acting on `ι' k'` through a power of the Frobenius
multiplies `H j i` and `τ i` by one common unit Teichmüller scalar. -/
theorem TcrisHom.exists_cyclic_eigen_system (hp3 : 3 ≤ p)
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
      Y j (TcrisHom.galAction _ _ g t) =
        (AcrisModUnramTarget (p := p) ι 1 ψ hfix).galAct g (Y j t)) :
    ∃ (k' : Type u) (_ : Field k') (_ : CharP k' p) (_ : Fintype k')
      (ι' : k' →+* OFlat (p := p))
      (H : Fin d₁ → Fin d₂ → AcrisMod (p := p) 1) (τ : Fin d₂ → AcrisMod (p := p) 1)
      (hH : ∀ j i, H j i ∈ AcrisMod.fil (p := p) 1 (r j))
      (hτ : ∀ i, τ i ∈ AcrisMod.fil (p := p) 1 (s i)),
      (∀ x : k, ∃ x' : k', ι' x' = ι x) ∧
      (∀ i, τ i ∉ AcrisMod.fil (p := p) 1 (s i + 1)) ∧
      (∀ j i, AcrisMod.divFrob (p := p) 1 (r j) (Nat.le_of_lt (hr j)) ⟨H j i, hH j i⟩ =
        AcrisMod.teich (ι (if (finNext hd₁ j).val = 0 then u.val else 1)) *
            H (finNext hd₁ j) (finNext hd₂ i) +
          AcrisMod.teich (ι (-(c j (finNext hd₂ i)))) * τ (finNext hd₂ i)) ∧
      (∀ i, AcrisMod.divFrob (p := p) 1 (s i) (Nat.le_of_lt (hs i)) ⟨τ i, hτ i⟩ =
        AcrisMod.teich (ι (if (finNext hd₂ i).val = 0 then v.val else 1)) *
          τ (finNext hd₂ i)) ∧
      (∀ g : Gp p, (∀ x : k, g • ι x = ι x) →
        (∃ n : ℕ, ∀ x : k', g • ι' x = ι' (x ^ p ^ n)) →
        ∀ (j : Fin d₁) (i : Fin d₂), ∃ ω : OFlat (p := p), IsUnit ω ∧
          AcrisMod.galAct (p := p) 1 g (H j i) = AcrisMod.teich ω * H j i ∧
          AcrisMod.galAct (p := p) 1 g (τ i) = AcrisMod.teich ω * τ i) := by
  classical
  have : Fact p.Prime := ⟨hp.out⟩
  have hp3 : 3 ≤ p := by omega
  have hp0 : p ≠ 0 := by omega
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
  -- the Galois action
  have hgal : ∀ g : Gp p, (∀ x : k, g • ι x = ι x) →
      (∃ n : ℕ, ∀ x : k', g • ι' x = ι' (x ^ p ^ n)) →
      ∀ (j : Fin d₁) (i : Fin d₂), ∃ ω' : OFlat (p := p), IsUnit ω' ∧
        AcrisMod.galAct (p := p) 1 g (H j i) = AcrisMod.teich ω' * H j i ∧
        AcrisMod.galAct (p := p) 1 g (τ i) = AcrisMod.teich ω' * τ i := by
    rintro g hgk ⟨n, hgn⟩ j i
    obtain ⟨γ, rfl⟩ := hψ_K0 g hgk
    -- the permutation of the field with `p ^ d₂` elements induced by `g`
    let σ : K → K := fun y => y ^ p ^ n
    have hσ : ∀ y : K, σ y = iterateFrobenius K p n y := fun y => by
      rw [iterateFrobenius_def]
    have hσ_inj : Function.Injective σ := fun x y hxy =>
      (iterateFrobenius K p n).injective (by rw [← hσ, ← hσ]; exact hxy)
    have hσ_bij : Function.Bijective σ := Finite.injective_iff_bijective.mp hσ_inj
    have hσpow : ∀ (y : K) (m : ℕ), σ (y ^ m) = σ y ^ m := fun y m => by
      change (y ^ m) ^ p ^ n = (y ^ p ^ n) ^ m
      rw [← pow_mul, ← pow_mul, mul_comm]
    have hgθ : ∀ y : K, ψ γ • θ y = θ (σ y) := fun y => by
      change ψ γ • ι' (jK y) = ι' (jK (y ^ p ^ n))
      rw [hgn, map_pow jK]
    have hfixθ : ∀ (y : K) (m : ℕ), ψ γ • (θ y ^ m) = θ (σ y) ^ m := fun y m => by
      rw [← map_pow, hgθ, hσpow, map_pow]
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
    have hγstar : ∀ x : K, TcrisHom.galAction A P γ (star x) = star (ω * σ x) := by
      intro x
      refine TcrisHom.cyclic_ext hperf hd₂ s hs v P _ _ (fun l => ?_)
      have h1 : AcrisMod.galAct (p := p) 1 (ψ γ) (AcrisMod.teich (θ x ^ (p ^ l.val)) * τ l) =
          AcrisMod.teich (θ (ω * σ x) ^ (p ^ l.val)) * τ l := by
        rw [map_mul (AcrisMod.galAct (p := p) 1 (ψ γ)), AcrisMod.galAct_teich, hfixθ, hgτ l,
          map_mul θ, mul_pow, AcrisMod.teich_mul]
        ring
      have h2 : AcrisMod.galAct (p := p) 1 (ψ γ) (AcrisMod.teich (θ x ^ (p ^ l.val)) * τ l) =
          (TcrisHom.galAction A P γ (star x)).toLinearMap (Pi.single l (1 : k) : Fin d₂ → k) :=
        congrArg (AcrisMod.galAct (p := p) 1 (ψ γ)) (hstar_τ x l)
      exact h2.symm.trans (h1.trans (hstar_τ (ω * σ x) l))
    have hY1 : ∀ x : K,
        AcrisMod.galAct (p := p) 1 (ψ γ) (Yv j (star x)) = Yv j (star (ω * σ x)) := fun x =>
      (hequiv γ j (star x)).symm.trans (congrArg (Y j) (hγstar x))
    have hai : ∀ x : K, a i (ω⁻¹ * x) = ω ^ (p ^ i.val) * a i x := by
      intro x
      change (ω⁻¹ * x) ^ (p ^ d₂ - 1 - p ^ i.val) =
        ω ^ (p ^ i.val) * x ^ (p ^ d₂ - 1 - p ^ i.val)
      rw [mul_pow, inv_pow_sub_eq_pow_es hω0
        (by have := pow_add_one_lt_pow_es hp3 i.isLt; omega) hωN]
    have haσ : ∀ x : K, σ (a i x) = a i (σ x) := fun x => hσpow x _
    have hHgal : AcrisMod.galAct (p := p) 1 (ψ γ) (H j i) =
        AcrisMod.teich (θ ω ^ (p ^ i.val)) * H j i := by
      calc AcrisMod.galAct (p := p) 1 (ψ γ) (H j i)
          = ∑ x : K, AcrisMod.teich (θ (a i (σ x))) * Yv j (star (ω * σ x)) := by
            change AcrisMod.galAct (p := p) 1 (ψ γ)
              (∑ x : K, AcrisMod.teich (θ (a i x)) * Yv j (star x)) = _
            rw [map_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [map_mul (AcrisMod.galAct (p := p) 1 (ψ γ)), AcrisMod.galAct_teich, hgθ, haσ,
              hY1]
        _ = ∑ y : K, AcrisMod.teich (θ (a i (ω⁻¹ * y))) * Yv j (star y) := by
            refine Fintype.sum_equiv
              ((Equiv.ofBijective σ hσ_bij).trans (Equiv.mulLeft₀ ω hω0)) _ _ fun x => ?_
            change _ = AcrisMod.teich (θ (a i (ω⁻¹ * (ω * σ x)))) * Yv j (star (ω * σ x))
            rw [inv_mul_cancel_left₀ hω0]
        _ = AcrisMod.teich (θ ω ^ (p ^ i.val)) * H j i := by
            change _ = AcrisMod.teich (θ ω ^ (p ^ i.val)) *
              ∑ x : K, AcrisMod.teich (θ (a i x)) * Yv j (star x)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [hai y, map_mul θ, map_pow θ ω, AcrisMod.teich_mul, mul_assoc]
    exact ⟨θ ω ^ (p ^ i.val), ((IsUnit.mk0 ω hω0).map θ).pow _, hHgal, hgτ i⟩
  exact ⟨k', hk'F, hk'C, hk'Ft, ι', H, τ, hH, hτ, fun x => ⟨jk x, hjk x⟩,
    fun i => TcrisHom.cyclic_apply_single_not_mem_fil_succ hperf hd₂ s hs v P t₀ ht₀ i,
    hEP, hdivτ, hgal⟩

end New.Congruences.FontaineLaffaille
