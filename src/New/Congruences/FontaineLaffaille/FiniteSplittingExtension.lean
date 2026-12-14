/-
Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
-/
import New.Congruences.FontaineLaffaille.PrimitiveCyclicFinite

/-!
# Finite splitting extensions for Fontaine–Laffaille modules over finite fields

Over a finite field `k`, a simple Fontaine–Laffaille module need not be primitive cyclic, so the
dévissage `FLModule.HasPrimitiveCyclicDevissage` is not available over `k` itself. This file
shows that it becomes available after a finite extension of `k`, and uses the finite Galois
descent of `PrimitiveCyclicFinite` to prove the level-one statements without dévissage hypotheses.

* `FLModule.exists_cyclicSimple_hom_of_finite`: a nonzero finite module over a finite field
  receives a nonzero morphism from a cyclic object (pigeonhole on the finite carrier).
* `FLModule.exists_primitive_hom_of_cyclicSimple_hom_of_fixed_non_root`: the primitive splitting
  lemma, with algebraic closedness replaced by the root-selection property it actually uses.
* `FLModule.exists_finiteExtension_primitive_hom`: after a finite extension, a nonzero module
  receives a nonzero morphism from a primitive cyclic object.
* `FLModule.baseChange_baseChange_iso`, `FLModule.cyclicSimple_baseChange_iso`: transitivity of
  base change, and base change of a cyclic object.
* `FLModule.exists_finiteExtension_hasPrimitiveCyclicDevissage_pair`: two finite modules over a
  finite field acquire a primitive cyclic dévissage over a common finite extension.
* `TcrisHom.unram_full_faithful_and_ext1Injective_finite`: for `p ≥ 5` and a finite field `k`,
  the level-one realization is faithful, full and `Ext¹`-injective on all pairs of finite
  Fontaine–Laffaille modules over `k`.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1200000

namespace New.Congruences.FontaineLaffaille

open New New.Period New.Variety Ideal Submodule Nat TensorProduct Polynomial

open private baseChangeDivFrobRaw baseChangeDivFrobRaw_tmul from
  New.Congruences.FontaineLaffaille.UnramifiedFLComparison

universe u

variable {p : ℕ} [hp : ThePrime p]

/-! ## A cyclic object mapping to a nonzero module over a finite field -/

/-- **Pigeonhole over a finite field.** Every nonzero finite Fontaine–Laffaille module over a
finite field receives a nonzero morphism from a cyclic object `FLModule.cyclicSimple k d r 1`. -/
theorem FLModule.exists_cyclicSimple_hom_of_finite
    (k : Type*) [Field k] [CharP k p] [Finite k]
    (M : FLModule k (frobenius k p) p) [Module.Finite k M.Carrier] [Nontrivial M.Carrier] :
    ∃ (d : ℕ) (hd : 0 < d) (r : Fin d → ℕ) (hr : ∀ j : Fin d, r j < p - 1)
      (f : FLModule.Hom (FLModule.cyclicSimple (p := p) k d hd r hr 1) M),
      f.toLinearMap ≠ 0 := by
  classical
  have hp2 : 2 ≤ p := hp.out.two_le
  have hperf : Function.Surjective (frobenius k p) :=
    Finite.surjective_of_injective (frobenius_inj k p)
  let σ : k ≃+* k := RingEquiv.ofBijective (frobenius k p) ⟨frobenius_inj k p, hperf⟩
  have : Finite M.Carrier := Module.finite_of_finite k
  have hlast : ∀ x : M.Carrier, x ≠ 0 → x ∉ M.fil (p - 2 + 1) := fun x hx hmem => hx (by
    have h1 : p - 2 + 1 = p - 1 := by omega
    rw [h1, M.fil_top] at hmem
    exact (Submodule.mem_bot k).mp hmem)
  have hex : ∀ x : M.Carrier, x ≠ 0 → ∃ i, x ∉ M.fil (i + 1) := fun x hx => ⟨p - 2, hlast x hx⟩
  let NZ := { x : M.Carrier // x ≠ 0 }
  let ν : NZ → ℕ := fun x => Nat.find (hex x.1 x.2)
  have hν_not : ∀ x : NZ, x.1 ∉ M.fil (ν x + 1) := fun x => Nat.find_spec (hex x.1 x.2)
  have hν_lt : ∀ x : NZ, ν x < p - 1 := fun x => by
    have h : ν x ≤ p - 2 := Nat.find_min' (hex x.1 x.2) (hlast x.1 x.2)
    omega
  have hν_mem : ∀ x : NZ, x.1 ∈ M.fil (ν x) := fun x => by
    obtain ⟨m, hm⟩ : ∃ m, m = ν x := ⟨_, rfl⟩
    rw [← hm]
    cases m with
    | zero => rw [M.fil_zero]; trivial
    | succ n =>
      by_contra hnot
      have h : ν x ≤ n := Nat.find_min' (hex x.1 x.2) hnot
      omega
  -- The divided Frobenius at the jump of a nonzero element is nonzero.
  have hT_ne : ∀ x : NZ, M.divFrob (ν x) ⟨x.1, hν_mem x⟩ ≠ 0 := by
    intro x hdiv0
    have hbij := M.grSumDivFrob_bijective (σ := σ) (fun y => charP_nsmul_eq_zero (p := p) (k := k) y)
    let u : ∀ r : Fin (p - 1), M.gr r.1 :=
      Pi.single ⟨ν x, hν_lt x⟩ (Submodule.Quotient.mk ⟨x.1, hν_mem x⟩)
    have hu0 : M.grSumDivFrob (σ := σ) (fun y => charP_nsmul_eq_zero (p := p) (k := k) y) u = 0 := by
      change ∑ r : Fin (p - 1), M.grDivFrob (σ := σ) _ r.1 (u r) = 0
      rw [Finset.sum_eq_single ⟨ν x, hν_lt x⟩]
      · simp only [u, Pi.single_eq_same]
        exact hdiv0
      · intro r _ hr
        simp [u, Pi.single_eq_of_ne hr]
        exact map_zero _
      · intro h; exact absurd (Finset.mem_univ _) h
    have hu_eq : u = 0 := hbij.1 (hu0.trans (map_zero _).symm)
    have hq0 : (Submodule.Quotient.mk ⟨x.1, hν_mem x⟩ : M.gr (ν x)) = 0 := by
      have := congrFun hu_eq ⟨ν x, hν_lt x⟩
      simpa [u] using this
    exact hν_not x
      ((Submodule.Quotient.mk_eq_zero ((M.fil (ν x + 1)).submoduleOf (M.fil (ν x)))).mp hq0)
  let T : NZ → NZ := fun x => ⟨M.divFrob (ν x) ⟨x.1, hν_mem x⟩, hT_ne x⟩
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : M.Carrier)
  let c₀ : NZ := ⟨x₀, hx₀⟩
  have : Finite NZ := Subtype.finite
  obtain ⟨n₁, n₂, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => T^[n] c₀)
  have hlt_pair : ∃ a b : ℕ, a < b ∧ T^[a] c₀ = T^[b] c₀ := by
    rcases lt_or_gt_of_ne hne with h1 | h2
    · exact ⟨n₁, n₂, h1, heq⟩
    · exact ⟨n₂, n₁, h2, heq.symm⟩
  rcases hlt_pair with ⟨a, n₂, hab, hper⟩
  let d : ℕ := n₂ - a
  have hd : 0 < d := by omega
  let y : Fin d → NZ := fun j => T^[a + j.val] c₀
  let r : Fin d → ℕ := fun j => ν (y j)
  have hr : ∀ j : Fin d, r j < p - 1 := fun j => hν_lt (y j)
  let v : Fin d → M.Carrier := fun j => (y j).1
  have hv_fil : ∀ j : Fin d, v j ∈ M.fil (r j) := fun j => hν_mem (y j)
  have hv_frob : ∀ j : Fin d, M.divFrob (r j) ⟨v j, hv_fil j⟩ = v (finNext hd j) := by
    intro j
    change (T (y j)).1 = (y (finNext hd j)).1
    apply congrArg Subtype.val
    dsimp only [y]
    rw [← Function.iterate_succ_apply' T (a + j.val) c₀]
    change T^[a + j.val + 1] c₀ = T^[a + (j.val + 1) % d] c₀
    by_cases hj : j.val + 1 = d
    · have h1 : a + j.val + 1 = n₂ := by omega
      have h2 : (j.val + 1) % d = 0 := by rw [hj, Nat.mod_self]
      rw [h1, h2, add_zero]
      exact hper.symm
    · have hlt : j.val + 1 < d := by omega
      rw [Nat.mod_eq_of_lt hlt, add_assoc]
  let f := FLModule.cyclicSimpleHomOfOrbit (p := p) d hd r hr v hv_fil hv_frob
  have hf_ne : f.toLinearMap ≠ 0 := by
    intro hf0
    have hv0 : v ⟨0, hd⟩ = 0 := by
      have h1 := congrArg (fun (ψ : (Fin d → k) →ₗ[k] M.Carrier) => ψ (Pi.single ⟨0, hd⟩ (1 : k))) hf0
      rw [← FLModule.cyclicSimpleHomOfOrbit_single (p := p) d hd r hr v hv_fil hv_frob ⟨0, hd⟩]
      exact h1
    exact (y ⟨0, hd⟩).2 hv0
  exact ⟨d, hd, r, hr, f, hf_ne⟩

/-! ## Primitive splitting from a root-selection property -/

/-- If `X ^ (p ^ d) - X` splits over a field `k` of characteristic `p`, then every nonzero
polynomial of degree `< p ^ d` is nonzero at some `α` with `α ^ (p ^ d) = α`. -/
lemma exists_fixed_non_root_of_splits (k : Type*) [Field k] [CharP k p] (d : ℕ) (hd : 0 < d)
    (hsplits : (X ^ (p ^ d) - X : k[X]).Splits)
    (P : k[X]) (hP_ne : P ≠ 0) (hP_deg : P.natDegree < p ^ d) :
    ∃ α : k, α ^ (p ^ d) = α ∧ P.eval α ≠ 0 := by
  classical
  have hcard : ((X ^ (p ^ d) - X : k[X]).roots.toFinset).card = p ^ d := by
    let f : k[X] := X ^ (p ^ d) - X
    have hpd : 1 < p ^ d := one_lt_pow₀ hp.out.one_lt (by omega)
    have hdeg : f.natDegree = p ^ d := by
      have h1 : (X : k[X]).natDegree < (X ^ (p ^ d) : k[X]).natDegree := by
        rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
        exact hpd
      exact Polynomial.natDegree_sub_eq_left_of_natDegree_lt h1 |>.trans (Polynomial.natDegree_X_pow _)
    have hderiv : Polynomial.derivative f = -1 := by
      simp only [f, map_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X]
      have hcast : ((p ^ d : ℕ) : k) = 0 := by
        rw [Nat.cast_pow, CharP.cast_eq_zero k p, zero_pow (by omega)]
      rw [hcast, map_zero, zero_mul, zero_sub]
    have hsep : f.Separable := by
      rw [Polynomial.Separable, hderiv]
      exact isCoprime_one_right.neg_right
    have hnodup : f.roots.Nodup := Polynomial.nodup_roots hsep
    rw [Multiset.toFinset_card_of_nodup hnodup,
      (Polynomial.Splits.natDegree_eq_card_roots hsplits).symm, hdeg]
  -- Since `P.roots.toFinset.card ≤ P.natDegree < p ^ d = (X^(p^d) - X).roots.toFinset.card`,
  -- there exists `α` with `α ^ (p ^ d) = α` and `P.eval α ≠ 0`.
  have hcard_lt : P.roots.toFinset.card < ((X ^ (p ^ d) - X : k[X]).roots.toFinset).card := by
    rw [hcard]
    calc P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ < p ^ d := hP_deg
  obtain ⟨α, hα_root, hα_nroot⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  have hα_fix : α ^ (p ^ d) = α := by
    have hmem := Multiset.mem_toFinset.mp hα_root
    have hrt := (Polynomial.mem_roots (by
      intro h0
      have h1 := congrArg (fun q : k[X] => q.coeff 1) h0
      have hpd : 1 < p ^ d := one_lt_pow₀ hp.out.one_lt (by omega)
      simp [Polynomial.coeff_X_pow, Nat.ne_of_lt hpd] at h1)).mp hmem
    rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      sub_eq_zero] at hrt
    exact hrt
  have hP_eval : P.eval α ≠ 0 := by
    intro h0
    apply hα_nroot
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr h0)
  exact ⟨α, hα_fix, hP_eval⟩

/-- **Primitive splitting from root selection.** The primitive splitting lemma
`FLModule.exists_primitive_hom_of_cyclicSimple_hom`, over any field of characteristic `p` in
which nonzero polynomials of degree `< p ^ d` are nonzero at some fixed point of `x ↦ x ^ (p ^ d)`. -/
theorem FLModule.exists_primitive_hom_of_cyclicSimple_hom_of_fixed_non_root
    (k : Type*) [Field k] [CharP k p]
    {M : FLModule k (frobenius k p) p}
    (d : ℕ) (hd : 0 < d) (r : Fin d → ℕ) (hr : ∀ j : Fin d, r j < p - 1)
    (hroot : ∀ P : k[X], P ≠ 0 → P.natDegree < p ^ d → ∃ α : k, α ^ (p ^ d) = α ∧ P.eval α ≠ 0)
    (f : FLModule.Hom (FLModule.cyclicSimple (p := p) k d hd r hr 1) M)
    (hf : f.toLinearMap ≠ 0) :
    ∃ (e : ℕ) (he : 0 < e) (r' : Fin e → ℕ) (hr' : ∀ j : Fin e, r' j < p - 1),
      e ∣ d ∧ IsPrimitivePeriod he r' ∧
      ∃ g : FLModule.Hom (FLModule.cyclicSimple (p := p) k e he r' hr' 1) M,
        g.toLinearMap ≠ 0 := by
  classical
  -- Step 1: Let `e` be the minimal positive period of `r`.
  have hex_per : ∃ e : ℕ, 0 < e ∧ ∀ j : Fin d, r ⟨(j.val + e) % d, Nat.mod_lt _ hd⟩ = r j :=
    ⟨d, hd, fun j => by simp [Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]⟩
  let e : ℕ := Nat.find hex_per
  have he_spec := Nat.find_spec hex_per
  have he : 0 < e := he_spec.1
  have he_per : ∀ j : Fin d, r ⟨(j.val + e) % d, Nat.mod_lt _ hd⟩ = r j := he_spec.2
  have he_min : ∀ s : ℕ, 0 < s →
      (∀ j : Fin d, r ⟨(j.val + s) % d, Nat.mod_lt _ hd⟩ = r j) → e ≤ s := fun s hs hper =>
    Nat.find_min' hex_per ⟨hs, hper⟩
  have he_le : e ≤ d := he_min d hd (fun j => by simp [Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt])
  have he_mul_per : ∀ (q : ℕ) (j : Fin d), r ⟨(j.val + q * e) % d, Nat.mod_lt _ hd⟩ = r j := by
    intro q
    induction q with
    | zero => intro j; simp [Nat.mod_eq_of_lt j.isLt]
    | succ q ih =>
      intro j
      have h1 : (j.val + (q + 1) * e) % d = ((j.val + q * e) % d + e) % d := by
        rw [add_mul, one_mul, ← add_assoc, Nat.mod_add_mod]
      have hfin : (⟨(j.val + (q + 1) * e) % d, Nat.mod_lt _ hd⟩ : Fin d) =
          ⟨((⟨(j.val + q * e) % d, Nat.mod_lt _ hd⟩ : Fin d).val + e) % d, Nat.mod_lt _ hd⟩ :=
        Fin.ext h1
      rw [hfin, he_per, ih]
  -- Prove `e ∣ d` by division with remainder.
  have hedvd : e ∣ d := by
    rw [Nat.dvd_iff_mod_eq_zero]
    by_contra hrem
    have hrem_pos : 0 < d % e := Nat.pos_of_ne_zero hrem
    have hrem_lt : d % e < e := Nat.mod_lt d he
    have hrem_per : ∀ j : Fin d, r ⟨(j.val + d % e) % d, Nat.mod_lt _ hd⟩ = r j := by
      intro j
      have hdiv : d = e * (d / e) + d % e := (Nat.div_add_mod d e).symm
      have h1 : (j.val + d % e + (d / e) * e) % d = j.val := by
        have hsum : j.val + d % e + (d / e) * e = j.val + d := by
          rw [mul_comm (d / e) e]; omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
      have h2 := he_mul_per (d / e) ⟨(j.val + d % e) % d, Nat.mod_lt _ hd⟩
      have hfin : (⟨(((j.val + d % e) % d) + (d / e) * e) % d, Nat.mod_lt _ hd⟩ : Fin d) = j :=
        Fin.ext (by dsimp only; rw [Nat.mod_add_mod, h1])
      rw [hfin] at h2
      exact h2.symm
    exact absurd (he_min (d % e) hrem_pos hrem_per) (by omega)
  let m : ℕ := d / e
  have hme : m * e = d := Nat.div_mul_cancel hedvd
  have hm : 0 < m := Nat.div_pos he_le he
  -- Define `r' : Fin e → ℕ` and prove it is primitive.
  let r' : Fin e → ℕ := fun j => r ⟨j.val, lt_of_lt_of_le j.isLt he_le⟩
  have hr' : ∀ j : Fin e, r' j < p - 1 := fun j => hr ⟨j.val, lt_of_lt_of_le j.isLt he_le⟩
  have hr_eq_r' : ∀ (j : Fin e) (t : Fin m),
      r ⟨j.val + t.val * e, by
        have ht : t.val + 1 ≤ m := t.isLt
        have : (t.val + 1) * e ≤ m * e := Nat.mul_le_mul_right e ht
        rw [add_mul, one_mul, hme] at this
        omega⟩ = r' j := by
    intro j t
    have hlt : j.val + t.val * e < d := by
      have ht : t.val + 1 ≤ m := t.isLt
      have : (t.val + 1) * e ≤ m * e := Nat.mul_le_mul_right e ht
      rw [add_mul, one_mul, hme] at this
      omega
    have hfin : (⟨j.val + t.val * e, hlt⟩ : Fin d) =
        ⟨(j.val + t.val * e) % d, Nat.mod_lt _ hd⟩ := Fin.ext (Nat.mod_eq_of_lt hlt).symm
    rw [hfin]
    exact he_mul_per t.val ⟨j.val, lt_of_lt_of_le j.isLt he_le⟩
  have hprim : IsPrimitivePeriod he r' := by
    intro s hs
    by_contra hs0
    have hs_pos : 0 < s.val := Nat.pos_of_ne_zero hs0
    have hs_per : ∀ j : Fin d, r ⟨(j.val + s.val) % d, Nat.mod_lt _ hd⟩ = r j := by
      intro j
      let q := j.val / e
      let rem : Fin e := ⟨j.val % e, Nat.mod_lt _ he⟩
      have hje : rem.val + q * e = j.val := by
        have hdm := Nat.div_add_mod j.val e
        change j.val % e + (j.val / e) * e = j.val
        rw [mul_comm (j.val / e) e, add_comm]
        exact hdm
      have h1 : r j = r' rem := by
        have hfin : j = ⟨(rem.val + q * e) % d, Nat.mod_lt _ hd⟩ :=
          Fin.ext (by dsimp only; rw [hje, Nat.mod_eq_of_lt j.isLt])
        rw [hfin]
        exact he_mul_per q ⟨rem.val, lt_of_lt_of_le rem.isLt he_le⟩
      have h2 : r ⟨(j.val + s.val) % d, Nat.mod_lt _ hd⟩ =
          r' ⟨(rem.val + s.val) % e, Nat.mod_lt _ he⟩ := by
        let q' := (rem.val + s.val) / e
        have hrem_s : (rem.val + s.val) % e + q' * e = rem.val + s.val := by
          have hdm := Nat.div_add_mod (rem.val + s.val) e
          change (rem.val + s.val) % e + ((rem.val + s.val) / e) * e = rem.val + s.val
          rw [mul_comm ((rem.val + s.val) / e) e, add_comm]
          exact hdm
        have hsum : (rem.val + s.val) % e + (q' + q) * e = j.val + s.val := by
          rw [add_mul, ← add_assoc, hrem_s]; omega
        have hfin : (⟨(j.val + s.val) % d, Nat.mod_lt _ hd⟩ : Fin d) =
            ⟨(((rem.val + s.val) % e) + (q' + q) * e) % d, Nat.mod_lt _ hd⟩ :=
          Fin.ext (by dsimp only; rw [hsum])
        rw [hfin]
        exact he_mul_per (q' + q) ⟨(rem.val + s.val) % e, lt_of_lt_of_le (Nat.mod_lt _ he) he_le⟩
      rw [h1, h2, hs rem]
    exact absurd (he_min s.val hs_pos hs_per) (by omega)
  -- Step 2: Use `v j = f(e_j)` and find a root `α` of `X^(p^d) - X` giving a nonzero morphism `g_α`.
  let v : Fin d → M.Carrier := fun j => f.toLinearMap (Pi.single j (1 : k))
  have hv_ne : ∃ j₀ : Fin d, v j₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hf
    apply LinearMap.ext
    intro w
    have hw : w = ∑ j : Fin d, w j • Pi.single j (1 : k) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    rw [hw, map_sum]
    simp [map_smul, v, hall]
  rcases hv_ne with ⟨j₀, hj₀⟩
  let j_star : Fin e := ⟨j₀.val % e, Nat.mod_lt _ he⟩
  let t₀ : Fin m := ⟨j₀.val / e, (Nat.div_lt_iff_lt_mul he).mpr (by rw [hme]; exact j₀.isLt)⟩
  have hj₀_eq : j_star.val + t₀.val * e = j₀.val := by
    change j₀.val % e + (j₀.val / e) * e = j₀.val
    rw [mul_comm (j₀.val / e) e, add_comm]
    exact Nat.div_add_mod j₀.val e
  -- Construct a `k`-linear functional `ℓ : M.Carrier →ₗ[k] k` with `ℓ (v j₀) ≠ 0`.
  let B := Module.Basis.ofVectorSpace k M.Carrier
  have hB_ne : ∃ b, B.repr (v j₀) b ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hj₀
    apply B.repr.injective
    ext b
    rw [map_zero]
    exact hall b
  rcases hB_ne with ⟨b₀, hb₀⟩
  let ℓ : M.Carrier →ₗ[k] k := B.coord b₀
  have hℓ : ℓ (v j₀) ≠ 0 := hb₀
  -- Index helper `idx j t : Fin d`.
  let idx : Fin e → Fin m → Fin d := fun j t =>
    ⟨j.val + t.val * e, by
      have ht : t.val + 1 ≤ m := t.isLt
      have : (t.val + 1) * e ≤ m * e := Nat.mul_le_mul_right e ht
      rw [add_mul, one_mul, hme] at this
      omega⟩
  -- Polynomial `P(X) = ∑ t : Fin m, ℓ (v (idx j_star t)) * X ^ (p ^ (j_star + t * e))`.
  let P : k[X] := ∑ t : Fin m, C (ℓ (v (idx j_star t))) * X ^ (p ^ (j_star.val + t.val * e))
  have hP_ne : P ≠ 0 := by
    intro hP0
    have hcoeff := congrArg (fun q : k[X] => q.coeff (p ^ (j_star.val + t₀.val * e))) hP0
    rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at hcoeff
    rw [Finset.sum_eq_single t₀] at hcoeff
    · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one] at hcoeff
      have hidx : idx j_star t₀ = j₀ := Fin.ext hj₀_eq
      rw [hidx] at hcoeff
      exact hℓ hcoeff
    · intro t _ htt₀
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have hne_exp : p ^ (j_star.val + t₀.val * e) ≠ p ^ (j_star.val + t.val * e) := by
        intro hpow
        have heq := (Nat.pow_right_injective hp.out.two_le) hpow
        have hmul : t₀.val * e = t.val * e := by omega
        exact htt₀ (Fin.ext (Nat.eq_of_mul_eq_mul_right he hmul).symm)
      simp [hne_exp]
    · intro h; exact absurd (Finset.mem_univ t₀) h
  have hP_deg : P.natDegree < p ^ d := by
    have hle : P.natDegree ≤ p ^ d - 1 := by
      refine Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ fun t _ => ?_
      refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
      rw [Polynomial.natDegree_X_pow]
      have hlt : p ^ (j_star.val + t.val * e) < p ^ d :=
        Nat.pow_lt_pow_right hp.out.one_lt (idx j_star t).isLt
      omega
    have hpos : 0 < p ^ d := Nat.pow_pos hp.out.pos
    omega
  obtain ⟨α, hα_fix, hP_eval⟩ := hroot P hP_ne hP_deg
  -- Step 3: Build the cyclic orbit `w : Fin e → M.Carrier` from `α`.
  let w : Fin e → M.Carrier := fun j =>
    ∑ t : Fin m, α ^ (p ^ (j.val + t.val * e)) • v (idx j t)
  have hv_fil : ∀ j : Fin d, v j ∈ M.fil (r j) := fun j =>
    f.map_fil (r j) ⟨Pi.single j (1 : k),
      fun i hi => Pi.single_eq_of_ne (fun h => by subst h; omega) 1, rfl⟩
  have hv_frob : ∀ j : Fin d, M.divFrob (r j) ⟨v j, hv_fil j⟩ = v (finNext hd j) := fun j => by
    have hc := f.comm_divFrob (r j) ⟨Pi.single j (1 : k),
      fun i hi => Pi.single_eq_of_ne (fun h => by subst h; omega) 1⟩
    rw [FLModule.cyclicSimple_divFrob_single] at hc
    have hone : (if (finNext hd j).val = 0 then (1 : kˣ).val else 1) = 1 := by simp
    rw [hone, one_smul] at hc
    exact hc.symm
  have hw_fil : ∀ j : Fin e, w j ∈ M.fil (r' j) := fun j =>
    Submodule.sum_mem (M.fil (r' j)) fun t _ =>
      Submodule.smul_mem _ _ (by rw [← hr_eq_r' j t]; exact hv_fil (idx j t))
  have hw_frob : ∀ j : Fin e, M.divFrob (r' j) ⟨w j, hw_fil j⟩ = w (finNext he j) := by
    intro j
    have hterm_mem : ∀ t : Fin m, α ^ (p ^ (j.val + t.val * e)) • v (idx j t) ∈ M.fil (r' j) :=
      fun t => Submodule.smul_mem _ _ (by rw [← hr_eq_r' j t]; exact hv_fil (idx j t))
    have hsum_sub : (⟨w j, hw_fil j⟩ : M.fil (r' j)) =
        ∑ t : Fin m, (⟨α ^ (p ^ (j.val + t.val * e)) • v (idx j t), hterm_mem t⟩ : M.fil (r' j)) := by
      apply Subtype.ext; simp [w]
    rw [hsum_sub, map_sum]
    have hterm : ∀ t : Fin m,
        M.divFrob (r' j) ⟨α ^ (p ^ (j.val + t.val * e)) • v (idx j t), hterm_mem t⟩ =
          α ^ (p ^ (j.val + 1 + t.val * e)) • v (finNext hd (idx j t)) := by
      intro t
      have hsub : (⟨α ^ (p ^ (j.val + t.val * e)) • v (idx j t), hterm_mem t⟩ : M.fil (r' j)) =
          α ^ (p ^ (j.val + t.val * e)) •
            (⟨v (idx j t), by rw [← hr_eq_r' j t]; exact hv_fil (idx j t)⟩ : M.fil (r' j)) :=
        Subtype.ext rfl
      rw [hsub, map_smulₛₗ, frobenius_def, ← pow_mul, ← pow_succ]
      have hexp : j.val + t.val * e + 1 = j.val + 1 + t.val * e := by omega
      rw [hexp]
      congr 1
      have hcast : ∀ (a b : ℕ) (hab : a = b) (ha : v (idx j t) ∈ M.fil a),
          M.divFrob a ⟨v (idx j t), ha⟩ = M.divFrob b ⟨v (idx j t), hab ▸ ha⟩ := by
        intro a b hab ha; subst hab; rfl
      rw [hcast (r' j) (r (idx j t)) (hr_eq_r' j t).symm _]
      exact hv_frob (idx j t)
    simp_rw [hterm]
    by_cases hj_last : j.val + 1 = e
    · -- Wrap-around case: `finNext he j = ⟨0, he⟩`, shift `t` by `finNext hm`.
      have hnext0 : finNext he j = ⟨0, he⟩ := by
        ext; simp [finNext, hj_last]
      rw [hnext0]
      change ∑ t : Fin m, α ^ (p ^ (j.val + 1 + t.val * e)) • v (finNext hd (idx j t)) =
        ∑ t' : Fin m, α ^ (p ^ (0 + t'.val * e)) • v (idx ⟨0, he⟩ t')
      refine Fintype.sum_equiv
        ⟨finNext hm, finPrev hm, finPrev_finNext hm, finNext_finPrev hm⟩ _ _ fun t => ?_
      simp only [Equiv.coe_fn_mk, zero_add]
      by_cases ht_last : t.val + 1 = m
      · -- `t = m - 1`: `j.val + 1 + t.val * e = m * e = d` and `α^(p^d) = α = α^(p^0)`.
        have htot : j.val + 1 + t.val * e = d := by
          have : e + t.val * e = (t.val + 1) * e := by rw [add_mul, one_mul, add_comm]
          rw [hj_last, this, ht_last, hme]
        have htnext : finNext hm t = ⟨0, hm⟩ := by ext; simp [finNext, ht_last]
        have hid : finNext hd (idx j t) = idx ⟨0, he⟩ ⟨0, hm⟩ := by
          apply Fin.ext
          change (j.val + t.val * e + 1) % d = 0 + 0 * e
          have h1 : j.val + t.val * e + 1 = d := by omega
          rw [h1, Nat.mod_self]; simp
        rw [htnext, hid, htot, hα_fix]
        simp
      · have ht_lt : t.val + 1 < m := by omega
        have htnext : (finNext hm t).val = t.val + 1 := by
          simp [finNext, Nat.mod_eq_of_lt ht_lt]
        have htot : j.val + 1 + t.val * e = (finNext hm t).val * e := by
          rw [hj_last, htnext, add_mul, one_mul, add_comm]
        have hid : finNext hd (idx j t) = idx ⟨0, he⟩ (finNext hm t) := by
          apply Fin.ext
          change (j.val + t.val * e + 1) % d = 0 + (finNext hm t).val * e
          have hlt : j.val + t.val * e + 1 < d := by
            have : (t.val + 1) * e < m * e := Nat.mul_lt_mul_of_pos_right ht_lt he
            rw [hme] at this
            rw [← htnext] at this
            omega
          rw [Nat.mod_eq_of_lt hlt, zero_add]
          omega
        rw [hid, htot]
    · -- Non-wrap-around case: `(finNext he j).val = j.val + 1`.
      have hj_lt : j.val + 1 < e := by omega
      have hnext : (finNext he j).val = j.val + 1 := by
        simp [finNext, Nat.mod_eq_of_lt hj_lt]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hid : finNext hd (idx j t) = idx (finNext he j) t := by
        apply Fin.ext
        change (j.val + t.val * e + 1) % d = (finNext he j).val + t.val * e
        have hlt : j.val + t.val * e + 1 < d := by
          have ht : t.val + 1 ≤ m := t.isLt
          have : (t.val + 1) * e ≤ m * e := Nat.mul_le_mul_right e ht
          rw [add_mul, one_mul, hme] at this
          omega
        rw [Nat.mod_eq_of_lt hlt, hnext]
        omega
      rw [hnext, hid]
  let g := FLModule.cyclicSimpleHomOfOrbit (p := p) e he r' hr' w hw_fil hw_frob
  have hg_ne : g.toLinearMap ≠ 0 := by
    intro hg0
    have hw0 : w j_star = 0 := by
      have h1 := congrArg (fun (ψ : (Fin e → k) →ₗ[k] M.Carrier) => ψ (Pi.single j_star (1 : k))) hg0
      rw [← FLModule.cyclicSimpleHomOfOrbit_single (p := p) e he r' hr' w hw_fil hw_frob j_star]
      exact h1
    have hℓw : ℓ (w j_star) = P.eval α := by
      simp only [w, map_sum, map_smul, smul_eq_mul, P, Polynomial.eval_finsetSum,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      refine Finset.sum_congr rfl fun t _ => mul_comm _ _
    rw [hw0, map_zero] at hℓw
    exact hP_eval hℓw.symm
  exact ⟨e, he, r', hr', hedvd, hprim, g, hg_ne⟩

/-! ## Base change of morphisms from cyclic objects -/

section BaseChangeTensor

variable {R R' : Type*} [CommRing R] [CommRing R'] [Algebra R R'] [Module.Flat R R']
variable {σ : R →+* R} {σ' : R' →+* R'} {q : ℕ}

/-- Pure tensors of filtered elements lie in the filtration of a base change. -/
lemma FLModule.baseChange_tmul_mem_fil
    (hσ : ∀ r : R, algebraMap R R' (σ r) = σ' (algebraMap R R' r))
    (M : FLModule R σ q) (i : ℕ) (c : R') (x : M.fil i) :
    c ⊗ₜ[R] x.1 ∈ (M.baseChange R' σ' hσ).fil i :=
  ⟨c ⊗ₜ[R] x, rfl⟩

/-- The divided Frobenius of a base change on a pure tensor. -/
lemma FLModule.baseChange_divFrob_tmul
    (hσ : ∀ r : R, algebraMap R R' (σ r) = σ' (algebraMap R R' r))
    (M : FLModule R σ q) (i : ℕ) (c : R') (x : M.fil i)
    (hmem : c ⊗ₜ[R] x.1 ∈ (M.baseChange R' σ' hσ).fil i) :
    (M.baseChange R' σ' hσ).divFrob i ⟨c ⊗ₜ[R] x.1, hmem⟩ = σ' c ⊗ₜ[R] M.divFrob i x := by
  have hinj : Function.Injective (LinearMap.baseChange R' (M.fil i).subtype) :=
    Module.Flat.lTensor_preserves_injective_linearMap (M.fil i).subtype Subtype.val_injective
  change baseChangeDivFrobRaw hσ M i
    ((LinearEquiv.ofInjective (LinearMap.baseChange R' (M.fil i).subtype) hinj).symm
      (LinearEquiv.ofInjective (LinearMap.baseChange R' (M.fil i).subtype) hinj (c ⊗ₜ[R] x))) = _
  rw [LinearEquiv.symm_apply_apply, baseChangeDivFrobRaw_tmul]

/-- A morphism out of a base change, from its compatibility with the filtration and the divided
Frobenius on pure tensors. -/
def FLModule.Hom.ofBaseChange
    (hσ : ∀ r : R, algebraMap R R' (σ r) = σ' (algebraMap R R' r))
    (M : FLModule R σ q) (N : FLModule R' σ' q)
    (F : R' ⊗[R] M.Carrier →ₗ[R'] N.Carrier)
    (hfil : ∀ (i : ℕ) (c : R') (y : M.fil i), F (c ⊗ₜ[R] y.1) ∈ N.fil i)
    (hdiv : ∀ (i : ℕ) (c : R') (y : M.fil i),
      F (σ' c ⊗ₜ[R] M.divFrob i y) = N.divFrob i ⟨F (c ⊗ₜ[R] y.1), hfil i c y⟩) :
    FLModule.Hom (M.baseChange R' σ' hσ) N :=
  have hmem : ∀ (i : ℕ) (w : R' ⊗[R] M.fil i),
      F (LinearMap.baseChange R' (M.fil i).subtype w) ∈ N.fil i := fun i w => by
    induction w using TensorProduct.inductionOn with
    | tmul c y => exact hfil i c y
    | add w₁ w₂ h₁ h₂ => rw [map_add, map_add]; exact Submodule.add_mem _ h₁ h₂
  { toLinearMap := F
    map_fil := fun i => by
      rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
      exact hmem i w
    comm_divFrob := fun i z => by
      have key : ∀ w : R' ⊗[R] M.fil i,
          F ((M.baseChange R' σ' hσ).divFrob i
            ⟨LinearMap.baseChange R' (M.fil i).subtype w, ⟨w, rfl⟩⟩) =
          N.divFrob i ⟨F (LinearMap.baseChange R' (M.fil i).subtype w), hmem i w⟩ := by
        intro w
        induction w using TensorProduct.inductionOn with
        | tmul c y =>
          exact (congrArg F (FLModule.baseChange_divFrob_tmul hσ M i c y ⟨c ⊗ₜ[R] y, rfl⟩)).trans
            (hdiv i c y)
        | add w₁ w₂ h₁ h₂ =>
          have e1 : (⟨LinearMap.baseChange R' (M.fil i).subtype (w₁ + w₂), ⟨w₁ + w₂, rfl⟩⟩ :
                (M.baseChange R' σ' hσ).fil i) =
              ⟨LinearMap.baseChange R' (M.fil i).subtype w₁, ⟨w₁, rfl⟩⟩ +
              ⟨LinearMap.baseChange R' (M.fil i).subtype w₂, ⟨w₂, rfl⟩⟩ :=
            Subtype.ext (map_add _ w₁ w₂)
          have e2 : (⟨F (LinearMap.baseChange R' (M.fil i).subtype (w₁ + w₂)), hmem i (w₁ + w₂)⟩ :
                N.fil i) =
              ⟨F (LinearMap.baseChange R' (M.fil i).subtype w₁), hmem i w₁⟩ +
              ⟨F (LinearMap.baseChange R' (M.fil i).subtype w₂), hmem i w₂⟩ :=
            Subtype.ext (by
              change F (LinearMap.baseChange R' (M.fil i).subtype (w₁ + w₂)) =
                F (LinearMap.baseChange R' (M.fil i).subtype w₁) +
                  F (LinearMap.baseChange R' (M.fil i).subtype w₂)
              rw [map_add, map_add])
          rw [e1, map_add, map_add, e2, map_add, h₁, h₂]
      rcases z with ⟨_, ⟨w, rfl⟩⟩
      exact key w }

end BaseChangeTensor

/-- **Base change of a morphism from a cyclic object.** A morphism from the cyclic object over
`k` induces a morphism from the cyclic object over an extension `k'` into the base change, with
the same values on the standard basis. -/
theorem FLModule.exists_cyclicSimple_hom_baseChange
    {k k' : Type*} [Field k] [CharP k p] [Field k'] [CharP k' p] [Algebra k k']
    (hσ : ∀ c : k, algebraMap k k' (frobenius k p c) = frobenius k' p (algebraMap k k' c))
    {M : FLModule k (frobenius k p) p}
    (d : ℕ) (hd : 0 < d) (r : Fin d → ℕ) (hr : ∀ j : Fin d, r j < p - 1)
    (f : FLModule.Hom (FLModule.cyclicSimple (p := p) k d hd r hr 1) M) :
    ∃ f' : FLModule.Hom (FLModule.cyclicSimple (p := p) k' d hd r hr 1)
        (M.baseChange k' (frobenius k' p) hσ),
      ∀ j : Fin d, f'.toLinearMap (Pi.single j (1 : k')) =
        (1 : k') ⊗ₜ[k] f.toLinearMap (Pi.single j (1 : k)) := by
  classical
  let v : Fin d → M.Carrier := fun j => f.toLinearMap (Pi.single j (1 : k))
  have hv_fil : ∀ j : Fin d, v j ∈ M.fil (r j) := fun j =>
    f.map_fil (r j) ⟨Pi.single j (1 : k),
      fun i hi => Pi.single_eq_of_ne (fun h => by subst h; omega) 1, rfl⟩
  have hv_frob : ∀ j : Fin d, M.divFrob (r j) ⟨v j, hv_fil j⟩ = v (finNext hd j) := fun j => by
    have hc := f.comm_divFrob (r j) ⟨Pi.single j (1 : k),
      fun i hi => Pi.single_eq_of_ne (fun h => by subst h; omega) 1⟩
    rw [FLModule.cyclicSimple_divFrob_single] at hc
    have hone : (if (finNext hd j).val = 0 then (1 : kˣ).val else 1) = 1 := by simp
    rw [hone, one_smul] at hc
    exact hc.symm
  let v' : Fin d → (M.baseChange k' (frobenius k' p) hσ).Carrier := fun j => (1 : k') ⊗ₜ[k] v j
  have hv'_fil : ∀ j : Fin d, v' j ∈ (M.baseChange k' (frobenius k' p) hσ).fil (r j) := fun j =>
    ⟨(1 : k') ⊗ₜ[k] ⟨v j, hv_fil j⟩, rfl⟩
  have hv'_frob : ∀ j : Fin d,
      (M.baseChange k' (frobenius k' p) hσ).divFrob (r j) ⟨v' j, hv'_fil j⟩ = v' (finNext hd j) :=
    fun j => by
      have h := FLModule.baseChange_divFrob_tmul hσ M (r j) (1 : k') ⟨v j, hv_fil j⟩ (hv'_fil j)
      rw [map_one, hv_frob j] at h
      exact h
  exact ⟨FLModule.cyclicSimpleHomOfOrbit (p := p) d hd r hr v' hv'_fil hv'_frob, fun j =>
    FLModule.cyclicSimpleHomOfOrbit_single (p := p) d hd r hr v' hv'_fil hv'_frob j⟩

/-! ## Injectivity from simplicity, and two base-change isomorphisms -/

/-- A nonzero morphism out of a simple finite Fontaine–Laffaille module over a perfect field is
injective. -/
lemma FLModule.Hom.injective_of_isSimple.{v₁, v₂} {k : Type u} [Field k] [CharP k p]
    (hperf : Function.Surjective (frobenius k p))
    {M : FLModule.{u, v₁} k (frobenius k p) p} {N : FLModule.{u, v₂} k (frobenius k p) p}
    [Module.Finite k M.Carrier] [Module.Finite k N.Carrier]
    (hM : M.IsSimple) (f : FLModule.Hom M N) (hf : f.toLinearMap ≠ 0) :
    Function.Injective f.toLinearMap := by
  let σ : k ≃+* k := RingEquiv.ofBijective (frobenius k p) ⟨frobenius_inj k p, hperf⟩
  have hstrict := f.isStrict_of_field hperf
  have : (Ideal.span {(p : k)}).IsMaximal := ideal_span_p_isMaximal_field (p := p) k
  have hMfl : IsFiniteLength k M.Carrier :=
    isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩
  have hNfl : IsFiniteLength k N.Carrier :=
    isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩
  let K := FLModule.kerOfStrict (σ := σ) hMfl hNfl f hstrict
  let ιK : FLModule.Hom K M :=
    { toLinearMap := (LinearMap.ker f.toLinearMap).subtype
      map_fil := fun i => by rintro _ ⟨x, hx, rfl⟩; exact hx
      comm_divFrob := fun i x => rfl }
  have hιK_strict : ∀ i : ℕ, Submodule.map ιK.toLinearMap (K.fil i) =
      M.fil i ⊓ LinearMap.range ιK.toLinearMap := by
    intro i
    ext x
    simp only [Submodule.mem_inf]
    constructor
    · rintro ⟨⟨y, hyk⟩, hyf, rfl⟩
      exact ⟨hyf, ⟨⟨y, hyk⟩, rfl⟩⟩
    · rintro ⟨hyf, ⟨⟨y, hyk⟩, hyx⟩⟩
      change y = x at hyx
      subst hyx
      exact ⟨⟨y, hyk⟩, hyf, rfl⟩
  let Sker := FLModule.range_coker_strictShortExactGeneral (σ := σ) ιK hιK_strict
  rcases hM.2 _ _ Sker with hsub | hsub
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    have hmem : x ∈ LinearMap.range ιK.toLinearMap := ⟨⟨x, hx⟩, rfl⟩
    have h0 : (⟨x, hmem⟩ : LinearMap.range ιK.toLinearMap) = 0 := hsub.elim _ _
    exact congrArg Subtype.val h0
  · exfalso
    have hex : ∃ x : M.Carrier, f.toLinearMap x ≠ 0 := by
      by_contra h
      push Not at h
      exact hf (LinearMap.ext h)
    rcases hex with ⟨x, hx⟩
    have hq0 : (LinearMap.range ιK.toLinearMap).mkQ x = 0 := hsub.elim _ _
    have hxmem : x ∈ LinearMap.range ιK.toLinearMap :=
      (Submodule.Quotient.mk_eq_zero _).mp hq0
    rcases hxmem with ⟨⟨y, hyk⟩, hyx⟩
    change y = x at hyx
    subst hyx
    exact hx hyk

/-- **Base change of a primitive cyclic object.** The base change of the primitive cyclic object
over `k` to an extension `k'` is the primitive cyclic object over `k'` with the same weights. -/
theorem FLModule.cyclicSimple_baseChange_iso
    {k k' : Type u} [Field k] [CharP k p] [Field k'] [CharP k' p] [Algebra k k']
    (hperf' : Function.Surjective (frobenius k' p))
    (hσ : ∀ c : k, algebraMap k k' (frobenius k p c) = frobenius k' p (algebraMap k k' c))
    (d : ℕ) (hd : 0 < d) (r : Fin d → ℕ) (hr : ∀ j : Fin d, r j < p - 1)
    (hprim : IsPrimitivePeriod hd r) :
    Nonempty (FLModule.Iso
      ((FLModule.cyclicSimple (p := p) k d hd r hr 1).baseChange k' (frobenius k' p) hσ)
      (FLModule.cyclicSimple (p := p) k' d hd r hr 1)) := by
  classical
  obtain ⟨h, hh⟩ := FLModule.exists_cyclicSimple_hom_baseChange (p := p) hσ d hd r hr
    (FLModule.Hom.id (FLModule.cyclicSimple (p := p) k d hd r hr 1))
  have hne : h.toLinearMap ≠ 0 := by
    intro h0
    have h1 : (1 : k') ⊗ₜ[k] (Pi.single (⟨0, hd⟩ : Fin d) (1 : k) : Fin d → k) = 0 := by
      have h2 := hh ⟨0, hd⟩
      rw [h0] at h2
      exact h2.symm
    have h3 := Module.FaithfullyFlat.tensorProduct_mk_injective (A := k) (B := k') (Fin d → k)
      (h1.trans (TensorProduct.tmul_zero (Fin d → k) (1 : k')).symm)
    have h4 : (1 : k) = 0 := by simpa using congrFun h3 ⟨0, hd⟩
    exact one_ne_zero h4
  have hsimp := FLModule.cyclicSimple_isSimple_of_isPrimitivePeriod (p := p) k' d hd r hr 1 hprim
  have hinj : Function.Injective h.toLinearMap :=
    FLModule.Hom.injective_of_isSimple hperf' hsimp h hne
  have hdim : Module.finrank k' (Fin d → k') = Module.finrank k' (k' ⊗[k] (Fin d → k)) := by
    rw [Module.finrank_baseChange, Module.finrank_fin_fun, Module.finrank_fin_fun]
  have hsurj : Function.Surjective h.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
  let iso := h.isoOfBijective hperf' ⟨hinj, hsurj⟩
  exact ⟨⟨iso.inv, iso.hom, iso.inv_hom, iso.hom_inv⟩⟩

/-- **Transitivity of base change.** For a tower `k ⊆ k₁ ⊆ k₂` of fields of characteristic `p`,
the base change of `M` to `k₂` is isomorphic to the base change to `k₂` of its base change to
`k₁`. -/
theorem FLModule.baseChange_baseChange_iso
    {k k₁ k₂ : Type u} [Field k] [CharP k p] [Field k₁] [CharP k₁ p] [Field k₂] [CharP k₂ p]
    [Algebra k k₁] [Algebra k₁ k₂] [Algebra k k₂] [IsScalarTower k k₁ k₂]
    (hperf₂ : Function.Surjective (frobenius k₂ p))
    (hσ₁ : ∀ c : k, algebraMap k k₁ (frobenius k p c) = frobenius k₁ p (algebraMap k k₁ c))
    (hσ₁₂ : ∀ c : k₁, algebraMap k₁ k₂ (frobenius k₁ p c) = frobenius k₂ p (algebraMap k₁ k₂ c))
    (hσ₂ : ∀ c : k, algebraMap k k₂ (frobenius k p c) = frobenius k₂ p (algebraMap k k₂ c))
    (M : FLModule.{u, u} k (frobenius k p) p) [Module.Finite k M.Carrier] :
    Nonempty (FLModule.Iso (M.baseChange k₂ (frobenius k₂ p) hσ₂)
      ((M.baseChange k₁ (frobenius k₁ p) hσ₁).baseChange k₂ (frobenius k₂ p) hσ₁₂)) := by
  let e : k₂ ⊗[k₁] (k₁ ⊗[k] M.Carrier) ≃ₗ[k₂] k₂ ⊗[k] M.Carrier :=
    TensorProduct.AlgebraTensorModule.cancelBaseChange k k₁ k₂ k₂ M.Carrier
  have he : ∀ (c : k₂) (x : M.Carrier), e.symm (c ⊗ₜ[k] x) = c ⊗ₜ[k₁] ((1 : k₁) ⊗ₜ[k] x) :=
    fun c x => TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul k k₁ k₂ c x
  have hmem₁ : ∀ (i : ℕ) (y : M.fil i),
      (1 : k₁) ⊗ₜ[k] y.1 ∈ (M.baseChange k₁ (frobenius k₁ p) hσ₁).fil i := fun i y =>
    FLModule.baseChange_tmul_mem_fil hσ₁ M i 1 y
  have hmem₂ : ∀ (i : ℕ) (c : k₂) (y : M.fil i),
      c ⊗ₜ[k₁] ((1 : k₁) ⊗ₜ[k] y.1) ∈
        ((M.baseChange k₁ (frobenius k₁ p) hσ₁).baseChange k₂ (frobenius k₂ p) hσ₁₂).fil i :=
    fun i c y => FLModule.baseChange_tmul_mem_fil hσ₁₂ (M.baseChange k₁ (frobenius k₁ p) hσ₁) i c
      ⟨(1 : k₁) ⊗ₜ[k] y.1, hmem₁ i y⟩
  have hfil : ∀ (i : ℕ) (c : k₂) (y : M.fil i),
      e.symm.toLinearMap (c ⊗ₜ[k] y.1) ∈
        ((M.baseChange k₁ (frobenius k₁ p) hσ₁).baseChange k₂ (frobenius k₂ p) hσ₁₂).fil i :=
    fun i c y => by
      have h := hmem₂ i c y
      rw [← he c y.1] at h
      exact h
  let F : FLModule.Hom (M.baseChange k₂ (frobenius k₂ p) hσ₂)
      ((M.baseChange k₁ (frobenius k₁ p) hσ₁).baseChange k₂ (frobenius k₂ p) hσ₁₂) :=
    FLModule.Hom.ofBaseChange hσ₂ M
      ((M.baseChange k₁ (frobenius k₁ p) hσ₁).baseChange k₂ (frobenius k₂ p) hσ₁₂)
      e.symm.toLinearMap hfil
      (fun i c y => by
        have h1 := FLModule.baseChange_divFrob_tmul hσ₁₂ (M.baseChange k₁ (frobenius k₁ p) hσ₁) i c
          ⟨(1 : k₁) ⊗ₜ[k] y.1, hmem₁ i y⟩ (hmem₂ i c y)
        have h2 : (M.baseChange k₁ (frobenius k₁ p) hσ₁).divFrob i
            ⟨(1 : k₁) ⊗ₜ[k] y.1, hmem₁ i y⟩ = (1 : k₁) ⊗ₜ[k] M.divFrob i y := by
          rw [FLModule.baseChange_divFrob_tmul hσ₁ M i (1 : k₁) y (hmem₁ i y), map_one]
        have hsub : (⟨e.symm.toLinearMap (c ⊗ₜ[k] y.1), hfil i c y⟩ :
              ((M.baseChange k₁ (frobenius k₁ p) hσ₁).baseChange k₂ (frobenius k₂ p) hσ₁₂).fil i) =
            ⟨c ⊗ₜ[k₁] ((1 : k₁) ⊗ₜ[k] y.1), hmem₂ i c y⟩ :=
          Subtype.ext (he c y.1)
        rw [hsub]
        refine (he _ _).trans (Eq.trans ?_ h1.symm)
        exact (congrArg (fun z => frobenius k₂ p c ⊗ₜ[k₁] z) h2).symm)
  exact ⟨F.isoOfBijective hperf₂ e.symm.bijective⟩

/-! ## Primitive cyclic dévissage after a finite extension -/

/-- A Fontaine–Laffaille module over `(k, Frobenius)` has a primitive cyclic dévissage when its
restriction of scalars to `W(k) / p` has one. -/
def FLModule.HasPrimitiveCyclicDevissageField {k : Type u} [Field k] [CharP k p]
    (hperf : Function.Surjective (frobenius k p))
    (X : FLModule.{u, u} k (frobenius k p) p) : Prop :=
  letI : Fact p.Prime := ⟨hp.out⟩
  FLModule.HasPrimitiveCyclicDevissage (p := p) hperf
    (X.restrictScalars (WittMod.equivModOne p hperf).toRingHom
      (WittMod.equivModOne_frob p hperf) hperf)

lemma FLModule.HasPrimitiveCyclicDevissageField.of_subsingleton {k : Type u} [Field k] [CharP k p]
    (hperf : Function.Surjective (frobenius k p))
    (X : FLModule.{u, u} k (frobenius k p) p) (h : Subsingleton X.Carrier) :
    FLModule.HasPrimitiveCyclicDevissageField (p := p) hperf X :=
  FLModule.HasPrimitiveCyclicDevissage.zero _ h

lemma FLModule.HasPrimitiveCyclicDevissageField.of_iso {k : Type u} [Field k] [CharP k p]
    {hperf : Function.Surjective (frobenius k p)}
    {X Y : FLModule.{u, u} k (frobenius k p) p} (e : FLModule.Iso X Y)
    (hY : FLModule.HasPrimitiveCyclicDevissageField (p := p) hperf Y) :
    FLModule.HasPrimitiveCyclicDevissageField (p := p) hperf X :=
  letI : Fact p.Prime := ⟨hp.out⟩
  FLModule.hasPrimitiveCyclicDevissage_of_iso
    (e.restrictScalars (WittMod.equivModOne p hperf).toRingHom
      (WittMod.equivModOne_frob p hperf) hperf) hY

lemma FLModule.HasPrimitiveCyclicDevissageField.ext {k : Type u} [Field k] [CharP k p]
    {hperf : Function.Surjective (frobenius k p)}
    {A E B : FLModule.{u, u} k (frobenius k p) p} (S : FLModule.StrictShortExact A E B)
    (hA : FLModule.HasPrimitiveCyclicDevissageField (p := p) hperf A)
    (hB : FLModule.HasPrimitiveCyclicDevissageField (p := p) hperf B) :
    FLModule.HasPrimitiveCyclicDevissageField (p := p) hperf E :=
  letI : Fact p.Prime := ⟨hp.out⟩
  FLModule.HasPrimitiveCyclicDevissage.ext
    (S.restrictScalars (WittMod.equivModOne p hperf).toRingHom
      (WittMod.equivModOne_frob p hperf) hperf) hA hB

lemma FLModule.HasPrimitiveCyclicDevissageField.primitiveCyclic {k : Type u} [Field k] [CharP k p]
    {hperf : Function.Surjective (frobenius k p)}
    {X : FLModule.{u, u} k (frobenius k p) p}
    {d : ℕ} {hd : 0 < d} {r : Fin d → ℕ} {hr : ∀ j : Fin d, r j < p - 1} {v : kˣ}
    (e : FLModule.Iso X (FLModule.cyclicSimple (p := p) k d hd r hr v))
    (hprim : IsPrimitivePeriod hd r) :
    FLModule.HasPrimitiveCyclicDevissageField (p := p) hperf X :=
  letI : Fact p.Prime := ⟨hp.out⟩
  FLModule.HasPrimitiveCyclicDevissage.primitiveCyclic _ d hd r hr hprim v
    (e.restrictScalars (WittMod.equivModOne p hperf).toRingHom
      (WittMod.equivModOne_frob p hperf) hperf)

/-- **A primitive cyclic subobject after a finite extension.** A nonzero finite
Fontaine–Laffaille module over a finite field receives, after a finite extension of the field, a
nonzero morphism from a primitive cyclic object. -/
theorem FLModule.exists_finiteExtension_primitive_hom
    {k : Type u} [Field k] [CharP k p] [Finite k]
    (M : FLModule.{u, u} k (frobenius k p) p) [Module.Finite k M.Carrier] [Nontrivial M.Carrier] :
    ∃ (k₁ : Type u) (_ : Field k₁) (_ : CharP k₁ p) (_ : Finite k₁) (_ : Algebra k k₁),
      ∀ hσ : ∀ c : k, algebraMap k k₁ (frobenius k p c) = frobenius k₁ p (algebraMap k k₁ c),
        ∃ (e : ℕ) (he : 0 < e) (r' : Fin e → ℕ) (hr' : ∀ j : Fin e, r' j < p - 1),
          IsPrimitivePeriod he r' ∧
          ∃ g : FLModule.Hom (FLModule.cyclicSimple (p := p) k₁ e he r' hr' 1)
              (M.baseChange k₁ (frobenius k₁ p) hσ),
            g.toLinearMap ≠ 0 := by
  classical
  obtain ⟨d, hd, r, hr, f, hf⟩ := FLModule.exists_cyclicSimple_hom_of_finite (p := p) k M
  let f₀ : k[X] := X ^ (p ^ d) - X
  have hchar : CharP f₀.SplittingField p :=
    charP_of_injective_algebraMap (algebraMap k f₀.SplittingField).injective p
  have hfd : FiniteDimensional k f₀.SplittingField :=
    Polynomial.IsSplittingField.finiteDimensional f₀.SplittingField f₀
  have hfin : Finite f₀.SplittingField := Module.finite_of_finite k
  refine ⟨f₀.SplittingField, inferInstance, hchar, hfin, inferInstance, fun hσ => ?_⟩
  obtain ⟨f', hf'⟩ := FLModule.exists_cyclicSimple_hom_baseChange (p := p) hσ d hd r hr f
  -- `f'` is nonzero because `x ↦ 1 ⊗ x` is injective.
  have hv_ne : ∃ j₀ : Fin d, f.toLinearMap (Pi.single j₀ (1 : k)) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hf
    apply LinearMap.ext
    intro w
    have hw : w = ∑ j : Fin d, w j • Pi.single j (1 : k) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    rw [hw, map_sum]
    simp [map_smul, hall]
  obtain ⟨j₀, hj₀⟩ := hv_ne
  have hf'_ne : f'.toLinearMap ≠ 0 := by
    intro h0
    have h1 : (1 : f₀.SplittingField) ⊗ₜ[k] f.toLinearMap (Pi.single j₀ (1 : k)) = 0 := by
      have h2 := hf' j₀
      rw [h0] at h2
      exact h2.symm
    exact hj₀ (Module.FaithfullyFlat.tensorProduct_mk_injective (A := k) (B := f₀.SplittingField)
      M.Carrier (h1.trans (TensorProduct.tmul_zero M.Carrier (1 : f₀.SplittingField)).symm))
  have hsplits : (X ^ (p ^ d) - X : f₀.SplittingField[X]).Splits := by
    have h := Polynomial.SplittingField.splits f₀
    simpa [f₀, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X] using h
  obtain ⟨e, he, r', hr', _, hprim, g, hg⟩ :=
    FLModule.exists_primitive_hom_of_cyclicSimple_hom_of_fixed_non_root (p := p) f₀.SplittingField
      d hd r hr (exists_fixed_non_root_of_splits (p := p) f₀.SplittingField d hd hsplits) f' hf'_ne
  exact ⟨e, he, r', hr', hprim, g, hg⟩

/-- **A common finite splitting extension.** Two finite Fontaine–Laffaille modules over a finite
field acquire a primitive cyclic dévissage over a common finite extension of the field. -/
theorem FLModule.exists_finiteExtension_hasPrimitiveCyclicDevissage_pair (n : ℕ) :
    ∀ (k : Type u) [Field k] [CharP k p] [Finite k]
      (M N : FLModule.{u, u} k (frobenius k p) p)
      [Module.Finite k M.Carrier] [Module.Finite k N.Carrier],
      Module.finrank k M.Carrier + Module.finrank k N.Carrier ≤ n →
      ∃ (k' : Type u) (_ : Field k') (_ : CharP k' p) (_ : Finite k') (_ : Algebra k k'),
        ∀ (hperf' : Function.Surjective (frobenius k' p))
          (hσ : ∀ c : k, algebraMap k k' (frobenius k p c) = frobenius k' p (algebraMap k k' c)),
          FLModule.HasPrimitiveCyclicDevissageField (p := p) hperf'
            (M.baseChange k' (frobenius k' p) hσ) ∧
          FLModule.HasPrimitiveCyclicDevissageField (p := p) hperf'
            (N.baseChange k' (frobenius k' p) hσ) := by
  -- Both modules zero: no extension is needed.
  have hsub : ∀ (k : Type u) [Field k] (V : Type u) [AddCommGroup V] [Module k V],
      Subsingleton V → Subsingleton (k ⊗[k] V) := fun k _ V _ _ hV =>
    ⟨fun a b => by
      have h0 : ∀ z : k ⊗[k] V, z = 0 := fun z => by
        induction z using TensorProduct.inductionOn with
        | tmul c x => rw [Subsingleton.elim x 0, TensorProduct.tmul_zero]
        | add z₁ z₂ h₁ h₂ => rw [h₁, h₂, add_zero]
      rw [h0 a, h0 b]⟩
  have triv : ∀ (k : Type u) [Field k] [CharP k p] [Finite k]
      (M N : FLModule.{u, u} k (frobenius k p) p),
      Subsingleton M.Carrier → Subsingleton N.Carrier →
      ∃ (k' : Type u) (_ : Field k') (_ : CharP k' p) (_ : Finite k') (_ : Algebra k k'),
        ∀ (hperf' : Function.Surjective (frobenius k' p))
          (hσ : ∀ c : k, algebraMap k k' (frobenius k p c) = frobenius k' p (algebraMap k k' c)),
          FLModule.HasPrimitiveCyclicDevissageField (p := p) hperf'
            (M.baseChange k' (frobenius k' p) hσ) ∧
          FLModule.HasPrimitiveCyclicDevissageField (p := p) hperf'
            (N.baseChange k' (frobenius k' p) hσ) := by
    intro k _ _ _ M N hM hN
    exact ⟨k, inferInstance, inferInstance, inferInstance, Algebra.id k, fun hperf' hσ =>
      ⟨FLModule.HasPrimitiveCyclicDevissageField.of_subsingleton hperf' _ (hsub k M.Carrier hM),
       FLModule.HasPrimitiveCyclicDevissageField.of_subsingleton hperf' _ (hsub k N.Carrier hN)⟩⟩
  induction n with
  | zero =>
    intro k _ _ _ M N _ _ hle
    exact triv k M N ((Module.finrank_zero_iff (R := k)).mp (by omega))
      ((Module.finrank_zero_iff (R := k)).mp (by omega))
  | succ n ih =>
    intro k _ _ _ M N _ _ hle
    have core : ∀ (M N : FLModule.{u, u} k (frobenius k p) p)
        [Module.Finite k M.Carrier] [Module.Finite k N.Carrier],
        Nontrivial M.Carrier →
        Module.finrank k M.Carrier + Module.finrank k N.Carrier ≤ n + 1 →
        ∃ (k' : Type u) (_ : Field k') (_ : CharP k' p) (_ : Finite k') (_ : Algebra k k'),
          ∀ (hperf' : Function.Surjective (frobenius k' p))
            (hσ : ∀ c : k, algebraMap k k' (frobenius k p c) = frobenius k' p (algebraMap k k' c)),
            FLModule.HasPrimitiveCyclicDevissageField (p := p) hperf'
              (M.baseChange k' (frobenius k' p) hσ) ∧
            FLModule.HasPrimitiveCyclicDevissageField (p := p) hperf'
              (N.baseChange k' (frobenius k' p) hσ) := by
      intro M N _ _ hnt hle
      obtain ⟨k₁, _, _, _, _, hk₁⟩ := FLModule.exists_finiteExtension_primitive_hom (p := p) M
      have hσ₁ : ∀ c : k, algebraMap k k₁ (frobenius k p c) =
          frobenius k₁ p (algebraMap k k₁ c) := fun c => by simp [frobenius_def, map_pow]
      have hperf₁ : Function.Surjective (frobenius k₁ p) :=
        Finite.surjective_of_injective (frobenius_inj k₁ p)
      obtain ⟨e, he, r', hr', hprim, g, hg⟩ := hk₁ hσ₁
      let M₁ := M.baseChange k₁ (frobenius k₁ p) hσ₁
      let N₁ := N.baseChange k₁ (frobenius k₁ p) hσ₁
      let C := FLModule.cyclicSimple (p := p) k₁ e he r' hr' 1
      have hCsimp : C.IsSimple :=
        FLModule.cyclicSimple_isSimple_of_isPrimitivePeriod (p := p) k₁ e he r' hr' 1 hprim
      have hginj : Function.Injective g.toLinearMap :=
        FLModule.Hom.injective_of_isSimple hperf₁ hCsimp g hg
      have hgstrict := g.isStrict_of_field hperf₁
      let K := FLModule.StrictSubmodule.ofStrictHom g hgstrict
      let S₁ : FLModule.StrictShortExact C M₁ K.quotientFL :=
        { ι := g
          π := K.mkQHom
          inj := hginj
          surj := Submodule.mkQ_surjective K.carrier
          exact := by
            change LinearMap.range g.toLinearMap =
              LinearMap.ker (LinearMap.range g.toLinearMap).mkQ
            rw [Submodule.ker_mkQ]
          strict_ι := hgstrict
          strict_π := fun _ => rfl }
      have hdimM₁ : Module.finrank k₁ (k₁ ⊗[k] M.Carrier) = Module.finrank k M.Carrier :=
        Module.finrank_baseChange
      have hdimN₁ : Module.finrank k₁ (k₁ ⊗[k] N.Carrier) = Module.finrank k N.Carrier :=
        Module.finrank_baseChange
      have hdimQ : Module.finrank k₁ ((k₁ ⊗[k] M.Carrier) ⧸ LinearMap.range g.toLinearMap) + e =
          Module.finrank k₁ (k₁ ⊗[k] M.Carrier) := by
        have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.range g.toLinearMap)
        have h2 := LinearMap.finrank_range_of_inj hginj
        rw [h2, Module.finrank_fin_fun] at h1
        exact h1
      have hfinQ : Module.Finite k₁ K.quotientFL.Carrier :=
        inferInstanceAs (Module.Finite k₁ ((k₁ ⊗[k] M.Carrier) ⧸ LinearMap.range g.toLinearMap))
      have hfinN₁ : Module.Finite k₁ N₁.Carrier :=
        inferInstanceAs (Module.Finite k₁ (k₁ ⊗[k] N.Carrier))
      obtain ⟨k₂, _, _, _, _, hk₂⟩ := ih k₁ K.quotientFL N₁ (by
        change Module.finrank k₁ ((k₁ ⊗[k] M.Carrier) ⧸ LinearMap.range g.toLinearMap) +
          Module.finrank k₁ (k₁ ⊗[k] N.Carrier) ≤ n
        omega)
      let _ : Algebra k k₂ := ((algebraMap k₁ k₂).comp (algebraMap k k₁)).toAlgebra
      have : IsScalarTower k k₁ k₂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
      refine ⟨k₂, inferInstance, inferInstance, inferInstance, inferInstance, fun hperf₂ hσ₂ => ?_⟩
      have hσ₁₂ : ∀ c : k₁, algebraMap k₁ k₂ (frobenius k₁ p c) =
          frobenius k₂ p (algebraMap k₁ k₂ c) := fun c => by simp [frobenius_def, map_pow]
      obtain ⟨hQ₂, hN₂⟩ := hk₂ hperf₂ hσ₁₂
      have hC₂ : FLModule.HasPrimitiveCyclicDevissageField (p := p) hperf₂
          (C.baseChange k₂ (frobenius k₂ p) hσ₁₂) := by
        obtain ⟨iso⟩ := FLModule.cyclicSimple_baseChange_iso (p := p) hperf₂ hσ₁₂ e he r' hr' hprim
        exact FLModule.HasPrimitiveCyclicDevissageField.primitiveCyclic iso hprim
      have hM₁₂ : FLModule.HasPrimitiveCyclicDevissageField (p := p) hperf₂
          (M₁.baseChange k₂ (frobenius k₂ p) hσ₁₂) :=
        FLModule.HasPrimitiveCyclicDevissageField.ext
          (S₁.baseChangeField k₂ (frobenius k₂ p) hσ₁₂) hC₂ hQ₂
      obtain ⟨isoM⟩ := FLModule.baseChange_baseChange_iso (p := p) hperf₂ hσ₁ hσ₁₂ hσ₂ M
      obtain ⟨isoN⟩ := FLModule.baseChange_baseChange_iso (p := p) hperf₂ hσ₁ hσ₁₂ hσ₂ N
      exact ⟨FLModule.HasPrimitiveCyclicDevissageField.of_iso isoM hM₁₂,
        FLModule.HasPrimitiveCyclicDevissageField.of_iso isoN hN₂⟩
    by_cases hM : Subsingleton M.Carrier
    · by_cases hN : Subsingleton N.Carrier
      · exact triv k M N hM hN
      · obtain ⟨k', i1, i2, i3, i4, h⟩ := core N M (not_subsingleton_iff_nontrivial.mp hN) (by omega)
        exact ⟨k', i1, i2, i3, i4, fun hperf' hσ => (h hperf' hσ).symm⟩
    · exact core M N (not_subsingleton_iff_nontrivial.mp hM) hle

/-! ## Level one over a finite field, without dévissage hypotheses -/

/-- **Full faithfulness and `Ext¹`-injectivity for all finite Fontaine–Laffaille modules over a
finite field.** Let `p ≥ 5`, let `k` be a finite field of characteristic `p` embedded in `𝒪^♭`,
and let `Γ` act through the stabilizer of the embedded field. Then, for all finite
Fontaine–Laffaille modules `M`, `N` over `k`, the level-one realization is faithful and full on
morphisms `M → N`, and every strict extension of `M` by `N` whose realization splits
equivariantly is split. -/
theorem TcrisHom.unram_full_faithful_and_ext1Injective_finite
    (hp5 : 5 ≤ p)
    {k : Type u} [Field k] [CharP k p] [Fintype k]
    (ι : k →+* OFlat (p := p))
    {Γ : Type} [Group Γ] (ψ : Γ →* Gp p)
    (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (hψ_K0 : ∀ g : Gp p, (∀ x : k, g • ι x = ι x) → g ∈ Set.range ψ)
    (M N : FLModule.{u, u} k (frobenius k p) p)
    (hM_fl : IsFiniteLength k M.Carrier) (hN_fl : IsFiniteLength k N.Carrier) :
    letI : Fact p.Prime := ⟨hp.out⟩
    let hperf : Function.Surjective (frobenius k p) := Finite.surjective_of_injective (frobenius_inj k p)
    let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
    let MW := M.restrictScalars (WittMod.equivModOne p hperf).toRingHom (WittMod.equivModOne_frob p hperf) hperf
    let NW := N.restrictScalars (WittMod.equivModOne p hperf).toRingHom (WittMod.equivModOne_frob p hperf) hperf
    Function.Injective (TcrisHom.map P (M := MW) (N := NW)) ∧
    TcrisHom.UnramIsFullOn P MW NW ∧
    TcrisHom.UnramExt1Injective.{u, u, 0, 0} P MW NW := by
  have hMnoeth : IsNoetherian k M.Carrier := (isFiniteLength_iff_isNoetherian_isArtinian.mp hM_fl).1
  have hNnoeth : IsNoetherian k N.Carrier := (isFiniteLength_iff_isNoetherian_isArtinian.mp hN_fl).1
  obtain ⟨k', _, _, _, _, h⟩ :=
    FLModule.exists_finiteExtension_hasPrimitiveCyclicDevissage_pair (p := p) _ k M N le_rfl
  let _ : Fintype k' := Fintype.ofFinite k'
  obtain ⟨hM', hN'⟩ := h (Finite.surjective_of_injective (frobenius_inj k' p))
    (fun c => by simp [frobenius_def, map_pow])
  exact TcrisHom.unram_full_faithful_and_ext1Injective_of_finitePrimitiveSplit hp5 ι ψ hfix hψ_K0
    M N hM_fl hN_fl hM' hN'

end New.Congruences.FontaineLaffaille
