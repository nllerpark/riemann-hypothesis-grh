/-
Copyright (c) 2026 Park Junhu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Park Junhu
-/
import New.Congruences.FontaineLaffaille.O1UnconditionalExt1
import New.Congruences.FontaineLaffaille.O2CyclicSimpleIrreducibility

/-!
# Mixed-Weight `Ext¹` & Fullness for Primitive Cyclic Simple FL Modules
(Fontaine–Laffaille 1982, Theorem 5.3 + Lemmes 6.4–6.5)

This module treats the mixed-weight `d ≥ 2` cases (`hFull_RC`, `hFull_CR`, `hFull_CC`
for all primitive cyclic simples, and mixed-weight `hExt1_RC`, `hExt1_CR`,
`hExt1_CC` theorems) and applies them to `HasPrimitiveCyclicDevissage`:

1. **Section 1 — Cyclic-Shift Isomorphism & Reusable Leading-Term Embedding `Φ`:**
   - `FLModule.rankOneUnit_iso_cyclicSimpleWittModOne`: identifies `rankOneUnit` with
     `cyclicSimpleWittModOne` at `d = 1` (trivially primitive).
   - `FLModule.cyclicSimple_shift_iso` / `FLModule.cyclicSimpleWittModOne_shift_iso`: shifting
     weights by `s : Fin d` intertwines `u ^ (p ^ s)` with `u`.
   - `TcrisHom.exists_leadingTermMap_cyclicSimpleWittModOne`: extracts the canonical injective
     additive map `Φ : TcrisHom (cyclicSimpleWittModOne k hperf d hd r hr u) P →+ ResidueField OFlat`
     for any chosen root `π ^ (p^d - 1) = constantCoeff xi`, with exact `(p^d)`-power law,
     tame-inertia `ω_d^{N_0}` equivariance, Frobenius-power `g₀ = frobG ^ f` equivariance
     (with a nonzero constant independent of `u`), and bijectivity onto `K_d = {x | x^(p^d) = x}`
     when `r` is primitive.

2. **Section 2 — Fullness (`UnramIsFullOn`) on all Primitive Cyclic Simple Pairs
   (`hFull_RC`, `hFull_CR`, `hFull_CC`):**
   - `exists_pPoly_of_addHom_finiteField`: every additive map `K_d →+ F` is uniquely a
     `p`-polynomial `∑ i : Fin d, c i * x ^ (p ^ i)`.
   - `TcrisHom.eq_zero_of_not_cyclicShift_primitive`: Hom vanishing for all non-cyclic-shift
     primitive cyclic simple pairs (covering all `d₁ ≠ d₂`, hence all `RC` and `CR` pairs with
     `d ≥ 2` over any perfect field `k` and any prime `p`).
   - `TcrisHom.unram_isFullOn_primitiveCyclic_finite` & `_isAlgClosed`:
     `UnramIsFullOn` for all primitive `CC` (and hence all `RC` and `CR`) pairs over any
     finite field `k` with `hψ_K0` and over any algebraically closed field `k` with `hInertia`.

3. **Section 3 — Mixed-Weight `UnramExt1Injective` (`hExt1_RC`, `hExt1_CR`, `hExt1_CC`):**
   - Algebraic `Ext¹ = 0` vanishing (over any field `k`, any prime `p`, no Galois splitting):
     - `TcrisHom.unram_ext1Injective_RC_of_le_all` (`d ≥ 2`, `r` primitive, `∀ l, s ≤ r l`),
     - `TcrisHom.unram_ext1Injective_CR_of_all_le` (`d ≥ 2`, `r` primitive, `∀ j, r j ≤ s`),
     - `TcrisHom.unram_ext1Injective_CC_of_all_le_not_shift` (`∀ j l, r₁ j ≤ r₂ l`, not a shift).
   - Cyclic `A_cris/p` valuation obstruction (`5 ≤ p`, any finite field `k` with `hψ_K0`):
     - `Acris.not_exists_cyclic_divFrob_system_of_five_le_finite`,
     - `TcrisHom.unram_ext1Injective_CR_of_le_all_finite` (`∀ j, s ≤ r j`, `∃ j, s < r j`),
     - `TcrisHom.unram_ext1Injective_CR_of_consecutive_weights_finite`: all `s < p - 1`
       when `max r ≤ min r + 1` (covering `r = ![0, 1]` for every `s < p - 1`).

4. **Section 4 — Full Faithfulness and Subquotient Closure on `HasPrimitiveCyclicDevissage`
   (using `O1UnconditionalExt1` and `O2CyclicSimpleIrreducibility`).**

5. **Section 5 — Concrete Nonzero Mixed-Weight `d = 2` (`r = ![0, 1]`, `5 ≤ p`) Examples.**
-/

noncomputable section

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1200000

namespace New.Congruences.FontaineLaffaille

open New New.Period New.Variety Ideal Submodule Module Nat Polynomial

/-! ============================================================================================
## Section 1: Cyclic-Shift Isomorphism & Reusable Leading-Term Embedding `Φ`
============================================================================================ -/

section LeadingTermInfrastructure

variable {p : ℕ} [hp : ThePrime p]

/-- Every weight tuple of length `d = 1` is trivially primitive. -/
lemma isPrimitivePeriod_one (r : Fin 1 → ℕ) : IsPrimitivePeriod (by omega : 0 < 1) r := by
  intro s _
  have := s.isLt; omega

/-- Explicit isomorphism identifying `FLModule.rankOneUnit` over `(WittMod p k 1, WittMod.frob)`
with `FLModule.cyclicSimpleWittModOne` at `d = 1`. -/
def FLModule.rankOneUnit_iso_cyclicSimpleWittModOne
    {k : Type*} [Field k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    (r : ℕ) (hr : r < p - 1) (u : (@WittMod p ⟨hp.out⟩ k _ 1)ˣ) :
    haveI : Fact p.Prime := ⟨hp.out⟩
    let eq1 := WittMod.equivModOne p hperf
    FLModule.Iso
      (FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p r hr u)
      (FLModule.cyclicSimpleWittModOne (p := p) k hperf 1 (by omega)
        (fun _ => r) (fun _ => hr) (Units.map eq1.toMonoidHom u)) := by
  haveI : Fact p.Prime := ⟨hp.out⟩
  let eq1 := WittMod.equivModOne p hperf
  let uk : kˣ := Units.map eq1.toMonoidHom u
  let R := FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p r hr u
  let C := FLModule.cyclicSimpleWittModOne (p := p) k hperf 1 (by omega) (fun _ => r) (fun _ => hr) uk
  let homLM : R.Carrier →ₗ[WittMod p k 1] C.Carrier :=
    { toFun := fun x _ => eq1 x
      map_add' := fun x y => funext fun _ => map_add eq1 x y
      map_smul' := fun c x => funext fun _ => by
        change eq1 (c * x) = eq1 c * eq1 x
        exact map_mul eq1 c x }
  let invLM : C.Carrier →ₗ[WittMod p k 1] R.Carrier :=
    { toFun := fun v => eq1.symm (v 0)
      map_add' := fun v w => map_add eq1.symm (v 0) (w 0)
      map_smul' := fun c v => by
        change eq1.symm (eq1 c * v 0) = c * eq1.symm (v 0)
        rw [map_mul, eq1.symm_apply_apply] }
  let hom : FLModule.Hom R C :=
    { toLinearMap := homLM
      map_fil := fun i => by
        rintro _ ⟨x, hx, rfl⟩ j hj
        dsimp only at hj
        have hnot : ¬ (i ≤ r) := by omega
        have hx0 : x = 0 := by simpa [R, FLModule.rankOneUnit, hnot] using hx
        change eq1 x = 0
        rw [hx0, map_zero]
      comm_divFrob := fun i x => by
        funext j
        have hj0 : j = 0 := Subsingleton.elim j 0
        subst hj0
        have hprev : finPrev (by omega : 0 < 1) (0 : Fin 1) = 0 := Subsingleton.elim _ _
        change eq1 (R.divFrob i x) =
          if r = i then (if (0 : Fin 1).val = 0 then uk.val else 1) * (eq1 x.1) ^ p else 0
        by_cases hri : r = i
        · subst hri
          simp only [↓reduceIte, Fin.val_zero, R, FLModule.rankOneUnit, le_refl, dite_true,
            LinearMap.coe_mk, AddHom.coe_mk, Nat.sub_self, pow_zero, one_smul, map_mul, uk,
            Units.coe_map]
          rw [WittMod.equivModOne_frob p hperf, frobenius_def]; rfl
        · simp only [hri, ↓reduceIte]
          by_cases hle : i ≤ r
          · have hpos : 0 < r - i := by omega
            simp only [R, FLModule.rankOneUnit, hle, dite_true, LinearMap.coe_mk, AddHom.coe_mk,
              map_nsmul]
            have hp0 : (p ^ (r - i) : ℕ) • eq1 (u.val * WittMod.frob p k 1 x.1) = 0 := by
              rw [← Nat.cast_smul_eq_nsmul k, Nat.cast_pow, CharP.cast_eq_zero k p,
                zero_pow (by omega), zero_smul]
            exact hp0
          · simp only [R, FLModule.rankOneUnit, hle, dite_false, LinearMap.zero_apply, map_zero] }
  let inv : FLModule.Hom C R :=
    { toLinearMap := invLM
      map_fil := fun i => by
        rintro _ ⟨v, hv, rfl⟩
        by_cases hle : i ≤ r
        · simp [R, FLModule.rankOneUnit, hle]
        · have hv0 : v 0 = 0 := hv 0 (by dsimp only; omega)
          change eq1.symm (v 0) ∈ (if i ≤ r then ⊤ else ⊥)
          simp [hle, hv0]
      comm_divFrob := fun i v => by
        have hprev : finPrev (by omega : 0 < 1) (0 : Fin 1) = 0 := Subsingleton.elim _ _
        apply eq1.injective
        change eq1 (eq1.symm (if r = i then (if (0 : Fin 1).val = 0 then uk.val else 1) * (v.1 (finPrev (by omega) 0)) ^ p else 0)) =
          eq1 (R.divFrob i ⟨eq1.symm (v.1 0), _⟩)
        rw [eq1.apply_symm_apply, hprev]
        by_cases hri : r = i
        · subst hri
          simp only [↓reduceIte, Fin.val_zero, R, FLModule.rankOneUnit, le_refl, dite_true,
            LinearMap.coe_mk, AddHom.coe_mk, Nat.sub_self, pow_zero, one_smul, map_mul, uk,
            Units.coe_map]
          rw [WittMod.equivModOne_frob p hperf, frobenius_def, eq1.apply_symm_apply]; rfl
        · simp only [hri, ↓reduceIte]
          by_cases hle : i ≤ r
          · simp only [R, FLModule.rankOneUnit, hle, dite_true, LinearMap.coe_mk, AddHom.coe_mk,
              map_nsmul]
            symm
            rw [← Nat.cast_smul_eq_nsmul k, Nat.cast_pow, CharP.cast_eq_zero k p,
              zero_pow (by omega), zero_smul]
          · simp only [R, FLModule.rankOneUnit, hle, dite_false, LinearMap.zero_apply, map_zero] }
  exact
    { hom := hom
      inv := inv
      hom_inv := FLModule.Hom.ext fun v => funext fun j => by
        have hj : j = 0 := Subsingleton.elim j 0
        subst hj
        change eq1 (eq1.symm (v 0)) = v 0
        exact eq1.apply_symm_apply (v 0)
      inv_hom := FLModule.Hom.ext fun x => eq1.symm_apply_apply x }

/-- Cyclic shift isomorphism over `(k, frobenius k p)`: if `r₁ j = r₂ ((j + s) % d)`, then
`FLModule.cyclicSimple k d hd r₁ hr₁ (u ^ (p ^ s.val))` is isomorphic to
`FLModule.cyclicSimple k d hd r₂ hr₂ u`. -/
def FLModule.cyclicSimple_shift_iso
    (k : Type*) [Field k] [CharP k p]
    {d : ℕ} (hd : 0 < d) (r₁ r₂ : Fin d → ℕ)
    (hr₁ : ∀ j : Fin d, r₁ j < p - 1) (hr₂ : ∀ j : Fin d, r₂ j < p - 1)
    (s : Fin d) (hshift : ∀ j : Fin d, r₁ j = r₂ ⟨(j.val + s.val) % d, Nat.mod_lt _ hd⟩)
    (u : kˣ) :
    FLModule.Iso
      (FLModule.cyclicSimple (p := p) k d hd r₁ hr₁ (u ^ (p ^ s.val)))
      (FLModule.cyclicSimple (p := p) k d hd r₂ hr₂ u) := by
  let M₁ := FLModule.cyclicSimple (p := p) k d hd r₁ hr₁ (u ^ (p ^ s.val))
  let M₂ := FLModule.cyclicSimple (p := p) k d hd r₂ hr₂ u
  let sh : Fin d → Fin d := fun j => ⟨(j.val + s.val) % d, Nat.mod_lt _ hd⟩
  let shInv : Fin d → Fin d := fun j' => ⟨(j'.val + d - s.val) % d, Nat.mod_lt _ hd⟩
  have hsh_inv : ∀ j : Fin d, shInv (sh j) = j := fun j => by
    apply Fin.ext
    dsimp only [sh, shInv]
    by_cases hlt : j.val + s.val < d
    · rw [Nat.mod_eq_of_lt hlt]
      have h1 : j.val + s.val + d - s.val = d + j.val := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt j.isLt]
    · have hmod : (j.val + s.val) % d = j.val + s.val - d := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
      have h1 : j.val + s.val - d + d - s.val = j.val := by omega
      rw [h1, Nat.mod_eq_of_lt j.isLt]
  have hinv_sh : ∀ j' : Fin d, sh (shInv j') = j' := fun j' => by
    apply Fin.ext
    dsimp only [sh, shInv]
    by_cases hlt : j'.val < s.val
    · have hmod : (j'.val + d - s.val) % d = j'.val + d - s.val := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      have h1 : j'.val + d - s.val + s.val = j'.val + d := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt j'.isLt]
    · have h1 : j'.val + d - s.val = d + (j'.val - s.val) := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : j'.val - s.val < d)]
      have h2 : j'.val - s.val + s.val = j'.val := by omega
      rw [h2, Nat.mod_eq_of_lt j'.isLt]
  have hshInv_prev : ∀ j' : Fin d, finPrev hd (shInv j') = shInv (finPrev hd j') := fun j' => by
    have h1 : sh (finPrev hd (shInv j')) = finPrev hd j' := by
      apply Fin.ext
      dsimp only [sh, finPrev]
      have h2 := congrArg Fin.val (hinv_sh j')
      dsimp only [sh, shInv] at h2
      rw [Nat.mod_add_mod]
      have h3 : (shInv j').val + d - 1 + s.val = ((shInv j').val + s.val) + d - 1 := by omega
      rw [h3]
      have h4 : (((shInv j').val + s.val) + d - 1) % d =
          ((((shInv j').val + s.val) % d) + d - 1) % d := by
        have hpos : 1 ≤ d := hd
        have hsum : (shInv j').val + s.val + d - 1 = (shInv j').val + s.val + (d - 1) := by omega
        have hsum2 : (shInv j').val + s.val % d + d - 1 = (shInv j').val + s.val % d + (d - 1) := by omega
        rw [hsum, show ((shInv j').val + s.val) % d + d - 1 = ((shInv j').val + s.val) % d + (d - 1) by omega,
          Nat.mod_add_mod]
      rw [h4, h2]
    have h5 := congrArg shInv h1
    rwa [hsh_inv] at h5
  -- Scaling coefficient `c j = if j.val + s.val < d then 1 else u ^ (p ^ (j.val + s.val - d))`.
  let c : Fin d → kˣ := fun j =>
    if j.val + s.val < d then 1 else u ^ (p ^ (j.val + s.val - d))
  -- Key cocycle identity:
  -- `c (finNext hd j) * (if (finNext hd j).val = 0 then u^(p^s) else 1) = (if (sh (finNext hd j)).val = 0 then u else 1) * (c j)^p`
  -- written in terms of `j' = sh (finNext hd j)` (so `finPrev hd j' = sh j`, `shInv j' = finNext hd j`):
  have hcocycle : ∀ j' : Fin d,
      (c (shInv j')).val * (if (shInv j').val = 0 then (u ^ (p ^ s.val)).val else 1) =
        (if j'.val = 0 then u.val else 1) * ((c (finPrev hd (shInv j'))).val) ^ p := by
    intro j'
    set j := shInv j'
    have hj'_eq : j' = sh j := (hinv_sh j').symm
    have hprev_eq : finPrev hd j = ⟨(j.val + d - 1) % d, Nat.mod_lt _ hd⟩ := rfl
    by_cases hs0 : s.val = 0
    · have hj'v : j'.val = j.val := by rw [hj'_eq]; dsimp only [sh]; rw [hs0, add_zero, Nat.mod_eq_of_lt j.isLt]
      have hlt1 : j.val + 0 < d := by omega
      have hlt2 : (finPrev hd j).val + 0 < d := by omega
      simp only [c, hs0, hlt1, hlt2, ↓reduceIte, Units.val_one, one_mul, one_pow, mul_one,
        pow_zero, pow_one, hj'v]
    · -- `0 < s.val < d`
      have hs_pos : 0 < s.val := Nat.pos_of_ne_zero hs0
      by_cases hj0 : j.val = 0
      · -- `j = 0`: `j' = s` (nonzero), `finPrev hd j = d - 1`, `d - 1 + s ≥ d`.
        have hlt1 : 0 + s.val < d := by omega
        have hj'v : j'.val = s.val := by
          rw [hj'_eq]; dsimp only [sh]; rw [hj0, zero_add, Nat.mod_eq_of_lt s.isLt]
        have hprev_v : (finPrev hd j).val = d - 1 := by
          simp only [finPrev, hj0, zero_add, Nat.mod_eq_of_lt (by omega : d - 1 < d)]
        have hge2 : ¬ ((finPrev hd j).val + s.val < d) := by omega
        have hsub2 : (finPrev hd j).val + s.val - d = s.val - 1 := by omega
        simp only [c, hj0, hlt1, hge2, hj'v, hs0, ↓reduceIte, Units.val_one, one_mul,
          hsub2, Units.val_pow_eq_pow_val, ← pow_mul, ← pow_succ, Nat.sub_add_cancel hs_pos]
      · -- `0 < j.val < d`: `finPrev hd j = j - 1`.
        have hj_pos : 0 < j.val := Nat.pos_of_ne_zero hj0
        have hprev_v : (finPrev hd j).val = j.val - 1 := by
          simp only [finPrev]
          have h1 : j.val + d - 1 = d + (j.val - 1) := by omega
          rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : j.val - 1 < d)]
        by_cases hlt1 : j.val + s.val < d
        · have hlt2 : (finPrev hd j).val + s.val < d := by omega
          have hj'v : j'.val = j.val + s.val := by
            rw [hj'_eq]; dsimp only [sh]; exact Nat.mod_eq_of_lt hlt1
          have hj'ne : j'.val ≠ 0 := by omega
          simp only [c, hlt1, hlt2, hj0, hj'ne, ↓reduceIte, Units.val_one, one_mul, one_pow]
        · by_cases heq : j.val + s.val = d
          · have hlt2 : (finPrev hd j).val + s.val < d := by omega
            have hj'v : j'.val = 0 := by
              rw [hj'_eq]; dsimp only [sh]; rw [heq, Nat.mod_self]
            have hsub1 : j.val + s.val - d = 0 := by omega
            simp only [c, hlt1, hlt2, hj0, hj'v, ↓reduceIte, hsub1, pow_zero, pow_one,
              Units.val_one, mul_one, one_pow]
          · have hgt : d < j.val + s.val := by omega
            have hge2 : ¬ ((finPrev hd j).val + s.val < d) := by omega
            have hj'v : j'.val = j.val + s.val - d := by
              rw [hj'_eq]; dsimp only [sh]
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            have hj'ne : j'.val ≠ 0 := by omega
            have hsub_succ : (finPrev hd j).val + s.val - d + 1 = j.val + s.val - d := by omega
            simp only [c, hlt1, hge2, hj0, hj'ne, ↓reduceIte, mul_one, one_mul,
              Units.val_pow_eq_pow_val, ← pow_mul, ← pow_succ, hsub_succ]
  let homLM : (Fin d → k) →ₗ[k] (Fin d → k) :=
    { toFun := fun v j' => (c (shInv j')).val * v (shInv j')
      map_add' := fun v w => funext fun j' => by simp [mul_add]
      map_smul' := fun a v => funext fun j' => by simp [smul_eq_mul]; ring }
  let invLM : (Fin d → k) →ₗ[k] (Fin d → k) :=
    { toFun := fun w j => (c j).inv * w (sh j)
      map_add' := fun v w => funext fun j => by simp [mul_add]
      map_smul' := fun a v => funext fun j => by simp [smul_eq_mul]; ring }
  have hr_shInv : ∀ j' : Fin d, r₁ (shInv j') = r₂ j' := fun j' => by
    have h := hshift (shInv j')
    have h2 : (⟨((shInv j').val + s.val) % d, Nat.mod_lt _ hd⟩ : Fin d) = j' := hinv_sh j'
    rwa [h2] at h
  let hom : FLModule.Hom M₁ M₂ :=
    { toLinearMap := homLM
      map_fil := fun i => by
        rintro _ ⟨v, hv, rfl⟩ j' hj'
        change (c (shInv j')).val * v (shInv j') = 0
        rw [hv (shInv j') (by rwa [hr_shInv j']), mul_zero]
      comm_divFrob := fun i v => by
        funext j'
        change (c (shInv j')).val *
            (if r₁ (finPrev hd (shInv j')) = i then
              (if (shInv j').val = 0 then (u ^ (p ^ s.val)).val else 1) * (v.1 (finPrev hd (shInv j'))) ^ p
            else 0) =
          (if r₂ (finPrev hd j') = i then
            (if j'.val = 0 then u.val else 1) *
              ((c (shInv (finPrev hd j'))).val * v.1 (shInv (finPrev hd j'))) ^ p
          else 0)
        rw [← hshInv_prev j', ← hr_shInv (finPrev hd j'), ← hshInv_prev j']
        by_cases h : r₁ (finPrev hd (shInv j')) = i
        · simp only [h, ↓reduceIte, mul_pow]
          have hco := hcocycle j'
          linear_combination (v.1 (finPrev hd (shInv j'))) ^ p * hco
        · simp [h] }
  let inv : FLModule.Hom M₂ M₁ :=
    { toLinearMap := invLM
      map_fil := fun i => by
        rintro _ ⟨w, hw, rfl⟩ j hj
        change (c j).inv * w (sh j) = 0
        rw [hw (sh j) (by rw [← hshift j]; exact hj), mul_zero]
      comm_divFrob := fun i w => by
        funext j
        change (c j).inv *
            (if r₂ (finPrev hd (sh j)) = i then
              (if (sh j).val = 0 then u.val else 1) * (w.1 (finPrev hd (sh j))) ^ p
            else 0) =
          (if r₁ (finPrev hd j) = i then
            (if j.val = 0 then (u ^ (p ^ s.val)).val else 1) *
              ((c (finPrev hd j)).inv * w.1 (sh (finPrev hd j))) ^ p
          else 0)
        have hprev_sh : sh (finPrev hd j) = finPrev hd (sh j) := by
          have h := hshInv_prev (sh j)
          rw [hsh_inv j] at h
          have h2 := congrArg sh h
          rwa [hinv_sh] at h2
        rw [← hprev_sh, ← hshift (finPrev hd j)]
        by_cases h : r₁ (finPrev hd j) = i
        · simp only [h, ↓reduceIte, mul_pow]
          have hco := hcocycle (sh j)
          rw [hsh_inv j] at hco
          have hco_inv : (c j).inv * (if (sh j).val = 0 then u.val else 1) =
              (if j.val = 0 then (u ^ (p ^ s.val)).val else 1) * ((c (finPrev hd j)).inv) ^ p := by
            apply mul_left_cancel₀ (c j).ne_zero
            apply mul_right_cancel₀ (pow_ne_zero p (c (finPrev hd j)).ne_zero)
            calc (c j).val * ((c j).inv * (if (sh j).val = 0 then u.val else 1)) * ((c (finPrev hd j)).val) ^ p
                = ((c j).val * (c j).inv) * ((if (sh j).val = 0 then u.val else 1) * ((c (finPrev hd j)).val) ^ p) := by ring
              _ = (c j).val * (if j.val = 0 then (u ^ (p ^ s.val)).val else 1) := by
                    rw [(c j).val_inv, one_mul, ← hco]
              _ = (c j).val * (if j.val = 0 then (u ^ (p ^ s.val)).val else 1) *
                    (((c (finPrev hd j)).inv * (c (finPrev hd j)).val) ^ p) := by
                    rw [(c (finPrev hd j)).inv_val, one_pow, mul_one]
              _ = (c j).val * ((if j.val = 0 then (u ^ (p ^ s.val)).val else 1) * ((c (finPrev hd j)).inv) ^ p) *
                    ((c (finPrev hd j)).val) ^ p := by rw [mul_pow]; ring
          linear_combination (w.1 (sh (finPrev hd j))) ^ p * hco_inv
        · simp [h] }
  exact
    { hom := hom
      inv := inv
      hom_inv := FLModule.Hom.ext fun w => funext fun j' => by
        change (c (shInv j')).val * ((c (shInv j')).inv * w (sh (shInv j'))) = w j'
        rw [hinv_sh j', ← mul_assoc, (c (shInv j')).val_inv, one_mul]
      inv_hom := FLModule.Hom.ext fun v => funext fun j => by
        change (c j).inv * ((c (shInv (sh j))).val * v (shInv (sh j))) = v j
        rw [hsh_inv j, ← mul_assoc, (c j).inv_val, one_mul] }

/-- Cyclic shift isomorphism over `(WittMod p k 1, WittMod.frob p k 1)`. -/
def FLModule.cyclicSimpleWittModOne_shift_iso
    (k : Type*) [Field k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    {d : ℕ} (hd : 0 < d) (r₁ r₂ : Fin d → ℕ)
    (hr₁ : ∀ j : Fin d, r₁ j < p - 1) (hr₂ : ∀ j : Fin d, r₂ j < p - 1)
    (s : Fin d) (hshift : ∀ j : Fin d, r₁ j = r₂ ⟨(j.val + s.val) % d, Nat.mod_lt _ hd⟩)
    (u : kˣ) :
    haveI : Fact p.Prime := ⟨hp.out⟩
    FLModule.Iso
      (FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r₁ hr₁ (u ^ (p ^ s.val)))
      (FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r₂ hr₂ u) := by
  haveI : Fact p.Prime := ⟨hp.out⟩
  let eW := WittMod.equivModOne p hperf
  let iso_k := FLModule.cyclicSimple_shift_iso (p := p) k hd r₁ r₂ hr₁ hr₂ s hshift u
  exact
    { hom := iso_k.hom.restrictScalars eW.toRingHom (WittMod.equivModOne_frob p hperf) hperf
      inv := iso_k.inv.restrictScalars eW.toRingHom (WittMod.equivModOne_frob p hperf) hperf
      hom_inv := FLModule.Hom.ext fun x => by
        change (FLModule.Hom.comp iso_k.hom iso_k.inv).toLinearMap x = x
        rw [iso_k.hom_inv]; rfl
      inv_hom := FLModule.Hom.ext fun x => by
        change (FLModule.Hom.comp iso_k.inv iso_k.hom).toLinearMap x = x
        rw [iso_k.inv_hom]; rfl }

/-- Explicit FL morphism `cyclicSimpleWittModOne d r u₁ → cyclicSimpleWittModOne d r u₂`
induced by `a : k` satisfying `u₂ * a^(p^d) = u₁ * a` (sending `e_j ↦ a^(p^j) • e_j`). -/
def FLModule.cyclicSimpleWittModOne_scaleHom
    (k : Type*) [Field k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    {d : ℕ} (hd : 0 < d) (r : Fin d → ℕ) (hr : ∀ j : Fin d, r j < p - 1)
    (u₁ u₂ : kˣ) (a : k) (ha : u₂.val * a ^ (p ^ d) = u₁.val * a) :
    haveI : Fact p.Prime := ⟨hp.out⟩
    FLModule.Hom
      (FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r hr u₁)
      (FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r hr u₂) := by
  haveI : Fact p.Prime := ⟨hp.out⟩
  let eW := WittMod.equivModOne p hperf
  let hom_k : FLModule.Hom
      (FLModule.cyclicSimple (p := p) k d hd r hr u₁)
      (FLModule.cyclicSimple (p := p) k d hd r hr u₂) :=
    { toLinearMap :=
        { toFun := fun v j => a ^ (p ^ j.val) * v j
          map_add' := fun v w => funext fun j => by simp [mul_add]
          map_smul' := fun c v => funext fun j => by simp [smul_eq_mul]; ring }
      map_fil := fun i => by
        rintro _ ⟨v, hv, rfl⟩ j hj
        change a ^ (p ^ j.val) * v j = 0
        rw [hv j hj, mul_zero]
      comm_divFrob := fun i v => by
        funext j'
        change a ^ (p ^ j'.val) *
            (if r (finPrev hd j') = i then
              (if j'.val = 0 then u₁.val else 1) * (v.1 (finPrev hd j')) ^ p
            else 0) =
          (if r (finPrev hd j') = i then
            (if j'.val = 0 then u₂.val else 1) * (a ^ (p ^ (finPrev hd j').val) * v.1 (finPrev hd j')) ^ p
          else 0)
        by_cases h : r (finPrev hd j') = i
        · simp only [h, ↓reduceIte, mul_pow, ← pow_mul, ← pow_succ]
          by_cases hj0 : j'.val = 0
          · have hprev : (finPrev hd j').val + 1 = d := by
              simp only [finPrev, hj0, zero_add]
              rw [Nat.mod_eq_of_lt (by omega : d - 1 < d)]
              omega
            simp only [hj0, ↓reduceIte, pow_zero, pow_one, hprev]
            linear_combination -(v.1 (finPrev hd j')) ^ p * ha
          · have hprev : (finPrev hd j').val + 1 = j'.val := by
              simp only [finPrev]
              have h1 : j'.val + d - 1 = d + (j'.val - 1) := by omega
              rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : j'.val - 1 < d)]
              omega
            simp only [hj0, ↓reduceIte, one_mul, hprev]
        · simp [h] }
  exact hom_k.restrictScalars eW.toRingHom (WittMod.equivModOne_frob p hperf) hperf

/-! ### Reusable `A_cris/p` Leading-Term Map `Φ` for `cyclicSimpleWittModOne` -/

private lemma acris_frob_ofAinf_xi_decomp_local :
    ∃ (u₀ : (Ainf (p := p))ˣ) (w : Acris (p := p)) (z : Acris (p := p)),
      z ∈ Acris.pdFil (p := p) p ∧
      IsLocalRing.residue (OFlat (p := p)) (WittVector.constantCoeff u₀.val) = 1 ∧
      Acris.frob (Acris.ofAinf (xi (p := p))) =
        (p : Acris (p := p)) * (Acris.ofAinf u₀.val + (p : Acris (p := p)) * w + z) := by
  have : Fact p.Prime := ⟨hp.out⟩
  set t : Ainf (p := p) := WittVector.teichmuller p (WittVector.constantCoeff (xi (p := p)))
  obtain ⟨u, hu⟩ : ∃ u : (Ainf (p := p))ˣ, (p : Ainf (p := p)) * u.val = xi (p := p) - t :=
    associated_p_xi_sub_teichmuller
  have hres_u : IsLocalRing.residue (OFlat (p := p)) (WittVector.constantCoeff u.val) = 1 := by
    have h_teich : toWittResidue (WittVector.teichmuller p (epsRoot (p := p))) = 1 := by
      simpa [tau, sub_eq_zero] using toWittResidue_tau (p := p)
    have h_xi : toWittResidue (xi (p := p)) =
        (p : WittVector p (IsLocalRing.ResidueField (OFlat (p := p)))) := by
      simp [xi, h_teich]
    have h_res_xi : IsLocalRing.residue (OFlat (p := p)) (WittVector.constantCoeff (xi (p := p))) = 0 :=
      (constantCoeff_xi_eq_pow_tau (p := p)).2.2
    have h_t : toWittResidue t = 0 := by
      change WittVector.map (IsLocalRing.residue (OFlat (p := p)))
          (WittVector.teichmuller p (WittVector.constantCoeff (xi (p := p)))) = 0
      rw [WittVector.map_teichmuller, h_res_xi, WittVector.teichmuller_zero]
    have h_red : (p : WittVector p (IsLocalRing.ResidueField (OFlat (p := p)))) * toWittResidue u.val =
        (p : WittVector p (IsLocalRing.ResidueField (OFlat (p := p)))) := by
      have h1 := congrArg (toWittResidue (p := p)) hu
      rw [map_mul, map_natCast, map_sub, h_xi, h_t, sub_zero] at h1
      exact h1
    have h_eq : toWittResidue u.val = 1 := by
      have hsub : (p : WittVector p (IsLocalRing.ResidueField (OFlat (p := p)))) *
          (toWittResidue u.val - 1) = 0 := by linear_combination h_red
      have hp_ne : (p : WittVector p (IsLocalRing.ResidueField (OFlat (p := p)))) ≠ 0 := by
        intro hp0
        have h1 := congrArg (fun v : WittVector p (IsLocalRing.ResidueField (OFlat (p := p))) => v.coeff 1) hp0
        simp [WittVector.coeff_p] at h1
      exact sub_eq_zero.mp (mul_left_cancel₀ hp_ne (hsub.trans (mul_zero _).symm))
    simpa [toWittResidue] using congrArg WittVector.constantCoeff h_eq
  have hpow_diff : ((p : Ainf (p := p)) ^ 2) ∣ t ^ p - xi (p := p) ^ p := by
    have ht_eq : t = xi (p := p) + (-((p : Ainf (p := p)) * u.val)) := by linear_combination hu
    rw [ht_eq, add_pow, Finset.sum_range_succ]
    simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, add_sub_cancel_right]
    refine Finset.dvd_sum fun k hk => ?_
    have hk_lt : k < p := Finset.mem_range.mp hk
    rw [neg_pow, mul_pow]
    by_cases hk0 : k = 0
    · rw [hk0, Nat.sub_zero]
      rcases pow_dvd_pow (p : Ainf (p := p)) hp.out.two_le with ⟨d, hd⟩
      refine ⟨d * (xi (p := p) ^ 0 * (-1 : Ainf (p := p)) ^ p * u.val ^ p * (Nat.choose p 0 : Ainf (p := p))), ?_⟩
      linear_combination (xi (p := p) ^ 0 * (-1 : Ainf (p := p)) ^ p * u.val ^ p * (Nat.choose p 0 : Ainf (p := p))) * hd
    · have hp_ch : p ∣ Nat.choose p k := hp.out.dvd_choose_self hk0 hk_lt
      have h1 : (p : Ainf (p := p)) ∣ (Nat.choose p k : Ainf (p := p)) := Nat.cast_dvd_cast hp_ch
      have h2 : (p : Ainf (p := p)) ∣ (p : Ainf (p := p)) ^ (p - k) := dvd_pow_self _ (by omega)
      have h12 : (p : Ainf (p := p)) ^ 2 ∣
          (p : Ainf (p := p)) ^ (p - k) * (Nat.choose p k : Ainf (p := p)) := by
        rw [sq]; exact mul_dvd_mul h2 h1
      rcases h12 with ⟨d, hd⟩
      refine ⟨d * (xi (p := p) ^ k * ((-1 : Ainf (p := p)) ^ (p - k) * u.val ^ (p - k))), ?_⟩
      linear_combination (xi (p := p) ^ k * ((-1 : Ainf (p := p)) ^ (p - k) * u.val ^ (p - k))) * hd
  rcases hpow_diff with ⟨w₀, hw₀⟩
  let u₀ : (Ainf (p := p))ˣ := u.map (frobEnd (p := p)).toMonoidHom
  have hres_u₀ : IsLocalRing.residue (OFlat (p := p)) (WittVector.constantCoeff u₀.val) = 1 := by
    change IsLocalRing.residue (OFlat (p := p)) (WittVector.constantCoeff (frobEnd u.val)) = 1
    rw [constantCoeff_frobEnd, map_pow, hres_u, one_pow]
  set z : Acris (p := p) :=
    ((p - 1)! : Acris (p := p)) * Acris.pd p (Acris.ofAinf (xi (p := p))) Acris.ofAinf_xi_mem_pdIdeal
  refine ⟨u₀, Acris.ofAinf w₀, z, Ideal.mul_mem_left _ _ (Acris.pd_xi_mem_pdFil p), hres_u₀, ?_⟩
  have hfrob_t : Acris.frob (Acris.ofAinf t) = (Acris.ofAinf t) ^ p := by
    rw [Acris.frob, Acris.act_ofAinf]
    change Acris.ofAinf (frobEnd t) = (Acris.ofAinf t) ^ p
    rw [frobEnd_teichmuller, map_pow]
  have hxi_p : (Acris.ofAinf (xi (p := p))) ^ p = (p : Acris (p := p)) * z := by
    have hfac := Acris.factorial_mul_pd p (Acris.ofAinf (xi (p := p))) Acris.ofAinf_xi_mem_pdIdeal
    have hp_fac : ((p * (p - 1)! : ℕ) : Acris (p := p)) = (p ! : Acris (p := p)) :=
      congrArg (Nat.cast : ℕ → Acris (p := p)) (Nat.mul_factorial_pred hp.out.ne_zero)
    rw [← hfac, ← hp_fac]
    simp only [z, Nat.cast_mul]; ring
  have hxi_split : Acris.ofAinf (xi (p := p)) =
      Acris.ofAinf t + (p : Acris (p := p)) * Acris.ofAinf u.val := by
    have h := congrArg (Acris.ofAinf (p := p)) (by linear_combination -hu : xi (p := p) = t + (p : Ainf (p := p)) * u.val)
    simpa [map_add, map_mul, map_natCast] using h
  have ht_p_eq : (Acris.ofAinf t) ^ p =
      (Acris.ofAinf (xi (p := p))) ^ p + (p : Acris (p := p)) ^ 2 * Acris.ofAinf w₀ := by
    have h := congrArg (Acris.ofAinf (p := p)) (by linear_combination hw₀ : t ^ p = xi (p := p) ^ p + (p : Ainf (p := p)) ^ 2 * w₀)
    simpa [map_add, map_mul, map_pow, map_natCast] using h
  have hfrob_u : Acris.frob (Acris.ofAinf u.val) = Acris.ofAinf u₀.val := by
    rw [Acris.frob, Acris.act_ofAinf]; rfl
  have hfrob_add : Acris.frob (Acris.ofAinf t + (p : Acris (p := p)) * Acris.ofAinf u.val) =
      Acris.frob (Acris.ofAinf t) + (p : Acris (p := p)) * Acris.frob (Acris.ofAinf u.val) := by
    rw [map_add, map_mul, map_natCast]
  rw [hxi_split, hfrob_add, hfrob_t, ht_p_eq, hxi_p, hfrob_u]
  ring

/-- Shared form of the `A_inf` plus `pdFil p` decomposition used by the RC realization. -/
lemma acris_frob_ofAinf_xi_decomp_o1 :
    ∃ (u₀ : (Ainf (p := p))ˣ) (w : Acris (p := p)) (z : Acris (p := p)),
      z ∈ Acris.pdFil (p := p) p ∧
      IsLocalRing.residue (OFlat (p := p)) (WittVector.constantCoeff u₀.val) = 1 ∧
      Acris.frob (Acris.ofAinf (xi (p := p))) =
        (p : Acris (p := p)) * (Acris.ofAinf u₀.val + (p : Acris (p := p)) * w + z) :=
  acris_frob_ofAinf_xi_decomp_local

private lemma acris_pdFil_decomp_xi_pow_local {r : ℕ} (hr : r < p - 1)
    {x : Acris (p := p)} (hx : x ∈ Acris.pdFil (p := p) r) :
    ∃ (b : Ainf (p := p)) (y : Acris (p := p)),
      y ∈ Acris.pdFil (p := p) p ∧ x = Acris.ofAinf (xi (p := p) ^ r * b) + y := by
  obtain ⟨a, y, hy_pd, hx_eq⟩ := Acris.exists_ofAinf_add_mem_pdFil x
  have hy_r : y ∈ Acris.pdFil (p := p) r := Acris.pdFil_antitone (by omega) hy_pd
  have ha_pd : Acris.ofAinf a ∈ Acris.pdFil (p := p) r := by
    have := Submodule.sub_mem _ hx hy_r
    rwa [hx_eq, add_sub_cancel_right] at this
  have hdvd_bdr : (algebraMap Ainf BdRPlus (xi (p := p))) ^ r ∣ algebraMap Ainf BdRPlus a := by
    simpa [Acris.fil, Ideal.mem_comap, Ideal.mem_span_singleton, Acris.toBdRPlus_ofAinf] using
      Acris.pdFil_le_fil r ha_pd
  have hdvd_bplus : (algebraMap Ainf BPlus (xi (p := p))) ^ r ∣ algebraMap Ainf BPlus a := by
    rw [IsScalarTower.algebraMap_apply Ainf BPlus BdRPlus] at hdvd_bdr
    exact BdRPlus.xi_pow_dvd_iff.mp hdvd_bdr
  obtain ⟨b, rfl⟩ : xi (p := p) ^ r ∣ a := xi_pow_dvd_of_algebraMap_BPlus_dvd hdvd_bplus
  exact ⟨b, y, hy_pd, hx_eq⟩

private lemma exists_fin_dvd_min_local {R : Type*} [CommRing R] [IsDomain R] [ValuationRing R]
    {d : ℕ} (hd : 0 < d) (w : Fin d → R) :
    ∃ j₀ : Fin d, ∀ j : Fin d, w j₀ ∣ w j := by
  have hrec : ∀ s : Finset (Fin d), s.Nonempty → ∃ j₀ ∈ s, ∀ j ∈ s, w j₀ ∣ w j := by
    intro s hs
    induction s using Finset.cons_induction with
    | empty => exact absurd hs Finset.not_nonempty_empty
    | cons a s ha ih =>
      by_cases hs_ne : s.Nonempty
      · obtain ⟨j₁, hj₁, hmin⟩ := ih hs_ne
        rcases ValuationRing.dvd_total (w a) (w j₁) with h | h
        · refine ⟨a, Finset.mem_cons_self a s, fun j hj => ?_⟩
          rcases Finset.mem_cons.mp hj with rfl | hjs
          · exact dvd_refl _
          · exact dvd_trans h (hmin j hjs)
        · refine ⟨j₁, Finset.mem_cons_of_mem hj₁, fun j hj => ?_⟩
          rcases Finset.mem_cons.mp hj with rfl | hjs
          · exact h
          · exact hmin j hjs
      · rw [Finset.not_nonempty_iff_eq_empty] at hs_ne
        subst hs_ne
        exact ⟨a, Finset.mem_cons_self a ∅, fun j hj => by rw [Finset.mem_singleton.mp hj]⟩
  obtain ⟨j₀, _, hmin⟩ := hrec Finset.univ ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  exact ⟨j₀, fun j => hmin j (Finset.mem_univ j)⟩

private lemma oflat_cyclic_congruence_divisibility_local {d : ℕ} (hd : 0 < d)
    {r : Fin d → ℕ} (hr : ∀ j, r j < p - 1)
    {π : OFlat (p := p)} (hπ : π ^ (p ^ d - 1) = WittVector.constantCoeff (xi (p := p)))
    {u₀ : (OFlat (p := p))ˣ} (hu₀ : IsLocalRing.residue (OFlat (p := p)) u₀.val = 1)
    (v : Fin d → (OFlat (p := p))ˣ) (b : Fin d → OFlat (p := p))
    (hcong : ∀ j : Fin d,
      (WittVector.constantCoeff (xi (p := p))) ^ p ∣
        u₀.val ^ (r j) * (b j) ^ p -
          (v j).val * (WittVector.constantCoeff (xi (p := p))) ^ (r (finNext hd j)) * b (finNext hd j)) :
    ∃ c : Fin d → OFlat (p := p),
      (∀ j : Fin d, b j = c j * π ^ (cyclicWeightNat p hd r j)) ∧
      (∀ j : Fin d, WittVector.constantCoeff (xi (p := p)) ∣
        u₀.val ^ (r j) * (c j) ^ p - (v j).val * c (finNext hd j)) ∧
      (IsLocalRing.residue (OFlat (p := p)) (c ⟨0, hd⟩) = 0 →
        ∀ j : Fin d, WittVector.constantCoeff (xi (p := p)) ∣ b j) := by
  set M : ℕ := p ^ d - 1
  set N : Fin d → ℕ := fun j => cyclicWeightNat p hd r j
  have hξ_ne : WittVector.constantCoeff (xi (p := p)) ≠ 0 := (constantCoeff_xi_eq_pow_tau (p := p)).2.1
  have hξ_res : IsLocalRing.residue (OFlat (p := p)) (WittVector.constantCoeff (xi (p := p))) = 0 :=
    (constantCoeff_xi_eq_pow_tau (p := p)).2.2
  have hπ_ne : π ≠ 0 := by
    intro h0
    have hM_pos : 0 < M := by
      have h1 : 2 ≤ p ^ d := le_trans hp.out.two_le (by simpa using Nat.pow_le_pow_right hp.out.pos hd)
      omega
    exact hξ_ne (by rw [← hπ, h0, zero_pow (Nat.ne_of_gt hM_pos)])
  have hN_lt : ∀ j, N j < M := fun j => cyclicWeightNat_lt (p := p) hd hr j
  let w : Fin d → OFlat (p := p) := fun j => b j * π ^ (M - N j)
  obtain ⟨j₀, hj₀_min⟩ := exists_fin_dvd_min_local hd w
  have hπM_dvd_w0 : π ^ M ∣ w j₀ := by
    by_contra hnot
    rcases ValuationRing.dvd_total (π ^ M) (w j₀) with h | ⟨q, hq⟩
    · exact hnot h
    · have hq_nu : ¬ IsUnit q := by
        intro hqu; apply hnot
        obtain ⟨qU, rfl⟩ := hqu
        exact ⟨qU⁻¹.val, by rw [hq, mul_assoc, Units.mul_inv, mul_one]⟩
      have hw0_ne : w j₀ ≠ 0 := fun h0 => hnot (by rw [h0]; exact dvd_zero _)
      rcases hj₀_min (finNext hd j₀) with ⟨s, hs⟩
      have hmul_dvd := mul_dvd_mul_left (π ^ (p * (M - N j₀))) (hcong j₀)
      have hLHS : π ^ (p * (M - N j₀)) * (u₀.val ^ (r j₀) * (b j₀) ^ p -
          (v j₀).val * (WittVector.constantCoeff (xi (p := p))) ^ (r (finNext hd j₀)) * b (finNext hd j₀)) =
          u₀.val ^ (r j₀) * (w j₀) ^ p - (v j₀).val * π ^ ((p - 1) * M) * w (finNext hd j₀) := by
        have hshift := cyclicWeightNat_shift (p := p) hd r j₀
        have hexp1 : p * (M - N j₀) + r (finNext hd j₀) * M = (p - 1) * M + (M - N (finNext hd j₀)) := by
          have h1 : N j₀ ≤ M := le_of_lt (hN_lt j₀)
          have h2 : N (finNext hd j₀) ≤ M := le_of_lt (hN_lt (finNext hd j₀))
          have hp1 : 1 ≤ p := hp.out.one_le
          zify [h1, h2, hp1] at hshift ⊢
          linarith
        rw [mul_sub]
        congr 1
        · simp only [w, mul_pow, ← pow_mul, mul_comm (M - N j₀) p]; ring
        · rw [← hπ, ← pow_mul]
          calc π ^ (p * (M - N j₀)) * ((v j₀).val * π ^ (M * r (finNext hd j₀)) * b (finNext hd j₀))
              = (v j₀).val * (π ^ (p * (M - N j₀) + r (finNext hd j₀) * M)) * b (finNext hd j₀) := by
                  rw [pow_add, mul_comm (r (finNext hd j₀)) M]; ring
            _ = (v j₀).val * (π ^ ((p - 1) * M + (M - N (finNext hd j₀)))) * b (finNext hd j₀) := by
                  rw [hexp1]
            _ = (v j₀).val * π ^ ((p - 1) * M) * (b (finNext hd j₀) * π ^ (M - N (finNext hd j₀))) := by
                  rw [pow_add]; ring
      have hmod_dvd : (π ^ M) ^ p ∣ u₀.val ^ (r j₀) * (w j₀) ^ p -
          (v j₀).val * π ^ ((p - 1) * M) * w (finNext hd j₀) := by
        rw [← hLHS]; refine dvd_trans ?_ hmul_dvd; rw [hπ]; exact dvd_mul_left _ _
      have hcancel_dvd : q ^ p ∣ u₀.val ^ (r j₀) - (v j₀).val * q ^ (p - 1) * s := by
        rcases hmod_dvd with ⟨t, ht⟩
        refine ⟨t, ?_⟩
        apply mul_left_cancel₀ (pow_ne_zero p hw0_ne)
        have hπ_pm1 : π ^ ((p - 1) * M) = (w j₀ * q) ^ (p - 1) := by rw [mul_comm, pow_mul, hq]
        have hpow_w : (w j₀) ^ (p - 1) * w j₀ = (w j₀) ^ p := by
          rw [← pow_succ, Nat.sub_add_cancel hp.out.pos]
        calc (w j₀) ^ p * (u₀.val ^ (r j₀) - (v j₀).val * q ^ (p - 1) * s)
            = u₀.val ^ (r j₀) * (w j₀) ^ p - (v j₀).val * ((w j₀) ^ (p - 1) * q ^ (p - 1)) * (w j₀ * s) := by
                rw [← hpow_w]; ring
          _ = u₀.val ^ (r j₀) * (w j₀) ^ p - (v j₀).val * π ^ ((p - 1) * M) * w (finNext hd j₀) := by
                rw [← mul_pow, ← hπ_pm1, ← hs]
          _ = (π ^ M) ^ p * t := ht
          _ = (w j₀) ^ p * (q ^ p * t) := by rw [hq, mul_pow]; ring
      have hq_dvd_u : q ∣ u₀.val ^ (r j₀) := by
        have h1 := dvd_trans (dvd_pow_self q hp.out.ne_zero) hcancel_dvd
        have h2 : q ∣ (v j₀).val * q ^ (p - 1) * s :=
          dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self q (by have := hp.out.two_le; omega)) _) _
        simpa [sub_add_cancel] using dvd_add h1 h2
      exact hq_nu (isUnit_of_dvd_unit hq_dvd_u (u₀.isUnit.pow (r j₀)))
  have hπN_dvd : ∀ j : Fin d, π ^ N j ∣ b j := fun j => by
    rcases dvd_trans hπM_dvd_w0 (hj₀_min j) with ⟨cj, hcj⟩
    refine ⟨cj, ?_⟩
    apply mul_right_cancel₀ (pow_ne_zero (M - N j) hπ_ne)
    calc b j * π ^ (M - N j) = π ^ M * cj := hcj
      _ = π ^ (N j + (M - N j)) * cj := by rw [Nat.add_sub_of_le (le_of_lt (hN_lt j))]
      _ = π ^ N j * cj * π ^ (M - N j) := by rw [pow_add]; ring
  let c : Fin d → OFlat (p := p) := fun j => (hπN_dvd j).choose
  have hc_eq : ∀ j : Fin d, b j = c j * π ^ N j := fun j => by
    rw [(hπN_dvd j).choose_spec, mul_comm]
  have hc_cong : ∀ j : Fin d,
      WittVector.constantCoeff (xi (p := p)) ∣
        u₀.val ^ (r j) * (c j) ^ p - (v j).val * c (finNext hd j) := by
    intro j
    have hshift := cyclicWeightNat_shift (p := p) hd r j
    have hbound : p * N j + M ≤ p * M := p_mul_cyclicWeightNat_add_le (p := p) hd hr j
    have h1 := hcong j
    rw [hc_eq j, hc_eq (finNext hd j), ← hπ] at h1
    have hfac : u₀.val ^ (r j) * (c j * π ^ N j) ^ p -
        (v j).val * (π ^ M) ^ (r (finNext hd j)) * (c (finNext hd j) * π ^ N (finNext hd j)) =
        π ^ (p * N j) * (u₀.val ^ (r j) * (c j) ^ p - (v j).val * c (finNext hd j)) := by
      have hpow_eq : (π ^ M) ^ (r (finNext hd j)) * π ^ N (finNext hd j) = π ^ (p * N j) := by
        rw [← pow_mul, ← pow_add, mul_comm M, ← hshift]
      calc u₀.val ^ (r j) * (c j * π ^ N j) ^ p -
            (v j).val * (π ^ M) ^ (r (finNext hd j)) * (c (finNext hd j) * π ^ N (finNext hd j))
          = u₀.val ^ (r j) * (c j) ^ p * π ^ (p * N j) -
            (v j).val * c (finNext hd j) * ((π ^ M) ^ (r (finNext hd j)) * π ^ N (finNext hd j)) := by
              rw [mul_pow, ← pow_mul, mul_comm (N j) p]; ring
        _ = _ := by rw [hpow_eq]; ring
    rw [hfac, ← pow_mul, mul_comm M p] at h1
    have hsplit_exp : p * M = p * N j + M + (p * M - (p * N j + M)) := by omega
    rcases h1 with ⟨t, ht⟩
    rw [← hπ]
    refine ⟨π ^ (p * M - (p * N j + M)) * t, ?_⟩
    apply mul_left_cancel₀ (pow_ne_zero (p * N j) hπ_ne)
    calc π ^ (p * N j) * (u₀.val ^ (r j) * (c j) ^ p - (v j).val * c (finNext hd j))
        = π ^ (p * M) * t := ht
      _ = π ^ (p * N j + M + (p * M - (p * N j + M))) * t := by rw [← hsplit_exp]
      _ = π ^ (p * N j) * (π ^ M * (π ^ (p * M - (p * N j + M)) * t)) := by rw [pow_add, pow_add]; ring
  have hzero : IsLocalRing.residue (OFlat (p := p)) (c ⟨0, hd⟩) = 0 →
      ∀ j : Fin d, WittVector.constantCoeff (xi (p := p)) ∣ b j := by
    intro hc0
    have hres_eq : ∀ j : Fin d,
        (IsLocalRing.residue (OFlat (p := p)) (c j)) ^ p =
          IsLocalRing.residue (OFlat (p := p)) (v j).val *
            IsLocalRing.residue (OFlat (p := p)) (c (finNext hd j)) := fun j => by
      rcases hc_cong j with ⟨q, hq⟩
      have h := congrArg (IsLocalRing.residue (OFlat (p := p))) hq
      simp only [map_sub, map_mul, map_pow, hu₀, one_pow, one_mul, hξ_res, zero_mul] at h
      exact sub_eq_zero.mp h
    have hres_all : ∀ j : Fin d, IsLocalRing.residue (OFlat (p := p)) (c j) = 0 := by
      have hstep : ∀ k : ℕ, IsLocalRing.residue (OFlat (p := p)) (c ⟨k % d, Nat.mod_lt _ hd⟩) = 0 := by
        intro k
        induction k with
        | zero => simpa using hc0
        | succ k ih =>
          have h1 := hres_eq ⟨k % d, Nat.mod_lt _ hd⟩
          have hnext : finNext hd ⟨k % d, Nat.mod_lt _ hd⟩ = ⟨(k + 1) % d, Nat.mod_lt _ hd⟩ := by
            apply Fin.ext; simp [finNext, Nat.mod_add_mod]
          rw [hnext, ih, zero_pow hp.out.ne_zero] at h1
          have hv_ne : IsLocalRing.residue (OFlat (p := p)) (v ⟨k % d, Nat.mod_lt _ hd⟩).val ≠ 0 :=
            ((v _).isUnit.map (IsLocalRing.residue (OFlat (p := p)))).ne_zero
          exact (mul_eq_zero.mp h1.symm).resolve_left hv_ne
      intro j
      simpa [Nat.mod_eq_of_lt j.isLt] using hstep j.val
    obtain ⟨j₁, hj₁_min⟩ := exists_fin_dvd_min_local hd c
    let j₀ := finPrev hd j₁
    rcases hj₁_min j₀ with ⟨s, hs⟩
    have hcong0 := hc_cong j₀
    rw [finNext_finPrev] at hcong0
    have hfac : u₀.val ^ (r j₀) * (c j₀) ^ p - (v j₀).val * c j₁ =
        c j₁ * (u₀.val ^ (r j₀) * s * (c j₀) ^ (p - 1) - (v j₀).val) := by
      have hp1 : (c j₀) ^ p = c j₀ * (c j₀) ^ (p - 1) := by
        rw [← _root_.pow_succ', Nat.sub_add_cancel hp.out.pos]
      rw [hp1, hs]; ring
    rw [hfac] at hcong0
    have hunit_fac : IsUnit (u₀.val ^ (r j₀) * s * (c j₀) ^ (p - 1) - (v j₀).val) := by
      rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
      have hp1 : p - 1 ≠ 0 := by have := hp.out.two_le; omega
      simp only [map_sub, map_mul, map_pow, hu₀, one_pow, one_mul, hres_all j₀,
        zero_pow hp1, mul_zero, zero_sub, neg_ne_zero]
      exact ((v j₀).isUnit.map (IsLocalRing.residue (OFlat (p := p)))).ne_zero
    obtain ⟨uF, huF⟩ := hunit_fac
    have hξ_dvd_c1 : WittVector.constantCoeff (xi (p := p)) ∣ c j₁ := by
      rcases hcong0 with ⟨q, hq⟩
      refine ⟨q * uF⁻¹.val, ?_⟩
      calc c j₁ = c j₁ * uF.val * uF⁻¹.val := by rw [mul_assoc, Units.mul_inv, mul_one]
        _ = (WittVector.constantCoeff (xi (p := p)) * q) * uF⁻¹.val := by rw [huF, hq]
        _ = WittVector.constantCoeff (xi (p := p)) * (q * uF⁻¹.val) := mul_assoc _ _ _
    intro j
    rw [hc_eq j]
    exact dvd_mul_of_dvd_left (dvd_trans hξ_dvd_c1 (hj₁_min j)) _
  exact ⟨c, hc_eq, hc_cong, hzero⟩

private lemma acrisMod_divFrob_eq_zero_of_xi_dvd_b_local {r : ℕ} (hr : r < p - 1)
    {x : Acris (p := p)} (hx : x ∈ Acris.pdFil (p := p) r)
    {b : Ainf (p := p)} {y : Acris (p := p)} (hy : y ∈ Acris.pdFil (p := p) p)
    (hx_eq : x = Acris.ofAinf (xi (p := p) ^ r * b) + y)
    (hdvd : WittVector.constantCoeff (xi (p := p)) ∣ WittVector.constantCoeff b) :
    AcrisMod.divFrob (p := p) 1 r (Nat.le_of_lt hr)
      ⟨AcrisMod.mk 1 x, Ideal.mem_map_of_mem _ hx⟩ = 0 := by
  have : Fact p.Prime := ⟨hp.out⟩
  rcases hdvd with ⟨q₀, hq₀⟩
  let b₁ : Ainf (p := p) := b - xi (p := p) * WittVector.teichmuller p q₀
  have hb₁_cc : b₁.coeff 0 = 0 := by
    change WittVector.constantCoeff b₁ = 0
    simp only [b₁, map_sub, map_mul, WittVector.constantCoeff_apply,
      WittVector.teichmuller_coeff_zero]
    exact sub_eq_zero.mpr hq₀
  have hp_dvd_b₁ : (p : Ainf (p := p)) ∣ b₁ := by
    let w' : Ainf (p := p) := WittVector.mk p (fun m => b₁.coeff (m + 1))
    have hwV : WittVector.verschiebung w' = b₁ := by
      ext m; cases m with
      | zero => rw [WittVector.verschiebung_coeff_zero]; exact hb₁_cc.symm
      | succ m => rw [WittVector.verschiebung_coeff_succ, WittVector.coeff_mk]
    have hperf_OFlat : Function.Surjective (frobenius (OFlat (p := p)) p) :=
      (PerfectRing.bijective_frobenius (R := OFlat (p := p)) (p := p)).2
    obtain ⟨qA, hqA⟩ := WittVector.frobenius_surjective_of_perfect p hperf_OFlat w'
    exact ⟨qA, by rw [← hwV, ← hqA, WittVector.verschiebung_frobenius, mul_comm]⟩
  rcases hp_dvd_b₁ with ⟨r₁, hr₁⟩
  have hb_split : b = (p : Ainf (p := p)) * r₁ + xi (p := p) * WittVector.teichmuller p q₀ := by
    linear_combination hr₁
  have hx_split : x = (p : Acris (p := p)) * Acris.ofAinf (xi (p := p) ^ r * r₁) +
      (Acris.ofAinf (xi (p := p) ^ (r + 1) * WittVector.teichmuller p q₀) + y) := by
    have h1 : xi (p := p) ^ r * b =
        (p : Ainf (p := p)) * (xi (p := p) ^ r * r₁) +
          xi (p := p) ^ (r + 1) * WittVector.teichmuller p q₀ := by
      rw [hb_split, pow_succ]; ring
    rw [hx_eq, h1, map_add, map_mul, map_natCast, add_assoc]
  have hofAinf_pd : ∀ (m : ℕ) (a : Ainf (p := p)), Acris.ofAinf (xi (p := p) ^ m * a) ∈ Acris.pdFil (p := p) m := by
    intro m a
    rw [map_mul, map_pow]
    have hxi : (Acris.ofAinf (xi (p := p))) ^ m ∈ Acris.pdFil (p := p) m := by
      rw [← Acris.factorial_mul_pd m (Acris.ofAinf (xi (p := p))) Acris.ofAinf_xi_mem_pdIdeal]
      exact Ideal.mul_mem_left _ _ (Acris.pd_xi_mem_pdFil m)
    exact Ideal.mul_mem_right _ _ hxi
  have h1_pd := hofAinf_pd r r₁
  have h2_pd1 := hofAinf_pd (r + 1) (WittVector.teichmuller p q₀)
  have hy_pd1 : y ∈ Acris.pdFil (p := p) (r + 1) := Acris.pdFil_antitone (by omega) hy
  have h2y_pd1 : Acris.ofAinf (xi (p := p) ^ (r + 1) * WittVector.teichmuller p q₀) + y ∈
      Acris.pdFil (p := p) (r + 1) := Submodule.add_mem _ h2_pd1 hy_pd1
  have h2y_pd : Acris.ofAinf (xi (p := p) ^ (r + 1) * WittVector.teichmuller p q₀) + y ∈
      Acris.pdFil (p := p) r := Acris.pdFil_antitone (Nat.le_succ r) h2y_pd1
  rw [AcrisMod.divFrob_mk 1 r (Nat.le_of_lt hr) ⟨x, hx⟩]
  have hdiv_sum : Acris.divFrob r (Nat.le_of_lt hr) ⟨x, hx⟩ =
      (p : Acris (p := p)) * Acris.divFrob r (Nat.le_of_lt hr) ⟨Acris.ofAinf (xi (p := p) ^ r * r₁), h1_pd⟩ +
      Acris.divFrob r (Nat.le_of_lt hr)
        ⟨Acris.ofAinf (xi (p := p) ^ (r + 1) * WittVector.teichmuller p q₀) + y, h2y_pd⟩ := by
    have hsub : (⟨x, hx⟩ : Acris.pdFil (p := p) r) =
        (p : ℤ_[p]) • ⟨Acris.ofAinf (xi (p := p) ^ r * r₁), h1_pd⟩ +
        ⟨Acris.ofAinf (xi (p := p) ^ (r + 1) * WittVector.teichmuller p q₀) + y, h2y_pd⟩ := by
      apply Subtype.ext
      change x = (p : ℤ_[p]) • Acris.ofAinf (xi (p := p) ^ r * r₁) + _
      rw [Algebra.smul_def, map_natCast, hx_split]
    rw [hsub, map_add, map_smul, Algebra.smul_def, map_natCast]
  have hp_dvd_div : (p : Acris (p := p)) ∣ Acris.divFrob r (Nat.le_of_lt hr) ⟨x, hx⟩ := by
    rw [hdiv_sum]
    refine dvd_add (dvd_mul_right _ _) ?_
    exact ⟨Acris.divFrob (r + 1) (by omega) ⟨_, h2y_pd1⟩, Acris.divFrob_succ (by omega) ⟨_, h2y_pd1⟩⟩
  rcases hp_dvd_div with ⟨w, hw⟩
  rw [hw]
  exact (Ideal.Quotient.eq_zero_iff_mem).mpr (by rw [pow_one, Ideal.mem_span_singleton]; exact ⟨w, rfl⟩)

/-- For any `g : Gp p`, `g • xi = uA * xi` for a unit `uA : Ainfˣ` (and `residue (constantCoeff uA) = 1`
when `g ∈ inertiaGroup`). -/
lemma exists_unit_ainf_smul_xi (g : Gp p) :
    ∃ uA : (Ainf (p := p))ˣ,
      g • xi (p := p) = uA.val * xi (p := p) ∧
      (g ∈ inertiaGroup (Gp p) (intQpBar p) →
        IsLocalRing.residue (OFlat (p := p)) (WittVector.constantCoeff uA.val) = 1) := by
  have : Fact p.Prime := ⟨hp.out⟩
  obtain ⟨uτ, huτ⟩ := associated_smul_tau (p := p) (g := g)
  have hτ_smul : g • tau (p := p) = uτ⁻¹.val * tau (p := p) := by
    calc g • tau (p := p) = (g • tau (p := p)) * uτ.val * uτ⁻¹.val := by
            rw [mul_assoc, Units.mul_inv, mul_one]
      _ = tau (p := p) * uτ⁻¹.val := by rw [huτ]
      _ = uτ⁻¹.val * tau (p := p) := mul_comm _ _
  let uA : (Ainf (p := p))ˣ := (uτ⁻¹.map (frobEnd (p := p)).toMonoidHom) * uτ
  have hξ_smul : g • xi (p := p) = uA.val * xi (p := p) := by
    have hτ_ne : tau (p := p) ≠ 0 := fun h0 => theta_tau_ne_zero (by rw [h0, map_zero])
    have hmu_smul : g • mu (p := p) = (frobEnd uτ⁻¹.val) * mu (p := p) := by
      rw [← frobEnd_tau, smul_frobEnd, hτ_smul, map_mul, frobEnd_tau]
    apply mul_right_cancel₀ hτ_ne
    calc (g • xi (p := p)) * tau (p := p)
        = (g • xi (p := p)) * (uτ.val * (g • tau (p := p))) := by rw [mul_comm uτ.val, huτ]
      _ = uτ.val * ((g • xi (p := p)) * (g • tau (p := p))) := by ring
      _ = uτ.val * (g • (xi (p := p) * tau (p := p))) := by rw [smul_mul']
      _ = uτ.val * (g • mu (p := p)) := by rw [xi_mul_tau]
      _ = uτ.val * (frobEnd uτ⁻¹.val * mu (p := p)) := by rw [hmu_smul]
      _ = (frobEnd uτ⁻¹.val * uτ.val) * (xi (p := p) * tau (p := p)) := by rw [xi_mul_tau]; ring
      _ = uA.val * xi (p := p) * tau (p := p) := by
            change (frobEnd uτ⁻¹.val * uτ.val) * (xi (p := p) * tau (p := p)) =
              (frobEnd uτ⁻¹.val * uτ.val) * xi (p := p) * tau (p := p)
            ring
  refine ⟨uA, hξ_smul, fun hg => ?_⟩
  obtain ⟨uO, huO_smul, huO_res⟩ := exists_unit_inertia_smul_xi (p := p) hg
  have hξ_ne : WittVector.constantCoeff (xi (p := p)) ≠ 0 := (constantCoeff_xi_eq_pow_tau (p := p)).2.1
  have hcc : WittVector.constantCoeff uA.val = uO.val := by
    apply mul_right_cancel₀ hξ_ne
    have h1 := congrArg (WittVector.constantCoeff (p := p)) hξ_smul
    rw [map_mul] at h1
    have hsmul : WittVector.constantCoeff (g • xi (p := p)) = g • WittVector.constantCoeff (xi (p := p)) := rfl
    rw [hsmul, huO_smul] at h1
    exact h1.symm
  rw [hcc, huO_res]

/-- For any `g : Gp p` and any `π : OFlat` with `π ^ (p^d - 1) = constantCoeff xi`, there exists
a unit `r_g : OFlatˣ` such that `g • π = r_g * π`. -/
lemma exists_unit_smul_root_xi {d : ℕ} (hd : 0 < d) {π : OFlat (p := p)}
    (hπ : π ^ (p ^ d - 1) = WittVector.constantCoeff (xi (p := p))) (g : Gp p) :
    ∃ r_g : (OFlat (p := p))ˣ, g • π = r_g.val * π := by
  obtain ⟨uA, huA_smul, _⟩ := exists_unit_ainf_smul_xi (p := p) g
  let u : (OFlat (p := p))ˣ := uA.map (WittVector.constantCoeff (p := p)).toMonoidHom
  have hξ_smul : g • WittVector.constantCoeff (xi (p := p)) = u.val * WittVector.constantCoeff (xi (p := p)) := by
    have h1 := congrArg (WittVector.constantCoeff (p := p)) huA_smul
    rw [map_mul] at h1
    exact h1
  have hξ_ne : WittVector.constantCoeff (xi (p := p)) ≠ 0 := (constantCoeff_xi_eq_pow_tau (p := p)).2.1
  have hπ_pow_ne : π ^ (p ^ d - 1) ≠ 0 := hπ ▸ hξ_ne
  have hpow : (g • π) ^ (p ^ d - 1) = u.val * π ^ (p ^ d - 1) := by
    rw [← smul_pow', hπ, hξ_smul]
  have hn_pos : 0 < p ^ d - 1 := by
    have h1 : 2 ≤ p ^ d := le_trans hp.out.two_le (by simpa using Nat.pow_le_pow_right hp.out.pos hd)
    omega
  rcases ValuationRing.dvd_total π (g • π) with ⟨r, hr⟩ | ⟨s, hs⟩
  · have hr_pow : r ^ (p ^ d - 1) = u.val := by
      apply mul_right_cancel₀ hπ_pow_ne
      rw [← mul_pow, mul_comm r π, ← hr, hpow]
    have hr_unit : IsUnit r := by
      refine isUnit_iff_exists_inv.mpr ⟨r ^ (p ^ d - 1 - 1) * u⁻¹.val, ?_⟩
      calc r * (r ^ (p ^ d - 1 - 1) * u⁻¹.val)
          = r ^ ((p ^ d - 1 - 1) + 1) * u⁻¹.val := by rw [pow_succ]; ring
        _ = r ^ (p ^ d - 1) * u⁻¹.val := by rw [Nat.sub_add_cancel hn_pos]
        _ = u.val * u⁻¹.val := by rw [hr_pow]
        _ = 1 := u.mul_inv
    obtain ⟨rU, rfl⟩ := hr_unit
    exact ⟨rU, by rw [hr, mul_comm]⟩
  · have hs_pow : s ^ (p ^ d - 1) * u.val = 1 := by
      apply mul_right_cancel₀ hπ_pow_ne
      calc s ^ (p ^ d - 1) * u.val * π ^ (p ^ d - 1)
          = s ^ (p ^ d - 1) * (u.val * π ^ (p ^ d - 1)) := by ring
        _ = s ^ (p ^ d - 1) * (g • π) ^ (p ^ d - 1) := by rw [← hpow]
        _ = (g • π * s) ^ (p ^ d - 1) := by rw [mul_comm, mul_pow]
        _ = π ^ (p ^ d - 1) := by rw [← hs]
        _ = 1 * π ^ (p ^ d - 1) := (one_mul _).symm
    have hs_unit : IsUnit s := by
      refine isUnit_iff_exists_inv.mpr ⟨s ^ (p ^ d - 1 - 1) * u.val, ?_⟩
      calc s * (s ^ (p ^ d - 1 - 1) * u.val)
          = s ^ ((p ^ d - 1 - 1) + 1) * u.val := by rw [pow_succ]; ring
        _ = s ^ (p ^ d - 1) * u.val := by rw [Nat.sub_add_cancel hn_pos]
        _ = 1 := hs_pow
    obtain ⟨sU, rfl⟩ := hs_unit
    exact ⟨sU⁻¹, by calc g • π = (g • π * sU.val) * sU⁻¹.val := by rw [mul_assoc, Units.mul_inv, mul_one]
      _ = π * sU⁻¹.val := by rw [← hs]
      _ = sU⁻¹.val * π := mul_comm _ _⟩

/-- **Reusable Leading-Term Embedding `Φ` for `cyclicSimpleWittModOne`:**
For any perfect field `k`, `ι : k →+* OFlat`, `ψ : Γ →* Gp p` fixing `ι`, `d > 0`, `r : Fin d → ℕ`
(`r j < p - 1`), `u : kˣ`, and any chosen root `π : OFlat` with `π^(p^d - 1) = constantCoeff xi`:
constructs an injective additive homomorphism
`Φ : TcrisHom (cyclicSimpleWittModOne k hperf d hd r hr u) P →+ ResidueField OFlat`
with:
1. `(Φ t) ^ (p ^ d) = residue (ι u) * Φ t`;
2. `I_p`-equivariance: `Φ (γ • t) = (residue r_g)^(N 0) * Φ t` whenever `ψ γ ∈ I_p` and `ψ γ • π = r_g * π`;
3. General `frobG ^ f`-equivariance: `Φ (γ • t) = (residue (constantCoeff uξA))^(r 0) * (residue r_g)^(N 0) * (Φ t)^(p^f)`
   whenever `ψ γ = frobG ^ f`, `ψ γ • xi = uξA * xi`, and `ψ γ • π = r_g * π` (note the prefactor is
   independent of `u`);
4. Scaling compatibility: for `a : k` with `u₂ * a^(p^d) = u₁ * a`,
   `Φ₁ (TcrisHom.map P (scaleHom a) t) = residue (ι a) * Φ₂ t`. -/
structure LeadingTermMap
    {k : Type*} [Field k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p))
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p) (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    {d : ℕ} (hd : 0 < d) (r : Fin d → ℕ) (hr : ∀ j : Fin d, r j < p - 1) (u : kˣ)
    (π : OFlat (p := p)) where
  toAddHom :
    TcrisHom (FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r hr u)
      (AcrisModUnramTarget (p := p) ι 1 ψ hfix) →+
    IsLocalRing.ResidueField (OFlat (p := p))
  injective : Function.Injective toAddHom
  pow_pd : ∀ t, (toAddHom t) ^ (p ^ d) = IsLocalRing.residue (OFlat (p := p)) (ι u.val) * toAddHom t
  eq_of_lift : ∀ (t : TcrisHom (FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r hr u)
      (AcrisModUnramTarget (p := p) ι 1 ψ hfix))
      (x₀ : Acris (p := p)) (b₀ : Ainf (p := p)) (y₀ : Acris (p := p)),
      y₀ ∈ Acris.pdFil (p := p) p →
      AcrisMod.mk (p := p) 1 x₀ = t.toLinearMap (Pi.single ⟨0, hd⟩ (1 : k)) →
      x₀ = Acris.ofAinf (xi (p := p) ^ (r ⟨0, hd⟩) * b₀) + y₀ →
      ∀ c₀ : OFlat (p := p),
      WittVector.constantCoeff b₀ = c₀ * π ^ (cyclicWeightNat p hd r ⟨0, hd⟩) →
      toAddHom t = IsLocalRing.residue (OFlat (p := p)) c₀
  exists_lift : ∀ (t : TcrisHom (FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r hr u)
      (AcrisModUnramTarget (p := p) ι 1 ψ hfix)),
      ∃ (x₀ : Acris (p := p)) (b₀ : Ainf (p := p)) (y₀ : Acris (p := p)) (c₀ : OFlat (p := p)),
        y₀ ∈ Acris.pdFil (p := p) p ∧
        AcrisMod.mk (p := p) 1 x₀ = t.toLinearMap (Pi.single ⟨0, hd⟩ (1 : k)) ∧
        x₀ = Acris.ofAinf (xi (p := p) ^ (r ⟨0, hd⟩) * b₀) + y₀ ∧
        WittVector.constantCoeff b₀ = c₀ * π ^ (cyclicWeightNat p hd r ⟨0, hd⟩)

set_option maxHeartbeats 2400000 in
/-- Constructs the canonical `LeadingTermMap` for any `(d, r, u, π)`. -/
theorem exists_leadingTermMap_cyclicSimpleWittModOne
    {k : Type*} [Field k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p))
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p) (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    {d : ℕ} (hd : 0 < d) (r : Fin d → ℕ) (hr : ∀ j : Fin d, r j < p - 1) (u : kˣ)
    {π : OFlat (p := p)} (hπ : π ^ (p ^ d - 1) = WittVector.constantCoeff (xi (p := p))) :
    Nonempty (LeadingTermMap (p := p) hperf ι ψ hfix hd r hr u π) := by
  classical
  have : Fact p.Prime := ⟨hp.out⟩
  let eW := WittMod.equivModOne p hperf
  let M := FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r hr u
  let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
  let eBasis : Fin d → M.Carrier := fun j => Pi.single j (1 : k)
  obtain ⟨u₀A, w_ξ, z_ξ, hz_ξ, hres_u₀, hfrob_ξ⟩ := acris_frob_ofAinf_xi_decomp_local (p := p)
  let u₀O : (OFlat (p := p))ˣ := u₀A.map (WittVector.constantCoeff (p := p)).toMonoidHom
  have hres_u₀O : IsLocalRing.residue (OFlat (p := p)) u₀O.val = 1 := hres_u₀
  set M_exp : ℕ := p ^ d - 1
  set N : Fin d → ℕ := fun j => cyclicWeightNat p hd r j
  have hξ_ne : WittVector.constantCoeff (xi (p := p)) ≠ 0 := (constantCoeff_xi_eq_pow_tau (p := p)).2.1
  have hξ_res : IsLocalRing.residue (OFlat (p := p)) (WittVector.constantCoeff (xi (p := p))) = 0 :=
    (constantCoeff_xi_eq_pow_tau (p := p)).2.2
  have hπ_ne : π ≠ 0 := by
    intro h0
    have hM_pos : 0 < M_exp := by
      have h1 : 2 ≤ p ^ d := le_trans hp.out.two_le (by simpa using Nat.pow_le_pow_right hp.out.pos hd)
      omega
    exact hξ_ne (by rw [← hπ, h0, zero_pow (Nat.ne_of_gt hM_pos)])
  have hπ_res : IsLocalRing.residue (OFlat (p := p)) π = 0 := by
    have h1 : (IsLocalRing.residue (OFlat (p := p)) π) ^ M_exp = 0 := by
      rw [← map_pow, hπ, hξ_res]
    exact eq_zero_of_pow_eq_zero h1
  let uk : Fin d → kˣ := fun j => if (finNext hd j).val = 0 then u else 1
  let vO : Fin d → (OFlat (p := p))ˣ := fun j => (uk j).map ι.toMonoidHom
  have hexp_u : ∀ m : ℕ, ∃ (w₁ z₁ : Acris (p := p)), z₁ ∈ Acris.pdFil (p := p) p ∧
      (Acris.ofAinf u₀A.val + (p : Acris (p := p)) * w_ξ + z_ξ) ^ m =
        Acris.ofAinf (u₀A.val ^ m) + (p : Acris (p := p)) * w₁ + z₁ := by
    intro m
    induction m with
    | zero => exact ⟨0, 0, Submodule.zero_mem _, by simp⟩
    | succ m ih =>
      obtain ⟨w₁, z₁, hz₁, hm⟩ := ih
      refine ⟨(Acris.ofAinf (u₀A.val ^ m) + (p : Acris (p := p)) * w₁ + z₁) * w_ξ +
          w₁ * (Acris.ofAinf u₀A.val + z_ξ),
        Acris.ofAinf (u₀A.val ^ m) * z_ξ + z₁ * (Acris.ofAinf u₀A.val + z_ξ),
        Submodule.add_mem _ (Ideal.mul_mem_left _ _ hz_ξ) (Ideal.mul_mem_right _ _ hz₁), ?_⟩
      have hu1 : Acris.ofAinf (u₀A.val ^ (m + 1)) = Acris.ofAinf (u₀A.val ^ m) * Acris.ofAinf u₀A.val := by
        rw [pow_succ, map_mul]
      rw [pow_succ, hm, hu1]; ring
  have hofWitt_symm : ∀ c : k,
      AcrisMod.ofWittMod (p := p) ι 1 (eW.symm c) =
        AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p (ι c))) := fun c => by
    have heq : eW.symm c = WittMod.mk p k 1 (WittVector.teichmuller p c) := by
      apply eW.injective
      rw [eW.apply_symm_apply, WittMod.equivModOne_mk, WittVector.teichmuller_coeff_zero]
    rw [heq, AcrisMod.ofWittMod_mk]
    congr 1; exact congrArg Acris.ofAinf (WittVector.map_teichmuller p ι c)
  have hdecomp_of_tcris : ∀ (t : TcrisHom M P),
      ∃ (xL : Fin d → Acris (p := p)) (hxL : ∀ j, xL j ∈ Acris.pdFil (p := p) (r j))
        (b : Fin d → Ainf (p := p)) (y : Fin d → Acris (p := p)),
        (∀ j, y j ∈ Acris.pdFil (p := p) p) ∧
        (∀ j, AcrisMod.mk 1 (xL j) = t.toLinearMap (Pi.single j (1 : k))) ∧
        (∀ j, xL j = Acris.ofAinf (xi (p := p) ^ (r j) * b j) + y j) := by
    intro t
    have hex : ∀ j : Fin d, ∃ (xj : Acris (p := p)) (hxj : xj ∈ Acris.pdFil (p := p) (r j))
        (bj : Ainf (p := p)) (yj : Acris (p := p)),
        yj ∈ Acris.pdFil (p := p) p ∧
        AcrisMod.mk 1 xj = t.toLinearMap (Pi.single j (1 : k)) ∧
        xj = Acris.ofAinf (xi (p := p) ^ (r j) * bj) + yj := by
      intro j
      have he_fil : (Pi.single j (1 : k) : Fin d → k) ∈ M.fil (r j) :=
        fun m hm => Pi.single_eq_of_ne (fun h => by subst h; omega) 1
      have hmem : t.toLinearMap (Pi.single j (1 : k)) ∈ AcrisMod.fil (p := p) 1 (r j) :=
        t.map_fil (r j) (Nat.le_of_lt (hr j)) ⟨Pi.single j (1 : k), he_fil, rfl⟩
      obtain ⟨xj, hxj, hxj_mk⟩ :=
        (Ideal.mem_map_iff_of_surjective (AcrisMod.mk (p := p) 1).toRingHom
          Ideal.Quotient.mk_surjective).mp hmem
      obtain ⟨bj, yj, hyj, hxj_eq⟩ := acris_pdFil_decomp_xi_pow_local (p := p) (hr j) hxj
      exact ⟨xj, hxj, bj, yj, hyj, hxj_mk, hxj_eq⟩
    exact ⟨fun j => (hex j).choose, fun j => (hex j).choose_spec.choose,
      fun j => (hex j).choose_spec.choose_spec.choose,
      fun j => (hex j).choose_spec.choose_spec.choose_spec.choose,
      fun j => (hex j).choose_spec.choose_spec.choose_spec.choose_spec.1,
      fun j => (hex j).choose_spec.choose_spec.choose_spec.choose_spec.2.1,
      fun j => (hex j).choose_spec.choose_spec.choose_spec.choose_spec.2.2⟩
  have hcong_of_lifts : ∀ (t : TcrisHom M P)
      (xL : Fin d → Acris (p := p)) (hxL : ∀ j, xL j ∈ Acris.pdFil (p := p) (r j))
      (b : Fin d → Ainf (p := p)) (y : Fin d → Acris (p := p))
      (_hy : ∀ j, y j ∈ Acris.pdFil (p := p) p)
      (_hmk : ∀ j, AcrisMod.mk 1 (xL j) = t.toLinearMap (Pi.single j (1 : k)))
      (_heq : ∀ j, xL j = Acris.ofAinf (xi (p := p) ^ (r j) * b j) + y j),
      ∀ j : Fin d,
        (WittVector.constantCoeff (xi (p := p))) ^ p ∣
          u₀O.val ^ (r j) * (WittVector.constantCoeff (b j)) ^ p -
            (vO j).val * (WittVector.constantCoeff (xi (p := p))) ^ (r (finNext hd j)) *
              WittVector.constantCoeff (b (finNext hd j)) := by
    intro t xL hxL b y hy hmk heq j
    have he_fil : eBasis j ∈ M.fil (r j) :=
      fun m hm => Pi.single_eq_of_ne (fun h => by subst h; omega) 1
    have hcomm := t.comm_divFrob (r j) (Nat.le_of_lt (hr j)) ⟨eBasis j, he_fil⟩
    have hdivM : M.divFrob (r j) ⟨eBasis j, he_fil⟩ =
        eW.symm (uk j).val • eBasis (finNext hd j) := by
      have h1 := FLModule.cyclicSimple_divFrob_single (p := p) k d hd r hr u j
      change (FLModule.cyclicSimple (p := p) k d hd r hr u).divFrob (r j) ⟨Pi.single j (1 : k), he_fil⟩ =
        eW (eW.symm (uk j).val) • Pi.single (finNext hd j) (1 : k)
      rw [eW.apply_symm_apply]
      simpa [uk, apply_ite Units.val] using h1
    rw [hdivM, t.toLinearMap.map_smul] at hcomm
    have hL : (P.divFrob (r j) (Nat.le_of_lt (hr j))
        ⟨t.toLinearMap (eBasis j),
          t.map_fil (r j) (Nat.le_of_lt (hr j)) ⟨eBasis j, he_fil, rfl⟩⟩ : AcrisMod (p := p) 1) =
        AcrisMod.mk 1 (Acris.divFrob (r j) (Nat.le_of_lt (hr j)) ⟨xL j, hxL j⟩) := by
      have hsub : (⟨t.toLinearMap (eBasis j),
            t.map_fil (r j) (Nat.le_of_lt (hr j)) ⟨eBasis j, he_fil, rfl⟩⟩ :
            AcrisMod.fil (p := p) 1 (r j)) =
          ⟨AcrisMod.mk 1 (xL j), Ideal.mem_map_of_mem _ (hxL j)⟩ := Subtype.ext (hmk j).symm
      exact (congrArg (AcrisMod.divFrob (p := p) 1 (r j) (Nat.le_of_lt (hr j))) hsub).trans
        (AcrisMod.divFrob_mk 1 (r j) (Nat.le_of_lt (hr j)) ⟨xL j, hxL j⟩)
    have hR : (eW.symm (uk j).val • t.toLinearMap (eBasis (finNext hd j)) : AcrisMod (p := p) 1) =
        AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p (vO j).val) * xL (finNext hd j)) := by
      let yNext : AcrisMod (p := p) 1 := t.toLinearMap (eBasis (finNext hd j))
      change AcrisMod.ofWittMod (p := p) ι 1 (eW.symm (uk j).val) * yNext = _
      have hyNext : yNext = AcrisMod.mk 1 (xL (finNext hd j)) := (hmk (finNext hd j)).symm
      rw [hofWitt_symm (uk j).val, hyNext, ← map_mul]; rfl
    have hp_dvd : (p : Acris (p := p)) ∣
        Acris.divFrob (r j) (Nat.le_of_lt (hr j)) ⟨xL j, hxL j⟩ -
          Acris.ofAinf (WittVector.teichmuller p (vO j).val) * xL (finNext hd j) := by
      have hmk_eq : AcrisMod.mk (p := p) 1
          (Acris.divFrob (r j) (Nat.le_of_lt (hr j)) ⟨xL j, hxL j⟩ -
            Acris.ofAinf (WittVector.teichmuller p (vO j).val) * xL (finNext hd j)) = 0 := by
        rw [map_sub, ← hL, ← hR, hcomm]
        exact sub_self _
      have hmem := (Ideal.Quotient.eq_zero_iff_mem).mp hmk_eq
      rwa [pow_one, Ideal.mem_span_singleton] at hmem
    have ha_pd : Acris.ofAinf (xi (p := p) ^ (r j) * b j) ∈ Acris.pdFil (p := p) (r j) := by
      rw [map_mul, map_pow]
      have hxi : (Acris.ofAinf (xi (p := p))) ^ (r j) ∈ Acris.pdFil (p := p) (r j) := by
        rw [← Acris.factorial_mul_pd (r j) (Acris.ofAinf (xi (p := p))) Acris.ofAinf_xi_mem_pdIdeal]
        exact Ideal.mul_mem_left _ _ (Acris.pd_xi_mem_pdFil (r j))
      exact Ideal.mul_mem_right _ _ hxi
    have hy_r : y j ∈ Acris.pdFil (p := p) (r j) := Acris.pdFil_antitone (by have := hr j; omega) (hy j)
    have hdiv_x : Acris.divFrob (r j) (Nat.le_of_lt (hr j)) ⟨xL j, hxL j⟩ =
        Acris.divFrob (r j) (Nat.le_of_lt (hr j)) ⟨Acris.ofAinf (xi (p := p) ^ (r j) * b j), ha_pd⟩ +
        Acris.divFrob (r j) (Nat.le_of_lt (hr j)) ⟨y j, hy_r⟩ := by
      have hsub : (⟨xL j, hxL j⟩ : Acris.pdFil (p := p) (r j)) =
          ⟨Acris.ofAinf (xi (p := p) ^ (r j) * b j), ha_pd⟩ + ⟨y j, hy_r⟩ := Subtype.ext (heq j)
      rw [hsub, map_add]
    have hdiv_a : Acris.divFrob (r j) (Nat.le_of_lt (hr j)) ⟨Acris.ofAinf (xi (p := p) ^ (r j) * b j), ha_pd⟩ =
        (Acris.ofAinf u₀A.val + (p : Acris (p := p)) * w_ξ + z_ξ) ^ (r j) * Acris.ofAinf (frobEnd (b j)) := by
      apply Acris.p_pow_regular (p := p) (r j)
      change (p : Acris (p := p)) ^ (r j) * Acris.divFrob (r j) (Nat.le_of_lt (hr j)) _ = _
      rw [Acris.p_pow_mul_divFrob]
      change Acris.frob (Acris.ofAinf (xi (p := p) ^ (r j) * b j)) = _
      rw [map_mul, map_pow, map_mul, map_pow, hfrob_ξ, mul_pow]
      have hf3 : Acris.frob (Acris.ofAinf (b j)) = Acris.ofAinf (frobEnd (b j)) := by
        rw [Acris.frob, Acris.act_ofAinf]; rfl
      rw [hf3]; ring
    obtain ⟨w₁, z₁, hz₁, hu_pow⟩ := hexp_u (r j)
    obtain ⟨wy, hwy⟩ := Acris.p_dvd_divFrob_of_mem_pdFil_p (hr j) (hy j)
    have hmem_z : z₁ * Acris.ofAinf (frobEnd (b j)) -
        Acris.ofAinf (WittVector.teichmuller p (vO j).val) * y (finNext hd j) ∈ Acris.pdFil (p := p) p :=
      Submodule.sub_mem _ (Ideal.mul_mem_right _ _ hz₁) (Ideal.mul_mem_left _ _ (hy (finNext hd j)))
    have hp_dvd_clean : (p : Acris (p := p)) ∣
        Acris.ofAinf (u₀A.val ^ (r j) * frobEnd (b j) -
          WittVector.teichmuller p (vO j).val * (xi (p := p) ^ (r (finNext hd j)) * b (finNext hd j))) +
        (z₁ * Acris.ofAinf (frobEnd (b j)) -
          Acris.ofAinf (WittVector.teichmuller p (vO j).val) * y (finNext hd j)) := by
      rcases hp_dvd with ⟨wf, hwf⟩
      refine ⟨wf - w₁ * Acris.ofAinf (frobEnd (b j)) - wy, ?_⟩
      rw [hdiv_x, hdiv_a, hu_pow, hwy, heq (finNext hd j)] at hwf
      have hmap : Acris.ofAinf (u₀A.val ^ (r j) * frobEnd (b j) -
          WittVector.teichmuller p (vO j).val * (xi (p := p) ^ (r (finNext hd j)) * b (finNext hd j))) =
          (Acris.ofAinf (u₀A.val ^ (r j)) * Acris.ofAinf (frobEnd (b j))) -
            Acris.ofAinf (WittVector.teichmuller p (vO j).val) *
              Acris.ofAinf (xi (p := p) ^ (r (finNext hd j)) * b (finNext hd j)) := by
        rw [map_sub, map_mul, map_mul]
      rw [hmap]; linear_combination hwf
    have hdvd := Acris.xi_pow_p_dvd_constantCoeff_of_mem_p_add_pdFil_p hmem_z hp_dvd_clean
    rw [map_sub, map_mul, map_mul, map_pow, map_mul, map_pow, constantCoeff_frobEnd] at hdvd
    have hteich_cc : WittVector.constantCoeff (WittVector.teichmuller p (vO j).val) = (vO j).val :=
      WittVector.teichmuller_coeff_zero p (vO j).val
    rw [hteich_cc, ← mul_assoc] at hdvd
    exact hdvd
  have hres_unique : ∀ (j : Fin d) (x₁ x₂ : Acris (p := p))
      (b₁ b₂ : Ainf (p := p)) (y₁ y₂ : Acris (p := p))
      (_hy₁ : y₁ ∈ Acris.pdFil (p := p) p) (_hy₂ : y₂ ∈ Acris.pdFil (p := p) p)
      (_hmk : AcrisMod.mk (p := p) 1 x₁ = AcrisMod.mk 1 x₂)
      (_heq₁ : x₁ = Acris.ofAinf (xi (p := p) ^ (r j) * b₁) + y₁)
      (_heq₂ : x₂ = Acris.ofAinf (xi (p := p) ^ (r j) * b₂) + y₂)
      (c₁ c₂ : OFlat (p := p))
      (_hc₁ : WittVector.constantCoeff b₁ = c₁ * π ^ N j)
      (_hc₂ : WittVector.constantCoeff b₂ = c₂ * π ^ N j),
      IsLocalRing.residue (OFlat (p := p)) c₁ = IsLocalRing.residue (OFlat (p := p)) c₂ := by
    intro j x₁ x₂ b₁ b₂ y₁ y₂ hy₁ hy₂ hmk heq₁ heq₂ c₁ c₂ hc₁ hc₂
    have hsub0 : AcrisMod.mk (p := p) 1 (x₁ - x₂) = 0 := by rw [map_sub, hmk, sub_self]
    have hp_dvd : (p : Acris (p := p)) ∣ Acris.ofAinf (xi (p := p) ^ (r j) * (b₁ - b₂)) + (y₁ - y₂) := by
      have hmem := (Ideal.Quotient.eq_zero_iff_mem).mp hsub0
      rw [pow_one, Ideal.mem_span_singleton] at hmem
      have heq_sub : x₁ - x₂ = Acris.ofAinf (xi (p := p) ^ (r j) * (b₁ - b₂)) + (y₁ - y₂) := by
        rw [heq₁, heq₂, mul_sub, map_sub]; ring
      rwa [← heq_sub]
    have hdvd := Acris.xi_pow_p_dvd_constantCoeff_of_mem_p_add_pdFil_p (Submodule.sub_mem _ hy₁ hy₂) hp_dvd
    simp only [map_mul, map_pow, map_sub, hc₁, hc₂] at hdvd
    have h1 : WittVector.constantCoeff (xi (p := p)) ∣ (c₁ - c₂) * π ^ N j := by
      rcases hdvd with ⟨q, hq⟩
      have hsplit : p = r j + 1 + (p - 1 - r j) := by have := hr j; omega
      refine ⟨(WittVector.constantCoeff (xi (p := p))) ^ (p - 1 - r j) * q, ?_⟩
      apply mul_left_cancel₀ (pow_ne_zero (r j) hξ_ne)
      calc (WittVector.constantCoeff (xi (p := p))) ^ (r j) * ((c₁ - c₂) * π ^ N j)
          = (WittVector.constantCoeff (xi (p := p))) ^ (r j) * (c₁ * π ^ N j - c₂ * π ^ N j) := by ring
        _ = (WittVector.constantCoeff (xi (p := p))) ^ p * q := hq
        _ = (WittVector.constantCoeff (xi (p := p))) ^ (r j + 1 + (p - 1 - r j)) * q := by rw [← hsplit]
        _ = (WittVector.constantCoeff (xi (p := p))) ^ (r j) *
              (WittVector.constantCoeff (xi (p := p)) *
                ((WittVector.constantCoeff (xi (p := p))) ^ (p - 1 - r j) * q)) := by
              rw [pow_add, pow_add, pow_one]; ring
    have hπ_dvd_c : π ∣ c₁ - c₂ := by
      rcases h1 with ⟨q, hq⟩
      have hNlt : N j < M_exp := cyclicWeightNat_lt (p := p) hd hr j
      have hsplit : M_exp = N j + 1 + (M_exp - 1 - N j) := by omega
      refine ⟨π ^ (M_exp - 1 - N j) * q, ?_⟩
      apply mul_right_cancel₀ (pow_ne_zero (N j) hπ_ne)
      calc (c₁ - c₂) * π ^ N j = π ^ M_exp * q := by rw [hπ, hq]
        _ = π ^ (N j + 1 + (M_exp - 1 - N j)) * q := by rw [← hsplit]
        _ = π * (π ^ (M_exp - 1 - N j) * q) * π ^ N j := by rw [pow_add, pow_add, pow_one]; ring
    rcases hπ_dvd_c with ⟨q, hq⟩
    have hres := congrArg (IsLocalRing.residue (OFlat (p := p))) hq
    rw [map_sub, map_mul, hπ_res, zero_mul] at hres
    exact sub_eq_zero.mp hres
  have hc_of_t : ∀ t : TcrisHom M P,
      ∃ (xL : Fin d → Acris (p := p)) (hxL : ∀ j, xL j ∈ Acris.pdFil (p := p) (r j))
        (b : Fin d → Ainf (p := p)) (y : Fin d → Acris (p := p)) (c : Fin d → OFlat (p := p)),
        (∀ j, y j ∈ Acris.pdFil (p := p) p) ∧
        (∀ j, AcrisMod.mk 1 (xL j) = t.toLinearMap (Pi.single j (1 : k))) ∧
        (∀ j, xL j = Acris.ofAinf (xi (p := p) ^ (r j) * b j) + y j) ∧
        (∀ j, WittVector.constantCoeff (b j) = c j * π ^ N j) ∧
        (∀ j, WittVector.constantCoeff (xi (p := p)) ∣
          u₀O.val ^ (r j) * (c j) ^ p - (vO j).val * c (finNext hd j)) ∧
        (IsLocalRing.residue (OFlat (p := p)) (c ⟨0, hd⟩) = 0 →
          ∀ j, WittVector.constantCoeff (xi (p := p)) ∣ WittVector.constantCoeff (b j)) := by
    intro t
    obtain ⟨xL, hxL, b, y, hy, hmk, heq⟩ := hdecomp_of_tcris t
    have hcong := hcong_of_lifts t xL hxL b y hy hmk heq
    obtain ⟨c, hc_eq, hc_cong, hc_zero⟩ :=
      oflat_cyclic_congruence_divisibility_local (p := p) hd hr hπ hres_u₀O vO
        (fun j => WittVector.constantCoeff (b j)) hcong
    exact ⟨xL, hxL, b, y, c, hy, hmk, heq, hc_eq, hc_cong, hc_zero⟩
  let Φfun : TcrisHom M P → IsLocalRing.ResidueField (OFlat (p := p)) := fun t =>
    IsLocalRing.residue (OFlat (p := p))
      ((hc_of_t t).choose_spec.choose_spec.choose_spec.choose_spec.choose ⟨0, hd⟩)
  have hΦ_eq_of_lift : ∀ (t : TcrisHom M P) (x₀ : Acris (p := p)) (b₀ : Ainf (p := p))
      (y₀ : Acris (p := p)), y₀ ∈ Acris.pdFil (p := p) p →
      AcrisMod.mk (p := p) 1 x₀ = t.toLinearMap (Pi.single ⟨0, hd⟩ (1 : k)) →
      x₀ = Acris.ofAinf (xi (p := p) ^ (r ⟨0, hd⟩) * b₀) + y₀ →
      ∀ c₀ : OFlat (p := p), WittVector.constantCoeff b₀ = c₀ * π ^ N ⟨0, hd⟩ →
      Φfun t = IsLocalRing.residue (OFlat (p := p)) c₀ := by
    intro t x₀ b₀ y₀ hy₀ hmk heq c₀ hc₀
    let spec := (hc_of_t t).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
    exact hres_unique ⟨0, hd⟩ _ x₀ _ b₀ _ y₀ (spec.1 ⟨0, hd⟩) hy₀
      ((spec.2.1 ⟨0, hd⟩).trans hmk.symm) (spec.2.2.1 ⟨0, hd⟩) heq _ c₀ (spec.2.2.2.1 ⟨0, hd⟩) hc₀
  have hΦ_add : ∀ t₁ t₂ : TcrisHom M P, Φfun (t₁ + t₂) = Φfun t₁ + Φfun t₂ := by
    intro t₁ t₂
    obtain ⟨x₁, _, b₁, y₁, c₁, hy₁, hmk₁, heq₁, hc₁, _, _⟩ := hc_of_t t₁
    obtain ⟨x₂, _, b₂, y₂, c₂, hy₂, hmk₂, heq₂, hc₂, _, _⟩ := hc_of_t t₂
    rw [hΦ_eq_of_lift (t₁ + t₂) (x₁ ⟨0, hd⟩ + x₂ ⟨0, hd⟩) (b₁ ⟨0, hd⟩ + b₂ ⟨0, hd⟩)
        (y₁ ⟨0, hd⟩ + y₂ ⟨0, hd⟩) (Submodule.add_mem _ (hy₁ _) (hy₂ _))
        (by rw [map_add, hmk₁, hmk₂]; rfl) (by rw [heq₁, heq₂, mul_add, map_add]; ring)
        (c₁ ⟨0, hd⟩ + c₂ ⟨0, hd⟩) (by rw [map_add, hc₁, hc₂, add_mul]),
      hΦ_eq_of_lift t₁ _ _ _ (hy₁ _) (hmk₁ _) (heq₁ _) _ (hc₁ _),
      hΦ_eq_of_lift t₂ _ _ _ (hy₂ _) (hmk₂ _) (heq₂ _) _ (hc₂ _), map_add]
  have hΦ_zero : Φfun 0 = 0 := by
    have h := hΦ_add 0 0; rw [zero_add] at h
    exact (add_left_cancel (h.symm.trans (add_zero _).symm)).symm.symm
  let Φ : TcrisHom M P →+ IsLocalRing.ResidueField (OFlat (p := p)) :=
    { toFun := Φfun, map_zero' := hΦ_zero, map_add' := hΦ_add }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro t ht0
    obtain ⟨xL, hxL, b, y, c, hy, hmk, heq, hc, _, hzero⟩ := hc_of_t t
    have hc0 : IsLocalRing.residue (OFlat (p := p)) (c ⟨0, hd⟩) = 0 := by
      rw [← hΦ_eq_of_lift t (xL ⟨0, hd⟩) (b ⟨0, hd⟩) (y ⟨0, hd⟩) (hy _) (hmk _) (heq _) (c _) (hc _)]
      exact ht0
    have hξ_dvd_b := hzero hc0
    have hte_zero : ∀ j : Fin d, t.toLinearMap (Pi.single j (1 : k)) = 0 := by
      intro j
      let j₀ := finPrev hd j
      have he_fil : eBasis j₀ ∈ M.fil (r j₀) :=
        fun m hm => Pi.single_eq_of_ne (fun h => by subst h; omega) 1
      have hcomm := t.comm_divFrob (r j₀) (Nat.le_of_lt (hr j₀)) ⟨eBasis j₀, he_fil⟩
      have hdivM : M.divFrob (r j₀) ⟨eBasis j₀, he_fil⟩ = eW.symm (uk j₀).val • eBasis j := by
        have h1 := FLModule.cyclicSimple_divFrob_single (p := p) k d hd r hr u j₀
        change (FLModule.cyclicSimple (p := p) k d hd r hr u).divFrob (r j₀) ⟨Pi.single j₀ (1 : k), he_fil⟩ =
          eW (eW.symm (uk j₀).val) • Pi.single j (1 : k)
        rw [eW.apply_symm_apply]
        simpa [j₀, finNext_finPrev, uk, apply_ite Units.val] using h1
      rw [hdivM, t.toLinearMap.map_smul] at hcomm
      have hdiv0 : (P.divFrob (r j₀) (Nat.le_of_lt (hr j₀))
          ⟨t.toLinearMap (eBasis j₀),
            t.map_fil (r j₀) (Nat.le_of_lt (hr j₀)) ⟨eBasis j₀, he_fil, rfl⟩⟩ : AcrisMod (p := p) 1) = 0 := by
        have hsub : (⟨t.toLinearMap (eBasis j₀),
              t.map_fil (r j₀) (Nat.le_of_lt (hr j₀)) ⟨eBasis j₀, he_fil, rfl⟩⟩ :
              AcrisMod.fil (p := p) 1 (r j₀)) =
            ⟨AcrisMod.mk 1 (xL j₀), Ideal.mem_map_of_mem _ (hxL j₀)⟩ := Subtype.ext (hmk j₀).symm
        exact (congrArg (AcrisMod.divFrob (p := p) 1 (r j₀) (Nat.le_of_lt (hr j₀))) hsub).trans
          (acrisMod_divFrob_eq_zero_of_xi_dvd_b_local (hr j₀) (hxL j₀) (hy j₀) (heq j₀) (hξ_dvd_b j₀))
      rw [hdiv0] at hcomm
      have hunit : eW.symm (uk j₀)⁻¹.val * eW.symm (uk j₀).val = 1 := by
        rw [← map_mul, Units.inv_mul, map_one]
      calc t.toLinearMap (Pi.single j (1 : k))
          = (1 : @WittMod p ⟨hp.out⟩ k _ 1) • t.toLinearMap (Pi.single j (1 : k)) := (one_smul _ _).symm
        _ = (eW.symm (uk j₀)⁻¹.val * eW.symm (uk j₀).val) • t.toLinearMap (Pi.single j (1 : k)) := by rw [hunit]
        _ = eW.symm (uk j₀)⁻¹.val • (eW.symm (uk j₀).val • t.toLinearMap (Pi.single j (1 : k))) := mul_smul _ _ _
        _ = 0 := by rw [hcomm, smul_zero]
    ext v
    let vf : Fin d → k := v
    have hv : v = ∑ j : Fin d, eW.symm (vf j) • eBasis j := by
      have hv_fun : ∀ m : Fin d, vf m = ((∑ j : Fin d, eW.symm (vf j) • eBasis j : M.Carrier) : Fin d → k) m := by
        intro m
        have hsum_apply : ∀ s : Finset (Fin d),
            ((∑ j ∈ s, eW.symm (vf j) • eBasis j : M.Carrier) : Fin d → k) m =
            ∑ j ∈ s, vf j * (if m = j then 1 else 0) := by
          intro s
          induction s using Finset.cons_induction with
          | empty => rfl
          | cons a s ha ih =>
            rw [Finset.sum_cons, Finset.sum_cons]
            change ((eW.symm (vf a) • eBasis a : M.Carrier) : Fin d → k) m +
              ((∑ j ∈ s, eW.symm (vf j) • eBasis j : M.Carrier) : Fin d → k) m = _
            rw [ih]; congr 1
            change eW (eW.symm (vf a)) * (Pi.single a (1 : k) : Fin d → k) m = _
            rw [eW.apply_symm_apply, Pi.single_apply]
        rw [hsum_apply]
        simp only [mul_ite, mul_one, mul_zero]
        exact (by simp : vf m = if m ∈ Finset.univ then vf m else 0).trans
          (Finset.sum_ite_eq Finset.univ m vf).symm
      exact funext hv_fun
    rw [hv, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [t.toLinearMap.map_smul, show eBasis j = Pi.single j (1 : k) from rfl, hte_zero j, smul_zero]
  have hΦ_pow : ∀ t : TcrisHom M P,
      (Φ t) ^ (p ^ d) = IsLocalRing.residue (OFlat (p := p)) (ι u.val) * Φ t := by
    intro t
    obtain ⟨xL, _, b, y, c, hy, hmk, heq, hc, hc_cong, _⟩ := hc_of_t t
    have hΦ0 := hΦ_eq_of_lift t (xL ⟨0, hd⟩) (b ⟨0, hd⟩) (y ⟨0, hd⟩) (hy _) (hmk _) (heq _) (c _) (hc _)
    have hstep : ∀ j : Fin d,
        (IsLocalRing.residue (OFlat (p := p)) (c j)) ^ p =
          IsLocalRing.residue (OFlat (p := p)) (vO j).val *
            IsLocalRing.residue (OFlat (p := p)) (c (finNext hd j)) := fun j => by
      rcases hc_cong j with ⟨q, hq⟩
      have h := congrArg (IsLocalRing.residue (OFlat (p := p))) hq
      simp only [map_sub, map_mul, map_pow, hres_u₀O, one_pow, one_mul, hξ_res, zero_mul] at h
      exact sub_eq_zero.mp h
    have hiter : ∀ m : ℕ, (hm : m < d) →
        (IsLocalRing.residue (OFlat (p := p)) (c ⟨0, hd⟩)) ^ (p ^ m) =
          IsLocalRing.residue (OFlat (p := p)) (c ⟨m, hm⟩) := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have hm' : m < d := by omega
        rw [pow_succ, pow_mul, ih hm', hstep ⟨m, hm'⟩]
        have hnext : finNext hd ⟨m, hm'⟩ = ⟨m + 1, hm⟩ := by
          apply Fin.ext; simp [finNext, Nat.mod_eq_of_lt hm]
        have hne0 : (finNext hd ⟨m, hm'⟩).val ≠ 0 := by rw [hnext]; exact Nat.succ_ne_zero m
        have hv1 : (vO ⟨m, hm'⟩).val = 1 := by change ι (uk ⟨m, hm'⟩).val = 1; simp [uk, hne0]
        rw [hnext, hv1, map_one, one_mul]
    have hlast : d - 1 < d := by omega
    have hlast_next : finNext hd ⟨d - 1, hlast⟩ = ⟨0, hd⟩ := by
      apply Fin.ext; simp [finNext, Nat.sub_add_cancel hd]
    have hv_last : (vO ⟨d - 1, hlast⟩).val = ι u.val := by
      change ι (uk ⟨d - 1, hlast⟩).val = ι u.val; simp [uk, hlast_next]
    change (Φfun t) ^ (p ^ d) = IsLocalRing.residue (OFlat (p := p)) (ι u.val) * Φfun t
    rw [hΦ0]
    calc (IsLocalRing.residue (OFlat (p := p)) (c ⟨0, hd⟩)) ^ (p ^ d)
        = ((IsLocalRing.residue (OFlat (p := p)) (c ⟨0, hd⟩)) ^ (p ^ (d - 1))) ^ p := by
            rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hd]
      _ = (IsLocalRing.residue (OFlat (p := p)) (c ⟨d - 1, hlast⟩)) ^ p := by rw [hiter (d - 1) hlast]
      _ = IsLocalRing.residue (OFlat (p := p)) (vO ⟨d - 1, hlast⟩).val *
            IsLocalRing.residue (OFlat (p := p)) (c (finNext hd ⟨d - 1, hlast⟩)) := hstep ⟨d - 1, hlast⟩
      _ = IsLocalRing.residue (OFlat (p := p)) (ι u.val) *
            IsLocalRing.residue (OFlat (p := p)) (c ⟨0, hd⟩) := by rw [hlast_next, hv_last]
  exact
    ⟨{ toAddHom := Φ
       injective := hΦ_inj
       pow_pd := hΦ_pow
       eq_of_lift := hΦ_eq_of_lift
       exists_lift := fun t => by
         obtain ⟨xL, _, b, y, c, hy, hmk, heq, hc, _, _⟩ := hc_of_t t
         exact ⟨xL ⟨0, hd⟩, b ⟨0, hd⟩, y ⟨0, hd⟩, c ⟨0, hd⟩, hy _, hmk _, heq _, hc _⟩ }⟩

/-- `I_p`-equivariance of `LeadingTermMap`. -/
lemma LeadingTermMap.galAction_inertia
    {k : Type*} [Field k] [CharP k p] {hperf : Function.Surjective (frobenius k p)}
    {ι : k →+* OFlat (p := p)}
    {Γ : Type*} [Group Γ] {ψ : Γ →* Gp p} {hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x}
    {d : ℕ} {hd : 0 < d} {r : Fin d → ℕ} {hr : ∀ j : Fin d, r j < p - 1} {u : kˣ}
    {π : OFlat (p := p)}
    (Φ : LeadingTermMap (p := p) hperf ι ψ hfix hd r hr u π)
    (γ : Γ) (hγ : ψ γ ∈ inertiaGroup (Gp p) (intQpBar p))
    (r_g : (OFlat (p := p))ˣ) (hrg : ψ γ • π = r_g.val * π)
    (t : TcrisHom (FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r hr u)
      (AcrisModUnramTarget (p := p) ι 1 ψ hfix)) :
    Φ.toAddHom (TcrisHom.galAction _ _ γ t) =
      (IsLocalRing.residue (OFlat (p := p)) r_g.val) ^ (cyclicWeightNat p hd r ⟨0, hd⟩) *
        Φ.toAddHom t := by
  have : Fact p.Prime := ⟨hp.out⟩
  obtain ⟨x₀, b₀, y₀, c₀, hy₀, hmk₀, heq₀, hc₀⟩ := Φ.exists_lift t
  obtain ⟨uξA, huξA_smul, huξA_res⟩ := exists_unit_ainf_smul_xi (p := p) (ψ γ)
  have hΦt := Φ.eq_of_lift t x₀ b₀ y₀ hy₀ hmk₀ heq₀ c₀ hc₀
  let x' := Acris.galAct (ψ γ) x₀
  let b' : Ainf (p := p) := uξA.val ^ (r ⟨0, hd⟩) * (ψ γ • b₀)
  let y' := Acris.galAct (ψ γ) y₀
  have hy' : y' ∈ Acris.pdFil (p := p) p := Acris.galAct_mem_pdFil (ψ γ) p hy₀
  have hmk' : AcrisMod.mk (p := p) 1 x' =
      (TcrisHom.galAction _ _ γ t).toLinearMap (Pi.single ⟨0, hd⟩ (1 : k)) := by
    change AcrisMod.mk 1 (Acris.galAct (ψ γ) x₀) =
      AcrisMod.galAct 1 (ψ γ) (t.toLinearMap (Pi.single ⟨0, hd⟩ (1 : k)))
    rw [← hmk₀, AcrisMod.galAct_mk]
  have heq' : x' = Acris.ofAinf (xi (p := p) ^ (r ⟨0, hd⟩) * b') + y' := by
    change Acris.galAct (ψ γ) x₀ = _
    rw [heq₀, map_add, Acris.galAct, Acris.act_ofAinf]
    congr 1; apply congrArg Acris.ofAinf
    change ψ γ • (xi (p := p) ^ (r ⟨0, hd⟩) * b₀) = _
    rw [smul_mul', smul_pow', huξA_smul, mul_pow]
    dsimp only [b']; ring
  let c' : OFlat (p := p) :=
    (WittVector.constantCoeff uξA.val) ^ (r ⟨0, hd⟩) * (ψ γ • c₀) *
      r_g.val ^ (cyclicWeightNat p hd r ⟨0, hd⟩)
  have hc' : WittVector.constantCoeff b' = c' * π ^ (cyclicWeightNat p hd r ⟨0, hd⟩) := by
    have hsmul_cc : WittVector.constantCoeff (ψ γ • b₀) = ψ γ • WittVector.constantCoeff b₀ := rfl
    simp only [b', c', map_mul, map_pow, hsmul_cc, hc₀, smul_mul', smul_pow', hrg, mul_pow]
    ring
  rw [Φ.eq_of_lift _ x' b' y' hy' hmk' heq' c' hc', hΦt]
  simp only [c', map_mul, map_pow, huξA_res hγ, one_pow, one_mul,
    residue_smul_of_mem_inertia hγ c₀]
  ring

/-- General `frobG ^ f`-equivariance of `LeadingTermMap`: the nonzero prefactor depends only on
`(frobG, f, d, r, π)` and is independent of `u`. -/
lemma LeadingTermMap.galAction_isFrob_pow
    {k : Type*} [Field k] [CharP k p] {hperf : Function.Surjective (frobenius k p)}
    {ι : k →+* OFlat (p := p)}
    {Γ : Type*} [Group Γ] {ψ : Γ →* Gp p} {hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x}
    {d : ℕ} {hd : 0 < d} {r : Fin d → ℕ} {hr : ∀ j : Fin d, r j < p - 1} {u : kˣ}
    {π : OFlat (p := p)}
    (Φ : LeadingTermMap (p := p) hperf ι ψ hfix hd r hr u π)
    {frobG : Gp p} (hfrobG : IsFrob (intQpBar p) p frobG) (f : ℕ)
    (γ : Γ) (hγ : ψ γ = frobG ^ f)
    (uξA : (Ainf (p := p))ˣ) (huξA : ψ γ • xi (p := p) = uξA.val * xi (p := p))
    (r_g : (OFlat (p := p))ˣ) (hrg : ψ γ • π = r_g.val * π)
    (t : TcrisHom (FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r hr u)
      (AcrisModUnramTarget (p := p) ι 1 ψ hfix)) :
    Φ.toAddHom (TcrisHom.galAction _ _ γ t) =
      (IsLocalRing.residue (OFlat (p := p)) (WittVector.constantCoeff uξA.val)) ^ (r ⟨0, hd⟩) *
        (IsLocalRing.residue (OFlat (p := p)) r_g.val) ^ (cyclicWeightNat p hd r ⟨0, hd⟩) *
        (Φ.toAddHom t) ^ (p ^ f) := by
  have : Fact p.Prime := ⟨hp.out⟩
  obtain ⟨x₀, b₀, y₀, c₀, hy₀, hmk₀, heq₀, hc₀⟩ := Φ.exists_lift t
  have hΦt := Φ.eq_of_lift t x₀ b₀ y₀ hy₀ hmk₀ heq₀ c₀ hc₀
  let x' := Acris.galAct (ψ γ) x₀
  let b' : Ainf (p := p) := uξA.val ^ (r ⟨0, hd⟩) * (ψ γ • b₀)
  let y' := Acris.galAct (ψ γ) y₀
  have hy' : y' ∈ Acris.pdFil (p := p) p := Acris.galAct_mem_pdFil (ψ γ) p hy₀
  have hmk' : AcrisMod.mk (p := p) 1 x' =
      (TcrisHom.galAction _ _ γ t).toLinearMap (Pi.single ⟨0, hd⟩ (1 : k)) := by
    change AcrisMod.mk 1 (Acris.galAct (ψ γ) x₀) =
      AcrisMod.galAct 1 (ψ γ) (t.toLinearMap (Pi.single ⟨0, hd⟩ (1 : k)))
    rw [← hmk₀, AcrisMod.galAct_mk]
  have heq' : x' = Acris.ofAinf (xi (p := p) ^ (r ⟨0, hd⟩) * b') + y' := by
    change Acris.galAct (ψ γ) x₀ = _
    rw [heq₀, map_add, Acris.galAct, Acris.act_ofAinf]
    congr 1; apply congrArg Acris.ofAinf
    change ψ γ • (xi (p := p) ^ (r ⟨0, hd⟩) * b₀) = _
    rw [smul_mul', smul_pow', huξA, mul_pow]
    dsimp only [b']; ring
  let c' : OFlat (p := p) :=
    (WittVector.constantCoeff uξA.val) ^ (r ⟨0, hd⟩) * (ψ γ • c₀) *
      r_g.val ^ (cyclicWeightNat p hd r ⟨0, hd⟩)
  have hc' : WittVector.constantCoeff b' = c' * π ^ (cyclicWeightNat p hd r ⟨0, hd⟩) := by
    have hsmul_cc : WittVector.constantCoeff (ψ γ • b₀) = ψ γ • WittVector.constantCoeff b₀ := rfl
    simp only [b', c', map_mul, map_pow, hsmul_cc, hc₀, smul_mul', smul_pow', hrg, mul_pow]
    ring
  rw [Φ.eq_of_lift _ x' b' y' hy' hmk' heq' c' hc', hΦt]
  simp only [c', map_mul, map_pow, hγ, residue_smul_of_isFrob_pow_oflat hfrobG f c₀]
  ring

/-- Scaling compatibility of `LeadingTermMap`: `Φ₁ (TcrisHom.map P (scaleHom a) t) = residue (ι a) * Φ₂ t`. -/
lemma LeadingTermMap.map_scaleHom
    {k : Type*} [Field k] [CharP k p] {hperf : Function.Surjective (frobenius k p)}
    {ι : k →+* OFlat (p := p)}
    {Γ : Type*} [Group Γ] {ψ : Γ →* Gp p} {hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x}
    {d : ℕ} {hd : 0 < d} {r : Fin d → ℕ} {hr : ∀ j : Fin d, r j < p - 1}
    {u₁ u₂ : kˣ} {π : OFlat (p := p)}
    (Φ₁ : LeadingTermMap (p := p) hperf ι ψ hfix hd r hr u₁ π)
    (Φ₂ : LeadingTermMap (p := p) hperf ι ψ hfix hd r hr u₂ π)
    (a : k) (ha : u₂.val * a ^ (p ^ d) = u₁.val * a)
    (t : TcrisHom (FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r hr u₂)
      (AcrisModUnramTarget (p := p) ι 1 ψ hfix)) :
    Φ₁.toAddHom (TcrisHom.map _ (FLModule.cyclicSimpleWittModOne_scaleHom (p := p) k hperf hd r hr u₁ u₂ a ha) t) =
      IsLocalRing.residue (OFlat (p := p)) (ι a) * Φ₂.toAddHom t := by
  have : Fact p.Prime := ⟨hp.out⟩
  let eW := WittMod.equivModOne p hperf
  obtain ⟨x₀, b₀, y₀, c₀, hy₀, hmk₀, heq₀, hc₀⟩ := Φ₂.exists_lift t
  have hΦ₂t := Φ₂.eq_of_lift t x₀ b₀ y₀ hy₀ hmk₀ heq₀ c₀ hc₀
  let tA : Ainf (p := p) := WittVector.teichmuller p (ι a)
  let x' : Acris (p := p) := Acris.ofAinf tA * x₀
  let b' : Ainf (p := p) := tA * b₀
  let y' : Acris (p := p) := Acris.ofAinf tA * y₀
  have hy' : y' ∈ Acris.pdFil (p := p) p := Ideal.mul_mem_left _ _ hy₀
  have hofW : AcrisMod.ofWittMod (p := p) ι 1 (eW.symm a) = AcrisMod.mk 1 (Acris.ofAinf tA) := by
    have heq : eW.symm a = WittMod.mk p k 1 (WittVector.teichmuller p a) := by
      apply eW.injective
      rw [eW.apply_symm_apply, WittMod.equivModOne_mk, WittVector.teichmuller_coeff_zero]
    rw [heq, AcrisMod.ofWittMod_mk]
    congr 1; exact congrArg Acris.ofAinf (WittVector.map_teichmuller p ι a)
  have hmk' : AcrisMod.mk (p := p) 1 x' =
      (TcrisHom.map _ (FLModule.cyclicSimpleWittModOne_scaleHom (p := p) k hperf hd r hr u₁ u₂ a ha) t).toLinearMap
        (Pi.single ⟨0, hd⟩ (1 : k)) := by
    let M₂ := FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r hr u₂
    let e0 : M₂.Carrier := Pi.single ⟨0, hd⟩ (1 : k)
    have hscale : (FLModule.cyclicSimpleWittModOne_scaleHom (p := p) k hperf hd r hr u₁ u₂ a ha).toLinearMap
        (Pi.single ⟨0, hd⟩ (1 : k)) = eW.symm a • e0 := by
      funext j
      change a ^ (p ^ j.val) * (Pi.single ⟨0, hd⟩ (1 : k) : Fin d → k) j =
        eW (eW.symm a) * (Pi.single ⟨0, hd⟩ (1 : k) : Fin d → k) j
      rw [eW.apply_symm_apply]
      by_cases hj : j = ⟨0, hd⟩
      · subst hj; simp
      · simp [Pi.single_eq_of_ne hj]
    change AcrisMod.mk 1 (Acris.ofAinf tA * x₀) = t.toLinearMap _
    rw [hscale, t.toLinearMap.map_smul]
    let y0 : AcrisMod (p := p) 1 := t.toLinearMap (Pi.single ⟨0, hd⟩ (1 : k))
    change AcrisMod.mk 1 (Acris.ofAinf tA * x₀) = AcrisMod.ofWittMod (p := p) ι 1 (eW.symm a) * y0
    have hy0 : y0 = AcrisMod.mk 1 x₀ := hmk₀.symm
    rw [hofW, hy0, ← map_mul]
  have heq' : x' = Acris.ofAinf (xi (p := p) ^ (r ⟨0, hd⟩) * b') + y' := by
    dsimp only [x', b', y']
    rw [heq₀, mul_add, ← map_mul]
    congr 1; apply congrArg Acris.ofAinf; ring
  let c' : OFlat (p := p) := ι a * c₀
  have hc' : WittVector.constantCoeff b' = c' * π ^ (cyclicWeightNat p hd r ⟨0, hd⟩) := by
    dsimp only [b', c', tA]
    rw [map_mul, WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero, hc₀, mul_assoc]
  rw [Φ₁.eq_of_lift _ x' b' y' hy' hmk' heq' c' hc', hΦ₂t, map_mul]

/-- The finite subfield `K_d = {x ∈ ResidueField OFlat | x ^ (p ^ d) = x}` of order `p ^ d`. -/
def resSubfield (p : ℕ) [hp : ThePrime p] (d : ℕ) :
    Subfield (IsLocalRing.ResidueField (OFlat (p := p))) where
  carrier := { x | x ^ (p ^ d) = x }
  mul_mem' := fun {a b} ha hb => by change (a * b) ^ (p ^ d) = a * b; rw [mul_pow, ha, hb]
  one_mem' := one_pow (p ^ d)
  add_mem' := fun {a b} ha hb => by
    have : Fact p.Prime := ⟨hp.out⟩
    change (a + b) ^ (p ^ d) = a + b
    rw [add_pow_char_pow, ha, hb]
  zero_mem' := zero_pow (pow_ne_zero d hp.out.ne_zero)
  neg_mem' := fun {a} ha => by
    have : Fact p.Prime := ⟨hp.out⟩
    change (-a) ^ (p ^ d) = -a
    have h : (a + (-a)) ^ (p ^ d) = 0 := by rw [add_neg_cancel, zero_pow (pow_ne_zero d hp.out.ne_zero)]
    rw [add_pow_char_pow, ha] at h
    exact eq_neg_of_add_eq_zero_right h
  inv_mem' := fun {a} ha => by change (a⁻¹) ^ (p ^ d) = a⁻¹; rw [inv_pow, ha]

/-- `resSubfield p d` is finite of cardinality `p ^ d` (for `0 < d`). -/
lemma resSubfield_card {d : ℕ} (hd : 0 < d) :
    ∃ (_ : Fintype (resSubfield p d)), Nat.card (resSubfield p d) = p ^ d := by
  classical
  have : Fact p.Prime := ⟨hp.out⟩
  have hM_pos : 0 < p ^ d - 1 := by
    have h1 : 2 ≤ p ^ d := le_trans hp.out.two_le (by simpa using Nat.pow_le_pow_right hp.out.pos hd)
    omega
  have : NeZero d := ⟨Nat.ne_of_gt hd⟩
  -- `resSubfield p d` injects into the roots of `X^(p^d) - X`, so `card ≤ p^d`.
  let f : Polynomial (IsLocalRing.ResidueField (OFlat (p := p))) :=
    Polynomial.X ^ (p ^ d) - Polynomial.X
  have hf_ne : f ≠ 0 := by
    intro h0
    have h1 : (Polynomial.X ^ (p ^ d) : Polynomial (IsLocalRing.ResidueField (OFlat (p := p)))).natDegree =
        (Polynomial.X : Polynomial (IsLocalRing.ResidueField (OFlat (p := p)))).natDegree := by
      rw [sub_eq_zero.mp h0]
    simp only [Polynomial.natDegree_X_pow, Polynomial.natDegree_X] at h1
    have h2 : 2 ≤ p ^ d := le_trans hp.out.two_le (by simpa using Nat.pow_le_pow_right hp.out.pos hd)
    omega
  let R : Finset (IsLocalRing.ResidueField (OFlat (p := p))) := f.roots.toFinset
  have hmem_R : ∀ x : resSubfield p d, x.1 ∈ R := fun x => by
    simp only [R, f, Multiset.mem_toFinset, Polynomial.mem_roots hf_ne, Polynomial.IsRoot.def,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
    exact x.2
  have hfin : Finite (resSubfield p d) :=
    Finite.of_injective (fun x : resSubfield p d => (⟨x.1, hmem_R x⟩ : R))
      (fun a b h => Subtype.ext (congrArg (fun z : R => z.1) h))
  let _ : Fintype (resSubfield p d) := Fintype.ofFinite (resSubfield p d)
  refine ⟨inferInstance, ?_⟩
  rw [Nat.card_eq_fintype_card]
  have hle : Fintype.card (resSubfield p d) ≤ p ^ d := by
    calc Fintype.card (resSubfield p d)
        ≤ Fintype.card R := Fintype.card_le_of_injective (fun x : resSubfield p d => (⟨x.1, hmem_R x⟩ : R))
            (fun a b h => Subtype.ext (congrArg (fun z : R => z.1) h))
      _ = R.card := Fintype.card_coe R
      _ ≤ f.roots.card := Multiset.toFinset_card_le _
      _ ≤ f.natDegree := Polynomial.card_roots' f
      _ ≤ p ^ d := by
          refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
          simp only [Polynomial.natDegree_X_pow, Polynomial.natDegree_X, max_le_iff, le_refl, true_and]
          exact Nat.one_le_pow d p hp.out.pos
  -- Lower bound: `X^(p^d - 1) - 1` has `p^d - 1` distinct roots in `ResidueField OFlat`
  -- (`CFlat` is `IsAlgClosed` and `OFlat` is integrally closed, so every root of `X^(p^d) - X` in `CFlat`
  -- lies in `OFlat` and reduces injectively to `ResidueField OFlat`).
  have hge : p ^ d ≤ Fintype.card (resSubfield p d) := by
    have hcharC : CharP (CFlat (p := p)) p :=
      charP_of_injective_algebraMap (IsFractionRing.injective (OFlat (p := p)) (CFlat (p := p))) p
    let gC : Polynomial (CFlat (p := p)) := Polynomial.X ^ (p ^ d) - Polynomial.X
    have hpd_gt : 1 < p ^ d := one_lt_pow₀ hp.out.one_lt (by omega)
    have hdeg_gC : gC.natDegree = p ^ d := by
      have hlt : (Polynomial.X : Polynomial (CFlat (p := p))).natDegree <
          (Polynomial.X ^ (p ^ d) : Polynomial (CFlat (p := p))).natDegree := by
        rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; exact hpd_gt
      exact (Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt).trans (Polynomial.natDegree_X_pow _)
    have hsep_gC : gC.Separable := by
      rw [Polynomial.Separable]
      have hderiv : Polynomial.derivative gC = -1 := by
        simp only [gC, map_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X]
        have hcast : ((p ^ d : ℕ) : CFlat (p := p)) = 0 := by
          rw [Nat.cast_pow, CharP.cast_eq_zero (CFlat (p := p)) p, zero_pow (by omega)]
        rw [hcast, map_zero, zero_mul, zero_sub]
      rw [hderiv]; exact isCoprime_one_right.neg_right
    have hcard_roots : gC.roots.toFinset.card = p ^ d := by
      rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep_gC),
        (Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits gC)).symm, hdeg_gC]
    -- Every root `x ∈ gC.roots.toFinset` is integral over `OFlat`, hence lies in `OFlat`.
    have hmem_O : ∀ x ∈ gC.roots.toFinset, ∃ y : OFlat (p := p),
        algebraMap (OFlat (p := p)) (CFlat (p := p)) y = x ∧ y ^ (p ^ d) = y := by
      intro x hx
      have hroot : x ^ (p ^ d) = x := by
        have h1 := (Polynomial.mem_roots (Polynomial.Separable.ne_zero hsep_gC)).mp (Multiset.mem_toFinset.mp hx)
        simpa [gC, Polynomial.IsRoot.def, sub_eq_zero] using h1
      have hint : IsIntegral (OFlat (p := p)) x := by
        refine ⟨Polynomial.X ^ (p ^ d) - Polynomial.X, ?_, ?_⟩
        · exact (Polynomial.monic_X_pow (p ^ d)).sub_of_left
            (by rw [Polynomial.degree_X, Polynomial.degree_X_pow]; exact_mod_cast hpd_gt)
        · simp [hroot]
      obtain ⟨y, hy⟩ := OFlat.isAbsIntegrallyClosed.mem_range_of_isIntegralElem hint
      refine ⟨y, hy, IsFractionRing.injective (OFlat (p := p)) (CFlat (p := p)) ?_⟩
      rw [map_pow, hy, hroot]
    -- Reduction `y ↦ residue y` is injective on `{y : OFlat | y^(p^d) = y}`.
    let toKd : gC.roots.toFinset → resSubfield p d := fun x =>
      ⟨IsLocalRing.residue (OFlat (p := p)) (hmem_O x.1 x.2).choose, by
        change (IsLocalRing.residue (OFlat (p := p)) (hmem_O x.1 x.2).choose) ^ (p ^ d) = _
        rw [← map_pow, (hmem_O x.1 x.2).choose_spec.2]⟩
    have htoKd_inj : Function.Injective toKd := by
      intro x₁ x₂ heq
      set y₁ := (hmem_O x₁.1 x₁.2).choose
      set y₂ := (hmem_O x₂.1 x₂.2).choose
      have hy₁ : y₁ ^ (p ^ d) = y₁ := (hmem_O x₁.1 x₁.2).choose_spec.2
      have hy₂ : y₂ ^ (p ^ d) = y₂ := (hmem_O x₂.1 x₂.2).choose_spec.2
      have hres0 : IsLocalRing.residue (OFlat (p := p)) (y₁ - y₂) = 0 := by
        rw [map_sub]; exact sub_eq_zero.mpr (congrArg Subtype.val heq)
      have hpow_diff : (y₁ - y₂) ^ (p ^ d) = y₁ - y₂ := by
        rw [sub_pow_char_pow, hy₁, hy₂]
      have hdiff0 : y₁ - y₂ = 0 :=
        oflat_eq_zero_of_pow_eq_self_of_residue_eq_zero (by omega : 2 ≤ p ^ d) hpow_diff hres0
      have hy_eq : y₁ = y₂ := sub_eq_zero.mp hdiff0
      exact Subtype.ext ((hmem_O x₁.1 x₁.2).choose_spec.1.symm.trans
        ((congrArg (algebraMap (OFlat (p := p)) (CFlat (p := p))) hy_eq).trans
          (hmem_O x₂.1 x₂.2).choose_spec.1))
    calc p ^ d = gC.roots.toFinset.card := hcard_roots.symm
      _ = Fintype.card gC.roots.toFinset := (Fintype.card_coe _).symm
      _ ≤ Fintype.card (resSubfield p d) := Fintype.card_le_of_injective toKd htoKd_inj
  exact le_antisymm hle hge

/-- For any `d > 0`, `resSubfield p d` has a primitive `(p^d - 1)`-th root of unity. -/
lemma exists_isPrimitiveRoot_resSubfield {d : ℕ} (hd : 0 < d) :
    ∃ z₀ : IsLocalRing.ResidueField (OFlat (p := p)), IsPrimitiveRoot z₀ (p ^ d - 1) := by
  classical
  obtain ⟨hft, hcard⟩ := resSubfield_card (p := p) hd
  let _ : Fintype (resSubfield p d) := hft
  obtain ⟨ζ, hζ⟩ := IsCyclic.exists_generator (α := (resSubfield p d)ˣ)
  have hord : orderOf ζ = p ^ d - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hζ, Nat.card_eq_fintype_card, Fintype.card_units,
      ← Nat.card_eq_fintype_card, hcard]
  have hprim_u : IsPrimitiveRoot ζ (p ^ d - 1) := by
    rw [← hord]; exact IsPrimitiveRoot.orderOf ζ
  refine ⟨(ζ.val : resSubfield p d).1, ?_⟩
  have hinj : Function.Injective (fun x : (resSubfield p d)ˣ => (x.val : resSubfield p d).1) :=
    fun a b h => Units.ext (Subtype.ext h)
  exact hprim_u.map_of_injective
    (f := (resSubfield p d).subtype.toMonoidHom.comp (Units.coeHom (resSubfield p d))) hinj

/-- **Bijectivity of Rescaled Leading-Term Map for Primitive Cyclic Simples:**
When `r : Fin d → ℕ` is primitive (`IsPrimitivePeriod hd r`) and `hInertia` holds, rescaling `Φ`
by `α⁻¹` (where `α ^ (p^d - 1) = residue (ι u)`) gives an additive bijection
`Ψ : TcrisHom (cyclicSimpleWittModOne k hperf d hd r hr u) P ≃+ resSubfield p d`. -/
theorem LeadingTermMap.equivResSubfield
    {k : Type*} [Field k] [CharP k p] {hperf : Function.Surjective (frobenius k p)}
    {ι : k →+* OFlat (p := p)}
    {Γ : Type*} [Group Γ] {ψ : Γ →* Gp p} {hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x}
    (hInertia : ∀ g ∈ inertiaGroup (Gp p) (intQpBar p), ∃ γ : Γ, ψ γ = g)
    {d : ℕ} {hd : 0 < d} {r : Fin d → ℕ} {hr : ∀ j : Fin d, r j < p - 1}
    (hprim : IsPrimitivePeriod hd r) {u : kˣ}
    {π : OFlat (p := p)} (hπ : π ^ (p ^ d - 1) = WittVector.constantCoeff (xi (p := p)))
    (Φ : LeadingTermMap (p := p) hperf ι ψ hfix hd r hr u π) :
    ∃ (α : IsLocalRing.ResidueField (OFlat (p := p))),
      α ≠ 0 ∧ α ^ (p ^ d - 1) = IsLocalRing.residue (OFlat (p := p)) (ι u.val) ∧
      ∃ Ψ : TcrisHom (FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r hr u)
          (AcrisModUnramTarget (p := p) ι 1 ψ hfix) ≃+ resSubfield p d,
        ∀ t, (Ψ t).1 = α⁻¹ * Φ.toAddHom t := by
  classical
  have : Fact p.Prime := ⟨hp.out⟩
  set M_exp := p ^ d - 1
  have hM_pos : 0 < M_exp := by
    have h1 : 2 ≤ p ^ d := le_trans hp.out.two_le (by simpa using Nat.pow_le_pow_right hp.out.pos hd)
    omega
  -- Pick `α` with `α ^ M_exp = residue (ι u)` via `OFlat.isAbsIntegrallyClosed`.
  have : IsAbsIntegrallyClosed (OFlat (p := p)) := OFlat.isAbsIntegrallyClosed
  let Q : Polynomial (OFlat (p := p)) := Polynomial.X ^ M_exp - Polynomial.C (ι u.val)
  have hdeg_lt : (Polynomial.C (ι u.val)).degree < (Polynomial.X ^ M_exp : Polynomial (OFlat (p := p))).degree :=
    lt_of_le_of_lt Polynomial.degree_C_le
      (by rw [Polynomial.degree_X_pow]; exact WithBot.coe_lt_coe.mpr hM_pos)
  have hQm : Q.Monic := (Polynomial.monic_X_pow M_exp).sub_of_left hdeg_lt
  have hQdeg : 0 < Q.natDegree := by
    have hnd : Q.natDegree = M_exp := by
      refine Polynomial.natDegree_eq_of_degree_eq_some ?_
      rw [Polynomial.degree_sub_eq_left_of_degree_lt hdeg_lt, Polynomial.degree_X_pow]
    rw [hnd]; exact hM_pos
  obtain ⟨α₀, hα₀⟩ := IsAbsIntegrallyClosed.exists_root Q hQm hQdeg
  have hα₀_pow : α₀ ^ M_exp = ι u.val := sub_eq_zero.mp (by simpa [Q, Polynomial.IsRoot.def] using hα₀)
  let α : IsLocalRing.ResidueField (OFlat (p := p)) := IsLocalRing.residue (OFlat (p := p)) α₀
  have hα_pow : α ^ M_exp = IsLocalRing.residue (OFlat (p := p)) (ι u.val) := by
    rw [← map_pow, hα₀_pow]
  have hα_ne : α ≠ 0 := by
    intro h0
    have hu0 : IsLocalRing.residue (OFlat (p := p)) (ι u.val) = 0 := by
      rw [← hα_pow, h0, zero_pow (Nat.ne_of_gt hM_pos)]
    exact ((u.isUnit.map ι).map (IsLocalRing.residue (OFlat (p := p)))).ne_zero hu0
  -- Define `Ψ_hom : TcrisHom M P →+ resSubfield p d`.
  have hΨ_mem : ∀ t, α⁻¹ * Φ.toAddHom t ∈ resSubfield p d := fun t => by
    change (α⁻¹ * Φ.toAddHom t) ^ (p ^ d) = α⁻¹ * Φ.toAddHom t
    rw [mul_pow, Φ.pow_pd t]
    have hα_pd : (α⁻¹) ^ (p ^ d) * IsLocalRing.residue (OFlat (p := p)) (ι u.val) = α⁻¹ := by
      rw [← hα_pow, inv_pow]
      have h1 : 1 ≤ p ^ d := Nat.one_le_pow d p hp.out.pos
      calc (α ^ (p ^ d))⁻¹ * α ^ M_exp
          = (α ^ (M_exp + 1))⁻¹ * α ^ M_exp := by rw [Nat.sub_add_cancel h1]
        _ = (α ^ M_exp * α)⁻¹ * α ^ M_exp := by rw [pow_succ]
        _ = α⁻¹ * ((α ^ M_exp)⁻¹ * α ^ M_exp) := by rw [mul_inv]; ring
        _ = α⁻¹ := by rw [inv_mul_cancel₀ (pow_ne_zero M_exp hα_ne), mul_one]
    rw [← mul_assoc, hα_pd]
  let Ψ_hom : TcrisHom (FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r hr u)
      (AcrisModUnramTarget (p := p) ι 1 ψ hfix) →+ resSubfield p d :=
    { toFun := fun t => ⟨α⁻¹ * Φ.toAddHom t, hΨ_mem t⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun t₁ t₂ => Subtype.ext (by simp [mul_add]) }
  have hΨ_inj : Function.Injective Ψ_hom := fun t₁ t₂ h =>
    Φ.injective (mul_left_cancel₀ (inv_ne_zero hα_ne) (congrArg Subtype.val h))
  -- Surjectivity: `TcrisHom M P` is nontrivial (by `nontrivial_cyclicSimpleWittModOne`), and
  -- `Ψ_hom(TcrisHom M P)` is closed under multiplication by `E = 𝔽_p[z^(N 0) | z^(p^d - 1) = 1] = K_d`.
  have hnt := TcrisHom.nontrivial_cyclicSimpleWittModOne (p := p) hperf ι ψ hfix d hd r hr u
  obtain ⟨t₀, ht₀_ne⟩ := exists_ne (0 : TcrisHom (FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r hr u)
    (AcrisModUnramTarget (p := p) ι 1 ψ hfix))
  let v₀ : resSubfield p d := Ψ_hom t₀
  have hv₀_ne : v₀ ≠ 0 := fun h0 => ht₀_ne (hΨ_inj (h0.trans (map_zero Ψ_hom).symm))
  -- Build the subring `E_ring ⊆ resSubfield p d` generated by `{z^(N 0) | z^(p^d - 1) = 1}`
  -- and prove `E_ring = ⊤` using `IsPrimitivePeriod.eq_of_dvd_mul_pow_sub_one`.
  let G_set : Set (resSubfield p d) := { y | ∃ z : IsLocalRing.ResidueField (OFlat (p := p)),
    z ^ M_exp = 1 ∧ y.1 = z ^ (cyclicWeightNat p hd r ⟨0, hd⟩) }
  let E_add : AddSubgroup (resSubfield p d) := AddSubgroup.closure G_set
  have hG_mul : ∀ a ∈ G_set, ∀ b ∈ G_set, a * b ∈ G_set := by
    rintro a ⟨za, hza, ha⟩ b ⟨zb, hzb, hb⟩
    refine ⟨za * zb, by rw [mul_pow, hza, hzb, one_mul], ?_⟩
    change a.1 * b.1 = (za * zb) ^ (cyclicWeightNat p hd r ⟨0, hd⟩)
    rw [ha, hb, mul_pow]
  have hE_mul : ∀ a ∈ E_add, ∀ b ∈ E_add, a * b ∈ E_add := by
    intro a ha
    refine AddSubgroup.closure_induction (p := fun x _ => ∀ b ∈ E_add, x * b ∈ E_add) ?_ ?_ ?_ ?_ ha
    · intro g hg b hb
      refine AddSubgroup.closure_induction (p := fun y _ => g * y ∈ E_add) ?_ ?_ ?_ ?_ hb
      · intro g' hg'; exact AddSubgroup.subset_closure (hG_mul g hg g' hg')
      · rw [mul_zero]; exact E_add.zero_mem
      · intro x y _ _ hx hy; rw [mul_add]; exact E_add.add_mem hx hy
      · intro x _ hx; rw [mul_neg]; exact E_add.neg_mem hx
    · intro b _; rw [zero_mul]; exact E_add.zero_mem
    · intro x y _ _ hx hy b hb; rw [add_mul]; exact E_add.add_mem (hx b hb) (hy b hb)
    · intro x _ hx b hb; rw [neg_mul]; exact E_add.neg_mem (hx b hb)
  let E_ring : Subring (resSubfield p d) :=
    { carrier := E_add
      mul_mem' := fun ha hb => hE_mul _ ha _ hb
      one_mem' := AddSubgroup.subset_closure ⟨1, one_pow M_exp, (one_pow _).symm⟩
      add_mem' := fun ha hb => E_add.add_mem ha hb
      zero_mem' := E_add.zero_mem
      neg_mem' := fun ha => E_add.neg_mem ha }
  obtain ⟨hKd_ft, hKd_card⟩ := resSubfield_card (p := p) hd
  let _ : Fintype (resSubfield p d) := hKd_ft
  let _ : Fintype E_ring := Fintype.ofFinite E_ring
  let _ : Field E_ring := Fintype.fieldOfDomain E_ring
  have hE_charP : CharP E_ring p :=
    (RingHom.charP_iff ((resSubfield p d).subtype.comp E_ring.subtype)
      (Subtype.val_injective.comp Subtype.val_injective) p).mpr inferInstance
  obtain ⟨e, _, he_card⟩ := FiniteField.card E_ring p
  have he_le : (e : ℕ) ≤ d := by
    have hle : p ^ (e : ℕ) ≤ p ^ d := by
      rw [← he_card, ← hKd_card, Nat.card_eq_fintype_card]
      exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    exact (Nat.pow_le_pow_iff_right hp.out.one_lt).mp hle
  obtain ⟨z₀, hz₀⟩ := exists_isPrimitiveRoot_resSubfield (p := p) hd
  have hz₀_mem : (⟨z₀ ^ (cyclicWeightNat p hd r ⟨0, hd⟩), by
      change (z₀ ^ (cyclicWeightNat p hd r ⟨0, hd⟩)) ^ (p ^ d) = z₀ ^ (cyclicWeightNat p hd r ⟨0, hd⟩)
      have h1 : 1 ≤ p ^ d := Nat.one_le_pow d p hp.out.pos
      calc (z₀ ^ (cyclicWeightNat p hd r ⟨0, hd⟩)) ^ (p ^ d)
          = (z₀ ^ (p ^ d)) ^ (cyclicWeightNat p hd r ⟨0, hd⟩) := by rw [← pow_mul, mul_comm, pow_mul]
        _ = (z₀ ^ M_exp * z₀) ^ (cyclicWeightNat p hd r ⟨0, hd⟩) := by
              rw [← pow_succ, Nat.sub_add_cancel h1]
        _ = z₀ ^ (cyclicWeightNat p hd r ⟨0, hd⟩) := by rw [hz₀.pow_eq_one, one_mul]⟩ : resSubfield p d) ∈ E_ring :=
    AddSubgroup.subset_closure ⟨z₀, hz₀.pow_eq_one, rfl⟩
  have hfermat : (z₀ ^ (cyclicWeightNat p hd r ⟨0, hd⟩)) ^ (p ^ (e : ℕ)) =
      z₀ ^ (cyclicWeightNat p hd r ⟨0, hd⟩) := by
    have h1 := FiniteField.pow_card (⟨_, hz₀_mem⟩ : E_ring)
    rw [he_card] at h1
    exact congrArg (fun x : E_ring => x.1.1) h1
  have hdvd : M_exp ∣ cyclicWeightNat p hd r ⟨0, hd⟩ * (p ^ (e : ℕ) - 1) := by
    apply hz₀.dvd_of_pow_eq_one
    have h1 : 1 ≤ p ^ (e : ℕ) := Nat.one_le_pow (e : ℕ) p hp.out.pos
    have hne : z₀ ^ (cyclicWeightNat p hd r ⟨0, hd⟩) ≠ 0 :=
      pow_ne_zero _ (hz₀.ne_zero (Nat.ne_of_gt hM_pos))
    apply mul_right_cancel₀ hne
    rw [one_mul, ← pow_add, ← mul_add_one, Nat.sub_add_cancel h1, pow_mul]
    exact hfermat
  have he_eq : (e : ℕ) = d :=
    IsPrimitivePeriod.eq_of_dvd_mul_pow_sub_one (p := p) hd hr hprim e.pos he_le hdvd
  have hE_top : ∀ y : resSubfield p d, y ∈ E_add := by
    have hcard_eq : Fintype.card E_ring = Fintype.card (resSubfield p d) := by
      rw [he_card, he_eq, ← Nat.card_eq_fintype_card, hKd_card]
    have hsurj : Function.Surjective (Subtype.val : E_ring → resSubfield p d) :=
      (Fintype.bijective_iff_injective_and_card _).mpr ⟨Subtype.val_injective, hcard_eq⟩ |>.2
    intro y; obtain ⟨⟨y', hy'⟩, rfl⟩ := hsurj y; exact hy'
  -- Every `y ∈ E_add` has `y * v₀ ∈ range Ψ_hom`.
  have hmul_mem : ∀ y ∈ E_add, y * v₀ ∈ Set.range Ψ_hom := by
    intro y hy
    refine AddSubgroup.closure_induction (p := fun x _ => x * v₀ ∈ Set.range Ψ_hom) ?_ ?_ ?_ ?_ hy
    · rintro g ⟨z, hz, hg⟩
      obtain ⟨gI, hgI_mem, r_g, hrg, hres_rg⟩ := exists_inertia_fundamentalChar_eq (p := p) hd hπ z hz
      obtain ⟨γ, hγ⟩ := hInertia gI hgI_mem
      refine ⟨TcrisHom.galAction _ _ γ t₀, Subtype.ext ?_⟩
      change α⁻¹ * Φ.toAddHom (TcrisHom.galAction _ _ γ t₀) = g.1 * (α⁻¹ * Φ.toAddHom t₀)
      rw [Φ.galAction_inertia γ (hγ.symm ▸ hgI_mem) r_g (hγ.symm ▸ hrg) t₀, hres_rg, ← hg]
      ring
    · exact ⟨0, by rw [zero_mul, map_zero]⟩
    · rintro x₁ x₂ _ _ ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
      exact ⟨t₁ + t₂, by rw [map_add, ht₁, ht₂, add_mul]⟩
    · rintro x _ ⟨t, ht⟩
      exact ⟨-t, by rw [map_neg, ht, neg_mul]⟩
  have hΨ_surj : Function.Surjective Ψ_hom := fun y => by
    have h1 := hmul_mem (y * v₀⁻¹) (hE_top (y * v₀⁻¹))
    rwa [mul_assoc, inv_mul_cancel₀ hv₀_ne, mul_one] at h1
  exact ⟨α, hα_ne, hα_pow, AddEquiv.ofBijective Ψ_hom ⟨hΨ_inj, hΨ_surj⟩, fun _ => rfl⟩

end LeadingTermInfrastructure

/-! ============================================================================================
## Section 2: Fullness (`UnramIsFullOn`) on all Primitive Cyclic Simple Pairs
============================================================================================ -/

section PrimitiveCyclicFullness

variable {p : ℕ} [hp : ThePrime p]

/-- Every additive homomorphism `f : K →+ F` from a finite subfield `K ⊆ F` of cardinality `p ^ d`
(`0 < d`, `CharP F p`) is uniquely a `p`-polynomial `f x = ∑ i : Fin d, c i * x.1 ^ (p ^ i.val)`. -/
lemma exists_unique_pPoly_of_addHom_finiteSubfield
    {F : Type*} [Field F] [CharP F p] (K : Subfield F) [Fintype K]
    {d : ℕ} (hd : 0 < d) (hcard : Fintype.card K = p ^ d) (f : K →+ F) :
    ∃! c : Fin d → F, ∀ x : K, f x = ∑ i : Fin d, c i * x.1 ^ (p ^ i.val) := by
  classical
  have : Fact p.Prime := ⟨hp.out⟩
  have hK_charP : CharP K p :=
    (RingHom.charP_iff K.subtype Subtype.val_injective p).mpr inferInstance
  let _ : Algebra (ZMod p) K := ZMod.algebra K p
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  have hfinrank : Module.finrank (ZMod p) K = d := by
    have h1 : Nat.card K = (Nat.card (ZMod p)) ^ Module.finrank (ZMod p) K :=
      Module.natCard_eq_pow_finrank (K := ZMod p) (V := K)
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ZMod.card p, hcard] at h1
    exact (Nat.pow_right_injective hp.out.two_le h1).symm
  let b : Module.Basis (Fin d) (ZMod p) K := (Module.finBasis (ZMod p) K).reindex (finCongr hfinrank)
  let M : Matrix (Fin d) (Fin d) F := Matrix.of fun j i => (b j).1 ^ (p ^ i.val)
  -- `M.det ≠ 0` by the Frobenius polynomial-roots bound (`natDegree ≤ p^(d-1) < p^d = card K`).
  have hM_det_ne : M.det ≠ 0 := by
    intro hdet0
    obtain ⟨c, hc_ne, hMc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    let Q : Polynomial F := ∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (p ^ i.val)
    have hQ_ne : Q ≠ 0 := by
      intro hQ0
      apply hc_ne
      funext i
      have hcoeff := congrArg (fun P : Polynomial F => P.coeff (p ^ i.val)) hQ0
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i] at hcoeff
      · simpa [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] using hcoeff
      · intro i' _ hne
        have hpow_ne : p ^ i.val ≠ p ^ i'.val := fun heq =>
          hne (Fin.ext (Nat.pow_right_injective hp.out.two_le heq).symm)
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hpow_ne]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hQ_deg : Q.natDegree ≤ p ^ (d - 1) := by
      refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun i _ => ?_⟩
      refine le_trans (Polynomial.natDegree_C_mul_le (c i) (Polynomial.X ^ (p ^ i.val))) ?_
      exact le_trans (Polynomial.natDegree_X_pow_le _) (Nat.pow_le_pow_right hp.out.pos (by omega))
    have hQ_zero_all : ∀ x : K, Q.eval x.1 = 0 := by
      intro x
      have hQ_eval : Q.eval x.1 = ∑ i : Fin d, c i * x.1 ^ (p ^ i.val) := by
        simp [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow]
      rw [hQ_eval]
      have hrepr : x = ∑ j : Fin d, b.repr x j • b j := (b.sum_repr x).symm
      have hpow_sum : ∀ i : Fin d,
          x.1 ^ (p ^ i.val) = ∑ j : Fin d, (algebraMap (ZMod p) F (b.repr x j)) * (b j).1 ^ (p ^ i.val) := by
        intro i
        have h1 : x ^ (p ^ i.val) = ∑ j : Fin d, (b.repr x j • b j) ^ (p ^ i.val) := by
          conv_lhs => rw [hrepr]
          have := map_sum (iterateFrobenius K p i.val) (fun j => b.repr x j • b j) Finset.univ
          simpa [iterateFrobenius_def] using this
        have h1' := congrArg K.subtype h1
        simp only [map_pow, map_sum] at h1'
        change x.1 ^ (p ^ i.val) = ∑ j : Fin d, ((b.repr x j • b j).1) ^ (p ^ i.val) at h1'
        rw [h1']
        refine Finset.sum_congr rfl fun j _ => ?_
        have hsmul : (b.repr x j • b j).1 = algebraMap (ZMod p) F (b.repr x j) * (b j).1 := by
          have h0 : b.repr x j • b j = ((b.repr x j).val : ℕ) • b j := by
            rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
          have h1'' := congrArg K.subtype h0
          rw [map_nsmul, nsmul_eq_mul] at h1''
          change (b.repr x j • b j).1 = ((b.repr x j).val : F) * (b j).1 at h1''
          rw [h1'', ← map_natCast (algebraMap (ZMod p) F), ZMod.natCast_zmod_val]
        rw [hsmul, mul_pow, ← map_pow]
        have hzmod : (b.repr x j) ^ (p ^ i.val) = b.repr x j := by
          induction i.val with
          | zero => simp
          | succ n ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]
        rw [hzmod]
      simp_rw [hpow_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hj : ∑ i : Fin d, M j i * c i = 0 := congrFun hMc j
      calc ∑ i : Fin d, c i * (algebraMap (ZMod p) F (b.repr x j) * (b j).1 ^ (p ^ i.val))
          = algebraMap (ZMod p) F (b.repr x j) * ∑ i : Fin d, M j i * c i := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; simp only [M, Matrix.of_apply]; ring
        _ = 0 := by rw [hj, mul_zero]
    have hcard_le : Fintype.card K ≤ Q.natDegree := by
      let toRoots : K → Q.roots.toFinset := fun x =>
        ⟨x.1, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ_ne).mpr (hQ_zero_all x))⟩
      have hinj : Function.Injective toRoots := fun x₁ x₂ h =>
        Subtype.ext (congrArg (fun z : Q.roots.toFinset => z.1) h)
      calc Fintype.card K ≤ Fintype.card Q.roots.toFinset := Fintype.card_le_of_injective toRoots hinj
        _ = Q.roots.toFinset.card := Fintype.card_coe _
        _ ≤ Q.roots.card := Multiset.toFinset_card_le _
        _ ≤ Q.natDegree := Polynomial.card_roots' Q
    have hlt : p ^ (d - 1) < p ^ d := Nat.pow_lt_pow_right hp.out.one_lt (by omega)
    omega
  -- Solve `M.mulVec c = fun j => f (b j)` using `M⁻¹`.
  have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr hM_det_ne
  let c : Fin d → F := M⁻¹.mulVec (fun j => f (b j))
  have hc_basis : ∀ j : Fin d, ∑ i : Fin d, c i * (b j).1 ^ (p ^ i.val) = f (b j) := fun j => by
    have hmul : M.mulVec c = fun j => f (b j) := by
      dsimp only [c]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM_unit, Matrix.one_mulVec]
    have hj := congrFun hmul j
    simpa [Matrix.mulVec, dotProduct, M, mul_comm] using hj
  -- Helper: any `p`-polynomial `g(x) = ∑ i, a i * x.1^(p^i)` is an `AddMonoidHom K F`.
  have hpPoly_eq : ∀ (a : Fin d → F),
      (∀ j : Fin d, ∑ i : Fin d, a i * (b j).1 ^ (p ^ i.val) = f (b j)) →
      ∀ x : K, f x = ∑ i : Fin d, a i * x.1 ^ (p ^ i.val) := by
    intro a ha x
    have hrepr : x = ∑ j : Fin d, ((b.repr x j).val : ℕ) • b j := by
      conv_lhs => rw [← b.sum_repr x]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
    have hadd_p : ∀ (i : Fin d) (u v : K), (u + v).1 ^ (p ^ i.val) = u.1 ^ (p ^ i.val) + v.1 ^ (p ^ i.val) :=
      fun i u v => by
        have h := map_add (iterateFrobenius F p i.val) u.1 v.1
        simpa [iterateFrobenius_def] using h
    let g : K →+ F :=
      { toFun := fun y => ∑ i : Fin d, a i * y.1 ^ (p ^ i.val)
        map_zero' := by simp [zero_pow (pow_ne_zero _ hp.out.ne_zero)]
        map_add' := fun u v => by
          simp only [hadd_p, mul_add, Finset.sum_add_distrib] }
    change f x = g x
    rw [hrepr, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_nsmul, map_nsmul, show g (b j) = f (b j) from ha j]
  refine ⟨c, hpPoly_eq c hc_basis, fun a ha => ?_⟩
  have hmul : M.mulVec a = fun j => f (b j) := by
    funext j
    simpa [Matrix.mulVec, dotProduct, M, mul_comm] using (ha (b j)).symm
  calc a = (M⁻¹ * M).mulVec a := by rw [Matrix.nonsing_inv_mul M hM_unit, Matrix.one_mulVec]
    _ = M⁻¹.mulVec (M.mulVec a) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = c := by rw [hmul]

/-- Repeating a `d`-tuple `r` `m` times (`D = d * m`) multiplies `cyclicWeightNat` by
`q = ∑ a : Fin m, (p^d)^(m - 1 - a)`, which satisfies `(p^d - 1) * q = p^D - 1`. -/
lemma cyclicWeightNat_repeat {d m : ℕ} (hd : 0 < d) (hm : 0 < m) (r : Fin d → ℕ) :
    let hD : 0 < d * m := Nat.mul_pos hd hm
    let q : ℕ := ∑ a : Fin m, (p ^ d) ^ (m - 1 - a.val)
    (p ^ d - 1) * q = p ^ (d * m) - 1 ∧
    cyclicWeightNat p hD (fun x : Fin (d * m) => r ⟨x.val % d, Nat.mod_lt _ hd⟩) ⟨0, hD⟩ =
      q * cyclicWeightNat p hd r ⟨0, hd⟩ := by
  intro hD q
  constructor
  · have h1 := geom_sum_rev_mul (p ^ d) m (Nat.one_le_pow d p hp.out.pos)
    rwa [← pow_mul] at h1
  · unfold cyclicWeightNat
    let e : Fin m × Fin d ≃ Fin (d * m) :=
      { toFun := fun ab => ⟨ab.1.val * d + ab.2.val, by
          have ha : ab.1.val + 1 ≤ m := ab.1.isLt
          have hb : ab.2.val < d := ab.2.isLt
          nlinarith⟩
        invFun := fun x => (⟨x.val / d, Nat.div_lt_of_lt_mul (by have := x.isLt; nlinarith)⟩,
          ⟨x.val % d, Nat.mod_lt _ hd⟩)
        left_inv := fun ⟨a, b⟩ => by
          ext
          · dsimp only
            rw [mul_comm a.val d, Nat.mul_add_div hd, Nat.div_eq_of_lt b.isLt, add_zero]
          · dsimp only
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt b.isLt]
        right_inv := fun x => Fin.ext (by dsimp only; rw [mul_comm, Nat.div_add_mod]) }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hmod : (0 + 1 + (a.val * d + b.val)) % (d * m) % d = (0 + 1 + b.val) % d := by
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_right d m)]
      have h1 : 0 + 1 + (a.val * d + b.val) = a.val * d + (0 + 1 + b.val) := by omega
      rw [h1, Nat.mul_add_mod_self_right]
    have hexp : d * m - 1 - (a.val * d + b.val) = d * (m - 1 - a.val) + (d - 1 - b.val) := by
      have ha : a.val + 1 ≤ m := a.isLt
      have hb : b.val + 1 ≤ d := b.isLt
      have hdm : 1 ≤ d * m := Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hD)
      have hle : a.val * d + b.val ≤ d * m - 1 := by
        have hlt : a.val * d + b.val < d * m := by nlinarith
        omega
      zify [ha, hb, hdm, hle, show 1 ≤ m by omega, show 1 ≤ d by omega,
        show a.val ≤ m - 1 by omega, show b.val ≤ d - 1 by omega]
      ring
    simp only [e, Equiv.coe_fn_mk]
    rw [hexp, pow_add, pow_mul, mul_assoc]
    congr 2
    exact congrArg r (Fin.ext hmod)

/-- **Congruence of Repeated Primitive Weight Blocks:**
If `r₁ : Fin d₁ → ℕ` and `r₂ : Fin d₂ → ℕ` are primitive (`< p - 1`), `D = d₁ * d₂`,
`q₁ = ∑ a : Fin d₂, (p^d₁)^(d₂ - 1 - a)`, `q₂ = ∑ a : Fin d₁, (p^d₂)^(d₁ - 1 - a)`, and
`p ^ i * (q₂ * N₂) ≡ q₁ * N₁ [MOD p ^ D - 1]`, then `d₁ = d₂` and
`∀ j : Fin d₁, r₁ j = r₂ ⟨(j.val + i) % d₂, _⟩`. -/
lemma eq_and_cyclicShift_of_block_modEq
    {d₁ d₂ : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    {r₁ : Fin d₁ → ℕ} (hr₁ : ∀ j, r₁ j < p - 1) (hprim₁ : IsPrimitivePeriod hd₁ r₁)
    {r₂ : Fin d₂ → ℕ} (hr₂ : ∀ j, r₂ j < p - 1) (hprim₂ : IsPrimitivePeriod hd₂ r₂)
    (i : ℕ)
    (hmod : p ^ i * ((∑ a : Fin d₁, (p ^ d₂) ^ (d₁ - 1 - a.val)) * cyclicWeightNat p hd₂ r₂ ⟨0, hd₂⟩) ≡
      (∑ a : Fin d₂, (p ^ d₁) ^ (d₂ - 1 - a.val)) * cyclicWeightNat p hd₁ r₁ ⟨0, hd₁⟩
      [MOD p ^ (d₁ * d₂) - 1]) :
    d₁ = d₂ ∧ ∀ j : Fin d₁, r₁ j = r₂ ⟨(j.val + i) % d₂, Nat.mod_lt _ hd₂⟩ := by
  have hD : 0 < d₁ * d₂ := Nat.mul_pos hd₁ hd₂
  let r₁_ext : Fin (d₁ * d₂) → ℕ := fun x => r₁ ⟨x.val % d₁, Nat.mod_lt _ hd₁⟩
  let r₂_ext : Fin (d₁ * d₂) → ℕ := fun x => r₂ ⟨x.val % d₂, Nat.mod_lt _ hd₂⟩
  have hr₁_ext : ∀ x, r₁_ext x < p - 1 := fun x => hr₁ _
  have hr₂_ext : ∀ x, r₂_ext x < p - 1 := fun x => hr₂ _
  have hrep₁ := (cyclicWeightNat_repeat (p := p) hd₁ hd₂ r₁).2
  have hrep₂_raw := (cyclicWeightNat_repeat (p := p) hd₂ hd₁ r₂).2
  -- Rewrite `d₂ * d₁` to `d₁ * d₂` in `hrep₂_raw`.
  have hrep₂ : cyclicWeightNat p hD r₂_ext ⟨0, hD⟩ =
      (∑ a : Fin d₁, (p ^ d₂) ^ (d₁ - 1 - a.val)) * cyclicWeightNat p hd₂ r₂ ⟨0, hd₂⟩ := by
    rw [← hrep₂_raw]
    unfold cyclicWeightNat
    refine Fintype.sum_equiv (finCongr (mul_comm d₁ d₂)) _ _ fun x => ?_
    simp only [finCongr_apply, Fin.val_cast, r₂_ext]
    congr 1
    · congr 1; exact congrArg (· - 1 - x.val) (mul_comm d₁ d₂)
    · congr 1; apply Fin.ext
      simp only [Nat.mod_mod_of_dvd _ (dvd_mul_left d₂ d₁), Nat.mod_mod_of_dvd _ (dvd_mul_right d₂ d₁)]
  rw [← hrep₁, ← hrep₂] at hmod
  have hshift := (cyclicWeightNat_pow_mul_modEq (p := p) hD r₂_ext i).symm.trans hmod
  have hlt1 : cyclicWeightNat p hD r₁_ext ⟨0, hD⟩ < p ^ (d₁ * d₂) - 1 :=
    cyclicWeightNat_lt (p := p) hD hr₁_ext ⟨0, hD⟩
  have hlt2 : cyclicWeightNat p hD r₂_ext ⟨i % (d₁ * d₂), Nat.mod_lt _ hD⟩ < p ^ (d₁ * d₂) - 1 :=
    cyclicWeightNat_lt (p := p) hD hr₂_ext ⟨i % (d₁ * d₂), Nat.mod_lt _ hD⟩
  have hEq : cyclicWeightNat p hD r₂_ext ⟨i % (d₁ * d₂), Nat.mod_lt _ hD⟩ =
      cyclicWeightNat p hD r₁_ext ⟨0, hD⟩ := by
    rw [Nat.ModEq, Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt hlt1] at hshift
    exact hshift
  have hdig := baseP_digits_injective (p := p)
    (a := fun m : Fin (d₁ * d₂) => r₂_ext ⟨(i % (d₁ * d₂) + 1 + m.val) % (d₁ * d₂), Nat.mod_lt _ hD⟩)
    (b := fun m : Fin (d₁ * d₂) => r₁_ext ⟨(0 + 1 + m.val) % (d₁ * d₂), Nat.mod_lt _ hD⟩)
    (fun m => lt_trans (hr₂_ext _) (by have := hp.out.two_le; omega))
    (fun m => lt_trans (hr₁_ext _) (by have := hp.out.two_le; omega))
    hEq
  -- Extract `∀ t : ℕ, r₂ ((t + i) % d₂) = r₁ (t % d₁)`.
  have hall : ∀ t : ℕ, r₂ ⟨(t + i) % d₂, Nat.mod_lt _ hd₂⟩ = r₁ ⟨t % d₁, Nat.mod_lt _ hd₁⟩ := by
    intro t
    let m : Fin (d₁ * d₂) := ⟨(t + d₁ * d₂ - 1) % (d₁ * d₂), Nat.mod_lt _ hD⟩
    have hm := congrFun hdig m
    dsimp only [r₁_ext, r₂_ext] at hm
    have hm1 : (0 + 1 + m.val) % (d₁ * d₂) = t % (d₁ * d₂) := by
      dsimp only [m]
      rw [zero_add, add_comm 1, Nat.mod_add_mod]
      have h1 : t + d₁ * d₂ - 1 + 1 = t + d₁ * d₂ := by omega
      rw [h1, Nat.add_mod_right]
    have hm2 : (i % (d₁ * d₂) + 1 + m.val) % (d₁ * d₂) = (t + i) % (d₁ * d₂) := by
      have h1 : (i % (d₁ * d₂) + 1 + m.val) % (d₁ * d₂) = (i + (0 + 1 + m.val)) % (d₁ * d₂) := by
        rw [show i % (d₁ * d₂) + 1 + m.val = i % (d₁ * d₂) + (0 + 1 + m.val) by omega, Nat.mod_add_mod]
      rw [h1, Nat.add_mod, hm1, ← Nat.add_mod, add_comm]
    have hfinL : (⟨(i % (d₁ * d₂) + 1 + m.val) % (d₁ * d₂) % d₂, Nat.mod_lt _ hd₂⟩ : Fin d₂) =
        ⟨(t + i) % d₂, Nat.mod_lt _ hd₂⟩ :=
      Fin.ext (by dsimp only; rw [hm2, Nat.mod_mod_of_dvd _ (dvd_mul_left d₂ d₁)])
    have hfinR : (⟨(0 + 1 + m.val) % (d₁ * d₂) % d₁, Nat.mod_lt _ hd₁⟩ : Fin d₁) =
        ⟨t % d₁, Nat.mod_lt _ hd₁⟩ :=
      Fin.ext (by dsimp only; rw [hm1, Nat.mod_mod_of_dvd _ (dvd_mul_right d₁ d₂)])
    rw [hfinL, hfinR] at hm
    exact hm
  -- `d₂ ∣ d₁` and `d₁ ∣ d₂`, hence `d₁ = d₂`.
  have hd₂_dvd : d₂ ∣ d₁ := by
    apply Nat.dvd_of_mod_eq_zero
    refine hprim₂ ⟨d₁ % d₂, Nat.mod_lt _ hd₂⟩ fun j => ?_
    -- Pick `t = (j.val + d₁ * d₂ - i % (d₁ * d₂))` so `t + i ≡ j (mod d₂)`.
    let t : ℕ := j.val + d₁ * d₂ - i % (d₁ * d₂)
    have hti : (t + i) % d₂ = j.val := by
      have h1 : (t + i) % (d₁ * d₂) = j.val % (d₁ * d₂) := by
        have hlt : i % (d₁ * d₂) < d₁ * d₂ := Nat.mod_lt _ hD
        rw [← Nat.add_mod_mod, show t + i % (d₁ * d₂) = j.val + d₁ * d₂ by omega, Nat.add_mod_right]
      have h2 := congrArg (· % d₂) h1
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_left d₂ d₁), Nat.mod_mod_of_dvd _ (dvd_mul_left d₂ d₁),
        Nat.mod_eq_of_lt j.isLt] at h2
      exact h2
    have hti_shift : ((t + d₁) + i) % d₂ = (j.val + d₁ % d₂) % d₂ := by
      have h1 : (t + d₁ + i) % d₂ = ((t + i) + d₁) % d₂ := by congr 1; omega
      rw [h1, Nat.add_mod, hti]
    have hL := hall (t + d₁)
    have hR := hall t
    have hfin1 : (⟨((t + d₁) + i) % d₂, Nat.mod_lt _ hd₂⟩ : Fin d₂) =
        ⟨(j.val + d₁ % d₂) % d₂, Nat.mod_lt _ hd₂⟩ := Fin.ext hti_shift
    have hfin2 : (⟨(t + i) % d₂, Nat.mod_lt _ hd₂⟩ : Fin d₂) = j := Fin.ext hti
    have hfin3 : (⟨(t + d₁) % d₁, Nat.mod_lt _ hd₁⟩ : Fin d₁) = ⟨t % d₁, Nat.mod_lt _ hd₁⟩ :=
      Fin.ext (Nat.add_mod_right t d₁)
    rw [hfin1, hfin3] at hL; rw [hfin2] at hR
    exact hL.trans hR.symm
  have hd₁_dvd : d₁ ∣ d₂ := by
    apply Nat.dvd_of_mod_eq_zero
    refine hprim₁ ⟨d₂ % d₁, Nat.mod_lt _ hd₁⟩ fun j => ?_
    have hL := (hall (j.val + d₂)).symm
    have hR := (hall j.val).symm
    have h1 : (j.val + d₂ + i) % d₂ = (j.val + i) % d₂ := by
      have : j.val + d₂ + i = (j.val + i) + d₂ := by omega
      rw [this, Nat.add_mod_right]
    have h2 : (j.val + d₂) % d₁ = (j.val + d₂ % d₁) % d₁ := by rw [Nat.add_mod_mod]
    have hfin1 : (⟨(j.val + d₂) % d₁, Nat.mod_lt _ hd₁⟩ : Fin d₁) =
        ⟨(j.val + d₂ % d₁) % d₁, Nat.mod_lt _ hd₁⟩ := Fin.ext h2
    have hfin2 : (⟨j.val % d₁, Nat.mod_lt _ hd₁⟩ : Fin d₁) = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
    have hfin3 : (⟨(j.val + d₂ + i) % d₂, Nat.mod_lt _ hd₂⟩ : Fin d₂) =
        ⟨(j.val + i) % d₂, Nat.mod_lt _ hd₂⟩ := Fin.ext h1
    rw [hfin1, hfin3] at hL; rw [hfin2] at hR
    exact hL.trans hR.symm
  refine ⟨Nat.dvd_antisymm hd₁_dvd hd₂_dvd, fun j => ?_⟩
  have hj := (hall j.val).symm
  have hfin : (⟨j.val % d₁, Nat.mod_lt _ hd₁⟩ : Fin d₁) = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  rwa [hfin] at hj

/-- **Core Classification of `Γ`-Equivariant Maps Between Primitive Cyclic Simples:**
Given primitive `S₁ = cyclicSimpleWittModOne k hperf d₁ hd₁ r₁ hr₁ u₁` and
`S₂ = cyclicSimpleWittModOne k hperf d₂ hd₂ r₂ hr₂ u₂`, if `hInertia` holds and
`α : TcrisHom S₂ P →+ TcrisHom S₁ P` is `Γ`-equivariant and nonzero (`α ≠ 0`), then:
1. `d₁ = d₂`, and
2. `∃ s : Fin d₂, ∀ j : Fin d₁, r₁ j = r₂ ⟨(j.val + s.val) % d₂, _⟩`.

Equivalently: if `d₁ ≠ d₂` or `r₁` is not a cyclic shift of `r₂`, then every `Γ`-equivariant map
`TcrisHom S₂ P →+ TcrisHom S₁ P` is zero (over any perfect field `k`, any prime `p`). -/
theorem TcrisHom.eq_and_cyclicShift_of_ne_zero_primitive
    {k : Type*} [Field k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p))
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p) (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (hInertia : ∀ g ∈ inertiaGroup (Gp p) (intQpBar p), ∃ γ : Γ, ψ γ = g)
    {d₁ d₂ : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (r₁ : Fin d₁ → ℕ) (hr₁ : ∀ j, r₁ j < p - 1) (hprim₁ : IsPrimitivePeriod hd₁ r₁) (u₁ : kˣ)
    (r₂ : Fin d₂ → ℕ) (hr₂ : ∀ j, r₂ j < p - 1) (hprim₂ : IsPrimitivePeriod hd₂ r₂) (u₂ : kˣ)
    (α : TcrisHom (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₂ hd₂ r₂ hr₂ u₂)
        (AcrisModUnramTarget (p := p) ι 1 ψ hfix) →+
      TcrisHom (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₁ hd₁ r₁ hr₁ u₁)
        (AcrisModUnramTarget (p := p) ι 1 ψ hfix))
    (hαG : TcrisHom.UnramIsGaloisEquiv (AcrisModUnramTarget (p := p) ι 1 ψ hfix) α)
    (hα_ne : α ≠ 0) :
    d₁ = d₂ ∧ ∃ s : Fin d₂, ∀ j : Fin d₁, r₁ j = r₂ ⟨(j.val + s.val) % d₂, Nat.mod_lt _ hd₂⟩ := by
  classical
  have : Fact p.Prime := ⟨hp.out⟩
  have hD : 0 < d₁ * d₂ := Nat.mul_pos hd₁ hd₂
  obtain ⟨π_D, hπ_D⟩ := exists_oflat_root_xi (p := p) hD
  let q₁ : ℕ := ∑ a : Fin d₂, (p ^ d₁) ^ (d₂ - 1 - a.val)
  let q₂ : ℕ := ∑ a : Fin d₁, (p ^ d₂) ^ (d₁ - 1 - a.val)
  have hq₁ : (p ^ d₁ - 1) * q₁ = p ^ (d₁ * d₂) - 1 := (cyclicWeightNat_repeat (p := p) hd₁ hd₂ r₁).1
  have hq₂ : (p ^ d₂ - 1) * q₂ = p ^ (d₁ * d₂) - 1 := by
    have h := (cyclicWeightNat_repeat (p := p) hd₂ hd₁ r₂).1
    rwa [mul_comm d₂ d₁] at h
  let π₁ : OFlat (p := p) := π_D ^ q₁
  let π₂ : OFlat (p := p) := π_D ^ q₂
  have hπ₁ : π₁ ^ (p ^ d₁ - 1) = WittVector.constantCoeff (xi (p := p)) := by
    dsimp only [π₁]; rw [← pow_mul, mul_comm, hq₁, hπ_D]
  have hπ₂ : π₂ ^ (p ^ d₂ - 1) = WittVector.constantCoeff (xi (p := p)) := by
    dsimp only [π₂]; rw [← pow_mul, mul_comm, hq₂, hπ_D]
  obtain ⟨Φ₁⟩ := exists_leadingTermMap_cyclicSimpleWittModOne (p := p) hperf ι ψ hfix hd₁ r₁ hr₁ u₁ hπ₁
  obtain ⟨Φ₂⟩ := exists_leadingTermMap_cyclicSimpleWittModOne (p := p) hperf ι ψ hfix hd₂ r₂ hr₂ u₂ hπ₂
  obtain ⟨α₁, hα₁_ne, _, Ψ₁, hΨ₁⟩ := Φ₁.equivResSubfield hInertia hprim₁ hπ₁
  obtain ⟨α₂, hα₂_ne, _, Ψ₂, hΨ₂⟩ := Φ₂.equivResSubfield hInertia hprim₂ hπ₂
  -- Define `f : resSubfield p d₂ →+ ResidueField OFlat` by `x ↦ (Ψ₁ (α (Ψ₂.symm x))).1`.
  let f : resSubfield p d₂ →+ IsLocalRing.ResidueField (OFlat (p := p)) :=
    ((resSubfield p d₁).subtype.toAddMonoidHom.comp Ψ₁.toAddMonoidHom).comp
      (α.comp Ψ₂.symm.toAddMonoidHom)
  obtain ⟨hKd₂_ft, hKd₂_card⟩ := resSubfield_card (p := p) hd₂
  let _ : Fintype (resSubfield p d₂) := hKd₂_ft
  have hcard' : Fintype.card (resSubfield p d₂) = p ^ d₂ := by
    rw [← Nat.card_eq_fintype_card]; exact hKd₂_card
  obtain ⟨c, hc_eq, hc_uniq⟩ := exists_unique_pPoly_of_addHom_finiteSubfield (p := p) (resSubfield p d₂) hd₂ hcard' f
  -- Since `α ≠ 0`, `f ≠ 0`, so there exists `i : Fin d₂` with `c i ≠ 0`.
  have hc_ne : ∃ i : Fin d₂, c i ≠ 0 := by
    by_contra h
    push Not at h
    apply hα_ne
    ext t x
    have hfx : f (Ψ₂ t) = 0 := by
      rw [hc_eq (Ψ₂ t)]
      refine Finset.sum_eq_zero fun i _ => by rw [h i, zero_mul]
    have hΨ₁0 : Ψ₁ (α t) = 0 := Subtype.ext (by
      simpa [f, AddEquiv.symm_apply_apply] using hfx)
    have hαt0 : α t = 0 := Ψ₁.injective (hΨ₁0.trans (map_zero Ψ₁).symm)
    rw [hαt0]; rfl
  obtain ⟨i, hci_ne⟩ := hc_ne
  -- Pick a primitive `(p ^ (d₁ * d₂) - 1)`-th root of unity `z₀ : ResidueField OFlat`.
  obtain ⟨z₀, hz₀⟩ := exists_isPrimitiveRoot_resSubfield (p := p) hD
  obtain ⟨gI, hgI_mem, r_g, hrg, hres_rg⟩ :=
    exists_inertia_fundamentalChar_eq (p := p) hD hπ_D z₀ hz₀.pow_eq_one
  obtain ⟨γ, hγ⟩ := hInertia gI hgI_mem
  have hrg₁ : ψ γ • π₁ = (r_g ^ q₁).val * π₁ := by
    dsimp only [π₁]; rw [smul_pow', hγ, hrg, mul_pow]; rfl
  have hrg₂ : ψ γ • π₂ = (r_g ^ q₂).val * π₂ := by
    dsimp only [π₂]; rw [smul_pow', hγ, hrg, mul_pow]; rfl
  -- Check `f (z₀^(q₂ * N₂) * x) = z₀^(q₁ * N₁) * f x` for all `x : resSubfield p d₂`.
  set N₁ := cyclicWeightNat p hd₁ r₁ ⟨0, hd₁⟩
  set N₂ := cyclicWeightNat p hd₂ r₂ ⟨0, hd₂⟩
  have hz₀_q₂_mem : z₀ ^ (q₂ * N₂) ∈ resSubfield p d₂ := by
    change (z₀ ^ (q₂ * N₂)) ^ (p ^ d₂) = z₀ ^ (q₂ * N₂)
    have h1 : 1 ≤ p ^ d₂ := Nat.one_le_pow d₂ p hp.out.pos
    have hpow : z₀ ^ ((p ^ d₂ - 1) * q₂) = 1 := by rw [hq₂]; exact hz₀.pow_eq_one
    calc (z₀ ^ (q₂ * N₂)) ^ (p ^ d₂)
        = z₀ ^ (q₂ * N₂ * (p ^ d₂ - 1 + 1)) := by rw [← pow_mul, Nat.sub_add_cancel h1]
      _ = (z₀ ^ ((p ^ d₂ - 1) * q₂)) ^ N₂ * z₀ ^ (q₂ * N₂) := by
            rw [← pow_mul, ← pow_add]; congr 1; ring
      _ = z₀ ^ (q₂ * N₂) := by rw [hpow, one_pow, one_mul]
  have hf_equiv : ∀ x : resSubfield p d₂,
      f (⟨z₀ ^ (q₂ * N₂), hz₀_q₂_mem⟩ * x) = z₀ ^ (q₁ * N₁) * f x := by
    intro x
    set t := Ψ₂.symm x
    have hΨ₂_gal : Ψ₂ (TcrisHom.galAction _ _ γ t) = ⟨z₀ ^ (q₂ * N₂), hz₀_q₂_mem⟩ * x := by
      apply Subtype.ext
      change (Ψ₂ (TcrisHom.galAction _ _ γ t)).1 = z₀ ^ (q₂ * N₂) * x.1
      rw [hΨ₂, Φ₂.galAction_inertia γ (hγ.symm ▸ hgI_mem) (r_g ^ q₂) hrg₂ t]
      have hres2 : IsLocalRing.residue (OFlat (p := p)) (r_g ^ q₂).val = z₀ ^ q₂ := by
        rw [Units.val_pow_eq_pow_val, map_pow, hres_rg]
      rw [hres2, ← pow_mul]
      have hx : α₂⁻¹ * Φ₂.toAddHom t = x.1 := by
        rw [← hΨ₂]; exact congrArg Subtype.val (Ψ₂.apply_symm_apply x)
      rw [← hx]; ring
    have hΨ₁_gal : (Ψ₁ (TcrisHom.galAction _ _ γ (α t))).1 = z₀ ^ (q₁ * N₁) * (Ψ₁ (α t)).1 := by
      rw [hΨ₁, Φ₁.galAction_inertia γ (hγ.symm ▸ hgI_mem) (r_g ^ q₁) hrg₁ (α t), hΨ₁]
      have hres1 : IsLocalRing.residue (OFlat (p := p)) (r_g ^ q₁).val = z₀ ^ q₁ := by
        rw [Units.val_pow_eq_pow_val, map_pow, hres_rg]
      rw [hres1, ← pow_mul]; ring
    calc f (⟨z₀ ^ (q₂ * N₂), hz₀_q₂_mem⟩ * x)
        = f (Ψ₂ (TcrisHom.galAction _ _ γ t)) := by rw [hΨ₂_gal]
      _ = (Ψ₁ (α (TcrisHom.galAction _ _ γ t))).1 := by
            simp [f, AddEquiv.symm_apply_apply]
      _ = (Ψ₁ (TcrisHom.galAction _ _ γ (α t))).1 := by rw [hαG γ t]
      _ = z₀ ^ (q₁ * N₁) * (Ψ₁ (α t)).1 := hΨ₁_gal
      _ = z₀ ^ (q₁ * N₁) * f x := rfl
  -- Compare the `p`-polynomial expansions of `x ↦ f (z₀^(q₂ * N₂) * x)` and `x ↦ z₀^(q₁ * N₁) * f x`.
  let fShift : resSubfield p d₂ →+ IsLocalRing.ResidueField (OFlat (p := p)) :=
    { toFun := fun x => f (⟨z₀ ^ (q₂ * N₂), hz₀_q₂_mem⟩ * x)
      map_zero' := by rw [mul_zero, map_zero]
      map_add' := fun x y => by rw [mul_add, map_add] }
  obtain ⟨_, _, hShift_uniq⟩ :=
    exists_unique_pPoly_of_addHom_finiteSubfield (p := p) (resSubfield p d₂) hd₂ hcard' fShift
  have h1 : ∀ x : resSubfield p d₂,
      fShift x = ∑ j : Fin d₂, (c j * z₀ ^ (p ^ j.val * (q₂ * N₂))) * x.1 ^ (p ^ j.val) := fun x => by
    change f (⟨z₀ ^ (q₂ * N₂), hz₀_q₂_mem⟩ * x) = _
    rw [hc_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    change c j * (z₀ ^ (q₂ * N₂) * x.1) ^ (p ^ j.val) = _
    rw [mul_pow, ← pow_mul, mul_comm (q₂ * N₂) (p ^ j.val)]; ring
  have h2 : ∀ x : resSubfield p d₂,
      fShift x = ∑ j : Fin d₂, (c j * z₀ ^ (q₁ * N₁)) * x.1 ^ (p ^ j.val) := fun x => by
    change f (⟨z₀ ^ (q₂ * N₂), hz₀_q₂_mem⟩ * x) = _
    rw [hf_equiv x, hc_eq x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hcoeff_eq : (fun j : Fin d₂ => c j * z₀ ^ (p ^ j.val * (q₂ * N₂))) =
      (fun j : Fin d₂ => c j * z₀ ^ (q₁ * N₁)) :=
    (hShift_uniq _ h1).trans (hShift_uniq _ h2).symm
  have hz_eq : z₀ ^ (p ^ i.val * (q₂ * N₂)) = z₀ ^ (q₁ * N₁) :=
    mul_left_cancel₀ hci_ne (congrFun hcoeff_eq i)
  have hmod : p ^ i.val * (q₂ * N₂) ≡ q₁ * N₁ [MOD p ^ (d₁ * d₂) - 1] := by
    have hD_pos : 0 < p ^ (d₁ * d₂) - 1 := by
      have h1' : 2 ≤ p ^ (d₁ * d₂) := le_trans hp.out.two_le (by simpa using Nat.pow_le_pow_right hp.out.pos hD)
      omega
    rcases le_total (p ^ i.val * (q₂ * N₂)) (q₁ * N₁) with hle | hle
    · have hpow1 : z₀ ^ (q₁ * N₁ - p ^ i.val * (q₂ * N₂)) = 1 := by
        apply mul_right_cancel₀ (pow_ne_zero _ (hz₀.ne_zero (Nat.ne_of_gt hD_pos)))
        rw [one_mul, ← pow_add, Nat.sub_add_cancel hle, hz_eq]
      have hdvd := hz₀.dvd_of_pow_eq_one _ hpow1
      exact (Nat.modEq_iff_dvd' hle).mpr hdvd
    · have hpow1 : z₀ ^ (p ^ i.val * (q₂ * N₂) - q₁ * N₁) = 1 := by
        apply mul_right_cancel₀ (pow_ne_zero _ (hz₀.ne_zero (Nat.ne_of_gt hD_pos)))
        rw [one_mul, ← pow_add, Nat.sub_add_cancel hle, hz_eq]
      have hdvd := hz₀.dvd_of_pow_eq_one _ hpow1
      exact ((Nat.modEq_iff_dvd' hle).mpr hdvd).symm
  obtain ⟨hd_eq, hsh⟩ := eq_and_cyclicShift_of_block_modEq (p := p) hd₁ hd₂ hr₁ hprim₁ hr₂ hprim₂ i.val hmod
  exact ⟨hd_eq, i, hsh⟩

/-- **Fullness for Non-Shift Primitive Cyclic Simples (covers all `d₁ ≠ d₂`, hence
all `RC` and `CR` pairs with `d ≥ 2`, over any perfect field `k` and any prime `p`):** -/
theorem TcrisHom.unram_isFullOn_primitiveCyclic_of_not_shift
    {k : Type*} [Field k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p))
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p) (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (hInertia : ∀ g ∈ inertiaGroup (Gp p) (intQpBar p), ∃ γ : Γ, ψ γ = g)
    {d₁ d₂ : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (r₁ : Fin d₁ → ℕ) (hr₁ : ∀ j, r₁ j < p - 1) (hprim₁ : IsPrimitivePeriod hd₁ r₁) (u₁ : kˣ)
    (r₂ : Fin d₂ → ℕ) (hr₂ : ∀ j, r₂ j < p - 1) (hprim₂ : IsPrimitivePeriod hd₂ r₂) (u₂ : kˣ)
    (hnot : ¬ (d₁ = d₂ ∧ ∃ s : Fin d₂, ∀ j : Fin d₁, r₁ j = r₂ ⟨(j.val + s.val) % d₂, Nat.mod_lt _ hd₂⟩)) :
    TcrisHom.UnramIsFullOn (AcrisModUnramTarget (p := p) ι 1 ψ hfix)
      (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₁ hd₁ r₁ hr₁ u₁)
      (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₂ hd₂ r₂ hr₂ u₂) := by
  intro α hαG
  have hα0 : α = 0 := by
    by_contra hne
    exact hnot (TcrisHom.eq_and_cyclicShift_of_ne_zero_primitive (p := p) hperf ι ψ hfix hInertia
      hd₁ hd₂ r₁ hr₁ hprim₁ u₁ r₂ hr₂ hprim₂ u₂ α hαG hne)
  refine ⟨FLModule.Hom.zero _ _, ?_⟩
  rw [hα0]; ext t x; exact map_zero t.toLinearMap

/-- **Scalar Rigidity for Same-Weight Primitive Cyclic Simples:**
If `S₁ = cyclicSimpleWittModOne d r u₁` and `S₂ = cyclicSimpleWittModOne d r u₂` have the same
primitive weight tuple `r` and `hInertia` holds, then for any `Γ`-equivariant
`α : TcrisHom S₂ P →+ TcrisHom S₁ P`, there exists `λ : ResidueField OFlat` such that
`∀ t, Φ₁ (α t) = λ * Φ₂ t` and `λ ^ (p ^ d) * residue (ι u₂) = residue (ι u₁) * λ`. -/
lemma TcrisHom.exists_scalar_leadingTerm_sameWeight_primitive
    {k : Type*} [Field k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p))
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p) (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (hInertia : ∀ g ∈ inertiaGroup (Gp p) (intQpBar p), ∃ γ : Γ, ψ γ = g)
    {d : ℕ} (hd : 0 < d) (r : Fin d → ℕ) (hr : ∀ j, r j < p - 1) (hprim : IsPrimitivePeriod hd r)
    (u₁ u₂ : kˣ) {π : OFlat (p := p)} (hπ : π ^ (p ^ d - 1) = WittVector.constantCoeff (xi (p := p)))
    (Φ₁ : LeadingTermMap (p := p) hperf ι ψ hfix hd r hr u₁ π)
    (Φ₂ : LeadingTermMap (p := p) hperf ι ψ hfix hd r hr u₂ π)
    (α : TcrisHom (FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r hr u₂)
        (AcrisModUnramTarget (p := p) ι 1 ψ hfix) →+
      TcrisHom (FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r hr u₁)
        (AcrisModUnramTarget (p := p) ι 1 ψ hfix))
    (hαG : TcrisHom.UnramIsGaloisEquiv (AcrisModUnramTarget (p := p) ι 1 ψ hfix) α) :
    ∃ lam : IsLocalRing.ResidueField (OFlat (p := p)),
      (∀ t, Φ₁.toAddHom (α t) = lam * Φ₂.toAddHom t) ∧
      IsLocalRing.residue (OFlat (p := p)) (ι u₂.val) * lam ^ (p ^ d) =
        IsLocalRing.residue (OFlat (p := p)) (ι u₁.val) * lam := by
  classical
  have : Fact p.Prime := ⟨hp.out⟩
  obtain ⟨α₁, hα₁_ne, hα₁_pow, Ψ₁, hΨ₁⟩ := Φ₁.equivResSubfield hInertia hprim hπ
  obtain ⟨α₂, hα₂_ne, hα₂_pow, Ψ₂, hΨ₂⟩ := Φ₂.equivResSubfield hInertia hprim hπ
  let f : resSubfield p d →+ IsLocalRing.ResidueField (OFlat (p := p)) :=
    ((resSubfield p d).subtype.toAddMonoidHom.comp Ψ₁.toAddMonoidHom).comp
      (α.comp Ψ₂.symm.toAddMonoidHom)
  obtain ⟨hKd_ft, hKd_card⟩ := resSubfield_card (p := p) hd
  let _ : Fintype (resSubfield p d) := hKd_ft
  have hcard' : Fintype.card (resSubfield p d) = p ^ d := by
    rw [← Nat.card_eq_fintype_card]; exact hKd_card
  obtain ⟨c, hc_eq, _⟩ := exists_unique_pPoly_of_addHom_finiteSubfield (p := p) (resSubfield p d) hd hcard' f
  obtain ⟨z₀, hz₀⟩ := exists_isPrimitiveRoot_resSubfield (p := p) hd
  obtain ⟨gI, hgI_mem, r_g, hrg, hres_rg⟩ :=
    exists_inertia_fundamentalChar_eq (p := p) hd hπ z₀ hz₀.pow_eq_one
  obtain ⟨γ, hγ⟩ := hInertia gI hgI_mem
  set N0 := cyclicWeightNat p hd r ⟨0, hd⟩
  have hz₀_mem : z₀ ^ N0 ∈ resSubfield p d := by
    change (z₀ ^ N0) ^ (p ^ d) = z₀ ^ N0
    have h1 : 1 ≤ p ^ d := Nat.one_le_pow d p hp.out.pos
    calc (z₀ ^ N0) ^ (p ^ d) = (z₀ ^ (p ^ d)) ^ N0 := by rw [← pow_mul, mul_comm, pow_mul]
      _ = (z₀ ^ (p ^ d - 1) * z₀) ^ N0 := by rw [← pow_succ, Nat.sub_add_cancel h1]
      _ = z₀ ^ N0 := by rw [hz₀.pow_eq_one, one_mul]
  have hf_equiv : ∀ x : resSubfield p d, f (⟨z₀ ^ N0, hz₀_mem⟩ * x) = z₀ ^ N0 * f x := by
    intro x
    set t := Ψ₂.symm x
    have hΨ₂_gal : Ψ₂ (TcrisHom.galAction _ _ γ t) = ⟨z₀ ^ N0, hz₀_mem⟩ * x := by
      apply Subtype.ext
      change (Ψ₂ (TcrisHom.galAction _ _ γ t)).1 = z₀ ^ N0 * x.1
      rw [hΨ₂, Φ₂.galAction_inertia γ (hγ.symm ▸ hgI_mem) r_g (hγ.symm ▸ hrg) t, hres_rg]
      have hx : α₂⁻¹ * Φ₂.toAddHom t = x.1 := by
        rw [← hΨ₂]; exact congrArg Subtype.val (Ψ₂.apply_symm_apply x)
      rw [← hx]; ring
    have hΨ₁_gal : (Ψ₁ (TcrisHom.galAction _ _ γ (α t))).1 = z₀ ^ N0 * (Ψ₁ (α t)).1 := by
      rw [hΨ₁, Φ₁.galAction_inertia γ (hγ.symm ▸ hgI_mem) r_g (hγ.symm ▸ hrg) (α t), hres_rg, hΨ₁]; ring
    calc f (⟨z₀ ^ N0, hz₀_mem⟩ * x) = f (Ψ₂ (TcrisHom.galAction _ _ γ t)) := by rw [hΨ₂_gal]
      _ = (Ψ₁ (α (TcrisHom.galAction _ _ γ t))).1 := by simp [f, AddEquiv.symm_apply_apply]
      _ = (Ψ₁ (TcrisHom.galAction _ _ γ (α t))).1 := by rw [hαG γ t]
      _ = z₀ ^ N0 * (Ψ₁ (α t)).1 := hΨ₁_gal
      _ = z₀ ^ N0 * f x := rfl
  let fShift : resSubfield p d →+ IsLocalRing.ResidueField (OFlat (p := p)) :=
    { toFun := fun x => f (⟨z₀ ^ N0, hz₀_mem⟩ * x)
      map_zero' := by rw [mul_zero, map_zero]
      map_add' := fun x y => by rw [mul_add, map_add] }
  obtain ⟨_, _, hShift_uniq⟩ :=
    exists_unique_pPoly_of_addHom_finiteSubfield (p := p) (resSubfield p d) hd hcard' fShift
  have h1 : ∀ x : resSubfield p d, fShift x = ∑ j : Fin d, (c j * z₀ ^ (p ^ j.val * N0)) * x.1 ^ (p ^ j.val) :=
    fun x => by
      change f (⟨z₀ ^ N0, hz₀_mem⟩ * x) = _; rw [hc_eq]
      refine Finset.sum_congr rfl fun j _ => ?_
      change c j * (z₀ ^ N0 * x.1) ^ (p ^ j.val) = _
      rw [mul_pow, ← pow_mul, mul_comm N0 (p ^ j.val)]; ring
  have h2 : ∀ x : resSubfield p d, fShift x = ∑ j : Fin d, (c j * z₀ ^ N0) * x.1 ^ (p ^ j.val) :=
    fun x => by
      change f (⟨z₀ ^ N0, hz₀_mem⟩ * x) = _; rw [hf_equiv x, hc_eq x, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
  have hcoeff_eq := (hShift_uniq _ h1).trans (hShift_uniq _ h2).symm
  -- For every `j : Fin d` with `j.val ≠ 0`, `c j = 0` (by `IsPrimitivePeriod.eq_of_dvd_mul_pow_sub_one`).
  have hcj_zero : ∀ j : Fin d, j ≠ ⟨0, hd⟩ → c j = 0 := by
    intro j hj
    by_contra hcj_ne
    have hz_eq : z₀ ^ (p ^ j.val * N0) = z₀ ^ N0 := mul_left_cancel₀ hcj_ne (congrFun hcoeff_eq j)
    have hM_pos : 0 < p ^ d - 1 := by
      have h1' : 2 ≤ p ^ d := le_trans hp.out.two_le (by simpa using Nat.pow_le_pow_right hp.out.pos hd)
      omega
    have h1le : 1 ≤ p ^ j.val := Nat.one_le_pow j.val p hp.out.pos
    have hpow1 : z₀ ^ (N0 * (p ^ j.val - 1)) = 1 := by
      apply mul_right_cancel₀ (pow_ne_zero _ (hz₀.ne_zero (Nat.ne_of_gt hM_pos)))
      rw [one_mul, ← pow_add, ← mul_add_one, Nat.sub_add_cancel h1le, mul_comm, hz_eq]
    have hdvd : p ^ d - 1 ∣ N0 * (p ^ j.val - 1) := hz₀.dvd_of_pow_eq_one _ hpow1
    have hj_pos : 0 < j.val := Nat.pos_of_ne_zero fun h0 => hj (Fin.ext h0)
    have hj_eq_d : j.val = d :=
      IsPrimitivePeriod.eq_of_dvd_mul_pow_sub_one (p := p) hd hr hprim hj_pos (le_of_lt j.isLt) hdvd
    exact absurd hj_eq_d (_root_.ne_of_lt j.isLt)
  -- Hence `f x = c 0 * x.1` for all `x : resSubfield p d`, and `c 0 = f 1 ∈ resSubfield p d`.
  have hf_mul : ∀ x : resSubfield p d, f x = c ⟨0, hd⟩ * x.1 := fun x => by
    rw [hc_eq x, Finset.sum_eq_single ⟨0, hd⟩]
    · simp
    · intro j _ hj; rw [hcj_zero j hj, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hc0_pow : (c ⟨0, hd⟩) ^ (p ^ d) = c ⟨0, hd⟩ := by
    have h1 := hf_mul 1
    simp only [OneMemClass.coe_one, mul_one] at h1
    rw [← h1]
    exact (Ψ₁ (α (Ψ₂.symm 1))).2
  let lam : IsLocalRing.ResidueField (OFlat (p := p)) := α₁ * c ⟨0, hd⟩ * α₂⁻¹
  refine ⟨lam, fun t => ?_, ?_⟩
  · have ht := hf_mul (Ψ₂ t)
    have hL : f (Ψ₂ t) = α₁⁻¹ * Φ₁.toAddHom (α t) := by
      change (Ψ₁ (α (Ψ₂.symm (Ψ₂ t)))).1 = _
      rw [AddEquiv.symm_apply_apply, hΨ₁]
    rw [hL, hΨ₂] at ht
    have hmul := congrArg (α₁ * ·) ht
    dsimp only [lam]
    calc Φ₁.toAddHom (α t) = α₁ * (α₁⁻¹ * Φ₁.toAddHom (α t)) := by
          rw [← mul_assoc, mul_inv_cancel₀ hα₁_ne, one_mul]
      _ = α₁ * (c ⟨0, hd⟩ * (α₂⁻¹ * Φ₂.toAddHom t)) := hmul
      _ = (α₁ * c ⟨0, hd⟩ * α₂⁻¹) * Φ₂.toAddHom t := by ring
  · have h1 : 1 ≤ p ^ d := Nat.one_le_pow d p hp.out.pos
    have hα₁_pd : α₁ ^ (p ^ d) = IsLocalRing.residue (OFlat (p := p)) (ι u₁.val) * α₁ := by
      rw [← hα₁_pow, ← pow_succ, Nat.sub_add_cancel h1]
    have hα₂_pd : α₂ ^ (p ^ d) = IsLocalRing.residue (OFlat (p := p)) (ι u₂.val) * α₂ := by
      rw [← hα₂_pow, ← pow_succ, Nat.sub_add_cancel h1]
    dsimp only [lam]
    rw [mul_pow, mul_pow, inv_pow, hα₁_pd, hc0_pow, hα₂_pd, mul_inv]
    have hu₂_ne : IsLocalRing.residue (OFlat (p := p)) (ι u₂.val) ≠ 0 :=
      ((u₂.isUnit.map ι).map (IsLocalRing.residue (OFlat (p := p)))).ne_zero
    field_simp [hu₂_ne, hα₂_ne]

/-- **Fullness for Same-Weight Primitive Cyclic Simples over any Finite Field `k`:** -/
theorem TcrisHom.unram_isFullOn_primitiveCyclic_sameWeight_finite
    {k : Type*} [Field k] [CharP k p] [Fintype k]
    (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p))
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p)
    (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (hψ_K0 : ∀ g : Gp p, (∀ x : k, g • ι x = ι x) → g ∈ Set.range ψ)
    {d : ℕ} (hd : 0 < d) (r : Fin d → ℕ) (hr : ∀ j, r j < p - 1) (hprim : IsPrimitivePeriod hd r)
    (u₁ u₂ : kˣ) :
    TcrisHom.UnramIsFullOn (AcrisModUnramTarget (p := p) ι 1 ψ hfix)
      (FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r hr u₁)
      (FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r hr u₂) := by
  classical
  have : Fact p.Prime := ⟨hp.out⟩
  have hInertia : ∀ g ∈ inertiaGroup (Gp p) (intQpBar p), ∃ γ : Γ, ψ γ = g :=
    fun g hg => hψ_K0 g (inertia_fixes_oflat_of_finite_field ι hg)
  obtain ⟨π, hπ⟩ := exists_oflat_root_xi (p := p) hd
  obtain ⟨Φ₁⟩ := exists_leadingTermMap_cyclicSimpleWittModOne (p := p) hperf ι ψ hfix hd r hr u₁ hπ
  obtain ⟨Φ₂⟩ := exists_leadingTermMap_cyclicSimpleWittModOne (p := p) hperf ι ψ hfix hd r hr u₂ hπ
  intro α hαG
  obtain ⟨lam, hlam, hlam_eq⟩ :=
    TcrisHom.exists_scalar_leadingTerm_sameWeight_primitive (p := p) hperf ι ψ hfix hInertia
      hd r hr hprim u₁ u₂ hπ Φ₁ Φ₂ α hαG
  -- Show `lam ^ (p ^ f) = lam` using `g₀ = frobG ^ f ∈ G_{K_0}`.
  obtain ⟨fP, _, hcard⟩ := FiniteField.card k p
  let f : ℕ := fP.val
  have hf : 0 < f := fP.pos
  obtain ⟨frobG, hfrobG_frob⟩ := (isLocalGalois_padic (p := p)).frobenius_spec.1
  have hfrobG : IsFrob (intQpBar p) p frobG := by simpa [Selmer.residueCard_padic] using hfrobG_frob
  let g₀ : Gp p := frobG ^ f
  have hg₀_fix : ∀ x : k, g₀ • ι x = ι x := fun x => by
    rw [isFrob_pow_smul_oflat_of_finite_field ι hfrobG f x, ← hcard, FiniteField.pow_card x]
  obtain ⟨γ₀, hγ₀⟩ := hψ_K0 g₀ hg₀_fix
  obtain ⟨uξA, huξA, _⟩ := exists_unit_ainf_smul_xi (p := p) (ψ γ₀)
  obtain ⟨r_g, hrg⟩ := exists_unit_smul_root_xi (p := p) hd hπ (ψ γ₀)
  have hnt := TcrisHom.nontrivial_cyclicSimpleWittModOne (p := p) hperf ι ψ hfix d hd r hr u₂
  obtain ⟨t₀, ht₀_ne⟩ := exists_ne (0 : TcrisHom (FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r hr u₂)
    (AcrisModUnramTarget (p := p) ι 1 ψ hfix))
  have hΦ₂t₀_ne : Φ₂.toAddHom t₀ ≠ 0 := fun h0 => ht₀_ne (Φ₂.injective (h0.trans (map_zero _).symm))
  set C := (IsLocalRing.residue (OFlat (p := p)) (WittVector.constantCoeff uξA.val)) ^ (r ⟨0, hd⟩) *
    (IsLocalRing.residue (OFlat (p := p)) r_g.val) ^ (cyclicWeightNat p hd r ⟨0, hd⟩)
  have hC_ne : C ≠ 0 := mul_ne_zero
    (pow_ne_zero _ (((uξA.isUnit.map (WittVector.constantCoeff (p := p))).map
      (IsLocalRing.residue (OFlat (p := p)))).ne_zero))
    (pow_ne_zero _ ((r_g.isUnit.map (IsLocalRing.residue (OFlat (p := p)))).ne_zero))
  have hgal_eq : C * (lam ^ (p ^ f) * (Φ₂.toAddHom t₀) ^ (p ^ f)) =
      C * (lam * (Φ₂.toAddHom t₀) ^ (p ^ f)) := by
    have h1 := Φ₁.galAction_isFrob_pow hfrobG f γ₀ hγ₀ uξA huξA r_g hrg (α t₀)
    have h2 := Φ₂.galAction_isFrob_pow hfrobG f γ₀ hγ₀ uξA huξA r_g hrg t₀
    have h3 : Φ₁.toAddHom (TcrisHom.galAction _ _ γ₀ (α t₀)) = Φ₁.toAddHom (α (TcrisHom.galAction _ _ γ₀ t₀)) := by
      rw [hαG γ₀ t₀]
    rw [h1, hlam t₀, mul_pow] at h3
    rw [hlam (TcrisHom.galAction _ _ γ₀ t₀), h2] at h3
    dsimp only [C]; linear_combination h3
  have hlam_pf : lam ^ (p ^ f) = lam :=
    mul_right_cancel₀ (pow_ne_zero (p ^ f) hΦ₂t₀_ne) (mul_left_cancel₀ hC_ne hgal_eq)
  -- Since `res(ι k) ⊆ resSubfield p f` has cardinality `p ^ f = card (resSubfield p f)`, `lam ∈ range (res ∘ ι)`.
  obtain ⟨hKf_ft, hKf_card⟩ := resSubfield_card (p := p) hf
  let _ : Fintype (resSubfield p f) := hKf_ft
  let toKf : k → resSubfield p f := fun x =>
    ⟨IsLocalRing.residue (OFlat (p := p)) (ι x), by
      change (IsLocalRing.residue (OFlat (p := p)) (ι x)) ^ (p ^ f) = _
      rw [← map_pow, ← map_pow, ← hcard, FiniteField.pow_card x]⟩
  have htoKf_inj : Function.Injective toKf := fun x₁ x₂ h =>
    ((IsLocalRing.residue (OFlat (p := p))).comp ι).injective (congrArg Subtype.val h)
  have htoKf_surj : Function.Surjective toKf :=
    (Fintype.bijective_iff_injective_and_card toKf).mpr
      ⟨htoKf_inj, by rw [hcard, ← Nat.card_eq_fintype_card, hKf_card]⟩ |>.2
  obtain ⟨a, ha_eq⟩ := htoKf_surj ⟨lam, hlam_pf⟩
  have ha_res : IsLocalRing.residue (OFlat (p := p)) (ι a) = lam := congrArg Subtype.val ha_eq
  have ha_pow : u₂.val * a ^ (p ^ d) = u₁.val * a := by
    apply ((IsLocalRing.residue (OFlat (p := p))).comp ι).injective
    simp only [RingHom.comp_apply, map_mul, map_pow, ha_res]
    exact hlam_eq
  refine ⟨FLModule.cyclicSimpleWittModOne_scaleHom (p := p) k hperf hd r hr u₁ u₂ a ha_pow, ?_⟩
  ext t x
  have hmap : TcrisHom.map (AcrisModUnramTarget (p := p) ι 1 ψ hfix)
      (FLModule.cyclicSimpleWittModOne_scaleHom (p := p) k hperf hd r hr u₁ u₂ a ha_pow) t = α t :=
    Φ₁.injective (by rw [Φ₁.map_scaleHom Φ₂ a ha_pow t, ha_res, hlam t])
  exact congrArg (fun f : TcrisHom _ _ => f.toLinearMap x) hmap

/-- **Fullness for Same-Weight Primitive Cyclic Simples over any `[IsAlgClosed k]`:** -/
theorem TcrisHom.unram_isFullOn_primitiveCyclic_sameWeight_isAlgClosed
    (k : Type*) [Field k] [CharP k p] [IsAlgClosed k]
    (ι : k →+* OFlat (p := p))
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p)
    (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (hInertia : ∀ g ∈ inertiaGroup (Gp p) (intQpBar p), ∃ γ : Γ, ψ γ = g)
    {d : ℕ} (hd : 0 < d) (r : Fin d → ℕ) (hr : ∀ j, r j < p - 1) (hprim : IsPrimitivePeriod hd r)
    (u₁ u₂ : kˣ) :
    TcrisHom.UnramIsFullOn (AcrisModUnramTarget (p := p) ι 1 ψ hfix)
      (FLModule.cyclicSimpleWittModOne (p := p) k (frobenius_surjective_of_isAlgClosed (p := p) k) d hd r hr u₁)
      (FLModule.cyclicSimpleWittModOne (p := p) k (frobenius_surjective_of_isAlgClosed (p := p) k) d hd r hr u₂) := by
  classical
  have : Fact p.Prime := ⟨hp.out⟩
  let hperf := frobenius_surjective_of_isAlgClosed (p := p) k
  obtain ⟨π, hπ⟩ := exists_oflat_root_xi (p := p) hd
  obtain ⟨Φ₁⟩ := exists_leadingTermMap_cyclicSimpleWittModOne (p := p) hperf ι ψ hfix hd r hr u₁ hπ
  obtain ⟨Φ₂⟩ := exists_leadingTermMap_cyclicSimpleWittModOne (p := p) hperf ι ψ hfix hd r hr u₂ hπ
  intro α hαG
  obtain ⟨lam, hlam, hlam_eq⟩ :=
    TcrisHom.exists_scalar_leadingTerm_sameWeight_primitive (p := p) hperf ι ψ hfix hInertia
      hd r hr hprim u₁ u₂ hπ Φ₁ Φ₂ α hαG
  -- Over `[IsAlgClosed k]`, `X^(p^d) - (u₁ / u₂) * X` splits completely over `k` into `p^d` distinct roots,
  -- so every root `lam` in `ResidueField OFlat` lies in `range (res ∘ ι)`.
  let resMap : k →+* IsLocalRing.ResidueField (OFlat (p := p)) :=
    (IsLocalRing.residue (OFlat (p := p))).comp ι
  let P_k : Polynomial k := Polynomial.X ^ (p ^ d) - Polynomial.C (u₂.inv * u₁.val) * Polynomial.X
  have hpd_gt : 1 < p ^ d := one_lt_pow₀ hp.out.one_lt (by omega)
  have hPk_deg : P_k.natDegree = p ^ d := by
    have hlt : (Polynomial.C (u₂.inv * u₁.val) * Polynomial.X : Polynomial k).natDegree <
        (Polynomial.X ^ (p ^ d) : Polynomial k).natDegree := by
      have h1 : (Polynomial.C (u₂.inv * u₁.val) * Polynomial.X : Polynomial k).natDegree ≤ 1 := by
        refine le_trans Polynomial.natDegree_mul_le ?_
        rw [Polynomial.natDegree_C, Polynomial.natDegree_X]
      rw [Polynomial.natDegree_X_pow]; omega
    exact (Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt).trans (Polynomial.natDegree_X_pow _)
  have hPk_sep : P_k.Separable := by
    rw [Polynomial.Separable]
    have hderiv : Polynomial.derivative P_k = -Polynomial.C (u₂.inv * u₁.val) := by
      simp only [P_k, map_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C_mul_X]
      have hcast : ((p ^ d : ℕ) : k) = 0 := by
        rw [Nat.cast_pow, CharP.cast_eq_zero k p, zero_pow (by omega)]
      rw [hcast, map_zero, zero_mul, zero_sub]
    rw [hderiv]
    have hu_ne : -(u₂.inv * u₁.val) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero u₂⁻¹.ne_zero u₁.ne_zero)
    have huC : IsUnit (-Polynomial.C (u₂.inv * u₁.val)) := by
      rw [← map_neg]; exact (isUnit_iff_ne_zero.mpr hu_ne).map Polynomial.C
    obtain ⟨cU, hcU⟩ := huC
    rw [← hcU]
    exact ⟨0, cU⁻¹.val, by simp⟩
  have hPk_card : P_k.roots.toFinset.card = p ^ d := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hPk_sep),
      (Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits P_k)).symm, hPk_deg]
  let P_F : Polynomial (IsLocalRing.ResidueField (OFlat (p := p))) := P_k.map resMap
  have hPF_ne : P_F ≠ 0 := Polynomial.map_ne_zero (Polynomial.Separable.ne_zero hPk_sep)
  have hPF_card_le : P_F.roots.toFinset.card ≤ p ^ d := by
    calc P_F.roots.toFinset.card ≤ P_F.roots.card := Multiset.toFinset_card_le _
      _ ≤ P_F.natDegree := Polynomial.card_roots' P_F
      _ = P_k.natDegree := Polynomial.natDegree_map_eq_of_injective resMap.injective _
      _ = p ^ d := hPk_deg
  have himg_sub : P_k.roots.toFinset.image resMap ⊆ P_F.roots.toFinset := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨a, ha, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hPF_ne, Polynomial.IsRoot.def,
      Polynomial.eval_map, Polynomial.eval₂_hom]
    have ha_root := (Polynomial.mem_roots (Polynomial.Separable.ne_zero hPk_sep)).mp (Multiset.mem_toFinset.mp ha)
    rw [ha_root, map_zero]
  have himg_eq : P_k.roots.toFinset.image resMap = P_F.roots.toFinset :=
    Finset.eq_of_subset_of_card_le himg_sub
      (by rw [Finset.card_image_of_injective _ resMap.injective, hPk_card]; exact hPF_card_le)
  have hlam_mem : lam ∈ P_F.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hPF_ne, Polynomial.IsRoot.def]
    simp only [P_F, P_k, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C, sub_eq_zero]
    have hu₂_ne : resMap u₂.val ≠ 0 := (u₂.isUnit.map resMap).ne_zero
    apply mul_left_cancel₀ hu₂_ne
    calc resMap u₂.val * lam ^ (p ^ d) = resMap u₁.val * lam := hlam_eq
      _ = (resMap u₂.val * resMap u₂.inv) * (resMap u₁.val * lam) := by rw [← map_mul, u₂.val_inv, map_one, one_mul]
      _ = resMap u₂.val * (resMap (u₂.inv * u₁.val) * lam) := by rw [map_mul]; ring
  rw [← himg_eq] at hlam_mem
  rcases Finset.mem_image.mp hlam_mem with ⟨a, _, ha_res⟩
  have ha_pow : u₂.val * a ^ (p ^ d) = u₁.val * a := by
    apply resMap.injective
    simp only [map_mul, map_pow, ha_res]
    exact hlam_eq
  refine ⟨FLModule.cyclicSimpleWittModOne_scaleHom (p := p) k hperf hd r hr u₁ u₂ a ha_pow, ?_⟩
  ext t x
  have hmap : TcrisHom.map (AcrisModUnramTarget (p := p) ι 1 ψ hfix)
      (FLModule.cyclicSimpleWittModOne_scaleHom (p := p) k hperf hd r hr u₁ u₂ a ha_pow) t = α t :=
    Φ₁.injective (by
      rw [Φ₁.map_scaleHom Φ₂ a ha_pow t]
      change resMap a * Φ₂.toAddHom t = Φ₁.toAddHom (α t)
      rw [ha_res, hlam t])
  exact congrArg (fun f : TcrisHom _ _ => f.toLinearMap x) hmap

/-- **`hFull_CC` over any Finite Field `k` (all Primitive Cyclic Simples,
all `d₁, d₂ ≥ 1`, all Primitive Weights `r₁, r₂ < p - 1`, all Units `u₁, u₂`, any Prime `p`):** -/
theorem TcrisHom.unram_isFullOn_primitiveCyclic_finite
    {k : Type*} [Field k] [CharP k p] [Fintype k]
    (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p))
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p)
    (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (hψ_K0 : ∀ g : Gp p, (∀ x : k, g • ι x = ι x) → g ∈ Set.range ψ)
    {d₁ d₂ : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (r₁ : Fin d₁ → ℕ) (hr₁ : ∀ j, r₁ j < p - 1) (hprim₁ : IsPrimitivePeriod hd₁ r₁) (u₁ : kˣ)
    (r₂ : Fin d₂ → ℕ) (hr₂ : ∀ j, r₂ j < p - 1) (hprim₂ : IsPrimitivePeriod hd₂ r₂) (u₂ : kˣ) :
    TcrisHom.UnramIsFullOn (AcrisModUnramTarget (p := p) ι 1 ψ hfix)
      (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₁ hd₁ r₁ hr₁ u₁)
      (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₂ hd₂ r₂ hr₂ u₂) := by
  have hInertia : ∀ g ∈ inertiaGroup (Gp p) (intQpBar p), ∃ γ : Γ, ψ γ = g :=
    fun g hg => hψ_K0 g (inertia_fixes_oflat_of_finite_field ι hg)
  by_cases hsh : d₁ = d₂ ∧ ∃ s : Fin d₂, ∀ j : Fin d₁, r₁ j = r₂ ⟨(j.val + s.val) % d₂, Nat.mod_lt _ hd₂⟩
  · rcases hsh with ⟨rfl, s, hshift⟩
    let iso₂ := FLModule.cyclicSimpleWittModOne_shift_iso (p := p) k hperf hd₁ r₁ r₂ hr₁ hr₂ s hshift u₂
    let iso₂_symm : FLModule.Iso
        (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₁ hd₁ r₂ hr₂ u₂)
        (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₁ hd₁ r₁ hr₁ (u₂ ^ (p ^ s.val))) :=
      ⟨iso₂.inv, iso₂.hom, iso₂.inv_hom, iso₂.hom_inv⟩
    let iso₁_id : FLModule.Iso
        (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₁ hd₁ r₁ hr₁ u₁)
        (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₁ hd₁ r₁ hr₁ u₁) :=
      ⟨FLModule.Hom.id _, FLModule.Hom.id _, FLModule.Hom.ext (fun _ => rfl), FLModule.Hom.ext (fun _ => rfl)⟩
    exact TcrisHom.unram_isFullOn_of_iso _ iso₁_id iso₂_symm
      (TcrisHom.unram_isFullOn_primitiveCyclic_sameWeight_finite (p := p) hperf ι ψ hfix hψ_K0
        hd₁ r₁ hr₁ hprim₁ u₁ (u₂ ^ (p ^ s.val)))
  · exact TcrisHom.unram_isFullOn_primitiveCyclic_of_not_shift (p := p) hperf ι ψ hfix hInertia
      hd₁ hd₂ r₁ hr₁ hprim₁ u₁ r₂ hr₂ hprim₂ u₂ hsh

/-- **`hFull_CC` over any Algebraically Closed Field `[IsAlgClosed k]`
(all Primitive Cyclic Simples, all `d₁, d₂ ≥ 1`, any Prime `p`, assuming `hfix` and `hInertia`):** -/
theorem TcrisHom.unram_isFullOn_primitiveCyclic_isAlgClosed
    (k : Type*) [Field k] [CharP k p] [IsAlgClosed k]
    (ι : k →+* OFlat (p := p))
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p)
    (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (hInertia : ∀ g ∈ inertiaGroup (Gp p) (intQpBar p), ∃ γ : Γ, ψ γ = g)
    {d₁ d₂ : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (r₁ : Fin d₁ → ℕ) (hr₁ : ∀ j, r₁ j < p - 1) (hprim₁ : IsPrimitivePeriod hd₁ r₁) (u₁ : kˣ)
    (r₂ : Fin d₂ → ℕ) (hr₂ : ∀ j, r₂ j < p - 1) (hprim₂ : IsPrimitivePeriod hd₂ r₂) (u₂ : kˣ) :
    TcrisHom.UnramIsFullOn (AcrisModUnramTarget (p := p) ι 1 ψ hfix)
      (FLModule.cyclicSimpleWittModOne (p := p) k (frobenius_surjective_of_isAlgClosed (p := p) k) d₁ hd₁ r₁ hr₁ u₁)
      (FLModule.cyclicSimpleWittModOne (p := p) k (frobenius_surjective_of_isAlgClosed (p := p) k) d₂ hd₂ r₂ hr₂ u₂) := by
  let hperf := frobenius_surjective_of_isAlgClosed (p := p) k
  by_cases hsh : d₁ = d₂ ∧ ∃ s : Fin d₂, ∀ j : Fin d₁, r₁ j = r₂ ⟨(j.val + s.val) % d₂, Nat.mod_lt _ hd₂⟩
  · rcases hsh with ⟨rfl, s, hshift⟩
    let iso₂ := FLModule.cyclicSimpleWittModOne_shift_iso (p := p) k hperf hd₁ r₁ r₂ hr₁ hr₂ s hshift u₂
    let iso₂_symm : FLModule.Iso
        (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₁ hd₁ r₂ hr₂ u₂)
        (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₁ hd₁ r₁ hr₁ (u₂ ^ (p ^ s.val))) :=
      ⟨iso₂.inv, iso₂.hom, iso₂.inv_hom, iso₂.hom_inv⟩
    let iso₁_id : FLModule.Iso
        (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₁ hd₁ r₁ hr₁ u₁)
        (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₁ hd₁ r₁ hr₁ u₁) :=
      ⟨FLModule.Hom.id _, FLModule.Hom.id _, FLModule.Hom.ext (fun _ => rfl), FLModule.Hom.ext (fun _ => rfl)⟩
    exact TcrisHom.unram_isFullOn_of_iso _ iso₁_id iso₂_symm
      (TcrisHom.unram_isFullOn_primitiveCyclic_sameWeight_isAlgClosed (p := p) k ι ψ hfix hInertia
        hd₁ r₁ hr₁ hprim₁ u₁ (u₂ ^ (p ^ s.val)))
  · exact TcrisHom.unram_isFullOn_primitiveCyclic_of_not_shift (p := p) hperf ι ψ hfix hInertia
      hd₁ hd₂ r₁ hr₁ hprim₁ u₁ r₂ hr₂ hprim₂ u₂ hsh

/-- **`hFull_RC` over any Finite Field `k` (all `r₁ < p - 1`, all Primitive
`cyclicSimpleWittModOne`, any Prime `p`):** -/
theorem TcrisHom.unram_isFullOn_RC_finite
    {k : Type*} [Field k] [CharP k p] [Fintype k]
    (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p))
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p)
    (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (hψ_K0 : ∀ g : Gp p, (∀ x : k, g • ι x = ι x) → g ∈ Set.range ψ)
    (r₁ : ℕ) (hr₁ : r₁ < p - 1) (u₁ : (@WittMod p ⟨hp.out⟩ k _ 1)ˣ)
    {d₂ : ℕ} (hd₂ : 0 < d₂) (r₂ : Fin d₂ → ℕ) (hr₂ : ∀ j, r₂ j < p - 1)
    (hprim₂ : IsPrimitivePeriod hd₂ r₂) (u₂ : kˣ) :
    letI : Fact p.Prime := ⟨hp.out⟩
    TcrisHom.UnramIsFullOn (AcrisModUnramTarget (p := p) ι 1 ψ hfix)
      (FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p r₁ hr₁ u₁)
      (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₂ hd₂ r₂ hr₂ u₂) := by
  have : Fact p.Prime := ⟨hp.out⟩
  let iso₁ := FLModule.rankOneUnit_iso_cyclicSimpleWittModOne (p := p) hperf r₁ hr₁ u₁
  let iso₂_id : FLModule.Iso
      (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₂ hd₂ r₂ hr₂ u₂)
      (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₂ hd₂ r₂ hr₂ u₂) :=
    ⟨FLModule.Hom.id _, FLModule.Hom.id _, FLModule.Hom.ext (fun _ => rfl), FLModule.Hom.ext (fun _ => rfl)⟩
  exact TcrisHom.unram_isFullOn_of_iso _ iso₁ iso₂_id
    (TcrisHom.unram_isFullOn_primitiveCyclic_finite (p := p) hperf ι ψ hfix hψ_K0
      (by omega : 0 < 1) hd₂ (fun _ => r₁) (fun _ => hr₁) (isPrimitivePeriod_one _) _
      r₂ hr₂ hprim₂ u₂)

/-- **`hFull_CR` over any Finite Field `k` (all Primitive
`cyclicSimpleWittModOne`, all `r₂ < p - 1`, any Prime `p`):** -/
theorem TcrisHom.unram_isFullOn_CR_finite
    {k : Type*} [Field k] [CharP k p] [Fintype k]
    (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p))
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p)
    (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (hψ_K0 : ∀ g : Gp p, (∀ x : k, g • ι x = ι x) → g ∈ Set.range ψ)
    {d₁ : ℕ} (hd₁ : 0 < d₁) (r₁ : Fin d₁ → ℕ) (hr₁ : ∀ j, r₁ j < p - 1)
    (hprim₁ : IsPrimitivePeriod hd₁ r₁) (u₁ : kˣ)
    (r₂ : ℕ) (hr₂ : r₂ < p - 1) (u₂ : (@WittMod p ⟨hp.out⟩ k _ 1)ˣ) :
    letI : Fact p.Prime := ⟨hp.out⟩
    TcrisHom.UnramIsFullOn (AcrisModUnramTarget (p := p) ι 1 ψ hfix)
      (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₁ hd₁ r₁ hr₁ u₁)
      (FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p r₂ hr₂ u₂) := by
  have : Fact p.Prime := ⟨hp.out⟩
  let iso₁_id : FLModule.Iso
      (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₁ hd₁ r₁ hr₁ u₁)
      (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₁ hd₁ r₁ hr₁ u₁) :=
    ⟨FLModule.Hom.id _, FLModule.Hom.id _, FLModule.Hom.ext (fun _ => rfl), FLModule.Hom.ext (fun _ => rfl)⟩
  let iso₂ := FLModule.rankOneUnit_iso_cyclicSimpleWittModOne (p := p) hperf r₂ hr₂ u₂
  exact TcrisHom.unram_isFullOn_of_iso _ iso₁_id iso₂
    (TcrisHom.unram_isFullOn_primitiveCyclic_finite (p := p) hperf ι ψ hfix hψ_K0
      hd₁ (by omega : 0 < 1) r₁ hr₁ hprim₁ u₁
      (fun _ => r₂) (fun _ => hr₂) (isPrimitivePeriod_one _) _)

/-- **`hFull_RC` over any `[IsAlgClosed k]` (assuming `hfix` and `hInertia`):** -/
theorem TcrisHom.unram_isFullOn_RC_isAlgClosed
    (k : Type*) [Field k] [CharP k p] [IsAlgClosed k]
    (ι : k →+* OFlat (p := p))
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p)
    (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (hInertia : ∀ g ∈ inertiaGroup (Gp p) (intQpBar p), ∃ γ : Γ, ψ γ = g)
    (r₁ : ℕ) (hr₁ : r₁ < p - 1) (u₁ : (@WittMod p ⟨hp.out⟩ k _ 1)ˣ)
    {d₂ : ℕ} (hd₂ : 0 < d₂) (r₂ : Fin d₂ → ℕ) (hr₂ : ∀ j, r₂ j < p - 1)
    (hprim₂ : IsPrimitivePeriod hd₂ r₂) (u₂ : kˣ) :
    letI : Fact p.Prime := ⟨hp.out⟩
    TcrisHom.UnramIsFullOn (AcrisModUnramTarget (p := p) ι 1 ψ hfix)
      (FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p r₁ hr₁ u₁)
      (FLModule.cyclicSimpleWittModOne (p := p) k (frobenius_surjective_of_isAlgClosed (p := p) k) d₂ hd₂ r₂ hr₂ u₂) := by
  have : Fact p.Prime := ⟨hp.out⟩
  let hperf := frobenius_surjective_of_isAlgClosed (p := p) k
  let iso₁ := FLModule.rankOneUnit_iso_cyclicSimpleWittModOne (p := p) hperf r₁ hr₁ u₁
  let iso₂_id : FLModule.Iso
      (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₂ hd₂ r₂ hr₂ u₂)
      (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₂ hd₂ r₂ hr₂ u₂) :=
    ⟨FLModule.Hom.id _, FLModule.Hom.id _, FLModule.Hom.ext (fun _ => rfl), FLModule.Hom.ext (fun _ => rfl)⟩
  exact TcrisHom.unram_isFullOn_of_iso _ iso₁ iso₂_id
    (TcrisHom.unram_isFullOn_primitiveCyclic_isAlgClosed (p := p) k ι ψ hfix hInertia
      (by omega : 0 < 1) hd₂ (fun _ => r₁) (fun _ => hr₁) (isPrimitivePeriod_one _) _
      r₂ hr₂ hprim₂ u₂)

/-- **`hFull_CR` over any `[IsAlgClosed k]` (assuming `hfix` and `hInertia`):** -/
theorem TcrisHom.unram_isFullOn_CR_isAlgClosed
    (k : Type*) [Field k] [CharP k p] [IsAlgClosed k]
    (ι : k →+* OFlat (p := p))
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p)
    (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (hInertia : ∀ g ∈ inertiaGroup (Gp p) (intQpBar p), ∃ γ : Γ, ψ γ = g)
    {d₁ : ℕ} (hd₁ : 0 < d₁) (r₁ : Fin d₁ → ℕ) (hr₁ : ∀ j, r₁ j < p - 1)
    (hprim₁ : IsPrimitivePeriod hd₁ r₁) (u₁ : kˣ)
    (r₂ : ℕ) (hr₂ : r₂ < p - 1) (u₂ : (@WittMod p ⟨hp.out⟩ k _ 1)ˣ) :
    letI : Fact p.Prime := ⟨hp.out⟩
    TcrisHom.UnramIsFullOn (AcrisModUnramTarget (p := p) ι 1 ψ hfix)
      (FLModule.cyclicSimpleWittModOne (p := p) k (frobenius_surjective_of_isAlgClosed (p := p) k) d₁ hd₁ r₁ hr₁ u₁)
      (FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p r₂ hr₂ u₂) := by
  have : Fact p.Prime := ⟨hp.out⟩
  let hperf := frobenius_surjective_of_isAlgClosed (p := p) k
  let iso₁_id : FLModule.Iso
      (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₁ hd₁ r₁ hr₁ u₁)
      (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₁ hd₁ r₁ hr₁ u₁) :=
    ⟨FLModule.Hom.id _, FLModule.Hom.id _, FLModule.Hom.ext (fun _ => rfl), FLModule.Hom.ext (fun _ => rfl)⟩
  let iso₂ := FLModule.rankOneUnit_iso_cyclicSimpleWittModOne (p := p) hperf r₂ hr₂ u₂
  exact TcrisHom.unram_isFullOn_of_iso _ iso₁_id iso₂
    (TcrisHom.unram_isFullOn_primitiveCyclic_isAlgClosed (p := p) k ι ψ hfix hInertia
      hd₁ (by omega : 0 < 1) r₁ hr₁ hprim₁ u₁
      (fun _ => r₂) (fun _ => hr₂) (isPrimitivePeriod_one _) _)

end PrimitiveCyclicFullness

/-! ============================================================================================
## Section 3: Mixed-Weight `UnramExt1Injective` (`hExt1_RC`, `hExt1_CR`, `hExt1_CC`)
============================================================================================ -/

section MixedWeightExt1

variable {p : ℕ} [hp : ThePrime p]

/-- Helper: construct a splitting `σ : FLModule.Hom (rankOneUnit s u) E` of `S : StrictShortExact A E (rankOneUnit s u)`
from a single fixed lift `e₀ ∈ E.fil s` with `S.π e₀ = 1` and `E.divFrob s e₀ = u • e₀`. -/
private lemma rankOneUnit_splitOfFixed_local
    {k : Type*} [Field k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    {s : ℕ} (hs : s < p - 1) (u : (@WittMod p ⟨hp.out⟩ k _ 1)ˣ)
    {A E : FLModule (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p}
    (S : FLModule.StrictShortExact A E
      (FLModule.rankOneUnit (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p s hs u))
    (e₀ : E.Carrier) (he₀_fil : e₀ ∈ E.fil s) (he₀_π : S.π.toLinearMap e₀ = 1)
    (he₀_fix : E.divFrob s ⟨e₀, he₀_fil⟩ = u.val • e₀) :
    ∃ σ : FLModule.Hom
      (FLModule.rankOneUnit (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p s hs u) E,
      FLModule.Hom.comp S.π σ = FLModule.Hom.id _ := by
  have : Fact p.Prime := ⟨hp.out⟩
  let eq1 := WittMod.equivModOne p hperf
  let M := FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p s hs u
  have hp_smul_E : ∀ x : E.Carrier, p • x = 0 := fun x => by
    rw [← Nat.cast_smul_eq_nsmul (WittMod p k 1)]
    have hp0 : (p : WittMod p k 1) = 0 := by
      apply eq1.injective; rw [map_natCast, map_zero, CharP.cast_eq_zero k p]
    rw [hp0, zero_smul]
  refine ⟨{
    toLinearMap :=
      { toFun := fun c => c • e₀
        map_add' := fun c₁ c₂ => add_smul c₁ c₂ e₀
        map_smul' := fun c₁ c₂ => mul_smul c₁ c₂ e₀ }
    map_fil := fun i => by
      rintro _ ⟨c, hc, rfl⟩
      by_cases hi : i ≤ s
      · exact Submodule.smul_mem _ c (E.fil_antitone hi he₀_fil)
      · have hc0 : c = 0 := by simpa [M, FLModule.rankOneUnit, hi] using hc
        change c • e₀ ∈ E.fil i
        rw [hc0, zero_smul]; exact Submodule.zero_mem _
    comm_divFrob := fun i x => by
      by_cases hi : i ≤ s
      · by_cases heq : i = s
        · subst heq
          have hsub : (⟨x.1 • e₀, Submodule.smul_mem _ x.1 (E.fil_antitone le_rfl he₀_fil)⟩ : E.fil i) =
              x.1 • ⟨e₀, he₀_fil⟩ := Subtype.ext rfl
          change (M.divFrob i x) • e₀ = E.divFrob i ⟨x.1 • e₀, _⟩
          rw [hsub, map_smulₛₗ, he₀_fix]
          simp only [M, FLModule.rankOneUnit, le_refl, dite_true, LinearMap.coe_mk, AddHom.coe_mk,
            Nat.sub_self, pow_zero, one_smul]
          rw [mul_smul, smul_comm]
        · have hlt : i < s := by omega
          have hpos : 0 < s - i := by omega
          change (M.divFrob i x) • e₀ = E.divFrob i ⟨x.1 • e₀, _⟩
          have hL : (M.divFrob i x) • e₀ = 0 := by
            simp only [M, FLModule.rankOneUnit, hi, dite_true, LinearMap.coe_mk, AddHom.coe_mk]
            rw [smul_assoc]
            have hpow : p ^ (s - i) = p * p ^ (s - i - 1) := by
              rw [← _root_.pow_succ', Nat.sub_add_cancel hpos]
            rw [hpow, mul_nsmul', hp_smul_E]
          have hR : E.divFrob i ⟨x.1 • e₀, Submodule.smul_mem _ x.1 (E.fil_antitone hi he₀_fil)⟩ = 0 := by
            have hmem1 : x.1 • e₀ ∈ E.fil (i + 1) :=
              Submodule.smul_mem _ x.1 (E.fil_antitone (by omega) he₀_fil)
            have hsucc := E.divFrob_succ i ⟨x.1 • e₀, hmem1⟩
            have hsub : (⟨x.1 • e₀, E.fil_antitone (Nat.le_succ i) hmem1⟩ : E.fil i) =
                ⟨x.1 • e₀, Submodule.smul_mem _ x.1 (E.fil_antitone hi he₀_fil)⟩ := Subtype.ext rfl
            rw [hsub, hp_smul_E] at hsucc
            exact hsucc
          rw [hL, hR]
      · have hx0 : x.1 = 0 := by simpa [M, FLModule.rankOneUnit, hi] using x.2
        change (M.divFrob i x) • e₀ = E.divFrob i ⟨x.1 • e₀, _⟩
        have hx_mem : x.1 • e₀ ∈ E.fil i := by rw [hx0, zero_smul]; exact Submodule.zero_mem _
        have hsub' : (⟨x.1 • e₀, hx_mem⟩ : E.fil i) = 0 :=
          Subtype.ext (by change x.1 • e₀ = 0; rw [hx0, zero_smul])
        rw [hsub', map_zero]
        simp [M, FLModule.rankOneUnit, hi]
  }, FLModule.Hom.ext fun c => by
    change S.π.toLinearMap (c • e₀) = c
    rw [map_smul, he₀_π, smul_eq_mul, mul_one]⟩

/-- Helper: construct a splitting `σ : FLModule.Hom (cyclicSimpleWittModOne d r u) E` of
`S : StrictShortExact A E (cyclicSimpleWittModOne d r u)` from fixed lifts `ẽ j ∈ E.fil (r j)`
with `S.π (ẽ j) = Pi.single j 1` and `E.divFrob (r j) (ẽ j) = eW.symm (uk j) • ẽ (finNext hd j)`. -/
private lemma cyclicSimpleWittModOne_splitOfFixed_local
    {k : Type*} [Field k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    {d : ℕ} (hd : 0 < d) (r : Fin d → ℕ) (hr : ∀ j : Fin d, r j < p - 1) (u : kˣ)
    {A E : FLModule (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p}
    (S : FLModule.StrictShortExact A E (FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r hr u))
    (eL : Fin d → E.Carrier)
    (heL_fil : ∀ j : Fin d, eL j ∈ E.fil (r j))
    (heL_π : ∀ j : Fin d, S.π.toLinearMap (eL j) = Pi.single j (1 : k))
    (heL_fix : ∀ j : Fin d, E.divFrob (r j) ⟨eL j, heL_fil j⟩ =
      (WittMod.equivModOne p hperf).symm (if (finNext hd j).val = 0 then u.val else 1) •
        eL (finNext hd j)) :
    ∃ σ : FLModule.Hom (FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r hr u) E,
      FLModule.Hom.comp S.π σ = FLModule.Hom.id _ := by
  have : Fact p.Prime := ⟨hp.out⟩
  let eW := WittMod.equivModOne p hperf
  let M := FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r hr u
  have hp_smul_E : ∀ x : E.Carrier, p • x = 0 := fun x => by
    rw [← Nat.cast_smul_eq_nsmul (WittMod p k 1)]
    have hp0 : (p : WittMod p k 1) = 0 := by
      apply eW.injective; rw [map_natCast, map_zero, CharP.cast_eq_zero k p]
    rw [hp0, zero_smul]
  refine ⟨{
    toLinearMap :=
      { toFun := fun (v : Fin d → k) => ∑ j : Fin d, eW.symm (v j) • eL j
        map_add' := fun v w => by
          change ∑ j : Fin d, eW.symm (v j + w j) • eL j =
            (∑ j : Fin d, eW.symm (v j) • eL j) + ∑ j : Fin d, eW.symm (w j) • eL j
          simp only [map_add, add_smul, Finset.sum_add_distrib]
        map_smul' := fun c v => by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          change eW.symm (eW c * v j) • eL j = c • (eW.symm (v j) • eL j)
          rw [map_mul, eW.symm_apply_apply, mul_smul] }
    map_fil := fun i => by
      rintro _ ⟨v, hv, rfl⟩
      change ∑ j : Fin d, eW.symm (v j) • eL j ∈ E.fil i
      refine Submodule.sum_mem (E.fil i) fun j _ => ?_
      by_cases h : i ≤ r j
      · exact Submodule.smul_mem _ _ (E.fil_antitone h (heL_fil j))
      · have hv0 : v j = 0 := hv j (by omega)
        rw [hv0, map_zero, zero_smul]; exact Submodule.zero_mem _
    comm_divFrob := fun i v => by
      have hterm_mem : ∀ j : Fin d, eW.symm (v.1 j) • eL j ∈ E.fil i := fun j => by
        by_cases h : i ≤ r j
        · exact Submodule.smul_mem _ _ (E.fil_antitone h (heL_fil j))
        · have hv0 : v.1 j = 0 := v.2 j (by omega)
          rw [hv0, map_zero, zero_smul]; exact Submodule.zero_mem _
      have hsum_sub : (⟨∑ j : Fin d, eW.symm (v.1 j) • eL j, Submodule.sum_mem _ fun j _ => hterm_mem j⟩ : E.fil i) =
          ∑ j : Fin d, (⟨eW.symm (v.1 j) • eL j, hterm_mem j⟩ : E.fil i) :=
        Subtype.ext (by simp only [AddSubmonoidClass.coe_finsetSum])
      change ∑ j' : Fin d, eW.symm (if r (finPrev hd j') = i then
          (if j'.val = 0 then u.val else 1) * (v.1 (finPrev hd j')) ^ p else 0) • eL j' =
        E.divFrob i ⟨∑ j : Fin d, eW.symm (v.1 j) • eL j, _⟩
      rw [hsum_sub, map_sum]
      have hlhs : (∑ j' : Fin d, eW.symm (if r (finPrev hd j') = i then
            (if j'.val = 0 then u.val else 1) * (v.1 (finPrev hd j')) ^ p else 0) • eL j') =
          ∑ j : Fin d, eW.symm (if r j = i then
            (if (finNext hd j).val = 0 then u.val else 1) * (v.1 j) ^ p else 0) • eL (finNext hd j) := by
        refine Fintype.sum_equiv ⟨finPrev hd, finNext hd, finNext_finPrev hd, finPrev_finNext hd⟩ _ _ fun j' => ?_
        simp only [Equiv.coe_fn_mk, finNext_finPrev]
      rw [hlhs]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : r j = i
      · simp only [h, ↓reduceIte]
        have hsub : (⟨eW.symm (v.1 j) • eL j, hterm_mem j⟩ : E.fil i) =
            eW.symm (v.1 j) • (⟨eL j, by rw [← h]; exact heL_fil j⟩ : E.fil i) := Subtype.ext rfl
        rw [hsub, map_smulₛₗ]
        have hfrob_symm : WittMod.frob p k 1 (eW.symm (v.1 j)) = eW.symm ((v.1 j) ^ p) := by
          apply eW.injective
          rw [WittMod.equivModOne_frob p hperf, frobenius_def, eW.apply_symm_apply, eW.apply_symm_apply]
        rw [hfrob_symm]
        subst h
        rw [heL_fix j, smul_smul, ← map_mul, mul_comm]
      · simp only [h, ↓reduceIte, map_zero, zero_smul]
        by_cases hlt : i < r j
        · have hmem1 : eW.symm (v.1 j) • eL j ∈ E.fil (i + 1) :=
            Submodule.smul_mem _ _ (E.fil_antitone (by omega) (heL_fil j))
          have hsucc := E.divFrob_succ i ⟨eW.symm (v.1 j) • eL j, hmem1⟩
          have hsub : (⟨eW.symm (v.1 j) • eL j, E.fil_antitone (Nat.le_succ i) hmem1⟩ : E.fil i) =
              ⟨eW.symm (v.1 j) • eL j, hterm_mem j⟩ := Subtype.ext rfl
          rw [hsub, hp_smul_E] at hsucc
          exact hsucc.symm
        · have hv0 : v.1 j = 0 := v.2 j (by omega)
          have hsub0 : (⟨eW.symm (v.1 j) • eL j, hterm_mem j⟩ : E.fil i) = 0 :=
            Subtype.ext (by change eW.symm (v.1 j) • eL j = 0; rw [hv0, map_zero, zero_smul])
          rw [hsub0, map_zero]
  }, FLModule.Hom.ext fun v => by
    change S.π.toLinearMap (∑ j : Fin d, eW.symm (v j) • eL j) = v
    rw [map_sum]
    funext m
    have hsum : ∀ s : Finset (Fin d),
        ((∑ j ∈ s, S.π.toLinearMap (eW.symm (v j) • eL j) : M.Carrier) : Fin d → k) m =
        ∑ j ∈ s, v j * (if m = j then 1 else 0) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => rfl
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        change ((S.π.toLinearMap (eW.symm (v a) • eL a) : M.Carrier) : Fin d → k) m +
          ((∑ j ∈ s, S.π.toLinearMap (eW.symm (v j) • eL j) : M.Carrier) : Fin d → k) m = _
        rw [ih, map_smul, heL_π a]
        congr 1
        change eW (eW.symm (v a)) * (Pi.single a (1 : k) : Fin d → k) m = _
        rw [eW.apply_symm_apply, Pi.single_apply]
    rw [hsum]
    simp only [mul_ite, mul_one, mul_zero]
    exact (Finset.sum_ite_eq Finset.univ m v).trans (by simp)⟩

/-- **Algebraic Vanishing of `Ext¹(rankOneUnit s, primitive cyclicSimple d r)` when
`2 ≤ d` and `∀ l, s ≤ r l` (over any perfect field `k`, any prime `p`, no Galois splitting needed):** -/
theorem TcrisHom.unram_ext1Injective_RC_of_le_all.{u, w, wP}
    {k : Type u} [Field k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    {Γ : Type w} [Group Γ]
    (P : FLPeriodTarget.{u, w, wP} (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p Γ)
    (s : ℕ) (hs : s < p - 1) (uM : (@WittMod p ⟨hp.out⟩ k _ 1)ˣ)
    {d : ℕ} (hd2 : 2 ≤ d) (r : Fin d → ℕ) (hr : ∀ l : Fin d, r l < p - 1)
    (hprim : IsPrimitivePeriod (by omega : 0 < d) r) (uA : kˣ)
    (hle : ∀ l : Fin d, s ≤ r l) :
    letI : Fact p.Prime := ⟨hp.out⟩
    TcrisHom.UnramExt1Injective.{u, u, w, wP} P
      (FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p s hs uM)
      (FLModule.cyclicSimpleWittModOne (p := p) k hperf d (by omega) r hr uA) := by
  classical
  have : Fact p.Prime := ⟨hp.out⟩
  have hd : 0 < d := by omega
  let eW := WittMod.equivModOne p hperf
  let M := FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p s hs uM
  let A := FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r hr uA
  intro E S _
  have h1_fil : (1 : WittMod p k 1) ∈ M.fil s := by simp [M, FLModule.rankOneUnit]
  obtain ⟨e₀, he₀_fil, he₀_π⟩ : ∃ e₀ ∈ E.fil s, S.π.toLinearMap e₀ = (1 : WittMod p k 1) := by
    have hmem : (1 : WittMod p k 1) ∈ Submodule.map S.π.toLinearMap (E.fil s) := by
      rw [S.strict_π s]; exact h1_fil
    rcases hmem with ⟨e₀, he₀, hπ⟩; exact ⟨e₀, he₀, hπ⟩
  have hdiff_ker : E.divFrob s ⟨e₀, he₀_fil⟩ - uM.val • e₀ ∈ LinearMap.ker S.π.toLinearMap := by
    rw [LinearMap.mem_ker, map_sub, map_smul, he₀_π]
    have hcomm := S.π.comm_divFrob s ⟨e₀, he₀_fil⟩
    change S.π.toLinearMap (E.divFrob s ⟨e₀, he₀_fil⟩) = M.divFrob s ⟨S.π.toLinearMap e₀, _⟩ at hcomm
    rw [hcomm]
    have hsub : (⟨S.π.toLinearMap e₀, S.π.map_fil s ⟨e₀, he₀_fil, rfl⟩⟩ : M.fil s) = ⟨1, h1_fil⟩ :=
      Subtype.ext he₀_π
    rw [hsub]; simp [M, FLModule.rankOneUnit]
  rw [← S.exact] at hdiff_ker
  rcases hdiff_ker with ⟨a₀, ha₀⟩
  -- Since `2 ≤ d` and `r` is primitive, `∃ l₀, r l₀ ≠ s`.
  have hex_ne : ∃ l₀ : Fin d, r l₀ ≠ s := by
    by_contra hall
    push Not at hall
    have h1 := hprim ⟨1, by omega⟩ (fun j => by rw [hall, hall])
    exact one_ne_zero h1
  obtain ⟨l₀, hl₀_ne⟩ := hex_ne
  let idx : ℕ → Fin d := fun n => ⟨(l₀.val + n) % d, Nat.mod_lt _ hd⟩
  let uMk : kˣ := Units.map eW.toMonoidHom uM
  let bSeq : ℕ → k := Nat.rec 0 fun t prev =>
    uMk.inv * (a₀ (idx (t + 1)) +
      if r (idx t) = s then (if (idx (t + 1)).val = 0 then uA.val else 1) * prev ^ p else 0)
  let pos : Fin d → ℕ := fun l => if l = l₀ then d else (l.val + d - l₀.val) % d
  have hpos_range : ∀ l : Fin d, 1 ≤ pos l ∧ pos l ≤ d := fun l => by
    dsimp only [pos]
    split_ifs with hl
    · exact ⟨hd, le_rfl⟩
    · refine ⟨?_, le_of_lt (Nat.mod_lt _ hd)⟩
      by_contra h0
      have hmod0 : (l.val + d - l₀.val) % d = 0 := by omega
      apply hl; apply Fin.ext
      by_cases hle' : l₀.val ≤ l.val
      · have h1 : l.val + d - l₀.val = d + (l.val - l₀.val) := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : l.val - l₀.val < d)] at hmod0
        omega
      · rw [Nat.mod_eq_of_lt (by omega : l.val + d - l₀.val < d)] at hmod0
        omega
  have hidx_pos : ∀ l : Fin d, idx (pos l) = l := fun l => by
    apply Fin.ext
    dsimp only [idx, pos]
    split_ifs with hl
    · subst hl; rw [Nat.add_mod_right, Nat.mod_eq_of_lt l.isLt]
    · rw [Nat.add_mod_mod]
      have h1 : l₀.val + (l.val + d - l₀.val) = l.val + d := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt l.isLt]
  have hidx_prev : ∀ l : Fin d, idx (pos l - 1) = finPrev hd l := fun l => by
    have hnext : finNext hd (idx (pos l - 1)) = idx (pos l) := by
      apply Fin.ext
      dsimp only [finNext, idx]
      rw [Nat.mod_add_mod, add_assoc, Nat.sub_add_cancel (hpos_range l).1]
    rw [hidx_pos l] at hnext
    have h := congrArg (finPrev hd) hnext
    rwa [finPrev_finNext] at h
  let b : A.Carrier := fun l => bSeq (pos l)
  have hb_fil : b ∈ A.fil s := fun l hl => absurd (hle l) (not_le_of_gt hl)
  have hb_eq : uM.val • b - A.divFrob s ⟨b, hb_fil⟩ = a₀ := by
    funext l
    change uMk.val * bSeq (pos l) -
        (if r (finPrev hd l) = s then (if l.val = 0 then uA.val else 1) * (bSeq (pos (finPrev hd l))) ^ p else 0) =
      a₀ l
    have hp1 : pos l = (pos l - 1) + 1 := (Nat.sub_add_cancel (hpos_range l).1).symm
    conv_lhs => rw [hp1]
    simp only [bSeq]
    rw [show (pos l - 1) + 1 = pos l from hp1.symm, hidx_pos l, hidx_prev l]
    have hmul : uMk.val * (uMk.inv * (a₀ l +
        if r (finPrev hd l) = s then (if l.val = 0 then uA.val else 1) * bSeq (pos l - 1) ^ p else 0)) =
        a₀ l + if r (finPrev hd l) = s then (if l.val = 0 then uA.val else 1) * bSeq (pos l - 1) ^ p else 0 := by
      rw [← mul_assoc, uMk.val_inv, one_mul]
    rw [hmul]
    by_cases hprev_eq : pos l - 1 = 0
    · have hlprev : finPrev hd l = l₀ := by
        rw [← hidx_prev l, hprev_eq]; apply Fin.ext; simp [idx, Nat.mod_eq_of_lt l₀.isLt]
      rw [hlprev, if_neg hl₀_ne, if_neg hl₀_ne, add_zero, sub_zero]
    · have hpos_prev : pos (finPrev hd l) = pos l - 1 := by
        have hlt : pos l - 1 < d := by have := (hpos_range l).2; omega
        have hne : finPrev hd l ≠ l₀ := by
          intro heq
          have h1 : idx (pos l - 1) = idx 0 := by
            rw [hidx_prev l, heq]; apply Fin.ext; simp [idx, Nat.mod_eq_of_lt l₀.isLt]
          have h2 : (l₀.val + (pos l - 1)) % d = l₀.val := by
            have := congrArg Fin.val h1; simpa [idx, Nat.mod_eq_of_lt l₀.isLt] using this
          by_cases hsum : l₀.val + (pos l - 1) < d
          · rw [Nat.mod_eq_of_lt hsum] at h2; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h2; omega
        dsimp only [pos]
        rw [if_neg hne]
        have h1 : (finPrev hd l).val = (l₀.val + (pos l - 1)) % d := congrArg Fin.val (hidx_prev l).symm
        rw [h1]
        by_cases hsum : l₀.val + (pos l - 1) < d
        · rw [Nat.mod_eq_of_lt hsum]
          have h2 : l₀.val + (pos l - 1) + d - l₀.val = d + (pos l - 1) := by omega
          rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
        · have hsub : (l₀.val + (pos l - 1)) % d = l₀.val + (pos l - 1) - d := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hsub]
          have h2 : l₀.val + (pos l - 1) - d + d - l₀.val = pos l - 1 := by omega
          rw [h2, Nat.mod_eq_of_lt hlt]
      rw [hpos_prev, add_sub_cancel_right]
  let e₀' : E.Carrier := e₀ + S.ι.toLinearMap b
  have he₀'_fil : e₀' ∈ E.fil s := Submodule.add_mem _ he₀_fil (S.ι.map_fil s ⟨b, hb_fil, rfl⟩)
  have he₀'_π : S.π.toLinearMap e₀' = 1 := by
    dsimp only [e₀']
    have hker : S.ι.toLinearMap b ∈ LinearMap.ker S.π.toLinearMap := S.exact ▸ ⟨b, rfl⟩
    rw [map_add, LinearMap.mem_ker.mp hker, add_zero, he₀_π]
  have he₀'_fix : E.divFrob s ⟨e₀', he₀'_fil⟩ = uM.val • e₀' := by
    have hsub : (⟨e₀', he₀'_fil⟩ : E.fil s) = ⟨e₀, he₀_fil⟩ + ⟨S.ι.toLinearMap b, S.ι.map_fil s ⟨b, hb_fil, rfl⟩⟩ :=
      Subtype.ext rfl
    rw [hsub, map_add, ← S.ι.comm_divFrob s ⟨b, hb_fil⟩]
    have h1 : E.divFrob s ⟨e₀, he₀_fil⟩ = uM.val • e₀ + S.ι.toLinearMap a₀ := by
      have := eq_add_of_sub_eq ha₀.symm; simpa [add_comm] using this
    rw [h1, ← hb_eq, map_sub, map_smul]
    dsimp only [e₀']
    rw [smul_add]; abel
  exact rankOneUnit_splitOfFixed_local (p := p) hperf hs uM S e₀' he₀'_fil he₀'_π he₀'_fix

/-- **Algebraic Vanishing of `Ext¹(primitive cyclicSimple d r, rankOneUnit s)` when
`2 ≤ d` and `∀ j, r j ≤ s` (over any perfect field `k`, any prime `p`, no Galois splitting needed):** -/
theorem TcrisHom.unram_ext1Injective_CR_of_all_le.{u, w, wP}
    {k : Type u} [Field k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    {Γ : Type w} [Group Γ]
    (P : FLPeriodTarget.{u, w, wP} (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p Γ)
    {d : ℕ} (hd2 : 2 ≤ d) (r : Fin d → ℕ) (hr : ∀ j : Fin d, r j < p - 1)
    (hprim : IsPrimitivePeriod (by omega : 0 < d) r) (uM : kˣ)
    (s : ℕ) (hs : s < p - 1) (uA : (@WittMod p ⟨hp.out⟩ k _ 1)ˣ)
    (hle : ∀ j : Fin d, r j ≤ s) :
    letI : Fact p.Prime := ⟨hp.out⟩
    TcrisHom.UnramExt1Injective.{u, u, w, wP} P
      (FLModule.cyclicSimpleWittModOne (p := p) k hperf d (by omega) r hr uM)
      (FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p s hs uA) := by
  classical
  have : Fact p.Prime := ⟨hp.out⟩
  have hd : 0 < d := by omega
  let eW := WittMod.equivModOne p hperf
  let M := FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r hr uM
  let A := FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p s hs uA
  intro E S _
  let uk : Fin d → kˣ := fun j => if (finNext hd j).val = 0 then uM else 1
  -- Lift each basis vector `Pi.single j 1 ∈ M.fil (r j)` to `eL j ∈ E.fil (r j)`.
  have hex_eL : ∀ j : Fin d, ∃ x ∈ E.fil (r j), S.π.toLinearMap x = Pi.single j (1 : k) := fun j => by
    have he_fil : (Pi.single j (1 : k) : Fin d → k) ∈ M.fil (r j) :=
      fun m hm => Pi.single_eq_of_ne (fun h => by subst h; omega) 1
    have hmem : (Pi.single j (1 : k) : Fin d → k) ∈ Submodule.map S.π.toLinearMap (E.fil (r j)) := by
      rw [S.strict_π (r j)]; exact he_fil
    rcases hmem with ⟨x, hx, hπ⟩; exact ⟨x, hx, hπ⟩
  let eL : Fin d → E.Carrier := fun j => (hex_eL j).choose
  have heL_fil : ∀ j : Fin d, eL j ∈ E.fil (r j) := fun j => (hex_eL j).choose_spec.1
  have heL_π : ∀ j : Fin d, S.π.toLinearMap (eL j) = Pi.single j (1 : k) := fun j => (hex_eL j).choose_spec.2
  have hex_c : ∀ j : Fin d, ∃ c : WittMod p k 1,
      S.ι.toLinearMap c = E.divFrob (r j) ⟨eL j, heL_fil j⟩ - eW.symm (uk j).val • eL (finNext hd j) := fun j => by
    have hker : E.divFrob (r j) ⟨eL j, heL_fil j⟩ - eW.symm (uk j).val • eL (finNext hd j) ∈
        LinearMap.ker S.π.toLinearMap := by
      rw [LinearMap.mem_ker, map_sub, map_smul, heL_π (finNext hd j)]
      have hcomm := S.π.comm_divFrob (r j) ⟨eL j, heL_fil j⟩
      change S.π.toLinearMap (E.divFrob (r j) ⟨eL j, heL_fil j⟩) = M.divFrob (r j) ⟨S.π.toLinearMap (eL j), _⟩ at hcomm
      rw [hcomm]
      have he_fil : (Pi.single j (1 : k) : Fin d → k) ∈ M.fil (r j) :=
        fun m hm => Pi.single_eq_of_ne (fun h => by subst h; omega) 1
      have hsub : (⟨S.π.toLinearMap (eL j), S.π.map_fil (r j) ⟨eL j, heL_fil j, rfl⟩⟩ : M.fil (r j)) =
          ⟨Pi.single j (1 : k), he_fil⟩ := Subtype.ext (heL_π j)
      rw [hsub]
      let eNext : M.Carrier := Pi.single (finNext hd j) (1 : k)
      have hdivM : M.divFrob (r j) ⟨Pi.single j (1 : k), he_fil⟩ =
          eW.symm (uk j).val • eNext := by
        have h1 := FLModule.cyclicSimple_divFrob_single (p := p) k d hd r hr uM j
        change (FLModule.cyclicSimple (p := p) k d hd r hr uM).divFrob (r j) ⟨Pi.single j (1 : k), he_fil⟩ =
          eW (eW.symm (uk j).val) • (Pi.single (finNext hd j) (1 : k) : Fin d → k)
        rw [eW.apply_symm_apply]
        simpa [uk, apply_ite Units.val] using h1
      rw [hdivM, sub_self]
    rw [← S.exact] at hker; exact hker
  let cW : Fin d → WittMod p k 1 := fun j => (hex_c j).choose
  have hcW : ∀ j : Fin d, S.ι.toLinearMap (cW j) =
      E.divFrob (r j) ⟨eL j, heL_fil j⟩ - eW.symm (uk j).val • eL (finNext hd j) :=
    fun j => (hex_c j).choose_spec
  -- Since `2 ≤ d` and `r` is primitive, `∃ j₀, r j₀ ≠ s`.
  have hex_ne : ∃ j₀ : Fin d, r j₀ ≠ s := by
    by_contra hall
    push Not at hall
    have h1 := hprim ⟨1, by omega⟩ (fun j => by rw [hall, hall])
    exact one_ne_zero h1
  obtain ⟨j₀, hj₀_ne⟩ := hex_ne
  let idx : ℕ → Fin d := fun n => ⟨(j₀.val + n) % d, Nat.mod_lt _ hd⟩
  let uAk : kˣ := Units.map eW.toMonoidHom uA
  let bSeq : ℕ → k := Nat.rec 0 fun t prev =>
    (uk (idx t)).inv * (eW (cW (idx t)) + if r (idx t) = s then uAk.val * prev ^ p else 0)
  let pos : Fin d → ℕ := fun j => if j = j₀ then d else (j.val + d - j₀.val) % d
  have hpos_range : ∀ j : Fin d, 1 ≤ pos j ∧ pos j ≤ d := fun j => by
    dsimp only [pos]
    split_ifs with hj
    · exact ⟨hd, le_rfl⟩
    · refine ⟨?_, le_of_lt (Nat.mod_lt _ hd)⟩
      by_contra h0
      have hmod0 : (j.val + d - j₀.val) % d = 0 := by omega
      apply hj; apply Fin.ext
      by_cases hle' : j₀.val ≤ j.val
      · have h1 : j.val + d - j₀.val = d + (j.val - j₀.val) := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : j.val - j₀.val < d)] at hmod0; omega
      · rw [Nat.mod_eq_of_lt (by omega : j.val + d - j₀.val < d)] at hmod0; omega
  have hidx_pos : ∀ j : Fin d, idx (pos j) = j := fun j => by
    apply Fin.ext; dsimp only [idx, pos]
    split_ifs with hj
    · subst hj; rw [Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    · rw [Nat.add_mod_mod]
      have h1 : j₀.val + (j.val + d - j₀.val) = j.val + d := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  have hidx_prev : ∀ j : Fin d, idx (pos j - 1) = finPrev hd j := fun j => by
    have hnext : finNext hd (idx (pos j - 1)) = idx (pos j) := by
      apply Fin.ext
      dsimp only [finNext, idx]; rw [Nat.mod_add_mod, add_assoc, Nat.sub_add_cancel (hpos_range j).1]
    rw [hidx_pos j] at hnext
    have h := congrArg (finPrev hd) hnext
    rwa [finPrev_finNext] at h
  let b : Fin d → WittMod p k 1 := fun j => eW.symm (bSeq (pos j))
  have hb_fil : ∀ j : Fin d, b j ∈ A.fil (r j) := fun j => by
    simp [A, FLModule.rankOneUnit, hle j]
  have hb_eq : ∀ j : Fin d,
      eW.symm (uk j).val * b (finNext hd j) - A.divFrob (r j) ⟨b j, hb_fil j⟩ = cW j := fun j => by
    apply eW.injective
    rw [map_sub, map_mul, eW.apply_symm_apply]
    set j' := finNext hd j
    have hprev_j' : finPrev hd j' = j := finPrev_finNext hd j
    have hb_j' : eW (b j') = bSeq (pos j') := eW.apply_symm_apply _
    have hA_div : eW (A.divFrob (r j) ⟨b j, hb_fil j⟩) =
        if r j = s then uAk.val * (bSeq (pos j)) ^ p else 0 := by
      simp only [A, FLModule.rankOneUnit, hle j, dite_true, LinearMap.coe_mk, AddHom.coe_mk,
        map_nsmul, map_mul]
      by_cases hEq : r j = s
      · simp only [hEq, ↓reduceIte, Nat.sub_self, pow_zero, one_smul]
        rw [WittMod.equivModOne_frob p hperf, frobenius_def, eW.apply_symm_apply]; rfl
      · simp only [hEq, ↓reduceIte]
        have hpos : 0 < s - r j := by have := hle j; omega
        rw [← Nat.cast_smul_eq_nsmul k, Nat.cast_pow, CharP.cast_eq_zero k p,
          zero_pow (by omega), zero_smul]
    rw [hb_j', hA_div]
    have hp1 : pos j' = (pos j' - 1) + 1 := (Nat.sub_add_cancel (hpos_range j').1).symm
    conv_lhs => rw [hp1]
    simp only [bSeq]
    rw [hidx_prev j', hprev_j']
    have hmul : (uk j).val * ((uk j).inv * (eW (cW j) + if r j = s then uAk.val * bSeq (pos j' - 1) ^ p else 0)) =
        eW (cW j) + if r j = s then uAk.val * bSeq (pos j' - 1) ^ p else 0 := by
      rw [← mul_assoc, (uk j).val_inv, one_mul]
    rw [hmul]
    by_cases hprev_eq : pos j' - 1 = 0
    · have hj_eq : j = j₀ := by
        rw [← hprev_j', ← hidx_prev j', hprev_eq]; apply Fin.ext; simp [idx, Nat.mod_eq_of_lt j₀.isLt]
      rw [hj_eq, if_neg hj₀_ne, if_neg hj₀_ne, add_zero, sub_zero]
    · have hpos_j : pos j = pos j' - 1 := by
        have hlt : pos j' - 1 < d := by have := (hpos_range j').2; omega
        have hne : j ≠ j₀ := by
          intro heq
          have h1 : idx (pos j' - 1) = idx 0 := by
            rw [hidx_prev j', hprev_j', heq]; apply Fin.ext; simp [idx, Nat.mod_eq_of_lt j₀.isLt]
          have h2 : (j₀.val + (pos j' - 1)) % d = j₀.val := by
            have := congrArg Fin.val h1; simpa [idx, Nat.mod_eq_of_lt j₀.isLt] using this
          by_cases hsum : j₀.val + (pos j' - 1) < d
          · rw [Nat.mod_eq_of_lt hsum] at h2; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h2; omega
        dsimp only [pos]
        rw [if_neg hne]
        have h1 : j.val = (j₀.val + (pos j' - 1)) % d := by
          rw [← hprev_j']; exact congrArg Fin.val (hidx_prev j').symm
        rw [h1]
        by_cases hsum : j₀.val + (pos j' - 1) < d
        · rw [Nat.mod_eq_of_lt hsum]
          have h2 : j₀.val + (pos j' - 1) + d - j₀.val = d + (pos j' - 1) := by omega
          rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
        · have hsub : (j₀.val + (pos j' - 1)) % d = j₀.val + (pos j' - 1) - d := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hsub]
          have h2 : j₀.val + (pos j' - 1) - d + d - j₀.val = pos j' - 1 := by omega
          rw [h2, Nat.mod_eq_of_lt hlt]
      rw [hpos_j, add_sub_cancel_right]
  let eL' : Fin d → E.Carrier := fun j => eL j + S.ι.toLinearMap (b j)
  have heL'_fil : ∀ j : Fin d, eL' j ∈ E.fil (r j) := fun j =>
    Submodule.add_mem _ (heL_fil j) (S.ι.map_fil (r j) ⟨b j, hb_fil j, rfl⟩)
  have heL'_π : ∀ j : Fin d, S.π.toLinearMap (eL' j) = Pi.single j (1 : k) := fun j => by
    dsimp only [eL']
    have hker : S.ι.toLinearMap (b j) ∈ LinearMap.ker S.π.toLinearMap := S.exact ▸ ⟨b j, rfl⟩
    rw [map_add, LinearMap.mem_ker.mp hker, add_zero, heL_π j]
  have heL'_fix : ∀ j : Fin d, E.divFrob (r j) ⟨eL' j, heL'_fil j⟩ =
      eW.symm (if (finNext hd j).val = 0 then uM.val else 1) • eL' (finNext hd j) := fun j => by
    have hsub : (⟨eL' j, heL'_fil j⟩ : E.fil (r j)) =
        ⟨eL j, heL_fil j⟩ + ⟨S.ι.toLinearMap (b j), S.ι.map_fil (r j) ⟨b j, hb_fil j, rfl⟩⟩ :=
      Subtype.ext rfl
    rw [hsub, map_add, ← S.ι.comm_divFrob (r j) ⟨b j, hb_fil j⟩]
    have h1 : E.divFrob (r j) ⟨eL j, heL_fil j⟩ = eW.symm (uk j).val • eL (finNext hd j) + S.ι.toLinearMap (cW j) := by
      have := eq_add_of_sub_eq (hcW j).symm; simpa [add_comm] using this
    rw [h1, ← hb_eq j, map_sub, show eW.symm (uk j).val * b (finNext hd j) = eW.symm (uk j).val • b (finNext hd j) from rfl,
      map_smul]
    have huk : (uk j).val = if (finNext hd j).val = 0 then uM.val else 1 := by
      dsimp only [uk]; split_ifs <;> rfl
    rw [huk]
    dsimp only [eL']
    rw [smul_add]; abel
  exact cyclicSimpleWittModOne_splitOfFixed_local (p := p) hperf hd r hr uM S eL' heL'_fil heL'_π heL'_fix

/-! ### Generalized `A_cris/p` Cyclic Valuation Obstruction (`5 ≤ p`, any Finite Field `k`) -/

private lemma untiltRoot_one_pow_local' (w : OFlat (p := p)) :
    (w.untiltRoot 1 : OC (p := p)) ^ p = w.untilt := by
  have : Fact p.Prime := ⟨hp.out⟩
  change (PreTilt.untilt ((frobeniusEquiv (PreTilt (OC (p := p)) p) p).symm w)) ^ p = PreTilt.untilt w
  rw [← map_pow]
  congr 1
  exact (frobeniusEquiv (PreTilt (OC (p := p)) p) p).apply_symm_apply w

private lemma coeff_one_smul_oflat_local' (g : Gp p) (w : OFlat (p := p)) :
    Ideal.Quotient.mk (Ideal.span {(p : OC (p := p))}) (g • w.untiltRoot 1) = (g • w).coeff 1 := by
  have : Fact p.Prime := ⟨hp.out⟩
  have hsm : g • w = tiltMap (MulSemiringAction.toRingHom (Gp p) (OC (p := p)) g) w := pow_one _
  exact ((congrArg (fun y : OFlat (p := p) => y.coeff 1) hsm).trans
    (coeff_tiltMap _ (w.mk_untiltRoot 1)).symm).symm

private lemma xi_constantCoeff_p_coeff_one_local' :
    ((WittVector.constantCoeff (xi (p := p))) ^ p).coeff 1 = 0 := by
  have : Fact p.Prime := ⟨hp.out⟩
  have h1 : ((WittVector.constantCoeff (xi (p := p))) ^ p).coeff 1 =
      (WittVector.constantCoeff (xi (p := p))).coeff 0 := by
    rw [map_pow, PreTilt.coeff_pow_p]
  rw [h1, ← OFlat.mk_untiltRoot 0]
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  obtain ⟨u, hu⟩ : ∃ u : (Ainf (p := p))ˣ,
      (p : Ainf (p := p)) * u.val = xi (p := p) - WittVector.teichmuller p (WittVector.constantCoeff (xi (p := p))) :=
    associated_p_xi_sub_teichmuller
  have hth := congrArg (theta (p := p)) hu
  rw [map_mul, map_natCast, map_sub, theta_xi, zero_sub, theta_teichmuller] at hth
  refine ⟨-theta u.val, ?_⟩
  change PreTilt.untilt (WittVector.constantCoeff (xi (p := p))) = (p : OC (p := p)) * (-theta u.val)
  linear_combination hth

set_option maxHeartbeats 2400000 in
/-- **Cyclic `A_cris/p` Valuation Obstruction (`5 ≤ p`, any Finite Field `k`):**
For `5 ≤ p`, any finite field `k` with `ι : k →+* OFlat`, any `d > 0`, any weights `r : Fin d → ℕ`
(`r j < p - 1`, `∃ j, 0 < r j`), any units `v : Fin d → kˣ`, and any `c : Fin d → k` with
`∃ j, c j ≠ 0` and `∀ j, r (finNext hd j) = 0 → c j = 0`:
there is no `x : Fin d → Acris` with `x j ∈ Acris.pdFil (r j)`,
`p ∣ divFrob (r j) (x j) - [ι (v j)] * x (finNext hd j) - [ι (c j)]`, and
`∀ g ∈ G_{K_0}, p ∣ g • (x j) - x j`. -/
theorem Acris.not_exists_cyclic_divFrob_system_of_five_le_finite
    (hp5 : 5 ≤ p) {k : Type*} [Field k] [CharP k p] [Fintype k]
    (ι : k →+* OFlat (p := p))
    {d : ℕ} (hd : 0 < d) (r : Fin d → ℕ) (hr : ∀ j, r j < p - 1)
    (hpos_ex : ∃ j : Fin d, 0 < r j)
    (v : Fin d → kˣ) (c : Fin d → k)
    (hc_ex : ∃ j : Fin d, c j ≠ 0)
    (hc_norm : ∀ j : Fin d, r (finNext hd j) = 0 → c j = 0)
    (x : Fin d → Acris (p := p)) (hx : ∀ j, x j ∈ Acris.pdFil (p := p) (r j))
    (hfrob : ∀ j : Fin d, (p : Acris (p := p)) ∣
      Acris.divFrob (r j) (Nat.le_of_lt (hr j)) ⟨x j, hx j⟩ -
        Acris.ofWitt ι (WittVector.teichmuller p (v j).val) * x (finNext hd j) -
        Acris.ofWitt ι (WittVector.teichmuller p (c j)))
    (hgal : ∀ g : Gp p, (∀ a : k, g • ι a = ι a) → ∀ j : Fin d,
      (p : Acris (p := p)) ∣ Acris.galAct g (x j) - x j) :
    False := by
  classical
  have : Fact p.Prime := ⟨hp.out⟩
  obtain ⟨u₀, w_xi, z_xi, hz_xi, hres_u₀, hfrob_xi⟩ := acris_frob_ofAinf_xi_decomp_local (p := p)
  have hexp_u : ∀ m : ℕ, ∃ (w₁ z₁ : Acris (p := p)), z₁ ∈ Acris.pdFil (p := p) p ∧
      (Acris.ofAinf u₀.val + (p : Acris (p := p)) * w_xi + z_xi) ^ m =
        Acris.ofAinf (u₀.val ^ m) + (p : Acris (p := p)) * w₁ + z₁ := by
    intro m
    induction m with
    | zero => exact ⟨0, 0, Submodule.zero_mem _, by simp⟩
    | succ m ih =>
      obtain ⟨w₁, z₁, hz₁, hm⟩ := ih
      refine ⟨(Acris.ofAinf (u₀.val ^ m) + (p : Acris (p := p)) * w₁ + z₁) * w_xi +
          w₁ * (Acris.ofAinf u₀.val + z_xi),
        Acris.ofAinf (u₀.val ^ m) * z_xi + z₁ * (Acris.ofAinf u₀.val + z_xi),
        Submodule.add_mem _ (Ideal.mul_mem_left _ _ hz_xi) (Ideal.mul_mem_right _ _ hz₁), ?_⟩
      have hu1 : Acris.ofAinf (u₀.val ^ (m + 1)) = Acris.ofAinf (u₀.val ^ m) * Acris.ofAinf u₀.val := by
        rw [pow_succ, map_mul]
      rw [pow_succ, hm, hu1]; ring
  -- Decompose each `x j = ofAinf (xi ^ (r j) * b j) + y j` (`y j ∈ pdFil p`).
  have hdec : ∀ j : Fin d, ∃ (bj : Ainf (p := p)) (yj : Acris (p := p)),
      yj ∈ Acris.pdFil (p := p) p ∧ x j = Acris.ofAinf (xi (p := p) ^ (r j) * bj) + yj :=
    fun j => acris_pdFil_decomp_xi_pow_local (p := p) (hr j) (hx j)
  let b : Fin d → Ainf (p := p) := fun j => (hdec j).choose
  let y : Fin d → Acris (p := p) := fun j => (hdec j).choose_spec.choose
  have hy_pd : ∀ j, y j ∈ Acris.pdFil (p := p) p := fun j => (hdec j).choose_spec.choose_spec.1
  have hx_eq : ∀ j, x j = Acris.ofAinf (xi (p := p) ^ (r j) * b j) + y j :=
    fun j => (hdec j).choose_spec.choose_spec.2
  set ξ₀ := WittVector.constantCoeff (xi (p := p))
  have hξ_res : IsLocalRing.residue (OFlat (p := p)) ξ₀ = 0 := (constantCoeff_xi_eq_pow_tau (p := p)).2.2
  -- Extract the `OFlat` congruence at every `j : Fin d`.
  have hres_eq : ∀ j : Fin d,
      (IsLocalRing.residue (OFlat (p := p)) (WittVector.constantCoeff (b j))) ^ p =
        (if r (finNext hd j) = 0 then
          IsLocalRing.residue (OFlat (p := p)) (ι (v j).val) *
            IsLocalRing.residue (OFlat (p := p)) (WittVector.constantCoeff (b (finNext hd j)))
        else 0) + IsLocalRing.residue (OFlat (p := p)) (ι (c j)) := by
    intro j
    have ha_pd : Acris.ofAinf (xi (p := p) ^ (r j) * b j) ∈ Acris.pdFil (p := p) (r j) := by
      rw [map_mul, map_pow]
      have hxi : (Acris.ofAinf (xi (p := p))) ^ (r j) ∈ Acris.pdFil (p := p) (r j) := by
        rw [← Acris.factorial_mul_pd (r j) (Acris.ofAinf (xi (p := p))) Acris.ofAinf_xi_mem_pdIdeal]
        exact Ideal.mul_mem_left _ _ (Acris.pd_xi_mem_pdFil (r j))
      exact Ideal.mul_mem_right _ _ hxi
    have hy_r : y j ∈ Acris.pdFil (p := p) (r j) := Acris.pdFil_antitone (by have := hr j; omega) (hy_pd j)
    have hdiv_x : Acris.divFrob (r j) (Nat.le_of_lt (hr j)) ⟨x j, hx j⟩ =
        Acris.divFrob (r j) (Nat.le_of_lt (hr j)) ⟨Acris.ofAinf (xi (p := p) ^ (r j) * b j), ha_pd⟩ +
        Acris.divFrob (r j) (Nat.le_of_lt (hr j)) ⟨y j, hy_r⟩ := by
      have hsub : (⟨x j, hx j⟩ : Acris.pdFil (p := p) (r j)) =
          ⟨Acris.ofAinf (xi (p := p) ^ (r j) * b j), ha_pd⟩ + ⟨y j, hy_r⟩ := Subtype.ext (hx_eq j)
      rw [hsub, map_add]
    have hdiv_a : Acris.divFrob (r j) (Nat.le_of_lt (hr j)) ⟨Acris.ofAinf (xi (p := p) ^ (r j) * b j), ha_pd⟩ =
        (Acris.ofAinf u₀.val + (p : Acris (p := p)) * w_xi + z_xi) ^ (r j) * Acris.ofAinf (frobEnd (b j)) := by
      apply Acris.p_pow_regular (p := p) (r j)
      change (p : Acris (p := p)) ^ (r j) * Acris.divFrob (r j) (Nat.le_of_lt (hr j)) _ = _
      rw [Acris.p_pow_mul_divFrob]
      change Acris.frob (Acris.ofAinf (xi (p := p) ^ (r j) * b j)) = _
      rw [map_mul, map_pow, map_mul, map_pow, hfrob_xi, mul_pow]
      have hf3 : Acris.frob (Acris.ofAinf (b j)) = Acris.ofAinf (frobEnd (b j)) := by
        rw [Acris.frob, Acris.act_ofAinf]; rfl
      rw [hf3]; ring
    obtain ⟨w₁, z₁, hz₁, hu_pow⟩ := hexp_u (r j)
    obtain ⟨wy, hwy⟩ := Acris.p_dvd_divFrob_of_mem_pdFil_p (hr j) (hy_pd j)
    have hofW_v : Acris.ofWitt ι (WittVector.teichmuller p (v j).val) =
        Acris.ofAinf (WittVector.teichmuller p (ι (v j).val)) := by
      change Acris.ofAinf (WittVector.map ι (WittVector.teichmuller p (v j).val)) = _
      rw [WittVector.map_teichmuller]
    have hofW_c : Acris.ofWitt ι (WittVector.teichmuller p (c j)) =
        Acris.ofAinf (WittVector.teichmuller p (ι (c j))) := by
      change Acris.ofAinf (WittVector.map ι (WittVector.teichmuller p (c j))) = _
      rw [WittVector.map_teichmuller]
    have hmem_z : z₁ * Acris.ofAinf (frobEnd (b j)) -
        Acris.ofWitt ι (WittVector.teichmuller p (v j).val) * y (finNext hd j) ∈ Acris.pdFil (p := p) p :=
      Submodule.sub_mem _ (Ideal.mul_mem_right _ _ hz₁) (Ideal.mul_mem_left _ _ (hy_pd (finNext hd j)))
    have hfrob_oflat : ξ₀ ^ p ∣
        WittVector.constantCoeff (u₀.val ^ (r j) * frobEnd (b j) -
          WittVector.teichmuller p (ι (v j).val) * (xi (p := p) ^ (r (finNext hd j)) * b (finNext hd j)) -
          WittVector.teichmuller p (ι (c j))) := by
      refine Acris.xi_pow_p_dvd_constantCoeff_of_mem_p_add_pdFil_p hmem_z ?_
      rcases hfrob j with ⟨wf, hwf⟩
      refine ⟨wf - w₁ * Acris.ofAinf (frobEnd (b j)) - wy, ?_⟩
      have hmap : Acris.ofAinf (u₀.val ^ (r j) * frobEnd (b j) -
            WittVector.teichmuller p (ι (v j).val) * (xi (p := p) ^ (r (finNext hd j)) * b (finNext hd j)) -
            WittVector.teichmuller p (ι (c j))) =
          Acris.ofAinf (u₀.val ^ (r j)) * Acris.ofAinf (frobEnd (b j)) -
            Acris.ofWitt ι (WittVector.teichmuller p (v j).val) *
              Acris.ofAinf (xi (p := p) ^ (r (finNext hd j)) * b (finNext hd j)) -
            Acris.ofWitt ι (WittVector.teichmuller p (c j)) := by
        simp only [map_sub, map_mul, hofW_v, hofW_c]
      rw [hmap]; rw [hdiv_x, hdiv_a, hu_pow, hwy, hx_eq (finNext hd j)] at hwf
      linear_combination hwf
    rcases hfrob_oflat with ⟨q, hq⟩
    have hres := congrArg (IsLocalRing.residue (OFlat (p := p))) hq
    have htc : ∀ a : OFlat (p := p), WittVector.constantCoeff (WittVector.teichmuller p a) = a :=
      fun a => WittVector.teichmuller_coeff_zero p a
    simp only [map_sub, map_mul, map_pow, constantCoeff_frobEnd, hres_u₀, one_pow, one_mul, htc,
      show WittVector.constantCoeff (xi (p := p)) = ξ₀ from rfl, hξ_res, zero_pow hp.out.ne_zero,
      zero_mul] at hres
    by_cases hrn : r (finNext hd j) = 0
    · simp only [hrn, pow_zero, one_mul, ↓reduceIte] at hres ⊢
      linear_combination hres
    · simp only [hrn, ↓reduceIte, zero_pow hrn, zero_mul, mul_zero, sub_zero, zero_add] at hres ⊢
      linear_combination hres
  -- Pick `j₀` with `c j₀ ≠ 0`. Then `r (finNext hd j₀) > 0`, so `res (b₀ j₀) ≠ 0`.
  obtain ⟨j₀, hj₀_c⟩ := hc_ex
  have hj₀_next_ne : r (finNext hd j₀) ≠ 0 := fun h0 => hj₀_c (hc_norm j₀ h0)
  have hj₀_res_ne : IsLocalRing.residue (OFlat (p := p)) (WittVector.constantCoeff (b j₀)) ≠ 0 := by
    have h1 := hres_eq j₀
    rw [if_neg hj₀_next_ne, zero_add] at h1
    intro h0
    rw [h0, zero_pow hp.out.ne_zero] at h1
    exact ((IsLocalRing.residue (OFlat (p := p))).comp ι).injective.ne hj₀_c
      (h1.symm.trans (map_zero _).symm)
  -- Find the minimal `m : ℕ` with `0 < r ((finPrev hd)^[m] j₀)`.
  have hex_m : ∃ m : ℕ, 0 < r ((finPrev hd)^[m] j₀) := by
    obtain ⟨j₁, hj₁⟩ := hpos_ex
    let m : ℕ := (j₀.val + d - j₁.val) % d
    refine ⟨m, ?_⟩
    have hm_eq : (finPrev hd)^[m] j₀ = j₁ := by
      have hnext_m : (finNext hd)^[m] j₁ = j₀ := by
        apply Fin.ext
        rw [finNext_iterate_val]
        dsimp only [m]
        rw [Nat.add_mod_mod]
        have h1 : j₁.val + (j₀.val + d - j₁.val) = j₀.val + d := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt j₀.isLt]
      have hinv : ∀ (n : ℕ) (a : Fin d), (finPrev hd)^[n] ((finNext hd)^[n] a) = a := by
        intro n
        induction n with
        | zero => intro a; rfl
        | succ n ih =>
          intro a
          rw [Function.iterate_succ_apply, Function.iterate_succ_apply', finPrev_finNext, ih]
      rw [← hnext_m, hinv m j₁]
    rwa [hm_eq]
  let m₀ := Nat.find hex_m
  have hm₀_pos : 0 < r ((finPrev hd)^[m₀] j₀) := Nat.find_spec hex_m
  have hm₀_min : ∀ t < m₀, r ((finPrev hd)^[t] j₀) = 0 := fun t ht =>
    Nat.eq_zero_of_not_pos (Nat.find_min hex_m ht)
  -- Backwards propagation: `res (b₀ ((finPrev hd)^[t] j₀)) ≠ 0` for all `t ≤ m₀`.
  have hprop : ∀ t ≤ m₀,
      IsLocalRing.residue (OFlat (p := p)) (WittVector.constantCoeff (b ((finPrev hd)^[t] j₀))) ≠ 0 := by
    intro t
    induction t with
    | zero => intro _; exact hj₀_res_ne
    | succ t ih =>
      intro ht
      have ht_lt : t < m₀ := by omega
      have hprev_ne := ih (by omega)
      set j' := (finPrev hd)^[t] j₀
      set j := finPrev hd j'
      have hj_eq : (finPrev hd)^[t + 1] j₀ = j := Function.iterate_succ_apply' (finPrev hd) t j₀
      rw [hj_eq]
      have hnext_j : finNext hd j = j' := finNext_finPrev hd j'
      have hr_j' : r (finNext hd j) = 0 := by rw [hnext_j]; exact hm₀_min t ht_lt
      have h1 := hres_eq j
      rw [if_pos hr_j', hc_norm j hr_j', map_zero, map_zero, add_zero, hnext_j] at h1
      intro h0
      rw [h0, zero_pow hp.out.ne_zero] at h1
      have hv_ne : IsLocalRing.residue (OFlat (p := p)) (ι (v j).val) ≠ 0 :=
        (((v j).isUnit.map ι).map (IsLocalRing.residue (OFlat (p := p)))).ne_zero
      exact (mul_ne_zero hv_ne hprev_ne) h1.symm
  -- At `j* = (finPrev hd)^[m₀] j₀`: `1 ≤ r j* < p - 1` and `b₀ j*` is a unit.
  set jstar := (finPrev hd)^[m₀] j₀
  have hbstar_unit : IsUnit (WittVector.constantCoeff (b jstar)) :=
    (IsLocalRing.residue_ne_zero_iff_isUnit _).mp (hprop m₀ le_rfl)
  set w : OFlat (p := p) := ξ₀ ^ (r jstar) * WittVector.constantCoeff (b jstar)
  set z : ℂ_[p] := ((w.untiltRoot 1 : OC (p := p)) : ℂ_[p])
  have hz_norm : ‖z‖ ^ p = ‖(p : ℂ_[p])‖ ^ (r jstar) := by
    rw [← norm_pow]
    have hpow : z ^ p = ((w.untilt : OC (p := p)) : ℂ_[p]) := by
      simpa [z] using congrArg Subtype.val (untiltRoot_one_pow_local' w)
    rw [hpow]
    have hw_untilt : ((w.untilt : OC (p := p)) : ℂ_[p]) =
        (((ξ₀.untilt : OC (p := p)) : ℂ_[p])) ^ (r jstar) *
          (((WittVector.constantCoeff (b jstar)).untilt : OC (p := p)) : ℂ_[p]) := by
      simp only [w, map_mul, map_pow]; push_cast; rfl
    rw [hw_untilt, norm_mul, norm_pow, norm_untilt_constantCoeff_xi (p := p),
      norm_untilt_eq_one_of_isUnit hbstar_unit, mul_one]
  have hz_gal : ∀ g : Gp p, (∀ a : k, g • ι a = ι a) → ‖g • z - z‖ ≤ ‖(p : ℂ_[p])‖ := by
    intro g hg_fix
    have hgal_x : (p : Acris (p := p)) ∣
        Acris.ofAinf (g • (xi (p := p) ^ (r jstar) * b jstar) - xi (p := p) ^ (r jstar) * b jstar) +
        (Acris.galAct g (y jstar) - y jstar) := by
      rcases hgal g hg_fix jstar with ⟨wg, hwg⟩
      refine ⟨wg, ?_⟩
      have hmap : Acris.ofAinf (g • (xi (p := p) ^ (r jstar) * b jstar) - xi (p := p) ^ (r jstar) * b jstar) =
          Acris.galAct g (Acris.ofAinf (xi (p := p) ^ (r jstar) * b jstar)) -
            Acris.ofAinf (xi (p := p) ^ (r jstar) * b jstar) := by
        rw [map_sub]; congr 1; exact (Acris.act_ofAinf (1, g) _).symm
      rw [hmap]
      have hgx : Acris.galAct g (x jstar) =
          Acris.galAct g (Acris.ofAinf (xi (p := p) ^ (r jstar) * b jstar)) + Acris.galAct g (y jstar) := by
        rw [hx_eq jstar]; exact (Acris.galAct (p := p) g).map_add' _ _
      rw [hgx, hx_eq jstar] at hwg
      linear_combination hwg
    have hy_gal : Acris.galAct g (y jstar) - y jstar ∈ Acris.pdFil (p := p) p :=
      Submodule.sub_mem _ (Acris.galAct_mem_pdFil g p (hy_pd jstar)) (hy_pd jstar)
    have hdvd := Acris.xi_pow_p_dvd_constantCoeff_of_mem_p_add_pdFil_p hy_gal hgal_x
    have hdvd_w : ξ₀ ^ p ∣ g • w - w := by
      have hcc_w : WittVector.constantCoeff (xi (p := p) ^ (r jstar) * b jstar) = w := by
        simp only [w, ξ₀, map_mul, map_pow]
      have hcc_gw : WittVector.constantCoeff (g • (xi (p := p) ^ (r jstar) * b jstar)) = g • w := by
        change g • WittVector.constantCoeff (xi (p := p) ^ (r jstar) * b jstar) = g • w
        rw [hcc_w]
      rw [map_sub, hcc_gw, hcc_w] at hdvd; exact hdvd
    have hcoeff_eq : (g • w).coeff 1 = w.coeff 1 := by
      rcases hdvd_w with ⟨q, hq⟩
      have h1 := congrArg (fun u : OFlat (p := p) => u.coeff 1) hq
      rw [map_sub, map_mul (PreTilt.coeff 1) (ξ₀ ^ p) q, xi_constantCoeff_p_coeff_one_local', zero_mul] at h1
      exact sub_eq_zero.mp h1
    have hp_dvd_oc : (p : OC (p := p)) ∣ g • w.untiltRoot 1 - w.untiltRoot 1 := by
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub,
        coeff_one_smul_oflat_local' g w, OFlat.mk_untiltRoot 1, hcoeff_eq, sub_self]
    rcases hp_dvd_oc with ⟨q, hq⟩
    have hcast : g • z - z = (p : ℂ_[p]) * ((q : OC (p := p)) : ℂ_[p]) := by
      simpa [z] using congrArg Subtype.val hq
    rw [hcast, norm_mul]
    calc ‖(p : ℂ_[p])‖ * ‖((q : OC (p := p)) : ℂ_[p])‖
        ≤ ‖(p : ℂ_[p])‖ * 1 := mul_le_mul_of_nonneg_left (mem_valRingCp.mp q.2) (norm_nonneg _)
      _ = ‖(p : ℂ_[p])‖ := mul_one _
  exact not_exists_norm_pow_eq_p_pow_of_smul_sub_le_finite hp5 ι hm₀_pos (by have := hr jstar; omega)
    z hz_norm hz_gal

/-- Helper: multiplication by `AcrisMod.mk 1 (Acris.tPrim ^ s)` is injective on
`TcrisHom (cyclicSimpleWittModOne k hperf d hd r' hr' u) P` when `∀ j, r' j + s < p - 1`. -/
private lemma tcrisHom_cyclicSimple_mul_tPrim_pow_injective
    {k : Type*} [Field k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p))
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p) (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    {d : ℕ} (hd : 0 < d) (r' : Fin d → ℕ) (s : ℕ) (hrs : ∀ j : Fin d, r' j + s < p - 1) (u : kˣ)
    (t : TcrisHom (FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r'
        (fun j => lt_of_le_of_lt (Nat.le_add_right _ s) (hrs j)) u)
      (AcrisModUnramTarget (p := p) ι 1 ψ hfix))
    (hmul0 : let t0 : AcrisMod (p := p) 1 := t.toLinearMap (Pi.single ⟨0, hd⟩ (1 : k))
      t0 * AcrisMod.mk 1 (Acris.tPrim (p := p) ^ s) = 0) :
    t = 0 := by
  have : Fact p.Prime := ⟨hp.out⟩
  have hr' : ∀ j, r' j < p - 1 := fun j => lt_of_le_of_lt (Nat.le_add_right _ s) (hrs j)
  obtain ⟨π, hπ⟩ := exists_oflat_root_xi (p := p) hd
  obtain ⟨Φ⟩ := exists_leadingTermMap_cyclicSimpleWittModOne (p := p) hperf ι ψ hfix hd r' hr' u hπ
  apply Φ.injective
  rw [map_zero]
  obtain ⟨x₀, b₀, y₀, c₀, hy₀, hmk₀, heq₀, hc₀⟩ := Φ.exists_lift t
  rw [Φ.eq_of_lift t x₀ b₀ y₀ hy₀ hmk₀ heq₀ c₀ hc₀]
  obtain ⟨uT, huT⟩ := Acris.associated_mu_tPrim (p := p)
  obtain ⟨uA, zU, hzU, huA_eq⟩ := Acris.exists_ofAinf_add_mem_pdFil (uT.val ^ s)
  -- `constantCoeff uA` is a unit in `OFlat` (since `uT^s` is a unit in `Acris`).
  have huA_unit : IsUnit (WittVector.constantCoeff uA) := by
    obtain ⟨vA, zV, hzV, hvA_eq⟩ := Acris.exists_ofAinf_add_mem_pdFil (uT⁻¹.val ^ s)
    have hmul1 : (Acris.ofAinf uA + zU) * (Acris.ofAinf vA + zV) = 1 := by
      rw [← huA_eq, ← hvA_eq, ← mul_pow, uT.mul_inv, one_pow]
    have hp_dvd : (p : Acris (p := p)) ∣
        Acris.ofAinf (uA * vA - 1) + (Acris.ofAinf uA * zV + zU * Acris.ofAinf vA + zU * zV) := by
      have h0 : Acris.ofAinf (uA * vA - 1) + (Acris.ofAinf uA * zV + zU * Acris.ofAinf vA + zU * zV) = 0 := by
        rw [map_sub, map_mul, map_one]; linear_combination hmul1
      rw [h0]; exact dvd_zero _
    have hz_mem : Acris.ofAinf uA * zV + zU * Acris.ofAinf vA + zU * zV ∈ Acris.pdFil (p := p) p :=
      Submodule.add_mem _ (Submodule.add_mem _ (Ideal.mul_mem_left _ _ hzV) (Ideal.mul_mem_right _ _ hzU))
        (Ideal.mul_mem_right _ _ hzU)
    have hdvd := Acris.xi_pow_p_dvd_constantCoeff_of_mem_p_add_pdFil_p hz_mem hp_dvd
    rcases hdvd with ⟨q, hq⟩
    have hres := congrArg (IsLocalRing.residue (OFlat (p := p))) hq
    simp only [map_sub, map_mul, map_one, map_pow, (constantCoeff_xi_eq_pow_tau (p := p)).2.2,
      zero_pow hp.out.ne_zero, zero_mul] at hres
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
    intro h0
    rw [h0, zero_mul, zero_sub, neg_eq_zero] at hres
    exact one_ne_zero hres
  -- `p ∣ x₀ * tPrim^s`, which expands as `ofAinf (xi^(r' 0 + s) * (tau^s * uA * b₀)) + y_tot`.
  have hp_dvd : (p : Acris (p := p)) ∣ x₀ * Acris.tPrim (p := p) ^ s := by
    have hmk : AcrisMod.mk (p := p) 1 (x₀ * Acris.tPrim (p := p) ^ s) = 0 := by
      rw [map_mul, hmk₀]; exact hmul0
    have hmem := (Ideal.Quotient.eq_zero_iff_mem).mp hmk
    rwa [pow_one, Ideal.mem_span_singleton] at hmem
  have htPrim_eq : Acris.tPrim (p := p) ^ s =
      Acris.ofAinf (xi (p := p) ^ s * tau (p := p) ^ s * uA) +
        Acris.ofAinf (mu (p := p) ^ s) * zU := by
    rw [← huT, mul_pow, huA_eq, mul_add, ← map_pow, ← map_mul]
    congr 1; apply congrArg Acris.ofAinf; rw [← xi_mul_tau, mul_pow]
  have hprod_eq : x₀ * Acris.tPrim (p := p) ^ s =
      Acris.ofAinf (xi (p := p) ^ (r' ⟨0, hd⟩ + s) * (tau (p := p) ^ s * uA * b₀)) +
        (Acris.ofAinf (xi (p := p) ^ (r' ⟨0, hd⟩) * b₀) * (Acris.ofAinf (mu (p := p) ^ s) * zU) +
          y₀ * Acris.tPrim (p := p) ^ s) := by
    conv_lhs => rw [heq₀, htPrim_eq]
    have h1 : Acris.ofAinf (xi (p := p) ^ (r' ⟨0, hd⟩) * b₀) *
          Acris.ofAinf (xi (p := p) ^ s * tau (p := p) ^ s * uA) =
        Acris.ofAinf (xi (p := p) ^ (r' ⟨0, hd⟩ + s) * (tau (p := p) ^ s * uA * b₀)) := by
      rw [← map_mul]; apply congrArg Acris.ofAinf; rw [pow_add]; ring
    rw [add_mul, mul_add, h1, ← htPrim_eq]; ring
  have hy_tot : Acris.ofAinf (xi (p := p) ^ (r' ⟨0, hd⟩) * b₀) * (Acris.ofAinf (mu (p := p) ^ s) * zU) +
      y₀ * Acris.tPrim (p := p) ^ s ∈ Acris.pdFil (p := p) p :=
    Submodule.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ hzU)) (Ideal.mul_mem_right _ _ hy₀)
  rw [hprod_eq] at hp_dvd
  have hdvd := Acris.xi_pow_p_dvd_constantCoeff_of_mem_p_add_pdFil_p hy_tot hp_dvd
  simp only [map_mul, map_pow, hc₀] at hdvd
  set ξ₀ := WittVector.constantCoeff (xi (p := p))
  have hξ_ne : ξ₀ ≠ 0 := (constantCoeff_xi_eq_pow_tau (p := p)).2.1
  have hπ_ne : π ≠ 0 := by
    intro h0
    have hM_pos : 0 < p ^ d - 1 := by
      have h1 : 2 ≤ p ^ d := le_trans hp.out.two_le (by simpa using Nat.pow_le_pow_right hp.out.pos hd)
      omega
    exact hξ_ne (by rw [← hπ, h0, zero_pow (Nat.ne_of_gt hM_pos)])
  -- Cancel `ξ₀ ^ (r' 0 + s)` (since `r' 0 + s < p - 1`, `p - (r' 0 + s) ≥ 2 ≥ 1`).
  have hξ_dvd : ξ₀ ∣ (WittVector.constantCoeff (tau (p := p))) ^ s * WittVector.constantCoeff uA *
      (c₀ * π ^ (cyclicWeightNat p hd r' ⟨0, hd⟩)) := by
    rcases hdvd with ⟨q, hq⟩
    have hsplit : p = (r' ⟨0, hd⟩ + s) + 1 + (p - 1 - (r' ⟨0, hd⟩ + s)) := by have := hrs ⟨0, hd⟩; omega
    refine ⟨ξ₀ ^ (p - 1 - (r' ⟨0, hd⟩ + s)) * q, ?_⟩
    apply mul_left_cancel₀ (pow_ne_zero (r' ⟨0, hd⟩ + s) hξ_ne)
    calc ξ₀ ^ (r' ⟨0, hd⟩ + s) * ((WittVector.constantCoeff (tau (p := p))) ^ s * WittVector.constantCoeff uA *
            (c₀ * π ^ (cyclicWeightNat p hd r' ⟨0, hd⟩)))
        = ξ₀ ^ p * q := hq
      _ = ξ₀ ^ ((r' ⟨0, hd⟩ + s) + 1 + (p - 1 - (r' ⟨0, hd⟩ + s))) * q := by rw [← hsplit]
      _ = ξ₀ ^ (r' ⟨0, hd⟩ + s) * (ξ₀ * (ξ₀ ^ (p - 1 - (r' ⟨0, hd⟩ + s)) * q)) := by
            rw [pow_add, pow_add, pow_one]; ring
  -- Express `constantCoeff tau` as `u_τ * π ^ Q` where `Q = ∑ m : Fin d, p ^ (d - 1 - m)`.
  let Q : ℕ := ∑ m : Fin d, p ^ (d - 1 - m.val)
  have hQ : (p - 1) * Q = p ^ d - 1 := geom_sum_rev_mul p d hp.out.one_le
  have htau_pow : (WittVector.constantCoeff (tau (p := p))) ^ (p - 1) = (π ^ Q) ^ (p - 1) := by
    rw [← (constantCoeff_xi_eq_pow_tau (p := p)).1]
    change ξ₀ = (π ^ Q) ^ (p - 1)
    rw [← hπ, ← pow_mul, mul_comm Q (p - 1), hQ]
  have htau_assoc : ∃ uτ : (OFlat (p := p))ˣ, WittVector.constantCoeff (tau (p := p)) = uτ.val * π ^ Q := by
    have hπQ_ne : (π ^ Q) ^ (p - 1) ≠ 0 := by rw [← pow_mul, mul_comm Q (p - 1), hQ, hπ]; exact hξ_ne
    have htau_ne : (WittVector.constantCoeff (tau (p := p))) ^ (p - 1) ≠ 0 := by
      rw [← (constantCoeff_xi_eq_pow_tau (p := p)).1]; exact hξ_ne
    have hp1_pos : 0 < p - 1 := by have := hp.out.two_le; omega
    rcases ValuationRing.dvd_total (π ^ Q) (WittVector.constantCoeff (tau (p := p))) with ⟨a, ha⟩ | ⟨a, ha⟩
    · have ha_pow : a ^ (p - 1) = 1 := by
        apply mul_right_cancel₀ hπQ_ne
        rw [one_mul, ← mul_pow, mul_comm a, ← ha, htau_pow]
      have ha_u : IsUnit a := isUnit_iff_exists_inv.mpr ⟨a ^ (p - 1 - 1), by
        rw [← _root_.pow_succ', Nat.sub_add_cancel hp1_pos, ha_pow]⟩
      obtain ⟨uτ, rfl⟩ := ha_u
      exact ⟨uτ, by rw [ha, mul_comm]⟩
    · have ha_pow : a ^ (p - 1) = 1 := by
        apply mul_right_cancel₀ htau_ne
        rw [one_mul, ← mul_pow, mul_comm a, ← ha, htau_pow]
      have ha_u : IsUnit a := isUnit_iff_exists_inv.mpr ⟨a ^ (p - 1 - 1), by
        rw [← _root_.pow_succ', Nat.sub_add_cancel hp1_pos, ha_pow]⟩
      obtain ⟨uτ, rfl⟩ := ha_u
      exact ⟨uτ⁻¹, by calc WittVector.constantCoeff (tau (p := p))
          = (WittVector.constantCoeff (tau (p := p)) * uτ.val) * uτ⁻¹.val := by rw [mul_assoc, Units.mul_inv, mul_one]
        _ = π ^ Q * uτ⁻¹.val := by rw [← ha]
        _ = uτ⁻¹.val * π ^ Q := mul_comm _ _⟩
  obtain ⟨uτ, huτ⟩ := htau_assoc
  have hN_sum : s * Q + cyclicWeightNat p hd r' ⟨0, hd⟩ = cyclicWeightNat p hd (fun j => r' j + s) ⟨0, hd⟩ := by
    unfold cyclicWeightNat
    dsimp only [Q]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => by ring
  have hN_lt : cyclicWeightNat p hd (fun j => r' j + s) ⟨0, hd⟩ < p ^ d - 1 :=
    cyclicWeightNat_lt (p := p) hd hrs ⟨0, hd⟩
  -- Cancel `π ^ (s * Q + N')` from `π ^ (p^d - 1) ∣ uτ^s * uA * c₀ * π ^ (s * Q + N')`.
  rw [← hπ, huτ, mul_pow] at hξ_dvd
  have hπ_dvd_c : π ∣ c₀ := by
    rcases hξ_dvd with ⟨q, hq⟩
    obtain ⟨uA_u, huA_u⟩ := huA_unit
    rw [← huA_u] at hq
    have hsplit : p ^ d - 1 = (s * Q + cyclicWeightNat p hd r' ⟨0, hd⟩) + 1 +
        (p ^ d - 1 - 1 - (s * Q + cyclicWeightNat p hd r' ⟨0, hd⟩)) := by omega
    refine ⟨(uτ⁻¹.val ^ s * uA_u⁻¹.val) * (π ^ (p ^ d - 1 - 1 - (s * Q + cyclicWeightNat p hd r' ⟨0, hd⟩)) * q), ?_⟩
    apply mul_right_cancel₀ (pow_ne_zero (s * Q + cyclicWeightNat p hd r' ⟨0, hd⟩) hπ_ne)
    have hL : (uτ.val ^ s * uA_u.val) * (c₀ * π ^ (s * Q + cyclicWeightNat p hd r' ⟨0, hd⟩)) =
        π ^ (p ^ d - 1) * q := by
      calc (uτ.val ^ s * uA_u.val) * (c₀ * π ^ (s * Q + cyclicWeightNat p hd r' ⟨0, hd⟩))
          = uτ.val ^ s * (π ^ Q) ^ s * uA_u.val * (c₀ * π ^ (cyclicWeightNat p hd r' ⟨0, hd⟩)) := by
              rw [pow_add, ← pow_mul, mul_comm Q s]; ring
        _ = π ^ (p ^ d - 1) * q := hq
    have hmul_inv := congrArg ((uτ⁻¹.val ^ s * uA_u⁻¹.val) * ·) hL
    have hcancel : (uτ⁻¹.val ^ s * uA_u⁻¹.val) * (uτ.val ^ s * uA_u.val) = 1 := by
      calc (uτ⁻¹.val ^ s * uA_u⁻¹.val) * (uτ.val ^ s * uA_u.val)
          = (uτ⁻¹.val * uτ.val) ^ s * (uA_u⁻¹.val * uA_u.val) := by rw [mul_pow]; ring
        _ = 1 := by rw [uτ.inv_mul, uA_u.inv_mul, one_pow, mul_one]
    rw [← mul_assoc, hcancel, one_mul] at hmul_inv
    rw [hmul_inv]
    conv_lhs => rw [hsplit]
    rw [pow_add, pow_add, pow_one]; ring
  rcases hπ_dvd_c with ⟨q, rfl⟩
  have hπ_res : IsLocalRing.residue (OFlat (p := p)) π = 0 := by
    have h1 : (IsLocalRing.residue (OFlat (p := p)) π) ^ (p ^ d - 1) = 0 := by
      rw [← map_pow, hπ, (constantCoeff_xi_eq_pow_tau (p := p)).2.2]
    exact eq_zero_of_pow_eq_zero h1
  rw [map_mul, hπ_res, zero_mul]

private lemma tcrisHom_of_cyclicTuple
    {k : Type*} [Field k] [CharP k p]
    (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p))
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p)
    (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    {d : ℕ} (hd : 0 < d) (r_any : Fin d → ℕ) (hr_any : ∀ j, r_any j < p - 1)
    (uM : kˣ)
    (w : Fin d → AcrisMod (p := p) 1) (hw_fil : ∀ j, w j ∈ AcrisMod.fil (p := p) 1 (r_any j))
    (hw_fix : ∀ j,
      letI : Fact p.Prime := ⟨hp.out⟩
      let eW := WittMod.equivModOne p hperf
      let uk : Fin d → kˣ := fun j => if (finNext hd j).val = 0 then uM else 1
      AcrisMod.divFrob 1 (r_any j) (Nat.le_of_lt (hr_any j)) ⟨w j, hw_fil j⟩ =
        AcrisMod.ofWittMod (p := p) ι 1 (eW.symm (uk j).val) * w (finNext hd j)) :
    letI : Fact p.Prime := ⟨hp.out⟩
    ∃ t : TcrisHom (FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r_any hr_any uM)
        (AcrisModUnramTarget (p := p) ι 1 ψ hfix),
      ∀ j : Fin d, (t.toLinearMap (Pi.single j (1 : k)) : AcrisMod (p := p) 1) = w j := by
  have : Fact p.Prime := ⟨hp.out⟩
  let eW := WittMod.equivModOne p hperf
  let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
  let uk : Fin d → kˣ := fun j => if (finNext hd j).val = 0 then uM else 1
  let M_any := FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r_any hr_any uM
  have hp0_A : (p : AcrisMod (p := p) 1) = 0 := by
    simpa [pow_one] using AcrisMod.natCast_p_pow_eq_zero' (p := p) 1
  let tLin : M_any.Carrier →ₗ[WittMod p k 1] P.Carrier :=
    { toFun := fun (v : Fin d → k) => ∑ j : Fin d, AcrisMod.ofWittMod (p := p) ι 1 (eW.symm (v j)) * w j
      map_add' := fun v₁ v₂ => by
        change ∑ j : Fin d, AcrisMod.ofWittMod (p := p) ι 1 (eW.symm (v₁ j + v₂ j)) * w j =
          (∑ j : Fin d, AcrisMod.ofWittMod (p := p) ι 1 (eW.symm (v₁ j)) * w j) +
            ∑ j : Fin d, AcrisMod.ofWittMod (p := p) ι 1 (eW.symm (v₂ j)) * w j
        simp only [map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        change ∑ j : Fin d, AcrisMod.ofWittMod (p := p) ι 1 (eW.symm (eW c * v j)) * w j =
          AcrisMod.ofWittMod (p := p) ι 1 c * ∑ j : Fin d, AcrisMod.ofWittMod (p := p) ι 1 (eW.symm (v j)) * w j
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, eW.symm_apply_apply, map_mul, mul_assoc] }
  have ht_fil : ∀ i ≤ p - 1, Submodule.map tLin (M_any.fil i) ≤ P.fil i := by
    intro i _ y ⟨v, hv, hy⟩
    subst hy
    let vf : Fin d → k := v
    change ∑ j : Fin d, AcrisMod.ofWittMod (p := p) ι 1 (eW.symm (vf j)) * w j ∈ P.fil i
    refine Submodule.sum_mem (P.fil i) fun j _ => ?_
    by_cases h : i ≤ r_any j
    · change AcrisMod.ofWittMod (p := p) ι 1 (eW.symm (vf j)) * w j ∈ AcrisMod.fil (p := p) 1 i
      exact Ideal.mul_mem_left _ _ (AcrisMod.fil_antitone 1 h (hw_fil j))
    · have hv0 : vf j = 0 := hv j (by omega)
      change AcrisMod.ofWittMod (p := p) ι 1 (eW.symm (vf j)) * w j ∈ P.fil i
      rw [hv0, map_zero, map_zero, zero_mul]; exact Submodule.zero_mem _
  have ht_comm : ∀ i (hi : i ≤ p - 1) (v : M_any.fil i),
      tLin (M_any.divFrob i v) = P.divFrob i hi ⟨tLin v.1, ht_fil i hi ⟨v.1, v.2, rfl⟩⟩ := by
    intro i hi v
    let vf : Fin d → k := v.1
    have hterm_mem : ∀ j : Fin d, AcrisMod.ofWittMod (p := p) ι 1 (eW.symm (vf j)) * w j ∈ AcrisMod.fil (p := p) 1 i :=
      fun j => by
        by_cases h : i ≤ r_any j
        · exact Ideal.mul_mem_left _ _ (AcrisMod.fil_antitone 1 h (hw_fil j))
        · have hv0 : vf j = 0 := v.2 j (by omega)
          rw [hv0, map_zero, map_zero, zero_mul]; exact Submodule.zero_mem _
    have hsum_sub : (⟨tLin v.1, ht_fil i hi ⟨v.1, v.2, rfl⟩⟩ : (AcrisMod.fil (p := p) 1 i).restrictScalars ℤ_[p]) =
        ∑ j : Fin d, ⟨AcrisMod.ofWittMod (p := p) ι 1 (eW.symm (vf j)) * w j, hterm_mem j⟩ :=
      Subtype.ext (by change ∑ j : Fin d, AcrisMod.ofWittMod (p := p) ι 1 (eW.symm (vf j)) * w j = _; simp)
    change ∑ j' : Fin d, AcrisMod.ofWittMod (p := p) ι 1 (eW.symm (if r_any (finPrev hd j') = i then
        (if j'.val = 0 then uM.val else 1) * (vf (finPrev hd j')) ^ p else 0)) * w j' =
      AcrisMod.divFrob 1 i hi ⟨tLin v.1, ht_fil i hi ⟨v.1, v.2, rfl⟩⟩
    rw [hsum_sub, map_sum]
    have hlhs : (∑ j' : Fin d, AcrisMod.ofWittMod (p := p) ι 1 (eW.symm (if r_any (finPrev hd j') = i then
          (if j'.val = 0 then uM.val else 1) * (vf (finPrev hd j')) ^ p else 0)) * w j') =
        ∑ j : Fin d, AcrisMod.ofWittMod (p := p) ι 1 (eW.symm (if r_any j = i then
          (uk j).val * (vf j) ^ p else 0)) * w (finNext hd j) := by
      refine Fintype.sum_equiv ⟨finPrev hd, finNext hd, finNext_finPrev hd, finPrev_finNext hd⟩ _ _ fun j' => ?_
      simp only [Equiv.coe_fn_mk, finNext_finPrev, uk]
      split_ifs <;> rfl
    rw [hlhs]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : r_any j = i
    · simp only [h, ↓reduceIte]
      subst h
      obtain ⟨wl, hwl_pd, hwl_mk⟩ := (AcrisMod.mem_fil_iff (p := p) 1 (r_any j) (w j)).mp (hw_fil j)
      let cA : Acris (p := p) := Acris.ofAinf (WittVector.teichmuller p (ι (vf j)))
      have hcA_mk : AcrisMod.ofWittMod (p := p) ι 1 (eW.symm (vf j)) = AcrisMod.mk 1 cA := by
        have heq : eW.symm (vf j) = WittMod.mk p k 1 (WittVector.teichmuller p (vf j)) := by
          apply eW.injective; rw [eW.apply_symm_apply, WittMod.equivModOne_mk, WittVector.teichmuller_coeff_zero]
        rw [heq, AcrisMod.ofWittMod_mk]
        congr 1; exact congrArg Acris.ofAinf (WittVector.map_teichmuller p ι (vf j))
      have hsub : (⟨AcrisMod.ofWittMod (p := p) ι 1 (eW.symm (vf j)) * w j, hterm_mem j⟩ :
            (AcrisMod.fil (p := p) 1 (r_any j)).restrictScalars ℤ_[p]) =
          ⟨AcrisMod.mk 1 (wl * cA), Ideal.mem_map_of_mem _ (Ideal.mul_mem_right _ _ hwl_pd)⟩ :=
        Subtype.ext (by
          change AcrisMod.ofWittMod (p := p) ι 1 (eW.symm (vf j)) * w j = AcrisMod.mk 1 (wl * cA)
          rw [hcA_mk, ← hwl_mk, map_mul, mul_comm])
      rw [hsub, AcrisMod.divFrob_mk 1 (r_any j) hi ⟨wl * cA, Ideal.mul_mem_right _ _ hwl_pd⟩,
        Acris.divFrob_mul_right (r_any j) hi ⟨wl, hwl_pd⟩ cA, map_mul (AcrisMod.mk (p := p) 1)]
      have hdiv_w : AcrisMod.mk 1 (Acris.divFrob (r_any j) hi ⟨wl, hwl_pd⟩) =
          AcrisMod.ofWittMod (p := p) ι 1 (eW.symm (uk j).val) * w (finNext hd j) := by
        have h1 := AcrisMod.divFrob_mk 1 (r_any j) hi ⟨wl, hwl_pd⟩
        have hsubw : (⟨AcrisMod.mk 1 wl, Ideal.mem_map_of_mem _ hwl_pd⟩ :
              (AcrisMod.fil (p := p) 1 (r_any j)).restrictScalars ℤ_[p]) = ⟨w j, hw_fil j⟩ := Subtype.ext hwl_mk
        rw [hsubw, hw_fix j] at h1; exact h1.symm
      have hfrob_cA : AcrisMod.mk (p := p) 1 (Acris.frob cA) =
          AcrisMod.ofWittMod (p := p) ι 1 (eW.symm ((vf j) ^ p)) := by
        have heq : eW.symm ((vf j) ^ p) = WittMod.mk p k 1 (WittVector.teichmuller p ((vf j) ^ p)) := by
          apply eW.injective; rw [eW.apply_symm_apply, WittMod.equivModOne_mk, WittVector.teichmuller_coeff_zero]
        rw [heq, AcrisMod.ofWittMod_mk, Acris.frob, Acris.act_ofAinf]
        congr 1
        change Acris.ofAinf (frobEnd (WittVector.teichmuller p (ι (vf j)))) =
          Acris.ofAinf (WittVector.map ι (WittVector.teichmuller p ((vf j) ^ p)))
        rw [frobEnd_teichmuller, WittVector.map_teichmuller, ← map_pow (WittVector.teichmuller p), map_pow ι]
      rw [hdiv_w, hfrob_cA, map_mul, map_mul]; ring
    · simp only [h, ↓reduceIte, map_zero, map_zero, zero_mul]
      by_cases hlt : i < r_any j
      · have hmem1 : AcrisMod.ofWittMod (p := p) ι 1 (eW.symm (vf j)) * w j ∈ AcrisMod.fil (p := p) 1 (i + 1) :=
          Ideal.mul_mem_left _ _ (AcrisMod.fil_antitone 1 (by omega) (hw_fil j))
        obtain ⟨al, hal_pd, hal_mk⟩ := (AcrisMod.mem_fil_iff (p := p) 1 (i + 1) _).mp hmem1
        have hsub : (⟨AcrisMod.ofWittMod (p := p) ι 1 (eW.symm (vf j)) * w j, hterm_mem j⟩ :
              (AcrisMod.fil (p := p) 1 i).restrictScalars ℤ_[p]) =
            ⟨AcrisMod.mk 1 al, Ideal.mem_map_of_mem _ (Acris.pdFil_antitone (Nat.le_succ i) hal_pd)⟩ :=
          Subtype.ext hal_mk.symm
        rw [hsub, AcrisMod.divFrob_mk 1 i hi ⟨al, Acris.pdFil_antitone (Nat.le_succ i) hal_pd⟩,
          Acris.divFrob_succ (by have := hr_any j; omega) ⟨al, hal_pd⟩, map_mul, map_natCast, hp0_A, zero_mul]
      · have hv0 : vf j = 0 := v.2 j (by omega)
        have hsub0 : (⟨AcrisMod.ofWittMod (p := p) ι 1 (eW.symm (vf j)) * w j, hterm_mem j⟩ :
              (AcrisMod.fil (p := p) 1 i).restrictScalars ℤ_[p]) = 0 :=
          Subtype.ext (by change AcrisMod.ofWittMod (p := p) ι 1 (eW.symm (vf j)) * w j = 0; rw [hv0, map_zero, map_zero, zero_mul])
        rw [hsub0, map_zero]
  refine ⟨{ toLinearMap := tLin, map_fil := ht_fil, comm_divFrob := ht_comm }, fun j => ?_⟩
  change ∑ m : Fin d, AcrisMod.ofWittMod (p := p) ι 1 (eW.symm ((Pi.single j (1 : k) : Fin d → k) m)) * w m = w j
  rw [Finset.sum_eq_single j]
  · simp
  · intro m _ hmj; simp [Pi.single_eq_of_ne hmj]
  · intro h; exact absurd (Finset.mem_univ j) h

private lemma tcrisHom_cyclicSimple_mul_tPrim_pow_surjective
    {k : Type*} [Field k] [CharP k p]
    (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p))
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p)
    (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (hInertia : ∀ g ∈ inertiaGroup (Gp p) (intQpBar p), ∃ γ : Γ, ψ γ = g)
    {d : ℕ} (hd : 0 < d) (r : Fin d → ℕ) (hr : ∀ j : Fin d, r j < p - 1)
    (hprim : IsPrimitivePeriod hd r) (uM : kˣ)
    (s : ℕ) (hle : ∀ j : Fin d, s ≤ r j) :
    letI : Fact p.Prime := ⟨hp.out⟩
    let r' : Fin d → ℕ := fun j => r j - s
    let hr' : ∀ j, r' j < p - 1 := fun j => by dsimp only [r']; have := hr j; omega
    let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
    ∀ t : TcrisHom (FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r hr uM) P,
      ∃ t' : TcrisHom (FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r' hr' uM) P,
        ∀ j : Fin d,
          let a : AcrisMod (p := p) 1 := t'.toLinearMap (Pi.single j (1 : k))
          let b : AcrisMod (p := p) 1 := t.toLinearMap (Pi.single j (1 : k))
          a * AcrisMod.mk 1 (Acris.tPrim (p := p) ^ s) = b := by
  classical
  have : Fact p.Prime := ⟨hp.out⟩
  let eW := WittMod.equivModOne p hperf
  let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
  let uk : Fin d → kˣ := fun j => if (finNext hd j).val = 0 then uM else 1
  let r' : Fin d → ℕ := fun j => r j - s
  have hr' : ∀ j, r' j < p - 1 := fun j => by dsimp only [r']; have := hr j; omega
  have hprim' : IsPrimitivePeriod hd r' := by
    intro sh hsh
    refine hprim sh fun j => ?_
    have h1 := hsh j
    have h2 := hle ⟨(j.val + sh.val) % d, Nat.mod_lt _ hd⟩
    have h3 := hle j
    dsimp only [r'] at h1; omega
  let M := FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r hr uM
  let M' := FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r' hr' uM
  have hmul_hom : ∀ t' : TcrisHom M' P, ∃ t : TcrisHom M P,
      ∀ j : Fin d,
        let a : AcrisMod (p := p) 1 := t.toLinearMap (Pi.single j (1 : k))
        let b : AcrisMod (p := p) 1 := t'.toLinearMap (Pi.single j (1 : k))
        a = b * AcrisMod.mk 1 (Acris.tPrim (p := p) ^ s) := by
    intro t'
    let t'L : Fin d → AcrisMod (p := p) 1 := fun j => t'.toLinearMap (Pi.single j (1 : k))
    have hw_fil : ∀ j : Fin d, t'L j * AcrisMod.mk 1 (Acris.tPrim (p := p) ^ s) ∈
        AcrisMod.fil (p := p) 1 (r j) := fun j => by
      have he_fil : (Pi.single j (1 : k) : Fin d → k) ∈ M'.fil (r' j) :=
        fun m hm => Pi.single_eq_of_ne (fun h => by subst h; omega) 1
      have ht'_fil : t'L j ∈ AcrisMod.fil (p := p) 1 (r' j) :=
        t'.map_fil (r' j) (Nat.le_of_lt (hr' j)) ⟨Pi.single j (1 : k), he_fil, rfl⟩
      obtain ⟨xl, hxl_pd, hxl_mk⟩ := (AcrisMod.mem_fil_iff (p := p) 1 (r' j) _).mp ht'_fil
      have hpd : xl * Acris.tPrim (p := p) ^ s ∈ Acris.pdFil (p := p) (r j) := by
        have h1 := Acris.pdFil_mul_mem hxl_pd (Acris.tPrim_pow_mem_pdFil s)
        rwa [show r' j + s = r j from Nat.sub_add_cancel (hle j)] at h1
      rw [← hxl_mk, ← map_mul]; exact Ideal.mem_map_of_mem _ hpd
    refine tcrisHom_of_cyclicTuple (p := p) hperf ι ψ hfix hd r hr uM
      (fun j => t'L j * AcrisMod.mk 1 (Acris.tPrim (p := p) ^ s)) hw_fil (fun j => ?_)
    have he_fil : (Pi.single j (1 : k) : Fin d → k) ∈ M'.fil (r' j) :=
      fun m hm => Pi.single_eq_of_ne (fun h => by subst h; omega) 1
    have ht'_fil : t'L j ∈ AcrisMod.fil (p := p) 1 (r' j) :=
      t'.map_fil (r' j) (Nat.le_of_lt (hr' j)) ⟨Pi.single j (1 : k), he_fil, rfl⟩
    obtain ⟨xl, hxl_pd, hxl_mk⟩ := (AcrisMod.mem_fil_iff (p := p) 1 (r' j) _).mp ht'_fil
    have hpd : xl * Acris.tPrim (p := p) ^ s ∈ Acris.pdFil (p := p) (r j) := by
      have h1 := Acris.pdFil_mul_mem hxl_pd (Acris.tPrim_pow_mem_pdFil s)
      rwa [show r' j + s = r j from Nat.sub_add_cancel (hle j)] at h1
    have hsub1 : (⟨t'L j * AcrisMod.mk 1 (Acris.tPrim (p := p) ^ s), hw_fil j⟩ :
          (AcrisMod.fil (p := p) 1 (r j)).restrictScalars ℤ_[p]) =
        ⟨AcrisMod.mk 1 (xl * Acris.tPrim (p := p) ^ s), Ideal.mem_map_of_mem _ hpd⟩ :=
      Subtype.ext (by
        change t'L j * AcrisMod.mk 1 (Acris.tPrim (p := p) ^ s) = AcrisMod.mk 1 (xl * Acris.tPrim (p := p) ^ s)
        rw [← hxl_mk, map_mul])
    rw [hsub1, AcrisMod.divFrob_mk 1 (r j) (Nat.le_of_lt (hr j)) ⟨xl * Acris.tPrim (p := p) ^ s, hpd⟩]
    have hdiv_prod : Acris.divFrob (r j) (Nat.le_of_lt (hr j)) ⟨xl * Acris.tPrim (p := p) ^ s, hpd⟩ =
        Acris.divFrob (r' j) (Nat.le_of_lt (hr' j)) ⟨xl, hxl_pd⟩ * Acris.tPrim (p := p) ^ s := by
      apply Acris.p_pow_regular (p := p) (r j)
      change (p : Acris (p := p)) ^ (r j) * Acris.divFrob (r j) (Nat.le_of_lt (hr j)) _ = _
      rw [Acris.p_pow_mul_divFrob]
      change Acris.frob (xl * Acris.tPrim (p := p) ^ s) = _
      have hpow : (p : Acris (p := p)) ^ (r j) = (p : Acris (p := p)) ^ (r' j) * (p : Acris (p := p)) ^ s := by
        rw [← pow_add, Nat.sub_add_cancel (hle j)]
      rw [map_mul, map_pow, Acris.frob_tPrim, mul_pow, hpow]
      have h1 := Acris.p_pow_mul_divFrob (p := p) (r' j) (Nat.le_of_lt (hr' j)) ⟨xl, hxl_pd⟩
      change (p : Acris (p := p)) ^ (r' j) * Acris.divFrob (r' j) (Nat.le_of_lt (hr' j)) ⟨xl, hxl_pd⟩ =
        Acris.frob xl at h1
      rw [← h1]; ring
    rw [hdiv_prod, map_mul]
    have hcomm := t'.comm_divFrob (r' j) (Nat.le_of_lt (hr' j)) ⟨Pi.single j (1 : k), he_fil⟩
    let eNext : M'.Carrier := Pi.single (finNext hd j) (1 : k)
    have hdivM' : M'.divFrob (r' j) ⟨Pi.single j (1 : k), he_fil⟩ =
        eW.symm (uk j).val • eNext := by
      have h1 := FLModule.cyclicSimple_divFrob_single (p := p) k d hd r' hr' uM j
      change (FLModule.cyclicSimple (p := p) k d hd r' hr' uM).divFrob (r' j) ⟨Pi.single j (1 : k), he_fil⟩ =
        eW (eW.symm (uk j).val) • (Pi.single (finNext hd j) (1 : k) : Fin d → k)
      rw [eW.apply_symm_apply]; simpa [uk, apply_ite Units.val] using h1
    rw [hdivM', t'.toLinearMap.map_smul] at hcomm
    have hsub2 : (⟨AcrisMod.mk 1 xl, Ideal.mem_map_of_mem _ hxl_pd⟩ :
          (AcrisMod.fil (p := p) 1 (r' j)).restrictScalars ℤ_[p]) =
        ⟨t'L j, ht'_fil⟩ := Subtype.ext hxl_mk
    have hdiv_xl : AcrisMod.mk 1 (Acris.divFrob (r' j) (Nat.le_of_lt (hr' j)) ⟨xl, hxl_pd⟩) =
        AcrisMod.ofWittMod (p := p) ι 1 (eW.symm (uk j).val) * t'L (finNext hd j) := by
      rw [← AcrisMod.divFrob_mk 1 (r' j) (Nat.le_of_lt (hr' j)) ⟨xl, hxl_pd⟩, hsub2]
      exact hcomm.symm
    rw [hdiv_xl, mul_assoc]
  let μ : TcrisHom M' P → TcrisHom M P := fun t' => (hmul_hom t').choose
  have hμ_spec : ∀ (t' : TcrisHom M' P) (j : Fin d),
      let a : AcrisMod (p := p) 1 := (μ t').toLinearMap (Pi.single j (1 : k))
      let b : AcrisMod (p := p) 1 := t'.toLinearMap (Pi.single j (1 : k))
      a = b * AcrisMod.mk 1 (Acris.tPrim (p := p) ^ s) :=
    fun t' => (hmul_hom t').choose_spec
  have hμ_inj : Function.Injective μ := by
    intro t₁ t₂ heq
    apply sub_eq_zero.mp
    refine tcrisHom_cyclicSimple_mul_tPrim_pow_injective (p := p) hperf ι ψ hfix hd r' s
      (fun j => by dsimp only [r']; rw [Nat.sub_add_cancel (hle j)]; exact hr j) uM (t₁ - t₂) ?_
    let a₁ : AcrisMod (p := p) 1 := t₁.toLinearMap (Pi.single ⟨0, hd⟩ (1 : k))
    let a₂ : AcrisMod (p := p) 1 := t₂.toLinearMap (Pi.single ⟨0, hd⟩ (1 : k))
    have h1 := congrArg (fun f : TcrisHom M P => (f.toLinearMap (Pi.single ⟨0, hd⟩ (1 : k)) : AcrisMod (p := p) 1)) heq
    have hs1 := hμ_spec t₁ ⟨0, hd⟩
    have hs2 := hμ_spec t₂ ⟨0, hd⟩
    dsimp only at hs1 hs2 ⊢
    rw [hs1, hs2] at h1
    have hsub_t : ((t₁ - t₂).toLinearMap (Pi.single ⟨0, hd⟩ (1 : k)) : AcrisMod (p := p) 1) = a₁ - a₂ := by
      rw [sub_eq_add_neg]; exact (sub_eq_add_neg a₁ a₂).symm
    rw [hsub_t, sub_mul, h1, sub_self]
  obtain ⟨π, hπ⟩ := exists_oflat_root_xi (p := p) hd
  obtain ⟨ΦM⟩ := exists_leadingTermMap_cyclicSimpleWittModOne (p := p) hperf ι ψ hfix hd r hr uM hπ
  obtain ⟨ΦM'⟩ := exists_leadingTermMap_cyclicSimpleWittModOne (p := p) hperf ι ψ hfix hd r' hr' uM hπ
  obtain ⟨_, _, _, ΨM, _⟩ := ΦM.equivResSubfield hInertia hprim hπ
  obtain ⟨_, _, _, ΨM', _⟩ := ΦM'.equivResSubfield hInertia hprim' hπ
  obtain ⟨hKd_ft, _⟩ := resSubfield_card (p := p) hd
  let _ : Fintype (resSubfield p d) := hKd_ft
  let _ : Fintype (TcrisHom M P) := Fintype.ofEquiv (resSubfield p d) ΨM.symm.toEquiv
  let _ : Fintype (TcrisHom M' P) := Fintype.ofEquiv (resSubfield p d) ΨM'.symm.toEquiv
  have hcard_eq : Fintype.card (TcrisHom M' P) = Fintype.card (TcrisHom M P) := by
    rw [Fintype.card_congr ΨM'.toEquiv, Fintype.card_congr ΨM.toEquiv]
  have hμ_surj : Function.Surjective μ :=
    ((Fintype.bijective_iff_injective_and_card μ).mpr ⟨hμ_inj, hcard_eq⟩).2
  dsimp only
  intro t
  obtain ⟨t', rfl⟩ := hμ_surj t
  exact ⟨t', fun j => (hμ_spec t' j).symm⟩

set_option maxHeartbeats 1600000 in
private lemma cr_le_all_x_contradiction
    (hp5 : 5 ≤ p)
    {k : Type*} [Field k] [CharP k p] [Fintype k]
    (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p))
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p)
    (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    {d : ℕ} (hd : 0 < d) (r : Fin d → ℕ) (hr : ∀ j : Fin d, r j < p - 1)
    (uM : kˣ) (s : ℕ) (uA : (@WittMod p ⟨hp.out⟩ k _ 1)ˣ)
    (hle : ∀ j : Fin d, s ≤ r j) (j_hi : Fin d) (hj_hi : s < r j_hi)
    (cW : Fin d → @WittMod p ⟨hp.out⟩ k _ 1)
    (hcW_norm : ∀ j : Fin d, r (finNext hd j) = s → cW j = 0)
    (hnot : ∃ j : Fin d, cW j ≠ 0)
    (αA : (OFlat (p := p))ˣ)
    (hαA_pow : αA.val ^ (p - 1) = ι ((WittMod.equivModOne p hperf) uA.val))
    (y : Fin d → AcrisMod (p := p) 1)
    (hgal_y : ∀ g : Gp p, (∀ a : k, g • ι a = ι a) → ∀ j : Fin d,
      AcrisMod.galAct (p := p) 1 g (y j) = ((cyclotomicGp (p := p) g : ℤ_[p]) ^ s) • y j)
    (x' : Fin d → AcrisMod (p := p) 1)
    (hx'_fil : ∀ j, x' j ∈ AcrisMod.fil (p := p) 1 (r j - s))
    (hx'_mul : ∀ j, x' j * AcrisMod.mk 1 (Acris.tPrim (p := p) ^ s) = y j)
    (hx'_div : ∀ j,
      letI : Fact p.Prime := ⟨hp.out⟩
      let eW := WittMod.equivModOne p hperf
      let uk : Fin d → kˣ := fun j => if (finNext hd j).val = 0 then uM else 1
      let vW : Fin d → (WittMod p k 1)ˣ := fun j => uA⁻¹ * Units.map eW.symm.toMonoidHom (uk j)
      AcrisMod.divFrob 1 (r j - s) (by have := hr j; omega) ⟨x' j, hx'_fil j⟩ -
        AcrisMod.ofWittMod (p := p) ι 1 (vW j).val * x' (finNext hd j) =
      AcrisMod.ofWittMod (p := p) ι 1 (uA.inv * cW j)) :
    False := by
  classical
  have : Fact p.Prime := ⟨hp.out⟩
  let eW := WittMod.equivModOne p hperf
  let uk : Fin d → kˣ := fun j => if (finNext hd j).val = 0 then uM else 1
  let uAk : kˣ := Units.map eW.toMonoidHom uA
  let vW : Fin d → (WittMod p k 1)ˣ := fun j => uA⁻¹ * Units.map eW.symm.toMonoidHom (uk j)
  let r' : Fin d → ℕ := fun j => r j - s
  have hr' : ∀ j, r' j < p - 1 := fun j => by dsimp only [r']; have := hr j; omega
  let tαA : Acris (p := p) := Acris.ofAinf (WittVector.teichmuller p αA.val)
  let tαAInv : Acris (p := p) := Acris.ofAinf (WittVector.teichmuller p αA.inv)
  have htαA_inv : tαA * tαAInv = 1 := by
    dsimp only [tαA, tαAInv]
    rw [← map_mul, ← map_mul (WittVector.teichmuller p), αA.val_inv, map_one (WittVector.teichmuller p), map_one]
  have htαA_frob : Acris.frob tαA = Acris.ofWitt ι (WittVector.teichmuller p uAk.val) * tαA := by
    have hα_frob : αA.val ^ p = ι uAk.val * αA.val := by
      calc αA.val ^ p = αA.val ^ ((p - 1) + 1) := by rw [Nat.sub_add_cancel hp.out.pos]
        _ = αA.val ^ (p - 1) * αA.val := pow_succ _ _
        _ = ι uAk.val * αA.val := by rw [hαA_pow]; rfl
    rw [Acris.frob, Acris.act_ofAinf]
    change Acris.ofAinf (frobEnd (WittVector.teichmuller p αA.val)) =
      Acris.ofAinf (WittVector.map ι (WittVector.teichmuller p uAk.val)) * Acris.ofAinf (WittVector.teichmuller p αA.val)
    rw [← map_mul, WittVector.map_teichmuller, ← map_mul (WittVector.teichmuller p), ← hα_frob,
      frobEnd_teichmuller, ← map_pow (WittVector.teichmuller p)]
  have huA_mk : AcrisMod.ofWittMod (p := p) ι 1 uA.val =
      AcrisMod.mk 1 (Acris.ofWitt ι (WittVector.teichmuller p uAk.val)) := by
    have heq : uA.val = WittMod.mk p k 1 (WittVector.teichmuller p uAk.val) := by
      apply eW.injective; rw [WittMod.equivModOne_mk, WittVector.teichmuller_coeff_zero]; rfl
    rw [heq, AcrisMod.ofWittMod_mk]
  have hx'_gal : ∀ g : Gp p, (∀ a : k, g • ι a = ι a) → ∀ j : Fin d,
      AcrisMod.galAct (p := p) 1 g (x' j) = x' j := by
    intro g hg_fix
    have hgal_witt : ∀ w : WittMod p k 1,
        AcrisMod.galAct (p := p) 1 g (AcrisMod.ofWittMod (p := p) ι 1 w) = AcrisMod.ofWittMod (p := p) ι 1 w := by
      intro w
      have heq : w = WittMod.mk p k 1 (WittVector.teichmuller p (eW w)) := by
        apply eW.injective; rw [WittMod.equivModOne_mk, WittVector.teichmuller_coeff_zero]
      rw [heq, AcrisMod.ofWittMod_mk, AcrisMod.galAct_mk]
      congr 1
      change Acris.act (1, g) (Acris.ofAinf (WittVector.map ι (WittVector.teichmuller p (eW w)))) =
        Acris.ofAinf (WittVector.map ι (WittVector.teichmuller p (eW w)))
      rw [Acris.act_ofAinf]
      congr 1
      change g • WittVector.map ι (WittVector.teichmuller p (eW w)) =
        WittVector.map ι (WittVector.teichmuller p (eW w))
      rw [WittVector.map_teichmuller]
      exact (WittVector.map_teichmuller p (MulSemiringAction.toRingHom (Gp p) (OFlat (p := p)) g) (ι (eW w))).trans
        (congrArg (WittVector.teichmuller p) (hg_fix (eW w)))
    let d_diff : Fin d → AcrisMod (p := p) 1 := fun j => AcrisMod.galAct (p := p) 1 g (x' j) - x' j
    have hd_fil : ∀ j, d_diff j ∈ AcrisMod.fil (p := p) 1 (r' j) := fun j =>
      Submodule.sub_mem _ (AcrisMod.galAct_mem_fil 1 g (r' j) (hx'_fil j)) (hx'_fil j)
    have hd_mul0 : ∀ j, d_diff j * AcrisMod.mk 1 (Acris.tPrim (p := p) ^ s) = 0 := fun j => by
      have h1 : AcrisMod.galAct (p := p) 1 g (x' j * AcrisMod.mk 1 (Acris.tPrim (p := p) ^ s)) =
          ((cyclotomicGp g : ℤ_[p]) ^ s) • (x' j * AcrisMod.mk 1 (Acris.tPrim (p := p) ^ s)) := by
        rw [hx'_mul j]; exact hgal_y g hg_fix j
      rw [map_mul, AcrisMod.galAct_mk, Acris.galAct_tPrim_pow s g, map_smul, mul_smul_comm] at h1
      have h2 : ((cyclotomicGp g : ℤ_[p]) ^ s) • (d_diff j * AcrisMod.mk 1 (Acris.tPrim (p := p) ^ s)) = 0 := by
        dsimp only [d_diff]
        rw [sub_mul, smul_sub, ← smul_mul_assoc, smul_mul_assoc, h1, sub_self]
      let uχ : ℤ_[p]ˣ := (cyclotomicGp (p := p) g) ^ s
      have h3 := congrArg (fun a : AcrisMod (p := p) 1 => uχ.inv • a) h2
      rw [smul_zero, smul_smul, ← Units.val_pow_eq_pow_val, uχ.inv_val, one_smul] at h3; exact h3
    have hd_tα_fil : ∀ j, AcrisMod.mk 1 tαA * d_diff j ∈ AcrisMod.fil (p := p) 1 (r' j) := fun j =>
      Ideal.mul_mem_left _ _ (hd_fil j)
    have hd_tα_fix : ∀ j,
        AcrisMod.divFrob 1 (r' j) (Nat.le_of_lt (hr' j)) ⟨AcrisMod.mk 1 tαA * d_diff j, hd_tα_fil j⟩ =
        AcrisMod.ofWittMod (p := p) ι 1 (eW.symm (uk j).val) * (AcrisMod.mk 1 tαA * d_diff (finNext hd j)) := by
      intro j
      obtain ⟨dl, hdl_pd, hdl_mk⟩ := (AcrisMod.mem_fil_iff (p := p) 1 (r' j) (d_diff j)).mp (hd_fil j)
      have hsub : (⟨AcrisMod.mk 1 tαA * d_diff j, hd_tα_fil j⟩ : (AcrisMod.fil (p := p) 1 (r' j)).restrictScalars ℤ_[p]) =
          ⟨AcrisMod.mk 1 (dl * tαA), Ideal.mem_map_of_mem _ (Ideal.mul_mem_right _ _ hdl_pd)⟩ :=
        Subtype.ext (by change AcrisMod.mk 1 tαA * d_diff j = AcrisMod.mk 1 (dl * tαA); rw [← hdl_mk, map_mul, mul_comm])
      rw [hsub, AcrisMod.divFrob_mk 1 (r' j) (Nat.le_of_lt (hr' j)) ⟨dl * tαA, Ideal.mul_mem_right _ _ hdl_pd⟩,
        Acris.divFrob_mul_right (r' j) (Nat.le_of_lt (hr' j)) ⟨dl, hdl_pd⟩ tαA, map_mul, htαA_frob, map_mul, ← huA_mk]
      have hdiv_d : AcrisMod.mk 1 (Acris.divFrob (r' j) (Nat.le_of_lt (hr' j)) ⟨dl, hdl_pd⟩) =
          AcrisMod.ofWittMod (p := p) ι 1 (vW j).val * d_diff (finNext hd j) := by
        have h1 := AcrisMod.divFrob_mk 1 (r' j) (Nat.le_of_lt (hr' j)) ⟨dl, hdl_pd⟩
        have hsubd : (⟨AcrisMod.mk 1 dl, Ideal.mem_map_of_mem _ hdl_pd⟩ :
              (AcrisMod.fil (p := p) 1 (r' j)).restrictScalars ℤ_[p]) =
            ⟨AcrisMod.galAct 1 g (x' j), AcrisMod.galAct_mem_fil 1 g (r' j) (hx'_fil j)⟩ - ⟨x' j, hx'_fil j⟩ :=
          Subtype.ext hdl_mk
        rw [hsubd, map_sub, ← AcrisMod.galAct_divFrob 1 g (r' j) (Nat.le_of_lt (hr' j)) ⟨x' j, hx'_fil j⟩] at h1
        have hgeq := congrArg (AcrisMod.galAct (p := p) 1 g) (hx'_div j)
        rw [map_sub (AcrisMod.galAct (p := p) 1 g), map_mul (AcrisMod.galAct (p := p) 1 g),
          hgal_witt, hgal_witt] at hgeq
        rw [← h1]; dsimp only [d_diff]; linear_combination hgeq - hx'_div j
      rw [hdiv_d]
      have hvW_mul : AcrisMod.ofWittMod (p := p) ι 1 (vW j).val * AcrisMod.ofWittMod (p := p) ι 1 uA.val =
          AcrisMod.ofWittMod (p := p) ι 1 (eW.symm (uk j).val) := by
        rw [← map_mul]; congr 1
        change (uA.inv * eW.symm (uk j).val) * uA.val = eW.symm (uk j).val
        rw [mul_comm uA.inv, mul_assoc, uA.inv_val, mul_one]
      linear_combination (d_diff (finNext hd j) * AcrisMod.mk 1 tαA) * hvW_mul
    obtain ⟨tD, htD⟩ := tcrisHom_of_cyclicTuple (p := p) hperf ι ψ hfix hd r' hr' uM
      (fun j => AcrisMod.mk 1 tαA * d_diff j) hd_tα_fil hd_tα_fix
    have htD0 : tD = 0 :=
      tcrisHom_cyclicSimple_mul_tPrim_pow_injective (p := p) hperf ι ψ hfix hd r' s
        (fun j => by dsimp only [r']; rw [Nat.sub_add_cancel (hle j)]; exact hr j) uM tD
        (by dsimp only; rw [htD ⟨0, hd⟩, mul_assoc, hd_mul0 ⟨0, hd⟩, mul_zero])
    intro j
    have h0 : AcrisMod.mk 1 tαA * d_diff j = 0 := by
      rw [← htD j, htD0]; rfl
    have h1 : d_diff j = 0 := by
      have hmul := congrArg (AcrisMod.mk 1 tαAInv * ·) h0
      rw [mul_zero, ← mul_assoc, ← map_mul, mul_comm tαAInv tαA, htαA_inv, map_one, one_mul] at hmul
      exact hmul
    exact sub_eq_zero.mp h1
  have hex_lift : ∀ j, ∃ xl ∈ Acris.pdFil (p := p) (r' j), AcrisMod.mk 1 xl = x' j :=
    fun j => (AcrisMod.mem_fil_iff (p := p) 1 (r' j) (x' j)).mp (hx'_fil j)
  let xLift : Fin d → Acris (p := p) := fun j => (hex_lift j).choose
  have hxLift_pd : ∀ j, xLift j ∈ Acris.pdFil (p := p) (r' j) := fun j => (hex_lift j).choose_spec.1
  have hxLift_mk : ∀ j, AcrisMod.mk 1 (xLift j) = x' j := fun j => (hex_lift j).choose_spec.2
  let vk : Fin d → kˣ := fun j => Units.map eW.toMonoidHom (vW j)
  let ck : Fin d → k := fun j => eW (uA.inv * cW j)
  have hck_ex : ∃ j, ck j ≠ 0 := by
    rcases hnot with ⟨j, hj⟩
    refine ⟨j, fun h0 => hj ?_⟩
    have h1 : uA.inv * cW j = 0 := eW.injective (h0.trans (map_zero eW).symm)
    calc cW j = uA.val * (uA.inv * cW j) := by rw [← mul_assoc, uA.val_inv, one_mul]
      _ = 0 := by rw [h1, mul_zero]
  have hck_norm : ∀ j, r' (finNext hd j) = 0 → ck j = 0 := fun j hr'0 => by
    have hrn : r (finNext hd j) = s := by have := hle (finNext hd j); dsimp only [r'] at hr'0; omega
    dsimp only [ck]; rw [hcW_norm j hrn, mul_zero, map_zero]
  have hofW_eq : ∀ w : WittMod p k 1,
      AcrisMod.ofWittMod (p := p) ι 1 w = AcrisMod.mk 1 (Acris.ofWitt ι (WittVector.teichmuller p (eW w))) := fun w => by
    have heq : w = WittMod.mk p k 1 (WittVector.teichmuller p (eW w)) := by
      apply eW.injective; rw [WittMod.equivModOne_mk, WittVector.teichmuller_coeff_zero]
    conv_lhs => rw [heq]
    rw [AcrisMod.ofWittMod_mk]
  refine Acris.not_exists_cyclic_divFrob_system_of_five_le_finite (p := p) hp5 ι hd r' hr'
    ⟨j_hi, by dsimp only [r']; omega⟩ vk ck hck_ex hck_norm xLift hxLift_pd (fun j => ?_) (fun g hg j => ?_)
  · have hmk0 : AcrisMod.mk (p := p) 1
        (Acris.divFrob (r' j) (Nat.le_of_lt (hr' j)) ⟨xLift j, hxLift_pd j⟩ -
          Acris.ofWitt ι (WittVector.teichmuller p (vk j).val) * xLift (finNext hd j) -
          Acris.ofWitt ι (WittVector.teichmuller p (ck j))) = 0 := by
      rw [map_sub, map_sub, map_mul, hxLift_mk (finNext hd j), ← AcrisMod.divFrob_mk 1 (r' j) (Nat.le_of_lt (hr' j)) ⟨xLift j, hxLift_pd j⟩,
        show (⟨AcrisMod.mk 1 (xLift j), Ideal.mem_map_of_mem _ (hxLift_pd j)⟩ :
              (AcrisMod.fil (p := p) 1 (r' j)).restrictScalars ℤ_[p]) = ⟨x' j, hx'_fil j⟩ from Subtype.ext (hxLift_mk j)]
      have hv_eq : AcrisMod.mk 1 (Acris.ofWitt ι (WittVector.teichmuller p (vk j).val)) =
          AcrisMod.ofWittMod (p := p) ι 1 (vW j).val := (hofW_eq (vW j).val).symm
      have hc_eq : AcrisMod.mk 1 (Acris.ofWitt ι (WittVector.teichmuller p (ck j))) =
          AcrisMod.ofWittMod (p := p) ι 1 (uA.inv * cW j) := (hofW_eq (uA.inv * cW j)).symm
      rw [hv_eq, hc_eq, hx'_div j, sub_self]
    have hmem := Ideal.Quotient.eq_zero_iff_mem.mp hmk0
    rwa [Ideal.mem_span_singleton, pow_one] at hmem
  · have hmk0 : AcrisMod.mk (p := p) 1 (Acris.galAct g (xLift j) - xLift j) = 0 := by
      rw [map_sub, ← AcrisMod.galAct_mk, hxLift_mk j, hx'_gal g hg j, sub_self]
    have hmem := Ideal.Quotient.eq_zero_iff_mem.mp hmk0
    rwa [Ideal.mem_span_singleton, pow_one] at hmem

set_option maxHeartbeats 4000000 in
private lemma cr_le_all_contradiction
    (hp5 : 5 ≤ p)
    {k : Type*} [Field k] [CharP k p] [Fintype k]
    (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p))
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p)
    (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (hψ_K0 : ∀ g : Gp p, (∀ x : k, g • ι x = ι x) → g ∈ Set.range ψ)
    {d : ℕ} (hd : 0 < d) (r : Fin d → ℕ) (hr : ∀ j : Fin d, r j < p - 1)
    (hprim : IsPrimitivePeriod hd r) (uM : kˣ)
    (s : ℕ) (uA : (@WittMod p ⟨hp.out⟩ k _ 1)ˣ)
    (hle : ∀ j : Fin d, s ≤ r j) (j_hi : Fin d) (hj_hi : s < r j_hi)
    (cW : Fin d → @WittMod p ⟨hp.out⟩ k _ 1)
    (hcW_norm : ∀ j : Fin d, r (finNext hd j) = s → cW j = 0)
    (hnot : ∃ j : Fin d, cW j ≠ 0)
    (αA : (OFlat (p := p))ˣ)
    (hαA_pow : αA.val ^ (p - 1) = ι ((WittMod.equivModOne p hperf) uA.val))
    (y : Fin d → AcrisMod (p := p) 1)
    (hy_fil : ∀ j, y j ∈ AcrisMod.fil (p := p) 1 (r j))
    (hdiv_y : ∀ j : Fin d,
      letI : Fact p.Prime := ⟨hp.out⟩
      let eW := WittMod.equivModOne p hperf
      let uk : Fin d → kˣ := fun j => if (finNext hd j).val = 0 then uM else 1
      let vW : Fin d → (WittMod p k 1)ˣ := fun j => uA⁻¹ * Units.map eW.symm.toMonoidHom (uk j)
      AcrisMod.divFrob 1 (r j) (Nat.le_of_lt (hr j)) ⟨y j, hy_fil j⟩ -
        AcrisMod.ofWittMod (p := p) ι 1 (vW j).val * y (finNext hd j) =
      AcrisMod.ofWittMod (p := p) ι 1 (uA.inv * cW j) * AcrisMod.mk 1 (Acris.tPrim (p := p) ^ s))
    (hgal_y : ∀ g : Gp p, (∀ a : k, g • ι a = ι a) → ∀ j : Fin d,
      AcrisMod.galAct (p := p) 1 g (y j) = ((cyclotomicGp (p := p) g : ℤ_[p]) ^ s) • y j) :
    False := by
  classical
  have : Fact p.Prime := ⟨hp.out⟩
  have hInertia : ∀ g ∈ inertiaGroup (Gp p) (intQpBar p), ∃ γ : Γ, ψ γ = g :=
    fun g hg => hψ_K0 g (inertia_fixes_oflat_of_finite_field ι hg)
  let eW := WittMod.equivModOne p hperf
  let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
  let uk : Fin d → kˣ := fun j => if (finNext hd j).val = 0 then uM else 1
  let uAk : kˣ := Units.map eW.toMonoidHom uA
  let vW : Fin d → (WittMod p k 1)ˣ := fun j => uA⁻¹ * Units.map eW.symm.toMonoidHom (uk j)
  let tαA : Acris (p := p) := Acris.ofAinf (WittVector.teichmuller p αA.val)
  let tαAInv : Acris (p := p) := Acris.ofAinf (WittVector.teichmuller p αA.inv)
  have htαA_inv : tαA * tαAInv = 1 := by
    dsimp only [tαA, tαAInv]
    rw [← map_mul, ← map_mul (WittVector.teichmuller p), αA.val_inv, map_one (WittVector.teichmuller p), map_one]
  have htαA_frob : Acris.frob tαA = Acris.ofWitt ι (WittVector.teichmuller p uAk.val) * tαA := by
    have hα_frob : αA.val ^ p = ι uAk.val * αA.val := by
      calc αA.val ^ p = αA.val ^ ((p - 1) + 1) := by rw [Nat.sub_add_cancel hp.out.pos]
        _ = αA.val ^ (p - 1) * αA.val := pow_succ _ _
        _ = ι uAk.val * αA.val := by rw [hαA_pow]; rfl
    rw [Acris.frob, Acris.act_ofAinf]
    change Acris.ofAinf (frobEnd (WittVector.teichmuller p αA.val)) =
      Acris.ofAinf (WittVector.map ι (WittVector.teichmuller p uAk.val)) * Acris.ofAinf (WittVector.teichmuller p αA.val)
    rw [← map_mul, WittVector.map_teichmuller, ← map_mul (WittVector.teichmuller p), ← hα_frob,
      frobEnd_teichmuller, ← map_pow (WittVector.teichmuller p)]
  have huA_mk : AcrisMod.ofWittMod (p := p) ι 1 uA.val =
      AcrisMod.mk 1 (Acris.ofWitt ι (WittVector.teichmuller p uAk.val)) := by
    have heq : uA.val = WittMod.mk p k 1 (WittVector.teichmuller p uAk.val) := by
      apply eW.injective; rw [WittMod.equivModOne_mk, WittVector.teichmuller_coeff_zero]; rfl
    rw [heq, AcrisMod.ofWittMod_mk]
  have htαAInv_frob : Acris.frob tαAInv * Acris.ofWitt ι (WittVector.teichmuller p uAk.val) = tαAInv := by
    have h1 : Acris.frob tαA * Acris.frob tαAInv = 1 := by rw [← map_mul, htαA_inv, map_one]
    calc Acris.frob tαAInv * Acris.ofWitt ι (WittVector.teichmuller p uAk.val)
        = (Acris.ofWitt ι (WittVector.teichmuller p uAk.val) * (tαA * tαAInv)) * Acris.frob tαAInv := by
            rw [htαA_inv, mul_one]; ring
      _ = (Acris.frob tαA * Acris.frob tαAInv) * tαAInv := by rw [htαA_frob]; ring
      _ = tαAInv := by rw [h1, one_mul]
  let r' : Fin d → ℕ := fun j => r j - s
  have hr' : ∀ j, r' j < p - 1 := fun j => by dsimp only [r']; have := hr j; omega
  let vAcris : Fin d → (AcrisMod (p := p) 1)ˣ :=
    fun j => Units.map (AcrisMod.ofWittMod (p := p) ι 1).toMonoidHom (vW j)
  obtain ⟨x₀, hx₀⟩ := AcrisMod.cyclic_divFrob_surjective (p := p) 1 d hd r' hr' vAcris
    (fun j => AcrisMod.ofWittMod (p := p) ι 1 (uA.inv * cW j))
  have hx₀_mul_fil : ∀ j : Fin d, (x₀ j).1 * AcrisMod.mk 1 (Acris.tPrim (p := p) ^ s) ∈ AcrisMod.fil (p := p) 1 (r j) := by
    intro j
    obtain ⟨xl, hxl_pd, hxl_mk⟩ := (AcrisMod.mem_fil_iff (p := p) 1 (r' j) (x₀ j).1).mp (x₀ j).2
    have hpd : xl * Acris.tPrim (p := p) ^ s ∈ Acris.pdFil (p := p) (r j) := by
      have h1 := Acris.pdFil_mul_mem hxl_pd (Acris.tPrim_pow_mem_pdFil s)
      rwa [show r' j + s = r j from Nat.sub_add_cancel (hle j)] at h1
    rw [← hxl_mk, ← map_mul]
    exact Ideal.mem_map_of_mem (AcrisMod.mk (p := p) 1).toRingHom hpd
  have hx₀_mul_div : ∀ j : Fin d,
      AcrisMod.divFrob 1 (r j) (Nat.le_of_lt (hr j))
        ⟨(x₀ j).1 * AcrisMod.mk 1 (Acris.tPrim (p := p) ^ s), hx₀_mul_fil j⟩ =
      AcrisMod.divFrob 1 (r' j) (Nat.le_of_lt (hr' j)) (x₀ j) * AcrisMod.mk 1 (Acris.tPrim (p := p) ^ s) := by
    intro j
    obtain ⟨xl, hxl_pd, hxl_mk⟩ := (AcrisMod.mem_fil_iff (p := p) 1 (r' j) (x₀ j).1).mp (x₀ j).2
    have hpd : xl * Acris.tPrim (p := p) ^ s ∈ Acris.pdFil (p := p) (r j) := by
      have h1 := Acris.pdFil_mul_mem hxl_pd (Acris.tPrim_pow_mem_pdFil s)
      rwa [show r' j + s = r j from Nat.sub_add_cancel (hle j)] at h1
    have hsub1 : (⟨(x₀ j).1 * AcrisMod.mk 1 (Acris.tPrim (p := p) ^ s), hx₀_mul_fil j⟩ :
          (AcrisMod.fil (p := p) 1 (r j)).restrictScalars ℤ_[p]) =
        ⟨AcrisMod.mk 1 (xl * Acris.tPrim (p := p) ^ s), Ideal.mem_map_of_mem _ hpd⟩ :=
      Subtype.ext (by
        change (x₀ j).1 * AcrisMod.mk 1 (Acris.tPrim (p := p) ^ s) = AcrisMod.mk 1 (xl * Acris.tPrim (p := p) ^ s)
        rw [← hxl_mk, map_mul])
    have hsub2 : x₀ j = ⟨AcrisMod.mk 1 xl, Ideal.mem_map_of_mem _ hxl_pd⟩ := Subtype.ext hxl_mk.symm
    rw [hsub1, AcrisMod.divFrob_mk 1 (r j) (Nat.le_of_lt (hr j)) ⟨xl * Acris.tPrim (p := p) ^ s, hpd⟩]
    have hdiv_prod : Acris.divFrob (r j) (Nat.le_of_lt (hr j)) ⟨xl * Acris.tPrim (p := p) ^ s, hpd⟩ =
        Acris.divFrob (r' j) (Nat.le_of_lt (hr' j)) ⟨xl, hxl_pd⟩ * Acris.tPrim (p := p) ^ s := by
      apply Acris.p_pow_regular (p := p) (r j)
      change (p : Acris (p := p)) ^ (r j) * Acris.divFrob (r j) (Nat.le_of_lt (hr j)) _ = _
      rw [Acris.p_pow_mul_divFrob]
      change Acris.frob (xl * Acris.tPrim (p := p) ^ s) = _
      have hpow : (p : Acris (p := p)) ^ (r j) = (p : Acris (p := p)) ^ (r' j) * (p : Acris (p := p)) ^ s := by
        rw [← pow_add, Nat.sub_add_cancel (hle j)]
      rw [map_mul, map_pow, Acris.frob_tPrim, mul_pow, hpow]
      have h1 := Acris.p_pow_mul_divFrob (p := p) (r' j) (Nat.le_of_lt (hr' j)) ⟨xl, hxl_pd⟩
      change (p : Acris (p := p)) ^ (r' j) * Acris.divFrob (r' j) (Nat.le_of_lt (hr' j)) ⟨xl, hxl_pd⟩ =
        Acris.frob xl at h1
      rw [← h1]; ring
    rw [hdiv_prod, map_mul, hsub2, AcrisMod.divFrob_mk 1 (r' j) (Nat.le_of_lt (hr' j)) ⟨xl, hxl_pd⟩]
  let M' := FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r' hr' uM
  let z : Fin d → AcrisMod (p := p) 1 := fun j => y j - (x₀ j).1 * AcrisMod.mk 1 (Acris.tPrim (p := p) ^ s)
  have hz_fil : ∀ j, z j ∈ AcrisMod.fil (p := p) 1 (r j) := fun j =>
    Submodule.sub_mem _ (hy_fil j) (hx₀_mul_fil j)
  have hz_tα_fil : ∀ j, AcrisMod.mk 1 tαA * z j ∈ AcrisMod.fil (p := p) 1 (r j) := fun j =>
    Ideal.mul_mem_left _ _ (hz_fil j)
  have hz_tα_fix : ∀ j,
      AcrisMod.divFrob 1 (r j) (Nat.le_of_lt (hr j)) ⟨AcrisMod.mk 1 tαA * z j, hz_tα_fil j⟩ =
      AcrisMod.ofWittMod (p := p) ι 1 (eW.symm (uk j).val) * (AcrisMod.mk 1 tαA * z (finNext hd j)) := by
    intro j
    obtain ⟨zl, hzl_pd, hzl_mk⟩ := (AcrisMod.mem_fil_iff (p := p) 1 (r j) (z j)).mp (hz_fil j)
    have hsub : (⟨AcrisMod.mk 1 tαA * z j, hz_tα_fil j⟩ : (AcrisMod.fil (p := p) 1 (r j)).restrictScalars ℤ_[p]) =
        ⟨AcrisMod.mk 1 (zl * tαA), Ideal.mem_map_of_mem _ (Ideal.mul_mem_right _ _ hzl_pd)⟩ :=
      Subtype.ext (by change AcrisMod.mk 1 tαA * z j = AcrisMod.mk 1 (zl * tαA); rw [← hzl_mk, map_mul, mul_comm])
    rw [hsub, AcrisMod.divFrob_mk 1 (r j) (Nat.le_of_lt (hr j)) ⟨zl * tαA, Ideal.mul_mem_right _ _ hzl_pd⟩,
      Acris.divFrob_mul_right (r j) (Nat.le_of_lt (hr j)) ⟨zl, hzl_pd⟩ tαA, map_mul, htαA_frob, map_mul, ← huA_mk]
    have hdiv_z : AcrisMod.mk 1 (Acris.divFrob (r j) (Nat.le_of_lt (hr j)) ⟨zl, hzl_pd⟩) =
        AcrisMod.ofWittMod (p := p) ι 1 (vW j).val * z (finNext hd j) := by
      have h1 := AcrisMod.divFrob_mk 1 (r j) (Nat.le_of_lt (hr j)) ⟨zl, hzl_pd⟩
      have hsubz : (⟨AcrisMod.mk 1 zl, Ideal.mem_map_of_mem _ hzl_pd⟩ :
            (AcrisMod.fil (p := p) 1 (r j)).restrictScalars ℤ_[p]) =
          ⟨y j, hy_fil j⟩ - ⟨(x₀ j).1 * AcrisMod.mk 1 (Acris.tPrim (p := p) ^ s), hx₀_mul_fil j⟩ :=
        Subtype.ext hzl_mk
      rw [hsubz, map_sub, hx₀_mul_div j] at h1
      rw [← h1]
      have hx0j := hx₀ j
      change AcrisMod.divFrob 1 (r' j) (Nat.le_of_lt (hr' j)) (x₀ j) -
          AcrisMod.ofWittMod (p := p) ι 1 (vW j).val * (x₀ (finNext hd j)).1 =
          AcrisMod.ofWittMod (p := p) ι 1 (uA.inv * cW j) at hx0j
      dsimp only [z]
      linear_combination hdiv_y j - hx0j * AcrisMod.mk 1 (Acris.tPrim (p := p) ^ s)
    rw [hdiv_z]
    have hvW_mul : AcrisMod.ofWittMod (p := p) ι 1 (vW j).val * AcrisMod.ofWittMod (p := p) ι 1 uA.val =
        AcrisMod.ofWittMod (p := p) ι 1 (eW.symm (uk j).val) := by
      rw [← map_mul]; congr 1
      change (uA.inv * eW.symm (uk j).val) * uA.val = eW.symm (uk j).val
      rw [mul_comm uA.inv, mul_assoc, uA.inv_val, mul_one]
    linear_combination (z (finNext hd j) * AcrisMod.mk 1 tαA) * hvW_mul
  obtain ⟨tZ, htZ⟩ := tcrisHom_of_cyclicTuple (p := p) hperf ι ψ hfix hd r hr uM
    (fun j => AcrisMod.mk 1 tαA * z j) hz_tα_fil hz_tα_fix
  obtain ⟨tCorr, htCorr⟩ := tcrisHom_cyclicSimple_mul_tPrim_pow_surjective (p := p) hperf ι ψ hfix hInertia
    hd r hr hprim uM s hle tZ
  let tCorrL : Fin d → AcrisMod (p := p) 1 := fun j => tCorr.toLinearMap (Pi.single j (1 : k))
  let x' : Fin d → AcrisMod (p := p) 1 := fun j =>
    (x₀ j).1 + AcrisMod.mk 1 tαAInv * tCorrL j
  have hx'_fil : ∀ j, x' j ∈ AcrisMod.fil (p := p) 1 (r' j) := fun j => by
    have he_fil : (Pi.single j (1 : k) : Fin d → k) ∈ M'.fil (r' j) :=
      fun m hm => Pi.single_eq_of_ne (fun h => by subst h; omega) 1
    exact Submodule.add_mem _ (x₀ j).2
      (Ideal.mul_mem_left _ _ (tCorr.map_fil (r' j) (Nat.le_of_lt (hr' j)) ⟨Pi.single j (1 : k), he_fil, rfl⟩))
  have hx'_mul : ∀ j, x' j * AcrisMod.mk 1 (Acris.tPrim (p := p) ^ s) = y j := fun j => by
    dsimp only [x']
    have htc := htCorr j
    dsimp only at htc
    rw [add_mul, mul_assoc, htc, htZ j, ← mul_assoc, ← map_mul, mul_comm tαAInv tαA, htαA_inv,
      map_one, one_mul]
    dsimp only [z]; abel
  have hx'_div : ∀ j, AcrisMod.divFrob 1 (r' j) (Nat.le_of_lt (hr' j)) ⟨x' j, hx'_fil j⟩ -
      AcrisMod.ofWittMod (p := p) ι 1 (vW j).val * x' (finNext hd j) =
      AcrisMod.ofWittMod (p := p) ι 1 (uA.inv * cW j) := by
    intro j
    have he_fil : (Pi.single j (1 : k) : Fin d → k) ∈ M'.fil (r' j) :=
      fun m hm => Pi.single_eq_of_ne (fun h => by subst h; omega) 1
    have htc_fil : tCorrL j ∈ AcrisMod.fil (p := p) 1 (r' j) :=
      tCorr.map_fil (r' j) (Nat.le_of_lt (hr' j)) ⟨Pi.single j (1 : k), he_fil, rfl⟩
    have hcorr_fil : AcrisMod.mk 1 tαAInv * tCorrL j ∈ AcrisMod.fil (p := p) 1 (r' j) :=
      Ideal.mul_mem_left _ _ htc_fil
    have hcorr_fix : AcrisMod.divFrob 1 (r' j) (Nat.le_of_lt (hr' j)) ⟨AcrisMod.mk 1 tαAInv * tCorrL j, hcorr_fil⟩ =
        AcrisMod.ofWittMod (p := p) ι 1 (vW j).val *
          (AcrisMod.mk 1 tαAInv * tCorrL (finNext hd j)) := by
      obtain ⟨cl, hcl_pd, hcl_mk⟩ := (AcrisMod.mem_fil_iff (p := p) 1 (r' j) _).mp htc_fil
      have hsub : (⟨AcrisMod.mk 1 tαAInv * tCorrL j, hcorr_fil⟩ :
            (AcrisMod.fil (p := p) 1 (r' j)).restrictScalars ℤ_[p]) =
          ⟨AcrisMod.mk 1 (cl * tαAInv), Ideal.mem_map_of_mem _ (Ideal.mul_mem_right _ _ hcl_pd)⟩ :=
        Subtype.ext (by change AcrisMod.mk 1 tαAInv * tCorrL j = AcrisMod.mk 1 (cl * tαAInv); rw [← hcl_mk, map_mul, mul_comm])
      rw [hsub, AcrisMod.divFrob_mk 1 (r' j) (Nat.le_of_lt (hr' j)) ⟨cl * tαAInv, Ideal.mul_mem_right _ _ hcl_pd⟩,
        Acris.divFrob_mul_right (r' j) (Nat.le_of_lt (hr' j)) ⟨cl, hcl_pd⟩ tαAInv, map_mul]
      have hinv_frob : AcrisMod.mk (p := p) 1 (Acris.frob tαAInv) =
          AcrisMod.ofWittMod (p := p) ι 1 uA.inv * AcrisMod.mk 1 tαAInv := by
        have h1 : AcrisMod.ofWittMod (p := p) ι 1 uA.val * AcrisMod.mk 1 (Acris.frob tαAInv) = AcrisMod.mk 1 tαAInv := by
          rw [huA_mk, ← map_mul, mul_comm, htαAInv_frob]
        calc AcrisMod.mk (p := p) 1 (Acris.frob tαAInv)
            = (AcrisMod.ofWittMod (p := p) ι 1 uA.inv * AcrisMod.ofWittMod (p := p) ι 1 uA.val) *
                AcrisMod.mk 1 (Acris.frob tαAInv) := by rw [← map_mul, uA.inv_val, map_one, one_mul]
          _ = AcrisMod.ofWittMod (p := p) ι 1 uA.inv *
                (AcrisMod.ofWittMod (p := p) ι 1 uA.val * AcrisMod.mk 1 (Acris.frob tαAInv)) := by ring
          _ = AcrisMod.ofWittMod (p := p) ι 1 uA.inv * AcrisMod.mk 1 tαAInv := by rw [h1]
      have hcomm := tCorr.comm_divFrob (r' j) (Nat.le_of_lt (hr' j)) ⟨Pi.single j (1 : k), he_fil⟩
      let eNext : M'.Carrier := Pi.single (finNext hd j) (1 : k)
      have hdivM' : M'.divFrob (r' j) ⟨Pi.single j (1 : k), he_fil⟩ =
          eW.symm (uk j).val • eNext := by
        have h1 := FLModule.cyclicSimple_divFrob_single (p := p) k d hd r' hr' uM j
        change (FLModule.cyclicSimple (p := p) k d hd r' hr' uM).divFrob (r' j) ⟨Pi.single j (1 : k), he_fil⟩ =
          eW (eW.symm (uk j).val) • (Pi.single (finNext hd j) (1 : k) : Fin d → k)
        rw [eW.apply_symm_apply]; simpa [uk, apply_ite Units.val] using h1
      rw [hdivM', tCorr.toLinearMap.map_smul] at hcomm
      have hdiv_cl : AcrisMod.mk 1 (Acris.divFrob (r' j) (Nat.le_of_lt (hr' j)) ⟨cl, hcl_pd⟩) =
          AcrisMod.ofWittMod (p := p) ι 1 (eW.symm (uk j).val) * tCorrL (finNext hd j) := by
        rw [← AcrisMod.divFrob_mk 1 (r' j) (Nat.le_of_lt (hr' j)) ⟨cl, hcl_pd⟩,
          show (⟨AcrisMod.mk 1 cl, Ideal.mem_map_of_mem _ hcl_pd⟩ : (AcrisMod.fil (p := p) 1 (r' j)).restrictScalars ℤ_[p]) =
            ⟨tCorrL j, htc_fil⟩ from Subtype.ext hcl_mk]
        exact hcomm.symm
      rw [hdiv_cl, hinv_frob]
      have hvW_eq : AcrisMod.ofWittMod (p := p) ι 1 (vW j).val =
          AcrisMod.ofWittMod (p := p) ι 1 uA.inv * AcrisMod.ofWittMod (p := p) ι 1 (eW.symm (uk j).val) := by
        change AcrisMod.ofWittMod (p := p) ι 1 (uA.inv * eW.symm (uk j).val) = _; rw [map_mul]
      rw [hvW_eq]; ring
    have hadd_div : AcrisMod.divFrob 1 (r' j) (Nat.le_of_lt (hr' j)) ⟨x' j, hx'_fil j⟩ =
        AcrisMod.divFrob 1 (r' j) (Nat.le_of_lt (hr' j)) (x₀ j) +
          AcrisMod.ofWittMod (p := p) ι 1 (vW j).val *
            (AcrisMod.mk 1 tαAInv * tCorrL (finNext hd j)) := by
      have hsub : (⟨x' j, hx'_fil j⟩ : (AcrisMod.fil (p := p) 1 (r' j)).restrictScalars ℤ_[p]) =
          x₀ j + ⟨AcrisMod.mk 1 tαAInv * tCorrL j, hcorr_fil⟩ := Subtype.ext rfl
      exact ((congrArg (AcrisMod.divFrob 1 (r' j) (Nat.le_of_lt (hr' j))) hsub).trans
        (map_add _ _ _)).trans (congrArg (_ + ·) hcorr_fix)
    rw [hadd_div]
    have hx0j := hx₀ j
    change AcrisMod.divFrob 1 (r' j) (Nat.le_of_lt (hr' j)) (x₀ j) -
        AcrisMod.ofWittMod (p := p) ι 1 (vW j).val * (x₀ (finNext hd j)).1 =
        AcrisMod.ofWittMod (p := p) ι 1 (uA.inv * cW j) at hx0j
    dsimp only [x']; linear_combination hx0j
  exact cr_le_all_x_contradiction (p := p) hp5 hperf ι ψ hfix hd r hr uM s uA
    hle j_hi hj_hi cW hcW_norm hnot αA hαA_pow y hgal_y x' hx'_fil hx'_mul hx'_div

set_option maxHeartbeats 1600000 in
/-- **Mixed-Weight `hExt1_CR` (`s ≤ min r`, `∃ j, s < r j`, `5 ≤ p`, any Finite Field `k`):**
For `5 ≤ p`, any finite field `k` with `hψ_K0`, `M = cyclicSimpleWittModOne k hperf d hd r hr uM`
(`IsPrimitivePeriod hd r`), and `A = rankOneUnit ... s hs uA` with `∀ j, s ≤ r j` and `∃ j, s < r j`:
`TcrisHom.UnramExt1Injective P M A` holds. -/
theorem TcrisHom.unram_ext1Injective_CR_of_le_all_finite
    (hp5 : 5 ≤ p)
    {k : Type*} [Field k] [CharP k p] [Fintype k]
    (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p))
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p)
    (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (hψ_K0 : ∀ g : Gp p, (∀ x : k, g • ι x = ι x) → g ∈ Set.range ψ)
    {d : ℕ} (hd : 0 < d) (r : Fin d → ℕ) (hr : ∀ j : Fin d, r j < p - 1)
    (hprim : IsPrimitivePeriod hd r) (uM : kˣ)
    (s : ℕ) (hs : s < p - 1) (uA : (@WittMod p ⟨hp.out⟩ k _ 1)ˣ)
    (hle : ∀ j : Fin d, s ≤ r j) (hlt_ex : ∃ j : Fin d, s < r j) :
    letI : Fact p.Prime := ⟨hp.out⟩
    TcrisHom.UnramExt1Injective (AcrisModUnramTarget (p := p) ι 1 ψ hfix)
      (FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r hr uM)
      (FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p s hs uA) := by
  classical
  have : Fact p.Prime := ⟨hp.out⟩
  have hInertia : ∀ g ∈ inertiaGroup (Gp p) (intQpBar p), ∃ γ : Γ, ψ γ = g :=
    fun g hg => hψ_K0 g (inertia_fixes_oflat_of_finite_field ι hg)
  let eW := WittMod.equivModOne p hperf
  let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
  let M := FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r hr uM
  let A := FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p s hs uA
  let uk : Fin d → kˣ := fun j => if (finNext hd j).val = 0 then uM else 1
  intro E S ⟨τ, hτ_gal, hτ_sec⟩
  -- Step 1: Pick lifts `eL0 j ∈ E.fil (r j)` with `S.π (eL0 j) = Pi.single j 1`, then normalize
  -- along `r j = s` runs so that `cW j = 0` whenever `r (finNext hd j) = s`.
  have hex_eL0 : ∀ j : Fin d, ∃ x ∈ E.fil (r j), S.π.toLinearMap x = Pi.single j (1 : k) := fun j => by
    have he_fil : (Pi.single j (1 : k) : Fin d → k) ∈ M.fil (r j) :=
      fun m hm => Pi.single_eq_of_ne (fun h => by subst h; omega) 1
    have hmem : (Pi.single j (1 : k) : Fin d → k) ∈ Submodule.map S.π.toLinearMap (E.fil (r j)) := by
      rw [S.strict_π (r j)]; exact he_fil
    rcases hmem with ⟨x, hx, hπ⟩; exact ⟨x, hx, hπ⟩
  let eL0 : Fin d → E.Carrier := fun j => (hex_eL0 j).choose
  have heL0_fil : ∀ j : Fin d, eL0 j ∈ E.fil (r j) := fun j => (hex_eL0 j).choose_spec.1
  have heL0_π : ∀ j : Fin d, S.π.toLinearMap (eL0 j) = Pi.single j (1 : k) := fun j => (hex_eL0 j).choose_spec.2
  have hex_c0 : ∀ j : Fin d, ∃ c : WittMod p k 1,
      S.ι.toLinearMap c = E.divFrob (r j) ⟨eL0 j, heL0_fil j⟩ - eW.symm (uk j).val • eL0 (finNext hd j) := fun j => by
    have hker : E.divFrob (r j) ⟨eL0 j, heL0_fil j⟩ - eW.symm (uk j).val • eL0 (finNext hd j) ∈
        LinearMap.ker S.π.toLinearMap := by
      rw [LinearMap.mem_ker, map_sub, map_smul, heL0_π (finNext hd j)]
      have hcomm := S.π.comm_divFrob (r j) ⟨eL0 j, heL0_fil j⟩
      change S.π.toLinearMap (E.divFrob (r j) ⟨eL0 j, heL0_fil j⟩) = M.divFrob (r j) ⟨S.π.toLinearMap (eL0 j), _⟩ at hcomm
      rw [hcomm]
      have he_fil : (Pi.single j (1 : k) : Fin d → k) ∈ M.fil (r j) :=
        fun m hm => Pi.single_eq_of_ne (fun h => by subst h; omega) 1
      have hsub : (⟨S.π.toLinearMap (eL0 j), S.π.map_fil (r j) ⟨eL0 j, heL0_fil j, rfl⟩⟩ : M.fil (r j)) =
          ⟨Pi.single j (1 : k), he_fil⟩ := Subtype.ext (heL0_π j)
      rw [hsub]
      let eNext : M.Carrier := Pi.single (finNext hd j) (1 : k)
      have hdivM : M.divFrob (r j) ⟨Pi.single j (1 : k), he_fil⟩ =
          eW.symm (uk j).val • eNext := by
        have h1 := FLModule.cyclicSimple_divFrob_single (p := p) k d hd r hr uM j
        change (FLModule.cyclicSimple (p := p) k d hd r hr uM).divFrob (r j) ⟨Pi.single j (1 : k), he_fil⟩ =
          eW (eW.symm (uk j).val) • (Pi.single (finNext hd j) (1 : k) : Fin d → k)
        rw [eW.apply_symm_apply]
        simpa [uk, apply_ite Units.val] using h1
      rw [hdivM, sub_self]
    rw [← S.exact] at hker; exact hker
  let c0 : Fin d → WittMod p k 1 := fun j => (hex_c0 j).choose
  have hc0 : ∀ j : Fin d, S.ι.toLinearMap (c0 j) =
      E.divFrob (r j) ⟨eL0 j, heL0_fil j⟩ - eW.symm (uk j).val • eL0 (finNext hd j) :=
    fun j => (hex_c0 j).choose_spec
  -- Normalize `eL0` by choosing `b j` (with `b j = 0` when `s < r j`) along runs starting from `j_hi` (`s < r j_hi`).
  obtain ⟨j_hi, hj_hi⟩ := hlt_ex
  let idx : ℕ → Fin d := fun n => ⟨(j_hi.val + n) % d, Nat.mod_lt _ hd⟩
  let uAk : kˣ := Units.map eW.toMonoidHom uA
  let bSeq : ℕ → k := Nat.rec 0 fun t prev =>
    if r (idx (t + 1)) = s then
      (uk (idx t)).inv * (eW (c0 (idx t)) + if r (idx t) = s then uAk.val * prev ^ p else 0)
    else 0
  let pos : Fin d → ℕ := fun j => if j = j_hi then d else (j.val + d - j_hi.val) % d
  have hpos_range : ∀ j : Fin d, 1 ≤ pos j ∧ pos j ≤ d := fun j => by
    dsimp only [pos]
    split_ifs with hj
    · exact ⟨hd, le_rfl⟩
    · refine ⟨?_, le_of_lt (Nat.mod_lt _ hd)⟩
      by_contra h0
      have hmod0 : (j.val + d - j_hi.val) % d = 0 := by omega
      apply hj; apply Fin.ext
      by_cases hle' : j_hi.val ≤ j.val
      · have h1 : j.val + d - j_hi.val = d + (j.val - j_hi.val) := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : j.val - j_hi.val < d)] at hmod0; omega
      · rw [Nat.mod_eq_of_lt (by omega : j.val + d - j_hi.val < d)] at hmod0; omega
  have hidx_pos : ∀ j : Fin d, idx (pos j) = j := fun j => by
    apply Fin.ext; dsimp only [idx, pos]
    split_ifs with hj
    · subst hj; rw [Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    · rw [Nat.add_mod_mod]
      have h1 : j_hi.val + (j.val + d - j_hi.val) = j.val + d := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  have hidx_prev : ∀ j : Fin d, idx (pos j - 1) = finPrev hd j := fun j => by
    have hnext : finNext hd (idx (pos j - 1)) = idx (pos j) := by
      apply Fin.ext
      dsimp only [finNext, idx]; rw [Nat.mod_add_mod, add_assoc, Nat.sub_add_cancel (hpos_range j).1]
    rw [hidx_pos j] at hnext
    have h := congrArg (finPrev hd) hnext
    rwa [finPrev_finNext] at h
  let b : Fin d → WittMod p k 1 := fun j => eW.symm (bSeq (pos j))
  have hb_fil : ∀ j : Fin d, b j ∈ A.fil (r j) := fun j => by
    by_cases hrs_j : r j = s
    · simp [A, FLModule.rankOneUnit, hrs_j]
    · have hb0 : bSeq (pos j) = 0 := by
        have hp1 : pos j = (pos j - 1) + 1 := (Nat.sub_add_cancel (hpos_range j).1).symm
        rw [hp1]; simp only [bSeq]; rw [show (pos j - 1) + 1 = pos j from hp1.symm, hidx_pos j, if_neg hrs_j]
      dsimp only [b]; rw [hb0, map_zero]; exact Submodule.zero_mem _
  let eL : Fin d → E.Carrier := fun j => eL0 j + S.ι.toLinearMap (b j)
  have heL_fil : ∀ j : Fin d, eL j ∈ E.fil (r j) := fun j =>
    Submodule.add_mem _ (heL0_fil j) (S.ι.map_fil (r j) ⟨b j, hb_fil j, rfl⟩)
  have heL_π : ∀ j : Fin d, S.π.toLinearMap (eL j) = Pi.single j (1 : k) := fun j => by
    have hker : S.ι.toLinearMap (b j) ∈ LinearMap.ker S.π.toLinearMap := S.exact ▸ ⟨b j, rfl⟩
    dsimp only [eL]; rw [map_add, LinearMap.mem_ker.mp hker, add_zero, heL0_π j]
  let cW : Fin d → WittMod p k 1 := fun j =>
    c0 j + A.divFrob (r j) ⟨b j, hb_fil j⟩ - eW.symm (uk j).val * b (finNext hd j)
  have hcW : ∀ j : Fin d, S.ι.toLinearMap (cW j) =
      E.divFrob (r j) ⟨eL j, heL_fil j⟩ - eW.symm (uk j).val • eL (finNext hd j) := fun j => by
    have hsub : (⟨eL j, heL_fil j⟩ : E.fil (r j)) =
        ⟨eL0 j, heL0_fil j⟩ + ⟨S.ι.toLinearMap (b j), S.ι.map_fil (r j) ⟨b j, hb_fil j, rfl⟩⟩ := Subtype.ext rfl
    rw [hsub, map_add, ← S.ι.comm_divFrob (r j) ⟨b j, hb_fil j⟩]
    dsimp only [cW, eL]
    rw [map_sub, map_add, hc0 j,
      show eW.symm (uk j).val * b (finNext hd j) = eW.symm (uk j).val • b (finNext hd j) from rfl,
      map_smul, smul_add]
    abel
  have hcW_norm : ∀ j : Fin d, r (finNext hd j) = s → cW j = 0 := fun j hrn => by
    apply eW.injective
    dsimp only [cW]
    rw [map_zero, map_sub, map_add, map_mul, eW.apply_symm_apply]
    set j' := finNext hd j
    have hprev_j' : finPrev hd j' = j := finPrev_finNext hd j
    have hA_div : eW (A.divFrob (r j) ⟨b j, hb_fil j⟩) =
        if r j = s then uAk.val * (bSeq (pos j)) ^ p else 0 := by
      by_cases hEq : r j = s
      · simp only [A, FLModule.rankOneUnit, hEq, le_refl, dite_true, ↓reduceIte, LinearMap.coe_mk,
          AddHom.coe_mk, Nat.sub_self, pow_zero, one_smul, map_mul]
        rw [WittMod.equivModOne_frob p hperf, frobenius_def, eW.apply_symm_apply]; rfl
      · have hnot : ¬ (r j ≤ s) := by have := hle j; omega
        simp only [A, FLModule.rankOneUnit, hnot, dite_false, hEq, ↓reduceIte, LinearMap.zero_apply, map_zero]
    rw [hA_div]
    have hb_j' : eW (b j') = bSeq (pos j') := eW.apply_symm_apply _
    rw [hb_j']
    have hp1 : pos j' = (pos j' - 1) + 1 := (Nat.sub_add_cancel (hpos_range j').1).symm
    conv_lhs => rw [hp1]
    simp only [bSeq]
    rw [show (pos j' - 1) + 1 = pos j' from hp1.symm, hidx_pos j', hidx_prev j', hprev_j', if_pos hrn]
    have hmul : (uk j).val * ((uk j).inv * (eW (c0 j) + if r j = s then uAk.val * bSeq (pos j' - 1) ^ p else 0)) =
        eW (c0 j) + if r j = s then uAk.val * bSeq (pos j' - 1) ^ p else 0 := by
      rw [← mul_assoc, (uk j).val_inv, one_mul]
    rw [hmul]
    by_cases hprev_eq : pos j' - 1 = 0
    · have hj_eq : j = j_hi := by
        rw [← hprev_j', ← hidx_prev j', hprev_eq]; apply Fin.ext; simp [idx, Nat.mod_eq_of_lt j_hi.isLt]
      have hj_ne : r j ≠ s := by rw [hj_eq]; omega
      rw [if_neg hj_ne, if_neg hj_ne, add_zero, sub_self]
    · have hpos_j : pos j = pos j' - 1 := by
        have hlt : pos j' - 1 < d := by have := (hpos_range j').2; omega
        have hne : j ≠ j_hi := by
          intro heq
          have h1 : idx (pos j' - 1) = idx 0 := by
            rw [hidx_prev j', hprev_j', heq]; apply Fin.ext; simp [idx, Nat.mod_eq_of_lt j_hi.isLt]
          have h2 : (j_hi.val + (pos j' - 1)) % d = j_hi.val := by
            have := congrArg Fin.val h1; simpa [idx, Nat.mod_eq_of_lt j_hi.isLt] using this
          by_cases hsum : j_hi.val + (pos j' - 1) < d
          · rw [Nat.mod_eq_of_lt hsum] at h2; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h2; omega
        dsimp only [pos]
        rw [if_neg hne]
        have h1 : j.val = (j_hi.val + (pos j' - 1)) % d := by
          rw [← hprev_j']; exact congrArg Fin.val (hidx_prev j').symm
        rw [h1]
        by_cases hsum : j_hi.val + (pos j' - 1) < d
        · rw [Nat.mod_eq_of_lt hsum]
          have h2 : j_hi.val + (pos j' - 1) + d - j_hi.val = d + (pos j' - 1) := by omega
          rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
        · have hsub : (j_hi.val + (pos j' - 1)) % d = j_hi.val + (pos j' - 1) - d := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hsub]
          have h2 : j_hi.val + (pos j' - 1) - d + d - j_hi.val = pos j' - 1 := by omega
          rw [h2, Nat.mod_eq_of_lt hlt]
      rw [hpos_j, sub_self]
  -- Step 2: Prove `∀ j, cW j = 0` by contradiction using `Acris.not_exists_cyclic_divFrob_system_of_five_le_finite`.
  have hcW_all_zero : ∀ j : Fin d, cW j = 0 := by
    by_contra hnot
    push Not at hnot
    have hM_dev : FLModule.HasCyclicSimpleDevissage (p := p) hperf M :=
      FLModule.HasCyclicSimpleDevissage.cyclicSimple M d hd r hr uM
        ⟨FLModule.Hom.id M, FLModule.Hom.id M, FLModule.Hom.ext (fun _ => rfl), FLModule.Hom.ext (fun _ => rfl)⟩
    obtain ⟨_, hSE_exact, hSE_surj⟩ :=
      TcrisHom.shortExact_unram_of_cyclicSimpleDevissage (p := p) hperf ι ψ hfix S hM_dev
    have hkill : ∀ h : TcrisHom E P, TcrisHom.map P S.ι h = 0 → τ h = 0 → h = 0 := by
      intro h hι hτ0
      obtain ⟨g, hg⟩ := (hSE_exact h).mp hι
      have hg0 : g = 0 := by rw [← hτ_sec g, hg, hτ0]
      rw [← hg, hg0, map_zero]
    -- Build canonical generator `genA ∈ TcrisHom A P` with `genA 1 = [αA] * tPrim^s`.
    obtain ⟨αA, hαA_pow, _, _⟩ :=
      TcrisHom.exists_linearEquiv_rankOneUnit_zpModOne hperf ι s hs uA ψ hfix
    let tαA : Acris (p := p) := Acris.ofAinf (WittVector.teichmuller p αA.val)
    let tαAInv : Acris (p := p) := Acris.ofAinf (WittVector.teichmuller p αA.inv)
    have htαA_inv : tαA * tαAInv = 1 := by
      dsimp only [tαA, tαAInv]
      rw [← map_mul, ← map_mul (WittVector.teichmuller p), αA.val_inv, map_one (WittVector.teichmuller p), map_one]
    have htαA_frob : Acris.frob tαA = Acris.ofWitt ι (WittVector.teichmuller p uAk.val) * tαA := by
      have hα_frob : αA.val ^ p = ι uAk.val * αA.val := by
        calc αA.val ^ p = αA.val ^ ((p - 1) + 1) := by rw [Nat.sub_add_cancel hp.out.pos]
          _ = αA.val ^ (p - 1) * αA.val := pow_succ _ _
          _ = ι uAk.val * αA.val := by rw [hαA_pow]; rfl
      rw [Acris.frob, Acris.act_ofAinf]
      change Acris.ofAinf (frobEnd (WittVector.teichmuller p αA.val)) =
        Acris.ofAinf (WittVector.map ι (WittVector.teichmuller p uAk.val)) * Acris.ofAinf (WittVector.teichmuller p αA.val)
      rw [← map_mul, WittVector.map_teichmuller, ← map_mul (WittVector.teichmuller p), ← hα_frob,
        frobEnd_teichmuller, ← map_pow (WittVector.teichmuller p)]
    have huA_mk : AcrisMod.ofWittMod (p := p) ι 1 uA.val =
        AcrisMod.mk 1 (Acris.ofWitt ι (WittVector.teichmuller p uAk.val)) := by
      have heq : uA.val = WittMod.mk p k 1 (WittVector.teichmuller p uAk.val) := by
        apply eW.injective; rw [WittMod.equivModOne_mk, WittVector.teichmuller_coeff_zero]; rfl
      rw [heq, AcrisMod.ofWittMod_mk]
    have htαAInv_frob : Acris.frob tαAInv * Acris.ofWitt ι (WittVector.teichmuller p uAk.val) = tαAInv := by
      have h1 : Acris.frob tαA * Acris.frob tαAInv = 1 := by rw [← map_mul, htαA_inv, map_one]
      calc Acris.frob tαAInv * Acris.ofWitt ι (WittVector.teichmuller p uAk.val)
          = (Acris.ofWitt ι (WittVector.teichmuller p uAk.val) * (tαA * tαAInv)) * Acris.frob tαAInv := by
              rw [htαA_inv, mul_one]; ring
        _ = (Acris.frob tαA * Acris.frob tαAInv) * tαAInv := by rw [htαA_frob]; ring
        _ = tαAInv := by rw [h1, one_mul]
    let xgen : AcrisMod (p := p) 1 := AcrisMod.mk 1 (tαA * Acris.tPrim (p := p) ^ s)
    have hgen_fil : xgen ∈ P.fil s :=
      Ideal.mem_map_of_mem (AcrisMod.mk (p := p) 1).toRingHom (Ideal.mul_mem_left _ _ (Acris.tPrim_pow_mem_pdFil s))
    have hgen_fix : P.divFrob s (Nat.le_of_lt hs) ⟨xgen, hgen_fil⟩ =
        @HSMul.hSMul (WittMod p k 1) P.Carrier P.Carrier instHSMul uA.val xgen := by
      change AcrisMod.divFrob 1 s (Nat.le_of_lt hs) ⟨xgen, hgen_fil⟩ = AcrisMod.ofWittMod (p := p) ι 1 uA.val * xgen
      have hsub : (⟨xgen, hgen_fil⟩ : (AcrisMod.fil (p := p) 1 s).restrictScalars ℤ_[p]) =
          ⟨AcrisMod.mk 1 (Acris.tPrim (p := p) ^ s * tαA),
            Ideal.mem_map_of_mem (AcrisMod.mk (p := p) 1).toRingHom (Ideal.mul_mem_right _ _ (Acris.tPrim_pow_mem_pdFil s))⟩ :=
        Subtype.ext (congrArg (AcrisMod.mk 1) (mul_comm _ _))
      rw [hsub, AcrisMod.divFrob_mk 1 s (Nat.le_of_lt hs) ⟨Acris.tPrim (p := p) ^ s * tαA, Ideal.mul_mem_right _ _ (Acris.tPrim_pow_mem_pdFil s)⟩,
        Acris.divFrob_mul_right s (Nat.le_of_lt hs) ⟨Acris.tPrim (p := p) ^ s, Acris.tPrim_pow_mem_pdFil s⟩ tαA,
        Acris.divFrob_tPrim_pow s (Nat.le_of_lt hs), htαA_frob, huA_mk]
      dsimp only [xgen]; rw [← map_mul]; congr 1; ring
    let genA : TcrisHom A P := (TcrisHom.equivRankOneUnit P s hs uA).symm ⟨⟨xgen, hgen_fil⟩, hgen_fix⟩
    have hgenA_one : (genA.toLinearMap 1 : AcrisMod (p := p) 1) = xgen := by
      change AcrisMod.ofWittMod (p := p) ι 1 (1 : WittMod p k 1) * xgen = xgen; rw [map_one, one_mul]
    obtain ⟨f₀, hf₀⟩ := hSE_surj genA
    let fMap : TcrisHom E P := f₀ - TcrisHom.map P S.π (τ f₀)
    have hf_ι : TcrisHom.map P S.ι fMap = genA := by
      change TcrisHom.map P S.ι (f₀ - TcrisHom.map P S.π (τ f₀)) = genA
      rw [map_sub, hf₀, (hSE_exact _).mpr ⟨τ f₀, rfl⟩, sub_zero]
    have hf_τ : τ fMap = 0 := by
      change τ (f₀ - TcrisHom.map P S.π (τ f₀)) = 0; rw [map_sub, hτ_sec, sub_self]
    -- Define `y j := [αA⁻¹] * fMap (eL j) ∈ AcrisMod.fil 1 (r j)`.
    let fL : Fin d → AcrisMod (p := p) 1 := fun j => fMap.toLinearMap (eL j)
    let y : Fin d → AcrisMod (p := p) 1 := fun j => AcrisMod.mk 1 tαAInv * fL j
    have hy_fil : ∀ j, y j ∈ AcrisMod.fil (p := p) 1 (r j) := fun j =>
      Ideal.mul_mem_left _ _ (fMap.map_fil (r j) (Nat.le_of_lt (hr j)) ⟨eL j, heL_fil j, rfl⟩)
    let vW : Fin d → (WittMod p k 1)ˣ := fun j => uA⁻¹ * Units.map eW.symm.toMonoidHom (uk j)
    have hdiv_y : ∀ j : Fin d,
        AcrisMod.divFrob 1 (r j) (Nat.le_of_lt (hr j)) ⟨y j, hy_fil j⟩ -
          AcrisMod.ofWittMod (p := p) ι 1 (vW j).val * y (finNext hd j) =
        AcrisMod.ofWittMod (p := p) ι 1 (uA.inv * cW j) * AcrisMod.mk 1 (Acris.tPrim (p := p) ^ s) := by
      intro j
      let fe : AcrisMod (p := p) 1 := fL j
      have hfe_fil : fe ∈ AcrisMod.fil (p := p) 1 (r j) :=
        fMap.map_fil (r j) (Nat.le_of_lt (hr j)) ⟨eL j, heL_fil j, rfl⟩
      have hdiv_fe : AcrisMod.divFrob 1 (r j) (Nat.le_of_lt (hr j)) ⟨fe, hfe_fil⟩ -
          AcrisMod.ofWittMod (p := p) ι 1 (eW.symm (uk j).val) * fL (finNext hd j) =
          AcrisMod.ofWittMod (p := p) ι 1 (cW j) * xgen := by
        have hcomm := fMap.comm_divFrob (r j) (Nat.le_of_lt (hr j)) ⟨eL j, heL_fil j⟩
        have hsub := congrArg fMap.toLinearMap (hcW j).symm
        rw [map_sub, map_smul] at hsub
        have hfι_c : (fMap.toLinearMap (S.ι.toLinearMap (cW j)) : AcrisMod (p := p) 1) =
            AcrisMod.ofWittMod (p := p) ι 1 (cW j) * xgen := by
          have h1 := congrArg (fun t : TcrisHom A P => (t.toLinearMap (cW j) : AcrisMod (p := p) 1)) hf_ι
          change (fMap.toLinearMap (S.ι.toLinearMap (cW j)) : AcrisMod (p := p) 1) = genA.toLinearMap (cW j) at h1
          have hc1 : cW j = cW j • (1 : WittMod p k 1) := by rw [smul_eq_mul, mul_one]
          rw [h1, hc1, map_smul, hgenA_one, ← hc1]; rfl
        rw [hfι_c, hcomm] at hsub; exact hsub
      obtain ⟨fe_lift, hfe_pd, hfe_mk⟩ := (AcrisMod.mem_fil_iff (p := p) 1 (r j) fe).mp hfe_fil
      have hmul_pd : fe_lift * tαAInv ∈ Acris.pdFil (p := p) (r j) := Ideal.mul_mem_right _ _ hfe_pd
      have hy_sub : (⟨y j, hy_fil j⟩ : (AcrisMod.fil (p := p) 1 (r j)).restrictScalars ℤ_[p]) =
          ⟨AcrisMod.mk 1 (fe_lift * tαAInv), Ideal.mem_map_of_mem (AcrisMod.mk (p := p) 1).toRingHom hmul_pd⟩ :=
        Subtype.ext (by dsimp only [y, fe]; rw [map_mul, hfe_mk, mul_comm])
      have hfe_sub : (⟨fe, hfe_fil⟩ : (AcrisMod.fil (p := p) 1 (r j)).restrictScalars ℤ_[p]) =
          ⟨AcrisMod.mk 1 fe_lift, Ideal.mem_map_of_mem (AcrisMod.mk (p := p) 1).toRingHom hfe_pd⟩ :=
        Subtype.ext hfe_mk.symm
      rw [hy_sub, AcrisMod.divFrob_mk 1 (r j) (Nat.le_of_lt (hr j)) ⟨fe_lift * tαAInv, hmul_pd⟩,
        Acris.divFrob_mul_right (r j) (Nat.le_of_lt (hr j)) ⟨fe_lift, hfe_pd⟩ tαAInv, map_mul]
      have hdiv_fe_eq : AcrisMod.mk 1 (Acris.divFrob (r j) (Nat.le_of_lt (hr j)) ⟨fe_lift, hfe_pd⟩) =
          AcrisMod.ofWittMod (p := p) ι 1 (eW.symm (uk j).val) * fL (finNext hd j) +
            AcrisMod.ofWittMod (p := p) ι 1 (cW j) * xgen := by
        have h1 := AcrisMod.divFrob_mk 1 (r j) (Nat.le_of_lt (hr j)) ⟨fe_lift, hfe_pd⟩
        rw [← hfe_sub] at h1; rw [← h1]; linear_combination hdiv_fe
      rw [hdiv_fe_eq]
      have hinv_frob : AcrisMod.mk (p := p) 1 (Acris.frob tαAInv) =
          AcrisMod.ofWittMod (p := p) ι 1 uA.inv * AcrisMod.mk 1 tαAInv := by
        have h1 : AcrisMod.ofWittMod (p := p) ι 1 uA.val * AcrisMod.mk 1 (Acris.frob tαAInv) = AcrisMod.mk 1 tαAInv := by
          rw [huA_mk, ← map_mul, mul_comm, htαAInv_frob]
        calc AcrisMod.mk (p := p) 1 (Acris.frob tαAInv)
            = (AcrisMod.ofWittMod (p := p) ι 1 uA.inv * AcrisMod.ofWittMod (p := p) ι 1 uA.val) *
                AcrisMod.mk 1 (Acris.frob tαAInv) := by rw [← map_mul, uA.inv_val, map_one, one_mul]
          _ = AcrisMod.ofWittMod (p := p) ι 1 uA.inv *
                (AcrisMod.ofWittMod (p := p) ι 1 uA.val * AcrisMod.mk 1 (Acris.frob tαAInv)) := by ring
          _ = AcrisMod.ofWittMod (p := p) ι 1 uA.inv * AcrisMod.mk 1 tαAInv := by rw [h1]
      rw [hinv_frob]
      have hvW_eq : AcrisMod.ofWittMod (p := p) ι 1 (vW j).val =
          AcrisMod.ofWittMod (p := p) ι 1 uA.inv * AcrisMod.ofWittMod (p := p) ι 1 (eW.symm (uk j).val) := by
        change AcrisMod.ofWittMod (p := p) ι 1 (uA.inv * eW.symm (uk j).val) = _; rw [map_mul]
      have hprod_tα : AcrisMod.mk (p := p) 1 tαAInv * xgen = AcrisMod.mk 1 (Acris.tPrim (p := p) ^ s) := by
        dsimp only [xgen]; rw [← map_mul, ← mul_assoc, mul_comm tαAInv tαA, htαA_inv, one_mul]
      rw [hvW_eq, map_mul]
      dsimp only [y]
      linear_combination (AcrisMod.ofWittMod (p := p) ι 1 uA.inv * AcrisMod.ofWittMod (p := p) ι 1 (cW j)) * hprod_tα
    -- Galois equivariance of `y j`: `g • y j = χ_cyc(g)^s • y j` for all `g ∈ G_{K_0}`.
    have hgal_y : ∀ g : Gp p, (∀ a : k, g • ι a = ι a) → ∀ j : Fin d,
        AcrisMod.galAct (p := p) 1 g (y j) = ((cyclotomicGp (p := p) g : ℤ_[p]) ^ s) • y j := by
      intro g hg_fix j
      obtain ⟨γ, hγ⟩ := hψ_K0 g hg_fix
      have hpow_g : (g • αA.val * αA.inv) ^ p = g • αA.val * αA.inv := by
        have h1 : (g • αA.val) ^ (p - 1) = αA.val ^ (p - 1) := by
          have hsp : (g • αA.val) ^ (p - 1) = g • (αA.val ^ (p - 1)) :=
            (map_pow (MulSemiringAction.toRingHom (Gp p) (OFlat (p := p)) g) αA.val (p - 1)).symm
          rw [hsp, hαA_pow, hg_fix]
        have h2 : (g • αA.val * αA.inv) ^ (p - 1) = 1 := by
          rw [mul_pow, h1, ← mul_pow, αA.val_inv, one_pow]
        calc (g • αA.val * αA.inv) ^ p = (g • αA.val * αA.inv) ^ ((p - 1) + 1) := by rw [Nat.sub_add_cancel hp.out.pos]
          _ = (g • αA.val * αA.inv) ^ (p - 1) * (g • αA.val * αA.inv) := pow_succ _ _
          _ = g • αA.val * αA.inv := by rw [h2, one_mul]
      let K := FractionRing (OFlat (p := p))
      obtain ⟨m, hm⟩ := eq_natCast_of_pow_prime_eq_self (p := p) (algebraMap (OFlat (p := p)) K (g • αA.val * αA.inv))
        (by rw [← map_pow, hpow_g])
      have hm_mul : g • αA.val = (m.val : OFlat (p := p)) * αA.val := by
        have hmO : (m.val : OFlat (p := p)) = g • αA.val * αA.inv :=
          IsFractionRing.injective (OFlat (p := p)) K (by simpa using hm)
        calc g • αA.val = (g • αA.val * αA.inv) * αA.val := by rw [mul_assoc, αA.inv_val, mul_one]
          _ = (m.val : OFlat (p := p)) * αA.val := by rw [hmO]
      have htα_gal : AcrisMod.galAct 1 g (AcrisMod.mk 1 tαA) = m.val • AcrisMod.mk 1 tαA := by
        -- `g • teich(α) = teich(m * α) ≡ m • teich(α) (mod p)`.
        have hdiff : (p : Ainf (p := p)) ∣
            WittVector.teichmuller p ((m.val : OFlat (p := p)) * αA.val) -
              (m.val : Ainf (p := p)) * WittVector.teichmuller p αA.val := by
          set diff := WittVector.teichmuller p ((m.val : OFlat (p := p)) * αA.val) -
            (m.val : Ainf (p := p)) * WittVector.teichmuller p αA.val
          have hcc0 : diff.coeff 0 = 0 := by
            change WittVector.constantCoeff diff = 0
            simp only [diff, map_sub, map_mul, map_natCast, WittVector.constantCoeff_apply,
              WittVector.teichmuller_coeff_zero, sub_self]
          let w' : Ainf (p := p) := WittVector.mk p (fun n => diff.coeff (n + 1))
          have hwV : WittVector.verschiebung w' = diff := by
            ext n; cases n with
            | zero => rw [WittVector.verschiebung_coeff_zero]; exact hcc0.symm
            | succ n => rw [WittVector.verschiebung_coeff_succ, WittVector.coeff_mk]
          have hperf_OFlat : Function.Surjective (frobenius (OFlat (p := p)) p) :=
            (PerfectRing.bijective_frobenius (R := OFlat (p := p)) (p := p)).2
          obtain ⟨qA, hqA⟩ := WittVector.frobenius_surjective_of_perfect p hperf_OFlat w'
          exact ⟨qA, by rw [← hwV, ← hqA, WittVector.verschiebung_frobenius, mul_comm]⟩
        rcases hdiff with ⟨qA, hqA⟩
        have hg_tα : Acris.galAct g tαA = Acris.ofAinf (WittVector.teichmuller p ((m.val : OFlat (p := p)) * αA.val)) := by
          dsimp only [tαA]; rw [Acris.galAct, Acris.act_ofAinf]
          congr 1; change g • WittVector.teichmuller p αA.val = _
          rw [← hm_mul]
          exact WittVector.map_teichmuller p (MulSemiringAction.toRingHom (Gp p) (OFlat (p := p)) g) αA.val
        rw [AcrisMod.galAct_mk, hg_tα, nsmul_eq_mul, ← sub_eq_zero,
          show (m.val : AcrisMod (p := p) 1) * AcrisMod.mk 1 tαA =
            AcrisMod.mk 1 (Acris.ofAinf ((m.val : Ainf (p := p)) * WittVector.teichmuller p αA.val)) by
            rw [map_mul, map_natCast, map_mul, map_natCast],
          ← map_sub, ← map_sub, hqA, map_mul, map_natCast]
        exact (Ideal.Quotient.eq_zero_iff_mem).mpr (by rw [pow_one, Ideal.mem_span_singleton]; exact ⟨_, rfl⟩)
      set kC : ℕ := (PadicInt.toZModPow (p := p) 1 ((cyclotomicGp g : ℤ_[p]) ^ s)).val
      have hkC_eq : AcrisMod.mk (p := p) 1 (((cyclotomicGp g : ℤ_[p]) ^ s) • Acris.tPrim (p := p) ^ s) =
          kC • AcrisMod.mk (p := p) 1 (Acris.tPrim (p := p) ^ s) := by
        rw [map_smul, ← Nat.cast_smul_eq_nsmul ℤ_[p], ← sub_eq_zero, ← sub_smul]
        have hdvd : (p : ℤ_[p]) ∣ ((cyclotomicGp g : ℤ_[p]) ^ s - (kC : ℤ_[p])) := by
          have hker : ((cyclotomicGp g : ℤ_[p]) ^ s - (kC : ℤ_[p])) ∈ RingHom.ker (PadicInt.toZModPow (p := p) 1) := by
            rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
          rw [PadicInt.ker_toZModPow (p := p) 1, Ideal.mem_span_singleton, pow_one] at hker; exact hker
        have hp0 : (p : AcrisMod (p := p) 1) = 0 := by simpa [pow_one] using AcrisMod.natCast_p_pow_eq_zero' (p := p) 1
        rcases hdvd with ⟨q, hq⟩
        rw [hq, mul_smul, Nat.cast_smul_eq_nsmul, nsmul_eq_mul, hp0, zero_mul]
      have hgenA_gal : TcrisHom.galAction A P γ genA = m.val • (kC • genA) := by
        apply (TcrisHom.equivRankOneUnit P s hs uA).injective
        apply Subtype.ext; apply Subtype.ext
        have hns : ∀ (n : ℕ) (h : TcrisHom A P), (n • h).toLinearMap 1 = n • (h.toLinearMap 1) := by
          intro n h; induction n with
          | zero => simp; rfl
          | succ n ih => rw [succ_nsmul, succ_nsmul, ← ih]; rfl
        change AcrisMod.galAct 1 (ψ γ) (genA.toLinearMap 1) = (m.val • (kC • genA)).toLinearMap 1
        rw [hns, hns, hgenA_one, hγ]
        change AcrisMod.galAct 1 g (AcrisMod.mk 1 (tαA * Acris.tPrim (p := p) ^ s)) =
          m.val • (kC • AcrisMod.mk 1 (tαA * Acris.tPrim (p := p) ^ s))
        rw [map_mul (AcrisMod.mk (p := p) 1), map_mul (AcrisMod.galAct (p := p) 1 g),
          htα_gal, AcrisMod.galAct_mk, Acris.galAct_tPrim_pow s g, hkC_eq, smul_mul_assoc, mul_smul_comm]
      have hf_gal : TcrisHom.galAction E P γ fMap = m.val • (kC • fMap) := by
        apply sub_eq_zero.mp; apply hkill
        · rw [map_sub, TcrisHom.map_galAction, hf_ι, map_nsmul, map_nsmul, hf_ι, hgenA_gal, sub_self]
        · rw [map_sub, hτ_gal γ fMap, map_nsmul, map_nsmul, hf_τ, smul_zero, smul_zero, sub_zero, TcrisHom.galAction_zero]
      have hfe_gal : AcrisMod.galAct 1 g (fL j) = m.val • (kC • fL j) := by
        have h1 := congrArg (fun t : TcrisHom E P => (t.toLinearMap (eL j) : AcrisMod (p := p) 1)) hf_gal
        have hns : ∀ (n : ℕ) (h : TcrisHom E P), (n • h).toLinearMap (eL j) = n • (h.toLinearMap (eL j)) := by
          intro n h; induction n with
          | zero => simp; rfl
          | succ n ih => rw [succ_nsmul, succ_nsmul, ← ih]; rfl
        rw [hns, hns] at h1
        change AcrisMod.galAct 1 (ψ γ) (fL j) = _ at h1
        rwa [hγ] at h1
      have htαInv_gal : (m.val : AcrisMod (p := p) 1) * AcrisMod.galAct 1 g (AcrisMod.mk 1 tαAInv) =
          AcrisMod.mk 1 tαAInv := by
        have hprod1 : AcrisMod.mk (p := p) 1 tαA * AcrisMod.mk 1 tαAInv = 1 := by rw [← map_mul, htαA_inv, map_one]
        have hprod2 : AcrisMod.mk (p := p) 1 tαAInv * AcrisMod.mk 1 tαA = 1 := by
          rw [← map_mul, mul_comm tαAInv tαA, htαA_inv, map_one]
        have h1 : AcrisMod.galAct 1 g (AcrisMod.mk 1 tαA) * AcrisMod.galAct 1 g (AcrisMod.mk 1 tαAInv) = 1 := by
          rw [← map_mul (AcrisMod.galAct (p := p) 1 g), hprod1, map_one]
        rw [htα_gal, nsmul_eq_mul] at h1
        calc (m.val : AcrisMod (p := p) 1) * AcrisMod.galAct 1 g (AcrisMod.mk 1 tαAInv)
            = (AcrisMod.mk 1 tαAInv * AcrisMod.mk 1 tαA) *
                ((m.val : AcrisMod (p := p) 1) * AcrisMod.galAct 1 g (AcrisMod.mk 1 tαAInv)) := by rw [hprod2, one_mul]
          _ = AcrisMod.mk 1 tαAInv * (((m.val : AcrisMod (p := p) 1) * AcrisMod.mk 1 tαA) *
                AcrisMod.galAct 1 g (AcrisMod.mk 1 tαAInv)) := by ring
          _ = AcrisMod.mk 1 tαAInv := by rw [h1, mul_one]
      have hy_gal' : AcrisMod.galAct 1 g (y j) = kC • y j := by
        have hm1 : AcrisMod.galAct 1 g (y j) =
            AcrisMod.galAct 1 g (AcrisMod.mk 1 tαAInv) * AcrisMod.galAct 1 g (fL j) := by
          change AcrisMod.galAct (p := p) 1 g (AcrisMod.mk 1 tαAInv * fL j) = _
          exact map_mul (AcrisMod.galAct (p := p) 1 g) _ _
        rw [hm1, hfe_gal, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul]
        calc AcrisMod.galAct 1 g (AcrisMod.mk 1 tαAInv) *
              ((m.val : AcrisMod (p := p) 1) * ((kC : AcrisMod (p := p) 1) * fL j))
            = (kC : AcrisMod (p := p) 1) * (((m.val : AcrisMod (p := p) 1) *
                AcrisMod.galAct 1 g (AcrisMod.mk 1 tαAInv)) * fL j) := by ring
          _ = (kC : AcrisMod (p := p) 1) * y j := by rw [htαInv_gal]
      have hkC_smul : kC • y j = ((cyclotomicGp g : ℤ_[p]) ^ s) • y j := by
        rw [← Nat.cast_smul_eq_nsmul ℤ_[p], ← sub_eq_zero, ← sub_smul]
        have hdvd : (p : ℤ_[p]) ∣ ((kC : ℤ_[p]) - (cyclotomicGp g : ℤ_[p]) ^ s) := by
          have hker : ((kC : ℤ_[p]) - (cyclotomicGp g : ℤ_[p]) ^ s) ∈ RingHom.ker (PadicInt.toZModPow (p := p) 1) := by
            rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
          rw [PadicInt.ker_toZModPow (p := p) 1, Ideal.mem_span_singleton, pow_one] at hker; exact hker
        have hp0 : (p : AcrisMod (p := p) 1) = 0 := by simpa [pow_one] using AcrisMod.natCast_p_pow_eq_zero' (p := p) 1
        rcases hdvd with ⟨q, hq⟩
        rw [hq, mul_smul, Nat.cast_smul_eq_nsmul, nsmul_eq_mul, hp0, zero_mul]
      rw [hy_gal', hkC_smul]
    -- Step 3: Invoke `cr_le_all_contradiction`.
    exact cr_le_all_contradiction (p := p) hp5 hperf ι ψ hfix hψ_K0 hd r hr hprim uM s uA
      hle j_hi hj_hi cW hcW_norm hnot αA hαA_pow y hy_fil hdiv_y hgal_y
  -- Step 4: Since `∀ j, cW j = 0`, `eL` gives the desired FL splitting.
  refine cyclicSimpleWittModOne_splitOfFixed_local (p := p) hperf hd r hr uM S eL heL_fil heL_π fun j => ?_
  have h1 := hcW j
  rw [hcW_all_zero j, map_zero] at h1
  have h2 := sub_eq_zero.mp h1.symm
  have huk : (uk j).val = if (finNext hd j).val = 0 then uM.val else 1 := by dsimp only [uk]; split_ifs <;> rfl
  rwa [huk] at h2

/-- **`hExt1_CR` for all `s < p - 1` when `r` has Consecutive Weights (`∀ j₁ j₂, r j₁ ≤ r j₂ + 1`)
(e.g., `r = ![0, 1]`, `![1, 2]`, `![0, 1, 1]`, etc. — `5 ≤ p`, any Finite Field `k`):** -/
theorem TcrisHom.unram_ext1Injective_CR_of_consecutive_weights_finite
    (hp5 : 5 ≤ p)
    {k : Type*} [Field k] [CharP k p] [Fintype k]
    (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p))
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p)
    (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (hψ_K0 : ∀ g : Gp p, (∀ x : k, g • ι x = ι x) → g ∈ Set.range ψ)
    {d : ℕ} (hd2 : 2 ≤ d) (r : Fin d → ℕ) (hr : ∀ j : Fin d, r j < p - 1)
    (hprim : IsPrimitivePeriod (by omega : 0 < d) r) (uM : kˣ)
    (hconsec : ∀ j₁ j₂ : Fin d, r j₁ ≤ r j₂ + 1)
    (s : ℕ) (hs : s < p - 1) (uA : (@WittMod p ⟨hp.out⟩ k _ 1)ˣ) :
    letI : Fact p.Prime := ⟨hp.out⟩
    TcrisHom.UnramExt1Injective (AcrisModUnramTarget (p := p) ι 1 ψ hfix)
      (FLModule.cyclicSimpleWittModOne (p := p) k hperf d (by omega) r hr uM)
      (FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p s hs uA) := by
  by_cases hall : ∀ j : Fin d, r j ≤ s
  · exact TcrisHom.unram_ext1Injective_CR_of_all_le (p := p) hperf _ hd2 r hr hprim uM s hs uA hall
  · push Not at hall
    obtain ⟨j₁, hj₁⟩ := hall
    have hle : ∀ j : Fin d, s ≤ r j := fun j => by have := hconsec j₁ j; omega
    exact TcrisHom.unram_ext1Injective_CR_of_le_all_finite (p := p) hp5 hperf ι ψ hfix hψ_K0
      (by omega : 0 < d) r hr hprim uM s hs uA hle ⟨j₁, hj₁⟩

end MixedWeightExt1

/-! ============================================================================================
## Section 4: Integration into `HasPrimitiveCyclicDevissage` Full Faithfulness & Subquotient Closure
============================================================================================ -/

section PrimitiveCyclicIntegration

variable {p : ℕ} [hp : ThePrime p]

/-- **Dévissage Propagation on `HasPrimitiveCyclicDevissage` (`5 ≤ p`, any Finite Field `k`):**
The following are not assumed:
- `hFaith_sub` (supplied by `O1UnconditionalExt1.map_injective_unram_unconditional`),
- `hBase_RR` (supplied by `O1UnconditionalExt1.unram_base_RR_finite`),
- `hFull_RC`, `hFull_CR`, `hFull_CC` (supplied by Section 2),
- `hIrredC` (supplied by `O2CyclicSimpleIrreducibility.irred_cyclicSimpleWittModOne_of_isPrimitivePeriod`).

The mixed-weight `Ext¹` base cases (`hExt1_RC`, `hExt1_CR`, `hExt1_CC`) are assumed as hypotheses. -/
theorem TcrisHom.isFullOn_and_ext1Injective_of_primitiveCyclicDevissage_finite.{u, w}
    (hp5 : 5 ≤ p)
    {k : Type u} [Field k] [CharP k p] [Fintype k]
    (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p))
    {Γ : Type w} [Group Γ] (ψ : Γ →* Gp p)
    (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (hψ_K0 : ∀ g : Gp p, (∀ x : k, g • ι x = ι x) → g ∈ Set.range ψ)
    (hExt1_RC : ∀ (r₁ : ℕ) (hr₁ : r₁ < p - 1) (u₁ : (@WittMod p ⟨hp.out⟩ k _ 1)ˣ)
      (d₂ : ℕ) (hd₂ : 0 < d₂) (r₂ : Fin d₂ → ℕ) (hr₂ : ∀ j, r₂ j < p - 1)
      (_hprim₂ : IsPrimitivePeriod hd₂ r₂) (u₂ : kˣ),
      letI : Fact p.Prime := ⟨hp.out⟩
      TcrisHom.UnramExt1Injective.{u, u, w, 0} (AcrisModUnramTarget (p := p) ι 1 ψ hfix)
        (FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p r₁ hr₁ u₁)
        (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₂ hd₂ r₂ hr₂ u₂))
    (hExt1_CR : ∀ (d₁ : ℕ) (hd₁ : 0 < d₁) (r₁ : Fin d₁ → ℕ) (hr₁ : ∀ j, r₁ j < p - 1)
      (_hprim₁ : IsPrimitivePeriod hd₁ r₁) (u₁ : kˣ)
      (r₂ : ℕ) (hr₂ : r₂ < p - 1) (u₂ : (@WittMod p ⟨hp.out⟩ k _ 1)ˣ),
      letI : Fact p.Prime := ⟨hp.out⟩
      TcrisHom.UnramExt1Injective.{u, u, w, 0} (AcrisModUnramTarget (p := p) ι 1 ψ hfix)
        (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₁ hd₁ r₁ hr₁ u₁)
        (FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p r₂ hr₂ u₂))
    (hExt1_CC : ∀ (d₁ : ℕ) (hd₁ : 0 < d₁) (r₁ : Fin d₁ → ℕ) (hr₁ : ∀ j, r₁ j < p - 1)
      (_hprim₁ : IsPrimitivePeriod hd₁ r₁) (u₁ : kˣ)
      (d₂ : ℕ) (hd₂ : 0 < d₂) (r₂ : Fin d₂ → ℕ) (hr₂ : ∀ j, r₂ j < p - 1)
      (_hprim₂ : IsPrimitivePeriod hd₂ r₂) (u₂ : kˣ),
      letI : Fact p.Prime := ⟨hp.out⟩
      TcrisHom.UnramExt1Injective.{u, u, w, 0} (AcrisModUnramTarget (p := p) ι 1 ψ hfix)
        (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₁ hd₁ r₁ hr₁ u₁)
        (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₂ hd₂ r₂ hr₂ u₂))
    {M N : FLModule.{u, u} (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p}
    (hM : FLModule.HasPrimitiveCyclicDevissage (p := p) hperf M)
    (hN : FLModule.HasPrimitiveCyclicDevissage (p := p) hperf N) :
    let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
    TcrisHom.UnramIsFullOn P M N ∧
    TcrisHom.UnramExt1Injective.{u, u, w, 0} P M N := by
  have : Fact p.Prime := ⟨hp.out⟩
  let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
  have hBase_RR := TcrisHom.unram_base_RR_finite (p := p) hp5 ι ψ hfix hψ_K0
  have hM_surj : ∀ {X : FLModule.{u, u} (WittMod p k 1) (WittMod.frob p k 1) p},
      FLModule.HasPrimitiveCyclicDevissage (p := p) hperf X →
      ∀ {A E : FLModule.{u, u} (WittMod p k 1) (WittMod.frob p k 1) p}
        (S : FLModule.StrictShortExact A E X),
        Function.Surjective (TcrisHom.map P S.ι) := fun {X} hX {A E} S =>
    TcrisHom.map_surjective_of_cyclicSimpleDevissage (p := p) hperf ι ψ hfix
      hX.toHasCyclicSimpleDevissage S
  induction hM generalizing N with
  | zero M hsub =>
    exact ⟨TcrisHom.unram_isFullOn_of_subsingleton_left P hsub,
           TcrisHom.unram_ext1Injective_of_subsingleton_left P hsub⟩
  | rankOneUnit M r₁ hr₁ u₁ eM =>
    induction hN with
    | zero N hsub =>
      exact ⟨TcrisHom.unram_isFullOn_of_subsingleton_right P hsub,
             TcrisHom.unram_ext1Injective_of_subsingleton_right P hsub⟩
    | rankOneUnit N r₂ hr₂ u₂ eN =>
      have hB := hBase_RR r₁ r₂ hr₁ hr₂ u₁ u₂
      exact ⟨TcrisHom.unram_isFullOn_of_iso P eM eN hB.1,
             TcrisHom.unram_ext1Injective_of_iso P eM eN hB.2⟩
    | primitiveCyclic N d₂ hd₂ r₂ hr₂ hprim₂ u₂ eN =>
      exact ⟨TcrisHom.unram_isFullOn_of_iso P eM eN
          (TcrisHom.unram_isFullOn_RC_finite (p := p) hperf ι ψ hfix hψ_K0 r₁ hr₁ u₁ hd₂ r₂ hr₂ hprim₂ u₂),
        TcrisHom.unram_ext1Injective_of_iso P eM eN (hExt1_RC r₁ hr₁ u₁ d₂ hd₂ r₂ hr₂ hprim₂ u₂)⟩
    | @ext N₁ N N₂ SN hN₁ hN₂ ih₁ ih₂ =>
      obtain ⟨_, hSN_exact, hSN_surj⟩ :=
        TcrisHom.shortExact_unram_of_cyclicSimpleDevissage (p := p) hperf ι ψ hfix SN hN₂.toHasCyclicSimpleDevissage
      have hM_s : ∀ {A E} (S : FLModule.StrictShortExact A E M), Function.Surjective (TcrisHom.map P S.ι) :=
        fun S => hM_surj (FLModule.HasPrimitiveCyclicDevissage.rankOneUnit M r₁ hr₁ u₁ eM) S
      exact ⟨TcrisHom.unram_full_of_strictShortExact_right P SN hSN_exact hSN_surj ih₁.1 ih₂.1 ih₁.2,
             TcrisHom.unram_ext1Injective_of_strictShortExact_right P SN hSN_surj hM_s ih₂.1 ih₁.2 ih₂.2⟩
  | primitiveCyclic M d₁ hd₁ r₁ hr₁ hprim₁ u₁ eM =>
    induction hN with
    | zero N hsub =>
      exact ⟨TcrisHom.unram_isFullOn_of_subsingleton_right P hsub,
             TcrisHom.unram_ext1Injective_of_subsingleton_right P hsub⟩
    | rankOneUnit N r₂ hr₂ u₂ eN =>
      exact ⟨TcrisHom.unram_isFullOn_of_iso P eM eN
          (TcrisHom.unram_isFullOn_CR_finite (p := p) hperf ι ψ hfix hψ_K0 hd₁ r₁ hr₁ hprim₁ u₁ r₂ hr₂ u₂),
        TcrisHom.unram_ext1Injective_of_iso P eM eN (hExt1_CR d₁ hd₁ r₁ hr₁ hprim₁ u₁ r₂ hr₂ u₂)⟩
    | primitiveCyclic N d₂ hd₂ r₂ hr₂ hprim₂ u₂ eN =>
      exact ⟨TcrisHom.unram_isFullOn_of_iso P eM eN
          (TcrisHom.unram_isFullOn_primitiveCyclic_finite (p := p) hperf ι ψ hfix hψ_K0
            hd₁ hd₂ r₁ hr₁ hprim₁ u₁ r₂ hr₂ hprim₂ u₂),
        TcrisHom.unram_ext1Injective_of_iso P eM eN (hExt1_CC d₁ hd₁ r₁ hr₁ hprim₁ u₁ d₂ hd₂ r₂ hr₂ hprim₂ u₂)⟩
    | @ext N₁ N N₂ SN hN₁ hN₂ ih₁ ih₂ =>
      obtain ⟨_, hSN_exact, hSN_surj⟩ :=
        TcrisHom.shortExact_unram_of_cyclicSimpleDevissage (p := p) hperf ι ψ hfix SN hN₂.toHasCyclicSimpleDevissage
      have hM_s : ∀ {A E} (S : FLModule.StrictShortExact A E M), Function.Surjective (TcrisHom.map P S.ι) :=
        fun S => hM_surj (FLModule.HasPrimitiveCyclicDevissage.primitiveCyclic M d₁ hd₁ r₁ hr₁ hprim₁ u₁ eM) S
      exact ⟨TcrisHom.unram_full_of_strictShortExact_right P SN hSN_exact hSN_surj ih₁.1 ih₂.1 ih₁.2,
             TcrisHom.unram_ext1Injective_of_strictShortExact_right P SN hSN_surj hM_s ih₂.1 ih₁.2 ih₂.2⟩
  | @ext M₁ M M₂ SM hM₁ hM₂ ih₁ ih₂ =>
    have h₁ := ih₁ hN
    have h₂ := ih₂ hN
    exact ⟨TcrisHom.unram_full_of_strictShortExact_left P SM h₁.1 h₂.1 h₂.2,
           TcrisHom.unram_ext1Injective_of_strictShortExact_left P SM
             (fun S => hM_surj (FLModule.HasPrimitiveCyclicDevissage.ext SM hM₁ hM₂) S) h₁.1 h₁.2 h₂.2⟩

/-- **Integrated Subquotient Closure + Full Faithfulness on `HasPrimitiveCyclicDevissage`
(`5 ≤ p`, any Finite Field `k`, without the hypotheses `hFaith_sub`, `hBase_RR`, `hFull_RC/CR/CC`, `hIrredC`):** -/
theorem TcrisHom.subquotient_closure_of_primitiveCyclicDevissage_finite.{u, w}
    (hp5 : 5 ≤ p)
    {k : Type u} [Field k] [CharP k p] [Fintype k]
    (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p))
    {Γ : Type w} [Group Γ] (ψ : Γ →* Gp p)
    (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (hψ_K0 : ∀ g : Gp p, (∀ x : k, g • ι x = ι x) → g ∈ Set.range ψ)
    (hExt1_RC : ∀ (r₁ : ℕ) (hr₁ : r₁ < p - 1) (u₁ : (@WittMod p ⟨hp.out⟩ k _ 1)ˣ)
      (d₂ : ℕ) (hd₂ : 0 < d₂) (r₂ : Fin d₂ → ℕ) (hr₂ : ∀ j, r₂ j < p - 1)
      (_hprim₂ : IsPrimitivePeriod hd₂ r₂) (u₂ : kˣ),
      letI : Fact p.Prime := ⟨hp.out⟩
      TcrisHom.UnramExt1Injective.{u, u, w, 0} (AcrisModUnramTarget (p := p) ι 1 ψ hfix)
        (FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p r₁ hr₁ u₁)
        (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₂ hd₂ r₂ hr₂ u₂))
    (hExt1_CR : ∀ (d₁ : ℕ) (hd₁ : 0 < d₁) (r₁ : Fin d₁ → ℕ) (hr₁ : ∀ j, r₁ j < p - 1)
      (_hprim₁ : IsPrimitivePeriod hd₁ r₁) (u₁ : kˣ)
      (r₂ : ℕ) (hr₂ : r₂ < p - 1) (u₂ : (@WittMod p ⟨hp.out⟩ k _ 1)ˣ),
      letI : Fact p.Prime := ⟨hp.out⟩
      TcrisHom.UnramExt1Injective.{u, u, w, 0} (AcrisModUnramTarget (p := p) ι 1 ψ hfix)
        (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₁ hd₁ r₁ hr₁ u₁)
        (FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p r₂ hr₂ u₂))
    (hExt1_CC : ∀ (d₁ : ℕ) (hd₁ : 0 < d₁) (r₁ : Fin d₁ → ℕ) (hr₁ : ∀ j, r₁ j < p - 1)
      (_hprim₁ : IsPrimitivePeriod hd₁ r₁) (u₁ : kˣ)
      (d₂ : ℕ) (hd₂ : 0 < d₂) (r₂ : Fin d₂ → ℕ) (hr₂ : ∀ j, r₂ j < p - 1)
      (_hprim₂ : IsPrimitivePeriod hd₂ r₂) (u₂ : kˣ),
      letI : Fact p.Prime := ⟨hp.out⟩
      TcrisHom.UnramExt1Injective.{u, u, w, 0} (AcrisModUnramTarget (p := p) ι 1 ψ hfix)
        (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₁ hd₁ r₁ hr₁ u₁)
        (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₂ hd₂ r₂ hr₂ u₂))
    {M : FLModule.{u, u} (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p}
    (hM : FLModule.HasPrimitiveCyclicDevissage (p := p) hperf M)
    (W : AddSubgroup (TcrisHom M (AcrisModUnramTarget (p := p) ι 1 ψ hfix)))
    (hW_gal : ∀ (g : Γ) (t : TcrisHom M (AcrisModUnramTarget (p := p) ι 1 ψ hfix)),
      t ∈ W → TcrisHom.galAction M (AcrisModUnramTarget (p := p) ι 1 ψ hfix) g t ∈ W) :
    let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
    ∃ K : FLModule.StrictSubmodule M,
      (TcrisHom.map P K.mkQHom).range = W ∧
      FLModule.HasPrimitiveCyclicDevissage (p := p) hperf K.toFLModule ∧
      FLModule.HasPrimitiveCyclicDevissage (p := p) hperf K.quotientFL ∧
      Nonempty (TcrisHom K.quotientFL P ≃+ W) ∧
      Nonempty ((TcrisHom M P ⧸ W) ≃+ TcrisHom K.toFLModule P) :=
  TcrisHom.subquotient_closure_of_primitiveCyclicDevissage (p := p) hperf ι ψ hfix
    (fun g hg => hψ_K0 g (inertia_fixes_oflat_of_finite_field ι hg))
    (fun hX hY => TcrisHom.isFullOn_and_ext1Injective_of_primitiveCyclicDevissage_finite (p := p)
      hp5 hperf ι ψ hfix hψ_K0 hExt1_RC hExt1_CR hExt1_CC hX hY)
    hM W hW_gal

end PrimitiveCyclicIntegration

/-! ============================================================================================
## Section 5: Concrete Nonzero Mixed-Weight `d = 2` (`r = ![0, 1]`, `5 ≤ p`) Examples
============================================================================================ -/

section ConcreteMixedWeightRegressions

variable {p : ℕ} [hp : ThePrime p]

/-- `r = ![0, 1]` is a mixed-weight primitive period of length `d = 2`. -/
lemma isPrimitivePeriod_zero_one : IsPrimitivePeriod (by omega : 0 < 2) (![0, 1] : Fin 2 → ℕ) := by
  intro s hs
  fin_cases s
  · rfl
  · exfalso
    have h0 := hs 0
    simp at h0

/-- **Concrete Nonzero Mixed-Weight `d = 2` (`r = ![0, 1]`, `5 ≤ p`) Fullness + `Ext¹` Example:**
Over `ZMod p` (with `5 ≤ p`), for the mixed-weight primitive cyclic simple
`M = cyclicSimpleWittModOne (ZMod p) _ 2 _ ![0, 1] _ 1` and any `R = rankOneUnit ... s _ 1` (`s < p - 1`):
1. `Nontrivial (TcrisHom M P)` (nonzero);
2. `UnramIsFullOn P R M` (`hFull_RC`);
3. `UnramIsFullOn P M R` (`hFull_CR`);
4. `UnramIsFullOn P M M` (`hFull_CC`);
5. `UnramExt1Injective P M R` (`hExt1_CR`, for all `s < p - 1`);
6. `UnramExt1Injective P R₀ M` (`hExt1_RC` at `s = 0`). -/
theorem regression_mixedWeight_deg2_zero_one
    (hp5 : 5 ≤ p)
    (ι : ZMod p →+* OFlat (p := p))
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p) (hψ : Function.Surjective ψ)
    (s : ℕ) (hs : s < p - 1) :
    letI : Fact p.Prime := ⟨hp.out⟩
    let hperf : Function.Surjective (frobenius (ZMod p) p) := Finite.surjective_of_injective (frobenius_inj (ZMod p) p)
    let hfix : ∀ (g : Γ) (x : ZMod p), ψ g • ι x = ι x := fun g x => by
      have h1 : ι x = (x.val : OFlat (p := p)) := by rw [← map_natCast ι, ZMod.natCast_zmod_val]
      rw [h1]; exact map_natCast (MulSemiringAction.toRingHom (Gp p) (OFlat (p := p)) (ψ g)) x.val
    let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
    let hr01 : ∀ j : Fin 2, (![0, 1] : Fin 2 → ℕ) j < p - 1 := fun j => by fin_cases j <;> simp <;> omega
    let M := FLModule.cyclicSimpleWittModOne (p := p) (ZMod p) hperf 2 (by omega) ![0, 1] hr01 1
    let R := FLModule.rankOneUnit (WittMod p (ZMod p) 1) (WittMod.frob p (ZMod p) 1) p s hs 1
    let R₀ := FLModule.rankOneUnit (WittMod p (ZMod p) 1) (WittMod.frob p (ZMod p) 1) p 0 (by omega) 1
    Nontrivial (TcrisHom M P) ∧
    TcrisHom.UnramIsFullOn P R M ∧
    TcrisHom.UnramIsFullOn P M R ∧
    TcrisHom.UnramIsFullOn P M M ∧
    TcrisHom.UnramExt1Injective P M R ∧
    TcrisHom.UnramExt1Injective P R₀ M := by
  have : Fact p.Prime := ⟨hp.out⟩
  let hperf : Function.Surjective (frobenius (ZMod p) p) := Finite.surjective_of_injective (frobenius_inj (ZMod p) p)
  let hfix : ∀ (g : Γ) (x : ZMod p), ψ g • ι x = ι x := fun g x => by
    have h1 : ι x = (x.val : OFlat (p := p)) := by rw [← map_natCast ι, ZMod.natCast_zmod_val]
    rw [h1]; exact map_natCast (MulSemiringAction.toRingHom (Gp p) (OFlat (p := p)) (ψ g)) x.val
  have hψ_K0 : ∀ g : Gp p, (∀ x : ZMod p, g • ι x = ι x) → g ∈ Set.range ψ := fun g _ => hψ g
  let hr01 : ∀ j : Fin 2, (![0, 1] : Fin 2 → ℕ) j < p - 1 := fun j => by fin_cases j <;> simp <;> omega
  have hconsec : ∀ j₁ j₂ : Fin 2, (![0, 1] : Fin 2 → ℕ) j₁ ≤ (![0, 1] : Fin 2 → ℕ) j₂ + 1 := by
    intro j₁ j₂; fin_cases j₁ <;> fin_cases j₂ <;> simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact TcrisHom.nontrivial_cyclicSimpleWittModOne (p := p) hperf ι ψ hfix 2 (by omega) ![0, 1] hr01 1
  · exact TcrisHom.unram_isFullOn_RC_finite (p := p) hperf ι ψ hfix hψ_K0 s hs 1 (by omega)
      ![0, 1] hr01 isPrimitivePeriod_zero_one 1
  · exact TcrisHom.unram_isFullOn_CR_finite (p := p) hperf ι ψ hfix hψ_K0 (by omega)
      ![0, 1] hr01 isPrimitivePeriod_zero_one 1 s hs 1
  · exact TcrisHom.unram_isFullOn_primitiveCyclic_finite (p := p) hperf ι ψ hfix hψ_K0 (by omega) (by omega)
      ![0, 1] hr01 isPrimitivePeriod_zero_one 1 ![0, 1] hr01 isPrimitivePeriod_zero_one 1
  · exact TcrisHom.unram_ext1Injective_CR_of_consecutive_weights_finite (p := p) hp5 hperf ι ψ hfix hψ_K0
      le_rfl ![0, 1] hr01 isPrimitivePeriod_zero_one 1 hconsec s hs 1
  · exact TcrisHom.unram_ext1Injective_RC_of_le_all (p := p) hperf _ 0 (by omega) 1
      le_rfl ![0, 1] hr01 isPrimitivePeriod_zero_one 1 (fun j => by fin_cases j <;> simp)

end ConcreteMixedWeightRegressions

end New.Congruences.FontaineLaffaille
