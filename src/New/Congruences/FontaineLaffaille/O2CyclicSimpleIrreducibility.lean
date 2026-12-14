/-
Copyright (c) 2026 Park Junhu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Park Junhu
-/
import New.Congruences.FontaineLaffaille.Ext1AndSubquotientClosure
import New.Congruences.FontaineLaffaille.SimpleObjectClassification
import Lib.ClassField.Places.TameInertia

/-!
# Irreducibility of Cyclic Simple Realizations and Subquotient Closure without `hIrredC`
(Fontaine–Laffaille 1982, Theorem 5.3 & Theorem 6.1(c))

The theorem `TcrisHom.subquotient_closure_of_cyclicSimpleDevissage` in
`Ext1AndSubquotientClosure.lean` assumes an unrestricted irreducibility hypothesis `hIrredC`. This
module shows that `hIrredC` is false as stated and proves the subquotient closure theorem without it:

1. **Section 1 — Formal Counterexample to Unrestricted `hIrredC`:**
   - `TcrisHom.not_irred_cyclicSimple_periodic_unit_one`: for every prime `p`, every perfect field
     `k` of characteristic `p`, and every `(ι, Γ, ψ, hfix)`, the periodic cyclic module
     `FLModule.cyclicSimpleWittModOne k hperf 2 _ (fun _ => 0) _ 1` admits a nontrivial proper
     `Γ`-invariant subgroup `W ⊂ TcrisHom M P` (`W ≠ ⊥ ∧ W ≠ ⊤`), so that unrestricted
     `hIrredC` as stated in `Ext1AndSubquotientClosure.lean:3584` is false.
   - `FLModule.cyclicSimple_two_zero_one_splits`: for `2 < p`, `FLModule.cyclicSimple k 2 _ (fun _ => 0) _ 1`
     explicitly splits as a direct sum of `rankOneUnit k _ p 0 _ 1` and `rankOneUnit k _ p 0 _ (-1)`.

2. **Section 2 — Base-`p` Digit Uniqueness & Minimal Frobenius Orbit:**
   - `IsPrimitivePeriod.eq_of_pow_mul_modEq`: if `r : Fin d → ℕ` has `r j < p - 1` and
     `IsPrimitivePeriod hd r`, then the base-`p` integer `N_0 = ∑ m, p^(d-1-m) * r (m + 1)` has
     minimal Frobenius orbit modulo `p^d - 1` (size `d`).

3. **Section 3 — Tame Inertia Fundamental Character `ω_d` & Surjectivity:**
   - Using `IsLocalGalois.exists_inertia_smul_eq_of_pow_eq` on `(p^d - 1)`-th roots of `p` in
     `PadicAlgCl p` and `OFlat.isAbsIntegrallyClosed`, proves that the fundamental character
     `ω_d : inertiaGroup (Gp p) (intQpBar p) → μ_{p^d - 1}(ResidueField OFlat)` is surjective.

4. **Section 4 — Fontaine–Laffaille Theorem 5.3 (Primitive Cyclic Irreducibility):**
   - `TcrisHom.irred_cyclicSimpleWittModOne_of_isPrimitivePeriod`: for any prime `p`, any perfect
     field `k` of char `p`, any `d > 0`, any primitive `r : Fin d → ℕ` (`r j < p - 1`,
     `IsPrimitivePeriod hd r`), any `u : kˣ`, and any `(ι, Γ, ψ, hfix)` whose image contains
     `inertiaGroup (Gp p) (intQpBar p)`, `TcrisHom (cyclicSimpleWittModOne ... d hd r hr u) P` is
     irreducible as an `I_p`-representation (hence as a `Γ`-representation).

5. **Section 5 — Pure-Weight Non-Square Rank-2 Irreducibility:**
   - `TcrisHom.irred_cyclicSimpleWittModOne_rankTwo_of_nonSquare`: for `2 < p`, `k = ZMod p`,
     `d = 2`, pure weight `r = ![r₀, r₀]` (`r₀ < p - 1`), and `u : (ZMod p)ˣ` a non-square,
     whenever `Set.range ψ` contains a Frobenius element `IsFrob (intQpBar p) p frobG`,
     `TcrisHom (cyclicSimpleWittModOne ... 2 _ (fun _ => r₀) _ u) P` is irreducible as a
     `Γ`-representation (even though it splits over `I_p`).

6. **Section 6 — `subquotient_closure_of_cyclicSimpleDevissage` for Primitive Cyclic Dévissage:**
   - `FLModule.HasPrimitiveCyclicDevissage`: inductive closure of `0`, `rankOneUnit`, and
     *primitive* `cyclicSimpleWittModOne` (`IsPrimitivePeriod hd r`).
   - `FLModule.hasPrimitiveCyclicDevissage_of_isAlgClosed`: every finite-length FL module over
     `(WittMod p k 1, WittMod.frob p k 1)` with `[IsAlgClosed k]` satisfies
     `HasPrimitiveCyclicDevissage`.
   - `TcrisHom.subquotient_closure_of_primitiveCyclicDevissage`: the subquotient closure theorem
     with the hypotheses `hInertia` and `hFE` in place of `hIrredC`.
   - `TcrisHom.subquotient_closure_of_finiteLength_isAlgClosed`: corollary for all
     finite-length FL modules over `[IsAlgClosed k]`.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

namespace New.Congruences.FontaineLaffaille

open New New.Period New.Variety Ideal Submodule Module Nat Polynomial

/-! ============================================================================================
## Section 1: Formal Counterexample to Unrestricted `hIrredC`
============================================================================================ -/

section Counterexample

variable {p : ℕ} [hp : ThePrime p]

private lemma zero_lt_p_sub_one : 0 < p - 1 := by
  have := hp.out.two_le; omega

/-- Helper: transferring `rankOneUnit k (frobenius k p) p r hr u` along
`eW = WittMod.equivModOne p hperf` gives
`rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p r hr (u.map eW.symm.toRingHom.toMonoidHom)`. -/
private def rankOneUnit_restrictScalars_iso (k : Type*) [Field k] [CharP k p]
    (hperf : Function.Surjective (frobenius k p))
    (r : ℕ) (hr : r < p - 1) (u : kˣ) :
    haveI : Fact p.Prime := ⟨hp.out⟩
    let eW := WittMod.equivModOne p hperf
    FLModule.Iso
      ((FLModule.rankOneUnit k (frobenius k p) p r hr u).restrictScalars
        eW.toRingHom (WittMod.equivModOne_frob p hperf) hperf)
      (FLModule.rankOneUnit (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p r hr
        (u.map eW.symm.toRingHom.toMonoidHom)) := by
  haveI : Fact p.Prime := ⟨hp.out⟩
  let eW := WittMod.equivModOne p hperf
  let uW : (@WittMod p ⟨hp.out⟩ k _ 1)ˣ := u.map eW.symm.toRingHom.toMonoidHom
  refine
    { hom :=
        { toLinearMap :=
            { toFun := eW.symm
              map_add' := map_add eW.symm
              map_smul' := fun c (x : k) => by
                change eW.symm (eW c * x) = c * eW.symm x
                rw [map_mul, eW.symm_apply_apply] }
          map_fil := fun i => by
            by_cases hi : i ≤ r
            · rintro _ ⟨_, _, rfl⟩; simp [hi]
            · rintro _ ⟨x, hx, rfl⟩
              have hx0 : (x : k) = 0 := by
                change x ∈ (if i ≤ r then (⊤ : Submodule k k) else ⊥) at hx
                simp only [hi, ↓reduceIte] at hx
                exact hx
              change eW.symm x ∈ (if i ≤ r then (⊤ : Submodule _ _) else ⊥)
              simp only [hi, ↓reduceIte, Submodule.mem_bot, hx0]
              exact map_zero eW.symm
          comm_divFrob := fun i x => by
            by_cases hi : i ≤ r
            · apply eW.injective
              change eW (eW.symm ((FLModule.rankOneUnit k (frobenius k p) p r hr u).divFrob i x)) =
                eW ((FLModule.rankOneUnit (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p r hr uW).divFrob i ⟨eW.symm x.1, _⟩)
              rw [eW.apply_symm_apply]
              simp only [FLModule.rankOneUnit, hi, dite_true, LinearMap.coe_mk, AddHom.coe_mk,
                map_nsmul, map_mul, uW, Units.coe_map]
              have hu : eW (eW.symm.toRingHom.toMonoidHom u.val) = u.val := eW.apply_symm_apply u.val
              rw [hu, WittMod.equivModOne_frob p hperf]
              congr 3
              exact (eW.apply_symm_apply x.1).symm
            · simp only [FLModule.rankOneUnit, FLModule.restrictScalars, hi, dite_false,
                LinearMap.zero_apply]
              exact map_zero eW.symm }
      inv :=
        { toLinearMap :=
            { toFun := eW
              map_add' := map_add eW
              map_smul' := fun c x => map_mul eW c x }
          map_fil := fun i => by
            by_cases hi : i ≤ r
            · rintro _ ⟨_, _, rfl⟩
              change eW _ ∈ (if i ≤ r then (⊤ : Submodule k k) else ⊥)
              simp [hi]
            · rintro _ ⟨x, hx, rfl⟩
              have hx0 : x = 0 := by
                change x ∈ (if i ≤ r then (⊤ : Submodule _ _) else ⊥) at hx
                simp only [hi, ↓reduceIte, Submodule.mem_bot] at hx
                exact hx
              change eW x ∈ (if i ≤ r then (⊤ : Submodule k k) else ⊥)
              simp [hi, hx0]
          comm_divFrob := fun i x => by
            by_cases hi : i ≤ r
            · change eW ((FLModule.rankOneUnit (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p r hr uW).divFrob i x) =
                (FLModule.rankOneUnit k (frobenius k p) p r hr u).divFrob i ⟨eW x.1, _⟩
              simp only [FLModule.rankOneUnit, hi, dite_true, LinearMap.coe_mk, AddHom.coe_mk,
                map_nsmul, map_mul, uW, Units.coe_map]
              have hu : eW (eW.symm.toRingHom.toMonoidHom u.val) = u.val := eW.apply_symm_apply u.val
              rw [hu, WittMod.equivModOne_frob p hperf]
            · simp only [FLModule.rankOneUnit, FLModule.restrictScalars, hi, dite_false,
                LinearMap.zero_apply]
              exact map_zero eW }
      hom_inv := FLModule.Hom.ext fun x => eW.symm_apply_apply x
      inv_hom := FLModule.Hom.ext fun x => eW.apply_symm_apply x }

/-- Strict short exact sequence over `(k, frobenius k p, p)`:
`0 → rankOneUnit k _ p 0 _ 1 → cyclicSimple k 2 _ (fun _ => 0) _ 1 → rankOneUnit k _ p 0 _ (-1) → 0`
sending `a ↦ (a, a)` and `(v 0, v 1) ↦ v 0 - v 1`. Valid for every prime `p ≥ 2`. -/
def FLModule.cyclicSimple_two_zero_one_shortExact (k : Type*) [Field k] [CharP k p] :
    FLModule.StrictShortExact
      (FLModule.rankOneUnit k (frobenius k p) p 0 (zero_lt_p_sub_one (p := p)) 1)
      (FLModule.cyclicSimple (p := p) k 2 (by omega) (fun _ => 0) (fun _ => zero_lt_p_sub_one (p := p)) 1)
      (FLModule.rankOneUnit k (frobenius k p) p 0 (zero_lt_p_sub_one (p := p)) (-1)) := by
  let A := FLModule.rankOneUnit k (frobenius k p) p 0 (zero_lt_p_sub_one (p := p)) 1
  let E := FLModule.cyclicSimple (p := p) k 2 (by omega) (fun _ => 0) (fun _ => zero_lt_p_sub_one (p := p)) 1
  let B := FLModule.rankOneUnit k (frobenius k p) p 0 (zero_lt_p_sub_one (p := p)) (-1)
  let ιLM : k →ₗ[k] (Fin 2 → k) :=
    { toFun := fun a _ => a
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let πLM : (Fin 2 → k) →ₗ[k] k :=
    { toFun := fun v => v 0 - v 1
      map_add' := fun v w => by simp [sub_eq_add_neg]; ring
      map_smul' := fun c v => by simp [mul_sub] }
  let ιHom : FLModule.Hom A E :=
    { toLinearMap := ιLM
      map_fil := fun i => by
        rintro _ ⟨a, ha, rfl⟩
        cases i with
        | zero => intro j hj; omega
        | succ i =>
          have ha0 : a = 0 := by simpa [A] using ha
          intro j _; exact ha0
      comm_divFrob := fun i x => by
        cases i with
        | zero =>
          funext j'
          change p ^ (0 - 0) • ((1 : k) * frobenius k p x.1) =
            if (0 : ℕ) = 0 then (if j'.val = 0 then (1 : k) else 1) * x.1 ^ p else 0
          fin_cases j' <;> simp [frobenius_def]
        | succ i =>
          funext j'
          simp [A, E, ιLM]
          rfl }
  let πHom : FLModule.Hom E B :=
    { toLinearMap := πLM
      map_fil := fun i => by
        rintro _ ⟨v, hv, rfl⟩
        cases i with
        | zero => simp [B]
        | succ i =>
          have hv0 : v 0 = 0 := hv 0 (Nat.zero_lt_succ i)
          have hv1 : v 1 = 0 := hv 1 (Nat.zero_lt_succ i)
          simp [B, πLM, hv0, hv1]
      comm_divFrob := fun i v => by
        cases i with
        | zero =>
          change (if (0 : ℕ) = 0 then (if (0 : Fin 2).val = 0 then (1 : k) else 1) * (v.1 (finPrev (by omega) 0)) ^ p else 0) -
              (if (0 : ℕ) = 0 then (if (1 : Fin 2).val = 0 then (1 : k) else 1) * (v.1 (finPrev (by omega) 1)) ^ p else 0) =
            p ^ (0 - 0) • ((-1 : k) * (frobenius k p (v.1 0 - v.1 1)))
          have hp0 : finPrev (by omega : 0 < 2) (0 : Fin 2) = 1 := Fin.ext (by simp [finPrev])
          have hp1 : finPrev (by omega : 0 < 2) (1 : Fin 2) = 0 := Fin.ext (by simp [finPrev])
          rw [hp0, hp1]
          simp only [↓reduceIte, Fin.val_zero, Fin.val_one, one_ne_zero, one_mul, Nat.sub_self,
            pow_zero, one_smul, frobenius_def, sub_pow_char]
          ring
        | succ i =>
          simp [E, B, πLM]
          rfl }
  refine
    { ι := ιHom
      π := πHom
      inj := fun a₁ a₂ h => congrFun h 0
      surj := fun b => ⟨fun j => if j = 0 then b else 0, by simp [πHom, πLM]⟩
      exact := by
        ext v
        simp only [LinearMap.mem_range, LinearMap.mem_ker, ιHom, πHom, ιLM, πLM,
          LinearMap.coe_mk, AddHom.coe_mk, sub_eq_zero]
        constructor
        · rintro ⟨a, rfl⟩; rfl
        · intro h
          refine ⟨v 0, funext fun j => ?_⟩
          fin_cases j
          · rfl
          · exact h
      strict_ι := fun i => by
        cases i with
        | zero =>
          ext v; simp
        | succ i =>
          ext v
          simp only [Submodule.mem_map, Submodule.mem_inf, LinearMap.mem_range]
          constructor
          · rintro ⟨a, ha, rfl⟩
            have ha0 : a = 0 := by simpa [A] using ha
            subst ha0
            exact ⟨fun j _ => rfl, ⟨0, rfl⟩⟩
          · rintro ⟨hv, ⟨a, rfl⟩⟩
            have ha0 : a = 0 := hv 0 (Nat.zero_lt_succ i)
            exact ⟨0, by simp, by subst ha0; rfl⟩
      strict_π := fun i => by
        cases i with
        | zero =>
          ext b
          simp only [Submodule.mem_map, FLModule.rankOneUnit, le_refl, ↓reduceIte,
            Submodule.mem_top, iff_true]
          exact ⟨fun j => if j = 0 then b else 0, fun _ h => by omega, by simp [πHom, πLM]⟩
        | succ i =>
          ext b
          simp only [Submodule.mem_map]
          constructor
          · rintro ⟨v, hv, rfl⟩
            have hv0 : v 0 = 0 := hv 0 (Nat.zero_lt_succ i)
            have hv1 : v 1 = 0 := hv 1 (Nat.zero_lt_succ i)
            simp [πHom, πLM, hv0, hv1]
          · intro hb
            have hb0 : b = 0 := by simpa [B] using hb
            subst hb0
            exact ⟨0, fun _ _ => rfl, map_zero _⟩ }

/-- For `2 < p`, `FLModule.cyclicSimple k 2 _ (fun _ => 0) _ 1` explicitly splits as a direct sum
of `FLModule.rankOneUnit k _ p 0 _ 1` and `FLModule.rankOneUnit k _ p 0 _ (-1)`. -/
def FLModule.cyclicSimple_two_zero_one_splits (k : Type*) [Field k] [CharP k p] (hp2 : 2 < p) :
    FLModule.Iso
      (FLModule.cyclicSimple (p := p) k 2 (by omega) (fun _ => 0) (fun _ => zero_lt_p_sub_one (p := p)) 1)
      (FLModule.pi (fun b : Fin 2 =>
        FLModule.rankOneUnit k (frobenius k p) p 0 (zero_lt_p_sub_one (p := p))
          (if b = 0 then (1 : kˣ) else (-1 : kˣ)))) := by
  have h2ne : (2 : k) ≠ 0 := by
    intro h2
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff k p 2).mp h2
    have hle : p ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    omega
  let M := FLModule.cyclicSimple (p := p) k 2 (by omega) (fun _ => 0) (fun _ => zero_lt_p_sub_one (p := p)) 1
  let N := FLModule.pi (fun b : Fin 2 =>
    FLModule.rankOneUnit k (frobenius k p) p 0 (zero_lt_p_sub_one (p := p))
      (if b = 0 then (1 : kˣ) else (-1 : kˣ)))
  let fLM : (Fin 2 → k) →ₗ[k] (Fin 2 → k) :=
    { toFun := fun v b => if b = 0 then v 0 + v 1 else v 0 - v 1
      map_add' := fun v w => funext fun b => by fin_cases b <;> simp <;> ring
      map_smul' := fun c v => funext fun b => by fin_cases b <;> simp <;> ring }
  let gLM : (Fin 2 → k) →ₗ[k] (Fin 2 → k) :=
    { toFun := fun w j => (2 : k)⁻¹ * (if j = 0 then w 0 + w 1 else w 0 - w 1)
      map_add' := fun v w => funext fun j => by fin_cases j <;> simp <;> ring
      map_smul' := fun c v => funext fun j => by fin_cases j <;> simp <;> ring }
  have hfg : ∀ w : Fin 2 → k, fLM (gLM w) = w := fun w => funext fun b => by
    fin_cases b
    · change (2 : k)⁻¹ * (w 0 + w 1) + (2 : k)⁻¹ * (w 0 - w 1) = w 0
      field_simp [h2ne]; ring
    · change (2 : k)⁻¹ * (w 0 + w 1) - (2 : k)⁻¹ * (w 0 - w 1) = w 1
      field_simp [h2ne]; ring
  have hgf : ∀ v : Fin 2 → k, gLM (fLM v) = v := fun v => funext fun j => by
    fin_cases j
    · change (2 : k)⁻¹ * ((v 0 + v 1) + (v 0 - v 1)) = v 0
      field_simp [h2ne]; ring
    · change (2 : k)⁻¹ * ((v 0 + v 1) - (v 0 - v 1)) = v 1
      field_simp [h2ne]; ring
  have h2inv_pow : ((2 : k)⁻¹) ^ p = (2 : k)⁻¹ := by
    rw [inv_pow]
    congr 1
    rw [show (2 : k) = 1 + 1 by ring, add_pow_char, one_pow]
  let fHom : FLModule.Hom M N :=
    { toLinearMap := fLM
      map_fil := fun i => by
        rintro _ ⟨v, hv, rfl⟩
        cases i with
        | zero => intro b _; simp [N]
        | succ i =>
          have hv0 : v 0 = 0 := hv 0 (Nat.zero_lt_succ i)
          have hv1 : v 1 = 0 := hv 1 (Nat.zero_lt_succ i)
          intro b _
          fin_cases b <;> simp [N, fLM, hv0, hv1]
      comm_divFrob := fun i v => by
        cases i with
        | zero =>
          funext b
          have hp0 : finPrev (by omega : 0 < 2) (0 : Fin 2) = 1 := Fin.ext (by simp [finPrev])
          have hp1 : finPrev (by omega : 0 < 2) (1 : Fin 2) = 0 := Fin.ext (by simp [finPrev])
          fin_cases b
          · change (if (0 : ℕ) = 0 then (1 : k) * (v.1 (finPrev (by omega) 0)) ^ p else 0) +
                (if (0 : ℕ) = 0 then (1 : k) * (v.1 (finPrev (by omega) 1)) ^ p else 0) =
              p ^ (0 - 0) • ((1 : k) * frobenius k p (v.1 0 + v.1 1))
            rw [hp0, hp1]
            simp only [↓reduceIte, one_mul, Nat.sub_self, pow_zero, one_smul, frobenius_def,
              add_pow_char]
            ring
          · change (if (0 : ℕ) = 0 then (1 : k) * (v.1 (finPrev (by omega) 0)) ^ p else 0) -
                (if (0 : ℕ) = 0 then (1 : k) * (v.1 (finPrev (by omega) 1)) ^ p else 0) =
              p ^ (0 - 0) • ((-1 : k) * frobenius k p (v.1 0 - v.1 1))
            rw [hp0, hp1]
            simp only [↓reduceIte, one_mul, Nat.sub_self, pow_zero, one_smul, frobenius_def,
              sub_pow_char]
            ring
        | succ i =>
          funext b
          fin_cases b <;> (simp [M, N, fLM]; rfl) }
  let gHom : FLModule.Hom N M :=
    { toLinearMap := gLM
      map_fil := fun i => by
        rintro _ ⟨w, hw, rfl⟩
        cases i with
        | zero => intro j hj; omega
        | succ i =>
          have hw0 : w 0 = 0 := by simpa [N] using hw 0 trivial
          have hw1 : w 1 = 0 := by simpa [N] using hw 1 trivial
          intro j _
          fin_cases j <;> simp [gLM, hw0, hw1]
      comm_divFrob := fun i w => by
        cases i with
        | zero =>
          funext j
          fin_cases j
          · change (2 : k)⁻¹ * (p ^ (0 - 0) • ((1 : k) * frobenius k p (w.1 0)) +
                p ^ (0 - 0) • ((-1 : k) * frobenius k p (w.1 1))) =
              if (0 : ℕ) = 0 then (1 : k) * ((2 : k)⁻¹ * (w.1 0 - w.1 1)) ^ p else 0
            simp only [↓reduceIte, Nat.sub_self, pow_zero, one_smul, one_mul, frobenius_def,
              mul_pow, h2inv_pow, sub_pow_char]
            ring
          · change (2 : k)⁻¹ * (p ^ (0 - 0) • ((1 : k) * frobenius k p (w.1 0)) -
                p ^ (0 - 0) • ((-1 : k) * frobenius k p (w.1 1))) =
              if (0 : ℕ) = 0 then (1 : k) * ((2 : k)⁻¹ * (w.1 0 + w.1 1)) ^ p else 0
            simp only [↓reduceIte, Nat.sub_self, pow_zero, one_smul, one_mul, frobenius_def,
              mul_pow, h2inv_pow, add_pow_char]
            ring
        | succ i =>
          funext j
          fin_cases j
          · simp [M, N, gLM]; right; exact add_zero 0
          · simp [M, N, gLM]; right; exact sub_zero 0 }
  exact
    { hom := fHom
      inv := gHom
      hom_inv := FLModule.Hom.ext hfg
      inv_hom := FLModule.Hom.ext hgf }

/-- **Formal Counterexample to Unrestricted `hIrredC` (`Ext1AndSubquotientClosure.lean:3584`):**
For every prime `p`, every perfect field `k` of characteristic `p`, every embedding
`ι : k →+* OFlat`, and every group action `ψ : Γ →* Gp p` fixing `ι`, the periodic cyclic
module `M = FLModule.cyclicSimpleWittModOne k hperf 2 _ (fun _ => 0) _ 1` has a proper nonzero
`Γ`-invariant subgroup `W : AddSubgroup (TcrisHom M P)` (`W ≠ ⊥ ∧ W ≠ ⊤`).

Hence the unrestricted hypothesis `hIrredC` quantifying over all `(d, r, u)` without a
simplicity/primitivity condition is false. -/
theorem TcrisHom.not_irred_cyclicSimple_periodic_unit_one.{u, w}
    {k : Type u} [Field k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p))
    {Γ : Type w} [Group Γ] (ψ : Γ →* Gp p) (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x) :
    let M := FLModule.cyclicSimpleWittModOne (p := p) k hperf 2 (by omega)
      (fun _ => 0) (fun _ => zero_lt_p_sub_one (p := p)) 1
    let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
    ∃ W : AddSubgroup (TcrisHom M P),
      (∀ (g : Γ) (t : TcrisHom M P), t ∈ W → TcrisHom.galAction M P g t ∈ W) ∧
      W ≠ ⊥ ∧ W ≠ ⊤ := by
  have : Fact p.Prime := ⟨hp.out⟩
  let eW := WittMod.equivModOne p hperf
  let M := FLModule.cyclicSimpleWittModOne (p := p) k hperf 2 (by omega)
    (fun _ => 0) (fun _ => zero_lt_p_sub_one (p := p)) 1
  let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
  let Sk := FLModule.cyclicSimple_two_zero_one_shortExact (p := p) k
  let SW := Sk.restrictScalars eW.toRingHom (WittMod.equivModOne_frob p hperf) hperf
  let W : AddSubgroup (TcrisHom M P) := (TcrisHom.map P SW.π).range
  let uB : (@WittMod p ⟨hp.out⟩ k _ 1)ˣ := (-1 : kˣ).map eW.symm.toRingHom.toMonoidHom
  let uA : (@WittMod p ⟨hp.out⟩ k _ 1)ˣ := (1 : kˣ).map eW.symm.toRingHom.toMonoidHom
  let eB := rankOneUnit_restrictScalars_iso (p := p) k hperf 0 (zero_lt_p_sub_one (p := p)) (-1)
  let eA := rankOneUnit_restrictScalars_iso (p := p) k hperf 0 (zero_lt_p_sub_one (p := p)) 1
  refine ⟨W, ?_, ?_, ?_⟩
  · -- `Γ`-invariance: `TcrisHom.map P SW.π` is `Γ`-equivariant.
    rintro g _ ⟨t, rfl⟩
    exact ⟨TcrisHom.galAction _ P g t, (TcrisHom.map_galAction P SW.π g t).symm⟩
  · -- `W ≠ ⊥`: `TcrisHom.map P SW.π` is injective, and `TcrisHom B_W P ≃+ ZpMod p 1` is nontrivial.
    intro hWbot
    obtain ⟨_, _, ⟨eZp⟩, _⟩ :=
      TcrisHom.exists_linearEquiv_rankOneUnit_zpModOne (p := p) hperf ι 0
        (zero_lt_p_sub_one (p := p)) uB ψ hfix
    let tB := eZp.symm (1 : ZpMod p 1)
    have htB_ne : tB ≠ 0 := by
      intro h0
      have h1 : (1 : ZpMod p 1) = 0 := by simpa [tB] using congrArg eZp h0
      have h1' : (1 : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p]) ^ 1} :=
        (Ideal.Quotient.eq_zero_iff_mem).mp h1
      rw [pow_one, Ideal.mem_span_singleton] at h1'
      rcases h1' with ⟨c, hc⟩
      have hnorm := congrArg norm hc
      rw [norm_one, norm_mul, PadicInt.norm_p] at hnorm
      have hc_le : ‖c‖ ≤ 1 := PadicInt.norm_le_one c
      have hp_gt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
      have hinv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp_gt
      have hinv_pos : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr (by linarith)
      nlinarith [norm_nonneg c]
    let tQ := TcrisHom.map P eB.hom tB
    have htM0 : TcrisHom.map P SW.π tQ = 0 := by
      have hmem : TcrisHom.map P SW.π tQ ∈ W := ⟨tQ, rfl⟩
      rw [hWbot] at hmem
      exact AddSubgroup.mem_bot.mp hmem
    have htQ0 : tQ = 0 := by
      ext b
      obtain ⟨m, rfl⟩ := SW.surj b
      exact congrArg (fun f : TcrisHom _ _ => f.toLinearMap m) htM0
    have htB0 : tB = 0 := by
      have h := congrArg (TcrisHom.map P eB.inv) htQ0
      rwa [← TcrisHom.map_comp, eB.hom_inv, TcrisHom.map_id_apply, map_zero] at h
    exact htB_ne htB0
  · -- `W ≠ ⊤`: `TcrisHom.map P SW.ι` is surjective with kernel `W`, and `TcrisHom A_W P` is nontrivial.
    intro hWtop
    obtain ⟨_, _, ⟨eZpA⟩, _⟩ :=
      TcrisHom.exists_linearEquiv_rankOneUnit_zpModOne (p := p) hperf ι 0
        (zero_lt_p_sub_one (p := p)) uA ψ hfix
    let tA0 := eZpA.symm (1 : ZpMod p 1)
    have htA0_ne : tA0 ≠ 0 := by
      intro h0
      have h1 : (1 : ZpMod p 1) = 0 := by simpa [tA0] using congrArg eZpA h0
      have h1' : (1 : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p]) ^ 1} :=
        (Ideal.Quotient.eq_zero_iff_mem).mp h1
      rw [pow_one, Ideal.mem_span_singleton] at h1'
      rcases h1' with ⟨c, hc⟩
      have hnorm := congrArg norm hc
      rw [norm_one, norm_mul, PadicInt.norm_p] at hnorm
      have hc_le : ‖c‖ ≤ 1 := PadicInt.norm_le_one c
      have hp_gt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
      have hinv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp_gt
      have hinv_pos : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr (by linarith)
      nlinarith [norm_nonneg c]
    have hB_dev : FLModule.HasCyclicSimpleDevissage (p := p) hperf _ :=
      FLModule.HasCyclicSimpleDevissage.rankOneUnit _ 0 (zero_lt_p_sub_one (p := p)) uB eB
    have hsurj := TcrisHom.map_surjective_of_cyclicSimpleDevissage (p := p) hperf ι ψ hfix hB_dev SW
    obtain ⟨tM, htM⟩ := hsurj (TcrisHom.map P eA.hom tA0)
    have htM_mem : tM ∈ W := by rw [hWtop]; trivial
    rcases htM_mem with ⟨tQ, rfl⟩
    have h0 : TcrisHom.map P SW.ι (TcrisHom.map P SW.π tQ) = 0 := by
      rw [← TcrisHom.map_comp]
      ext a
      change tQ.toLinearMap (SW.π.toLinearMap (SW.ι.toLinearMap a)) = 0
      have hker : SW.ι.toLinearMap a ∈ LinearMap.ker SW.π.toLinearMap :=
        SW.exact ▸ ⟨a, rfl⟩
      rw [LinearMap.mem_ker.mp hker, map_zero]
    rw [h0] at htM
    have htA0_eq0 : tA0 = 0 := by
      have h := congrArg (TcrisHom.map P eA.inv) htM.symm
      rwa [← TcrisHom.map_comp, eA.hom_inv, TcrisHom.map_id_apply, map_zero] at h
    exact htA0_ne htA0_eq0

end Counterexample

/-! ============================================================================================
## Section 2: Base-`p` Digit Uniqueness & Minimal Frobenius Orbit
============================================================================================ -/

section BasePDigits

variable {p : ℕ} [hp : ThePrime p]

/-- The base-`p` weight integer associated to a cyclic shift `j : Fin d` of `r : Fin d → ℕ`:
`N_j = ∑_{m=0}^{d-1} p^(d - 1 - m) * r((j + 1 + m) % d)`. -/
def cyclicWeightNat (p : ℕ) {d : ℕ} (hd : 0 < d) (r : Fin d → ℕ) (j : Fin d) : ℕ :=
  ∑ m : Fin d, p ^ (d - 1 - m.val) * r ⟨(j.val + 1 + m.val) % d, Nat.mod_lt _ hd⟩

/-- Exact recurrence for `cyclicWeightNat`:
`p * N_j = r(finNext j) * (p^d - 1) + N_{finNext j}`. -/
lemma cyclicWeightNat_shift {d : ℕ} (hd : 0 < d) (r : Fin d → ℕ) (j : Fin d) :
    p * cyclicWeightNat p hd r j =
      r (finNext hd j) * (p ^ d - 1) + cyclicWeightNat p hd r (finNext hd j) := by
  have h1le : 1 ≤ p ^ d := Nat.one_le_pow d p hp.out.pos
  -- Rewrite both sums over `Finset.range d`.
  have hL : cyclicWeightNat p hd r j =
      ∑ m ∈ Finset.range d, p ^ (d - 1 - m) * r ⟨(j.val + 1 + m) % d, Nat.mod_lt _ hd⟩ := by
    unfold cyclicWeightNat
    rw [Fin.sum_univ_eq_sum_range (fun m => p ^ (d - 1 - m) * r ⟨(j.val + 1 + m) % d, Nat.mod_lt _ hd⟩)]
  have hR : cyclicWeightNat p hd r (finNext hd j) =
      ∑ m ∈ Finset.range d, p ^ (d - 1 - m) * r ⟨((finNext hd j).val + 1 + m) % d, Nat.mod_lt _ hd⟩ := by
    unfold cyclicWeightNat
    rw [Fin.sum_univ_eq_sum_range (fun m => p ^ (d - 1 - m) * r ⟨((finNext hd j).val + 1 + m) % d, Nat.mod_lt _ hd⟩)]
  rw [hL, hR]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  rw [Finset.sum_range_succ', Finset.sum_range_succ, mul_add]
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.sub_zero, add_zero, Nat.sub_self,
    pow_zero, one_mul]
  have hterm_eq : ∀ x ∈ Finset.range k,
      p * (p ^ (k - (x + 1)) * r ⟨(j.val + 1 + (x + 1)) % (k + 1), Nat.mod_lt _ hd⟩) =
        p ^ (k - x) * r ⟨((finNext hd j).val + 1 + x) % (k + 1), Nat.mod_lt _ hd⟩ := by
    intro x hx
    have hxk : x < k := Finset.mem_range.mp hx
    have hpow : p * p ^ (k - (x + 1)) = p ^ (k - x) := by
      rw [← _root_.pow_succ']
      congr 1; omega
    have hidx : (j.val + 1 + (x + 1)) % (k + 1) = ((finNext hd j).val + 1 + x) % (k + 1) := by
      simp only [finNext, Nat.succ_eq_add_one]
      rw [add_assoc ((j.val + 1) % (k + 1)), Nat.mod_add_mod]
      congr 1; omega
    rw [← mul_assoc, hpow]
    congr 2
    exact Fin.ext hidx
  have hsum_eq : ∑ x ∈ Finset.range k,
      p * (p ^ (k - (x + 1)) * r ⟨(j.val + 1 + (x + 1)) % (k + 1), Nat.mod_lt _ hd⟩) =
      ∑ x ∈ Finset.range k,
        p ^ (k - x) * r ⟨((finNext hd j).val + 1 + x) % (k + 1), Nat.mod_lt _ hd⟩ :=
    Finset.sum_congr rfl hterm_eq
  have hlast : (⟨((finNext hd j).val + 1 + k) % (k + 1), Nat.mod_lt _ hd⟩ : Fin (k + 1)) =
      finNext hd j := by
    apply Fin.ext
    simp only [finNext]
    rw [show ((j.val + 1) % (k + 1) + 1 + k) = (j.val + 1) % (k + 1) + (k + 1) by omega,
      Nat.add_mod_right, Nat.mod_mod]
  have hfirst : (⟨(j.val + 1) % (k + 1), Nat.mod_lt _ hd⟩ : Fin (k + 1)) = finNext hd j := rfl
  rw [Finset.mul_sum, hsum_eq, hlast, hfirst]
  have hpd : p * (p ^ k * r (finNext hd j)) = r (finNext hd j) * (p ^ (k + 1) - 1) + r (finNext hd j) := by
    have hpow : p * p ^ k = p ^ (k + 1) := by rw [_root_.pow_succ']
    calc p * (p ^ k * r (finNext hd j))
        = r (finNext hd j) * (p * p ^ k) := by ring
      _ = r (finNext hd j) * p ^ (k + 1) := by rw [hpow]
      _ = r (finNext hd j) * ((p ^ (k + 1) - 1) + 1) := by rw [Nat.sub_add_cancel h1le]
      _ = r (finNext hd j) * (p ^ (k + 1) - 1) + r (finNext hd j) := by ring
  linarith

/-- Geometric sum identity `(p - 1) * ∑_{m=0}^{d-1} p^(d - 1 - m) = p^d - 1`. -/
lemma geom_sum_rev_mul (p d : ℕ) (hp1 : 1 ≤ p) :
    (p - 1) * (∑ m : Fin d, p ^ (d - 1 - m.val)) = p ^ d - 1 := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hsimp : (∑ m : Fin (d + 1), p ^ (d + 1 - 1 - m.val)) =
        ∑ m : Fin (d + 1), p ^ (d - m.val) := by
      refine Finset.sum_congr rfl fun m _ => ?_; congr 1
    rw [hsimp, Fin.sum_univ_eq_sum_range (fun m => p ^ (d - m)), Finset.sum_range_succ]
    simp only [Nat.sub_self, pow_zero]
    have hshift : ∑ m ∈ Finset.range d, p ^ (d - m) = p * ∑ m : Fin d, p ^ (d - 1 - m.val) := by
      rw [Fin.sum_univ_eq_sum_range (fun m => p ^ (d - 1 - m)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmd : m < d := Finset.mem_range.mp hm
      rw [← _root_.pow_succ']
      congr 1; omega
    rw [hshift, mul_add, mul_one, ← mul_assoc, mul_comm (p - 1) p, mul_assoc, ih]
    have h1 : 1 ≤ p ^ d := Nat.one_le_pow d p hp1
    have h2 : p ^ (d + 1) = p * p ^ d := by rw [_root_.pow_succ']
    zify [hp1, h1, Nat.one_le_pow (d + 1) p hp1] at h2 ⊢
    linarith

/-- Upper bound `(p - 1) * N_j ≤ (p - 2) * (p^d - 1)` when `∀ m, r m < p - 1`. -/
lemma cyclicWeightNat_mul_le {d : ℕ} (hd : 0 < d) {r : Fin d → ℕ} (hr : ∀ m, r m < p - 1) (j : Fin d) :
    (p - 1) * cyclicWeightNat p hd r j ≤ (p - 2) * (p ^ d - 1) := by
  have hle : cyclicWeightNat p hd r j ≤ (p - 2) * ∑ m : Fin d, p ^ (d - 1 - m.val) := by
    unfold cyclicWeightNat
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    have hrm : r ⟨(j.val + 1 + m.val) % d, Nat.mod_lt _ hd⟩ ≤ p - 2 := by
      have := hr ⟨(j.val + 1 + m.val) % d, Nat.mod_lt _ hd⟩; omega
    rw [mul_comm (p - 2)]
    exact Nat.mul_le_mul_left _ hrm
  calc (p - 1) * cyclicWeightNat p hd r j
      ≤ (p - 1) * ((p - 2) * ∑ m : Fin d, p ^ (d - 1 - m.val)) := Nat.mul_le_mul_left _ hle
    _ = (p - 2) * ((p - 1) * ∑ m : Fin d, p ^ (d - 1 - m.val)) := by ring
    _ = (p - 2) * (p ^ d - 1) := by rw [geom_sum_rev_mul p d hp.out.one_le]

/-- Strict upper bound `N_j < p^d - 1` when `∀ m, r m < p - 1`. -/
lemma cyclicWeightNat_lt {d : ℕ} (hd : 0 < d) {r : Fin d → ℕ} (hr : ∀ m, r m < p - 1) (j : Fin d) :
    cyclicWeightNat p hd r j < p ^ d - 1 := by
  have hmul := cyclicWeightNat_mul_le (p := p) hd hr j
  have hp2 : 2 ≤ p := hp.out.two_le
  have hpd : 2 ≤ p ^ d := by
    calc 2 ≤ p := hp2
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ d := Nat.pow_le_pow_right hp.out.pos hd
  have hlt_mul : (p - 1) * cyclicWeightNat p hd r j < (p - 1) * (p ^ d - 1) := by
    calc (p - 1) * cyclicWeightNat p hd r j
        ≤ (p - 2) * (p ^ d - 1) := hmul
      _ < (p - 1) * (p ^ d - 1) := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  exact Nat.lt_of_mul_lt_mul_left hlt_mul

/-- Key exponent bound `p * N_j + (p^d - 1) ≤ p * (p^d - 1)` (needed for the `OFlat` injectivity
proof of the leading-term map `Φ`). -/
lemma p_mul_cyclicWeightNat_add_le {d : ℕ} (hd : 0 < d) {r : Fin d → ℕ} (hr : ∀ m, r m < p - 1)
    (j : Fin d) :
    p * cyclicWeightNat p hd r j + (p ^ d - 1) ≤ p * (p ^ d - 1) := by
  have hmul := cyclicWeightNat_mul_le (p := p) hd hr j
  have hp2 : 2 ≤ p := hp.out.two_le
  have h1 : p * ((p - 1) * cyclicWeightNat p hd r j) ≤ p * ((p - 2) * (p ^ d - 1)) :=
    Nat.mul_le_mul_left p hmul
  have h2 : p * (p - 2) ≤ (p - 1) * (p - 1) := by
    zify [hp.out.one_le, hp2]; nlinarith
  have h3 : (p - 1) * (p * cyclicWeightNat p hd r j) ≤ (p - 1) * ((p - 1) * (p ^ d - 1)) := by
    calc (p - 1) * (p * cyclicWeightNat p hd r j)
        = p * ((p - 1) * cyclicWeightNat p hd r j) := by ring
      _ ≤ p * ((p - 2) * (p ^ d - 1)) := h1
      _ = (p * (p - 2)) * (p ^ d - 1) := by ring
      _ ≤ ((p - 1) * (p - 1)) * (p ^ d - 1) := Nat.mul_le_mul_right _ h2
      _ = (p - 1) * ((p - 1) * (p ^ d - 1)) := by ring
  have h4 : p * cyclicWeightNat p hd r j ≤ (p - 1) * (p ^ d - 1) :=
    Nat.le_of_mul_le_mul_left h3 (by omega)
  have h5 : (p - 1) * (p ^ d - 1) + (p ^ d - 1) = p * (p ^ d - 1) := by
    zify [hp.out.one_le]; ring
  omega

/-- Uniqueness of base-`p` digits: if `a, b : Fin d → ℕ` have all entries `< p` and the same
base-`p` expansion `∑ m, p^(d - 1 - m) * a m = ∑ m, p^(d - 1 - m) * b m`, then `a = b`. -/
lemma baseP_digits_injective {d : ℕ} {a b : Fin d → ℕ}
    (ha : ∀ m, a m < p) (hb : ∀ m, b m < p)
    (heq : ∑ m : Fin d, p ^ (d - 1 - m.val) * a m = ∑ m : Fin d, p ^ (d - 1 - m.val) * b m) :
    a = b := by
  induction d with
  | zero => exact funext fun m => Fin.elim0 m
  | succ d ih =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at heq
    simp only [Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul,
      Fin.val_castSucc] at heq
    have hshift : ∀ f : Fin (d + 1) → ℕ,
        ∑ m : Fin d, p ^ (d - m.val) * f m.castSucc =
          p * ∑ m : Fin d, p ^ (d - 1 - m.val) * f m.castSucc := fun f => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← mul_assoc, ← _root_.pow_succ']
      congr 2; omega
    rw [hshift a, hshift b] at heq
    have hlast : a (Fin.last d) = b (Fin.last d) := by
      have hmod := congrArg (· % p) heq
      rw [Nat.mul_add_mod, Nat.mul_add_mod,
        Nat.mod_eq_of_lt (ha (Fin.last d)), Nat.mod_eq_of_lt (hb (Fin.last d))] at hmod
      exact hmod
    have hrest : ∑ m : Fin d, p ^ (d - 1 - m.val) * a m.castSucc =
        ∑ m : Fin d, p ^ (d - 1 - m.val) * b m.castSucc := by
      have hmul : p * ∑ m : Fin d, p ^ (d - 1 - m.val) * a m.castSucc =
          p * ∑ m : Fin d, p ^ (d - 1 - m.val) * b m.castSucc := by omega
      exact Nat.eq_of_mul_eq_mul_left hp.out.pos hmul
    have hcast := ih (fun m => ha m.castSucc) (fun m => hb m.castSucc) hrest
    funext m
    refine Fin.lastCases hlast (fun i => congrFun hcast i) m

/-- Multiplying `N_0` by `p^e` shifts the cyclic index by `e` modulo `p^d - 1`. -/
lemma cyclicWeightNat_pow_mul_modEq {d : ℕ} (hd : 0 < d) (r : Fin d → ℕ) (e : ℕ) :
    p ^ e * cyclicWeightNat p hd r ⟨0, hd⟩ ≡
      cyclicWeightNat p hd r ⟨e % d, Nat.mod_lt _ hd⟩ [MOD p ^ d - 1] := by
  induction e with
  | zero => simp [Nat.ModEq]
  | succ e ih =>
    have hstep := cyclicWeightNat_shift (p := p) hd r ⟨e % d, Nat.mod_lt _ hd⟩
    have hnext : finNext hd ⟨e % d, Nat.mod_lt _ hd⟩ = ⟨(e + 1) % d, Nat.mod_lt _ hd⟩ := by
      apply Fin.ext; simp [finNext, Nat.mod_add_mod]
    rw [hnext] at hstep
    have hmod_step : p * cyclicWeightNat p hd r ⟨e % d, Nat.mod_lt _ hd⟩ ≡
        cyclicWeightNat p hd r ⟨(e + 1) % d, Nat.mod_lt _ hd⟩ [MOD p ^ d - 1] := by
      rw [hstep]
      have h0 : r ⟨(e + 1) % d, Nat.mod_lt _ hd⟩ * (p ^ d - 1) ≡ 0 [MOD p ^ d - 1] :=
        Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
      have h1 := h0.add_right (cyclicWeightNat p hd r ⟨(e + 1) % d, Nat.mod_lt _ hd⟩)
      rwa [zero_add] at h1
    calc p ^ (e + 1) * cyclicWeightNat p hd r ⟨0, hd⟩
        = p * (p ^ e * cyclicWeightNat p hd r ⟨0, hd⟩) := by rw [_root_.pow_succ', mul_assoc]
      _ ≡ p * cyclicWeightNat p hd r ⟨e % d, Nat.mod_lt _ hd⟩ [MOD p ^ d - 1] := ih.mul_left p
      _ ≡ cyclicWeightNat p hd r ⟨(e + 1) % d, Nat.mod_lt _ hd⟩ [MOD p ^ d - 1] := hmod_step

/-- **Minimal Frobenius Orbit Theorem for Primitive Weights:**
If `r : Fin d → ℕ` satisfies `∀ j, r j < p - 1` and `IsPrimitivePeriod hd r`, then for any
`0 < e ≤ d`, `p^d - 1 ∣ cyclicWeightNat p hd r ⟨0, hd⟩ * (p^e - 1)` forces `e = d`. -/
theorem IsPrimitivePeriod.eq_of_dvd_mul_pow_sub_one {d : ℕ} (hd : 0 < d)
    {r : Fin d → ℕ} (hr : ∀ j, r j < p - 1) (hprim : IsPrimitivePeriod hd r)
    {e : ℕ} (he_pos : 0 < e) (he_le : e ≤ d)
    (hdvd : p ^ d - 1 ∣ cyclicWeightNat p hd r ⟨0, hd⟩ * (p ^ e - 1)) :
    e = d := by
  set N0 := cyclicWeightNat p hd r ⟨0, hd⟩
  set Ne := cyclicWeightNat p hd r ⟨e % d, Nat.mod_lt _ hd⟩
  have h1le : 1 ≤ p ^ e := Nat.one_le_pow e p hp.out.pos
  have hmod1 : p ^ e * N0 ≡ N0 [MOD p ^ d - 1] := by
    have hdiff : p ^ e * N0 = N0 + N0 * (p ^ e - 1) := by
      calc p ^ e * N0 = N0 * ((p ^ e - 1) + 1) := by rw [Nat.sub_add_cancel h1le, mul_comm]
        _ = N0 + N0 * (p ^ e - 1) := by ring
    rw [hdiff]
    simpa using (Nat.modEq_zero_iff_dvd.mpr hdvd).add_left N0
  have hmod2 : Ne ≡ N0 [MOD p ^ d - 1] :=
    (cyclicWeightNat_pow_mul_modEq (p := p) hd r e).symm.trans hmod1
  have hNe_lt : Ne < p ^ d - 1 := cyclicWeightNat_lt (p := p) hd hr ⟨e % d, Nat.mod_lt _ hd⟩
  have hN0_lt : N0 < p ^ d - 1 := cyclicWeightNat_lt (p := p) hd hr ⟨0, hd⟩
  have hEq : Ne = N0 := by
    have h := hmod2
    rw [Nat.ModEq, Nat.mod_eq_of_lt hNe_lt, Nat.mod_eq_of_lt hN0_lt] at h
    exact h
  have hdig := baseP_digits_injective (p := p)
    (a := fun m : Fin d => r ⟨(e % d + 1 + m.val) % d, Nat.mod_lt _ hd⟩)
    (b := fun m : Fin d => r ⟨(0 + 1 + m.val) % d, Nat.mod_lt _ hd⟩)
    (fun m => lt_trans (hr _) (by have := hp.out.two_le; omega))
    (fun m => lt_trans (hr _) (by have := hp.out.two_le; omega))
    hEq
  have hper : ∀ j : Fin d, r ⟨(j.val + e % d) % d, Nat.mod_lt _ hd⟩ = r j := by
    intro j
    let m : Fin d := finPrev hd j
    have hm_eq := congrFun hdig m
    have hR : (⟨(0 + 1 + m.val) % d, Nat.mod_lt _ hd⟩ : Fin d) = j := by
      apply Fin.ext
      have h := congrArg Fin.val (finNext_finPrev hd j)
      simpa [m, finNext, add_comm] using h
    have hL : (⟨(e % d + 1 + m.val) % d, Nat.mod_lt _ hd⟩ : Fin d) =
        ⟨(j.val + e % d) % d, Nat.mod_lt _ hd⟩ := by
      apply Fin.ext
      have h := congrArg Fin.val (finNext_finPrev hd j)
      simp only [finNext] at h
      calc (e % d + 1 + m.val) % d
          = ((m.val + 1) + e % d) % d := by congr 1; omega
        _ = ((m.val + 1) % d + e % d) % d := by rw [Nat.mod_add_mod]
        _ = (j.val + e % d) % d := by rw [h]
    rwa [hL, hR] at hm_eq
  have hmod0 : (⟨e % d, Nat.mod_lt _ hd⟩ : Fin d).val = 0 := hprim ⟨e % d, Nat.mod_lt _ hd⟩ hper
  have hd_dvd : d ∣ e := Nat.dvd_of_mod_eq_zero hmod0
  exact le_antisymm he_le (Nat.le_of_dvd he_pos hd_dvd)

end BasePDigits

/-! ============================================================================================
## Section 3: Tame Inertia Fundamental Character `ω_d` & Surjectivity
============================================================================================ -/

section TameInertiaFundamentalChar

variable {p : ℕ} [hp : ThePrime p]

/-- Every element of inertia `g ∈ inertiaGroup (Gp p) (intQpBar p)` acts trivially on
`ResidueField (OFlat (p := p))`. -/
lemma residue_smul_of_mem_inertia {g : Gp p} (hg : g ∈ inertiaGroup (Gp p) (intQpBar p))
    (x : OFlat (p := p)) :
    IsLocalRing.residue (OFlat (p := p)) (g • x) = IsLocalRing.residue (OFlat (p := p)) x := by
  have : Fact p.Prime := ⟨hp.out⟩
  have hginv : IsFrob (intQpBar p) (p ^ 0) g⁻¹ := by
    rw [pow_zero]
    exact (inertiaGroup (Gp p) (intQpBar p)).inv_mem hg
  have h := congrArg WittVector.constantCoeff
    (toWittResidue_smul_of_isFrob (p := p) (n := 0) (g := g) hginv (WittVector.teichmuller p x))
  have hsmul : ((Multiplicative.ofAdd 0, g) : FrobGal (p := p)) • WittVector.teichmuller p x =
      WittVector.teichmuller p (g • x) := by
    change g • WittVector.teichmuller p x = WittVector.teichmuller p (g • x)
    exact WittVector.map_teichmuller p (MulSemiringAction.toRingHom (Gp p) (OFlat (p := p)) g) x
  rw [hsmul] at h
  simpa [toWittResidue, WittVector.map_teichmuller, WittVector.teichmuller_coeff_zero] using h

/-- For `g ∈ inertiaGroup (Gp p) (intQpBar p)` and any `y ∈ valRingCp p`, `‖g • y - y‖ < 1`. -/
lemma norm_inertia_smul_sub_lt_one {g : Gp p} (hg : g ∈ inertiaGroup (Gp p) (intQpBar p))
    (y : ℂ_[p]) (hy : ‖y‖ ≤ 1) : ‖g • y - y‖ < 1 := by
  have : Fact p.Prime := ⟨hp.out⟩
  obtain ⟨x, hx_dist⟩ : ∃ x : PadicAlgCl p, ‖y - (x : ℂ_[p])‖ < 1 := by
    simpa [dist_eq_norm] using UniformSpace.Completion.denseRange_coe.exists_dist_lt y zero_lt_one
  have hx_le : ‖(x : ℂ_[p])‖ ≤ 1 := by
    have h1 : (x : ℂ_[p]) = y - (y - (x : ℂ_[p])) := by abel
    rw [h1, sub_eq_add_neg]
    exact le_trans (IsUltrametricDist.norm_add_le_max _ _)
      (by rw [norm_neg]; exact max_le hy hx_dist.le)
  have hx_mem : intQpBar p x ≤ 1 := by
    have h1 : intQpBar p x ≤ intQpBar p 1 :=
      (Selmer.valuation_intQpBar_le_iff x 1).mpr (by simpa using hx_le)
    simpa using h1
  have hgx_lt : ‖(g x : ℂ_[p]) - (x : ℂ_[p])‖ < 1 := by
    have hval := hg.2 x hx_mem
    have hlt : ‖(g x - x : PadicAlgCl p)‖ < 1 := by
      simpa using Selmer.valuation_intQpBar_lt_one_iff.mp hval
    have hcast : (g x : ℂ_[p]) - (x : ℂ_[p]) = ((g x - x : PadicAlgCl p) : ℂ_[p]) := by
      change algebraMap (PadicAlgCl p) ℂ_[p] (g x) - algebraMap (PadicAlgCl p) ℂ_[p] x =
        algebraMap (PadicAlgCl p) ℂ_[p] (g x - x)
      rw [map_sub]
    rw [hcast, UniformSpace.Completion.norm_coe]
    exact hlt
  have hgy_gx : ‖g • y - (g x : ℂ_[p])‖ < 1 := by
    have h1 : g • y - (g x : ℂ_[p]) = g • (y - (x : ℂ_[p])) := by
      rw [smul_sub]
      congr 1
      exact (smul_coe_Cp g x).symm
    rw [h1, norm_smul_Cp]
    exact hx_dist
  have hsplit : g • y - y = (g • y - (g x : ℂ_[p])) + (((g x : ℂ_[p]) - (x : ℂ_[p])) + ((x : ℂ_[p]) - y)) := by
    abel
  rw [hsplit]
  have hxy : ‖(x : ℂ_[p]) - y‖ < 1 := by rwa [norm_sub_rev]
  exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
    (max_lt hgy_gx (lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hgx_lt hxy)))

/-- In `OFlat`, `constantCoeff xi = (constantCoeff tau) ^ (p - 1)` and is nonzero. -/
lemma constantCoeff_xi_eq_pow_tau :
    WittVector.constantCoeff (xi (p := p)) = (WittVector.constantCoeff (tau (p := p))) ^ (p - 1) ∧
    WittVector.constantCoeff (xi (p := p)) ≠ 0 ∧
    IsLocalRing.residue (OFlat (p := p)) (WittVector.constantCoeff (xi (p := p))) = 0 := by
  have : Fact p.Prime := ⟨hp.out⟩
  have hmu_eq_tau : WittVector.constantCoeff (mu (p := p)) =
      (WittVector.constantCoeff (tau (p := p))) ^ p := by
    rw [← frobEnd_tau, constantCoeff_frobEnd]
  have hmu_eq_xi_tau : WittVector.constantCoeff (xi (p := p)) *
      WittVector.constantCoeff (tau (p := p)) = WittVector.constantCoeff (mu (p := p)) := by
    rw [← map_mul, xi_mul_tau]
  have htau_ne : WittVector.constantCoeff (tau (p := p)) ≠ 0 := by
    intro h0
    exact constantCoeff_mu_ne_zero (by rw [hmu_eq_tau, h0, zero_pow hp.out.ne_zero])
  have hxi_eq : WittVector.constantCoeff (xi (p := p)) =
      (WittVector.constantCoeff (tau (p := p))) ^ (p - 1) := by
    apply mul_right_cancel₀ htau_ne
    rw [hmu_eq_xi_tau, hmu_eq_tau, ← pow_succ, Nat.sub_add_cancel hp.out.pos]
  have hxi_ne : WittVector.constantCoeff (xi (p := p)) ≠ 0 := by
    rw [hxi_eq]; exact pow_ne_zero _ htau_ne
  have hres_tau : IsLocalRing.residue (OFlat (p := p)) (WittVector.constantCoeff (tau (p := p))) = 0 := by
    have h := congrArg WittVector.constantCoeff (toWittResidue_tau (p := p))
    simpa [toWittResidue] using h
  have hres_xi : IsLocalRing.residue (OFlat (p := p)) (WittVector.constantCoeff (xi (p := p))) = 0 := by
    rw [hxi_eq, map_pow, hres_tau, zero_pow (by have := hp.out.two_le; omega)]
  exact ⟨hxi_eq, hxi_ne, hres_xi⟩

/-- Existence of a `(p^d - 1)`-th root `π : OFlat` of `constantCoeff xi` (via `OFlat.isAbsIntegrallyClosed`). -/
lemma exists_oflat_root_xi {d : ℕ} (hd : 0 < d) :
    ∃ π : OFlat (p := p), π ^ (p ^ d - 1) = WittVector.constantCoeff (xi (p := p)) := by
  have : IsAbsIntegrallyClosed (OFlat (p := p)) := OFlat.isAbsIntegrallyClosed
  have hn_pos : 0 < p ^ d - 1 := by
    have h1 : 2 ≤ p ^ d := le_trans hp.out.two_le (by simpa using Nat.pow_le_pow_right hp.out.pos hd)
    omega
  let Q : Polynomial (OFlat (p := p)) :=
    Polynomial.X ^ (p ^ d - 1) - Polynomial.C (WittVector.constantCoeff (xi (p := p)))
  have hdeg_lt : (Polynomial.C (WittVector.constantCoeff (xi (p := p)))).degree <
      (Polynomial.X ^ (p ^ d - 1) : Polynomial (OFlat (p := p))).degree :=
    lt_of_le_of_lt Polynomial.degree_C_le
      (by rw [Polynomial.degree_X_pow]; exact WithBot.coe_lt_coe.mpr hn_pos)
  have hQm : Q.Monic := (Polynomial.monic_X_pow (p ^ d - 1)).sub_of_left hdeg_lt
  have hQdeg : 0 < Q.natDegree := by
    have hnd : Q.natDegree = p ^ d - 1 := by
      refine Polynomial.natDegree_eq_of_degree_eq_some ?_
      rw [Polynomial.degree_sub_eq_left_of_degree_lt hdeg_lt, Polynomial.degree_X_pow]
    rw [hnd]; exact hn_pos
  obtain ⟨π, hπ⟩ := IsAbsIntegrallyClosed.exists_root Q hQm hQdeg
  exact ⟨π, sub_eq_zero.mp (by simpa [Q, Polynomial.IsRoot.def] using hπ)⟩

/-- If `u : OFlat` has `‖u.untilt - 1‖ < 1` in `ℂ_[p]`, then `residue OFlat u = 1`. -/
lemma residue_eq_one_of_norm_untilt_sub_one_lt_one {u : OFlat (p := p)}
    (hlt : ‖((u.untilt : OC (p := p)) : ℂ_[p]) - 1‖ < 1) :
    IsLocalRing.residue (OFlat (p := p)) u = 1 := by
  have : Fact p.Prime := ⟨hp.out⟩
  rw [← sub_eq_zero, ← map_one (IsLocalRing.residue (OFlat (p := p))), ← map_sub,
    IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hunit
  have hAinf : IsUnit (WittVector.teichmuller p u - 1) := by
    rw [Ainf.isUnit_iff_isUnit_constantCoeff, map_sub, map_one, WittVector.constantCoeff_apply,
      WittVector.teichmuller_coeff_zero]
    exact hunit
  have hOC : IsUnit ((u.untilt : OC (p := p)) - 1) := by
    simpa [map_sub, map_one, theta_teichmuller] using hAinf.map (theta (p := p))
  obtain ⟨v, hv⟩ := hOC.exists_right_inv
  have hnorm1 : ‖((u.untilt : OC (p := p)) : ℂ_[p]) - 1‖ * ‖((v : OC (p := p)) : ℂ_[p])‖ = 1 := by
    rw [← norm_mul]
    have hcast : (((u.untilt : OC (p := p)) : ℂ_[p]) - 1) * ((v : OC (p := p)) : ℂ_[p]) = 1 := by
      simpa using congrArg Subtype.val hv
    rw [hcast, norm_one]
  have hv_le : ‖((v : OC (p := p)) : ℂ_[p])‖ ≤ 1 := mem_valRingCp.mp v.2
  nlinarith [norm_nonneg (((u.untilt : OC (p := p)) : ℂ_[p]) - 1),
             norm_nonneg ((v : OC (p := p)) : ℂ_[p])]

/-- For `g ∈ inertiaGroup (Gp p) (intQpBar p)`, `g • constantCoeff xi = u * constantCoeff xi`
for a unit `u : (OFlat (p := p))ˣ` with `residue OFlat u = 1`. -/
lemma exists_unit_inertia_smul_xi {g : Gp p} (hg : g ∈ inertiaGroup (Gp p) (intQpBar p)) :
    ∃ u : (OFlat (p := p))ˣ,
      g • WittVector.constantCoeff (xi (p := p)) = u.val * WittVector.constantCoeff (xi (p := p)) ∧
      IsLocalRing.residue (OFlat (p := p)) u.val = 1 := by
  have : Fact p.Prime := ⟨hp.out⟩
  obtain ⟨hxi_eq, hxi_ne, _⟩ := constantCoeff_xi_eq_pow_tau (p := p)
  -- `g • tau` is associated to `tau`, so `g • ξ₀ = u * ξ₀` for a unit `u : OFlatˣ`.
  obtain ⟨uA, huA⟩ := associated_smul_tau (p := p) (g := g)
  let uτ : (OFlat (p := p))ˣ := uA.map (WittVector.constantCoeff (p := p)).toMonoidHom
  have hτ_smul : g • WittVector.constantCoeff (tau (p := p)) =
      uτ⁻¹.val * WittVector.constantCoeff (tau (p := p)) := by
    have h1 := congrArg (WittVector.constantCoeff (p := p)) huA
    rw [map_mul] at h1
    have hsmul : WittVector.constantCoeff (g • tau (p := p)) =
        g • WittVector.constantCoeff (tau (p := p)) := rfl
    rw [hsmul] at h1
    calc g • WittVector.constantCoeff (tau (p := p))
        = (g • WittVector.constantCoeff (tau (p := p))) * uτ.val * uτ⁻¹.val := by
            rw [mul_assoc, Units.mul_inv, mul_one]
      _ = (g • WittVector.constantCoeff (tau (p := p))) * WittVector.constantCoeff uA.val * uτ⁻¹.val := rfl
      _ = WittVector.constantCoeff (tau (p := p)) * uτ⁻¹.val := by rw [h1]
      _ = uτ⁻¹.val * WittVector.constantCoeff (tau (p := p)) := mul_comm _ _
  let u : (OFlat (p := p))ˣ := (uτ⁻¹) ^ (p - 1)
  have hξ_smul : g • WittVector.constantCoeff (xi (p := p)) =
      u.val * WittVector.constantCoeff (xi (p := p)) := by
    rw [hxi_eq, smul_pow', hτ_smul, mul_pow]
    rfl
  -- Show `residue u = 1` via `associated_p_xi_sub_teichmuller`: `ξ₀.untilt = u_p * p` in `OC`.
  obtain ⟨vA, hvA⟩ := associated_p_xi_sub_teichmuller (p := p)
  let up : (OC (p := p))ˣ := -(vA.map (theta (p := p)).toMonoidHom)
  have hup_val : up.val = -(theta vA.val) := rfl
  have hξ_untilt : ((WittVector.constantCoeff (xi (p := p))).untilt : OC (p := p)) =
      up.val * (p : OC (p := p)) := by
    have h1 := congrArg (theta (p := p)) hvA
    rw [map_mul, map_sub, theta_xi, zero_sub, theta_teichmuller, map_natCast] at h1
    rw [hup_val]; linear_combination h1
  have hup_norm : ‖((up.val : OC (p := p)) : ℂ_[p])‖ = 1 := by
    have h1 : ((up.val : OC (p := p)) : ℂ_[p]) * ((up⁻¹.val : OC (p := p)) : ℂ_[p]) = 1 :=
      congrArg (fun a : OC (p := p) => (a : ℂ_[p])) up.mul_inv
    have hle1 : ‖((up.val : OC (p := p)) : ℂ_[p])‖ ≤ 1 := mem_valRingCp.mp up.val.2
    have hle2 : ‖((up⁻¹.val : OC (p := p)) : ℂ_[p])‖ ≤ 1 := mem_valRingCp.mp up⁻¹.val.2
    have hmul : ‖((up.val : OC (p := p)) : ℂ_[p])‖ * ‖((up⁻¹.val : OC (p := p)) : ℂ_[p])‖ = 1 := by
      rw [← norm_mul, h1, norm_one]
    nlinarith [norm_nonneg ((up.val : OC (p := p)) : ℂ_[p]),
               norm_nonneg ((up⁻¹.val : OC (p := p)) : ℂ_[p])]
  have hu_untilt : ((u.val.untilt : OC (p := p)) : ℂ_[p]) * ((up.val : OC (p := p)) : ℂ_[p]) =
      g • ((up.val : OC (p := p)) : ℂ_[p]) := by
    have h1 : (((g • WittVector.constantCoeff (xi (p := p))).untilt : OC (p := p)) : ℂ_[p]) =
        ((u.val.untilt : OC (p := p)) : ℂ_[p]) *
          (((WittVector.constantCoeff (xi (p := p))).untilt : OC (p := p)) : ℂ_[p]) := by
      rw [hξ_smul, map_mul]; rfl
    have h2 : (((g • WittVector.constantCoeff (xi (p := p))).untilt : OC (p := p)) : ℂ_[p]) =
        g • (((WittVector.constantCoeff (xi (p := p))).untilt : OC (p := p)) : ℂ_[p]) := by
      have hfg : ((1, g) : FrobGal (p := p)) • WittVector.constantCoeff (xi (p := p)) =
          g • WittVector.constantCoeff (xi (p := p)) := rfl
      have hv := untilt_frobGal_smul ((1, g) : FrobGal (p := p)) (WittVector.constantCoeff (xi (p := p)))
      rw [hfg] at hv
      simpa using congrArg Subtype.val hv
    have hp_fix : g • (p : ℂ_[p]) = (p : ℂ_[p]) := by
      have hp_coe : (p : ℂ_[p]) = ((p : PadicAlgCl p) : ℂ_[p]) := by simp
      rw [hp_coe, smul_coe_Cp]
      congr 1
      rw [map_natCast]
    have hp_ne : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    have hξ_coe : (((WittVector.constantCoeff (xi (p := p))).untilt : OC (p := p)) : ℂ_[p]) =
        ((up.val : OC (p := p)) : ℂ_[p]) * (p : ℂ_[p]) := by
      simpa using congrArg Subtype.val hξ_untilt
    rw [h2, hξ_coe, smul_mul', hp_fix] at h1
    apply mul_right_cancel₀ hp_ne
    linear_combination -h1
  have hlt : ‖((u.val.untilt : OC (p := p)) : ℂ_[p]) - 1‖ < 1 := by
    have hmul : ‖(((u.val.untilt : OC (p := p)) : ℂ_[p]) - 1) * ((up.val : OC (p := p)) : ℂ_[p])‖ =
        ‖g • ((up.val : OC (p := p)) : ℂ_[p]) - ((up.val : OC (p := p)) : ℂ_[p])‖ := by
      congr 1; linear_combination hu_untilt
    rw [norm_mul, hup_norm, mul_one] at hmul
    rw [hmul]
    exact norm_inertia_smul_sub_lt_one hg _ (by rw [hup_norm])
  exact ⟨u, hξ_smul, residue_eq_one_of_norm_untilt_sub_one_lt_one hlt⟩

/-- For any `π : OFlat` with `π ^ (p^d - 1) = constantCoeff xi` and `g ∈ inertiaGroup (Gp p) (intQpBar p)`,
there exists a unit `r_g : OFlatˣ` with `g • π = r_g * π` and `(residue r_g) ^ (p^d - 1) = 1`. -/
lemma exists_unit_inertia_smul_root_xi {d : ℕ} (hd : 0 < d) {π : OFlat (p := p)}
    (hπ : π ^ (p ^ d - 1) = WittVector.constantCoeff (xi (p := p)))
    {g : Gp p} (hg : g ∈ inertiaGroup (Gp p) (intQpBar p)) :
    ∃ r_g : (OFlat (p := p))ˣ,
      g • π = r_g.val * π ∧
      (IsLocalRing.residue (OFlat (p := p)) r_g.val) ^ (p ^ d - 1) = 1 := by
  obtain ⟨_, hξ_ne, _⟩ := constantCoeff_xi_eq_pow_tau (p := p)
  obtain ⟨u, hu_smul, hu_res⟩ := exists_unit_inertia_smul_xi (p := p) hg
  have hπ_pow_ne : π ^ (p ^ d - 1) ≠ 0 := hπ ▸ hξ_ne
  have hpow : (g • π) ^ (p ^ d - 1) = u.val * π ^ (p ^ d - 1) := by
    rw [← smul_pow', hπ, hu_smul]
  -- By `ValuationRing.dvd_total`, either `π ∣ g • π` or `g • π ∣ π`.
  have hr_ex : ∃ r : OFlat (p := p), g • π = r * π ∧ r ^ (p ^ d - 1) = u.val := by
    rcases ValuationRing.dvd_total π (g • π) with ⟨r, hr⟩ | ⟨s, hs⟩
    · refine ⟨r, by rw [hr, mul_comm], ?_⟩
      apply mul_right_cancel₀ hπ_pow_ne
      rw [← mul_pow, mul_comm r π, ← hr, hpow]
    · have hs_pow : s ^ (p ^ d - 1) * u.val = 1 := by
        apply mul_right_cancel₀ hπ_pow_ne
        calc s ^ (p ^ d - 1) * u.val * π ^ (p ^ d - 1)
            = s ^ (p ^ d - 1) * (u.val * π ^ (p ^ d - 1)) := by ring
          _ = s ^ (p ^ d - 1) * (g • π) ^ (p ^ d - 1) := by rw [← hpow]
          _ = (g • π * s) ^ (p ^ d - 1) := by rw [mul_comm, mul_pow]
          _ = π ^ (p ^ d - 1) := by rw [← hs]
          _ = 1 * π ^ (p ^ d - 1) := (one_mul _).symm
      have hs_unit : IsUnit s := by
        have hn_pos : 0 < p ^ d - 1 := by
          have h1 : 2 ≤ p ^ d := le_trans hp.out.two_le (by simpa using Nat.pow_le_pow_right hp.out.pos hd)
          omega
        refine isUnit_iff_exists_inv.mpr ⟨s ^ (p ^ d - 1 - 1) * u.val, ?_⟩
        calc s * (s ^ (p ^ d - 1 - 1) * u.val)
            = s ^ ((p ^ d - 1 - 1) + 1) * u.val := by rw [pow_succ]; ring
          _ = s ^ (p ^ d - 1) * u.val := by rw [Nat.sub_add_cancel hn_pos]
          _ = 1 := hs_pow
      obtain ⟨sU, rfl⟩ := hs_unit
      refine ⟨sU⁻¹.val, ?_, ?_⟩
      · calc g • π = (g • π * sU.val) * sU⁻¹.val := by rw [mul_assoc, Units.mul_inv, mul_one]
          _ = π * sU⁻¹.val := by rw [← hs]
          _ = sU⁻¹.val * π := mul_comm _ _
      · calc (sU⁻¹.val) ^ (p ^ d - 1)
            = (sU⁻¹.val) ^ (p ^ d - 1) * (sU.val ^ (p ^ d - 1) * u.val) := by rw [hs_pow, mul_one]
          _ = (sU⁻¹.val * sU.val) ^ (p ^ d - 1) * u.val := by rw [mul_pow, mul_assoc]
          _ = u.val := by rw [Units.inv_mul, one_pow, one_mul]
  rcases hr_ex with ⟨r, hr_smul, hr_pow⟩
  have hr_unit : IsUnit r := by
    have hn_pos : 0 < p ^ d - 1 := by
      have h1 : 2 ≤ p ^ d := le_trans hp.out.two_le (by simpa using Nat.pow_le_pow_right hp.out.pos hd)
      omega
    refine isUnit_iff_exists_inv.mpr ⟨r ^ (p ^ d - 1 - 1) * u⁻¹.val, ?_⟩
    calc r * (r ^ (p ^ d - 1 - 1) * u⁻¹.val)
        = r ^ ((p ^ d - 1 - 1) + 1) * u⁻¹.val := by rw [pow_succ]; ring
      _ = r ^ (p ^ d - 1) * u⁻¹.val := by rw [Nat.sub_add_cancel hn_pos]
      _ = u.val * u⁻¹.val := by rw [hr_pow]
      _ = 1 := u.mul_inv
  obtain ⟨rU, rfl⟩ := hr_unit
  refine ⟨rU, hr_smul, ?_⟩
  rw [← map_pow, hr_pow, hu_res]

/-- **Surjectivity of the Level-`d` Tame Fundamental Character `ω_d`:**
For any `π : OFlat` with `π ^ (p^d - 1) = constantCoeff xi` and any `(p^d - 1)`-th root of unity
`z : ResidueField OFlat` (`z ^ (p^d - 1) = 1`), there exist `g ∈ inertiaGroup (Gp p) (intQpBar p)`
and `r_g : OFlatˣ` such that `g • π = r_g * π` and `residue r_g = z`. -/
theorem exists_inertia_fundamentalChar_eq {d : ℕ} (hd : 0 < d) {π : OFlat (p := p)}
    (hπ : π ^ (p ^ d - 1) = WittVector.constantCoeff (xi (p := p)))
    (z : IsLocalRing.ResidueField (OFlat (p := p))) (hz : z ^ (p ^ d - 1) = 1) :
    ∃ g ∈ inertiaGroup (Gp p) (intQpBar p), ∃ r_g : (OFlat (p := p))ˣ,
      g • π = r_g.val * π ∧ IsLocalRing.residue (OFlat (p := p)) r_g.val = z := by
  classical
  have : Fact p.Prime := ⟨hp.out⟩
  have : NeZero d := ⟨Nat.ne_of_gt hd⟩
  set n : ℕ := p ^ d - 1
  have hn_pos : 0 < n := by
    have h1 : 2 ≤ p ^ d := le_trans hp.out.two_le (by simpa using Nat.pow_le_pow_right hp.out.pos hd)
    omega
  have hn_not_dvd : ¬ p ∣ n := New.Selmer.not_dvd_pow_sub_one (p := p) (f := d)
  -- Pick `x : PadicAlgCl p` with `x ^ n = p` and a primitive `n`-th root of unity `ζ₀ : PadicAlgCl p`.
  have hQ_deg : (Polynomial.X ^ n - Polynomial.C (p : PadicAlgCl p)).degree ≠ 0 := by
    rw [Polynomial.degree_X_pow_sub_C hn_pos]
    exact_mod_cast Nat.ne_of_gt hn_pos
  obtain ⟨x, hx_root⟩ := IsAlgClosed.exists_root (Polynomial.X ^ n - Polynomial.C (p : PadicAlgCl p)) hQ_deg
  have hx_pow : x ^ n = (p : PadicAlgCl p) :=
    sub_eq_zero.mp (by simpa [Polynomial.IsRoot.def] using hx_root)
  have hx_ne : x ≠ 0 := by
    intro h0
    have hp0 : (p : PadicAlgCl p) = 0 := by rw [← hx_pow, h0, zero_pow (Nat.ne_of_gt hn_pos)]
    exact Nat.cast_ne_zero.mpr hp.out.ne_zero hp0
  obtain ⟨ζ₀, hζ₀⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (PadicAlgCl p) n
  -- Compare `π.untilt` with `x` in `ℂ_[p]`: `v := π.untilt / x` has `‖v‖ = 1`.
  obtain ⟨vA, hvA⟩ := associated_p_xi_sub_teichmuller (p := p)
  let up : (OC (p := p))ˣ := -(vA.map (theta (p := p)).toMonoidHom)
  have hup_val : up.val = -(theta vA.val) := rfl
  have hξ_untilt : (((WittVector.constantCoeff (xi (p := p))).untilt : OC (p := p)) : ℂ_[p]) =
      ((up.val : OC (p := p)) : ℂ_[p]) * (p : ℂ_[p]) := by
    have h1 := congrArg (theta (p := p)) hvA
    rw [map_mul, map_sub, theta_xi, zero_sub, theta_teichmuller, map_natCast] at h1
    have h3 : (WittVector.constantCoeff (xi (p := p))).untilt = up.val * (p : OC (p := p)) := by
      rw [hup_val]; linear_combination h1
    simpa using congrArg Subtype.val h3
  have hup_norm : ‖((up.val : OC (p := p)) : ℂ_[p])‖ = 1 := by
    have h1 : ((up.val : OC (p := p)) : ℂ_[p]) * ((up⁻¹.val : OC (p := p)) : ℂ_[p]) = 1 :=
      congrArg (fun a : OC (p := p) => (a : ℂ_[p])) up.mul_inv
    have hle1 : ‖((up.val : OC (p := p)) : ℂ_[p])‖ ≤ 1 := mem_valRingCp.mp up.val.2
    have hle2 : ‖((up⁻¹.val : OC (p := p)) : ℂ_[p])‖ ≤ 1 := mem_valRingCp.mp up⁻¹.val.2
    have hmul : ‖((up.val : OC (p := p)) : ℂ_[p])‖ * ‖((up⁻¹.val : OC (p := p)) : ℂ_[p])‖ = 1 := by
      rw [← norm_mul, h1, norm_one]
    nlinarith [norm_nonneg ((up.val : OC (p := p)) : ℂ_[p]),
               norm_nonneg ((up⁻¹.val : OC (p := p)) : ℂ_[p])]
  let xC : ℂ_[p] := algebraMap (PadicAlgCl p) ℂ_[p] x
  have hxC_ne : xC ≠ 0 := by
    simpa [xC] using (algebraMap (PadicAlgCl p) ℂ_[p]).injective.ne hx_ne
  have hxC_pow : xC ^ n = (p : ℂ_[p]) := by
    change (algebraMap (PadicAlgCl p) ℂ_[p] x) ^ n = (p : ℂ_[p])
    rw [← map_pow, hx_pow, map_natCast]
  let v : ℂ_[p] := ((π.untilt : OC (p := p)) : ℂ_[p]) / xC
  have hv_pow : v ^ n = ((up.val : OC (p := p)) : ℂ_[p]) := by
    rw [div_pow, hxC_pow]
    have hπ_powC : (((π.untilt : OC (p := p)) : ℂ_[p])) ^ n =
        (((WittVector.constantCoeff (xi (p := p))).untilt : OC (p := p)) : ℂ_[p]) := by
      have h1 : (π.untilt : OC (p := p)) ^ n = (WittVector.constantCoeff (xi (p := p))).untilt := by
        rw [← map_pow, hπ]
      simpa using congrArg Subtype.val h1
    rw [hπ_powC, hξ_untilt, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)]
  have hv_norm : ‖v‖ = 1 := by
    have h1 : ‖v‖ ^ n = 1 := by rw [← norm_pow, hv_pow, hup_norm]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg v) (Nat.ne_of_gt hn_pos)).mp h1
  -- For each `i : Fin n`, use `IsLocalGalois.exists_inertia_smul_eq_of_pow_eq` to pick `g_i ∈ I_p`
  -- with `g_i • x = ζ₀^i * x`, and let `r_i : OFlatˣ` be the ratio `g_i • π = r_i * π`.
  have hgi_ex : ∀ i : Fin n, ∃ g ∈ inertiaGroup (Gp p) (intQpBar p), g • x = ζ₀ ^ i.val * x := fun i => by
    have hπ_unif : IsUniformiser (intQpBar p) (Units.mk0 (p : ℚ_[p]) NeZero.out).val :=
      New.Selmer.isUniformiser_ell
    have hx_eq : x ^ n = algebraMap ℚ_[p] (PadicAlgCl p) (Units.mk0 (p : ℚ_[p]) NeZero.out).val := by
      simpa using hx_pow
    have hy_eq : (ζ₀ ^ i.val * x) ^ n = x ^ n := by
      rw [mul_pow, ← pow_mul, mul_comm i.val n, pow_mul, hζ₀.pow_eq_one, one_pow, one_mul]
    exact (isLocalGalois_padic (p := p)).exists_inertia_smul_eq_of_pow_eq hπ_unif hn_pos hx_eq hy_eq
  let gOf : Fin n → Gp p := fun i => (hgi_ex i).choose
  have hgOf_mem : ∀ i : Fin n, gOf i ∈ inertiaGroup (Gp p) (intQpBar p) :=
    fun i => (hgi_ex i).choose_spec.1
  have hgOf_act : ∀ i : Fin n, gOf i • x = ζ₀ ^ i.val * x :=
    fun i => (hgi_ex i).choose_spec.2
  let rOf : Fin n → (OFlat (p := p))ˣ := fun i =>
    (exists_unit_inertia_smul_root_xi (p := p) hd hπ (hgOf_mem i)).choose
  have hrOf_smul : ∀ i : Fin n, gOf i • π = (rOf i).val * π :=
    fun i => (exists_unit_inertia_smul_root_xi (p := p) hd hπ (hgOf_mem i)).choose_spec.1
  have hrOf_pow : ∀ i : Fin n, (IsLocalRing.residue (OFlat (p := p)) (rOf i).val) ^ n = 1 :=
    fun i => (exists_unit_inertia_smul_root_xi (p := p) hd hπ (hgOf_mem i)).choose_spec.2
  -- For each `i`, `‖(rOf i).untilt - ζ₀^i‖ < 1` in `ℂ_[p]`.
  have hrOf_close : ∀ i : Fin n,
      ‖(((rOf i).val.untilt : OC (p := p)) : ℂ_[p]) - algebraMap (PadicAlgCl p) ℂ_[p] (ζ₀ ^ i.val)‖ < 1 := by
    intro i
    have hπC_ne : ((π.untilt : OC (p := p)) : ℂ_[p]) ≠ 0 := by
      intro h0
      have hv0 : v = 0 := by simp [v, h0]
      rw [hv0, norm_zero] at hv_norm; exact zero_ne_one hv_norm
    have h1 : (((rOf i).val.untilt : OC (p := p)) : ℂ_[p]) * ((π.untilt : OC (p := p)) : ℂ_[p]) =
        gOf i • ((π.untilt : OC (p := p)) : ℂ_[p]) := by
      have hfg : ((1, gOf i) : FrobGal (p := p)) • π = gOf i • π := rfl
      have hv := untilt_frobGal_smul ((1, gOf i) : FrobGal (p := p)) π
      rw [hfg, hrOf_smul i, map_mul] at hv
      have hv_coe := congrArg Subtype.val hv
      simpa using hv_coe
    have hπ_eq : ((π.untilt : OC (p := p)) : ℂ_[p]) = v * xC := (div_mul_cancel₀ _ hxC_ne).symm
    have hgxC : gOf i • xC = algebraMap (PadicAlgCl p) ℂ_[p] (ζ₀ ^ i.val) * xC := by
      change gOf i • (x : ℂ_[p]) = _
      rw [smul_coe_Cp, show gOf i x = gOf i • x from rfl, hgOf_act i]
      exact map_mul (algebraMap (PadicAlgCl p) ℂ_[p]) (ζ₀ ^ i.val) x
    have hr_mul_v : (((rOf i).val.untilt : OC (p := p)) : ℂ_[p]) * v =
        (gOf i • v) * algebraMap (PadicAlgCl p) ℂ_[p] (ζ₀ ^ i.val) := by
      apply mul_right_cancel₀ hxC_ne
      calc (((rOf i).val.untilt : OC (p := p)) : ℂ_[p]) * v * xC
          = (((rOf i).val.untilt : OC (p := p)) : ℂ_[p]) * ((π.untilt : OC (p := p)) : ℂ_[p]) := by
              rw [mul_assoc, ← hπ_eq]
        _ = gOf i • (v * xC) := by rw [h1, hπ_eq]
        _ = (gOf i • v) * (gOf i • xC) := smul_mul' (gOf i) v xC
        _ = (gOf i • v) * algebraMap (PadicAlgCl p) ℂ_[p] (ζ₀ ^ i.val) * xC := by rw [hgxC]; ring
    have hζ_norm : ‖algebraMap (PadicAlgCl p) ℂ_[p] (ζ₀ ^ i.val)‖ = 1 := by
      have hpow1 : (algebraMap (PadicAlgCl p) ℂ_[p] (ζ₀ ^ i.val)) ^ n = 1 := by
        rw [← map_pow, ← pow_mul, mul_comm i.val n, pow_mul, hζ₀.pow_eq_one, one_pow, map_one]
      have h1' : ‖algebraMap (PadicAlgCl p) ℂ_[p] (ζ₀ ^ i.val)‖ ^ n = 1 := by
        rw [← norm_pow, hpow1, norm_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.ne_of_gt hn_pos)).mp h1'
    have hmul : ‖((((rOf i).val.untilt : OC (p := p)) : ℂ_[p]) - algebraMap (PadicAlgCl p) ℂ_[p] (ζ₀ ^ i.val)) * v‖ =
        ‖(gOf i • v - v) * algebraMap (PadicAlgCl p) ℂ_[p] (ζ₀ ^ i.val)‖ := by
      congr 1; linear_combination hr_mul_v
    rw [norm_mul, hv_norm, mul_one, norm_mul, hζ_norm, mul_one] at hmul
    rw [hmul]
    exact norm_inertia_smul_sub_lt_one (hgOf_mem i) v (by rw [hv_norm])
  -- The map `f : Fin n → ResidueField OFlat := fun i => residue (rOf i)` is injective.
  let f : Fin n → IsLocalRing.ResidueField (OFlat (p := p)) :=
    fun i => IsLocalRing.residue (OFlat (p := p)) (rOf i).val
  have hf_inj : Function.Injective f := by
    intro i j hij
    -- `residue ((rOf i) - (rOf j)) = 0` implies `‖(rOf i).untilt - (rOf j).untilt‖ < 1`.
    have hdiff_lt : ‖(((rOf i).val.untilt : OC (p := p)) : ℂ_[p]) -
        (((rOf j).val.untilt : OC (p := p)) : ℂ_[p])‖ < 1 := by
      by_contra hge
      push Not at hge
      have hres0 : IsLocalRing.residue (OFlat (p := p)) ((rOf i).val - (rOf j).val) = 0 := by
        rw [map_sub]; exact sub_eq_zero.mpr hij
      have hnu : ¬ IsUnit ((rOf i).val - (rOf j).val) :=
        (IsLocalRing.mem_maximalIdeal _).mp ((IsLocalRing.residue_eq_zero_iff _).mp hres0)
      have hle : ‖(((rOf i).val.untilt : OC (p := p)) : ℂ_[p]) -
          (((rOf j).val.untilt : OC (p := p)) : ℂ_[p])‖ ≤ 1 := by
        rw [sub_eq_add_neg]
        exact le_trans (IsUltrametricDist.norm_add_le_max _ _)
          (max_le (mem_valRingCp.mp (rOf i).val.untilt.2) (by rw [norm_neg]; exact mem_valRingCp.mp (rOf j).val.untilt.2))
      have heq1 : ‖(((rOf i).val.untilt : OC (p := p)) : ℂ_[p]) -
          (((rOf j).val.untilt : OC (p := p)) : ℂ_[p])‖ = 1 := le_antisymm hle hge
      -- `theta` maps `ker(constantCoeff)` into `p * OC` (norm < 1), so if `rOf i - rOf j ∈ m_OFlat`,
      -- then `theta (teichmuller (rOf i) - teichmuller (rOf j))` has norm `< 1`.
      have hnot_unit_OC : ¬ IsUnit ((rOf i).val.untilt - (rOf j).val.untilt : OC (p := p)) := by
        intro huOC
        -- If `u := rOf i - rOf j ∈ m_OFlat`, then `u.untilt ∈ m_OC`, i.e. `‖u.untilt‖ < 1`.
        -- The elements `u.untilt` and `(rOf i).untilt - (rOf j).untilt` differ by a multiple of `p` in `OC`:
        have hmodp : ((p : OC (p := p)) ∣
            ((rOf i).val - (rOf j).val).untilt - ((rOf i).val.untilt - (rOf j).val.untilt)) := by
          set diff : Ainf (p := p) :=
            WittVector.teichmuller p ((rOf i).val - (rOf j).val) -
              (WittVector.teichmuller p (rOf i).val - WittVector.teichmuller p (rOf j).val)
          have hcc0 : diff.coeff 0 = 0 := by
            change WittVector.constantCoeff diff = 0
            simp only [diff, map_sub, WittVector.constantCoeff_apply,
              WittVector.teichmuller_coeff_zero, sub_self]
          have hdvd_p : (p : Ainf (p := p)) ∣ diff := by
            let w' : Ainf (p := p) := WittVector.mk p (fun m => diff.coeff (m + 1))
            have hwV : WittVector.verschiebung w' = diff := by
              ext m
              cases m with
              | zero => rw [WittVector.verschiebung_coeff_zero]; exact hcc0.symm
              | succ m => rw [WittVector.verschiebung_coeff_succ, WittVector.coeff_mk]
            have hperf_OFlat : Function.Surjective (frobenius (OFlat (p := p)) p) :=
              (PerfectRing.bijective_frobenius (R := OFlat (p := p)) (p := p)).2
            obtain ⟨qA, hqA⟩ := WittVector.frobenius_surjective_of_perfect p hperf_OFlat w'
            refine ⟨qA, ?_⟩
            rw [← hwV, ← hqA, WittVector.verschiebung_frobenius, mul_comm]
          simpa [diff, map_sub, map_natCast, theta_teichmuller] using map_dvd (theta (p := p)) hdvd_p
        rcases hmodp with ⟨qOC, hqOC⟩
        -- And `((rOf i).val - (rOf j).val).untilt` is not a unit in `OC` (by `untilt_dvd_iff`).
        have hnu_untilt : ¬ IsUnit (((rOf i).val - (rOf j).val).untilt : OC (p := p)) := by
          intro hu
          apply hnu
          rw [isUnit_iff_dvd_one]
          rw [isUnit_iff_dvd_one, ← map_one (PreTilt.untilt (O := OC (p := p)) (p := p))] at hu
          exact (untilt_dvd_iff (p := p)).mp hu
        -- Now `((rOf i).val - (rOf j).val).untilt` has norm `< 1`, and `p * qOC` has norm `< 1`,
        -- so `((rOf i).val.untilt - (rOf j).val.untilt)` has norm `< 1`, contradicting `heq1`.
        have hlt1 : ‖((((rOf i).val - (rOf j).val).untilt : OC (p := p)) : ℂ_[p])‖ < 1 := by
          have hle1 : ‖((((rOf i).val - (rOf j).val).untilt : OC (p := p)) : ℂ_[p])‖ ≤ 1 :=
            mem_valRingCp.mp (((rOf i).val - (rOf j).val).untilt).2
          by_contra hge1
          push Not at hge1
          have heq1' : ‖((((rOf i).val - (rOf j).val).untilt : OC (p := p)) : ℂ_[p])‖ = 1 :=
            le_antisymm hle1 hge1
          apply hnu_untilt
          have hinv_mem : ((((rOf i).val - (rOf j).val).untilt : OC (p := p)) : ℂ_[p])⁻¹ ∈ valRingCp p := by
            rw [mem_valRingCp, norm_inv, heq1', inv_one]
          refine isUnit_iff_exists_inv.mpr ⟨⟨_, hinv_mem⟩, Subtype.ext ?_⟩
          change ((((rOf i).val - (rOf j).val).untilt : OC (p := p)) : ℂ_[p]) *
            ((((rOf i).val - (rOf j).val).untilt : OC (p := p)) : ℂ_[p])⁻¹ = 1
          exact mul_inv_cancel₀ (fun h0 => by rw [h0, norm_zero] at heq1'; exact zero_ne_one heq1')
        have hpq_lt : ‖((p : OC (p := p)) : ℂ_[p]) * ((qOC : OC (p := p)) : ℂ_[p])‖ < 1 := by
          rw [norm_mul]
          have hp_norm : ‖((p : OC (p := p)) : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
            change ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹
            have h1 : (p : ℂ_[p]) = (((algebraMap ℚ_[p] (PadicAlgCl p) (p : ℚ_[p])) : PadicAlgCl p) : ℂ_[p]) := by
              simp
            rw [h1, UniformSpace.Completion.norm_coe, PadicAlgCl.norm_extends, Padic.norm_p]
          have hq_le : ‖((qOC : OC (p := p)) : ℂ_[p])‖ ≤ 1 := mem_valRingCp.mp qOC.2
          have hp_gt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
          have hinv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp_gt
          have hinv_pos : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr (by linarith)
          rw [hp_norm]; nlinarith [norm_nonneg ((qOC : OC (p := p)) : ℂ_[p])]
        have hsub_eq : (((rOf i).val.untilt : OC (p := p)) : ℂ_[p]) -
            (((rOf j).val.untilt : OC (p := p)) : ℂ_[p]) =
            ((((rOf i).val - (rOf j).val).untilt : OC (p := p)) : ℂ_[p]) -
              ((p : OC (p := p)) : ℂ_[p]) * ((qOC : OC (p := p)) : ℂ_[p]) := by
          have hc := congrArg Subtype.val hqOC
          change ((((rOf i).val - (rOf j).val).untilt : OC (p := p)) : ℂ_[p]) -
              ((((rOf i).val.untilt : OC (p := p)) : ℂ_[p]) - (((rOf j).val.untilt : OC (p := p)) : ℂ_[p])) =
            ((p : OC (p := p)) : ℂ_[p]) * ((qOC : OC (p := p)) : ℂ_[p]) at hc
          linear_combination -hc
        have hlt_both : ‖(((rOf i).val.untilt : OC (p := p)) : ℂ_[p]) -
            (((rOf j).val.untilt : OC (p := p)) : ℂ_[p])‖ < 1 := by
          rw [hsub_eq, sub_eq_add_neg]
          exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
            (max_lt hlt1 (by rwa [norm_neg]))
        linarith
      apply hnot_unit_OC
      have hinv_mem : ((((rOf i).val.untilt : OC (p := p)) : ℂ_[p]) -
          (((rOf j).val.untilt : OC (p := p)) : ℂ_[p]))⁻¹ ∈ valRingCp p := by
        rw [mem_valRingCp, norm_inv, heq1, inv_one]
      refine isUnit_iff_exists_inv.mpr ⟨⟨_, hinv_mem⟩, Subtype.ext ?_⟩
      change ((((rOf i).val.untilt : OC (p := p)) : ℂ_[p]) - (((rOf j).val.untilt : OC (p := p)) : ℂ_[p])) *
        ((((rOf i).val.untilt : OC (p := p)) : ℂ_[p]) - (((rOf j).val.untilt : OC (p := p)) : ℂ_[p]))⁻¹ = 1
      exact mul_inv_cancel₀ (fun h0 => by rw [h0, norm_zero] at heq1; exact zero_ne_one heq1)
    -- Therefore `‖ζ₀^i - ζ₀^j‖ < 1`, so `ζ₀^i = ζ₀^j`, hence `i = j`.
    have hζ_lt : ‖(ζ₀ ^ i.val - ζ₀ ^ j.val : PadicAlgCl p)‖ < 1 := by
      have hcast : ‖algebraMap (PadicAlgCl p) ℂ_[p] (ζ₀ ^ i.val - ζ₀ ^ j.val)‖ =
          ‖(ζ₀ ^ i.val - ζ₀ ^ j.val : PadicAlgCl p)‖ := UniformSpace.Completion.norm_coe _
      rw [← hcast, map_sub]
      have hsplit : algebraMap (PadicAlgCl p) ℂ_[p] (ζ₀ ^ i.val) -
            algebraMap (PadicAlgCl p) ℂ_[p] (ζ₀ ^ j.val) =
          (algebraMap (PadicAlgCl p) ℂ_[p] (ζ₀ ^ i.val) - (((rOf i).val.untilt : OC (p := p)) : ℂ_[p])) +
          (((((rOf i).val.untilt : OC (p := p)) : ℂ_[p]) - (((rOf j).val.untilt : OC (p := p)) : ℂ_[p])) +
           ((((rOf j).val.untilt : OC (p := p)) : ℂ_[p]) - algebraMap (PadicAlgCl p) ℂ_[p] (ζ₀ ^ j.val))) := by
        abel
      rw [hsplit]
      have hi' : ‖algebraMap (PadicAlgCl p) ℂ_[p] (ζ₀ ^ i.val) -
          (((rOf i).val.untilt : OC (p := p)) : ℂ_[p])‖ < 1 := by
        rw [norm_sub_rev]; exact hrOf_close i
      exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
        (max_lt hi' (lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hdiff_lt (hrOf_close j))))
    have hζ_val : intQpBar p (ζ₀ ^ i.val - ζ₀ ^ j.val) < 1 :=
      Selmer.valuation_intQpBar_lt_one_iff.mpr hζ_lt
    have hζ_eq : ζ₀ ^ i.val = ζ₀ ^ j.val :=
      eq_of_val_sub_lt_one (Selmer.valuation_natCast_eq_one hn_not_dvd)
        (by rw [← pow_mul, mul_comm i.val n, pow_mul, hζ₀.pow_eq_one, one_pow])
        (by rw [← pow_mul, mul_comm j.val n, pow_mul, hζ₀.pow_eq_one, one_pow])
        hζ_val
    exact Fin.ext (hζ₀.injOn_pow (Finset.mem_range.mpr i.isLt) (Finset.mem_range.mpr j.isLt) hζ_eq)
  -- Pigeonhole on the `n`-th roots of unity in `ResidueField OFlat`.
  let R : Finset (IsLocalRing.ResidueField (OFlat (p := p))) :=
    (Polynomial.nthRoots n (1 : IsLocalRing.ResidueField (OFlat (p := p)))).toFinset
  have hR_card : R.card ≤ n := (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots n 1)
  have hf_mem : ∀ i : Fin n, f i ∈ R := fun i => by
    simp only [R, Multiset.mem_toFinset, Polynomial.mem_nthRoots hn_pos]
    exact hrOf_pow i
  let S : Finset (IsLocalRing.ResidueField (OFlat (p := p))) := Finset.univ.image f
  have hS_sub : S ⊆ R := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
    exact hf_mem i
  have hS_card : S.card = n := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  have hSR : S = R := Finset.eq_of_subset_of_card_le hS_sub (by omega)
  have hz_mem : z ∈ S := by
    rw [hSR]
    simp only [R, Multiset.mem_toFinset, Polynomial.mem_nthRoots hn_pos]
    exact hz
  rcases Finset.mem_image.mp hz_mem with ⟨i, _, hi⟩
  exact ⟨gOf i, hgOf_mem i, rOf i, hrOf_smul i, hi⟩

end TameInertiaFundamentalChar

/-! ============================================================================================
## Section 4: Fontaine–Laffaille Theorem 5.3 (Primitive Cyclic Irreducibility)
============================================================================================ -/

section PrimitiveCyclicIrreducibility

variable {p : ℕ} [hp : ThePrime p]

/-- Explicit `A_inf + pdFil p` decomposition of `Acris.frob (Acris.ofAinf xi)`:
there exist `u₀ : Ainfˣ`, `w : Acris`, `z ∈ Acris.pdFil p` with `residue (constantCoeff u₀) = 1`
such that `Acris.frob (Acris.ofAinf xi) = p * (Acris.ofAinf u₀ + p * w + z)`. -/
private lemma acris_frob_ofAinf_xi_decomp :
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
    have h1 := congrArg WittVector.constantCoeff h_eq
    simpa [toWittResidue] using h1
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
  have hz_pd : z ∈ Acris.pdFil (p := p) p :=
    Ideal.mul_mem_left _ _ (Acris.pd_xi_mem_pdFil p)
  refine ⟨u₀, Acris.ofAinf w₀, z, hz_pd, hres_u₀, ?_⟩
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
    have h1 := (Acris.frob (p := p)).map_add' (Acris.ofAinf t) ((p : Acris (p := p)) * Acris.ofAinf u.val)
    have h2 := (Acris.frob (p := p)).map_mul' (p : Acris (p := p)) (Acris.ofAinf u.val)
    change Acris.frob _ = Acris.frob (Acris.ofAinf t) + Acris.frob ((p : Acris (p := p)) * Acris.ofAinf u.val) at h1
    change Acris.frob ((p : Acris (p := p)) * Acris.ofAinf u.val) =
      Acris.frob (p : Acris (p := p)) * Acris.frob (Acris.ofAinf u.val) at h2
    rw [h1, h2, map_natCast]
  rw [hxi_split, hfrob_add, hfrob_t, ht_p_eq, hxi_p, hfrob_u]
  ring

/-- Every `x ∈ Acris.pdFil r` (with `r < p - 1`) decomposes as `Acris.ofAinf (xi^r * b) + y`
with `y ∈ Acris.pdFil p`. -/
private lemma acris_pdFil_decomp_xi_pow {r : ℕ} (hr : r < p - 1)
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

/-- In a valuation ring, any nonempty finite family indexed by `Fin d` has a divisibility minimum. -/
private lemma exists_fin_dvd_min {R : Type*} [CommRing R] [IsDomain R] [ValuationRing R]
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
        exact ⟨a, Finset.mem_cons_self a ∅, fun j hj => by
          rw [Finset.mem_singleton.mp hj]⟩
  obtain ⟨j₀, _, hmin⟩ := hrec Finset.univ ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  exact ⟨j₀, fun j => hmin j (Finset.mem_univ j)⟩

/-- **Core `OFlat` Valuation Lemma:**
Given `π : OFlat` with `π^(p^d - 1) = ξ₀`, a unit `u₀ : OFlatˣ` with `residue u₀ = 1`,
units `v : Fin d → OFlatˣ`, and `b : Fin d → OFlat` satisfying the cyclic congruence
`ξ₀^p ∣ u₀^(r j) * (b j)^p - v j * ξ₀^(r (finNext j)) * b (finNext j)` for all `j : Fin d`:
1. `π ^ (cyclicWeightNat p hd r j) ∣ b j` for all `j : Fin d`;
2. writing `b j = c j * π ^ (cyclicWeightNat p hd r j)`, we have
   `ξ₀ ∣ u₀^(r j) * (c j)^p - v j * c (finNext j)` for all `j : Fin d`;
3. if `residue (c 0) = 0`, then `ξ₀ ∣ b j` for all `j : Fin d`. -/
private lemma oflat_cyclic_congruence_divisibility {d : ℕ} (hd : 0 < d)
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
  -- Step 1: Prove `π ^ (N j) ∣ b j` for all `j` via `w j := b j * π ^ (M - N j)`.
  let w : Fin d → OFlat (p := p) := fun j => b j * π ^ (M - N j)
  obtain ⟨j₀, hj₀_min⟩ := exists_fin_dvd_min hd w
  have hπM_dvd_w0 : π ^ M ∣ w j₀ := by
    by_contra hnot
    rcases ValuationRing.dvd_total (π ^ M) (w j₀) with h | ⟨q, hq⟩
    · exact hnot h
    · have hq_nu : ¬ IsUnit q := by
        intro hqu
        apply hnot
        obtain ⟨qU, rfl⟩ := hqu
        exact ⟨qU⁻¹.val, by rw [hq, mul_assoc, Units.mul_inv, mul_one]⟩
      have hw0_ne : w j₀ ≠ 0 := by
        intro h0
        apply hnot
        rw [h0]; exact dvd_zero _
      rcases hj₀_min (finNext hd j₀) with ⟨s, hs⟩
      -- Multiply `hcong j₀` by `π ^ (p * (M - N j₀))`.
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
        rw [← hLHS]
        refine dvd_trans ?_ hmul_dvd
        rw [hπ]
        exact dvd_mul_left _ _
      -- Substitute `π ^ M = w j₀ * q` and `w (finNext hd j₀) = w j₀ * s`, and cancel `(w j₀) ^ p`.
      have hcancel_dvd : q ^ p ∣ u₀.val ^ (r j₀) - (v j₀).val * q ^ (p - 1) * s := by
        rcases hmod_dvd with ⟨t, ht⟩
        refine ⟨t, ?_⟩
        apply mul_left_cancel₀ (pow_ne_zero p hw0_ne)
        have hπ_pm1 : π ^ ((p - 1) * M) = (w j₀ * q) ^ (p - 1) := by
          rw [mul_comm, pow_mul, hq]
        have hpow_w : (w j₀) ^ (p - 1) * w j₀ = (w j₀) ^ p := by
          rw [← pow_succ, Nat.sub_add_cancel hp.out.pos]
        calc (w j₀) ^ p * (u₀.val ^ (r j₀) - (v j₀).val * q ^ (p - 1) * s)
            = u₀.val ^ (r j₀) * (w j₀) ^ p - (v j₀).val * ((w j₀) ^ (p - 1) * q ^ (p - 1)) * (w j₀ * s) := by
                rw [← hpow_w]; ring
          _ = u₀.val ^ (r j₀) * (w j₀) ^ p - (v j₀).val * π ^ ((p - 1) * M) * w (finNext hd j₀) := by
                rw [← mul_pow, ← hπ_pm1, ← hs]
          _ = (π ^ M) ^ p * t := ht
          _ = (w j₀) ^ p * (q ^ p * t) := by rw [hq, mul_pow]; ring
      have hq_dvd_qp : q ∣ q ^ p := dvd_pow_self q hp.out.ne_zero
      have hq_dvd_qpm1 : q ∣ q ^ (p - 1) := dvd_pow_self q (by have := hp.out.two_le; omega)
      have hq_dvd_u : q ∣ u₀.val ^ (r j₀) := by
        have h1 := dvd_trans hq_dvd_qp hcancel_dvd
        have h2 : q ∣ (v j₀).val * q ^ (p - 1) * s :=
          dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq_dvd_qpm1 _) _
        have h3 := dvd_add h1 h2
        simpa [sub_add_cancel] using h3
      exact hq_nu (isUnit_of_dvd_unit hq_dvd_u (u₀.isUnit.pow (r j₀)))
  -- Therefore `π ^ N j ∣ b j` for all `j`.
  have hπN_dvd : ∀ j : Fin d, π ^ N j ∣ b j := fun j => by
    have hdvd : π ^ M ∣ b j * π ^ (M - N j) := dvd_trans hπM_dvd_w0 (hj₀_min j)
    rcases hdvd with ⟨cj, hcj⟩
    refine ⟨cj, ?_⟩
    apply mul_right_cancel₀ (pow_ne_zero (M - N j) hπ_ne)
    calc b j * π ^ (M - N j) = π ^ M * cj := hcj
      _ = π ^ (N j + (M - N j)) * cj := by rw [Nat.add_sub_of_le (le_of_lt (hN_lt j))]
      _ = π ^ N j * cj * π ^ (M - N j) := by rw [pow_add]; ring
  let c : Fin d → OFlat (p := p) := fun j => (hπN_dvd j).choose
  have hc_eq : ∀ j : Fin d, b j = c j * π ^ N j := fun j => by
    rw [(hπN_dvd j).choose_spec, mul_comm]
  -- Step 2: `ξ₀ ∣ u₀^(r j) * (c j)^p - v j * c (finNext j)` for all `j`.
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
      _ = π ^ (p * N j) * (π ^ M * (π ^ (p * M - (p * N j + M)) * t)) := by
            rw [pow_add, pow_add]; ring
  -- Step 3: If `residue (c 0) = 0`, then `ξ₀ ∣ b j` for all `j`.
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
      have hj := hstep j.val
      simpa [Nat.mod_eq_of_lt j.isLt] using hj
    obtain ⟨j₁, hj₁_min⟩ := exists_fin_dvd_min hd c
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

/-- Helper: `Acris.ofAinf (xi ^ r * b) ∈ Acris.pdFil r` for any `r : ℕ` and `b : Ainf`. -/
private lemma ofAinf_xi_pow_mul_mem_pdFil (r : ℕ) (b : Ainf (p := p)) :
    Acris.ofAinf (xi (p := p) ^ r * b) ∈ Acris.pdFil (p := p) r := by
  rw [map_mul, map_pow]
  have hxi : (Acris.ofAinf (xi (p := p))) ^ r ∈ Acris.pdFil (p := p) r := by
    rw [← Acris.factorial_mul_pd r (Acris.ofAinf (xi (p := p))) Acris.ofAinf_xi_mem_pdIdeal]
    exact Ideal.mul_mem_left _ _ (Acris.pd_xi_mem_pdFil r)
  exact Ideal.mul_mem_right _ _ hxi

/-- If `x ∈ Acris.pdFil r` (`r < p - 1`) decomposes as `ofAinf (xi^r * b) + y` with `y ∈ pdFil p`
and `constantCoeff xi ∣ constantCoeff b` in `OFlat`, then `AcrisMod.divFrob 1 r _ (AcrisMod.mk 1 x) = 0`. -/
private lemma acrisMod_divFrob_eq_zero_of_xi_dvd_b {r : ℕ} (hr : r < p - 1)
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
      ext m
      cases m with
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
  have h1_pd : Acris.ofAinf (xi (p := p) ^ r * r₁) ∈ Acris.pdFil (p := p) r :=
    ofAinf_xi_pow_mul_mem_pdFil r r₁
  have h2_pd1 : Acris.ofAinf (xi (p := p) ^ (r + 1) * WittVector.teichmuller p q₀) ∈ Acris.pdFil (p := p) (r + 1) :=
    ofAinf_xi_pow_mul_mem_pdFil (r + 1) _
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
      change x = (p : ℤ_[p]) • Acris.ofAinf (xi (p := p) ^ r * r₁) +
        (Acris.ofAinf (xi (p := p) ^ (r + 1) * WittVector.teichmuller p q₀) + y)
      rw [Algebra.smul_def, map_natCast, hx_split]
    rw [hsub, map_add, map_smul, Algebra.smul_def, map_natCast]
  have hp_dvd_div : (p : Acris (p := p)) ∣ Acris.divFrob r (Nat.le_of_lt hr) ⟨x, hx⟩ := by
    rw [hdiv_sum]
    refine dvd_add (dvd_mul_right _ _) ?_
    exact ⟨Acris.divFrob (r + 1) (by omega) ⟨_, h2y_pd1⟩, Acris.divFrob_succ (by omega) ⟨_, h2y_pd1⟩⟩
  rcases hp_dvd_div with ⟨w, hw⟩
  rw [hw]
  exact (Ideal.Quotient.eq_zero_iff_mem).mpr (by
    rw [pow_one, Ideal.mem_span_singleton]; exact ⟨w, rfl⟩)

/-- Helper: `g • xi` is associated to `xi` in `Ainf`, with a unit `u_ξA : Ainfˣ` such that
`g • xi = u_ξA * xi` and (when `g ∈ inertiaGroup`) `residue (constantCoeff u_ξA) = 1`. -/
private lemma exists_unit_ainf_inertia_smul_xi {g : Gp p}
    (hg : g ∈ inertiaGroup (Gp p) (intQpBar p)) :
    ∃ uA : (Ainf (p := p))ˣ,
      g • xi (p := p) = uA.val * xi (p := p) ∧
      IsLocalRing.residue (OFlat (p := p)) (WittVector.constantCoeff uA.val) = 1 := by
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
  have hres1 : IsLocalRing.residue (OFlat (p := p)) (WittVector.constantCoeff uA.val) = 1 := by
    obtain ⟨uO, huO_smul, huO_res⟩ := exists_unit_inertia_smul_xi (p := p) hg
    have hξ_ne : WittVector.constantCoeff (xi (p := p)) ≠ 0 :=
      (constantCoeff_xi_eq_pow_tau (p := p)).2.1
    have hcc : WittVector.constantCoeff uA.val = uO.val := by
      apply mul_right_cancel₀ hξ_ne
      have h1 := congrArg (WittVector.constantCoeff (p := p)) hξ_smul
      rw [map_mul] at h1
      have hsmul : WittVector.constantCoeff (g • xi (p := p)) =
          g • WittVector.constantCoeff (xi (p := p)) := rfl
      rw [hsmul, huO_smul] at h1
      exact h1.symm
    rw [hcc, huO_res]
  exact ⟨uA, hξ_smul, hres1⟩

/-- **Fontaine–Laffaille 1982, Theorem 5.3 (Irreducibility of Primitive Cyclic Realizations):**
For any prime `p`, any perfect field `k` of char `p`, any `d > 0`, any primitive weight tuple
`r : Fin d → ℕ` (`∀ j, r j < p - 1`, `IsPrimitivePeriod hd r`), any unit `u : kˣ`, any embedding
`ι : k →+* OFlat`, and any group homomorphism `ψ : Γ →* Gp p` fixing `ι` whose image contains
the inertia group `inertiaGroup (Gp p) (intQpBar p)`:

Every `Γ`-invariant additive subgroup `W` of
`TcrisHom (FLModule.cyclicSimpleWittModOne k hperf d hd r hr u) (AcrisModUnramTarget ι 1 ψ hfix)`
satisfies `W = ⊥ ∨ W = ⊤`.

The proof does not use full faithfulness or `TcrisHom.length_eq`; it computes the tame inertia
action directly via the fundamental character `ω_d`. -/
theorem TcrisHom.irred_cyclicSimpleWittModOne_of_isPrimitivePeriod.{u, w}
    {k : Type u} [Field k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p))
    {Γ : Type w} [Group Γ] (ψ : Γ →* Gp p) (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (hInertia : ∀ g ∈ inertiaGroup (Gp p) (intQpBar p), ∃ γ : Γ, ψ γ = g)
    (d : ℕ) (hd : 0 < d) (r : Fin d → ℕ) (hr : ∀ j, r j < p - 1)
    (hprim : IsPrimitivePeriod hd r) (u : kˣ)
    (W : AddSubgroup (TcrisHom (FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r hr u)
      (AcrisModUnramTarget (p := p) ι 1 ψ hfix)))
    (hW_gal : ∀ (g : Γ) (t), t ∈ W →
      TcrisHom.galAction _ (AcrisModUnramTarget (p := p) ι 1 ψ hfix) g t ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  classical
  have : Fact p.Prime := ⟨hp.out⟩
  let eW := WittMod.equivModOne p hperf
  let M := FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r hr u
  let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
  let eBasis : Fin d → M.Carrier := fun j => Pi.single j (1 : k)
  by_cases hWbot : W = ⊥
  · exact Or.inl hWbot
  right
  -- Pick `π : OFlat` with `π^(p^d - 1) = constantCoeff xi` and `u₀` from `acris_frob_ofAinf_xi_decomp`.
  obtain ⟨π, hπ⟩ := exists_oflat_root_xi (p := p) hd
  obtain ⟨u₀A, w_ξ, z_ξ, hz_ξ, hres_u₀, hfrob_ξ⟩ := acris_frob_ofAinf_xi_decomp (p := p)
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
    have hM_pos : 0 < M_exp := by
      have h1 : 2 ≤ p ^ d := le_trans hp.out.two_le (by simpa using Nat.pow_le_pow_right hp.out.pos hd)
      omega
    have h1 : (IsLocalRing.residue (OFlat (p := p)) π) ^ M_exp = 0 := by
      rw [← map_pow, hπ, hξ_res]
    exact eq_zero_of_pow_eq_zero h1
  -- Units `u_k j : kˣ` and their images `vO j : OFlatˣ`.
  let uk : Fin d → kˣ := fun j => if (finNext hd j).val = 0 then u else 1
  let vO : Fin d → (OFlat (p := p))ˣ := fun j => (uk j).map ι.toMonoidHom
  -- Expand `(ofAinf u₀A + p * w_ξ + z_ξ)^m = ofAinf (u₀A^m) + p * w₁ + z₁` with `z₁ ∈ pdFil p`.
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
  -- Helper: `AcrisMod.ofWittMod ι 1 (eW.symm c) = AcrisMod.mk 1 (Acris.ofAinf (teichmuller p (ι c)))`.
  have hofWitt_symm : ∀ c : k,
      AcrisMod.ofWittMod (p := p) ι 1 (eW.symm c) =
        AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p (ι c))) := fun c => by
    have heq : eW.symm c = WittMod.mk p k 1 (WittVector.teichmuller p c) := by
      apply eW.injective
      rw [eW.apply_symm_apply, WittMod.equivModOne_mk, WittVector.teichmuller_coeff_zero]
    rw [heq, AcrisMod.ofWittMod_mk]
    congr 1
    exact congrArg Acris.ofAinf (WittVector.map_teichmuller p ι c)
  -- For any `t : TcrisHom M P` and any lifts `xL j ∈ Acris.pdFil (r j)` with `AcrisMod.mk 1 (xL j) = t(e_j)`
  -- and decompositions `xL j = ofAinf (xi^(r j) * b j) + y j` (`y j ∈ pdFil p`), the `constantCoeff (b j)`
  -- satisfy the cyclic congruence in `OFlat`.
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
      obtain ⟨bj, yj, hyj, hxj_eq⟩ := acris_pdFil_decomp_xi_pow (p := p) (hr j) hxj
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
    rw [hdivM] at hcomm
    have hmap_smul := t.toLinearMap.map_smul (eW.symm (uk j).val) (eBasis (finNext hd j))
    rw [hmap_smul] at hcomm
    -- Rewrite both sides of `hcomm` in terms of `AcrisMod.mk 1`.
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
      rw [hofWitt_symm (uk j).val, hyNext, ← map_mul]
      rfl
    have hmk_eq : AcrisMod.mk (p := p) 1
        (Acris.divFrob (r j) (Nat.le_of_lt (hr j)) ⟨xL j, hxL j⟩ -
          Acris.ofAinf (WittVector.teichmuller p (vO j).val) * xL (finNext hd j)) = 0 := by
      rw [map_sub, ← hL, ← hR, hcomm]
      exact sub_self _
    have hp_dvd : (p : Acris (p := p)) ∣
        Acris.divFrob (r j) (Nat.le_of_lt (hr j)) ⟨xL j, hxL j⟩ -
          Acris.ofAinf (WittVector.teichmuller p (vO j).val) * xL (finNext hd j) := by
      have hmem := (Ideal.Quotient.eq_zero_iff_mem).mp hmk_eq
      rwa [pow_one, Ideal.mem_span_singleton] at hmem
    -- Compute `Acris.divFrob (r j) ⟨xL j, hxL j⟩` via `hexp_u` and `p_dvd_divFrob_of_mem_pdFil_p`.
    have ha_pd : Acris.ofAinf (xi (p := p) ^ (r j) * b j) ∈ Acris.pdFil (p := p) (r j) :=
      ofAinf_xi_pow_mul_mem_pdFil (r j) (b j)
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
      have hmul : Acris.ofAinf (xi (p := p) ^ (r j) * b j) =
          (Acris.ofAinf (xi (p := p))) ^ (r j) * Acris.ofAinf (b j) := by rw [map_mul, map_pow]
      rw [hmul]
      have hf1 : Acris.frob ((Acris.ofAinf (xi (p := p))) ^ (r j) * Acris.ofAinf (b j)) =
          Acris.frob ((Acris.ofAinf (xi (p := p))) ^ (r j)) * Acris.frob (Acris.ofAinf (b j)) :=
        map_mul (Acris.frob (p := p)) _ _
      have hf2 : Acris.frob ((Acris.ofAinf (xi (p := p))) ^ (r j)) =
          (Acris.frob (Acris.ofAinf (xi (p := p)))) ^ (r j) :=
        map_pow (Acris.frob (p := p)) _ (r j)
      have hf3 : Acris.frob (Acris.ofAinf (b j)) = Acris.ofAinf (frobEnd (b j)) := by
        rw [Acris.frob, Acris.act_ofAinf]; rfl
      rw [hf1, hf2, hfrob_ξ, mul_pow, hf3]
      ring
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
      rw [hmap]
      linear_combination hwf
    have hdvd := Acris.xi_pow_p_dvd_constantCoeff_of_mem_p_add_pdFil_p hmem_z hp_dvd_clean
    rw [map_sub, map_mul, map_mul, map_pow, map_mul, map_pow, constantCoeff_frobEnd] at hdvd
    have hteich_cc : WittVector.constantCoeff (WittVector.teichmuller p (vO j).val) = (vO j).val :=
      WittVector.teichmuller_coeff_zero p (vO j).val
    rw [hteich_cc, ← mul_assoc] at hdvd
    exact hdvd
  -- Uniqueness of leading coefficient `residue (c j)` for any lift of `t(e_j)`.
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
    -- Cancel `ξ₀^(r j)` (note `r j < p - 1`, so `p - r j ≥ 2 ≥ 1`) and `π^(N j)` (`N j < M_exp`).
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
      calc (c₁ - c₂) * π ^ N j
          = π ^ M_exp * q := by rw [hπ, hq]
        _ = π ^ (N j + 1 + (M_exp - 1 - N j)) * q := by rw [← hsplit]
        _ = π * (π ^ (M_exp - 1 - N j) * q) * π ^ N j := by rw [pow_add, pow_add, pow_one]; ring
    rcases hπ_dvd_c with ⟨q, hq⟩
    have hres := congrArg (IsLocalRing.residue (OFlat (p := p))) hq
    rw [map_sub, map_mul, hπ_res, zero_mul] at hres
    exact sub_eq_zero.mp hres
  -- For every `t : TcrisHom M P`, extract the canonical leading-term tuple `c(t) : Fin d → OFlat`.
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
      oflat_cyclic_congruence_divisibility (p := p) hd hr hπ hres_u₀O vO
        (fun j => WittVector.constantCoeff (b j)) hcong
    exact ⟨xL, hxL, b, y, c, hy, hmk, heq, hc_eq, hc_cong, hc_zero⟩
  -- Define `Φ : TcrisHom M P →+ ResidueField OFlat`.
  let Φfun : TcrisHom M P → IsLocalRing.ResidueField (OFlat (p := p)) := fun t =>
    IsLocalRing.residue (OFlat (p := p))
      ((hc_of_t t).choose_spec.choose_spec.choose_spec.choose_spec.choose ⟨0, hd⟩)
  have hΦ_eq_of_lift : ∀ (t : TcrisHom M P) (x₀ : Acris (p := p)) (b₀ : Ainf (p := p))
      (y₀ : Acris (p := p)) (_hy₀ : y₀ ∈ Acris.pdFil (p := p) p)
      (_hmk : AcrisMod.mk (p := p) 1 x₀ = t.toLinearMap (Pi.single ⟨0, hd⟩ (1 : k)))
      (_heq : x₀ = Acris.ofAinf (xi (p := p) ^ (r ⟨0, hd⟩) * b₀) + y₀)
      (c₀ : OFlat (p := p)) (_hc₀ : WittVector.constantCoeff b₀ = c₀ * π ^ N ⟨0, hd⟩),
      Φfun t = IsLocalRing.residue (OFlat (p := p)) c₀ := by
    intro t x₀ b₀ y₀ hy₀ hmk heq c₀ hc₀
    let spec := (hc_of_t t).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
    exact hres_unique ⟨0, hd⟩ _ x₀ _ b₀ _ y₀ (spec.1 ⟨0, hd⟩) hy₀
      ((spec.2.1 ⟨0, hd⟩).trans hmk.symm) (spec.2.2.1 ⟨0, hd⟩) heq _ c₀ (spec.2.2.2.1 ⟨0, hd⟩) hc₀
  have hΦ_add : ∀ t₁ t₂ : TcrisHom M P, Φfun (t₁ + t₂) = Φfun t₁ + Φfun t₂ := by
    intro t₁ t₂
    obtain ⟨x₁, _, b₁, y₁, c₁, hy₁, hmk₁, heq₁, hc₁, _, _⟩ := hc_of_t t₁
    obtain ⟨x₂, _, b₂, y₂, c₂, hy₂, hmk₂, heq₂, hc₂, _, _⟩ := hc_of_t t₂
    have hΦ1 := hΦ_eq_of_lift t₁ (x₁ ⟨0, hd⟩) (b₁ ⟨0, hd⟩) (y₁ ⟨0, hd⟩) (hy₁ _) (hmk₁ _) (heq₁ _) (c₁ _) (hc₁ _)
    have hΦ2 := hΦ_eq_of_lift t₂ (x₂ ⟨0, hd⟩) (b₂ ⟨0, hd⟩) (y₂ ⟨0, hd⟩) (hy₂ _) (hmk₂ _) (heq₂ _) (c₂ _) (hc₂ _)
    have hΦ12 := hΦ_eq_of_lift (t₁ + t₂) (x₁ ⟨0, hd⟩ + x₂ ⟨0, hd⟩) (b₁ ⟨0, hd⟩ + b₂ ⟨0, hd⟩)
      (y₁ ⟨0, hd⟩ + y₂ ⟨0, hd⟩) (Submodule.add_mem _ (hy₁ _) (hy₂ _))
      (by rw [map_add, hmk₁, hmk₂]; rfl)
      (by rw [heq₁, heq₂, mul_add, map_add]; ring)
      (c₁ ⟨0, hd⟩ + c₂ ⟨0, hd⟩)
      (by rw [map_add, hc₁, hc₂, add_mul])
    rw [hΦ12, hΦ1, hΦ2, map_add]
  have hΦ_zero : Φfun 0 = 0 := by
    have h := hΦ_add 0 0
    rw [zero_add] at h
    exact (add_left_cancel (h.symm.trans (add_zero _).symm)).symm.symm
  let Φ : TcrisHom M P →+ IsLocalRing.ResidueField (OFlat (p := p)) :=
    { toFun := Φfun, map_zero' := hΦ_zero, map_add' := hΦ_add }
  -- Injectivity of `Φ`:
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro t ht0
    obtain ⟨xL, hxL, b, y, c, hy, hmk, heq, hc, _, hzero⟩ := hc_of_t t
    have hc0 : IsLocalRing.residue (OFlat (p := p)) (c ⟨0, hd⟩) = 0 := by
      rw [← hΦ_eq_of_lift t (xL ⟨0, hd⟩) (b ⟨0, hd⟩) (y ⟨0, hd⟩) (hy _) (hmk _) (heq _) (c _) (hc _)]
      exact ht0
    have hξ_dvd_b := hzero hc0
    -- For every `j`, `AcrisMod.divFrob 1 (r j) (t(e_j)) = 0`, hence `t(e_{finNext j}) = 0`.
    have hte_zero : ∀ j : Fin d, t.toLinearMap (Pi.single j (1 : k)) = 0 := by
      intro j
      let j₀ := finPrev hd j
      have he_fil : eBasis j₀ ∈ M.fil (r j₀) :=
        fun m hm => Pi.single_eq_of_ne (fun h => by subst h; omega) 1
      have hcomm := t.comm_divFrob (r j₀) (Nat.le_of_lt (hr j₀)) ⟨eBasis j₀, he_fil⟩
      have hdivM : M.divFrob (r j₀) ⟨eBasis j₀, he_fil⟩ =
          eW.symm (uk j₀).val • eBasis j := by
        have h1 := FLModule.cyclicSimple_divFrob_single (p := p) k d hd r hr u j₀
        change (FLModule.cyclicSimple (p := p) k d hd r hr u).divFrob (r j₀) ⟨Pi.single j₀ (1 : k), he_fil⟩ =
          eW (eW.symm (uk j₀).val) • Pi.single j (1 : k)
        rw [eW.apply_symm_apply]
        simpa [j₀, finNext_finPrev, uk, apply_ite Units.val] using h1
      rw [hdivM] at hcomm
      have hmap_smul := t.toLinearMap.map_smul (eW.symm (uk j₀).val) (eBasis j)
      rw [hmap_smul] at hcomm
      have hdiv0 : (P.divFrob (r j₀) (Nat.le_of_lt (hr j₀))
          ⟨t.toLinearMap (eBasis j₀),
            t.map_fil (r j₀) (Nat.le_of_lt (hr j₀)) ⟨eBasis j₀, he_fil, rfl⟩⟩ : AcrisMod (p := p) 1) = 0 := by
        have hsub : (⟨t.toLinearMap (eBasis j₀),
              t.map_fil (r j₀) (Nat.le_of_lt (hr j₀)) ⟨eBasis j₀, he_fil, rfl⟩⟩ :
              AcrisMod.fil (p := p) 1 (r j₀)) =
            ⟨AcrisMod.mk 1 (xL j₀), Ideal.mem_map_of_mem _ (hxL j₀)⟩ := Subtype.ext (hmk j₀).symm
        exact (congrArg (AcrisMod.divFrob (p := p) 1 (r j₀) (Nat.le_of_lt (hr j₀))) hsub).trans
          (acrisMod_divFrob_eq_zero_of_xi_dvd_b (hr j₀) (hxL j₀) (hy j₀) (heq j₀) (hξ_dvd_b j₀))
      rw [hdiv0] at hcomm
      have hsmul0 : eW.symm (uk j₀).val • t.toLinearMap (Pi.single j (1 : k)) = 0 := hcomm
      have hunit : eW.symm (uk j₀)⁻¹.val * eW.symm (uk j₀).val = 1 := by
        rw [← map_mul, Units.inv_mul, map_one]
      calc t.toLinearMap (Pi.single j (1 : k))
          = (1 : @WittMod p ⟨hp.out⟩ k _ 1) • t.toLinearMap (Pi.single j (1 : k)) := (one_smul _ _).symm
        _ = (eW.symm (uk j₀)⁻¹.val * eW.symm (uk j₀).val) • t.toLinearMap (Pi.single j (1 : k)) := by
              rw [hunit]
        _ = eW.symm (uk j₀)⁻¹.val • (eW.symm (uk j₀).val • t.toLinearMap (Pi.single j (1 : k))) :=
              mul_smul _ _ _
        _ = 0 := by rw [hsmul0, smul_zero]
    ext v
    let vf : Fin d → k := v
    have hv : v = ∑ j : Fin d, eW.symm (vf j) • eBasis j := by
      have hv_fun : ∀ m : Fin d, vf m =
          ((∑ j : Fin d, eW.symm (vf j) • eBasis j : M.Carrier) : Fin d → k) m := by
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
            rw [ih]
            congr 1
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
  -- Every `Φ t` satisfies `(Φ t) ^ (p ^ d) = residue (ι u) * Φ t`.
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
    -- By induction on `m` (`0 ≤ m < d`), `(res (c 0))^(p^m) = res (c m)`.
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
        have hv1 : (vO ⟨m, hm'⟩).val = 1 := by
          change ι (uk ⟨m, hm'⟩).val = 1
          simp [uk, hne0]
        rw [hnext, hv1, map_one, one_mul]
    have hlast : d - 1 < d := by omega
    have hlast_next : finNext hd ⟨d - 1, hlast⟩ = ⟨0, hd⟩ := by
      apply Fin.ext; simp [finNext, Nat.sub_add_cancel hd]
    have hv_last : (vO ⟨d - 1, hlast⟩).val = ι u.val := by
      change ι (uk ⟨d - 1, hlast⟩).val = ι u.val
      simp [uk, hlast_next]
    change (Φfun t) ^ (p ^ d) = IsLocalRing.residue (OFlat (p := p)) (ι u.val) * Φfun t
    rw [hΦ0]
    calc (IsLocalRing.residue (OFlat (p := p)) (c ⟨0, hd⟩)) ^ (p ^ d)
        = ((IsLocalRing.residue (OFlat (p := p)) (c ⟨0, hd⟩)) ^ (p ^ (d - 1))) ^ p := by
            rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hd]
      _ = (IsLocalRing.residue (OFlat (p := p)) (c ⟨d - 1, hlast⟩)) ^ p := by
            rw [hiter (d - 1) hlast]
      _ = IsLocalRing.residue (OFlat (p := p)) (vO ⟨d - 1, hlast⟩).val *
            IsLocalRing.residue (OFlat (p := p)) (c (finNext hd ⟨d - 1, hlast⟩)) := hstep ⟨d - 1, hlast⟩
      _ = IsLocalRing.residue (OFlat (p := p)) (ι u.val) *
            IsLocalRing.residue (OFlat (p := p)) (c ⟨0, hd⟩) := by rw [hlast_next, hv_last]
  -- `I_p`-equivariance of `Φ`: for `γ : Γ` with `ψ γ ∈ I_p` and `ψ γ • π = r_g * π`:
  -- `Φ (galAction M P γ t) = (residue r_g)^(N 0) * Φ t`.
  have hΦ_inertia : ∀ (γ : Γ) (hγ : ψ γ ∈ inertiaGroup (Gp p) (intQpBar p))
      (r_g : (OFlat (p := p))ˣ) (_hrg : ψ γ • π = r_g.val * π) (t : TcrisHom M P),
      Φ (TcrisHom.galAction M P γ t) =
        (IsLocalRing.residue (OFlat (p := p)) r_g.val) ^ (N ⟨0, hd⟩) * Φ t := by
    intro γ hγ r_g hrg t
    obtain ⟨xL, _, b, y, c, hy, hmk, heq, hc, _, _⟩ := hc_of_t t
    obtain ⟨uξA, huξA_smul, huξA_res⟩ := exists_unit_ainf_inertia_smul_xi (p := p) hγ
    have hΦt := hΦ_eq_of_lift t (xL ⟨0, hd⟩) (b ⟨0, hd⟩) (y ⟨0, hd⟩) (hy _) (hmk _) (heq _) (c _) (hc _)
    let x' := Acris.galAct (ψ γ) (xL ⟨0, hd⟩)
    let b' : Ainf (p := p) := uξA.val ^ (r ⟨0, hd⟩) * (ψ γ • b ⟨0, hd⟩)
    let y' := Acris.galAct (ψ γ) (y ⟨0, hd⟩)
    have hy' : y' ∈ Acris.pdFil (p := p) p := Acris.galAct_mem_pdFil (ψ γ) p (hy ⟨0, hd⟩)
    have hmk' : AcrisMod.mk (p := p) 1 x' =
        (TcrisHom.galAction M P γ t).toLinearMap (Pi.single ⟨0, hd⟩ (1 : k)) := by
      change AcrisMod.mk 1 (Acris.galAct (ψ γ) (xL ⟨0, hd⟩)) =
        AcrisMod.galAct 1 (ψ γ) (t.toLinearMap (Pi.single ⟨0, hd⟩ (1 : k)))
      rw [← hmk ⟨0, hd⟩, AcrisMod.galAct_mk]
    have heq' : x' = Acris.ofAinf (xi (p := p) ^ (r ⟨0, hd⟩) * b') + y' := by
      change Acris.galAct (ψ γ) (xL ⟨0, hd⟩) = _
      rw [heq ⟨0, hd⟩, map_add, Acris.galAct, Acris.act_ofAinf]
      congr 1
      apply congrArg Acris.ofAinf
      change ((1, ψ γ) : FrobGal (p := p)) • (xi (p := p) ^ (r ⟨0, hd⟩) * b ⟨0, hd⟩) = _
      change ψ γ • (xi (p := p) ^ (r ⟨0, hd⟩) * b ⟨0, hd⟩) = _
      rw [smul_mul', smul_pow', huξA_smul, mul_pow]
      dsimp only [b']; ring
    let c' : OFlat (p := p) :=
      (WittVector.constantCoeff uξA.val) ^ (r ⟨0, hd⟩) * (ψ γ • c ⟨0, hd⟩) * r_g.val ^ (N ⟨0, hd⟩)
    have hc' : WittVector.constantCoeff b' = c' * π ^ N ⟨0, hd⟩ := by
      have hsmul_cc : WittVector.constantCoeff (ψ γ • b ⟨0, hd⟩) =
          ψ γ • WittVector.constantCoeff (b ⟨0, hd⟩) := rfl
      simp only [b', c', map_mul, map_pow, hsmul_cc, hc ⟨0, hd⟩, smul_mul', smul_pow', hrg, mul_pow]
      ring
    have hΦgt := hΦ_eq_of_lift (TcrisHom.galAction M P γ t) x' b' y' hy' hmk' heq' c' hc'
    change Φfun (TcrisHom.galAction M P γ t) =
      (IsLocalRing.residue (OFlat (p := p)) r_g.val) ^ (N ⟨0, hd⟩) * Φfun t
    rw [hΦgt, hΦt]
    simp only [c', map_mul, map_pow, huξA_res, one_pow, one_mul,
      residue_smul_of_mem_inertia hγ (c ⟨0, hd⟩)]
    ring
  -- Rescale `Φ` by a `(p^d - 1)`-th root `α` of `residue (ι u)` to land in `{z | z^(p^d) = z}`.
  have hα_ex : ∃ α : IsLocalRing.ResidueField (OFlat (p := p)),
      α ≠ 0 ∧ α ^ M_exp = IsLocalRing.residue (OFlat (p := p)) (ι u.val) := by
    have : IsAbsIntegrallyClosed (OFlat (p := p)) := OFlat.isAbsIntegrallyClosed
    have hM_pos : 0 < M_exp := by
      have h1 : 2 ≤ p ^ d := le_trans hp.out.two_le (by simpa using Nat.pow_le_pow_right hp.out.pos hd)
      omega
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
    refine ⟨IsLocalRing.residue (OFlat (p := p)) α₀, ?_, by rw [← map_pow, hα₀_pow]⟩
    intro h0
    have hu_res0 : IsLocalRing.residue (OFlat (p := p)) (ι u.val) = 0 := by
      rw [← hα₀_pow, map_pow, h0, zero_pow (Nat.ne_of_gt hM_pos)]
    exact ((u.isUnit.map ι).map (IsLocalRing.residue (OFlat (p := p)))).ne_zero hu_res0
  obtain ⟨α, hα_ne, hα_pow⟩ := hα_ex
  let Ψ : TcrisHom M P →+ IsLocalRing.ResidueField (OFlat (p := p)) :=
    { toFun := fun t => α⁻¹ * Φ t
      map_zero' := by simp
      map_add' := fun t₁ t₂ => by simp [mul_add] }
  have hΨ_inj : Function.Injective Ψ := fun t₁ t₂ h =>
    hΦ_inj (mul_left_cancel₀ (inv_ne_zero hα_ne) h)
  have hΨ_pow : ∀ t : TcrisHom M P, (Ψ t) ^ (p ^ d) = Ψ t := fun t => by
    change (α⁻¹ * Φ t) ^ (p ^ d) = α⁻¹ * Φ t
    rw [mul_pow, hΦ_pow t]
    have hα_pd : (α⁻¹) ^ (p ^ d) * IsLocalRing.residue (OFlat (p := p)) (ι u.val) = α⁻¹ := by
      rw [← hα_pow, inv_pow]
      have h1 : 1 ≤ p ^ d := Nat.one_le_pow d p hp.out.pos
      calc (α ^ (p ^ d))⁻¹ * α ^ M_exp
          = (α ^ (M_exp + 1))⁻¹ * α ^ M_exp := by rw [Nat.sub_add_cancel h1]
        _ = (α ^ M_exp * α)⁻¹ * α ^ M_exp := by rw [pow_succ]
        _ = α⁻¹ * ((α ^ M_exp)⁻¹ * α ^ M_exp) := by rw [mul_inv]; ring
        _ = α⁻¹ := by rw [inv_mul_cancel₀ (pow_ne_zero M_exp hα_ne), mul_one]
    rw [← mul_assoc, hα_pd]
  -- Pick a nonzero `t₀ ∈ W`, set `v₀ := Ψ t₀ ≠ 0`.
  obtain ⟨t₀, ht₀_mem, ht₀_ne⟩ : ∃ t₀ ∈ W, t₀ ≠ 0 := by
    by_contra h
    push Not at h
    apply hWbot
    ext t; simp only [AddSubgroup.mem_bot]
    exact ⟨fun ht => h t ht, fun h0 => h0 ▸ W.zero_mem⟩
  set v₀ := Ψ t₀
  have hv₀_ne : v₀ ≠ 0 := fun h0 => ht₀_ne (hΨ_inj (h0.trans (map_zero Ψ).symm))
  -- Define the subring `E ⊆ K_d := {x | x^(p^d) = x}` generated by `{z^(N 0) | z^(p^d - 1) = 1}`.
  let K_d : Subfield (IsLocalRing.ResidueField (OFlat (p := p))) :=
    { carrier := { x | x ^ (p ^ d) = x }
      mul_mem' := fun {a b} ha hb => by change (a * b) ^ (p ^ d) = a * b; rw [mul_pow, ha, hb]
      one_mem' := one_pow (p ^ d)
      add_mem' := fun {a b} ha hb => by
        change (a + b) ^ (p ^ d) = a + b
        rw [add_pow_char_pow, ha, hb]
      zero_mem' := zero_pow (pow_ne_zero d hp.out.ne_zero)
      neg_mem' := fun {a} ha => by
        change (-a) ^ (p ^ d) = -a
        have h : (a + (-a)) ^ (p ^ d) = 0 := by rw [add_neg_cancel, zero_pow (pow_ne_zero d hp.out.ne_zero)]
        rw [add_pow_char_pow, ha] at h
        exact eq_neg_of_add_eq_zero_right h
      inv_mem' := fun {a} ha => by
        change (a⁻¹) ^ (p ^ d) = a⁻¹
        rw [inv_pow, ha] }
  -- `K_d` is finite with `Nat.card K_d ≤ p ^ d` (roots of `X^(p^d) - X`).
  let R_Kd : Finset (IsLocalRing.ResidueField (OFlat (p := p))) :=
    (Polynomial.X ^ (p ^ d) - Polynomial.X : Polynomial (IsLocalRing.ResidueField (OFlat (p := p)))).roots.toFinset
  have hKd_sub : ∀ x : K_d, x.1 ∈ R_Kd := fun x => by
    have hP_ne : (Polynomial.X ^ (p ^ d) - Polynomial.X :
        Polynomial (IsLocalRing.ResidueField (OFlat (p := p)))) ≠ 0 := by
      intro h0
      have h1 : (Polynomial.X ^ (p ^ d) : Polynomial (IsLocalRing.ResidueField (OFlat (p := p)))).natDegree =
          (Polynomial.X : Polynomial (IsLocalRing.ResidueField (OFlat (p := p)))).natDegree := by
        rw [sub_eq_zero.mp h0]
      simp only [Polynomial.natDegree_X_pow, Polynomial.natDegree_X] at h1
      have h2 : 2 ≤ p ^ d := le_trans hp.out.two_le (by simpa using Nat.pow_le_pow_right hp.out.pos hd)
      omega
    simp only [R_Kd, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
    exact x.2
  have hRKd_card : R_Kd.card ≤ p ^ d := by
    have h1 := Multiset.toFinset_card_le
      (Polynomial.X ^ (p ^ d) - Polynomial.X : Polynomial (IsLocalRing.ResidueField (OFlat (p := p)))).roots
    have h2 := Polynomial.card_roots' (Polynomial.X ^ (p ^ d) - Polynomial.X :
      Polynomial (IsLocalRing.ResidueField (OFlat (p := p))))
    have hdeg : (Polynomial.X ^ (p ^ d) - Polynomial.X :
        Polynomial (IsLocalRing.ResidueField (OFlat (p := p)))).natDegree ≤ p ^ d := by
      refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
      simp only [Polynomial.natDegree_X_pow, Polynomial.natDegree_X, max_le_iff, le_refl, true_and]
      exact Nat.one_le_pow d p hp.out.pos
    exact le_trans h1 (le_trans h2 hdeg)
  -- `K_d` is `Finite`, and `Set.image Ψ W ⊆ K_d`.
  let toRKd : K_d → R_Kd := fun x => ⟨x.1, hKd_sub x⟩
  have htoRKd_inj : Function.Injective toRKd := fun a b h =>
    Subtype.ext (congrArg (fun z : R_Kd => z.1) h)
  have hKd_fin : Finite K_d := Finite.of_injective toRKd htoRKd_inj
  let hKd_fintype : Fintype K_d := Fintype.ofFinite K_d
  have hKd_card_le : Fintype.card K_d ≤ p ^ d := by
    calc Fintype.card K_d ≤ Fintype.card R_Kd := Fintype.card_le_of_injective toRKd htoRKd_inj
      _ = R_Kd.card := Fintype.card_coe R_Kd
      _ ≤ p ^ d := hRKd_card
  -- Let `E : Subfield K_d` be the additive subgroup generated by `{z^(N 0) | z^(p^d - 1) = 1}`
  -- (which is closed under multiplication, hence a subfield of `K_d`).
  let G_set : Set K_d := { y : K_d | ∃ z : IsLocalRing.ResidueField (OFlat (p := p)),
    z ^ M_exp = 1 ∧ y.1 = z ^ N ⟨0, hd⟩ }
  let E_add : AddSubgroup K_d := AddSubgroup.closure G_set
  have hG_mul : ∀ a ∈ G_set, ∀ b ∈ G_set, a * b ∈ G_set := by
    rintro a ⟨za, hza, ha⟩ b ⟨zb, hzb, hb⟩
    refine ⟨za * zb, by rw [mul_pow, hza, hzb, one_mul], ?_⟩
    change a.1 * b.1 = (za * zb) ^ N ⟨0, hd⟩
    rw [ha, hb, mul_pow]
  have hE_mul : ∀ a ∈ E_add, ∀ b ∈ E_add, a * b ∈ E_add := by
    intro a ha
    refine AddSubgroup.closure_induction (p := fun x _ => ∀ b ∈ E_add, x * b ∈ E_add)
      ?_ ?_ ?_ ?_ ha
    · intro g hg b hb
      refine AddSubgroup.closure_induction (p := fun y _ => g * y ∈ E_add)
        ?_ ?_ ?_ ?_ hb
      · intro g' hg'; exact AddSubgroup.subset_closure (hG_mul g hg g' hg')
      · rw [mul_zero]; exact E_add.zero_mem
      · intro x y _ _ hx hy; rw [mul_add]; exact E_add.add_mem hx hy
      · intro x _ hx; rw [mul_neg]; exact E_add.neg_mem hx
    · intro b _; rw [zero_mul]; exact E_add.zero_mem
    · intro x y _ _ hx hy b hb; rw [add_mul]; exact E_add.add_mem (hx b hb) (hy b hb)
    · intro x _ hx b hb; rw [neg_mul]; exact E_add.neg_mem (hx b hb)
  have hE_one : (1 : K_d) ∈ E_add :=
    AddSubgroup.subset_closure ⟨1, one_pow M_exp, (one_pow _).symm⟩
  let E_ring : Subring K_d :=
    { carrier := E_add
      mul_mem' := fun ha hb => hE_mul _ ha _ hb
      one_mem' := hE_one
      add_mem' := fun ha hb => E_add.add_mem ha hb
      zero_mem' := E_add.zero_mem
      neg_mem' := fun ha => E_add.neg_mem ha }
  -- Since `E_ring` is a finite integral domain, it is a field (`Fintype.card E_ring = p ^ e`).
  let hE_fintype : Fintype E_ring := Fintype.ofFinite E_ring
  let hE_field : Field E_ring := Fintype.fieldOfDomain E_ring
  have hE_charP : CharP E_ring p :=
    (RingHom.charP_iff (K_d.subtype.comp E_ring.subtype)
      (Subtype.val_injective.comp Subtype.val_injective) p).mpr inferInstance
  obtain ⟨e, _, he_card⟩ := FiniteField.card E_ring p
  have he_le : (e : ℕ) ≤ d := by
    have hle : p ^ (e : ℕ) ≤ p ^ d := by
      rw [← he_card]
      exact le_trans (Fintype.card_le_of_injective Subtype.val Subtype.val_injective) hKd_card_le
    exact (Nat.pow_le_pow_iff_right hp.out.one_lt).mp hle
  -- Every `y ∈ E_ring` satisfies `y ^ (p ^ (e : ℕ)) = y`.
  have hE_fermat : ∀ y : E_ring, y ^ (p ^ (e : ℕ)) = y := fun y => by
    rw [← he_card]
    exact FiniteField.pow_card y
  -- The goal is `p^d - 1 ∣ N 0 * (p^e - 1)`. In `E_ring`: for every `z : ResidueField OFlat` with
  -- `z ^ M_exp = 1`, `(z ^ N 0) ^ (p^e) = z ^ N 0`, so `z ^ (N 0 * (p^e - 1)) = 1`. This is applied to a
  -- primitive `M_exp`-th root of unity `z₀ : ResidueField OFlat`, which is constructed first:
  -- `M_exp` is coprime to `p`, so `X^M_exp - 1` is separable over `ResidueField OFlat`, and in `OFlat`
  -- `X^M_exp - 1` splits into linear factors (since `OFlat` is `IsAbsIntegrallyClosed`), so its
  -- reduction mod `m_OFlat` splits into `M_exp` distinct roots in `ResidueField OFlat`.
  -- Therefore `μ_M := (rootsOfUnity M_exp (ResidueField OFlat))` has cardinality `M_exp`, hence is cyclic of order `M_exp`,
  -- so it has a generator `z₀` of order `M_exp`.
  have hz₀_ex : ∃ z₀ : IsLocalRing.ResidueField (OFlat (p := p)), IsPrimitiveRoot z₀ M_exp := by
    have : NeZero d := ⟨Nat.ne_of_gt hd⟩
    have hM_not_dvd : ¬ p ∣ M_exp := New.Selmer.not_dvd_pow_sub_one (p := p) (f := d)
    have hM_pos : 0 < M_exp := by
      have h1 : 2 ≤ p ^ d := le_trans hp.out.two_le (by simpa using Nat.pow_le_pow_right hp.out.pos hd)
      omega
    have hM_ne : M_exp ≠ 0 := Nat.ne_of_gt hM_pos
    have : NeZero M_exp := ⟨hM_ne⟩
    -- `X^M_exp - 1` is separable over `CFlat` (char `p` with `¬ p ∣ M_exp`) and splits (`IsAlgClosed CFlat`).
    have hM_ne_C : (M_exp : CFlat (p := p)) ≠ 0 := by
      intro h0
      have hcharC : CharP (CFlat (p := p)) p :=
        charP_of_injective_algebraMap (IsFractionRing.injective (OFlat (p := p)) (CFlat (p := p))) p
      exact hM_not_dvd ((CharP.cast_eq_zero_iff (CFlat (p := p)) p M_exp).mp h0)
    have hsep_C : (Polynomial.X ^ M_exp - 1 : Polynomial (CFlat (p := p))).Separable :=
      Polynomial.separable_X_pow_sub_C 1 hM_ne_C one_ne_zero
    have hsplits_C : (Polynomial.X ^ M_exp - 1 : Polynomial (CFlat (p := p))).Splits :=
      IsAlgClosed.splits _
    let rootsC : Finset (CFlat (p := p)) :=
      (Polynomial.X ^ M_exp - 1 : Polynomial (CFlat (p := p))).roots.toFinset
    have hcard_C : rootsC.card = M_exp := by
      rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep_C),
        ← hsplits_C.natDegree_eq_card_roots]
      exact Polynomial.natDegree_X_pow_sub_C
    -- Every root `y ∈ rootsC` is integral over `OFlat`, hence lifts to `OFlat` (`OFlat.isAbsIntegrallyClosed`).
    have hlift : ∀ y ∈ rootsC, ∃ x : OFlat (p := p),
        algebraMap (OFlat (p := p)) (CFlat (p := p)) x = y ∧ x ^ M_exp = 1 := by
      intro y hy
      have hy_root : y ^ M_exp = 1 := by
        have hP_ne : (Polynomial.X ^ M_exp - 1 : Polynomial (CFlat (p := p))) ≠ 0 :=
          (Polynomial.monic_X_pow_sub_C 1 hM_ne).ne_zero
        have h := (Polynomial.mem_roots hP_ne).mp (Multiset.mem_toFinset.mp hy)
        simpa [Polynomial.IsRoot.def, sub_eq_zero] using h
      have hint : IsIntegral (OFlat (p := p)) y :=
        ⟨Polynomial.X ^ M_exp - 1, Polynomial.monic_X_pow_sub_C 1 hM_ne, by
          simp [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_one, hy_root]⟩
      obtain ⟨x, hx⟩ := (OFlat.isAbsIntegrallyClosed (p := p)).mem_range_of_isIntegralElem hint
      refine ⟨x, hx, ?_⟩
      apply IsFractionRing.injective (OFlat (p := p)) (CFlat (p := p))
      rw [map_pow, map_one, hx, hy_root]
    -- Map `rootsC → rootsOfUnity M_exp (ResidueField OFlat)` via `y ↦ residue x`.
    let toRoot : rootsC → rootsOfUnity M_exp (IsLocalRing.ResidueField (OFlat (p := p))) := fun y =>
      let x := (hlift y.1 y.2).choose
      have hx_pow : x ^ M_exp = 1 := (hlift y.1 y.2).choose_spec.2
      have hres_pow : (IsLocalRing.residue (OFlat (p := p)) x) ^ M_exp = 1 := by
        rw [← map_pow, hx_pow, map_one]
      have hres_ne : IsLocalRing.residue (OFlat (p := p)) x ≠ 0 := fun h0 => by
        rw [h0, zero_pow hM_ne] at hres_pow; exact zero_ne_one hres_pow
      ⟨Units.mk0 _ hres_ne, by
        rw [mem_rootsOfUnity]; ext; simpa using hres_pow⟩
    have htoRoot_inj : Function.Injective toRoot := by
      intro y₁ y₂ h
      let x₁ := (hlift y₁.1 y₁.2).choose
      let x₂ := (hlift y₂.1 y₂.2).choose
      have hx₁_alg : algebraMap (OFlat (p := p)) (CFlat (p := p)) x₁ = y₁.1 := (hlift y₁.1 y₁.2).choose_spec.1
      have hx₂_alg : algebraMap (OFlat (p := p)) (CFlat (p := p)) x₂ = y₂.1 := (hlift y₂.1 y₂.2).choose_spec.1
      have hx₁_pow : x₁ ^ M_exp = 1 := (hlift y₁.1 y₁.2).choose_spec.2
      have hx₂_pow : x₂ ^ M_exp = 1 := (hlift y₂.1 y₂.2).choose_spec.2
      have hres_eq : IsLocalRing.residue (OFlat (p := p)) x₁ = IsLocalRing.residue (OFlat (p := p)) x₂ :=
        congrArg (fun a : rootsOfUnity M_exp (IsLocalRing.ResidueField (OFlat (p := p))) => (a.1 : IsLocalRing.ResidueField (OFlat (p := p)))) h
      -- `0 = x₁^M - x₂^M = (x₁ - x₂) * ∑ x₁^i x₂^(M-1-i)`, and the sum has nonzero residue `M * res(x₁)^(M-1)`.
      have hmul0 : (x₁ - x₂) * ∑ i ∈ Finset.range M_exp, x₁ ^ i * x₂ ^ (M_exp - 1 - i) = 0 := by
        rw [mul_comm, geom_sum₂_mul, hx₁_pow, hx₂_pow, sub_self]
      have hsum_ne : ∑ i ∈ Finset.range M_exp, x₁ ^ i * x₂ ^ (M_exp - 1 - i) ≠ 0 := by
        intro h0
        have hres0 := congrArg (IsLocalRing.residue (OFlat (p := p))) h0
        rw [map_sum, map_zero] at hres0
        have hterm : ∀ i ∈ Finset.range M_exp,
            IsLocalRing.residue (OFlat (p := p)) (x₁ ^ i * x₂ ^ (M_exp - 1 - i)) =
              (IsLocalRing.residue (OFlat (p := p)) x₁) ^ (M_exp - 1) := fun i hi => by
          have hi_lt : i < M_exp := Finset.mem_range.mp hi
          rw [map_mul, map_pow, map_pow, ← hres_eq, ← pow_add, Nat.add_sub_cancel' (by omega)]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hres0
        have hM_res_ne : (M_exp : IsLocalRing.ResidueField (OFlat (p := p))) ≠ 0 := fun hM0 =>
          hM_not_dvd ((CharP.cast_eq_zero_iff _ p M_exp).mp hM0)
        have hx1_res_ne : IsLocalRing.residue (OFlat (p := p)) x₁ ≠ 0 := fun hx0 => by
          have h1 : (IsLocalRing.residue (OFlat (p := p)) x₁) ^ M_exp = 1 := by
            rw [← map_pow, hx₁_pow, map_one]
          rw [hx0, zero_pow hM_ne] at h1; exact zero_ne_one h1
        exact mul_ne_zero hM_res_ne (pow_ne_zero _ hx1_res_ne) hres0
      have hx_eq : x₁ = x₂ := sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_right hsum_ne)
      exact Subtype.ext (hx₁_alg.symm.trans ((congrArg (algebraMap (OFlat (p := p)) (CFlat (p := p))) hx_eq).trans hx₂_alg))
    let R_res : Finset (IsLocalRing.ResidueField (OFlat (p := p))) :=
      (Polynomial.nthRoots M_exp (1 : IsLocalRing.ResidueField (OFlat (p := p)))).toFinset
    let toRres : rootsOfUnity M_exp (IsLocalRing.ResidueField (OFlat (p := p))) → R_res := fun a =>
      ⟨(a.1 : IsLocalRing.ResidueField (OFlat (p := p))), by
        simp only [R_res, Multiset.mem_toFinset, Polynomial.mem_nthRoots hM_pos]
        have h1 : a.1 ^ M_exp = 1 := (mem_rootsOfUnity M_exp a.1).mp a.2
        simpa using congrArg Units.val h1⟩
    have htoRres_inj : Function.Injective toRres := fun a b h =>
      Subtype.ext (Units.ext (congrArg (fun z : R_res => z.1) h))
    have hfin_roots : Finite (rootsOfUnity M_exp (IsLocalRing.ResidueField (OFlat (p := p)))) :=
      Finite.of_injective toRres htoRres_inj
    let hft_roots : Fintype (rootsOfUnity M_exp (IsLocalRing.ResidueField (OFlat (p := p)))) :=
      Fintype.ofFinite _
    have hcard_ge : M_exp ≤ Fintype.card (rootsOfUnity M_exp (IsLocalRing.ResidueField (OFlat (p := p)))) := by
      calc M_exp = rootsC.card := hcard_C.symm
        _ = Fintype.card rootsC := (Fintype.card_coe rootsC).symm
        _ ≤ Fintype.card (rootsOfUnity M_exp (IsLocalRing.ResidueField (OFlat (p := p)))) :=
            Fintype.card_le_of_injective toRoot htoRoot_inj
    have hcard_le : Fintype.card (rootsOfUnity M_exp (IsLocalRing.ResidueField (OFlat (p := p)))) ≤ M_exp := by
      calc Fintype.card (rootsOfUnity M_exp (IsLocalRing.ResidueField (OFlat (p := p))))
          ≤ Fintype.card R_res := Fintype.card_le_of_injective toRres htoRres_inj
        _ = R_res.card := Fintype.card_coe R_res
        _ ≤ M_exp := (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots M_exp 1)
    have hcard_eq : Fintype.card (rootsOfUnity M_exp (IsLocalRing.ResidueField (OFlat (p := p)))) = M_exp :=
      le_antisymm hcard_le hcard_ge
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := rootsOfUnity M_exp (IsLocalRing.ResidueField (OFlat (p := p))))
    have hord_g : orderOf g = M_exp := by
      calc orderOf g = Nat.card (rootsOfUnity M_exp (IsLocalRing.ResidueField (OFlat (p := p)))) :=
            orderOf_eq_card_of_forall_mem_zpowers hg
        _ = Fintype.card (rootsOfUnity M_exp (IsLocalRing.ResidueField (OFlat (p := p)))) :=
            Nat.card_eq_fintype_card
        _ = M_exp := hcard_eq
    refine ⟨(g.1 : IsLocalRing.ResidueField (OFlat (p := p))), ?_⟩
    rw [IsPrimitiveRoot.iff_orderOf]
    have hinj : Function.Injective (fun a : rootsOfUnity M_exp (IsLocalRing.ResidueField (OFlat (p := p))) =>
        (a.1 : IsLocalRing.ResidueField (OFlat (p := p)))) :=
      Units.val_injective.comp Subtype.val_injective
    have hhom : (MonoidHom.comp (Units.coeHom (IsLocalRing.ResidueField (OFlat (p := p))))
        (rootsOfUnity M_exp (IsLocalRing.ResidueField (OFlat (p := p)))).subtype) g =
        (g.1 : IsLocalRing.ResidueField (OFlat (p := p))) := rfl
    rw [← hhom, orderOf_injective _ hinj g, hord_g]
  obtain ⟨z₀, hz₀⟩ := hz₀_ex
  have hz₀_pow_in_Kd : z₀ ^ N ⟨0, hd⟩ ∈ K_d := by
    change (z₀ ^ N ⟨0, hd⟩) ^ (p ^ d) = z₀ ^ N ⟨0, hd⟩
    have h1 : 1 ≤ p ^ d := Nat.one_le_pow d p hp.out.pos
    calc (z₀ ^ N ⟨0, hd⟩) ^ (p ^ d)
        = (z₀ ^ (p ^ d)) ^ N ⟨0, hd⟩ := by rw [← pow_mul, mul_comm, pow_mul]
      _ = (z₀ ^ (M_exp + 1)) ^ N ⟨0, hd⟩ := by rw [Nat.sub_add_cancel h1]
      _ = (z₀ ^ M_exp * z₀) ^ N ⟨0, hd⟩ := by rw [pow_succ]
      _ = z₀ ^ N ⟨0, hd⟩ := by rw [hz₀.pow_eq_one, one_mul]
  let y₀ : E_ring := ⟨⟨z₀ ^ N ⟨0, hd⟩, hz₀_pow_in_Kd⟩,
    AddSubgroup.subset_closure ⟨z₀, hz₀.pow_eq_one, rfl⟩⟩
  have hy₀_eq : (z₀ ^ N ⟨0, hd⟩) ^ (p ^ (e : ℕ)) = z₀ ^ N ⟨0, hd⟩ := by
    have h := congrArg (fun a : E_ring => a.1.1) (hE_fermat y₀)
    simpa [y₀] using h
  have hz₀_ne : z₀ ≠ 0 := hz₀.ne_zero (by
    have h1 : 2 ≤ p ^ d := le_trans hp.out.two_le (by simpa using Nat.pow_le_pow_right hp.out.pos hd)
    omega)
  have hz₀_mul_one : z₀ ^ (N ⟨0, hd⟩ * (p ^ (e : ℕ) - 1)) = 1 := by
    apply mul_left_cancel₀ (pow_ne_zero (N ⟨0, hd⟩) hz₀_ne)
    rw [← pow_add, mul_one]
    have h1 : 1 ≤ p ^ (e : ℕ) := Nat.one_le_pow (e : ℕ) p hp.out.pos
    have hexp : N ⟨0, hd⟩ + N ⟨0, hd⟩ * (p ^ (e : ℕ) - 1) = N ⟨0, hd⟩ * p ^ (e : ℕ) := by
      calc N ⟨0, hd⟩ + N ⟨0, hd⟩ * (p ^ (e : ℕ) - 1)
          = N ⟨0, hd⟩ * (1 + (p ^ (e : ℕ) - 1)) := by ring
        _ = N ⟨0, hd⟩ * p ^ (e : ℕ) := by rw [add_comm, Nat.sub_add_cancel h1]
    rw [hexp, pow_mul]
    exact hy₀_eq
  have hdvd_M : M_exp ∣ N ⟨0, hd⟩ * (p ^ (e : ℕ) - 1) := hz₀.dvd_of_pow_eq_one _ hz₀_mul_one
  have he_eq_d : (e : ℕ) = d := hprim.eq_of_dvd_mul_pow_sub_one (p := p) hd hr e.pos he_le hdvd_M
  -- Therefore `Fintype.card E_ring = p ^ d = Fintype.card K_d`, so `E_ring = ⊤` in `K_d`.
  have hE_card_eq : Fintype.card E_ring = p ^ d := by rw [he_card, he_eq_d]
  have hE_top : ∀ y : K_d, y ∈ E_add := by
    have hsurj : Function.Surjective (Subtype.val : E_ring → K_d) :=
      (Fintype.bijective_iff_injective_and_card (Subtype.val : E_ring → K_d)).mpr
        ⟨Subtype.val_injective, le_antisymm
          (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)
          (by rw [hE_card_eq]; exact hKd_card_le)⟩ |>.2
    intro y
    obtain ⟨⟨y', hy'⟩, rfl⟩ := hsurj y
    exact hy'
  -- Now show `∀ y ∈ E_add, ∃ t ∈ W, Ψ t = y.1 * v₀`.
  have hE_in_W : ∀ y : K_d, y ∈ E_add → ∃ t ∈ W, Ψ t = y.1 * v₀ := by
    intro y hy
    refine AddSubgroup.closure_induction (p := fun x _ => ∃ t ∈ W, Ψ t = x.1 * v₀)
      ?_ ?_ ?_ ?_ hy
    · rintro x ⟨z, hz, hx⟩
      obtain ⟨g, hg_mem, r_g, hrg_smul, hrg_res⟩ := exists_inertia_fundamentalChar_eq (p := p) hd hπ z hz
      obtain ⟨γ, hγ⟩ := hInertia g hg_mem
      refine ⟨TcrisHom.galAction M P γ t₀, hW_gal γ t₀ ht₀_mem, ?_⟩
      change α⁻¹ * Φ (TcrisHom.galAction M P γ t₀) = x.1 * (α⁻¹ * Φ t₀)
      rw [hΦ_inertia γ (hγ ▸ hg_mem) r_g (hγ ▸ hrg_smul) t₀, hrg_res, hx]
      ring
    · exact ⟨0, W.zero_mem, by simp⟩
    · rintro a b _ _ ⟨t₁, ht₁, h1⟩ ⟨t₂, ht₂, h2⟩
      exact ⟨t₁ + t₂, W.add_mem ht₁ ht₂, by rw [map_add, h1, h2]; change _ = (a.1 + b.1) * v₀; ring⟩
    · rintro a _ ⟨t₁, ht₁, h1⟩
      exact ⟨-t₁, W.neg_mem ht₁, by rw [map_neg, h1]; change _ = (-a.1) * v₀; ring⟩
  -- Finally, for any `t : TcrisHom M P`, `Ψ t * v₀⁻¹ ∈ K_d = E_add`, so `Ψ t = Ψ t'` for some `t' ∈ W`,
  -- hence `t = t' ∈ W` by injectivity of `Ψ`.
  rw [eq_top_iff]
  intro t _
  have hv₀_Kd : v₀ ∈ K_d := hΨ_pow t₀
  have ht_Kd : Ψ t ∈ K_d := hΨ_pow t
  let y : K_d := ⟨Ψ t * v₀⁻¹, K_d.mul_mem ht_Kd (K_d.inv_mem hv₀_Kd)⟩
  obtain ⟨t', ht'_mem, ht'_eq⟩ := hE_in_W y (hE_top y)
  have hΨ_eq : Ψ t' = Ψ t := by
    rw [ht'_eq]
    change Ψ t * v₀⁻¹ * v₀ = Ψ t
    rw [mul_assoc, inv_mul_cancel₀ hv₀_ne, mul_one]
  rwa [← hΨ_inj hΨ_eq]

end PrimitiveCyclicIrreducibility

/-! ============================================================================================
## Section 5: Pure-Weight Non-Square Rank-2 Irreducibility (Galois-Irreducible, Inertia-Split)
============================================================================================ -/

section PureWeightNonSquareRankTwo

variable {p : ℕ} [hp : ThePrime p]

/-- Action of a Frobenius element `frobG ∈ Gp p` (`IsFrob (intQpBar p) p frobG`) on
`ResidueField (OFlat (p := p))`: `residue (frobG • d) = (residue d) ^ p`. -/
private lemma residue_smul_of_isFrob_p {frobG : Gp p} (hfrobG : IsFrob (intQpBar p) p frobG)
    (d : OFlat (p := p)) :
    IsLocalRing.residue (OFlat (p := p)) (frobG • d) =
      (IsLocalRing.residue (OFlat (p := p)) d) ^ p := by
  have : Fact p.Prime := ⟨hp.out⟩
  rw [← map_pow, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
    IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hunit
  have hnorm1 : ‖(((frobG • d - d ^ p).untilt : OC (p := p)) : ℂ_[p])‖ = 1 := by
    have h1 : IsUnit (frobG • d - d ^ p).untilt := hunit.map (PreTilt.untilt (p := p))
    obtain ⟨v, hv⟩ := h1.exists_right_inv
    have hle1 : ‖(((frobG • d - d ^ p).untilt : OC (p := p)) : ℂ_[p])‖ ≤ 1 :=
      mem_valRingCp.mp (frobG • d - d ^ p).untilt.2
    have hle2 : ‖((v : OC (p := p)) : ℂ_[p])‖ ≤ 1 := mem_valRingCp.mp v.2
    have hmul : ‖(((frobG • d - d ^ p).untilt : OC (p := p)) : ℂ_[p])‖ * ‖((v : OC (p := p)) : ℂ_[p])‖ = 1 := by
      rw [← norm_mul]
      have hcast : (((frobG • d - d ^ p).untilt : OC (p := p)) : ℂ_[p]) * ((v : OC (p := p)) : ℂ_[p]) = 1 := by
        simpa using congrArg Subtype.val hv
      rw [hcast, norm_one]
    nlinarith [norm_nonneg (((frobG • d - d ^ p).untilt : OC (p := p)) : ℂ_[p]),
               norm_nonneg ((v : OC (p := p)) : ℂ_[p])]
  obtain ⟨x, hx_dist⟩ : ∃ x : PadicAlgCl p, ‖((d.untilt : OC (p := p)) : ℂ_[p]) - (x : ℂ_[p])‖ < 1 := by
    simpa [dist_eq_norm] using UniformSpace.Completion.denseRange_coe.exists_dist_lt
      ((d.untilt : OC (p := p)) : ℂ_[p]) zero_lt_one
  have hd_le : ‖((d.untilt : OC (p := p)) : ℂ_[p])‖ ≤ 1 := mem_valRingCp.mp d.untilt.2
  have hx_le : ‖(x : ℂ_[p])‖ ≤ 1 := by
    have h1 : (x : ℂ_[p]) = ((d.untilt : OC (p := p)) : ℂ_[p]) - (((d.untilt : OC (p := p)) : ℂ_[p]) - (x : ℂ_[p])) := by abel
    rw [h1, sub_eq_add_neg]
    exact le_trans (IsUltrametricDist.norm_add_le_max _ _) (by rw [norm_neg]; exact max_le hd_le hx_dist.le)
  have hx_mem : intQpBar p x ≤ 1 := by
    have h1 : intQpBar p x ≤ intQpBar p 1 :=
      (Selmer.valuation_intQpBar_le_iff x 1).mpr (by simpa using hx_le)
    simpa using h1
  have hφx_lt : ‖(frobG x : ℂ_[p]) - (x : ℂ_[p]) ^ p‖ < 1 := by
    have hval := hfrobG.2 x hx_mem
    have hlt : ‖(frobG x - x ^ p : PadicAlgCl p)‖ < 1 :=
      Selmer.valuation_intQpBar_lt_one_iff.mp hval
    have hcast : (frobG x : ℂ_[p]) - (x : ℂ_[p]) ^ p = ((frobG x - x ^ p : PadicAlgCl p) : ℂ_[p]) := by
      change algebraMap (PadicAlgCl p) ℂ_[p] (frobG x) - (algebraMap (PadicAlgCl p) ℂ_[p] x) ^ p =
        algebraMap (PadicAlgCl p) ℂ_[p] (frobG x - x ^ p)
      rw [map_sub, map_pow]
    rw [hcast, UniformSpace.Completion.norm_coe]
    exact hlt
  have hpow_lt : ‖(x : ℂ_[p]) ^ p - ((d.untilt : OC (p := p)) : ℂ_[p]) ^ p‖ < 1 := by
    have hfac : (x : ℂ_[p]) ^ p - ((d.untilt : OC (p := p)) : ℂ_[p]) ^ p =
        ((x : ℂ_[p]) - ((d.untilt : OC (p := p)) : ℂ_[p])) *
          ∑ i ∈ Finset.range p, (x : ℂ_[p]) ^ i * ((d.untilt : OC (p := p)) : ℂ_[p]) ^ (p - 1 - i) := by
      rw [mul_comm, geom_sum₂_mul]
    rw [hfac, norm_mul]
    have hsum_le : ‖∑ i ∈ Finset.range p, (x : ℂ_[p]) ^ i * ((d.untilt : OC (p := p)) : ℂ_[p]) ^ (p - 1 - i)‖ ≤ 1 := by
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
      rw [norm_mul, norm_pow, norm_pow]
      have h1 := pow_le_one₀ (norm_nonneg (x : ℂ_[p])) hx_le (n := i)
      have h2 := pow_le_one₀ (norm_nonneg ((d.untilt : OC (p := p)) : ℂ_[p])) hd_le (n := p - 1 - i)
      nlinarith [pow_nonneg (norm_nonneg (x : ℂ_[p])) i,
                 pow_nonneg (norm_nonneg ((d.untilt : OC (p := p)) : ℂ_[p])) (p - 1 - i)]
    have hxd : ‖(x : ℂ_[p]) - ((d.untilt : OC (p := p)) : ℂ_[p])‖ < 1 := by rwa [norm_sub_rev]
    calc ‖(x : ℂ_[p]) - ((d.untilt : OC (p := p)) : ℂ_[p])‖ *
          ‖∑ i ∈ Finset.range p, (x : ℂ_[p]) ^ i * ((d.untilt : OC (p := p)) : ℂ_[p]) ^ (p - 1 - i)‖
        ≤ ‖(x : ℂ_[p]) - ((d.untilt : OC (p := p)) : ℂ_[p])‖ * 1 :=
          mul_le_mul_of_nonneg_left hsum_le (norm_nonneg _)
      _ < 1 := by linarith
  have hfd_fx : ‖(((frobG • d).untilt : OC (p := p)) : ℂ_[p]) - (frobG x : ℂ_[p])‖ < 1 := by
    have h1 : (((frobG • d).untilt : OC (p := p)) : ℂ_[p]) = frobG • ((d.untilt : OC (p := p)) : ℂ_[p]) := by
      have hfg : ((1, frobG) : FrobGal (p := p)) • d = frobG • d := rfl
      have hval := untilt_frobGal_smul ((1, frobG) : FrobGal (p := p)) d
      rw [hfg] at hval
      simp [hval]
    have h2 : (((frobG • d).untilt : OC (p := p)) : ℂ_[p]) - (frobG x : ℂ_[p]) =
        frobG • (((d.untilt : OC (p := p)) : ℂ_[p]) - (x : ℂ_[p])) := by
      rw [h1, smul_sub, smul_coe_Cp]
    rw [h2, norm_smul_Cp]
    exact hx_dist
  have hdiff_lt : ‖(((frobG • d).untilt : OC (p := p)) : ℂ_[p]) -
      (((d ^ p).untilt : OC (p := p)) : ℂ_[p])‖ < 1 := by
    have hdp : (((d ^ p).untilt : OC (p := p)) : ℂ_[p]) = ((d.untilt : OC (p := p)) : ℂ_[p]) ^ p := by
      have h1 : (d ^ p).untilt = d.untilt ^ p := map_pow (PreTilt.untilt (p := p)) d p
      simp [h1]
    rw [hdp]
    have hsplit : (((frobG • d).untilt : OC (p := p)) : ℂ_[p]) - ((d.untilt : OC (p := p)) : ℂ_[p]) ^ p =
        ((((frobG • d).untilt : OC (p := p)) : ℂ_[p]) - (frobG x : ℂ_[p])) +
        (((frobG x : ℂ_[p]) - (x : ℂ_[p]) ^ p) +
         ((x : ℂ_[p]) ^ p - ((d.untilt : OC (p := p)) : ℂ_[p]) ^ p)) := by abel
    rw [hsplit]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
      (max_lt hfd_fx (lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hφx_lt hpow_lt)))
  -- Compare `(frobG • d - d^p).untilt` with `(frobG • d).untilt - (d^p).untilt` modulo `p`.
  have hmodp : (p : OC (p := p)) ∣
      (frobG • d - d ^ p).untilt - ((frobG • d).untilt - (d ^ p).untilt) := by
    set diff : Ainf (p := p) :=
      WittVector.teichmuller p (frobG • d - d ^ p) -
        (WittVector.teichmuller p (frobG • d) - WittVector.teichmuller p (d ^ p))
    have hcc0 : diff.coeff 0 = 0 := by
      change WittVector.constantCoeff diff = 0
      simp only [diff, map_sub, WittVector.constantCoeff_apply,
        WittVector.teichmuller_coeff_zero, sub_self]
    have hdvd_p : (p : Ainf (p := p)) ∣ diff := by
      let w' : Ainf (p := p) := WittVector.mk p (fun m => diff.coeff (m + 1))
      have hwV : WittVector.verschiebung w' = diff := by
        ext m
        cases m with
        | zero => rw [WittVector.verschiebung_coeff_zero]; exact hcc0.symm
        | succ m => rw [WittVector.verschiebung_coeff_succ, WittVector.coeff_mk]
      have hperf_OFlat : Function.Surjective (frobenius (OFlat (p := p)) p) :=
        (PerfectRing.bijective_frobenius (R := OFlat (p := p)) (p := p)).2
      obtain ⟨qA, hqA⟩ := WittVector.frobenius_surjective_of_perfect p hperf_OFlat w'
      exact ⟨qA, by rw [← hwV, ← hqA, WittVector.verschiebung_frobenius, mul_comm]⟩
    simpa [diff, map_sub, map_natCast, theta_teichmuller] using map_dvd (theta (p := p)) hdvd_p
  rcases hmodp with ⟨qOC, hqOC⟩
  have hpq_lt : ‖((p : OC (p := p)) : ℂ_[p]) * ((qOC : OC (p := p)) : ℂ_[p])‖ < 1 := by
    rw [norm_mul]
    have hp_norm : ‖((p : OC (p := p)) : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
      change ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹
      have h1 : (p : ℂ_[p]) = (((algebraMap ℚ_[p] (PadicAlgCl p) (p : ℚ_[p])) : PadicAlgCl p) : ℂ_[p]) := by simp
      rw [h1, UniformSpace.Completion.norm_coe, PadicAlgCl.norm_extends, Padic.norm_p]
    have hq_le : ‖((qOC : OC (p := p)) : ℂ_[p])‖ ≤ 1 := mem_valRingCp.mp qOC.2
    have hp_gt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
    have hinv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp_gt
    have hinv_pos : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr (by linarith)
    rw [hp_norm]; nlinarith [norm_nonneg ((qOC : OC (p := p)) : ℂ_[p])]
  have hsub_eq : (((frobG • d - d ^ p).untilt : OC (p := p)) : ℂ_[p]) =
      ((((frobG • d).untilt : OC (p := p)) : ℂ_[p]) - (((d ^ p).untilt : OC (p := p)) : ℂ_[p])) +
        ((p : OC (p := p)) : ℂ_[p]) * ((qOC : OC (p := p)) : ℂ_[p]) := by
    have hc := congrArg Subtype.val hqOC
    change (((frobG • d - d ^ p).untilt : OC (p := p)) : ℂ_[p]) -
        ((((frobG • d).untilt : OC (p := p)) : ℂ_[p]) - (((d ^ p).untilt : OC (p := p)) : ℂ_[p])) =
      ((p : OC (p := p)) : ℂ_[p]) * ((qOC : OC (p := p)) : ℂ_[p]) at hc
    linear_combination hc
  have hlt1 : ‖(((frobG • d - d ^ p).untilt : OC (p := p)) : ℂ_[p])‖ < 1 := by
    rw [hsub_eq]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hdiff_lt hpq_lt)
  linarith

/-- Helper: `AcrisMod.divFrob 1 r₀` commutes with multiplication by `[w]` as `[w^p] * divFrob`. -/
private lemma acrisMod_divFrob_teich_mul {r₀ : ℕ} (hr₀ : r₀ < p - 1)
    (w : OFlat (p := p)) (x : AcrisMod (p := p) 1) (hx : x ∈ AcrisMod.fil (p := p) 1 r₀) :
    AcrisMod.divFrob (p := p) 1 r₀ (Nat.le_of_lt hr₀)
      ⟨AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p w)) * x, Ideal.mul_mem_left _ _ hx⟩ =
    AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p (w ^ p))) *
      AcrisMod.divFrob (p := p) 1 r₀ (Nat.le_of_lt hr₀) ⟨x, hx⟩ := by
  have : Fact p.Prime := ⟨hp.out⟩
  obtain ⟨a, ha, rfl⟩ :=
    (Ideal.mem_map_iff_of_surjective (AcrisMod.mk (p := p) 1).toRingHom
      Ideal.Quotient.mk_surjective).mp hx
  let tw := Acris.ofAinf (WittVector.teichmuller p w)
  have hsub : (⟨AcrisMod.mk 1 tw * (AcrisMod.mk 1).toRingHom a, Ideal.mul_mem_left _ _ hx⟩ :
        Submodule.restrictScalars ℤ_[p] (AcrisMod.fil (p := p) 1 r₀)) =
      ⟨AcrisMod.mk 1 (a * tw), Ideal.mem_map_of_mem _ (Ideal.mul_mem_right _ _ ha)⟩ :=
    Subtype.ext (by change AcrisMod.mk 1 tw * AcrisMod.mk 1 a = AcrisMod.mk 1 (a * tw); rw [← map_mul, mul_comm])
  have h1 := congrArg (AcrisMod.divFrob (p := p) 1 r₀ (Nat.le_of_lt hr₀)) hsub
  have hsub2 : (⟨(AcrisMod.mk 1).toRingHom a, hx⟩ :
        Submodule.restrictScalars ℤ_[p] (AcrisMod.fil (p := p) 1 r₀)) =
      ⟨AcrisMod.mk 1 a, Ideal.mem_map_of_mem _ ha⟩ := Subtype.ext rfl
  have h2 := congrArg (AcrisMod.divFrob (p := p) 1 r₀ (Nat.le_of_lt hr₀)) hsub2
  rw [h1, h2, AcrisMod.divFrob_mk 1 r₀ (Nat.le_of_lt hr₀) ⟨a * tw, Ideal.mul_mem_right _ _ ha⟩,
    AcrisMod.divFrob_mk 1 r₀ (Nat.le_of_lt hr₀) ⟨a, ha⟩,
    Acris.divFrob_mul_right r₀ (Nat.le_of_lt hr₀) ⟨a, ha⟩ tw]
  have hftw : Acris.frob tw = Acris.ofAinf (WittVector.teichmuller p (w ^ p)) := by
    change Acris.frob (Acris.ofAinf (WittVector.teichmuller p w)) = _
    rw [Acris.frob, Acris.act_ofAinf]
    change Acris.ofAinf (frobEnd (WittVector.teichmuller p w)) = _
    rw [frobEnd_teichmuller, ← map_pow]
  rw [hftw, map_mul, mul_comm]

/-- In `AcrisMod 1`, `AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p ·))` is additive. -/
private lemma acrisMod_teich_add (a b : OFlat (p := p)) :
    AcrisMod.mk (p := p) 1 (Acris.ofAinf (WittVector.teichmuller p (a + b))) =
      AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p a)) +
        AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p b)) := by
  have : Fact p.Prime := ⟨hp.out⟩
  set diff := WittVector.teichmuller p (a + b) - (WittVector.teichmuller p a + WittVector.teichmuller p b)
  have hcc0 : diff.coeff 0 = 0 := by
    change WittVector.constantCoeff diff = 0
    simp only [diff, map_sub, map_add, WittVector.constantCoeff_apply,
      WittVector.teichmuller_coeff_zero, sub_self]
  let w' : Ainf (p := p) := WittVector.mk p (fun m => diff.coeff (m + 1))
  have hwV : WittVector.verschiebung w' = diff := by
    ext m
    cases m with
    | zero => rw [WittVector.verschiebung_coeff_zero]; exact hcc0.symm
    | succ m => rw [WittVector.verschiebung_coeff_succ, WittVector.coeff_mk]
  have hperf_OFlat : Function.Surjective (frobenius (OFlat (p := p)) p) :=
    (PerfectRing.bijective_frobenius (R := OFlat (p := p)) (p := p)).2
  obtain ⟨qA, hqA⟩ := WittVector.frobenius_surjective_of_perfect p hperf_OFlat w'
  have hdiff_eq :
      WittVector.teichmuller p (a + b) - (WittVector.teichmuller p a + WittVector.teichmuller p b) =
        (p : Ainf (p := p)) * qA := by
    change diff = _
    rw [← hwV, ← hqA, WittVector.verschiebung_frobenius, mul_comm]
  apply sub_eq_zero.mp
  rw [← map_add, ← map_add, ← map_sub, ← map_sub, hdiff_eq, map_mul, map_natCast]
  exact (Ideal.Quotient.eq_zero_iff_mem).mpr (by rw [pow_one, Ideal.mem_span_singleton]; exact ⟨_, rfl⟩)

set_option maxHeartbeats 3200000 in
/-- **Pure-Weight Non-Square Rank-2 Irreducibility (Galois-Irreducible, Inertia-Split):**
For `2 < p`, `k = ZMod p`, `d = 2`, pure weight `r = ![r₀, r₀]` (`r₀ < p - 1`), and `u : (ZMod p)ˣ`
a non-square (`¬ IsSquare u.val`), whenever `Set.range ψ` contains a Frobenius element
`IsFrob (intQpBar p) p (ψ γ_frob)`, every `Γ`-invariant additive subgroup `W` of
`TcrisHom (FLModule.cyclicSimpleWittModOne (ZMod p) hperf 2 _ (fun _ => r₀) _ u) P`
satisfies `W = ⊥ ∨ W = ⊤`.

Note that `r = ![r₀, r₀]` is not primitive (it splits as two copies of `ω₁^{r₀}` on inertia `I_p`),
yet `T_cris^*` is irreducible over `𝔽_p` as a `Γ`-representation because Frobenius acts
irreducibly on the `2`-dimensional `𝔽_p`-space `{x ∈ 𝔽̄_p | x^(p^2) = u * x}` when `u` is a non-square. -/
theorem TcrisHom.irred_cyclicSimpleWittModOne_rankTwo_of_nonSquare.{w}
    (hp2 : 2 < p)
    (hperf : Function.Surjective (frobenius (ZMod p) p))
    (ι : ZMod p →+* OFlat (p := p))
    {Γ : Type w} [Group Γ] (ψ : Γ →* Gp p) (hfix : ∀ (g : Γ) (x : ZMod p), ψ g • ι x = ι x)
    (hFrob : ∃ γ : Γ, IsFrob (intQpBar p) p (ψ γ))
    (r₀ : ℕ) (hr₀ : r₀ < p - 1)
    (u : (ZMod p)ˣ) (hnsq : ¬ IsSquare u.val)
    (W : AddSubgroup (TcrisHom (FLModule.cyclicSimpleWittModOne (p := p) (ZMod p) hperf 2 (by omega)
      (fun _ => r₀) (fun _ => hr₀) u) (AcrisModUnramTarget (p := p) ι 1 ψ hfix)))
    (hW_gal : ∀ (g : Γ) (t), t ∈ W →
      TcrisHom.galAction _ (AcrisModUnramTarget (p := p) ι 1 ψ hfix) g t ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  classical
  have : Fact p.Prime := ⟨hp.out⟩
  have : IsAbsIntegrallyClosed (OFlat (p := p)) := OFlat.isAbsIntegrallyClosed
  let eW := WittMod.equivModOne p hperf
  let M := FLModule.cyclicSimpleWittModOne (p := p) (ZMod p) hperf 2 (by omega)
    (fun _ => r₀) (fun _ => hr₀) u
  let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
  let eBasis : Fin 2 → M.Carrier := fun j => Pi.single j (1 : ZMod p)
  let eval0 : TcrisHom M P → AcrisMod (p := p) 1 := fun t => t.toLinearMap (eBasis 0)
  let eval1 : TcrisHom M P → AcrisMod (p := p) 1 := fun t => t.toLinearMap (eBasis 1)
  by_cases hWbot : W = ⊥
  · exact Or.inl hWbot
  right
  -- Pick `α : OFlatˣ` with `α ^ (p ^ 2 - 1) = ι u` and `ζ : OFlatˣ` with `ζ ^ (p - 1) = -1`.
  have hex_root_unit : ∀ (m : ℕ) (hm : 0 < m) (v : (OFlat (p := p))ˣ),
      ∃ a : (OFlat (p := p))ˣ, a.val ^ m = v.val := by
    intro m hm v
    let Q : Polynomial (OFlat (p := p)) := Polynomial.X ^ m - Polynomial.C v.val
    have hdeg_lt : (Polynomial.C v.val).degree < (Polynomial.X ^ m : Polynomial (OFlat (p := p))).degree :=
      lt_of_le_of_lt Polynomial.degree_C_le
        (by rw [Polynomial.degree_X_pow]; exact WithBot.coe_lt_coe.mpr hm)
    have hQm : Q.Monic := (Polynomial.monic_X_pow m).sub_of_left hdeg_lt
    have hQdeg : 0 < Q.natDegree := by
      have hnd : Q.natDegree = m := by
        refine Polynomial.natDegree_eq_of_degree_eq_some ?_
        rw [Polynomial.degree_sub_eq_left_of_degree_lt hdeg_lt, Polynomial.degree_X_pow]
      rw [hnd]; exact hm
    obtain ⟨a, ha⟩ := IsAbsIntegrallyClosed.exists_root Q hQm hQdeg
    have hapow : a ^ m = v.val := sub_eq_zero.mp (by simpa [Q, Polynomial.IsRoot.def] using ha)
    have ha_unit : IsUnit a := isUnit_iff_exists_inv.mpr ⟨a ^ (m - 1) * v⁻¹.val, by
      calc a * (a ^ (m - 1) * v⁻¹.val)
          = a ^ ((m - 1) + 1) * v⁻¹.val := by rw [pow_succ]; ring
        _ = a ^ m * v⁻¹.val := by rw [Nat.sub_add_cancel hm]
        _ = 1 := by rw [hapow, v.mul_inv]⟩
    obtain ⟨aU, rfl⟩ := ha_unit
    exact ⟨aU, hapow⟩
  have hp2_sub : 0 < p ^ 2 - 1 := by
    have h4 : 4 ≤ p ^ 2 := by nlinarith
    omega
  have hp1_sub : 0 < p - 1 := by omega
  obtain ⟨α, hα_pow⟩ := hex_root_unit (p ^ 2 - 1) hp2_sub (u.map ι.toMonoidHom)
  obtain ⟨ζ, hζ_pow⟩ := hex_root_unit (p - 1) hp1_sub (-1 : (OFlat (p := p))ˣ)
  have hα_p2 : α.val ^ (p ^ 2) = ι u.val * α.val := by
    have h1 : 1 ≤ p ^ 2 := by nlinarith
    calc α.val ^ (p ^ 2) = α.val ^ ((p ^ 2 - 1) + 1) := by rw [Nat.sub_add_cancel h1]
      _ = α.val ^ (p ^ 2 - 1) * α.val := pow_succ _ _
      _ = ι u.val * α.val := by rw [hα_pow]; rfl
  have hζ_p : ζ.val ^ p = -ζ.val := by
    calc ζ.val ^ p = ζ.val ^ ((p - 1) + 1) := by rw [Nat.sub_add_cancel hp.out.pos]
      _ = ζ.val ^ (p - 1) * ζ.val := pow_succ _ _
      _ = (-1 : OFlat (p := p)) * ζ.val := by rw [hζ_pow]; rfl
      _ = -ζ.val := by ring
  -- Helper: `hofWitt_symm` for `ZMod p`.
  have hofWitt_symm : ∀ c : ZMod p,
      AcrisMod.ofWittMod (p := p) ι 1 (eW.symm c) =
        AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p (ι c))) := fun c => by
    have heq : eW.symm c = WittMod.mk p (ZMod p) 1 (WittVector.teichmuller p c) := by
      apply eW.injective
      rw [eW.apply_symm_apply, WittMod.equivModOne_mk, WittVector.teichmuller_coeff_zero]
    rw [heq, AcrisMod.ofWittMod_mk]
    congr 1
    exact congrArg Acris.ofAinf (WittVector.map_teichmuller p ι c)
  -- For every `t : TcrisHom M P`, extract `(c₁, c₂) : ℤ_[p] × ℤ_[p]` such that:
  -- `[α⁻¹] * t(e_0) + [α⁻¹^p] * t(e_1) = c₁ • tPrim^r₀`
  -- `[ζ * α⁻¹] * t(e_0) - [ζ * α⁻¹^p] * t(e_1) = c₂ • tPrim^r₀`.
  have hpair_of_t : ∀ t : TcrisHom M P,
      ∃ (c₁ c₂ : ℤ_[p]),
        AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p α⁻¹.val)) * eval0 t +
          AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p (α⁻¹.val ^ p))) * eval1 t =
            c₁ • AcrisMod.mk 1 (Acris.tPrim (p := p) ^ r₀) ∧
        AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p ζ.val)) *
          (AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p α⁻¹.val)) * eval0 t -
           AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p (α⁻¹.val ^ p))) * eval1 t) =
            c₂ • AcrisMod.mk 1 (Acris.tPrim (p := p) ^ r₀) := by
    intro t
    have he0_fil : eBasis 0 ∈ M.fil r₀ := fun m hm => Pi.single_eq_of_ne (fun h => by subst h; exact lt_irrefl r₀ hm) 1
    have he1_fil : eBasis 1 ∈ M.fil r₀ := fun m hm => Pi.single_eq_of_ne (fun h => by subst h; exact lt_irrefl r₀ hm) 1
    let x0 : AcrisMod (p := p) 1 := t.toLinearMap (eBasis 0)
    let x1 : AcrisMod (p := p) 1 := t.toLinearMap (eBasis 1)
    have hx0_fil : x0 ∈ AcrisMod.fil (p := p) 1 r₀ :=
      t.map_fil r₀ (Nat.le_of_lt hr₀) ⟨eBasis 0, he0_fil, rfl⟩
    have hx1_fil : x1 ∈ AcrisMod.fil (p := p) 1 r₀ :=
      t.map_fil r₀ (Nat.le_of_lt hr₀) ⟨eBasis 1, he1_fil, rfl⟩
    have hdiv0 : AcrisMod.divFrob (p := p) 1 r₀ (Nat.le_of_lt hr₀) ⟨x0, hx0_fil⟩ = x1 := by
      have hcomm := t.comm_divFrob r₀ (Nat.le_of_lt hr₀) ⟨eBasis 0, he0_fil⟩
      have hdivM : M.divFrob r₀ ⟨eBasis 0, he0_fil⟩ = eBasis 1 := by
        have h1 := FLModule.cyclicSimple_divFrob_single (p := p) (ZMod p) 2 (by omega)
          (fun _ => r₀) (fun _ => hr₀) u 0
        have hn0 : finNext (by omega : 0 < 2) (0 : Fin 2) = 1 := Fin.ext (by simp [finNext])
        rw [hn0] at h1
        change (FLModule.cyclicSimple (p := p) (ZMod p) 2 (by omega) (fun _ => r₀) (fun _ => hr₀) u).divFrob r₀
            ⟨Pi.single 0 (1 : ZMod p), he0_fil⟩ = Pi.single 1 (1 : ZMod p)
        rw [h1]; simp
      rw [hdivM] at hcomm
      exact hcomm.symm
    have hdiv1 : AcrisMod.divFrob (p := p) 1 r₀ (Nat.le_of_lt hr₀) ⟨x1, hx1_fil⟩ =
        AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p (ι u.val))) * x0 := by
      have hcomm := t.comm_divFrob r₀ (Nat.le_of_lt hr₀) ⟨eBasis 1, he1_fil⟩
      have hdivM : M.divFrob r₀ ⟨eBasis 1, he1_fil⟩ = eW.symm u.val • eBasis 0 := by
        have h1 := FLModule.cyclicSimple_divFrob_single (p := p) (ZMod p) 2 (by omega)
          (fun _ => r₀) (fun _ => hr₀) u 1
        have hn1 : finNext (by omega : 0 < 2) (1 : Fin 2) = 0 := Fin.ext (by simp [finNext])
        rw [hn1] at h1
        change (FLModule.cyclicSimple (p := p) (ZMod p) 2 (by omega) (fun _ => r₀) (fun _ => hr₀) u).divFrob r₀
            ⟨Pi.single 1 (1 : ZMod p), he1_fil⟩ =
          eW (eW.symm u.val) • Pi.single 0 (1 : ZMod p)
        rw [eW.apply_symm_apply]
        simpa using h1
      rw [hdivM, t.toLinearMap.map_smul] at hcomm
      have hR : (eW.symm u.val • t.toLinearMap (eBasis 0) : AcrisMod (p := p) 1) =
          AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p (ι u.val))) * x0 := by
        change AcrisMod.ofWittMod (p := p) ι 1 (eW.symm u.val) * x0 = _
        rw [hofWitt_symm u.val]
      exact hcomm.symm.trans hR
    let y0 : AcrisMod (p := p) 1 := AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p α⁻¹.val)) * x0
    let y1 : AcrisMod (p := p) 1 := AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p (α⁻¹.val ^ p))) * x1
    have hy0_fil : y0 ∈ AcrisMod.fil (p := p) 1 r₀ := Ideal.mul_mem_left _ _ hx0_fil
    have hy1_fil : y1 ∈ AcrisMod.fil (p := p) 1 r₀ := Ideal.mul_mem_left _ _ hx1_fil
    have hdiv_y0 : AcrisMod.divFrob (p := p) 1 r₀ (Nat.le_of_lt hr₀) ⟨y0, hy0_fil⟩ = y1 := by
      rw [acrisMod_divFrob_teich_mul hr₀ α⁻¹.val x0 hx0_fil, hdiv0]
    have hdiv_y1 : AcrisMod.divFrob (p := p) 1 r₀ (Nat.le_of_lt hr₀) ⟨y1, hy1_fil⟩ = y0 := by
      rw [acrisMod_divFrob_teich_mul hr₀ (α⁻¹.val ^ p) x1 hx1_fil, hdiv1, ← mul_assoc, ← map_mul, ← map_mul,
        ← map_mul (WittVector.teichmuller p), ← pow_mul, ← sq]
      have hα_inv_p2 : α⁻¹.val ^ (p ^ 2) * ι u.val = α⁻¹.val := by
        have h1 : α.val ^ (p ^ 2) * (α⁻¹.val ^ (p ^ 2) * ι u.val) = α.val ^ (p ^ 2) * α⁻¹.val := by
          calc α.val ^ (p ^ 2) * (α⁻¹.val ^ (p ^ 2) * ι u.val)
              = (α.val * α⁻¹.val) ^ (p ^ 2) * ι u.val := by rw [mul_pow]; ring
            _ = ι u.val := by rw [α.mul_inv, one_pow, one_mul]
            _ = (ι u.val * α.val) * α⁻¹.val := by rw [mul_assoc, α.mul_inv, mul_one]
            _ = α.val ^ (p ^ 2) * α⁻¹.val := by rw [hα_p2]
        exact mul_left_cancel₀ (pow_ne_zero (p ^ 2) α.ne_zero) h1
      rw [hα_inv_p2]
    have hsum_fix : AcrisMod.divFrob (p := p) 1 r₀ (Nat.le_of_lt hr₀)
        ⟨y0 + y1, Submodule.add_mem _ hy0_fil hy1_fil⟩ = y0 + y1 := by
      have hsub : (⟨y0 + y1, Submodule.add_mem _ hy0_fil hy1_fil⟩ :
            Submodule.restrictScalars ℤ_[p] (AcrisMod.fil (p := p) 1 r₀)) =
          ⟨y0, hy0_fil⟩ + ⟨y1, hy1_fil⟩ := Subtype.ext rfl
      rw [congrArg (AcrisMod.divFrob (p := p) 1 r₀ (Nat.le_of_lt hr₀)) hsub, map_add,
        hdiv_y0, hdiv_y1, add_comm]
    have hdiff_fix : AcrisMod.divFrob (p := p) 1 r₀ (Nat.le_of_lt hr₀)
        ⟨AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p ζ.val)) * (y0 - y1),
          Ideal.mul_mem_left _ _ (Submodule.sub_mem _ hy0_fil hy1_fil)⟩ =
        AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p ζ.val)) * (y0 - y1) := by
      rw [acrisMod_divFrob_teich_mul hr₀ ζ.val (y0 - y1) (Submodule.sub_mem _ hy0_fil hy1_fil)]
      have hsub : (⟨y0 - y1, Submodule.sub_mem _ hy0_fil hy1_fil⟩ :
            Submodule.restrictScalars ℤ_[p] (AcrisMod.fil (p := p) 1 r₀)) =
          ⟨y0, hy0_fil⟩ - ⟨y1, hy1_fil⟩ := Subtype.ext rfl
      rw [congrArg (AcrisMod.divFrob (p := p) 1 r₀ (Nat.le_of_lt hr₀)) hsub, map_sub,
        hdiv_y0, hdiv_y1, hζ_p]
      have hneg : WittVector.teichmuller p (-ζ.val) = -WittVector.teichmuller p ζ.val := by
        calc WittVector.teichmuller p (-ζ.val)
            = WittVector.teichmuller p ((-1 : OFlat (p := p)) * ζ.val) := by ring_nf
          _ = WittVector.teichmuller p (-1) * WittVector.teichmuller p ζ.val :=
              map_mul (WittVector.teichmuller p) (-1) ζ.val
          _ = (-1 : Ainf (p := p)) * WittVector.teichmuller p ζ.val := by
              congr 1
              have h1 : (WittVector.teichmuller p (-1 : OFlat (p := p))) ^ 2 = 1 := by
                rw [← map_pow, neg_one_sq, map_one]
              have h2 : (WittVector.teichmuller p (-1 : OFlat (p := p)) + 1) *
                  (WittVector.teichmuller p (-1 : OFlat (p := p)) - 1) = 0 := by linear_combination h1
              have hne : WittVector.teichmuller p (-1 : OFlat (p := p)) - 1 ≠ 0 := by
                intro h0
                have hcc := congrArg (WittVector.constantCoeff (p := p)) h0
                rw [map_sub, map_one, map_zero, WittVector.constantCoeff_apply,
                  WittVector.teichmuller_coeff_zero] at hcc
                have h2eq0 : (2 : OFlat (p := p)) = 0 := by linear_combination -hcc
                have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff (OFlat (p := p)) p 2).mp h2eq0
                have := Nat.le_of_dvd (by omega) hdvd; omega
              exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h2).resolve_right hne)
          _ = -WittVector.teichmuller p ζ.val := by ring
      rw [hneg, map_neg, map_neg]; ring
    obtain ⟨c₁, hc₁⟩ := AcrisMod.ker_divFrob_sub_id_tPrim (p := p) 1 hr₀ (y0 + y1)
      (Submodule.add_mem _ hy0_fil hy1_fil) hsum_fix
    obtain ⟨c₂, hc₂⟩ := AcrisMod.ker_divFrob_sub_id_tPrim (p := p) 1 hr₀
      (AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p ζ.val)) * (y0 - y1))
      (Ideal.mul_mem_left _ _ (Submodule.sub_mem _ hy0_fil hy1_fil)) hdiff_fix
    exact ⟨c₁, c₂, hc₁, hc₂⟩
  let toRes : ℤ_[p] →+* IsLocalRing.ResidueField (OFlat (p := p)) :=
    (ZMod.castHom (dvd_refl p) (IsLocalRing.ResidueField (OFlat (p := p)))).comp PadicInt.toZMod
  have htoRes_eq_zero : ∀ c : ℤ_[p], toRes c = 0 ↔ (p : ℤ_[p]) ∣ c := fun c => by
    change ZMod.castHom (dvd_refl p) (IsLocalRing.ResidueField (OFlat (p := p))) (PadicInt.toZMod c) = 0 ↔ _
    rw [map_eq_zero_iff _ (RingHom.injective _)]
    have hker : PadicInt.toZMod c = 0 ↔ c ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
      rw [← RingHom.mem_ker, PadicInt.ker_toZMod]
    rw [hker, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PadicInt.isUnit_iff,
      ← PadicInt.norm_lt_one_iff_dvd]
    exact ⟨fun hne => lt_of_le_of_ne (PadicInt.norm_le_one c) hne, fun hlt => ne_of_lt hlt⟩
  have h2ne_res : (2 : IsLocalRing.ResidueField (OFlat (p := p))) ≠ 0 := fun h2 => by
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff (IsLocalRing.ResidueField (OFlat (p := p))) p 2).mp h2
    have := Nat.le_of_dvd (by omega) hdvd; omega
  let c₁Of : TcrisHom M P → ℤ_[p] := fun t => (hpair_of_t t).choose
  let c₂Of : TcrisHom M P → ℤ_[p] := fun t => (hpair_of_t t).choose_spec.choose
  have hc₁_spec : ∀ t : TcrisHom M P,
      AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p α⁻¹.val)) * eval0 t +
        AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p (α⁻¹.val ^ p))) * eval1 t =
          c₁Of t • AcrisMod.mk 1 (Acris.tPrim (p := p) ^ r₀) :=
    fun t => (hpair_of_t t).choose_spec.choose_spec.1
  have hc₂_spec : ∀ t : TcrisHom M P,
      AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p ζ.val)) *
        (AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p α⁻¹.val)) * eval0 t -
         AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p (α⁻¹.val ^ p))) * eval1 t) =
          c₂Of t • AcrisMod.mk 1 (Acris.tPrim (p := p) ^ r₀) :=
    fun t => (hpair_of_t t).choose_spec.choose_spec.2
  have hsmul_uniq : ∀ c c' : ℤ_[p],
      c • AcrisMod.mk (p := p) 1 (Acris.tPrim (p := p) ^ r₀) =
        c' • AcrisMod.mk (p := p) 1 (Acris.tPrim (p := p) ^ r₀) → toRes c = toRes c' := by
    intro c c' h
    have h0 : (c - c') • AcrisMod.mk (p := p) 1 (Acris.tPrim (p := p) ^ r₀) = 0 := by
      rw [sub_smul, h, sub_self]
    have hdvd : (p : ℤ_[p]) ^ 1 ∣ c - c' := (AcrisMod.smul_tPrim_pow_eq_zero_iff 1 hr₀ (c - c')).mp h0
    rw [pow_one] at hdvd
    exact sub_eq_zero.mp (by rw [← map_sub]; exact (htoRes_eq_zero (c - c')).mpr hdvd)
  let rα := IsLocalRing.residue (OFlat (p := p)) α.val
  let rζ := IsLocalRing.residue (OFlat (p := p)) ζ.val
  have hrα_ne : rα ≠ 0 := (α.isUnit.map (IsLocalRing.residue (OFlat (p := p)))).ne_zero
  have hrζ_ne : rζ ≠ 0 := (ζ.isUnit.map (IsLocalRing.residue (OFlat (p := p)))).ne_zero
  have hrζ_p : rζ ^ p = -rζ := by
    change (IsLocalRing.residue (OFlat (p := p)) ζ.val) ^ p = -IsLocalRing.residue (OFlat (p := p)) ζ.val
    rw [← map_pow, hζ_p, map_neg]
  have hrα_p2 : rα ^ (p ^ 2) = IsLocalRing.residue (OFlat (p := p)) (ι u.val) * rα := by
    change (IsLocalRing.residue (OFlat (p := p)) α.val) ^ (p ^ 2) = _
    rw [← map_pow, hα_p2, map_mul]
  let Φ : TcrisHom M P →+ IsLocalRing.ResidueField (OFlat (p := p)) :=
    { toFun := fun t => (2 : IsLocalRing.ResidueField (OFlat (p := p)))⁻¹ *
        (toRes (c₁Of t) * rα + toRes (c₂Of t) * (rα * rζ⁻¹))
      map_zero' := by
        have h1 : toRes (c₁Of 0) = 0 := by
          have h0 : c₁Of 0 • AcrisMod.mk (p := p) 1 (Acris.tPrim (p := p) ^ r₀) =
              (0 : ℤ_[p]) • AcrisMod.mk (p := p) 1 (Acris.tPrim (p := p) ^ r₀) := by
            rw [← hc₁_spec 0]
            change _ * (0 : AcrisMod (p := p) 1) + _ * (0 : AcrisMod (p := p) 1) = _
            rw [mul_zero, mul_zero, add_zero, zero_smul]
          exact (hsmul_uniq (c₁Of 0) 0 h0).trans (map_zero toRes)
        have h2 : toRes (c₂Of 0) = 0 := by
          have h0 : c₂Of 0 • AcrisMod.mk (p := p) 1 (Acris.tPrim (p := p) ^ r₀) =
              (0 : ℤ_[p]) • AcrisMod.mk (p := p) 1 (Acris.tPrim (p := p) ^ r₀) := by
            rw [← hc₂_spec 0]
            change _ * (_ * (0 : AcrisMod (p := p) 1) - _ * (0 : AcrisMod (p := p) 1)) = _
            rw [mul_zero, mul_zero, sub_zero, mul_zero, zero_smul]
          exact (hsmul_uniq (c₂Of 0) 0 h0).trans (map_zero toRes)
        rw [h1, h2, zero_mul, zero_mul, add_zero, mul_zero]
      map_add' := fun t₁ t₂ => by
        have h1 : toRes (c₁Of (t₁ + t₂)) = toRes (c₁Of t₁) + toRes (c₁Of t₂) := by
          rw [← map_add]
          apply hsmul_uniq
          rw [add_smul, ← hc₁_spec t₁, ← hc₁_spec t₂, ← hc₁_spec (t₁ + t₂)]
          change AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p α⁻¹.val)) * (eval0 t₁ + eval0 t₂) +
            AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p (α⁻¹.val ^ p))) * (eval1 t₁ + eval1 t₂) = _
          ring
        have h2 : toRes (c₂Of (t₁ + t₂)) = toRes (c₂Of t₁) + toRes (c₂Of t₂) := by
          rw [← map_add]
          apply hsmul_uniq
          rw [add_smul, ← hc₂_spec t₁, ← hc₂_spec t₂, ← hc₂_spec (t₁ + t₂)]
          change AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p ζ.val)) *
            (AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p α⁻¹.val)) * (eval0 t₁ + eval0 t₂) -
             AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p (α⁻¹.val ^ p))) * (eval1 t₁ + eval1 t₂)) = _
          ring
        rw [h1, h2]; ring }
  -- Injectivity of `Φ`:
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro t ht0
    have hsum0 : toRes (c₁Of t) * rα + toRes (c₂Of t) * (rα * rζ⁻¹) = 0 :=
      (mul_eq_zero.mp ht0).resolve_left (inv_ne_zero h2ne_res)
    have hlin : toRes (c₁Of t) + toRes (c₂Of t) * rζ⁻¹ = 0 := by
      apply mul_right_cancel₀ hrα_ne
      linear_combination hsum0
    have hfp : ∀ c : ℤ_[p], (toRes c) ^ p = toRes c := fun c => by
      change (ZMod.castHom (dvd_refl p) (IsLocalRing.ResidueField (OFlat (p := p))) (PadicInt.toZMod c)) ^ p = _
      rw [← map_pow, ZMod.pow_card]; rfl
    have hc₂_zero : toRes (c₂Of t) = 0 := by
      by_contra hne
      have hpow := congrArg (· ^ p) hlin
      rw [add_pow_char, zero_pow hp.out.ne_zero, mul_pow, inv_pow, hrζ_p, inv_neg,
        hfp (c₁Of t), hfp (c₂Of t)] at hpow
      have h2c : (2 : IsLocalRing.ResidueField (OFlat (p := p))) * (toRes (c₂Of t) * rζ⁻¹) = 0 := by
        linear_combination hlin - hpow
      have h0 : toRes (c₂Of t) * rζ⁻¹ = 0 := (mul_eq_zero.mp h2c).resolve_left h2ne_res
      exact hne ((mul_eq_zero.mp h0).resolve_right (inv_ne_zero hrζ_ne))
    have hc₁_zero : toRes (c₁Of t) = 0 := by simpa [hc₂_zero] using hlin
    have hp_c₁ : (p : ℤ_[p]) ∣ c₁Of t := (htoRes_eq_zero _).mp hc₁_zero
    have hp_c₂ : (p : ℤ_[p]) ∣ c₂Of t := (htoRes_eq_zero _).mp hc₂_zero
    have hsmul0_1 : c₁Of t • AcrisMod.mk (p := p) 1 (Acris.tPrim (p := p) ^ r₀) = 0 :=
      (AcrisMod.smul_tPrim_pow_eq_zero_iff 1 hr₀ (c₁Of t)).mpr (by simpa [pow_one] using hp_c₁)
    have hsmul0_2 : c₂Of t • AcrisMod.mk (p := p) 1 (Acris.tPrim (p := p) ^ r₀) = 0 :=
      (AcrisMod.smul_tPrim_pow_eq_zero_iff 1 hr₀ (c₂Of t)).mpr (by simpa [pow_one] using hp_c₂)
    have hy_add : AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p α⁻¹.val)) * eval0 t +
        AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p (α⁻¹.val ^ p))) * eval1 t = 0 :=
      (hc₁_spec t).trans hsmul0_1
    have hy_sub : AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p α⁻¹.val)) * eval0 t -
        AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p (α⁻¹.val ^ p))) * eval1 t = 0 := by
      have h1 := (hc₂_spec t).trans hsmul0_2
      have hmul := congrArg (AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p ζ⁻¹.val)) * ·) h1
      rw [mul_zero, ← mul_assoc, ← map_mul, ← map_mul, ← map_mul (WittVector.teichmuller p),
        ζ.inv_mul, map_one, map_one, map_one, one_mul] at hmul
      exact hmul
    -- Cancel `2` (a unit in `AcrisMod 1` since `2 < p`) and `[α⁻¹]`, `[α⁻¹^p]` to get `t(e_0) = 0, t(e_1) = 0`.
    have h2_unit : IsUnit (2 : AcrisMod (p := p) 1) := by
      have h2neZ : (2 : ZMod p) ≠ 0 := fun h0 => by
        have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff 2 p).mp h0); omega
      have h2u : IsUnit (2 : ZMod p) := isUnit_iff_ne_zero.mpr h2neZ
      simpa [map_ofNat] using h2u.map (AcrisMod.ofWittMod (p := p) ι 1 |>.comp eW.symm.toRingHom)
    have ht0_eq : eval0 t = 0 := by
      have h2y0 : (2 : AcrisMod (p := p) 1) *
          (AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p α⁻¹.val)) * eval0 t) = 0 := by
        linear_combination hy_add + hy_sub
      have hy0 : AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p α⁻¹.val)) * eval0 t = 0 :=
        h2_unit.mul_right_eq_zero.mp h2y0
      have hmul := congrArg (AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p α.val)) * ·) hy0
      rw [mul_zero, ← mul_assoc, ← map_mul, ← map_mul, ← map_mul (WittVector.teichmuller p),
        α.mul_inv, map_one, map_one, map_one, one_mul] at hmul
      exact hmul
    have ht1_eq : eval1 t = 0 := by
      rw [ht0_eq, mul_zero, zero_add] at hy_add
      have hmul := congrArg (AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p (α.val ^ p))) * ·) hy_add
      rw [mul_zero, ← mul_assoc, ← map_mul, ← map_mul, ← map_mul (WittVector.teichmuller p),
        ← mul_pow, α.mul_inv, one_pow, map_one, map_one, map_one, one_mul] at hmul
      exact hmul
    ext v
    let vf : Fin 2 → ZMod p := v
    have hv : v = eW.symm (vf 0) • eBasis 0 + eW.symm (vf 1) • eBasis 1 := by
      have hv_fun : ∀ m : Fin 2, vf m =
          ((eW.symm (vf 0) • eBasis 0 + eW.symm (vf 1) • eBasis 1 : M.Carrier) : Fin 2 → ZMod p) m := by
        intro m
        fin_cases m
        · change vf 0 = eW (eW.symm (vf 0)) * (Pi.single 0 (1 : ZMod p) : Fin 2 → ZMod p) 0 +
            eW (eW.symm (vf 1)) * (Pi.single 1 (1 : ZMod p) : Fin 2 → ZMod p) 0
          simp [eW.apply_symm_apply]
        · change vf 1 = eW (eW.symm (vf 0)) * (Pi.single 0 (1 : ZMod p) : Fin 2 → ZMod p) 1 +
            eW (eW.symm (vf 1)) * (Pi.single 1 (1 : ZMod p) : Fin 2 → ZMod p) 1
          simp [eW.apply_symm_apply]
      exact funext hv_fun
    rw [hv, map_add, t.toLinearMap.map_smul, t.toLinearMap.map_smul]
    have ht0' : t.toLinearMap (eBasis 0) = 0 := ht0_eq
    have ht1' : t.toLinearMap (eBasis 1) = 0 := ht1_eq
    rw [ht0', ht1', smul_zero, smul_zero, add_zero]
    rfl
  -- Every `Φ t` satisfies `(Φ t) ^ (p ^ 2) = residue (ι u) * Φ t`.
  have hΦ_pow : ∀ t : TcrisHom M P,
      (Φ t) ^ (p ^ 2) = IsLocalRing.residue (OFlat (p := p)) (ι u.val) * Φ t := by
    intro t
    have hfp : ∀ c : ℤ_[p], (toRes c) ^ (p ^ 2) = toRes c := fun c => by
      rw [sq, pow_mul]
      have h1 : (toRes c) ^ p = toRes c := by
        change (ZMod.castHom (dvd_refl p) (IsLocalRing.ResidueField (OFlat (p := p))) (PadicInt.toZMod c)) ^ p = _
        rw [← map_pow, ZMod.pow_card]; rfl
      rw [h1, h1]
    have h2_p2 : ((2 : IsLocalRing.ResidueField (OFlat (p := p)))⁻¹) ^ (p ^ 2) =
        (2 : IsLocalRing.ResidueField (OFlat (p := p)))⁻¹ := by
      rw [inv_pow, sq, pow_mul, show (2 : IsLocalRing.ResidueField (OFlat (p := p))) = 1 + 1 by ring,
        add_pow_char, one_pow, add_pow_char, one_pow]
    have hrζ_p2 : (rζ⁻¹) ^ (p ^ 2) = rζ⁻¹ := by
      rw [inv_pow, sq, pow_mul, hrζ_p, neg_pow,
        (hp.out.odd_of_ne_two (by omega)).neg_one_pow, hrζ_p]; ring
    change ((2 : IsLocalRing.ResidueField (OFlat (p := p)))⁻¹ *
        (toRes (c₁Of t) * rα + toRes (c₂Of t) * (rα * rζ⁻¹))) ^ (p ^ 2) =
      IsLocalRing.residue (OFlat (p := p)) (ι u.val) *
        ((2 : IsLocalRing.ResidueField (OFlat (p := p)))⁻¹ *
          (toRes (c₁Of t) * rα + toRes (c₂Of t) * (rα * rζ⁻¹)))
    rw [mul_pow, h2_p2, add_pow_char_pow, mul_pow, mul_pow, mul_pow, hfp, hfp, hrα_p2, hrζ_p2]
    ring
  -- Action of Frobenius `γ_frob` (`IsFrob (intQpBar p) p (ψ γ_frob)`) on `Φ`:
  -- `Φ (galAction M P γ_frob t) = toRes (cyclotomicGp (ψ γ_frob) ^ r₀) * (Φ t) ^ p`.
  obtain ⟨γF, hγF⟩ := hFrob
  let χF : IsLocalRing.ResidueField (OFlat (p := p)) := toRes ((cyclotomicGp (ψ γF) : ℤ_[p]) ^ r₀)
  have hχF_ne : χF ≠ 0 := by
    intro h0
    have hdvd : (p : ℤ_[p]) ∣ (cyclotomicGp (ψ γF) : ℤ_[p]) ^ r₀ := (htoRes_eq_zero _).mp h0
    have hunit : IsUnit ((cyclotomicGp (ψ γF) : ℤ_[p]) ^ r₀) := (cyclotomicGp (ψ γF)).isUnit.pow r₀
    have hp_unit : IsUnit (p : ℤ_[p]) := isUnit_of_dvd_unit hdvd hunit
    have hnorm : ‖(p : ℤ_[p])‖ = 1 := PadicInt.isUnit_iff.mp hp_unit
    rw [PadicInt.norm_p] at hnorm
    have hp_gt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
    have hinv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp_gt
    linarith
  have hΦ_frob : ∀ t : TcrisHom M P, Φ (TcrisHom.galAction M P γF t) = χF * (Φ t) ^ p := by
    intro t
    -- On `OFlat`, `ψ γF • α` has residue `rα ^ p`, and `(ψ γF • α) ^ (p ^ 2 - 1) = ι u`, so
    -- `ψ γF • α = α ^ p`.
    -- Since `(ψ γF • α)^(p^2 - 1) = ψ γF • (ι u) = ι u = (α^p)^(p^2 - 1)` and
    -- `residue (ψ γF • α) = (residue α)^p = residue (α^p)` (by `residue_smul_of_isFrob_p`):
    -- `(ψ γF • α) - α^p` is killed by the separable polynomial `X^(p^2 - 1) - ι u`, so `ψ γF • α = α^p`.
    have huniq_oflat : ∀ (m : ℕ) (_hm : ¬ p ∣ m) (a b : OFlat (p := p)),
        a ^ m = b ^ m → IsUnit a →
        IsLocalRing.residue (OFlat (p := p)) a = IsLocalRing.residue (OFlat (p := p)) b → a = b := by
      intro m hm a b hpow ha hres
      have hmul0 : (a - b) * ∑ i ∈ Finset.range m, a ^ i * b ^ (m - 1 - i) = 0 := by
        rw [mul_comm, geom_sum₂_mul, hpow, sub_self]
      have hsum_ne : ∑ i ∈ Finset.range m, a ^ i * b ^ (m - 1 - i) ≠ 0 := by
        intro h0
        have hres0 := congrArg (IsLocalRing.residue (OFlat (p := p))) h0
        rw [map_sum, map_zero] at hres0
        have hterm : ∀ i ∈ Finset.range m,
            IsLocalRing.residue (OFlat (p := p)) (a ^ i * b ^ (m - 1 - i)) =
              (IsLocalRing.residue (OFlat (p := p)) a) ^ (m - 1) := fun i hi => by
          have hi_lt : i < m := Finset.mem_range.mp hi
          rw [map_mul, map_pow, map_pow, ← hres, ← pow_add, Nat.add_sub_cancel' (by omega)]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hres0
        have hm_ne : (m : IsLocalRing.ResidueField (OFlat (p := p))) ≠ 0 := fun h =>
          hm ((CharP.cast_eq_zero_iff _ p m).mp h)
        exact mul_ne_zero hm_ne ((ha.map (IsLocalRing.residue (OFlat (p := p)))).pow _).ne_zero hres0
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_right hsum_ne)
    have hα_frob : ψ γF • α.val = α.val ^ p := by
      have : NeZero (2 : ℕ) := ⟨by omega⟩
      refine huniq_oflat (p ^ 2 - 1) (New.Selmer.not_dvd_pow_sub_one (p := p) (f := 2))
        (ψ γF • α.val) (α.val ^ p) ?_ (α.isUnit.map (MulSemiringAction.toRingHom (Gp p) (OFlat (p := p)) (ψ γF))) ?_
      · rw [← smul_pow', hα_pow]
        change ψ γF • ι u.val = (α.val ^ p) ^ (p ^ 2 - 1)
        rw [hfix γF u.val, ← pow_mul, mul_comm p, pow_mul, hα_pow]
        change ι u.val = (ι u.val) ^ p
        rw [← map_pow, ZMod.pow_card]
      · rw [residue_smul_of_isFrob_p hγF α.val, map_pow]
    have hα_inv_frob : ψ γF • α⁻¹.val = α⁻¹.val ^ p := by
      apply mul_left_cancel₀ (pow_ne_zero p α.ne_zero)
      calc α.val ^ p * (ψ γF • α⁻¹.val) = (ψ γF • α.val) * (ψ γF • α⁻¹.val) := by rw [hα_frob]
        _ = ψ γF • (α.val * α⁻¹.val) := (smul_mul' _ _ _).symm
        _ = 1 := by rw [α.mul_inv, smul_one]
        _ = α.val ^ p * α⁻¹.val ^ p := by rw [← mul_pow, α.mul_inv, one_pow]
    have hα_inv_p_frob : ψ γF • (α⁻¹.val ^ p) = (α⁻¹.val ^ p) ^ p := by
      rw [smul_pow', hα_inv_frob]
    have hζ_frob : ψ γF • ζ.val = -ζ.val := by
      have : NeZero (1 : ℕ) := ⟨by omega⟩
      have h1 : ¬ p ∣ (p - 1) := by
        simpa [pow_one] using New.Selmer.not_dvd_pow_sub_one (p := p) (f := 1)
      refine huniq_oflat (p - 1) h1 (ψ γF • ζ.val) (-ζ.val) ?_
        (ζ.isUnit.map (MulSemiringAction.toRingHom (Gp p) (OFlat (p := p)) (ψ γF))) ?_
      · rw [← smul_pow', hζ_pow, neg_pow]
        have heven : Even (p - 1) := by
          obtain ⟨k, hk⟩ := hp.out.odd_of_ne_two (by omega)
          exact ⟨k, by omega⟩
        rw [heven.neg_one_pow, one_mul, hζ_pow]
        change ψ γF • (-1 : OFlat (p := p)) = -1
        rw [smul_neg, smul_one]
      · rw [residue_smul_of_isFrob_p hγF ζ.val, map_neg, ← hrζ_p]
    -- The action of `AcrisMod.galAct 1 (ψ γF)` on Teichmüller representatives and on `tPrim^r₀`.
    have hgal_teich : ∀ w : OFlat (p := p),
        AcrisMod.galAct (p := p) 1 (ψ γF) (AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p w))) =
          AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p (ψ γF • w))) := fun w => by
      rw [AcrisMod.galAct_mk, Acris.galAct, Acris.act_ofAinf]
      congr 2
      exact WittVector.map_teichmuller p (MulSemiringAction.toRingHom (Gp p) (OFlat (p := p)) (ψ γF)) w
    have hgal_tPrim : AcrisMod.galAct (p := p) 1 (ψ γF) (AcrisMod.mk 1 (Acris.tPrim (p := p) ^ r₀)) =
        ((cyclotomicGp (ψ γF) : ℤ_[p]) ^ r₀) • AcrisMod.mk 1 (Acris.tPrim (p := p) ^ r₀) := by
      rw [AcrisMod.galAct_mk, Acris.galAct_tPrim_pow, map_smul]
    -- Solve `hc₁_spec t` and `hc₂_spec t` for `x0`:
    -- `2 * x0 = [α] * (c₁Of t • tPrim^r₀) + [α * ζ⁻¹] * (c₂Of t • tPrim^r₀)`.
    have h2x0 : ∀ s : TcrisHom M P,
        (2 : AcrisMod (p := p) 1) * eval0 s =
          AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p α.val)) *
            (c₁Of s • AcrisMod.mk 1 (Acris.tPrim (p := p) ^ r₀)) +
          AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p (α.val * ζ⁻¹.val))) *
            (c₂Of s • AcrisMod.mk 1 (Acris.tPrim (p := p) ^ r₀)) := fun s => by
      have h1 := hc₁_spec s
      have h2 := congrArg (AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p ζ⁻¹.val)) * ·) (hc₂_spec s)
      rw [← mul_assoc, ← map_mul, ← map_mul, ← map_mul (WittVector.teichmuller p),
        ζ.inv_mul, map_one, map_one, map_one, one_mul] at h2
      have hsum : (2 : AcrisMod (p := p) 1) *
          (AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p α⁻¹.val)) * eval0 s) =
          c₁Of s • AcrisMod.mk 1 (Acris.tPrim (p := p) ^ r₀) +
          AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p ζ⁻¹.val)) *
            (c₂Of s • AcrisMod.mk 1 (Acris.tPrim (p := p) ^ r₀)) := by
        linear_combination h1 + h2
      have hmul := congrArg (AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p α.val)) * ·) hsum
      have hL : AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p α.val)) *
          ((2 : AcrisMod (p := p) 1) *
            (AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p α⁻¹.val)) * eval0 s)) =
          (2 : AcrisMod (p := p) 1) * eval0 s := by
        calc _ = (2 : AcrisMod (p := p) 1) *
              ((AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p α.val)) *
                AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p α⁻¹.val))) * eval0 s) := by ring
          _ = (2 : AcrisMod (p := p) 1) * eval0 s := by
                rw [← map_mul, ← map_mul, ← map_mul (WittVector.teichmuller p), α.mul_inv,
                  map_one, map_one, map_one, one_mul]
      rw [hL, mul_add, ← mul_assoc, ← map_mul, ← map_mul, ← map_mul (WittVector.teichmuller p)] at hmul
      exact hmul
    -- Apply `AcrisMod.galAct 1 (ψ γF)` to `h2x0 t`, and compare with `h2x0 (γF • t)`.
    have hζ_inv_frob : ψ γF • ζ⁻¹.val = -ζ⁻¹.val := by
      apply mul_left_cancel₀ ζ.ne_zero
      calc ζ.val * (ψ γF • ζ⁻¹.val) = -((-ζ.val) * (ψ γF • ζ⁻¹.val)) := by ring
        _ = -((ψ γF • ζ.val) * (ψ γF • ζ⁻¹.val)) := by rw [hζ_frob]
        _ = -(ψ γF • (ζ.val * ζ⁻¹.val)) := by rw [smul_mul']
        _ = -1 := by rw [ζ.mul_inv, smul_one]
        _ = ζ.val * (-ζ⁻¹.val) := by rw [mul_neg, ζ.mul_inv]
    have hαζ_frob : ψ γF • (α.val * ζ⁻¹.val) = -(α.val ^ p * ζ⁻¹.val) := by
      rw [smul_mul', hα_frob, hζ_inv_frob]; ring
    let χzp : ℤ_[p] := (cyclotomicGp (ψ γF) : ℤ_[p]) ^ r₀
    have hsmul_mul : ∀ (a b : ℤ_[p]) (x : AcrisMod (p := p) 1), a • (b • x) = (a * b) • x :=
      fun a b x => (mul_smul a b x).symm
    have h2x0_gal' : (2 : AcrisMod (p := p) 1) * eval0 (TcrisHom.galAction M P γF t) =
        AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p (α.val ^ p))) *
          ((c₁Of t * χzp) • AcrisMod.mk 1 (Acris.tPrim (p := p) ^ r₀)) +
        AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p (-(α.val ^ p * ζ⁻¹.val)))) *
          ((c₂Of t * χzp) • AcrisMod.mk 1 (Acris.tPrim (p := p) ^ r₀)) := by
      calc (2 : AcrisMod (p := p) 1) * eval0 (TcrisHom.galAction M P γF t)
          = AcrisMod.galAct (p := p) 1 (ψ γF) ((2 : AcrisMod (p := p) 1) * eval0 t) := by
              rw [map_mul, map_ofNat]; rfl
        _ = AcrisMod.galAct (p := p) 1 (ψ γF)
              (AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p α.val)) *
                (c₁Of t • AcrisMod.mk 1 (Acris.tPrim (p := p) ^ r₀)) +
              AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p (α.val * ζ⁻¹.val))) *
                (c₂Of t • AcrisMod.mk 1 (Acris.tPrim (p := p) ^ r₀))) :=
              congrArg (AcrisMod.galAct (p := p) 1 (ψ γF)) (h2x0 t)
        _ = AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p (α.val ^ p))) *
              ((c₁Of t * χzp) • AcrisMod.mk 1 (Acris.tPrim (p := p) ^ r₀)) +
            AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p (-(α.val ^ p * ζ⁻¹.val)))) *
              ((c₂Of t * χzp) • AcrisMod.mk 1 (Acris.tPrim (p := p) ^ r₀)) := by
              rw [map_add]
              congr 1
              · rw [map_mul, hgal_teich α.val, hα_frob,
                  map_smul (AcrisMod.galAct (p := p) 1 (ψ γF)) (c₁Of t),
                  hgal_tPrim, hsmul_mul]
              · rw [map_mul, hgal_teich (α.val * ζ⁻¹.val), hαζ_frob,
                  map_smul (AcrisMod.galAct (p := p) 1 (ψ γF)) (c₂Of t),
                  hgal_tPrim, hsmul_mul]
    have hEq := (h2x0 (TcrisHom.galAction M P γF t)).symm.trans h2x0_gal'
    let c₁' := c₁Of (TcrisHom.galAction M P γF t)
    let c₂' := c₂Of (TcrisHom.galAction M P γF t)
    let toOFlat : ℤ_[p] →+* OFlat (p := p) := ι.comp PadicInt.toZMod
    have htoOFlat_res : ∀ c : ℤ_[p], IsLocalRing.residue (OFlat (p := p)) (toOFlat c) = toRes c := fun c => by
      change ((IsLocalRing.residue (OFlat (p := p))).comp ι) (PadicInt.toZMod c) =
        (ZMod.castHom (dvd_refl p) (IsLocalRing.ResidueField (OFlat (p := p)))) (PadicInt.toZMod c)
      congr 1
      exact Subsingleton.elim _ _
    have hsmul_eq_teich : ∀ (c : ℤ_[p]) (x : AcrisMod (p := p) 1),
        c • x = AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p (toOFlat c))) * x := by
      intro c x
      obtain ⟨n, hn⟩ : ∃ n : ℕ, (p : ℤ_[p]) ∣ c - (n : ℤ_[p]) := by
        refine ⟨(PadicInt.toZMod c).val, ?_⟩
        rw [← htoRes_eq_zero]
        change ZMod.castHom (dvd_refl p) (IsLocalRing.ResidueField (OFlat (p := p)))
          (PadicInt.toZMod (c - ((PadicInt.toZMod c).val : ℤ_[p]))) = 0
        rw [map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self, map_zero]
      have h1 : c • x = (n : ℤ_[p]) • x := by
        have hsub : (c - (n : ℤ_[p])) • x = 0 := by
          rcases hn with ⟨q, hq⟩
          rw [hq, mul_smul]
          have hp0 : ∀ y : AcrisMod (p := p) 1, (p : ℤ_[p]) • y = 0 := fun y => by
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
            change AcrisMod.mk (p := p) 1 ((p : ℤ_[p]) • a) = 0
            rw [Algebra.smul_def, map_natCast]
            exact (Ideal.Quotient.eq_zero_iff_mem).mpr (by rw [pow_one, Ideal.mem_span_singleton]; exact ⟨a, rfl⟩)
          exact hp0 (q • x)
        exact sub_eq_zero.mp (by rwa [sub_smul] at hsub)
      have h2 : toOFlat c = (n : OFlat (p := p)) := by
        have h0 : PadicInt.toZMod (c - (n : ℤ_[p])) = 0 := by
          have hr0 := (htoRes_eq_zero (c - (n : ℤ_[p]))).mpr hn
          exact (map_eq_zero_iff (ZMod.castHom (dvd_refl p) (IsLocalRing.ResidueField (OFlat (p := p))))
            (RingHom.injective _)).mp hr0
        rw [map_sub, sub_eq_zero, map_natCast] at h0
        change ι (PadicInt.toZMod c) = (n : OFlat (p := p))
        rw [h0, map_natCast]
      have h3 : AcrisMod.mk (p := p) 1 (Acris.ofAinf (WittVector.teichmuller p (n : OFlat (p := p)))) =
          (n : AcrisMod (p := p) 1) := by
        have hdiff : (p : Ainf (p := p)) ∣ WittVector.teichmuller p (n : OFlat (p := p)) - (n : Ainf (p := p)) := by
          set diff := WittVector.teichmuller p (n : OFlat (p := p)) - (n : Ainf (p := p))
          have hcc0 : diff.coeff 0 = 0 := by
            change WittVector.constantCoeff diff = 0
            simp only [diff, map_sub, map_natCast, WittVector.constantCoeff_apply,
              WittVector.teichmuller_coeff_zero, sub_self]
          let w' : Ainf (p := p) := WittVector.mk p (fun m => diff.coeff (m + 1))
          have hwV : WittVector.verschiebung w' = diff := by
            ext m
            cases m with
            | zero => rw [WittVector.verschiebung_coeff_zero]; exact hcc0.symm
            | succ m => rw [WittVector.verschiebung_coeff_succ, WittVector.coeff_mk]
          have hperf_OFlat : Function.Surjective (frobenius (OFlat (p := p)) p) :=
            (PerfectRing.bijective_frobenius (R := OFlat (p := p)) (p := p)).2
          obtain ⟨qA, hqA⟩ := WittVector.frobenius_surjective_of_perfect p hperf_OFlat w'
          exact ⟨qA, by rw [← hwV, ← hqA, WittVector.verschiebung_frobenius, mul_comm]⟩
        rcases hdiff with ⟨qA, hqA⟩
        apply sub_eq_zero.mp
        have hn_eq : (n : AcrisMod (p := p) 1) = AcrisMod.mk 1 (Acris.ofAinf (n : Ainf (p := p))) := by
          rw [map_natCast, map_natCast]
        rw [hn_eq, ← map_sub, ← map_sub, hqA, map_mul, map_natCast]
        exact (Ideal.Quotient.eq_zero_iff_mem).mpr (by rw [pow_one, Ideal.mem_span_singleton]; exact ⟨_, rfl⟩)
      rw [h1, h2, h3, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
    let D : OFlat (p := p) :=
      toOFlat c₁' * α.val + toOFlat c₂' * (α.val * ζ⁻¹.val) -
        (toOFlat (c₁Of t * χzp) * α.val ^ p - toOFlat (c₂Of t * χzp) * (α.val ^ p * ζ⁻¹.val))
    have hD_kill : AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p D)) *
        AcrisMod.mk 1 (Acris.tPrim (p := p) ^ r₀) = 0 := by
      have hteich_sub : ∀ a b : OFlat (p := p),
          AcrisMod.mk (p := p) 1 (Acris.ofAinf (WittVector.teichmuller p (a - b))) =
            AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p a)) -
              AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p b)) := fun a b => by
        have h := acrisMod_teich_add (p := p) (a - b) b
        rw [sub_add_cancel] at h
        linear_combination -h
      have hteich_neg : ∀ a : OFlat (p := p),
          AcrisMod.mk (p := p) 1 (Acris.ofAinf (WittVector.teichmuller p (-a))) =
            -AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p a)) := fun a => by
        simpa [WittVector.teichmuller_zero] using hteich_sub 0 a
      have hteich_mul : ∀ a b : OFlat (p := p),
          AcrisMod.mk (p := p) 1 (Acris.ofAinf (WittVector.teichmuller p (a * b))) =
            AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p a)) *
              AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p b)) := fun a b => by
        rw [map_mul (WittVector.teichmuller p), map_mul, map_mul]
      simp only [D, hteich_sub, acrisMod_teich_add, hteich_mul]
      rw [sub_mul, add_mul, sub_mul]
      have hEq' := hEq
      rw [hsmul_eq_teich c₁', hsmul_eq_teich c₂', hsmul_eq_teich (c₁Of t * χzp),
        hsmul_eq_teich (c₂Of t * χzp), hteich_neg, hteich_mul, hteich_mul] at hEq'
      dsimp only [c₁', c₂'] at hEq' ⊢
      linear_combination hEq'
    have hD_res0 : IsLocalRing.residue (OFlat (p := p)) D = 0 := by
      by_contra hne
      have hDu : IsUnit D := (IsLocalRing.residue_ne_zero_iff_isUnit D).mp hne
      obtain ⟨DU, hDU⟩ := hDu
      rw [← hDU] at hD_kill
      have hmul_one :
          AcrisMod.mk (p := p) 1 (Acris.ofAinf (WittVector.teichmuller p DU⁻¹.val)) *
            AcrisMod.mk (p := p) 1 (Acris.ofAinf (WittVector.teichmuller p DU.val)) = 1 := by
        rw [← map_mul, ← map_mul, ← map_mul (WittVector.teichmuller p),
          DU.inv_mul, map_one, map_one, map_one]
      have h1 := congrArg (AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p DU⁻¹.val)) * ·) hD_kill
      rw [mul_zero, ← mul_assoc, hmul_one, one_mul] at h1
      have h1' : (1 : ℤ_[p]) • AcrisMod.mk (p := p) 1 (Acris.tPrim (p := p) ^ r₀) = 0 := by
        simpa using h1
      have hdvd := (AcrisMod.smul_tPrim_pow_eq_zero_iff 1 hr₀ 1).mp h1'
      rw [pow_one] at hdvd
      have hpu : IsUnit (p : ℤ_[p]) := isUnit_of_dvd_one hdvd
      have hnorm : ‖(p : ℤ_[p])‖ = 1 := PadicInt.isUnit_iff.mp hpu
      rw [PadicInt.norm_p] at hnorm
      have hp_gt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
      have hinv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp_gt
      linarith
    -- Take `residue` of `D = 0` to get `Φ (γF • t) = χF * (Φ t) ^ p`.
    simp only [D, map_sub, map_add, map_mul, map_pow, htoOFlat_res, map_mul] at hD_res0
    have hfp : ∀ c : ℤ_[p], (toRes c) ^ p = toRes c := fun c => by
      change (ZMod.castHom (dvd_refl p) (IsLocalRing.ResidueField (OFlat (p := p))) (PadicInt.toZMod c)) ^ p = _
      rw [← map_pow, ZMod.pow_card]; rfl
    have h2_p : ((2 : IsLocalRing.ResidueField (OFlat (p := p)))⁻¹) ^ p =
        (2 : IsLocalRing.ResidueField (OFlat (p := p)))⁻¹ := by
      rw [inv_pow, show (2 : IsLocalRing.ResidueField (OFlat (p := p))) = 1 + 1 by ring,
        add_pow_char, one_pow]
    have hrζ_inv : IsLocalRing.residue (OFlat (p := p)) ζ⁻¹.val = rζ⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← map_mul, ζ.inv_mul, map_one]
    rw [hrζ_inv] at hD_res0
    change (2 : IsLocalRing.ResidueField (OFlat (p := p)))⁻¹ *
        (toRes c₁' * rα + toRes c₂' * (rα * rζ⁻¹)) =
      χF * ((2 : IsLocalRing.ResidueField (OFlat (p := p)))⁻¹ *
        (toRes (c₁Of t) * rα + toRes (c₂Of t) * (rα * rζ⁻¹))) ^ p
    rw [mul_pow, h2_p, add_pow_char, mul_pow, mul_pow, mul_pow, hfp, hfp, inv_pow, hrζ_p, inv_neg]
    have hD_eq : toRes c₁' * rα + toRes c₂' * (rα * rζ⁻¹) =
        χF * (toRes (c₁Of t) * rα ^ p - toRes (c₂Of t) * (rα ^ p * rζ⁻¹)) := by
      change toRes c₁' * rα + toRes c₂' * (rα * rζ⁻¹) -
        (toRes (c₁Of t) * χF * rα ^ p - toRes (c₂Of t) * χF * (rα ^ p * rζ⁻¹)) = 0 at hD_res0
      linear_combination hD_res0
    rw [hD_eq]; ring
  -- Pick `t₀ ∈ W`, `t₀ ≠ 0`. Then `v₀ := Φ t₀ ≠ 0`, and `Φ (γF • t₀) = χF * v₀^p`.
  obtain ⟨t₀, ht₀_mem, ht₀_ne⟩ : ∃ t₀ ∈ W, t₀ ≠ 0 := by
    by_contra h
    push Not at h
    apply hWbot
    ext t; simp only [AddSubgroup.mem_bot]
    exact ⟨fun ht => h t ht, fun h0 => h0 ▸ W.zero_mem⟩
  set v₀ := Φ t₀
  have hv₀_ne : v₀ ≠ 0 := fun h0 => ht₀_ne (hΦ_inj (h0.trans (map_zero Φ).symm))
  -- Show `(a, b) : Fin p × Fin p ↦ a • t₀ + b • (γF • t₀)` is injective (otherwise `u` is a square in `ZMod p`)
  let gen : Fin p × Fin p → TcrisHom M P := fun ab =>
    ab.1.val • t₀ + ab.2.val • TcrisHom.galAction M P γF t₀
  have hgen_mem : ∀ ab : Fin p × Fin p, gen ab ∈ W := fun ab =>
    W.add_mem (W.nsmul_mem ht₀_mem ab.1.val) (W.nsmul_mem (hW_gal γF t₀ ht₀_mem) ab.2.val)
  have hgen_inj : Function.Injective gen := by
    intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    have hΦ_eq := congrArg Φ h
    simp only [gen, map_add, map_nsmul, nsmul_eq_mul, hΦ_frob] at hΦ_eq
    have hdiff : ((a₁.val : IsLocalRing.ResidueField (OFlat (p := p))) - a₂.val) * v₀ +
        ((b₁.val : IsLocalRing.ResidueField (OFlat (p := p))) - b₂.val) * (χF * v₀ ^ p) = 0 := by
      linear_combination hΦ_eq
    have hb_eq : (b₁.val : IsLocalRing.ResidueField (OFlat (p := p))) = b₂.val := by
      by_contra hne
      have hb_ne : (b₁.val : IsLocalRing.ResidueField (OFlat (p := p))) - b₂.val ≠ 0 := sub_ne_zero.mpr hne
      let c_zmod : ZMod p := -(((a₁.val : ZMod p) - a₂.val) * (((b₁.val : ZMod p) - b₂.val) *
        (PadicInt.toZMod ((cyclotomicGp (ψ γF) : ℤ_[p]) ^ r₀)))⁻¹)
      have hcast_c : ZMod.castHom (dvd_refl p) (IsLocalRing.ResidueField (OFlat (p := p))) c_zmod =
          -(((a₁.val : IsLocalRing.ResidueField (OFlat (p := p))) - a₂.val) *
            (((b₁.val : IsLocalRing.ResidueField (OFlat (p := p))) - b₂.val) * χF)⁻¹) := by
        simp only [c_zmod, map_neg, map_mul, map_inv₀, map_sub, map_natCast, χF, toRes,
          RingHom.comp_apply]
      have hv_pm1 : v₀ ^ (p - 1) = ZMod.castHom (dvd_refl p) (IsLocalRing.ResidueField (OFlat (p := p))) c_zmod := by
        rw [hcast_c]
        have hmul_ne : ((b₁.val : IsLocalRing.ResidueField (OFlat (p := p))) - b₂.val) * χF ≠ 0 :=
          mul_ne_zero hb_ne hχF_ne
        apply mul_left_cancel₀ hmul_ne
        apply mul_right_cancel₀ hv₀_ne
        have hv_p : v₀ ^ (p - 1) * v₀ = v₀ ^ p := by rw [← pow_succ, Nat.sub_add_cancel hp.out.pos]
        calc (((b₁.val : IsLocalRing.ResidueField (OFlat (p := p))) - b₂.val) * χF) * v₀ ^ (p - 1) * v₀
            = (((b₁.val : IsLocalRing.ResidueField (OFlat (p := p))) - b₂.val) * χF) * (v₀ ^ (p - 1) * v₀) := by ring
          _ = ((b₁.val : IsLocalRing.ResidueField (OFlat (p := p))) - b₂.val) * (χF * v₀ ^ p) := by rw [hv_p]; ring
          _ = -(((a₁.val : IsLocalRing.ResidueField (OFlat (p := p))) - a₂.val) * v₀) := by linear_combination hdiff
          _ = (((b₁.val : IsLocalRing.ResidueField (OFlat (p := p))) - b₂.val) * χF) *
                (-(((a₁.val : IsLocalRing.ResidueField (OFlat (p := p))) - a₂.val) *
                  (((b₁.val : IsLocalRing.ResidueField (OFlat (p := p))) - b₂.val) * χF)⁻¹)) * v₀ := by
                field_simp [hmul_ne]
      -- Raise to `(p + 1)`-th power: `res(ι u) = v₀^(p^2 - 1) = c_zmod^(p + 1) = c_zmod^2`.
      have hu_sq_res : ZMod.castHom (dvd_refl p) (IsLocalRing.ResidueField (OFlat (p := p))) u.val =
          ZMod.castHom (dvd_refl p) (IsLocalRing.ResidueField (OFlat (p := p))) (c_zmod * c_zmod) := by
        have hres_u : IsLocalRing.residue (OFlat (p := p)) (ι u.val) =
            ZMod.castHom (dvd_refl p) (IsLocalRing.ResidueField (OFlat (p := p))) u.val := by
          change ((IsLocalRing.residue (OFlat (p := p))).comp ι) u.val = _
          congr 1; exact Subsingleton.elim _ _
        rw [← hres_u]
        have hv_p2m1 : v₀ ^ (p ^ 2 - 1) = IsLocalRing.residue (OFlat (p := p)) (ι u.val) := by
          apply mul_right_cancel₀ hv₀_ne
          have h1 : 1 ≤ p ^ 2 := by nlinarith
          calc v₀ ^ (p ^ 2 - 1) * v₀ = v₀ ^ ((p ^ 2 - 1) + 1) := (pow_succ _ _).symm
            _ = v₀ ^ (p ^ 2) := by rw [Nat.sub_add_cancel h1]
            _ = IsLocalRing.residue (OFlat (p := p)) (ι u.val) * v₀ := hΦ_pow t₀
        rw [← hv_p2m1]
        have hfact : p ^ 2 - 1 = (p - 1) * (p + 1) := by
          zify [hp.out.one_le, show 1 ≤ p ^ 2 by nlinarith]; ring
        rw [hfact, pow_mul, hv_pm1, ← map_pow, pow_succ, ZMod.pow_card]
      have hu_sq : u.val = c_zmod * c_zmod := (RingHom.injective _ hu_sq_res)
      exact hnsq ⟨c_zmod, hu_sq⟩
    have ha_eq : (a₁.val : IsLocalRing.ResidueField (OFlat (p := p))) = a₂.val := by
      rw [hb_eq, sub_self, zero_mul, add_zero] at hdiff
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hv₀_ne)
    have hfin_eq : ∀ x y : Fin p,
        (x.val : IsLocalRing.ResidueField (OFlat (p := p))) = y.val → x = y := fun x y hxy => by
      have h1 : (x.val : ZMod p) = (y.val : ZMod p) := by
        apply RingHom.injective (ZMod.castHom (dvd_refl p) (IsLocalRing.ResidueField (OFlat (p := p))))
        simpa using hxy
      have h2 := congrArg ZMod.val h1
      rw [ZMod.val_natCast_of_lt x.isLt, ZMod.val_natCast_of_lt y.isLt] at h2
      exact Fin.ext h2
    exact Prod.ext (hfin_eq a₁ a₂ ha_eq) (hfin_eq b₁ b₂ hb_eq)
  -- Cardinality bound: `Φ(TcrisHom M P) ⊆ R_u` (roots of `X^(p^2) - res(ι u) * X`), which has `card ≤ p^2`,
  -- while `gen : Fin p × Fin p ↪ W` has `p^2` elements. Hence `W = ⊤`.
  let R_u : Finset (IsLocalRing.ResidueField (OFlat (p := p))) :=
    (Polynomial.X ^ (p ^ 2) - Polynomial.C (IsLocalRing.residue (OFlat (p := p)) (ι u.val)) * Polynomial.X :
      Polynomial (IsLocalRing.ResidueField (OFlat (p := p)))).roots.toFinset
  have hP_ne : (Polynomial.X ^ (p ^ 2) - Polynomial.C (IsLocalRing.residue (OFlat (p := p)) (ι u.val)) * Polynomial.X :
      Polynomial (IsLocalRing.ResidueField (OFlat (p := p)))) ≠ 0 := by
    intro h0
    have hdeg1 : (Polynomial.X ^ (p ^ 2) : Polynomial (IsLocalRing.ResidueField (OFlat (p := p)))).natDegree =
        (Polynomial.C (IsLocalRing.residue (OFlat (p := p)) (ι u.val)) * Polynomial.X :
          Polynomial (IsLocalRing.ResidueField (OFlat (p := p)))).natDegree := by
      rw [sub_eq_zero.mp h0]
    have hdeg_le : (Polynomial.C (IsLocalRing.residue (OFlat (p := p)) (ι u.val)) * Polynomial.X :
        Polynomial (IsLocalRing.ResidueField (OFlat (p := p)))).natDegree ≤ 1 := by
      refine le_trans (Polynomial.natDegree_mul_le) ?_
      simp
    rw [Polynomial.natDegree_X_pow] at hdeg1
    nlinarith
  have hRu_card : R_u.card ≤ p ^ 2 := by
    have h1 := Multiset.toFinset_card_le
      (Polynomial.X ^ (p ^ 2) - Polynomial.C (IsLocalRing.residue (OFlat (p := p)) (ι u.val)) * Polynomial.X :
        Polynomial (IsLocalRing.ResidueField (OFlat (p := p)))).roots
    have h2 := Polynomial.card_roots'
      (Polynomial.X ^ (p ^ 2) - Polynomial.C (IsLocalRing.residue (OFlat (p := p)) (ι u.val)) * Polynomial.X :
        Polynomial (IsLocalRing.ResidueField (OFlat (p := p))))
    have hdeg : (Polynomial.X ^ (p ^ 2) - Polynomial.C (IsLocalRing.residue (OFlat (p := p)) (ι u.val)) * Polynomial.X :
        Polynomial (IsLocalRing.ResidueField (OFlat (p := p)))).natDegree ≤ p ^ 2 := by
      refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
      rw [Polynomial.natDegree_X_pow, max_le_iff]
      refine ⟨le_rfl, le_trans Polynomial.natDegree_mul_le ?_⟩
      simp; nlinarith
    exact le_trans h1 (le_trans h2 hdeg)
  let toRu : TcrisHom M P → R_u := fun t => ⟨Φ t, by
    simp only [R_u, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, sub_eq_zero]
    exact hΦ_pow t⟩
  have htoRu_inj : Function.Injective toRu := fun t₁ t₂ h =>
    hΦ_inj (congrArg (fun z : R_u => z.1) h)
  have hfin_T : Finite (TcrisHom M P) := Finite.of_injective toRu htoRu_inj
  let hft_T : Fintype (TcrisHom M P) := Fintype.ofFinite (TcrisHom M P)
  have hcard_T_le : Fintype.card (TcrisHom M P) ≤ p ^ 2 := by
    calc Fintype.card (TcrisHom M P) ≤ Fintype.card R_u := Fintype.card_le_of_injective toRu htoRu_inj
      _ = R_u.card := Fintype.card_coe R_u
      _ ≤ p ^ 2 := hRu_card
  have hgen_surj : Function.Surjective gen :=
    (Fintype.bijective_iff_injective_and_card gen).mpr
      ⟨hgen_inj, le_antisymm
        (Fintype.card_le_of_injective gen hgen_inj)
        (by rw [Fintype.card_prod, Fintype.card_fin, ← sq]; exact hcard_T_le)⟩ |>.2
  rw [eq_top_iff]
  intro t _
  obtain ⟨ab, rfl⟩ := hgen_surj t
  exact hgen_mem ab

end PureWeightNonSquareRankTwo

/-! ============================================================================================
## Section 6: `subquotient_closure_of_cyclicSimpleDevissage` for Primitive Cyclic Dévissage
============================================================================================ -/

section ReplacementSubquotientClosure

variable {p : ℕ} [hp : ThePrime p]

/-- **Primitive Cyclic-Simple Dévissage** over `(WittMod p k 1, WittMod.frob p k 1, p)`:
inductive closure of `0`, `FLModule.rankOneUnit`, and primitive `FLModule.cyclicSimpleWittModOne`
(`IsPrimitivePeriod hd r`) under strict short exact sequences.

Unlike `FLModule.HasCyclicSimpleDevissage`, every cyclic generator is simple
(`FLModule.cyclicSimple_isSimple_of_isPrimitivePeriod`) and has irreducible `T_cris^*` realization
(`TcrisHom.irred_cyclicSimpleWittModOne_of_isPrimitivePeriod`). -/
inductive FLModule.HasPrimitiveCyclicDevissage.{u, v}
    {k : Type u} [Field k] [CharP k p] (hperf : Function.Surjective (frobenius k p)) :
    FLModule.{u, v} (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p → Prop
  | zero (M : FLModule.{u, v} (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p)
      (h : Subsingleton M.Carrier) : HasPrimitiveCyclicDevissage hperf M
  | rankOneUnit (M : FLModule.{u, v} (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p)
      (r : ℕ) (hr : r < p - 1) (u : (@WittMod p ⟨hp.out⟩ k _ 1)ˣ)
      (e : FLModule.Iso M (FLModule.rankOneUnit (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p r hr u)) :
      HasPrimitiveCyclicDevissage hperf M
  | primitiveCyclic (M : FLModule.{u, v} (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p)
      (d : ℕ) (hd : 0 < d) (r : Fin d → ℕ) (hr : ∀ j : Fin d, r j < p - 1)
      (hprim : IsPrimitivePeriod hd r) (u : kˣ)
      (e : FLModule.Iso M (FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r hr u)) :
      HasPrimitiveCyclicDevissage hperf M
  | ext {A E B : FLModule.{u, v} (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p}
      (S : FLModule.StrictShortExact A E B)
      (hA : HasPrimitiveCyclicDevissage hperf A) (hB : HasPrimitiveCyclicDevissage hperf B) :
      HasPrimitiveCyclicDevissage hperf E

/-- Every module satisfying `HasPrimitiveCyclicDevissage` also satisfies `HasCyclicSimpleDevissage`. -/
lemma FLModule.HasPrimitiveCyclicDevissage.toHasCyclicSimpleDevissage.{u, v}
    {k : Type u} [Field k] [CharP k p] {hperf : Function.Surjective (frobenius k p)}
    {M : FLModule.{u, v} (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p}
    (hM : FLModule.HasPrimitiveCyclicDevissage (p := p) hperf M) :
    FLModule.HasCyclicSimpleDevissage (p := p) hperf M := by
  induction hM with
  | zero M h => exact FLModule.HasCyclicSimpleDevissage.zero M h
  | rankOneUnit M r hr u e => exact FLModule.HasCyclicSimpleDevissage.rankOneUnit M r hr u e
  | primitiveCyclic M d hd r hr _ u e => exact FLModule.HasCyclicSimpleDevissage.cyclicSimple M d hd r hr u e
  | ext S _ _ ihA ihB => exact FLModule.HasCyclicSimpleDevissage.ext S ihA ihB

/-- `FLModule.HasPrimitiveCyclicDevissage` is invariant under FL isomorphism. -/
lemma FLModule.hasPrimitiveCyclicDevissage_of_iso.{u, v}
    {k : Type u} [Field k] [CharP k p] {hperf : Function.Surjective (frobenius k p)}
    {M M' : FLModule.{u, v} (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p}
    (e : FLModule.Iso M M') (hM' : FLModule.HasPrimitiveCyclicDevissage (p := p) hperf M') :
    FLModule.HasPrimitiveCyclicDevissage (p := p) hperf M := by
  cases hM' with
  | zero _ hsub =>
    refine FLModule.HasPrimitiveCyclicDevissage.zero M ⟨fun x y => ?_⟩
    have h1 : e.hom.toLinearMap x = e.hom.toLinearMap y := hsub.elim _ _
    have hx := congrArg (fun u : FLModule.Hom M M => u.toLinearMap x) e.inv_hom
    have hy := congrArg (fun u : FLModule.Hom M M => u.toLinearMap y) e.inv_hom
    exact hx.symm.trans ((congrArg e.inv.toLinearMap h1).trans hy)
  | rankOneUnit _ r hr u e' =>
    exact FLModule.HasPrimitiveCyclicDevissage.rankOneUnit M r hr u (e.trans e')
  | primitiveCyclic _ d hd r hr hprim u e' =>
    exact FLModule.HasPrimitiveCyclicDevissage.primitiveCyclic M d hd r hr hprim u (e.trans e')
  | @ext A _ B S hA hB =>
    have hS : FLModule.StrictShortExact A M B :=
      { ι := FLModule.Hom.comp e.inv S.ι
        π := FLModule.Hom.comp S.π e.hom
        inj := fun a₁ a₂ h => S.inj (by
          have h1 := congrArg e.hom.toLinearMap h
          have ha₁ := congrArg (fun u : FLModule.Hom M' M' => u.toLinearMap (S.ι.toLinearMap a₁)) e.hom_inv
          have ha₂ := congrArg (fun u : FLModule.Hom M' M' => u.toLinearMap (S.ι.toLinearMap a₂)) e.hom_inv
          exact ha₁.symm.trans (h1.trans ha₂))
        surj := fun b => by
          obtain ⟨y, rfl⟩ := S.surj b
          exact ⟨e.inv.toLinearMap y, congrArg S.π.toLinearMap
            (congrArg (fun u : FLModule.Hom M' M' => u.toLinearMap y) e.hom_inv)⟩
        exact := by
          ext x
          constructor
          · rintro ⟨a, rfl⟩
            change S.π.toLinearMap (e.hom.toLinearMap (e.inv.toLinearMap (S.ι.toLinearMap a))) = 0
            have he1 : e.hom.toLinearMap (e.inv.toLinearMap (S.ι.toLinearMap a)) = S.ι.toLinearMap a :=
              congrArg (fun u : FLModule.Hom M' M' => u.toLinearMap (S.ι.toLinearMap a)) e.hom_inv
            rw [he1]
            exact LinearMap.mem_ker.mp (S.exact ▸ ⟨a, rfl⟩)
          · intro hker
            have hmem : e.hom.toLinearMap x ∈ LinearMap.range S.ι.toLinearMap := S.exact.symm ▸ hker
            rcases hmem with ⟨a, ha⟩
            refine ⟨a, ?_⟩
            change e.inv.toLinearMap (S.ι.toLinearMap a) = x
            rw [ha]
            exact congrArg (fun u : FLModule.Hom M M => u.toLinearMap x) e.inv_hom
        strict_ι := fun i => by
          ext x
          constructor
          · rintro ⟨a, ha, rfl⟩
            exact ⟨e.inv.map_fil i ⟨S.ι.toLinearMap a, S.ι.map_fil i ⟨a, ha, rfl⟩, rfl⟩, ⟨a, rfl⟩⟩
          · rintro ⟨hxF, ⟨a, rfl⟩⟩
            have hmem : S.ι.toLinearMap a ∈ M'.fil i ⊓ LinearMap.range S.ι.toLinearMap := by
              refine ⟨?_, ⟨a, rfl⟩⟩
              have h1 := e.hom.map_fil i ⟨e.inv.toLinearMap (S.ι.toLinearMap a), hxF, rfl⟩
              have he1 : e.hom.toLinearMap (e.inv.toLinearMap (S.ι.toLinearMap a)) = S.ι.toLinearMap a :=
                congrArg (fun u : FLModule.Hom M' M' => u.toLinearMap (S.ι.toLinearMap a)) e.hom_inv
              rwa [he1] at h1
            rw [← S.strict_ι i] at hmem
            rcases hmem with ⟨a', ha'F, ha'eq⟩
            exact ⟨a, S.inj ha'eq ▸ ha'F, rfl⟩
        strict_π := fun i => by
          ext b
          constructor
          · rintro ⟨x, hxF, rfl⟩
            exact S.π.map_fil i ⟨e.hom.toLinearMap x, e.hom.map_fil i ⟨x, hxF, rfl⟩, rfl⟩
          · intro hbF
            rw [← S.strict_π i] at hbF
            rcases hbF with ⟨y, hyF, rfl⟩
            refine ⟨e.inv.toLinearMap y, e.inv.map_fil i ⟨y, hyF, rfl⟩, ?_⟩
            change S.π.toLinearMap (e.hom.toLinearMap (e.inv.toLinearMap y)) = S.π.toLinearMap y
            have he1 : e.hom.toLinearMap (e.inv.toLinearMap y) = y :=
              congrArg (fun u : FLModule.Hom M' M' => u.toLinearMap y) e.hom_inv
            rw [he1] }
    exact FLModule.HasPrimitiveCyclicDevissage.ext hS hA hB

/-- **`HasPrimitiveCyclicDevissage` over Algebraically Closed Fields:**
every finite-length `FLModule (WittMod p k 1) (WittMod.frob p k 1) p` over an algebraically closed
field `k` of char `p` satisfies `FLModule.HasPrimitiveCyclicDevissage`.
(Uses Fontaine–Laffaille Prop. 4.3 `simple_wittModOne_iso_cyclicSimple_of_isAlgClosed` + Jordan–Hölder.) -/
theorem FLModule.hasPrimitiveCyclicDevissage_of_isAlgClosed.{u, v}
    (k : Type u) [Field k] [CharP k p] [IsAlgClosed k]
    (M : FLModule.{u, v} (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p)
    (hM_fin : IsFiniteLength (@WittMod p ⟨hp.out⟩ k _ 1) M.Carrier) :
    haveI : Fact p.Prime := ⟨hp.out⟩
    FLModule.HasPrimitiveCyclicDevissage (p := p) (frobenius_surjective_of_isAlgClosed (p := p) k) M := by
  have : Fact p.Prime := ⟨hp.out⟩
  let hperf := frobenius_surjective_of_isAlgClosed (p := p) k
  have hfilt : FLModule.HasSimpleFiltration M :=
    FLModule.hasSimpleFiltration_of_finiteLength
      (Module.length (WittMod p k 1) M.Carrier).toNat M hM_fin le_rfl
  have hrec : ∀ {N : FLModule.{u, v} (WittMod p k 1) (WittMod.frob p k 1) p},
      FLModule.HasSimpleFiltration N →
      IsFiniteLength (WittMod p k 1) N.Carrier →
      FLModule.HasPrimitiveCyclicDevissage (p := p) hperf N := by
    intro N hN
    induction hN with
    | zero N hsub =>
      intro _
      exact FLModule.HasPrimitiveCyclicDevissage.zero N hsub
    | simple N hsimp =>
      intro hN_fin
      obtain ⟨h, hh, r, hr, hprim, ⟨iso⟩⟩ :=
        FLModule.simple_wittModOne_iso_cyclicSimple_of_isAlgClosed (p := p) k N hN_fin hsimp
      exact FLModule.HasPrimitiveCyclicDevissage.primitiveCyclic N h hh r hr hprim 1 iso
    | @ext A E B S _ _ ihA ihB =>
      intro hE_fin
      have hlen := S.length_eq
      have hE_top : Module.length (WittMod p k 1) E.Carrier ≠ ⊤ :=
        Module.length_ne_top_iff.mpr hE_fin
      have hA_fin : IsFiniteLength (WittMod p k 1) A.Carrier :=
        Module.length_ne_top_iff.mp fun h => hE_top (by rw [hlen, h, top_add])
      have hB_fin : IsFiniteLength (WittMod p k 1) B.Carrier :=
        Module.length_ne_top_iff.mp fun h => hE_top (by rw [hlen, h, add_top])
      exact FLModule.HasPrimitiveCyclicDevissage.ext S (ihA hA_fin) (ihB hB_fin)
  exact hrec hfilt hM_fin

/-- **Subquotient Closure for Primitive Cyclic Dévissage
(Fontaine–Laffaille 1982, Theorem 6.1(c), without `hIrredC`):**

This is `TcrisHom.subquotient_closure_of_cyclicSimpleDevissage` with the unrestricted hypothesis
`hIrredC`, which is false, replaced by the inertia-image condition
`hInertia : ∀ g ∈ inertiaGroup (Gp p) (intQpBar p), ∃ γ : Γ, ψ γ = g` on
`FLModule.HasPrimitiveCyclicDevissage` (which by `hasPrimitiveCyclicDevissage_of_isAlgClosed`
covers all finite-length FL modules over algebraically closed fields). -/
theorem TcrisHom.subquotient_closure_of_primitiveCyclicDevissage.{u, w}
    {k : Type u} [Field k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p))
    {Γ : Type w} [Group Γ] (ψ : Γ →* Gp p) (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (hInertia : ∀ g ∈ inertiaGroup (Gp p) (intQpBar p), ∃ γ : Γ, ψ γ = g)
    (hFE : ∀ {X Y : FLModule.{u, u} (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p},
      FLModule.HasPrimitiveCyclicDevissage (p := p) hperf X →
      FLModule.HasPrimitiveCyclicDevissage (p := p) hperf Y →
      TcrisHom.UnramIsFullOn (AcrisModUnramTarget (p := p) ι 1 ψ hfix) X Y ∧
      TcrisHom.UnramExt1Injective.{u, u, w, 0} (AcrisModUnramTarget (p := p) ι 1 ψ hfix) X Y)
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
      Nonempty ((TcrisHom M P ⧸ W) ≃+ TcrisHom K.toFLModule P) := by
  let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
  have hOfBotOrTop : ∀ (X : FLModule.{u, u} (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p)
      (hX : FLModule.HasPrimitiveCyclicDevissage (p := p) hperf X)
      (WX : AddSubgroup (TcrisHom X P)),
      WX = ⊥ ∨ WX = ⊤ →
      ∃ K : FLModule.StrictSubmodule X,
        (TcrisHom.map P K.mkQHom).range = WX ∧
        FLModule.HasPrimitiveCyclicDevissage (p := p) hperf K.toFLModule ∧
        FLModule.HasPrimitiveCyclicDevissage (p := p) hperf K.quotientFL := by
    intro X hX WX hcases
    rcases hcases with rfl | rfl
    · refine ⟨FLModule.StrictSubmodule.top X, ?_,
        FLModule.hasPrimitiveCyclicDevissage_of_iso (FLModule.StrictSubmodule.topToFLIso X) hX,
        FLModule.HasPrimitiveCyclicDevissage.zero _ ⟨fun a b => by
          obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (FLModule.StrictSubmodule.top X).carrier a
          obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective (FLModule.StrictSubmodule.top X).carrier b
          have h0 : ∀ z : X.Carrier, (FLModule.StrictSubmodule.top X).carrier.mkQ z = 0 := fun z =>
            (Submodule.Quotient.mk_eq_zero (FLModule.StrictSubmodule.top X).carrier).mpr trivial
          rw [h0 x, h0 y]⟩⟩
      ext t
      rw [AddMonoidHom.mem_range, AddSubgroup.mem_bot]
      constructor
      · rintro ⟨f, rfl⟩
        ext x
        change f.toLinearMap ((FLModule.StrictSubmodule.top X).carrier.mkQ x) = 0
        have h0 : (FLModule.StrictSubmodule.top X).carrier.mkQ x = 0 :=
          (Submodule.Quotient.mk_eq_zero _).mpr trivial
        rw [h0]; exact map_zero f.toLinearMap
      · intro ht; subst ht; exact ⟨0, map_zero _⟩
    · refine ⟨FLModule.StrictSubmodule.bot X, ?_,
        FLModule.HasPrimitiveCyclicDevissage.zero _ ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => by
          have ha0 : a = 0 := (Submodule.mem_bot _).mp ha
          have hb0 : b = 0 := (Submodule.mem_bot _).mp hb
          exact Subtype.ext (ha0.trans hb0.symm)⟩,
        FLModule.hasPrimitiveCyclicDevissage_of_iso (FLModule.StrictSubmodule.botQuotientIso X) hX⟩
      ext t
      simp only [AddMonoidHom.mem_range, AddSubgroup.mem_top, iff_true]
      let eBot := FLModule.StrictSubmodule.botQuotientIso X
      refine ⟨TcrisHom.map P eBot.hom t, ?_⟩
      change TcrisHom.map P eBot.inv (TcrisHom.map P eBot.hom t) = t
      rw [← TcrisHom.map_comp, eBot.hom_inv, TcrisHom.map_id_apply]
  have hMain : ∀ {X : FLModule.{u, u} (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p}
      (hX : FLModule.HasPrimitiveCyclicDevissage (p := p) hperf X)
      (WX : AddSubgroup (TcrisHom X P))
      (hWX : ∀ (g : Γ) (t : TcrisHom X P), t ∈ WX → TcrisHom.galAction X P g t ∈ WX),
      ∃ K : FLModule.StrictSubmodule X,
        (TcrisHom.map P K.mkQHom).range = WX ∧
        FLModule.HasPrimitiveCyclicDevissage (p := p) hperf K.toFLModule ∧
        FLModule.HasPrimitiveCyclicDevissage (p := p) hperf K.quotientFL := by
    intro X hX
    induction hX with
    | zero X hsub =>
      intro WX _
      apply hOfBotOrTop X (FLModule.HasPrimitiveCyclicDevissage.zero X hsub) WX
      left; ext t; simp only [AddSubgroup.mem_bot]
      constructor
      · intro _; ext x; rw [hsub.elim x 0, map_zero]; rfl
      · intro ht; subst ht; exact WX.zero_mem
    | rankOneUnit X r hr u eX =>
      intro WX _
      obtain ⟨_, _, ⟨eZp⟩, _⟩ :=
        TcrisHom.exists_linearEquiv_rankOneUnit_zpModOne (p := p) hperf ι r hr u ψ hfix
      let eAll : TcrisHom X P ≃+ ZpMod p 1 :=
        { toFun := fun t => eZp (TcrisHom.map P eX.inv t)
          invFun := fun z => TcrisHom.map P eX.hom (eZp.symm z)
          left_inv := fun t => by
            dsimp only
            rw [AddEquiv.symm_apply_apply, ← TcrisHom.map_comp, eX.inv_hom, TcrisHom.map_id_apply]
          right_inv := fun z => by
            dsimp only
            rw [← TcrisHom.map_comp, eX.hom_inv, TcrisHom.map_id_apply, AddEquiv.apply_symm_apply]
          map_add' := fun t₁ t₂ => by rw [map_add, map_add] }
      exact hOfBotOrTop X (FLModule.HasPrimitiveCyclicDevissage.rankOneUnit X r hr u eX) WX
        (addSubgroup_eq_bot_or_top_of_equiv_zpModOne eAll WX)
    | primitiveCyclic X d hd r hr hprim u eX =>
      intro WX hWX
      let WX' : AddSubgroup (TcrisHom (FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r hr u) P) :=
        WX.comap (TcrisHom.map P eX.hom)
      have hWX'_gal : ∀ (g : Γ) (t), t ∈ WX' → TcrisHom.galAction _ P g t ∈ WX' := fun g t ht => by
        change TcrisHom.map P eX.hom (TcrisHom.galAction _ P g t) ∈ WX
        rw [TcrisHom.map_galAction]; exact hWX g _ ht
      have hIrred := TcrisHom.irred_cyclicSimpleWittModOne_of_isPrimitivePeriod
        (p := p) hperf ι ψ hfix hInertia d hd r hr hprim u WX' hWX'_gal
      have hcases : WX = ⊥ ∨ WX = ⊤ := by
        rcases hIrred with h0 | htop
        · left; ext t; simp only [AddSubgroup.mem_bot]
          constructor
          · intro ht
            have h1 : TcrisHom.map P eX.inv t ∈ WX' := by
              change TcrisHom.map P eX.hom (TcrisHom.map P eX.inv t) ∈ WX
              rwa [← TcrisHom.map_comp, eX.inv_hom, TcrisHom.map_id_apply]
            rw [h0, AddSubgroup.mem_bot] at h1
            have h2 := congrArg (TcrisHom.map P eX.hom) h1
            rwa [← TcrisHom.map_comp, eX.inv_hom, TcrisHom.map_id_apply, map_zero] at h2
          · intro ht; subst ht; exact WX.zero_mem
        · right; rw [eq_top_iff]; intro t _
          have h1 : TcrisHom.map P eX.inv t ∈ WX' := by rw [htop]; trivial
          change TcrisHom.map P eX.hom (TcrisHom.map P eX.inv t) ∈ WX at h1
          rwa [← TcrisHom.map_comp, eX.inv_hom, TcrisHom.map_id_apply] at h1
      exact hOfBotOrTop X (FLModule.HasPrimitiveCyclicDevissage.primitiveCyclic X d hd r hr hprim u eX) WX hcases
    | @ext X₁ X X₂ SX hX₁ hX₂ ih₁ ih₂ =>
      intro WX hWX
      let W₂ := WX.comap (TcrisHom.map P SX.π)
      have hW₂_gal : ∀ (g : Γ) (t), t ∈ W₂ → TcrisHom.galAction X₂ P g t ∈ W₂ := fun g t ht => by
        change TcrisHom.map P SX.π (TcrisHom.galAction X₂ P g t) ∈ WX
        rw [TcrisHom.map_galAction]; exact hWX g _ ht
      let W₁ := WX.map (TcrisHom.map P SX.ι)
      have hW₁_gal : ∀ (g : Γ) (t), t ∈ W₁ → TcrisHom.galAction X₁ P g t ∈ W₁ := by
        rintro g _ ⟨t, ht, rfl⟩
        exact ⟨TcrisHom.galAction X P g t, hWX g t ht, (TcrisHom.map_galAction P SX.ι g t).symm⟩
      obtain ⟨K₂, hK₂, hK₂_sub, hK₂_quot⟩ := ih₂ W₂ hW₂_gal
      obtain ⟨K₁, hK₁, hK₁_sub, hK₁_quot⟩ := ih₁ W₁ hW₁_gal
      have hFE_K := hFE hK₂_sub hK₁_quot
      obtain ⟨K, hK, ⟨hS_sub⟩, ⟨hS_quot⟩⟩ :=
        TcrisHom.subquotient_closure_of_strictShortExact P SX WX hWX K₂ hK₂ K₁ hK₁
          (TcrisHom.map_surjective_of_cyclicSimpleDevissage hperf ι ψ hfix
            hX₂.toHasCyclicSimpleDevissage SX)
          (fun E SE _ hSp => hFE_K.2 E SE hSp) hFE_K.1
      exact ⟨K, hK, FLModule.HasPrimitiveCyclicDevissage.ext hS_sub hK₁_sub hK₂_sub,
        FLModule.HasPrimitiveCyclicDevissage.ext hS_quot hK₁_quot hK₂_quot⟩
  obtain ⟨K, hK, hK_sub, hK_quot⟩ := hMain hM W hW_gal
  have heq := TcrisHom.subquotient_equivs_of_realizes P K W hK
    (TcrisHom.map_surjective_of_cyclicSimpleDevissage hperf ι ψ hfix
      hK_quot.toHasCyclicSimpleDevissage K.strictShortExact)
  exact ⟨K, hK, hK_sub, hK_quot, ⟨heq.1⟩, ⟨heq.2⟩⟩

/-- **Subquotient Closure for all Finite-Length FL Modules over `[IsAlgClosed k]` (no `hIrredC`,
no Dévissage Hypothesis):** -/
theorem TcrisHom.subquotient_closure_of_finiteLength_isAlgClosed.{u, w}
    (k : Type u) [Field k] [CharP k p] [IsAlgClosed k]
    (ι : k →+* OFlat (p := p))
    {Γ : Type w} [Group Γ] (ψ : Γ →* Gp p) (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (hInertia : ∀ g ∈ inertiaGroup (Gp p) (intQpBar p), ∃ γ : Γ, ψ γ = g)
    (hFE : ∀ {X Y : FLModule.{u, u} (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p},
      FLModule.HasPrimitiveCyclicDevissage (p := p) (frobenius_surjective_of_isAlgClosed (p := p) k) X →
      FLModule.HasPrimitiveCyclicDevissage (p := p) (frobenius_surjective_of_isAlgClosed (p := p) k) Y →
      TcrisHom.UnramIsFullOn (AcrisModUnramTarget (p := p) ι 1 ψ hfix) X Y ∧
      TcrisHom.UnramExt1Injective.{u, u, w, 0} (AcrisModUnramTarget (p := p) ι 1 ψ hfix) X Y)
    {M : FLModule.{u, u} (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p}
    (hM_fin : IsFiniteLength (@WittMod p ⟨hp.out⟩ k _ 1) M.Carrier)
    (W : AddSubgroup (TcrisHom M (AcrisModUnramTarget (p := p) ι 1 ψ hfix)))
    (hW_gal : ∀ (g : Γ) (t : TcrisHom M (AcrisModUnramTarget (p := p) ι 1 ψ hfix)),
      t ∈ W → TcrisHom.galAction M (AcrisModUnramTarget (p := p) ι 1 ψ hfix) g t ∈ W) :
    let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
    ∃ K : FLModule.StrictSubmodule M,
      (TcrisHom.map P K.mkQHom).range = W ∧
      FLModule.HasPrimitiveCyclicDevissage (p := p) (frobenius_surjective_of_isAlgClosed (p := p) k) K.toFLModule ∧
      FLModule.HasPrimitiveCyclicDevissage (p := p) (frobenius_surjective_of_isAlgClosed (p := p) k) K.quotientFL ∧
      Nonempty (TcrisHom K.quotientFL P ≃+ W) ∧
      Nonempty ((TcrisHom M P ⧸ W) ≃+ TcrisHom K.toFLModule P) :=
  TcrisHom.subquotient_closure_of_primitiveCyclicDevissage (p := p)
    (frobenius_surjective_of_isAlgClosed (p := p) k) ι ψ hfix hInertia hFE
    (FLModule.hasPrimitiveCyclicDevissage_of_isAlgClosed (p := p) k M hM_fin) W hW_gal

end ReplacementSubquotientClosure

end New.Congruences.FontaineLaffaille
