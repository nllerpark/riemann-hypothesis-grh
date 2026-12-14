/-
Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import New.Congruences.FontaineLaffaille.O3FiniteLevelRealization

/-!
# General Unramified Finite-Level Integral Realization (`W(k)` for arbitrary `k = 𝔽_{p^f}`)
(Fontaine–Laffaille 1982, §3 & §8.3)

Generalizes `O3FiniteLevelRealization.lean` from `ℤ_[p]` (`f = 1`) to arbitrary perfect
characteristic-`p` residue fields `k` (in particular any finite field `k = 𝔽_{p^f}`, `f ≥ 1`)
with Witt-vector coefficient ring `W(k) = WittVector p k` and semilinear Witt Frobenius
`σ = wittFrob p k := WittVector.frobenius`:

1. **Section 1 — Unramified Integral Period Target `AcrisUnramTarget`, Mod-`p^n` Reduction, & Inverse Limit:**
   - `AcrisUnramTarget`: `FLPeriodTarget (WittVector p k) (wittFrob p k) p Γ` on `A_cris`
     induced by `ι : k →+* OFlat (p := p)` fixed by `ψ : Γ →* Gp p`.
   - `AcrisModUnramTarget.ofWitt`: `FLPeriodTarget (WittVector p k) (wittFrob p k) p Γ` on
     `A_cris / p^n` pulled back from `AcrisModUnramTarget ι n ψ hfix` along `WittMod.mk p k n`.
   - `FLModule.modPowWitt` & `TcrisHom.modPowWittEquiv`: reduction `M / p^n M` over `WittMod p k n`
     and `ℤ_[p]`-linear equivalence `T_cris^*(M / p^n M, A_cris / p^n) ≃ₗ[ℤ_[p]] T_cris^*(M, A_cris / p^n)`.
   - `TcrisHom.projAcrisModUnram`, `TcrisHom.reduceAcrisToModUnram`, `TcrisHom.toInvLimUnram_bijective`,
     `TcrisHom.ker_reduceAcrisToModUnram`, `TcrisHom.isAdicComplete_unram`, `TcrisHom.p_torsion_free_unram`.

2. **Section 2 — Algebraic Closure Extension `ῑ : AlgebraicClosure k →+* OFlat` & Adapted `W(k)`-Bases:**
   - `exists_algClosure_embed_OFlat_extending`: extends any `ι : k →+* OFlat (p := p)` (for any
     field `k` of char `p`) to `ῑ : AlgebraicClosure k →+* OFlat (p := p)` with
     `ῑ (algebraMap k _ c) = ι c`.
   - `FLModule.exists_adaptedBasis_witt`: every finite free `p`-saturated `FLModule` over
     `(WittVector p k, wittFrob p k, p)` of `W(k)`-rank `d` admits a filtration-adapted
     `W(k)`-basis `b : Module.Basis (Fin d) (WittVector p k) M.Carrier` with weights `w j < p - 1`.

3. **Section 3 — Mod-`p` Finiteness & Exact Cardinality `|T_1| = p^d`:**
   - `TcrisHom.finite_and_natCard_modOne_unram_eq_pow`: for any finite free `p`-saturated `W(k)`-FL
     module `M` of `W(k)`-rank `d`, `T_cris^*(M, A_cris / p)` (and `T_cris^*(M / pM, A_cris / p)`)
     is finite of exact cardinality `p ^ d` (where `d = Module.finrank (WittVector p k) M.Carrier`).

4. **Section 4 — Transition Surjectivity `TcrisHom.projAcrisModUnram_surjective`:**
   - Proves `∀ n : ℕ, Function.Surjective (TcrisHom.projAcrisModUnram M ι ψ hfix (Nat.le_succ n))`
     for every finite free `p`-saturated `W(k)`-FL module `M`.

5. **Section 5 — Arbitrary-Level Cardinality `|T_n| = p^{n * d}`, `ℤ_[p]`-Basis, & Mod-`p^n` Bijectivity:**
   - `TcrisHom.natCard_acrisModUnram_eq_pow_unconditional`: `∀ n : ℕ, Finite T_n ∧ Nat.card T_n = p ^ (n * d)`.
   - `TcrisHom.basisOfCardModOne_unram_unconditional`: `Module.Basis (Fin d) ℤ_[p]` of
     `TcrisHom M (AcrisUnramTarget ι ψ hfix)`.
   - `TcrisHom.finite_free_unram_unconditional`: `Module.Finite ℤ_[p]`, `Module.Free ℤ_[p]`, and
     `Module.finrank ℤ_[p] = d`.
   - `TcrisHom.evalLModUnram_bijective_of_evalL_bijective_unconditional`: mod-`p^n` bijectivity of
     any `ℤ_[p]`-linear bijection `evalL : L →ₗ[ℤ_[p]] TcrisHom M (AcrisUnramTarget ι ψ hfix)` for all `n : ℕ`.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

namespace New.Congruences.FontaineLaffaille

open New New.Period New.Lift New.Variety Ideal Submodule Module Nat Polynomial TensorProduct

/-! ============================================================================================
## Section 1: Unramified Integral Period Target `AcrisUnramTarget`, Mod-`p^n` Reduction, & Inverse Limit
============================================================================================ -/

section Section1UnramTarget

variable {p : ℕ} [hp : ThePrime p]

/-- Witt-vector Frobenius ring endomorphism on `WittVector p k` using `[ThePrime p]`. -/
abbrev wittFrob (p : ℕ) [hp : ThePrime p] (k : Type*) [CommRing k] :
    WittVector p k →+* WittVector p k :=
  @WittVector.frobenius p k ⟨hp.out⟩ _

/-- For any `PerfectRing k p` of char `p`, `frobenius k p` is surjective. -/
private lemma perfectRing_frob_surj (k : Type*) [CommRing k] [CharP k p] [PerfectRing k p] :
    Function.Surjective (frobenius k p) :=
  PerfectRing.bijective_frobenius.surjective

/-- `WittVector p k`-module structure on `Acris (p := p)` induced by `Acris.ofWitt ι`. -/
@[instance_reducible]
def Acris.moduleWitt {k : Type*} [CommRing k] (ι : k →+* OFlat (p := p)) :
    Module (WittVector p k) (Acris (p := p)) :=
  Module.compHom (Acris (p := p)) (Acris.ofWitt (p := p) ι)

/-- Semilinearity of `Acris.divFrob` with respect to `Acris.ofWitt ι` and `wittFrob p k`. -/
lemma Acris.divFrob_ofWitt_mul' {k : Type*} [CommRing k] [CharP k p]
    (ι : k →+* OFlat (p := p)) (r : ℕ) (hr : r ≤ p - 1)
    (w : WittVector p k) (x : Acris (p := p)) (hx : x ∈ Acris.pdFil (p := p) r) :
    Acris.divFrob (p := p) r hr
        ⟨Acris.ofWitt (p := p) ι w * x, Ideal.mul_mem_left _ (Acris.ofWitt (p := p) ι w) hx⟩ =
      Acris.ofWitt (p := p) ι (wittFrob p k w) *
        Acris.divFrob (p := p) r hr ⟨x, hx⟩ := by
  have hsub : (⟨Acris.ofWitt (p := p) ι w * x,
      Ideal.mul_mem_left _ (Acris.ofWitt (p := p) ι w) hx⟩ : Acris.pdFil (p := p) r) =
      ⟨x * Acris.ofWitt (p := p) ι w, Ideal.mul_mem_right _ _ hx⟩ :=
    Subtype.ext (mul_comm _ _)
  rw [hsub, Acris.divFrob_mul_right r hr ⟨x, hx⟩ (Acris.ofWitt (p := p) ι w),
    Acris.frob_ofWitt (p := p) ι w, mul_comm]

/-- **Unramified Integral Crystalline Period Target `AcrisUnramTarget`:**
`A_cris` viewed as an `FLPeriodTarget` over `(W(k), wittFrob p k, p)` for any group `Γ`
mapping into `Gp p` via `ψ` fixing `ι : k →+* O^♭`. -/
def AcrisUnramTarget {k : Type*} [CommRing k] [CharP k p]
    (ι : k →+* OFlat (p := p))
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p)
    (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x) :
    FLPeriodTarget (WittVector p k) (wittFrob p k) p Γ :=
  letI : Module (WittVector p k) (Acris (p := p)) := Acris.moduleWitt (p := p) ι
  { Carrier := Acris (p := p)
    module := Acris.moduleWitt (p := p) ι
    fil := fun r =>
      { carrier := (Acris.pdFil (p := p) r : Set (Acris (p := p)))
        add_mem' := fun ha hb => Submodule.add_mem _ ha hb
        zero_mem' := Submodule.zero_mem _
        smul_mem' := fun w _ hx => Ideal.mul_mem_left _ (Acris.ofWitt (p := p) ι w) hx }
    fil_zero := by
      ext x
      change x ∈ Acris.pdFil (p := p) 0 ↔ True
      rw [Acris.pdFil_zero]; simp
    fil_antitone := fun _ _ h _ hx => Acris.pdFil_antitone h hx
    divFrob := fun r hr =>
      { toFun := fun x => Acris.divFrob (p := p) r hr ⟨x.1, x.2⟩
        map_add' := fun x y => (Acris.divFrob (p := p) r hr).map_add' ⟨x.1, x.2⟩ ⟨y.1, y.2⟩
        map_smul' := fun w x => Acris.divFrob_ofWitt_mul' (p := p) ι r hr w x.1 x.2 }
    divFrob_succ := fun r hr x => by
      have h := Acris.divFrob_succ (p := p) hr ⟨x.1, x.2⟩
      simpa [nsmul_eq_mul] using h
    galAct :=
      { toFun := fun g =>
          { toFun := fun x => Acris.galAct (p := p) (ψ g) x
            map_add' := fun x y => (Acris.galAct (p := p) (ψ g)).map_add' x y
            map_smul' := fun w x => by
              change Acris.galAct (p := p) (ψ g) (Acris.ofWitt (p := p) ι w * x) =
                Acris.ofWitt (p := p) ι w * Acris.galAct (p := p) (ψ g) x
              rw [map_mul, Acris.galAct_ofWitt (p := p) ι (ψ g) (hfix g) w] }
        map_one' := LinearMap.ext fun a => by
          change Acris.galAct (p := p) (ψ 1) a = a
          rw [map_one]
          change Acris.act (1, 1) a = a
          rw [show ((1, 1) : FrobGal (p := p)) = 1 from rfl, Acris.act_one]
          rfl
        map_mul' := fun g₁ g₂ => LinearMap.ext fun a => by
          change Acris.galAct (p := p) (ψ (g₁ * g₂)) a =
            Acris.galAct (p := p) (ψ g₁) (Acris.galAct (p := p) (ψ g₂) a)
          rw [map_mul]
          change Acris.act (1, ψ g₁ * ψ g₂) a = Acris.act (1, ψ g₁) (Acris.act (1, ψ g₂) a)
          have h : ((1, ψ g₁ * ψ g₂) : FrobGal (p := p)) = (1, ψ g₁) * (1, ψ g₂) := by ext <;> simp
          rw [h, Acris.act_mul]
          rfl }
    galAct_fil := fun g r _ hx => Acris.galAct_mem_pdFil (ψ g) r hx
    galAct_divFrob := fun g r hr x => Acris.galAct_divFrob (ψ g) r hr ⟨x.1, x.2⟩ }

/-- `AcrisModUnramTarget ι n ψ hfix` pulled back along `WittMod.mk p k n : W(k) →+* W_n(k)`
to an `FLPeriodTarget` over `(W(k), wittFrob p k, p)`. -/
def AcrisModUnramTarget.ofWitt {k : Type*} [CommRing k] [CharP k p]
    (ι : k →+* OFlat (p := p)) (n : ℕ)
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p)
    (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x) :
    FLPeriodTarget (WittVector p k) (wittFrob p k) p Γ :=
  letI : Fact p.Prime := ⟨hp.out⟩
  letI modW : Module (WittVector p k) (AcrisMod (p := p) n) :=
    Module.compHom (AcrisMod (p := p) n)
      ((AcrisMod.ofWittMod (p := p) ι n).comp (@WittMod.mk p ⟨hp.out⟩ k _ n))
  { Carrier := AcrisMod (p := p) n
    module := modW
    fil := fun r =>
      { carrier := (AcrisMod.fil (p := p) n r : Set (AcrisMod (p := p) n))
        add_mem' := fun ha hb => Submodule.add_mem _ ha hb
        zero_mem' := Submodule.zero_mem _
        smul_mem' := fun w _ hx =>
          Ideal.mul_mem_left _ (AcrisMod.ofWittMod (p := p) ι n (WittMod.mk p k n w)) hx }
    fil_zero := by
      ext x
      change x ∈ AcrisMod.fil (p := p) n 0 ↔ True
      rw [AcrisMod.fil_zero]; simp
    fil_antitone := fun _ _ h _ hx => AcrisMod.fil_antitone n h hx
    divFrob := fun r hr =>
      { toFun := fun x => AcrisMod.divFrob (p := p) n r hr ⟨x.1, x.2⟩
        map_add' := fun x y => (AcrisMod.divFrob (p := p) n r hr).map_add' ⟨x.1, x.2⟩ ⟨y.1, y.2⟩
        map_smul' := fun w x => by
          change AcrisMod.divFrob (p := p) n r hr
            ⟨AcrisMod.ofWittMod (p := p) ι n (WittMod.mk p k n w) * x.1,
              Ideal.mul_mem_left _ (AcrisMod.ofWittMod (p := p) ι n (WittMod.mk p k n w)) x.2⟩ =
            AcrisMod.ofWittMod (p := p) ι n (WittMod.mk p k n (wittFrob p k w)) *
              AcrisMod.divFrob (p := p) n r hr ⟨x.1, x.2⟩
          rw [← WittMod.frob_mk p k n w]
          exact ((AcrisModUnramTarget (p := p) ι n ψ hfix).divFrob r hr).map_smul'
            (WittMod.mk p k n w) ⟨x.1, x.2⟩ }
    divFrob_succ := fun r hr x => AcrisMod.divFrob_succ n hr ⟨x.1, x.2⟩
    galAct :=
      { toFun := fun g =>
          { toFun := fun x => AcrisMod.galAct (p := p) n (ψ g) x
            map_add' := fun x y => (AcrisMod.galAct (p := p) n (ψ g)).map_add' x y
            map_smul' := fun w x => by
              change AcrisMod.galAct n (ψ g)
                (AcrisMod.ofWittMod ι n (WittMod.mk p k n w) * x) =
                AcrisMod.ofWittMod ι n (WittMod.mk p k n w) * AcrisMod.galAct n (ψ g) x
              rw [map_mul, AcrisMod.ofWittMod_mk, AcrisMod.galAct_mk, Acris.galAct_ofWitt ι (ψ g) (hfix g) w] }
        map_one' := LinearMap.ext fun a => by
          change AcrisMod.galAct n (ψ 1) a = a
          rw [map_one]; exact AlgHom.congr_fun (AcrisMod.galAct_one n) a
        map_mul' := fun g₁ g₂ => LinearMap.ext fun a => by
          change AcrisMod.galAct n (ψ (g₁ * g₂)) a =
            AcrisMod.galAct n (ψ g₁) (AcrisMod.galAct n (ψ g₂) a)
          rw [map_mul]; exact AlgHom.congr_fun (AcrisMod.galAct_mul n (ψ g₁) (ψ g₂)) a }
    galAct_fil := fun g r _ hx => AcrisMod.galAct_mem_fil n (ψ g) r hx
    galAct_divFrob := fun g r hr x => AcrisMod.galAct_divFrob n (ψ g) r hr ⟨x.1, x.2⟩ }

/-- View an element of `(AcrisUnramTarget ι ψ hfix).Carrier` directly as `Acris (p := p)`. -/
abbrev asAcrisU {k : Type*} [CommRing k] [CharP k p]
    {ι : k →+* OFlat (p := p)} {Γ : Type*} [Group Γ] {ψ : Γ →* Gp p}
    {hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x}
    (x : (AcrisUnramTarget (p := p) ι ψ hfix).Carrier) : Acris (p := p) := x

/-- View an element of `(AcrisModUnramTarget.ofWitt ι n ψ hfix).Carrier` directly as `AcrisMod n`. -/
abbrev asAcrisModU {k : Type*} [CommRing k] [CharP k p]
    {ι : k →+* OFlat (p := p)} {Γ : Type*} [Group Γ] {ψ : Γ →* Gp p}
    {hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x} (n : ℕ)
    (x : (AcrisModUnramTarget.ofWitt (p := p) ι n ψ hfix).Carrier) : AcrisMod (p := p) n := x

/-- View an element of `(AcrisModUnramTarget ι n ψ hfix).Carrier` directly as `AcrisMod n`. -/
abbrev asAcrisModUnram {k : Type*} [CommRing k] [CharP k p]
    {ι : k →+* OFlat (p := p)} {Γ : Type*} [Group Γ] {ψ : Γ →* Gp p}
    {hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x} (n : ℕ)
    (x : (AcrisModUnramTarget (p := p) ι n ψ hfix).Carrier) : AcrisMod (p := p) n := x

/-! ### `ℤ_[p]`-Module Structures on Unramified `TcrisHom` -/

section ZpModuleInstances

variable {k : Type*} [CommRing k] [CharP k p]
variable (ι : k →+* OFlat (p := p))
variable {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p)
variable (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)

/-- `ℤ_[p]`-module structure on `TcrisHom M (AcrisUnramTarget ι ψ hfix)` via `Algebra ℤ_[p] Acris`. -/
instance TcrisHom.instModuleZpAcrisUnram
    (M : FLModule (WittVector p k) (wittFrob p k) p) :
    Module ℤ_[p] (TcrisHom M (AcrisUnramTarget (p := p) ι ψ hfix)) where
  smul c f :=
    { toLinearMap :=
        { toFun := fun m => c • asAcrisU (f.toLinearMap m)
          map_add' := fun m₁ m₂ => by
            change c • asAcrisU (f.toLinearMap (m₁ + m₂)) =
              c • asAcrisU (f.toLinearMap m₁) + c • asAcrisU (f.toLinearMap m₂)
            rw [map_add]
            exact smul_add c (asAcrisU (f.toLinearMap m₁)) (asAcrisU (f.toLinearMap m₂))
          map_smul' := fun w m => by
            have h := f.toLinearMap.map_smul' w m
            change c • asAcrisU (f.toLinearMap (w • m)) =
              Acris.ofWitt (p := p) ι w * (c • asAcrisU (f.toLinearMap m))
            change asAcrisU (f.toLinearMap (w • m)) =
              Acris.ofWitt (p := p) ι w * asAcrisU (f.toLinearMap m) at h
            rw [h, Algebra.smul_def, Algebra.smul_def]
            ring }
      map_fil := fun r hr => by
        rintro _ ⟨m, hm, rfl⟩
        change c • asAcrisU (f.toLinearMap m) ∈ Acris.pdFil (p := p) r
        rw [Algebra.smul_def]
        exact Ideal.mul_mem_left _ _ (f.map_fil r hr ⟨m, hm, rfl⟩)
      comm_divFrob := fun r hr m => by
        have hfx : asAcrisU (f.toLinearMap m.1) ∈ Acris.pdFil (p := p) r :=
          f.map_fil r hr ⟨m.1, m.2, rfl⟩
        have hcfx : c • asAcrisU (f.toLinearMap m.1) ∈ Acris.pdFil (p := p) r := by
          rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ hfx
        change c • asAcrisU (f.toLinearMap (M.divFrob r m)) =
          Acris.divFrob (p := p) r hr ⟨c • asAcrisU (f.toLinearMap m.1), hcfx⟩
        have hsub : (⟨c • asAcrisU (f.toLinearMap m.1), hcfx⟩ : Acris.pdFil (p := p) r) =
            c • ⟨asAcrisU (f.toLinearMap m.1), hfx⟩ := Subtype.ext rfl
        rw [hsub, map_smul]
        exact congrArg (c • ·) (f.comm_divFrob r hr m) }
  one_smul f := TcrisHom.ext fun m => one_smul ℤ_[p] (asAcrisU (f.toLinearMap m))
  mul_smul c₁ c₂ f := TcrisHom.ext fun m => mul_smul c₁ c₂ (asAcrisU (f.toLinearMap m))
  smul_zero c := TcrisHom.ext fun m => by
    change c • (0 : Acris (p := p)) = 0
    exact smul_zero c
  smul_add c f₁ f₂ := TcrisHom.ext fun m => smul_add c (asAcrisU (f₁.toLinearMap m)) (asAcrisU (f₂.toLinearMap m))
  add_smul c₁ c₂ f := TcrisHom.ext fun m => add_smul c₁ c₂ (asAcrisU (f.toLinearMap m))
  zero_smul f := TcrisHom.ext fun m => zero_smul ℤ_[p] (asAcrisU (f.toLinearMap m))

@[simp]
lemma TcrisHom.smul_acrisUnram_apply
    (M : FLModule (WittVector p k) (wittFrob p k) p) (c : ℤ_[p])
    (f : TcrisHom M (AcrisUnramTarget (p := p) ι ψ hfix)) (m : M.Carrier) :
    ((c • f).toLinearMap m) = c • asAcrisU (f.toLinearMap m) := rfl

/-- `ℤ_[p]`-module structure on `TcrisHom M (AcrisModUnramTarget.ofWitt ι n ψ hfix)`. -/
instance TcrisHom.instModuleZpAcrisModUnramOfWitt
    (M : FLModule (WittVector p k) (wittFrob p k) p) (n : ℕ) :
    Module ℤ_[p] (TcrisHom M (AcrisModUnramTarget.ofWitt (p := p) ι n ψ hfix)) where
  smul c f :=
    { toLinearMap :=
        { toFun := fun m => c • asAcrisModU n (f.toLinearMap m)
          map_add' := fun m₁ m₂ => by
            change c • asAcrisModU n (f.toLinearMap (m₁ + m₂)) =
              c • asAcrisModU n (f.toLinearMap m₁) + c • asAcrisModU n (f.toLinearMap m₂)
            rw [map_add]
            exact smul_add c (asAcrisModU n (f.toLinearMap m₁)) (asAcrisModU n (f.toLinearMap m₂))
          map_smul' := fun w m => by
            have h := f.toLinearMap.map_smul' w m
            change c • asAcrisModU n (f.toLinearMap (w • m)) =
              AcrisMod.ofWittMod (p := p) ι n (@WittMod.mk p ⟨hp.out⟩ k _ n w) *
                (c • asAcrisModU n (f.toLinearMap m))
            change asAcrisModU n (f.toLinearMap (w • m)) =
              AcrisMod.ofWittMod (p := p) ι n (@WittMod.mk p ⟨hp.out⟩ k _ n w) *
                asAcrisModU n (f.toLinearMap m) at h
            rw [h, Algebra.smul_def, Algebra.smul_def]
            ring }
      map_fil := fun r hr => by
        rintro _ ⟨m, hm, rfl⟩
        change c • asAcrisModU n (f.toLinearMap m) ∈ AcrisMod.fil (p := p) n r
        rw [Algebra.smul_def]
        exact Ideal.mul_mem_left _ _ (f.map_fil r hr ⟨m, hm, rfl⟩)
      comm_divFrob := fun r hr m => by
        have hfx : asAcrisModU n (f.toLinearMap m.1) ∈ AcrisMod.fil (p := p) n r :=
          f.map_fil r hr ⟨m.1, m.2, rfl⟩
        have hcfx : c • asAcrisModU n (f.toLinearMap m.1) ∈ AcrisMod.fil (p := p) n r := by
          rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ hfx
        change c • asAcrisModU n (f.toLinearMap (M.divFrob r m)) =
          AcrisMod.divFrob (p := p) n r hr ⟨c • asAcrisModU n (f.toLinearMap m.1), hcfx⟩
        have hsub : (⟨c • asAcrisModU n (f.toLinearMap m.1), hcfx⟩ :
            (AcrisMod.fil (p := p) n r).restrictScalars ℤ_[p]) =
            c • ⟨asAcrisModU n (f.toLinearMap m.1), hfx⟩ := Subtype.ext rfl
        rw [hsub, map_smul]
        exact congrArg (c • ·) (f.comm_divFrob r hr m) }
  one_smul f := TcrisHom.ext fun m => one_smul ℤ_[p] (asAcrisModU n (f.toLinearMap m))
  mul_smul c₁ c₂ f := TcrisHom.ext fun m => mul_smul c₁ c₂ (asAcrisModU n (f.toLinearMap m))
  smul_zero c := TcrisHom.ext fun m => by
    change c • (0 : AcrisMod (p := p) n) = 0
    exact smul_zero c
  smul_add c f₁ f₂ := TcrisHom.ext fun m =>
    smul_add c (asAcrisModU n (f₁.toLinearMap m)) (asAcrisModU n (f₂.toLinearMap m))
  add_smul c₁ c₂ f := TcrisHom.ext fun m => add_smul c₁ c₂ (asAcrisModU n (f.toLinearMap m))
  zero_smul f := TcrisHom.ext fun m => zero_smul ℤ_[p] (asAcrisModU n (f.toLinearMap m))

@[simp]
lemma TcrisHom.smul_acrisModUnramOfWitt_apply
    (M : FLModule (WittVector p k) (wittFrob p k) p) (n : ℕ) (c : ℤ_[p])
    (f : TcrisHom M (AcrisModUnramTarget.ofWitt (p := p) ι n ψ hfix)) (m : M.Carrier) :
    ((c • f).toLinearMap m) = c • asAcrisModU n (f.toLinearMap m) := rfl

/-- `ℤ_[p]`-module structure on `TcrisHom N (AcrisModUnramTarget ι n ψ hfix)`. -/
instance TcrisHom.instModuleZpAcrisModUnram
    (n : ℕ)
    (N : FLModule (@WittMod p ⟨hp.out⟩ k _ n) (@WittMod.frob p ⟨hp.out⟩ k _ _ n) p) :
    Module ℤ_[p] (TcrisHom N (AcrisModUnramTarget (p := p) ι n ψ hfix)) where
  smul c f :=
    { toLinearMap :=
        { toFun := fun m => c • asAcrisModUnram n (f.toLinearMap m)
          map_add' := fun m₁ m₂ => by
            change c • asAcrisModUnram n (f.toLinearMap (m₁ + m₂)) =
              c • asAcrisModUnram n (f.toLinearMap m₁) + c • asAcrisModUnram n (f.toLinearMap m₂)
            rw [map_add]
            exact smul_add c (asAcrisModUnram n (f.toLinearMap m₁)) (asAcrisModUnram n (f.toLinearMap m₂))
          map_smul' := fun w m => by
            have h := f.toLinearMap.map_smul' w m
            change c • asAcrisModUnram n (f.toLinearMap (w • m)) =
              AcrisMod.ofWittMod (p := p) ι n w * (c • asAcrisModUnram n (f.toLinearMap m))
            change asAcrisModUnram n (f.toLinearMap (w • m)) =
              AcrisMod.ofWittMod (p := p) ι n w * asAcrisModUnram n (f.toLinearMap m) at h
            rw [h, Algebra.smul_def, Algebra.smul_def]
            ring }
      map_fil := fun r hr => by
        rintro _ ⟨m, hm, rfl⟩
        change c • asAcrisModUnram n (f.toLinearMap m) ∈ AcrisMod.fil (p := p) n r
        rw [Algebra.smul_def]
        exact Ideal.mul_mem_left _ _ (f.map_fil r hr ⟨m, hm, rfl⟩)
      comm_divFrob := fun r hr m => by
        have hfx : asAcrisModUnram n (f.toLinearMap m.1) ∈ AcrisMod.fil (p := p) n r :=
          f.map_fil r hr ⟨m.1, m.2, rfl⟩
        have hcfx : c • asAcrisModUnram n (f.toLinearMap m.1) ∈ AcrisMod.fil (p := p) n r := by
          rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ hfx
        change c • asAcrisModUnram n (f.toLinearMap (N.divFrob r m)) =
          AcrisMod.divFrob (p := p) n r hr ⟨c • asAcrisModUnram n (f.toLinearMap m.1), hcfx⟩
        have hsub : (⟨c • asAcrisModUnram n (f.toLinearMap m.1), hcfx⟩ :
            (AcrisMod.fil (p := p) n r).restrictScalars ℤ_[p]) =
            c • ⟨asAcrisModUnram n (f.toLinearMap m.1), hfx⟩ := Subtype.ext rfl
        rw [hsub, map_smul]
        exact congrArg (c • ·) (f.comm_divFrob r hr m) }
  one_smul f := TcrisHom.ext fun m => one_smul ℤ_[p] (asAcrisModUnram n (f.toLinearMap m))
  mul_smul c₁ c₂ f := TcrisHom.ext fun m => mul_smul c₁ c₂ (asAcrisModUnram n (f.toLinearMap m))
  smul_zero c := TcrisHom.ext fun m => by
    change c • (0 : AcrisMod (p := p) n) = 0
    exact smul_zero c
  smul_add c f₁ f₂ := TcrisHom.ext fun m =>
    smul_add c (asAcrisModUnram n (f₁.toLinearMap m)) (asAcrisModUnram n (f₂.toLinearMap m))
  add_smul c₁ c₂ f := TcrisHom.ext fun m => add_smul c₁ c₂ (asAcrisModUnram n (f.toLinearMap m))
  zero_smul f := TcrisHom.ext fun m => zero_smul ℤ_[p] (asAcrisModUnram n (f.toLinearMap m))

/-- `Γ`-representation `T_cris^*(M, A_cris)` over `ℤ_[p]` for an unramified `W(k)`-FL module `M`. -/
def TcrisHom.repUnram
    (M : FLModule (WittVector p k) (wittFrob p k) p) :
    Representation ℤ_[p] Γ (TcrisHom M (AcrisUnramTarget (p := p) ι ψ hfix)) where
  toFun g :=
    { toFun := TcrisHom.galAction M (AcrisUnramTarget (p := p) ι ψ hfix) g
      map_add' := fun f₁ f₂ => TcrisHom.ext fun m =>
        map_add (Acris.galAct (p := p) (ψ g)) (asAcrisU (f₁.toLinearMap m)) (asAcrisU (f₂.toLinearMap m))
      map_smul' := fun c f => TcrisHom.ext fun m => by
        simp only [RingHom.id_apply]
        change Acris.galAct (p := p) (ψ g) (asAcrisU ((c • f).toLinearMap m)) =
          asAcrisU ((c • TcrisHom.galAction M (AcrisUnramTarget (p := p) ι ψ hfix) g f).toLinearMap m)
        rw [TcrisHom.smul_acrisUnram_apply, TcrisHom.smul_acrisUnram_apply]
        exact map_smul (Acris.galAct (p := p) (ψ g)) c (asAcrisU (f.toLinearMap m)) }
  map_one' := LinearMap.ext fun f => TcrisHom.galAction_one M _ f
  map_mul' g₁ g₂ := LinearMap.ext fun f => TcrisHom.galAction_mul M _ g₁ g₂ f

end ZpModuleInstances

/-! ### Mod-`p^n` Reduction of a `p`-Saturated `W(k)`-FL Module -/

section ModPowWitt

variable {k : Type*} [CommRing k] [CharP k p]

/-- For any `p`-saturated `FLModule` over `(O, σ, p)`, `M.fil i ⊓ (p^n) • ⊤ = (p^n) • M.fil i`. -/
lemma FLModule.fil_inf_p_pow_eq_general {O : Type*} [CommRing O] {σ : O →+* O} {p : ℕ}
    (M : FLModule O σ p)
    (hsat_p : ∀ (i : ℕ) (x : M.Carrier), (p : O) • x ∈ M.fil i → x ∈ M.fil i)
    (i n : ℕ) :
    M.fil i ⊓ (Ideal.span {(p : O) ^ n} • (⊤ : Submodule O M.Carrier)) =
      Ideal.span {(p : O) ^ n} • M.fil i := by
  have hsat_pow : ∀ (m : ℕ) (x : M.Carrier), ((p : O) ^ m) • x ∈ M.fil i → x ∈ M.fil i := by
    intro m
    induction m with
    | zero => intro x hx; simpa using hx
    | succ m ih =>
      intro x hx
      apply ih
      apply hsat_p i
      rwa [← mul_smul, ← _root_.pow_succ']
  have hmem_span_smul : ∀ (N : Submodule O M.Carrier) (x : M.Carrier),
      x ∈ Ideal.span {(p : O) ^ n} • N ↔ ∃ y ∈ N, ((p : O) ^ n) • y = x := by
    intro N x
    constructor
    · intro hx
      refine Submodule.smul_induction_on hx ?_ ?_
      · intro a ha y hy
        rcases Ideal.mem_span_singleton.mp ha with ⟨c, rfl⟩
        exact ⟨c • y, N.smul_mem c hy, by rw [mul_comm, mul_smul, smul_comm]⟩
      · rintro _ _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, rfl⟩
        exact ⟨y₁ + y₂, N.add_mem hy₁ hy₂, smul_add _ y₁ y₂⟩
    · rintro ⟨y, hy, rfl⟩
      exact Submodule.smul_mem_smul (Ideal.subset_span rfl) hy
  apply le_antisymm
  · rintro x ⟨hx_fil, hx_pn⟩
    rcases (hmem_span_smul ⊤ x).mp hx_pn with ⟨y, -, rfl⟩
    exact (hmem_span_smul (M.fil i) _).mpr ⟨y, hsat_pow n y hx_fil, rfl⟩
  · intro x hx
    rcases (hmem_span_smul (M.fil i) x).mp hx with ⟨y, hy, rfl⟩
    exact ⟨Submodule.smul_mem _ _ hy, (hmem_span_smul ⊤ _).mpr ⟨y, trivial, rfl⟩⟩

/-- **Mod-`p^n` Reduction of a `p`-Saturated `W(k)`-FL Module:**
Reduces `M : FLModule (WittVector p k) (wittFrob p k) p` to
`M / p^n M : FLModule (WittMod p k n) (WittMod.frob p k n) p`. -/
def FLModule.modPowWitt
    (M : FLModule (WittVector p k) (wittFrob p k) p)
    (hsat_p : ∀ (i : ℕ) (x : M.Carrier), (p : WittVector p k) • x ∈ M.fil i → x ∈ M.fil i)
    (n : ℕ) :
    FLModule (@WittMod p ⟨hp.out⟩ k _ n) (@WittMod.frob p ⟨hp.out⟩ k _ _ n) p := by
  letI : Fact p.Prime := ⟨hp.out⟩
  let O := WittVector p k
  let σ : O →+* O := wittFrob p k
  let I : Ideal O := Ideal.span {(p : O) ^ n}
  let Q := M.Carrier ⧸ (I • (⊤ : Submodule O M.Carrier))
  let mkQ : M.Carrier →ₗ[O] Q := Submodule.mkQ (I • (⊤ : Submodule O M.Carrier))
  let filQ : ℕ → Submodule (WittMod p k n) Q := fun i =>
    { carrier := (Submodule.map mkQ (M.fil i) : Set Q)
      add_mem' := fun ha hb => Submodule.add_mem _ ha hb
      zero_mem' := Submodule.zero_mem _
      smul_mem' := fun c _ h => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
        exact Submodule.smul_mem (Submodule.map mkQ (M.fil i)) a h }
  have hmem_filQ : ∀ i (q : Q), q ∈ filQ i ↔ ∃ x : M.Carrier, x ∈ M.fil i ∧ mkQ x = q :=
    fun i q => Iff.rfl
  have hwell : ∀ i {x₁ x₂ : M.Carrier} (hx₁ : x₁ ∈ M.fil i) (hx₂ : x₂ ∈ M.fil i),
      mkQ x₁ = mkQ x₂ → mkQ (M.divFrob i ⟨x₁, hx₁⟩) = mkQ (M.divFrob i ⟨x₂, hx₂⟩) := by
    intro i x₁ x₂ hx₁ hx₂ heq
    have hdiff : x₁ - x₂ ∈ I • (⊤ : Submodule O M.Carrier) :=
      (Submodule.Quotient.eq _).mp heq
    have hinf : x₁ - x₂ ∈ I • M.fil i := by
      rw [← M.fil_inf_p_pow_eq_general hsat_p i n]
      exact ⟨Submodule.sub_mem _ hx₁ hx₂, hdiff⟩
    have hex : ∃ y ∈ M.fil i, ((p : O) ^ n) • y = x₁ - x₂ := by
      refine Submodule.smul_induction_on hinf ?_ ?_
      · intro a ha y hy
        rcases Ideal.mem_span_singleton.mp ha with ⟨c, rfl⟩
        exact ⟨c • y, Submodule.smul_mem _ c hy, by rw [mul_comm, mul_smul, smul_comm]⟩
      · rintro _ _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, rfl⟩
        exact ⟨y₁ + y₂, Submodule.add_mem _ hy₁ hy₂, smul_add _ y₁ y₂⟩
    rcases hex with ⟨y, hy, hy_eq⟩
    have hsub : (⟨x₁, hx₁⟩ : M.fil i) - ⟨x₂, hx₂⟩ = ((p : O) ^ n) • (⟨y, hy⟩ : M.fil i) :=
      Subtype.ext hy_eq.symm
    have hfd : M.divFrob i ⟨x₁, hx₁⟩ - M.divFrob i ⟨x₂, hx₂⟩ =
        ((p : O) ^ n) • M.divFrob i ⟨y, hy⟩ := by
      rw [← map_sub, hsub, map_smulₛₗ, map_pow, map_natCast]
    change Submodule.Quotient.mk (M.divFrob i ⟨x₁, hx₁⟩) = Submodule.Quotient.mk (M.divFrob i ⟨x₂, hx₂⟩)
    rw [Submodule.Quotient.eq, hfd]
    exact Submodule.smul_mem_smul (Ideal.subset_span rfl) trivial
  let divFrobVal : ∀ (i : ℕ) (q : Q), q ∈ filQ i → Q := fun i q hq =>
    let h := (hmem_filQ i q).mp hq
    mkQ (M.divFrob i ⟨h.choose, h.choose_spec.1⟩)
  have hdivVal_eq_mk : ∀ (i : ℕ) {q : Q} (hq : q ∈ filQ i) {x : M.Carrier} (hx : x ∈ M.fil i),
      mkQ x = q → divFrobVal i q hq = mkQ (M.divFrob i ⟨x, hx⟩) := fun i q hq x hx hxq =>
    hwell i ((hmem_filQ i q).mp hq).choose_spec.1 hx
      (((hmem_filQ i q).mp hq).choose_spec.2.trans hxq.symm)
  exact
    { Carrier := Q
      fil := filQ
      fil_zero := by
        ext q
        simp only [Submodule.mem_top, iff_true]
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
        exact ⟨x, M.fil_zero.symm ▸ trivial, rfl⟩
      fil_top := by
        ext q
        simp only [Submodule.mem_bot]
        constructor
        · rintro ⟨x, hx, rfl⟩
          have hx0 : x ∈ (⊥ : Submodule O M.Carrier) := M.fil_top ▸ hx
          rw [Submodule.mem_bot] at hx0
          rw [hx0, map_zero]
        · rintro rfl
          exact ⟨0, Submodule.zero_mem _, map_zero _⟩
      fil_antitone := fun i j hij q hq => by
        rcases hq with ⟨x, hx, rfl⟩
        exact ⟨x, M.fil_antitone hij hx, rfl⟩
      divFrob := fun i =>
        { toFun := fun q => divFrobVal i q.1 q.2
          map_add' := fun q₁ q₂ => by
            obtain ⟨x₁, hx₁, hq₁⟩ := (hmem_filQ i q₁.1).mp q₁.2
            obtain ⟨x₂, hx₂, hq₂⟩ := (hmem_filQ i q₂.1).mp q₂.2
            have h12 : mkQ (x₁ + x₂) = (q₁ + q₂).1 := by rw [map_add, hq₁, hq₂]; rfl
            rw [hdivVal_eq_mk i (q₁ + q₂).2 (Submodule.add_mem _ hx₁ hx₂) h12,
              hdivVal_eq_mk i q₁.2 hx₁ hq₁, hdivVal_eq_mk i q₂.2 hx₂ hq₂, ← map_add]
            exact congrArg mkQ (map_add (M.divFrob i) ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩)
          map_smul' := fun c q => by
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
            obtain ⟨x, hx, hq⟩ := (hmem_filQ i q.1).mp q.2
            have hax : mkQ (a • x) = (Ideal.Quotient.mk I a • q).1 := by
              rw [map_smul, hq]; rfl
            rw [hdivVal_eq_mk i (Ideal.Quotient.mk I a • q).2 (Submodule.smul_mem _ a hx) hax,
              hdivVal_eq_mk i q.2 hx hq]
            have hfd : M.divFrob i ⟨a • x, Submodule.smul_mem _ a hx⟩ =
                σ a • M.divFrob i ⟨x, hx⟩ :=
              map_smulₛₗ (M.divFrob i) a ⟨x, hx⟩
            rw [hfd, map_smul]
            change WittMod.mk p k n (σ a) • mkQ (M.divFrob i ⟨x, hx⟩) =
              WittMod.frob p k n (WittMod.mk p k n a) • mkQ (M.divFrob i ⟨x, hx⟩)
            rw [WittMod.frob_mk] }
      divFrob_succ := fun i q => by
        obtain ⟨x, hx, hq⟩ := (hmem_filQ (i + 1) q.1).mp q.2
        have hq_i : q.1 ∈ filQ i := by
          rcases q.2 with ⟨y, hy, hyq⟩; exact ⟨y, M.fil_antitone (Nat.le_succ i) hy, hyq⟩
        change divFrobVal i q.1 hq_i = p • divFrobVal (i + 1) q.1 q.2
        rw [hdivVal_eq_mk i hq_i (M.fil_antitone (Nat.le_succ i) hx) hq,
          hdivVal_eq_mk (i + 1) q.2 hx hq, M.divFrob_succ i ⟨x, hx⟩, map_nsmul]
      span_range_divFrob := by
        rw [eq_top_iff]
        intro q _
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
        have hx : x ∈ Submodule.span O (⋃ i : Fin (p - 1), Set.range (M.divFrob i.1)) :=
          M.span_range_divFrob.ge Submodule.mem_top
        refine Submodule.span_induction
          (p := fun y _ => mkQ y ∈ Submodule.span (WittMod p k n)
            (⋃ i : Fin (p - 1), Set.range (fun z : filQ i.1 => divFrobVal i.1 z.1 z.2)))
          ?_ ?_ ?_ ?_ hx
        · rintro _ ⟨_, ⟨i, rfl⟩, ⟨z, rfl⟩⟩
          refine Submodule.subset_span ?_
          refine ⟨_, ⟨i, rfl⟩, ⟨⟨mkQ z.1, ⟨z.1, z.2, rfl⟩⟩, ?_⟩⟩
          exact hdivVal_eq_mk i.1 ⟨z.1, z.2, rfl⟩ z.2 rfl
        · rw [map_zero]; exact Submodule.zero_mem _
        · intro a b _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
        · intro a b _ hb
          rw [map_smul]
          exact Submodule.smul_mem _ (Ideal.Quotient.mk I a) hb }

/-- Evaluation of `(M.modPowWitt hsat_p n).divFrob r` on a lifted element `m ∈ M.fil r`. -/
lemma FLModule.modPowWitt_divFrob_mk
    (M : FLModule (WittVector p k) (wittFrob p k) p)
    (hsat_p : ∀ (i : ℕ) (x : M.Carrier), (p : WittVector p k) • x ∈ M.fil i → x ∈ M.fil i)
    (n r : ℕ) (m : M.Carrier) (hm : m ∈ M.fil r)
    (q : (M.modPowWitt hsat_p n).fil r)
    (hq : Submodule.mkQ (Ideal.span {(p : WittVector p k) ^ n} • (⊤ : Submodule (WittVector p k) M.Carrier)) m = q.1) :
    (M.modPowWitt hsat_p n).divFrob r q =
      Submodule.mkQ (Ideal.span {(p : WittVector p k) ^ n} • (⊤ : Submodule (WittVector p k) M.Carrier))
        (M.divFrob r ⟨m, hm⟩) := by
  let I : Ideal (WittVector p k) := Ideal.span {(p : WittVector p k) ^ n}
  have hchoose : ∃ x : M.Carrier, x ∈ M.fil r ∧
      Submodule.mkQ (I • (⊤ : Submodule (WittVector p k) M.Carrier)) x = q.1 := q.2
  have hdiff : hchoose.choose - m ∈ I • (⊤ : Submodule (WittVector p k) M.Carrier) :=
    (Submodule.Quotient.eq _).mp (hchoose.choose_spec.2.trans hq.symm)
  have hinf : hchoose.choose - m ∈ I • M.fil r := by
    rw [← M.fil_inf_p_pow_eq_general hsat_p r n]
    exact ⟨Submodule.sub_mem _ hchoose.choose_spec.1 hm, hdiff⟩
  have hex : ∃ y ∈ M.fil r, ((p : WittVector p k) ^ n) • y = hchoose.choose - m := by
    refine Submodule.smul_induction_on hinf ?_ ?_
    · intro a ha y hy
      rcases Ideal.mem_span_singleton.mp ha with ⟨c, rfl⟩
      exact ⟨c • y, Submodule.smul_mem _ c hy, by rw [mul_comm, mul_smul, smul_comm]⟩
    · rintro _ _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, rfl⟩
      exact ⟨y₁ + y₂, Submodule.add_mem _ hy₁ hy₂, smul_add _ y₁ y₂⟩
  rcases hex with ⟨y, hy, hy_eq⟩
  have hsub : (⟨hchoose.choose, hchoose.choose_spec.1⟩ : M.fil r) - ⟨m, hm⟩ =
      ((p : WittVector p k) ^ n) • (⟨y, hy⟩ : M.fil r) := Subtype.ext hy_eq.symm
  have hfd : M.divFrob r ⟨hchoose.choose, hchoose.choose_spec.1⟩ - M.divFrob r ⟨m, hm⟩ =
      ((p : WittVector p k) ^ n) • M.divFrob r ⟨y, hy⟩ := by
    rw [← map_sub, hsub, map_smulₛₗ, map_pow, map_natCast]
  change Submodule.Quotient.mk (M.divFrob r ⟨hchoose.choose, hchoose.choose_spec.1⟩) =
    Submodule.Quotient.mk (M.divFrob r ⟨m, hm⟩)
  rw [Submodule.Quotient.eq, hfd]
  exact Submodule.smul_mem_smul (Ideal.subset_span rfl) trivial

/-- Canonical `ℤ_[p]`-linear equivalence between
`TcrisHom (M.modPowWitt hsat_p n) (AcrisModUnramTarget ι n ψ hfix)` and
`TcrisHom M (AcrisModUnramTarget.ofWitt ι n ψ hfix)`. -/
def TcrisHom.modPowWittEquiv
    (ι : k →+* OFlat (p := p))
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p)
    (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (M : FLModule (WittVector p k) (wittFrob p k) p)
    (hsat_p : ∀ (i : ℕ) (x : M.Carrier), (p : WittVector p k) • x ∈ M.fil i → x ∈ M.fil i)
    (n : ℕ) :
    TcrisHom (M.modPowWitt hsat_p n) (AcrisModUnramTarget (p := p) ι n ψ hfix) ≃ₗ[ℤ_[p]]
      TcrisHom M (AcrisModUnramTarget.ofWitt (p := p) ι n ψ hfix) := by
  letI : Fact p.Prime := ⟨hp.out⟩
  let I : Ideal (WittVector p k) := Ideal.span {(p : WittVector p k) ^ n}
  let mkQ : M.Carrier →ₗ[WittVector p k] (M.Carrier ⧸ (I • (⊤ : Submodule (WittVector p k) M.Carrier))) :=
    Submodule.mkQ (I • (⊤ : Submodule (WittVector p k) M.Carrier))
  let toFun : TcrisHom (M.modPowWitt hsat_p n) (AcrisModUnramTarget (p := p) ι n ψ hfix) →
      TcrisHom M (AcrisModUnramTarget.ofWitt (p := p) ι n ψ hfix) := fun f =>
    { toLinearMap :=
        { toFun := fun m => f.toLinearMap (mkQ m)
          map_add' := fun m₁ m₂ => by
            change asAcrisModUnram n (f.toLinearMap (mkQ (m₁ + m₂))) =
              asAcrisModUnram n (f.toLinearMap (mkQ m₁)) + asAcrisModUnram n (f.toLinearMap (mkQ m₂))
            rw [map_add]
            exact map_add f.toLinearMap (mkQ m₁) (mkQ m₂)
          map_smul' := fun w m => by
            change asAcrisModUnram n (f.toLinearMap (mkQ (w • m))) =
              AcrisMod.ofWittMod (p := p) ι n (WittMod.mk p k n w) * asAcrisModUnram n (f.toLinearMap (mkQ m))
            have hmk : mkQ (w • m) = (WittMod.mk p k n w) • (mkQ m : (M.modPowWitt hsat_p n).Carrier) := rfl
            rw [hmk]
            exact f.toLinearMap.map_smul' (WittMod.mk p k n w) (mkQ m) }
      map_fil := fun r hr => by
        rintro _ ⟨m, hm, rfl⟩
        exact f.map_fil r hr ⟨mkQ m, ⟨m, hm, rfl⟩, rfl⟩
      comm_divFrob := fun r hr m => by
        change asAcrisModUnram n (f.toLinearMap (mkQ (M.divFrob r m))) =
          AcrisMod.divFrob (p := p) n r hr ⟨asAcrisModUnram n (f.toLinearMap (mkQ m.1)), _⟩
        rw [← FLModule.modPowWitt_divFrob_mk M hsat_p n r m.1 m.2 ⟨mkQ m.1, ⟨m.1, m.2, rfl⟩⟩ rfl]
        exact f.comm_divFrob r hr ⟨mkQ m.1, ⟨m.1, m.2, rfl⟩⟩ }
  let invFun : TcrisHom M (AcrisModUnramTarget.ofWitt (p := p) ι n ψ hfix) →
      TcrisHom (M.modPowWitt hsat_p n) (AcrisModUnramTarget (p := p) ι n ψ hfix) := fun g =>
    have hker : I • (⊤ : Submodule (WittVector p k) M.Carrier) ≤ LinearMap.ker g.toLinearMap := by
      rw [Submodule.smul_le]
      intro a ha m _
      rcases Ideal.mem_span_singleton.mp ha with ⟨c, rfl⟩
      rw [LinearMap.mem_ker]
      have hsm : asAcrisModU n (g.toLinearMap (((p : WittVector p k) ^ n * c) • m)) =
          AcrisMod.ofWittMod (p := p) ι n (WittMod.mk p k n ((p : WittVector p k) ^ n * c)) *
            asAcrisModU n (g.toLinearMap m) := g.toLinearMap.map_smul' _ m
      change asAcrisModU n (g.toLinearMap (((p : WittVector p k) ^ n * c) • m)) = 0
      rw [hsm]
      have h0 : WittMod.mk p k n ((p : WittVector p k) ^ n * c) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right c _ (Ideal.subset_span rfl))
      rw [h0, map_zero, zero_mul]
    let gBar : (M.modPowWitt hsat_p n).Carrier →ₗ[WittMod p k n]
        (AcrisModUnramTarget (p := p) ι n ψ hfix).Carrier :=
      { toFun := Submodule.liftQ (I • (⊤ : Submodule (WittVector p k) M.Carrier)) g.toLinearMap hker
        map_add' := map_add _
        map_smul' := fun c q => by
          obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective c
          obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ q
          change asAcrisModU n (g.toLinearMap (w • m)) =
            AcrisMod.ofWittMod (p := p) ι n (WittMod.mk p k n w) * asAcrisModU n (g.toLinearMap m)
          exact g.toLinearMap.map_smul' w m }
    { toLinearMap := gBar
      map_fil := fun r hr => by
        rintro _ ⟨q, ⟨m, hm, rfl⟩, rfl⟩
        exact g.map_fil r hr ⟨m, hm, rfl⟩
      comm_divFrob := fun r hr q => by
        rcases q.2 with ⟨m, hm, hmq⟩
        have hdiv : (M.modPowWitt hsat_p n).divFrob r q = mkQ (M.divFrob r ⟨m, hm⟩) :=
          FLModule.modPowWitt_divFrob_mk M hsat_p n r m hm q hmq
        have h1 : gBar ((M.modPowWitt hsat_p n).divFrob r q) = g.toLinearMap (M.divFrob r ⟨m, hm⟩) :=
          congrArg gBar hdiv
        have h2' : (⟨asAcrisModUnram n (gBar q.1),
            (by rintro _ ⟨q', ⟨m', hm', rfl⟩, rfl⟩; exact g.map_fil r hr ⟨m', hm', rfl⟩ :
              Submodule.map gBar ((M.modPowWitt hsat_p n).fil r) ≤
                (AcrisModUnramTarget (p := p) ι n ψ hfix).fil r) ⟨q.1, q.2, rfl⟩⟩ :
            (AcrisMod.fil (p := p) n r).restrictScalars ℤ_[p]) =
            ⟨asAcrisModU n (g.toLinearMap m), g.map_fil r hr ⟨m, hm, rfl⟩⟩ :=
          Subtype.ext (congrArg (fun z => asAcrisModUnram n (gBar z)) hmq.symm)
        exact h1.trans ((g.comm_divFrob r hr ⟨m, hm⟩).trans
          (congrArg (AcrisMod.divFrob (p := p) n r hr) h2'.symm)) }
  exact
    { toFun := toFun
      invFun := invFun
      map_add' := fun _ _ => TcrisHom.ext fun _ => rfl
      map_smul' := fun c f => TcrisHom.ext fun m => by
        change asAcrisModUnram n ((c • f).toLinearMap (mkQ m)) =
          asAcrisModU n ((c • toFun f).toLinearMap m)
        rw [TcrisHom.smul_acrisModUnramOfWitt_apply]; rfl
      left_inv := fun f => TcrisHom.ext fun q => by
        obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ q
        rfl
      right_inv := fun g => TcrisHom.ext fun _ => rfl }

end ModPowWitt

/-! ### Transition Maps, Reduction Maps, Inverse Limit, and `p`-Adic Completeness -/

section InvLimUnram

variable {k : Type*} [CommRing k] [CharP k p]
variable (ι : k →+* OFlat (p := p))
variable {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p)
variable (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)

/-- Transition map `T_cris^*(M, A_cris / p^n) →ₗ[ℤ_[p]] T_cris^*(M, A_cris / p^m)` for `m ≤ n`. -/
def TcrisHom.projAcrisModUnram
    (M : FLModule (WittVector p k) (wittFrob p k) p)
    {m n : ℕ} (h : m ≤ n) :
    TcrisHom M (AcrisModUnramTarget.ofWitt (p := p) ι n ψ hfix) →ₗ[ℤ_[p]]
      TcrisHom M (AcrisModUnramTarget.ofWitt (p := p) ι m ψ hfix) where
  toFun f :=
    { toLinearMap :=
        { toFun := fun x => AcrisMod.proj (p := p) h (asAcrisModU n (f.toLinearMap x))
          map_add' := fun x₁ x₂ => by
            change AcrisMod.proj (p := p) h (asAcrisModU n (f.toLinearMap (x₁ + x₂))) =
              AcrisMod.proj (p := p) h (asAcrisModU n (f.toLinearMap x₁)) +
              AcrisMod.proj (p := p) h (asAcrisModU n (f.toLinearMap x₂))
            rw [map_add]
            exact map_add (AcrisMod.proj (p := p) h) (asAcrisModU n (f.toLinearMap x₁)) (asAcrisModU n (f.toLinearMap x₂))
          map_smul' := fun w x => by
            have hsm := f.toLinearMap.map_smul' w x
            change AcrisMod.proj (p := p) h (asAcrisModU n (f.toLinearMap (w • x))) =
              AcrisMod.ofWittMod (p := p) ι m (@WittMod.mk p ⟨hp.out⟩ k _ m w) *
                AcrisMod.proj (p := p) h (asAcrisModU n (f.toLinearMap x))
            change asAcrisModU n (f.toLinearMap (w • x)) =
              AcrisMod.ofWittMod (p := p) ι n (@WittMod.mk p ⟨hp.out⟩ k _ n w) *
                asAcrisModU n (f.toLinearMap x) at hsm
            rw [hsm, map_mul, AcrisMod.ofWittMod_mk, AcrisMod.ofWittMod_mk, AcrisMod.proj_mk] }
      map_fil := fun r hr => by
        rintro _ ⟨x, hx, rfl⟩
        exact AcrisMod.proj_mem_fil (p := p) h r (f.map_fil r hr ⟨x, hx, rfl⟩)
      comm_divFrob := fun r hr x => by
        change AcrisMod.proj (p := p) h (asAcrisModU n (f.toLinearMap (M.divFrob r x))) =
          AcrisMod.divFrob (p := p) m r hr ⟨AcrisMod.proj (p := p) h (asAcrisModU n (f.toLinearMap x.1)), _⟩
        have hc := f.comm_divFrob r hr x
        exact (congrArg (AcrisMod.proj (p := p) h) hc).trans
          (AcrisMod.proj_divFrob (p := p) h r hr ⟨asAcrisModU n (f.toLinearMap x.1), f.map_fil r hr ⟨x.1, x.2, rfl⟩⟩) }
  map_add' _ _ := TcrisHom.ext fun x => map_add (AcrisMod.proj (p := p) h) _ _
  map_smul' c f := TcrisHom.ext fun x => by
    change AcrisMod.proj (p := p) h (asAcrisModU n ((c • f).toLinearMap x)) =
      c • AcrisMod.proj (p := p) h (asAcrisModU n (f.toLinearMap x))
    rw [TcrisHom.smul_acrisModUnramOfWitt_apply]
    exact map_smul (AcrisMod.proj (p := p) h) c (asAcrisModU n (f.toLinearMap x))

@[simp]
lemma TcrisHom.projAcrisModUnram_apply
    (M : FLModule (WittVector p k) (wittFrob p k) p)
    {m n : ℕ} (h : m ≤ n)
    (f : TcrisHom M (AcrisModUnramTarget.ofWitt (p := p) ι n ψ hfix)) (x : M.Carrier) :
    ((TcrisHom.projAcrisModUnram (p := p) ι ψ hfix M h f).toLinearMap x) =
      AcrisMod.proj (p := p) h (asAcrisModU n (f.toLinearMap x)) := rfl

lemma TcrisHom.projAcrisModUnram_refl
    (M : FLModule (WittVector p k) (wittFrob p k) p)
    (n : ℕ) (f : TcrisHom M (AcrisModUnramTarget.ofWitt (p := p) ι n ψ hfix)) :
    TcrisHom.projAcrisModUnram (p := p) ι ψ hfix M (le_refl n) f = f := by
  ext x
  rw [TcrisHom.projAcrisModUnram_apply]
  exact AcrisMod.proj_refl (p := p) n (asAcrisModU n (f.toLinearMap x))

lemma TcrisHom.projAcrisModUnram_comp
    (M : FLModule (WittVector p k) (wittFrob p k) p)
    {l m n : ℕ} (hlm : l ≤ m) (hmn : m ≤ n)
    (f : TcrisHom M (AcrisModUnramTarget.ofWitt (p := p) ι n ψ hfix)) :
    TcrisHom.projAcrisModUnram (p := p) ι ψ hfix M hlm
        (TcrisHom.projAcrisModUnram (p := p) ι ψ hfix M hmn f) =
      TcrisHom.projAcrisModUnram (p := p) ι ψ hfix M (hlm.trans hmn) f := by
  ext x
  rw [TcrisHom.projAcrisModUnram_apply, TcrisHom.projAcrisModUnram_apply, TcrisHom.projAcrisModUnram_apply]
  exact AcrisMod.proj_comp (p := p) hlm hmn (asAcrisModU n (f.toLinearMap x))

/-- Mod-`p^n` reduction map `T_cris^*(M, A_cris) →ₗ[ℤ_[p]] T_cris^*(M, A_cris / p^n)`. -/
def TcrisHom.reduceAcrisToModUnram
    (M : FLModule (WittVector p k) (wittFrob p k) p) (n : ℕ) :
    TcrisHom M (AcrisUnramTarget (p := p) ι ψ hfix) →ₗ[ℤ_[p]]
      TcrisHom M (AcrisModUnramTarget.ofWitt (p := p) ι n ψ hfix) where
  toFun f :=
    { toLinearMap :=
        { toFun := fun x => AcrisMod.mk (p := p) n (asAcrisU (f.toLinearMap x))
          map_add' := fun x₁ x₂ => by
            change AcrisMod.mk (p := p) n (asAcrisU (f.toLinearMap (x₁ + x₂))) =
              AcrisMod.mk (p := p) n (asAcrisU (f.toLinearMap x₁)) +
              AcrisMod.mk (p := p) n (asAcrisU (f.toLinearMap x₂))
            rw [map_add]
            exact map_add (AcrisMod.mk (p := p) n) (asAcrisU (f.toLinearMap x₁)) (asAcrisU (f.toLinearMap x₂))
          map_smul' := fun w x => by
            have hsm := f.toLinearMap.map_smul' w x
            change AcrisMod.mk (p := p) n (asAcrisU (f.toLinearMap (w • x))) =
              AcrisMod.ofWittMod (p := p) ι n (@WittMod.mk p ⟨hp.out⟩ k _ n w) *
                AcrisMod.mk (p := p) n (asAcrisU (f.toLinearMap x))
            change asAcrisU (f.toLinearMap (w • x)) =
              Acris.ofWitt (p := p) ι w * asAcrisU (f.toLinearMap x) at hsm
            rw [hsm, map_mul, AcrisMod.ofWittMod_mk] }
      map_fil := fun r hr => by
        rintro _ ⟨x, hx, rfl⟩
        change AcrisMod.mk (p := p) n (asAcrisU (f.toLinearMap x)) ∈ AcrisMod.fil (p := p) n r
        exact Ideal.mem_map_of_mem (AcrisMod.mk (p := p) n).toRingHom (f.map_fil r hr ⟨x, hx, rfl⟩)
      comm_divFrob := fun r hr x => by
        change AcrisMod.mk (p := p) n (asAcrisU (f.toLinearMap (M.divFrob r x))) =
          AcrisMod.divFrob (p := p) n r hr ⟨AcrisMod.mk (p := p) n (asAcrisU (f.toLinearMap x.1)), _⟩
        have hc := f.comm_divFrob r hr x
        exact (congrArg (AcrisMod.mk (p := p) n) hc).trans
          (AcrisMod.divFrob_mk n r hr ⟨asAcrisU (f.toLinearMap x.1), f.map_fil r hr ⟨x.1, x.2, rfl⟩⟩).symm }
  map_add' _ _ := TcrisHom.ext fun x => map_add (AcrisMod.mk (p := p) n) _ _
  map_smul' c f := TcrisHom.ext fun x => by
    change AcrisMod.mk (p := p) n (asAcrisU ((c • f).toLinearMap x)) =
      c • AcrisMod.mk (p := p) n (asAcrisU (f.toLinearMap x))
    rw [TcrisHom.smul_acrisUnram_apply]
    exact map_smul (AcrisMod.mk (p := p) n) c (asAcrisU (f.toLinearMap x))

@[simp]
lemma TcrisHom.reduceAcrisToModUnram_apply
    (M : FLModule (WittVector p k) (wittFrob p k) p) (n : ℕ)
    (f : TcrisHom M (AcrisUnramTarget (p := p) ι ψ hfix)) (x : M.Carrier) :
    ((TcrisHom.reduceAcrisToModUnram (p := p) ι ψ hfix M n f).toLinearMap x) =
      AcrisMod.mk (p := p) n (asAcrisU (f.toLinearMap x)) := rfl

lemma TcrisHom.projAcrisModUnram_reduceAcrisToModUnram
    (M : FLModule (WittVector p k) (wittFrob p k) p)
    {m n : ℕ} (h : m ≤ n)
    (f : TcrisHom M (AcrisUnramTarget (p := p) ι ψ hfix)) :
    TcrisHom.projAcrisModUnram (p := p) ι ψ hfix M h
        (TcrisHom.reduceAcrisToModUnram (p := p) ι ψ hfix M n f) =
      TcrisHom.reduceAcrisToModUnram (p := p) ι ψ hfix M m f := by
  ext x
  rw [TcrisHom.projAcrisModUnram_apply, TcrisHom.reduceAcrisToModUnram_apply, TcrisHom.reduceAcrisToModUnram_apply]
  exact AcrisMod.proj_mk (p := p) h (asAcrisU (f.toLinearMap x))

/-- Inverse limit `varprojlim_n T_cris^*(M, A_cris / p^n)` for a `W(k)`-FL module `M`. -/
def TcrisInvLimUnram
    (M : FLModule (WittVector p k) (wittFrob p k) p) :
    Submodule ℤ_[p]
      (∀ n : ℕ, TcrisHom M (AcrisModUnramTarget.ofWitt (p := p) ι n ψ hfix)) where
  carrier := { s | ∀ (m n : ℕ) (h : m ≤ n),
    TcrisHom.projAcrisModUnram (p := p) ι ψ hfix M h (s n) = s m }
  add_mem' ha hb m n h := by simp [ha m n h, hb m n h]
  zero_mem' m n h := by simp
  smul_mem' c _ ha m n h := by simp [ha m n h]

/-- Canonical `ℤ_[p]`-linear map `T_cris^*(M, A_cris) →ₗ[ℤ_[p]] varprojlim_n T_cris^*(M, A_cris / p^n)`. -/
def TcrisHom.toInvLimUnram
    (M : FLModule (WittVector p k) (wittFrob p k) p) :
    TcrisHom M (AcrisUnramTarget (p := p) ι ψ hfix) →ₗ[ℤ_[p]]
      TcrisInvLimUnram (p := p) ι ψ hfix M where
  toFun f :=
    ⟨fun n => TcrisHom.reduceAcrisToModUnram (p := p) ι ψ hfix M n f,
      fun _ _ h => TcrisHom.projAcrisModUnram_reduceAcrisToModUnram (p := p) ι ψ hfix M h f⟩
  map_add' _ _ := Subtype.ext (funext fun n => map_add (TcrisHom.reduceAcrisToModUnram ι ψ hfix M n) _ _)
  map_smul' c _ := Subtype.ext (funext fun n => map_smul (TcrisHom.reduceAcrisToModUnram ι ψ hfix M n) c _)

/-- **Unramified Inverse-Limit Identification:**
`TcrisHom.toInvLimUnram M : T_cris^*(M, A_cris) → varprojlim_n T_cris^*(M, A_cris / p^n)` is bijective. -/
theorem TcrisHom.toInvLimUnram_bijective
    (M : FLModule (WittVector p k) (wittFrob p k) p) :
    Function.Bijective (TcrisHom.toInvLimUnram (p := p) ι ψ hfix M) := by
  constructor
  · intro f₁ f₂ h
    ext m
    apply Acris.eq_of_mk_eq_forall
    intro n
    have hn := congrArg (fun s => asAcrisModU n ((s.1 n).toLinearMap m)) h
    simpa [TcrisHom.toInvLimUnram, TcrisHom.reduceAcrisToModUnram_apply] using hn
  · intro s
    have hex : ∀ m : M.Carrier, ∃ a : Acris (p := p),
        ∀ n : ℕ, AcrisMod.mk (p := p) n a = asAcrisModU n ((s.1 n).toLinearMap m) := by
      intro m
      refine Acris.exists_of_compatible_mod (fun n => asAcrisModU n ((s.1 n).toLinearMap m)) ?_
      intro l n hln
      have hc := congrArg (fun f => asAcrisModU l (f.toLinearMap m)) (s.2 l n hln)
      simpa [TcrisHom.projAcrisModUnram_apply] using hc
    choose fFun hfFun using hex
    let : Module (WittVector p k) (Acris (p := p)) := Acris.moduleWitt (p := p) ι
    let fLin : M.Carrier →ₗ[WittVector p k] (AcrisUnramTarget (p := p) ι ψ hfix).Carrier :=
      { toFun := fFun
        map_add' := fun m₁ m₂ => Acris.eq_of_mk_eq_forall fun n => by
          rw [hfFun (m₁ + m₂) n]
          change asAcrisModU n ((s.1 n).toLinearMap (m₁ + m₂)) =
            AcrisMod.mk (p := p) n (fFun m₁) + AcrisMod.mk (p := p) n (fFun m₂)
          rw [hfFun m₁ n, hfFun m₂ n]
          exact LinearMap.map_add (s.1 n).toLinearMap m₁ m₂
        map_smul' := fun w m => Acris.eq_of_mk_eq_forall fun n => by
          rw [hfFun (w • m) n]
          change asAcrisModU n ((s.1 n).toLinearMap (w • m)) =
            AcrisMod.mk (p := p) n (Acris.ofWitt (p := p) ι w * fFun m)
          rw [map_mul, ← AcrisMod.ofWittMod_mk, hfFun m n]
          exact (s.1 n).toLinearMap.map_smul' w m }
    have hf_fil : ∀ (r : ℕ) (hr : r ≤ p - 1),
        Submodule.map fLin (M.fil r) ≤ (AcrisUnramTarget (p := p) ι ψ hfix).fil r := by
      intro r hr
      rintro _ ⟨m, hm, rfl⟩
      apply Acris.mem_pdFil_of_mk_mem_fil_forall r
      intro n
      change AcrisMod.mk (p := p) n (fFun m) ∈ AcrisMod.fil (p := p) n r
      rw [hfFun m n]
      exact (s.1 n).map_fil r hr ⟨m, hm, rfl⟩
    refine ⟨{ toLinearMap := fLin
              map_fil := hf_fil
              comm_divFrob := fun r hr m => Acris.eq_of_mk_eq_forall fun n => by
                change AcrisMod.mk (p := p) n (fFun (M.divFrob r m)) =
                  AcrisMod.mk (p := p) n
                    (Acris.divFrob r hr ⟨fFun m.1, hf_fil r hr ⟨m.1, m.2, rfl⟩⟩)
                rw [hfFun (M.divFrob r m) n, ← AcrisMod.divFrob_mk]
                have hsub : (⟨AcrisMod.mk (p := p) n (fFun m.1),
                    Ideal.mem_map_of_mem _ (hf_fil r hr ⟨m.1, m.2, rfl⟩)⟩ :
                    (AcrisMod.fil (p := p) n r).restrictScalars ℤ_[p]) =
                    ⟨asAcrisModU n ((s.1 n).toLinearMap m.1),
                      (s.1 n).map_fil r hr ⟨m.1, m.2, rfl⟩⟩ :=
                  Subtype.ext (hfFun m.1 n)
                rw [hsub]
                exact (s.1 n).comm_divFrob r hr m },
      Subtype.ext (funext fun n => TcrisHom.ext fun m => by
        change asAcrisModU n ((TcrisHom.reduceAcrisToModUnram (p := p) ι ψ hfix M n _).toLinearMap m) =
          asAcrisModU n ((s.1 n).toLinearMap m)
        rw [TcrisHom.reduceAcrisToModUnram_apply]
        exact hfFun m n)⟩

/-- **Kernel of Mod-`p^n` Reduction** for `W(k)`-FL modules:
`ker (reduceAcrisToModUnram M n) = (p^n) • ⊤`. -/
theorem TcrisHom.ker_reduceAcrisToModUnram
    (M : FLModule (WittVector p k) (wittFrob p k) p) (n : ℕ) :
    LinearMap.ker (TcrisHom.reduceAcrisToModUnram (p := p) ι ψ hfix M n) =
      Ideal.span {(p : ℤ_[p]) ^ n} •
        (⊤ : Submodule ℤ_[p] (TcrisHom M (AcrisUnramTarget (p := p) ι ψ hfix))) := by
  apply le_antisymm
  · intro f hf
    rw [LinearMap.mem_ker] at hf
    have hdvd : ∀ m : M.Carrier, (p : Acris (p := p)) ^ n ∣ asAcrisU (f.toLinearMap m) := fun m => by
      have hm := congrArg (fun g => asAcrisModU n (g.toLinearMap m)) hf
      rw [TcrisHom.reduceAcrisToModUnram_apply] at hm
      exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hm)
    choose q hq using hdvd
    letI : Module (WittVector p k) (Acris (p := p)) := Acris.moduleWitt (p := p) ι
    let qLin : M.Carrier →ₗ[WittVector p k] (AcrisUnramTarget (p := p) ι ψ hfix).Carrier :=
      { toFun := q
        map_add' := fun m₁ m₂ => Acris.p_pow_regular (p := p) n (by
          change (p : Acris (p := p)) ^ n * q (m₁ + m₂) = (p : Acris (p := p)) ^ n * (q m₁ + q m₂)
          rw [mul_add, ← hq m₁, ← hq m₂, ← hq (m₁ + m₂)]
          exact LinearMap.map_add f.toLinearMap m₁ m₂)
        map_smul' := fun w m => Acris.p_pow_regular (p := p) n (by
          change (p : Acris (p := p)) ^ n * q (w • m) =
            (p : Acris (p := p)) ^ n * (Acris.ofWitt (p := p) ι w * q m)
          rw [← hq (w • m)]
          have hsm : asAcrisU (f.toLinearMap (w • m)) =
              Acris.ofWitt (p := p) ι w * asAcrisU (f.toLinearMap m) :=
            f.toLinearMap.map_smul' w m
          rw [hsm, hq m]
          ring) }
    have hq_fil : ∀ (r : ℕ) (hr : r ≤ p - 1),
        Submodule.map qLin (M.fil r) ≤ (AcrisUnramTarget (p := p) ι ψ hfix).fil r := by
      intro r hr
      rintro _ ⟨m, hm, rfl⟩
      apply Acris.pdFil_p_pow_saturated (by omega) n
      change (p : Acris (p := p)) ^ n * q m ∈ Acris.pdFil (p := p) r
      rw [← hq m]
      exact f.map_fil r hr ⟨m, hm, rfl⟩
    let g : TcrisHom M (AcrisUnramTarget (p := p) ι ψ hfix) :=
      { toLinearMap := qLin
        map_fil := hq_fil
        comm_divFrob := fun r hr m => Acris.p_pow_regular (p := p) n (by
          change (p : Acris (p := p)) ^ n * q (M.divFrob r m) =
            (p : Acris (p := p)) ^ n * Acris.divFrob r hr ⟨q m.1, hq_fil r hr ⟨m.1, m.2, rfl⟩⟩
          have hm_fil : asAcrisU (f.toLinearMap m.1) ∈ Acris.pdFil (p := p) r :=
            f.map_fil r hr (Submodule.mem_map_of_mem m.2)
          have hc : asAcrisU (f.toLinearMap (M.divFrob r m)) =
              Acris.divFrob (p := p) r hr ⟨asAcrisU (f.toLinearMap m.1), hm_fil⟩ :=
            f.comm_divFrob r hr m
          rw [← hq (M.divFrob r m), hc]
          have hsub : (⟨asAcrisU (f.toLinearMap m.1), hm_fil⟩ : Acris.pdFil (p := p) r) =
              ((p : ℤ_[p]) ^ n) • ⟨q m.1, hq_fil r hr ⟨m.1, m.2, rfl⟩⟩ :=
            Subtype.ext (by
              change asAcrisU (f.toLinearMap m.1) = ((p : ℤ_[p]) ^ n) • q m.1
              rw [Algebra.smul_def, map_pow, map_natCast, ← hq m.1])
          rw [hsub, map_smul, Algebra.smul_def, map_pow, map_natCast]) }
    have hfg : ((p : ℤ_[p]) ^ n) • g = f := TcrisHom.ext fun m => by
      rw [TcrisHom.smul_acrisUnram_apply]
      change ((p : ℤ_[p]) ^ n) • q m = asAcrisU (f.toLinearMap m)
      rw [Algebra.smul_def, map_pow, map_natCast, ← hq m]
    rw [← hfg]
    exact Submodule.smul_mem_smul (Ideal.subset_span rfl) trivial
  · rw [Submodule.smul_le]
    intro a ha f _
    rcases Ideal.mem_span_singleton.mp ha with ⟨c, rfl⟩
    rw [LinearMap.mem_ker]
    ext m
    rw [TcrisHom.reduceAcrisToModUnram_apply, TcrisHom.smul_acrisUnram_apply]
    change AcrisMod.mk (p := p) n (((p : ℤ_[p]) ^ n * c) • asAcrisU (f.toLinearMap m)) = 0
    rw [mul_smul, Algebra.smul_def, map_pow, map_natCast, map_mul]
    have h0 : AcrisMod.mk (p := p) n ((p : Acris (p := p)) ^ n) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [h0, zero_mul]

/-- **Surjectivity of Mod-`p^n` Reduction from Surjectivity of Transition Maps**. -/
theorem TcrisHom.reduceAcrisToModUnram_surjective_of_proj_surj
    (M : FLModule (WittVector p k) (wittFrob p k) p)
    (hsurj : ∀ j : ℕ, Function.Surjective (TcrisHom.projAcrisModUnram (p := p) ι ψ hfix M (Nat.le_succ j)))
    (n : ℕ) :
    Function.Surjective (TcrisHom.reduceAcrisToModUnram (p := p) ι ψ hfix M n) := by
  intro x
  let liftUp : ∀ t : ℕ,
      TcrisHom M (AcrisModUnramTarget.ofWitt (p := p) ι (n + t) ψ hfix) :=
    Nat.rec x (fun t prev => (hsurj (n + t) prev).choose)
  have hliftUp_succ : ∀ t : ℕ,
      TcrisHom.projAcrisModUnram (p := p) ι ψ hfix M (Nat.le_succ (n + t)) (liftUp (t + 1)) =
        liftUp t := fun t => (hsurj (n + t) (liftUp t)).choose_spec
  have hliftUp_le : ∀ {t₁ t₂ : ℕ} (h : t₁ ≤ t₂),
      TcrisHom.projAcrisModUnram (p := p) ι ψ hfix M (Nat.add_le_add_left h n) (liftUp t₂) =
        liftUp t₁ := by
    intro t₁ t₂ h
    induction h with
    | refl => exact TcrisHom.projAcrisModUnram_refl ι ψ hfix M _ _
    | @step t h₁ ih =>
      rw [← ih, ← hliftUp_succ t, TcrisHom.projAcrisModUnram_comp]
  let seq : ∀ j : ℕ, TcrisHom M (AcrisModUnramTarget.ofWitt (p := p) ι j ψ hfix) :=
    fun j =>
      if hj : j ≤ n then TcrisHom.projAcrisModUnram (p := p) ι ψ hfix M hj x
      else
        have hlt : n ≤ j := Nat.le_of_not_ge hj
        (Nat.add_sub_cancel' hlt).symm ▸ liftUp (j - n)
  have hseq_eq : ∀ (j : ℕ) (hj : n ≤ j),
      seq j = (Nat.add_sub_cancel' hj).symm ▸ liftUp (j - n) := by
    intro j hj
    by_cases hjn : j ≤ n
    · have heq : j = n := le_antisymm hjn hj
      cases heq
      simp only [seq, le_refl, ↓reduceDIte, TcrisHom.projAcrisModUnram_refl]
      have hcast : ∀ (t : ℕ) (ht : n + t = n), t = 0 → x = ht.symm ▸ liftUp t := by
        rintro _ ht rfl; rfl
      exact hcast (n - n) (Nat.add_sub_cancel' hj) (Nat.sub_self n)
    · simp [seq, hjn]
  have hcompat : ∀ (m j : ℕ) (h : m ≤ j),
      TcrisHom.projAcrisModUnram (p := p) ι ψ hfix M h (seq j) = seq m := by
    intro m j hmj
    by_cases hjn : j ≤ n
    · have hmn : m ≤ n := hmj.trans hjn
      simp only [seq, hjn, hmn, ↓reduceDIte]
      exact TcrisHom.projAcrisModUnram_comp ι ψ hfix M hmj hjn x
    · have hnj : n ≤ j := Nat.le_of_not_ge hjn
      rw [hseq_eq j hnj]
      by_cases hmn : m ≤ n
      · simp only [seq, hmn, ↓reduceDIte]
        have h1 : TcrisHom.projAcrisModUnram (p := p) ι ψ hfix M hnj
            ((Nat.add_sub_cancel' hnj).symm ▸ liftUp (j - n)) = x := by
          have hcast : ∀ (j' : ℕ) (hj' : n + (j - n) = j'),
              TcrisHom.projAcrisModUnram (p := p) ι ψ hfix M (hj' ▸ Nat.le_add_right n (j - n))
                (hj' ▸ liftUp (j - n)) = liftUp 0 := by
            rintro _ rfl
            exact hliftUp_le (Nat.zero_le (j - n))
          exact hcast j (Nat.add_sub_cancel' hnj)
        rw [← TcrisHom.projAcrisModUnram_comp ι ψ hfix M hmn hnj, h1]
      · have hnm : n ≤ m := Nat.le_of_not_ge hmn
        rw [hseq_eq m hnm]
        have hcast : ∀ (m' j' : ℕ) (hm' : n + (m - n) = m') (hj' : n + (j - n) = j')
            (hmj' : m' ≤ j'),
            TcrisHom.projAcrisModUnram (p := p) ι ψ hfix M hmj' (hj' ▸ liftUp (j - n)) =
              hm' ▸ liftUp (m - n) := by
          rintro _ _ rfl rfl hmj'
          exact hliftUp_le (Nat.sub_le_sub_right hmj n)
        exact hcast m j (Nat.add_sub_cancel' hnm) (Nat.add_sub_cancel' hnj) hmj
  obtain ⟨f, hf⟩ := (TcrisHom.toInvLimUnram_bijective (p := p) ι ψ hfix M).2 ⟨seq, hcompat⟩
  refine ⟨f, ?_⟩
  have hfn := congrArg (fun s => s.1 n) hf
  simpa [TcrisHom.toInvLimUnram, seq, TcrisHom.projAcrisModUnram_refl] using hfn

/-- **`p`-Adic Completeness and Separatedness** of `T_cris^*(M, A_cris)` over `W(k)`. -/
theorem TcrisHom.isAdicComplete_unram
    (M : FLModule (WittVector p k) (wittFrob p k) p) :
    IsAdicComplete (Ideal.span {(p : ℤ_[p])})
      (TcrisHom M (AcrisUnramTarget (p := p) ι ψ hfix)) where
  haus' f hf := by
    apply (TcrisHom.toInvLimUnram_bijective (p := p) ι ψ hfix M).1
    rw [map_zero]
    apply Subtype.ext
    funext n
    have hfn := hf n
    rw [SModEq.zero, Ideal.span_singleton_pow, ← TcrisHom.ker_reduceAcrisToModUnram] at hfn
    exact hfn
  prec' seq hcauchy := by
    have hcompat : ∀ (m n : ℕ) (h : m ≤ n),
        TcrisHom.projAcrisModUnram (p := p) ι ψ hfix M h
          (TcrisHom.reduceAcrisToModUnram (p := p) ι ψ hfix M n (seq n)) =
        TcrisHom.reduceAcrisToModUnram (p := p) ι ψ hfix M m (seq m) := by
      intro m n hmn
      rw [TcrisHom.projAcrisModUnram_reduceAcrisToModUnram]
      apply sub_eq_zero.mp
      rw [← map_sub]
      have hc := hcauchy hmn
      rw [SModEq.sub_mem, Ideal.span_singleton_pow, ← TcrisHom.ker_reduceAcrisToModUnram] at hc
      have hneg : seq n - seq m = -(seq m - seq n) := by abel
      rw [hneg, map_neg, LinearMap.mem_ker.mp hc, neg_zero]
    obtain ⟨f, hf⟩ := (TcrisHom.toInvLimUnram_bijective (p := p) ι ψ hfix M).2
      ⟨fun n => TcrisHom.reduceAcrisToModUnram (p := p) ι ψ hfix M n (seq n), hcompat⟩
    refine ⟨f, fun n => ?_⟩
    rw [SModEq.sub_mem, Ideal.span_singleton_pow, ← TcrisHom.ker_reduceAcrisToModUnram,
      LinearMap.mem_ker, map_sub]
    have hfn : TcrisHom.reduceAcrisToModUnram (p := p) ι ψ hfix M n f =
        TcrisHom.reduceAcrisToModUnram (p := p) ι ψ hfix M n (seq n) :=
      congrArg (fun s => s.1 n) hf
    rw [hfn, sub_self]

/-- **`p`-Torsion-Freeness** of `T_cris^*(M, A_cris)` over `W(k)`. -/
lemma TcrisHom.p_torsion_free_unram
    (M : FLModule (WittVector p k) (wittFrob p k) p)
    {f : TcrisHom M (AcrisUnramTarget (p := p) ι ψ hfix)}
    (hf : (p : ℤ_[p]) • f = 0) : f = 0 := by
  ext m
  apply Acris.p_regular (p := p)
  have hm : (p : ℤ_[p]) • asAcrisU (f.toLinearMap m) = 0 := by
    have h1 := congrArg (fun g => g.toLinearMap m) hf
    rw [TcrisHom.smul_acrisUnram_apply] at h1
    exact h1
  change (p : Acris (p := p)) * asAcrisU (f.toLinearMap m) = (p : Acris (p := p)) * 0
  rw [mul_zero]
  simpa [Algebra.smul_def, map_natCast] using hm

end InvLimUnram

end Section1UnramTarget

/-! ============================================================================================
## Section 2: Algebraic Closure Extension `ῑ : AlgebraicClosure k →+* OFlat` & Adapted `W(k)`-Basis
============================================================================================ -/

section Section2AlgClosureAndBasis

variable {p : ℕ} [hp : ThePrime p]

/-- **Extending any `ι : k →+* OFlat (p := p)` to `AlgebraicClosure k →+* OFlat (p := p)`:**
For any field `k` of characteristic `p` and any ring homomorphism `ι : k →+* OFlat (p := p)`,
there exists `ῑ : AlgebraicClosure k →+* OFlat (p := p)` extending `ι` along
`algebraMap k (AlgebraicClosure k)`. -/
theorem exists_algClosure_embed_OFlat_extending
    {k : Type*} [Field k] [CharP k p] (ι : k →+* OFlat (p := p)) :
    ∃ ιbar : AlgebraicClosure k →+* OFlat (p := p),
      ∀ c : k, ιbar (algebraMap k (AlgebraicClosure k) c) = ι c := by
  let R := OFlat (p := p)
  let K := FractionRing R
  have : IsAlgClosed K := isAlgClosed_fractionRing_OFlat (p := p)
  let algK : Algebra k K := ((algebraMap R K).comp ι).toAlgebra
  let φAlg : AlgebraicClosure k →ₐ[k] K :=
    IsAlgClosed.lift (R := k) (S := AlgebraicClosure k) (M := K)
  have hmem : ∀ x : AlgebraicClosure k, ∃ y : R, algebraMap R K y = φAlg x := by
    intro x
    have hint_k : IsIntegral k x := Algebra.IsIntegral.isIntegral (R := k) x
    have hint_K : IsIntegral k (φAlg x) := by
      rcases hint_k with ⟨P, hP_monic, hP_eval⟩
      exact ⟨P, hP_monic, by
        rw [← Polynomial.aeval_def, Polynomial.aeval_algHom_apply, Polynomial.aeval_def, hP_eval,
          map_zero]⟩
    rcases hint_K with ⟨P, hP_monic, hP_eval⟩
    have hcompat : (algebraMap R K).comp ι = algebraMap k K := rfl
    have hPR_eval : Polynomial.aeval (φAlg x) (P.map ι) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcompat]
      exact hP_eval
    have hint_R : IsIntegral R (φAlg x) := ⟨P.map ι, hP_monic.map ι, hPR_eval⟩
    exact IsIntegrallyClosed.isIntegral_iff.mp hint_R
  choose f hf using hmem
  have hinj := IsFractionRing.injective R K
  refine ⟨{
    toFun := f
    map_one' := hinj (by rw [hf, map_one, map_one])
    map_mul' := fun x y => hinj (by rw [hf, map_mul, map_mul, hf, hf])
    map_zero' := hinj (by rw [hf, map_zero, map_zero])
    map_add' := fun x y => hinj (by rw [hf, map_add, map_add, hf, hf]) }, fun c => ?_⟩
  apply hinj
  change algebraMap R K (f (algebraMap k (AlgebraicClosure k) c)) = algebraMap R K (ι c)
  rw [hf]
  exact φAlg.commutes c

/-- Compatibility of `AcrisMod.ofWittMod` when extending `ι : k →+* OFlat` to `ιbar : AlgebraicClosure k →+* OFlat`. -/
lemma AcrisMod.ofWittMod_algClosure_compat
    {k : Type*} [Field k] [CharP k p] [PerfectRing k p]
    (ι : k →+* OFlat (p := p))
    (ιbar : AlgebraicClosure k →+* OFlat (p := p))
    (hιbar : ∀ c : k, ιbar (algebraMap k (AlgebraicClosure k) c) = ι c)
    (c : @WittMod p ⟨hp.out⟩ k _ 1) :
    haveI : Fact p.Prime := ⟨hp.out⟩
    haveI : CharP (AlgebraicClosure k) p :=
      charP_of_injective_algebraMap (algebraMap k (AlgebraicClosure k)).injective p
    AcrisMod.ofWittMod (p := p) ιbar 1
        ((WittMod.equivModOne p (frobenius_surjective_of_isAlgClosed (p := p) (AlgebraicClosure k))).symm
          (algebraMap k (AlgebraicClosure k) (WittMod.equivModOne p (perfectRing_frob_surj (p := p) k) c))) =
      AcrisMod.ofWittMod (p := p) ι 1 c := by
  have : Fact p.Prime := ⟨hp.out⟩
  have : CharP (AlgebraicClosure k) p :=
    charP_of_injective_algebraMap (algebraMap k (AlgebraicClosure k)).injective p
  let kbar := AlgebraicClosure k
  let hperf_k := perfectRing_frob_surj (p := p) k
  let hperf_bar := frobenius_surjective_of_isAlgClosed (p := p) kbar
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {(p : WittVector p k) ^ 1}) c
  let wbar : WittVector p kbar := WittVector.map (algebraMap k kbar) w
  have hsymm : (WittMod.equivModOne p hperf_bar).symm
      (algebraMap k kbar (WittMod.equivModOne p hperf_k (WittMod.mk p k 1 w))) =
      WittMod.mk p kbar 1 wbar := by
    apply (WittMod.equivModOne p hperf_bar).injective
    rw [RingEquiv.apply_symm_apply, WittMod.equivModOne_mk, WittMod.equivModOne_mk]
    exact (WittVector.map_coeff (algebraMap k kbar) w 0).symm
  change AcrisMod.ofWittMod (p := p) ιbar 1
      ((WittMod.equivModOne p hperf_bar).symm
        (algebraMap k kbar (WittMod.equivModOne p hperf_k (WittMod.mk p k 1 w)))) =
    AcrisMod.ofWittMod (p := p) ι 1 (WittMod.mk p k 1 w)
  rw [hsymm, AcrisMod.ofWittMod_mk, AcrisMod.ofWittMod_mk]
  congr 1
  change Acris.ofAinf (WittVector.map ιbar (WittVector.map (algebraMap k kbar) w)) =
    Acris.ofAinf (WittVector.map ι w)
  congr 1
  ext n
  simp only [WittVector.map_coeff]
  exact hιbar (w.coeff n)

/-- **Filtration-Adapted `W(k)`-Basis for Finite Free `p`-Saturated `W(k)`-FL Modules:**
Every finite free `p`-saturated `M : FLModule (WittVector p k) (wittFrob p k) p` of rank `d`
over a perfect field `k` of char `p` admits a `W(k)`-basis
`b : Module.Basis (Fin d) (WittVector p k) M.Carrier` and weights `w : Fin d → ℕ` with `w j < p - 1`
such that `x ∈ M.fil i ↔ ∀ j, w j < i → b.repr x j = 0`. -/
theorem FLModule.exists_adaptedBasis_witt
    {k : Type*} [Field k] [CharP k p] [PerfectRing k p]
    (M : FLModule (WittVector p k) (wittFrob p k) p)
    [Module.Finite (WittVector p k) M.Carrier] [Module.Free (WittVector p k) M.Carrier]
    (hsat_p : ∀ (i : ℕ) (x : M.Carrier), (p : WittVector p k) • x ∈ M.fil i → x ∈ M.fil i) :
    ∃ (b : Module.Basis (Fin (Module.finrank (WittVector p k) M.Carrier)) (WittVector p k) M.Carrier)
      (w : Fin (Module.finrank (WittVector p k) M.Carrier) → ℕ),
      (∀ j, w j < p - 1) ∧
      (∀ (i : ℕ) (x : M.Carrier), x ∈ M.fil i ↔ ∀ j, w j < i → b.repr x j = 0) := by
  have : Fact p.Prime := ⟨hp.out⟩
  let W := WittVector p k
  have hfree_quot : ∀ (N₁ N₂ : Submodule W M.Carrier),
      (∀ x : M.Carrier, (p : W) • x ∈ N₁ → x ∈ N₁) →
      Module.Free W (N₂ ⧸ N₁.comap N₂.subtype) := by
    intro N₁ N₂ hsat1
    have : Module.Finite W (N₂ ⧸ N₁.comap N₂.subtype) := inferInstance
    have : NoZeroSMulDivisors W (N₂ ⧸ N₁.comap N₂.subtype) := by
      refine ⟨fun {c q} hcq => ?_⟩
      by_cases hc : c = 0
      · exact Or.inl hc
      · right
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        have hmem : c • x.1 ∈ N₁ := by
          have h0 : Submodule.Quotient.mk (c • x) = (0 : N₂ ⧸ N₁.comap N₂.subtype) := hcq
          rw [Submodule.Quotient.mk_eq_zero] at h0
          exact h0
        obtain ⟨m, u, hcu⟩ := WittVector.exists_eq_pow_p_mul' c hc
        have hpow_sat : ∀ (t : ℕ) (y : M.Carrier), ((p : W) ^ t) • y ∈ N₁ → y ∈ N₁ := by
          intro t
          induction t with
          | zero => intro y hy; simpa using hy
          | succ t ih =>
            intro y hy
            apply ih
            apply hsat1
            rwa [← mul_smul, ← _root_.pow_succ']
        have hux : (u : W) • x.1 ∈ N₁ := by
          apply hpow_sat m
          rw [← mul_smul, ← hcu]
          exact hmem
        have hx : x.1 ∈ N₁ := by
          have h1 := N₁.smul_mem (u⁻¹).val hux
          rwa [← mul_smul, Units.inv_mul, one_smul] at h1
        exact (Submodule.Quotient.mk_eq_zero _).mpr hx
    exact Module.free_of_finite_type_torsion_free'
  have hind : ∀ t : ℕ, t ≤ p - 1 →
      ∃ (ι : Type) (_ : Fintype ι) (b : Module.Basis ι W (M.fil (p - 1 - t)))
        (w : ι → ℕ),
        (∀ j, p - 1 - t ≤ w j ∧ w j < p - 1) ∧
        (∀ (i : ℕ) (x : M.fil (p - 1 - t)),
          x.1 ∈ M.fil i ↔ ∀ j, w j < i → b.repr x j = 0) := by
    intro t
    induction t with
    | zero =>
      intro _
      have hbot : M.fil (p - 1 - 0) = ⊥ := by simpa using M.fil_top
      have hsub : Subsingleton (M.fil (p - 1 - 0)) := by
        refine ⟨fun a b => Subtype.ext ?_⟩
        have ha : a.1 = 0 := (Submodule.mem_bot W).mp (hbot ▸ a.2)
        have hb : b.1 = 0 := (Submodule.mem_bot W).mp (hbot ▸ b.2)
        exact ha.trans hb.symm
      refine ⟨PEmpty, inferInstance, Module.Basis.empty _, PEmpty.elim,
        fun j => j.elim, fun i x => ?_⟩
      have hx0 : x.1 = 0 := (Submodule.mem_bot W).mp (hbot ▸ x.2)
      simp [hx0]
    | succ t ih =>
      intro ht
      obtain ⟨ι₁, hfin₁, b₁, w₁, hw₁, hfil₁⟩ := ih (by omega)
      let r : ℕ := p - 1 - (t + 1)
      have hr_succ : r + 1 = p - 1 - t := by omega
      have hle : M.fil (r + 1) ≤ M.fil r := M.fil_antitone (Nat.le_succ r)
      let Nsub : Submodule W (M.fil r) := (M.fil (r + 1)).comap (M.fil r).subtype
      have : Module.Free W (M.fil r ⧸ Nsub) := hfree_quot (M.fil (r + 1)) (M.fil r) (hsat_p (r + 1))
      have : Module.Finite W (M.fil r ⧸ Nsub) := inferInstance
      let d₂ := Module.finrank W (M.fil r ⧸ Nsub)
      let bQ : Module.Basis (Fin d₂) W (M.fil r ⧸ Nsub) := Module.finBasis W _
      choose lift hlift using fun j : Fin d₂ => Submodule.Quotient.mk_surjective Nsub (bQ j)
      let sec : (M.fil r ⧸ Nsub) →ₗ[W] M.fil r := bQ.constr W lift
      have hsec_mkQ : ∀ q, Submodule.mkQ Nsub (sec q) = q := by
        intro q
        rw [← bQ.sum_repr q, map_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, map_smul, Module.Basis.constr_basis, Submodule.mkQ_apply, hlift j]
      have hb1_mem_r1 : ∀ j : ι₁, (b₁ j).1 ∈ M.fil (r + 1) := fun j => hr_succ.symm ▸ (b₁ j).2
      let v : ι₁ ⊕ Fin d₂ → M.fil r :=
        Sum.elim (fun j => ⟨(b₁ j).1, hle (hb1_mem_r1 j)⟩) lift
      let w : ι₁ ⊕ Fin d₂ → ℕ := Sum.elim w₁ (fun _ => r)
      have hli : LinearIndependent W v := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have hq0 : Submodule.mkQ Nsub (∑ j, g j • v j) = 0 := by rw [hg, map_zero]
        rw [map_sum, Fintype.sum_sum_type] at hq0
        have hleft0 : ∑ j : ι₁, Submodule.mkQ Nsub (g (Sum.inl j) • v (Sum.inl j)) = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [map_smul, Submodule.mkQ_apply]
          have h0 : (Submodule.Quotient.mk (v (Sum.inl j)) : M.fil r ⧸ Nsub) = 0 :=
            (Submodule.Quotient.mk_eq_zero Nsub).mpr (hb1_mem_r1 j)
          rw [h0, smul_zero]
        rw [hleft0, zero_add] at hq0
        have hright : ∑ j : Fin d₂, g (Sum.inr j) • bQ j = 0 := by
          simpa [v, map_smul, Submodule.mkQ_apply, hlift] using hq0
        have hg_inr : ∀ j : Fin d₂, g (Sum.inr j) = 0 :=
          Fintype.linearIndependent_iff.mp bQ.linearIndependent _ hright
        have hleft : ∑ j : ι₁, g (Sum.inl j) • (b₁ j) = 0 := by
          apply Subtype.ext
          have h1 : (∑ j : ι₁, g (Sum.inl j) • v (Sum.inl j)).1 = 0 := by
            have h2 := congrArg Subtype.val hg
            rw [Fintype.sum_sum_type] at h2
            simpa [hg_inr] using h2
          simpa [v] using h1
        have hg_inl : ∀ j : ι₁, g (Sum.inl j) = 0 :=
          Fintype.linearIndependent_iff.mp b₁.linearIndependent _ hleft
        rintro (j | j)
        · exact hg_inl j
        · exact hg_inr j
      have hspan : ⊤ ≤ Submodule.span W (Set.range v) := by
        intro x _
        let q := Submodule.mkQ Nsub x
        let y : M.fil r := x - sec q
        have hy_mem : y.1 ∈ M.fil (p - 1 - t) := by
          have h0 : Submodule.mkQ Nsub y = 0 := by
            rw [map_sub, hsec_mkQ, sub_self]
          exact hr_succ ▸ (Submodule.Quotient.mk_eq_zero Nsub).mp h0
        let y' : M.fil (p - 1 - t) := ⟨y.1, hy_mem⟩
        have hy_span : y ∈ Submodule.span W (Set.range v) := by
          have hy_eq : y = ∑ j : ι₁, b₁.repr y' j • v (Sum.inl j) := by
            apply Subtype.ext
            have h1 := congrArg Subtype.val (b₁.sum_repr y').symm
            rw [AddSubmonoidClass.coe_finsetSum] at h1 ⊢
            exact h1
          rw [hy_eq]
          exact Submodule.sum_mem _ fun j _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl j, rfl⟩)
        have hsec_span : sec q ∈ Submodule.span W (Set.range v) := by
          have h1 : sec q = ∑ j : Fin d₂, bQ.repr q j • v (Sum.inr j) := by
            conv_lhs => rw [← bQ.sum_repr q]
            rw [map_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [map_smul, Module.Basis.constr_basis]; rfl
          rw [h1]
          exact Submodule.sum_mem _ fun j _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr j, rfl⟩)
        have hx_eq : x = y + sec q := (sub_add_cancel x (sec q)).symm
        rw [hx_eq]
        exact Submodule.add_mem _ hy_span hsec_span
      let b : Module.Basis (ι₁ ⊕ Fin d₂) W (M.fil r) := Module.Basis.mk hli hspan
      refine ⟨ι₁ ⊕ Fin d₂, inferInstance, b, w, ?_, ?_⟩
      · rintro (j | j)
        · exact ⟨by have := (hw₁ j).1; dsimp [w]; omega, (hw₁ j).2⟩
        · exact ⟨by dsimp [w]; omega, by dsimp [w, r]; omega⟩
      · intro i x
        by_cases hi : i ≤ r
        · constructor
          · intro _ j hj
            exfalso
            rcases j with j | j
            · have := (hw₁ j).1; dsimp [w] at hj; omega
            · dsimp [w] at hj; omega
          · intro _
            exact M.fil_antitone hi x.2
        · have hi_ge : r + 1 ≤ i := by omega
          constructor
          · intro hx_i
            have hx_r1 : x.1 ∈ M.fil (p - 1 - t) := hr_succ ▸ M.fil_antitone hi_ge hx_i
            let x' : M.fil (p - 1 - t) := ⟨x.1, hx_r1⟩
            have hrepr : ∀ j : ι₁ ⊕ Fin d₂,
                b.repr x j = Sum.elim (b₁.repr x') (fun _ => 0) j := by
              have hsum : ∑ j : ι₁ ⊕ Fin d₂, Sum.elim (b₁.repr x') (fun _ => 0) j • b j = x := by
                rw [Fintype.sum_sum_type]
                simp only [Sum.elim_inl, Sum.elim_inr, zero_smul, Finset.sum_const_zero, add_zero]
                apply Subtype.ext
                have h1 := congrArg Subtype.val (b₁.sum_repr x')
                rw [AddSubmonoidClass.coe_finsetSum] at h1 ⊢
                simpa [b, v, x'] using h1
              intro j
              have h2 := congrArg (fun z => b.repr z j) hsum
              rw [map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single j] at h2
              · simpa [b.repr_self] using h2.symm
              · intro j' _ hj'
                simp [b.repr_self, hj']
              · intro h; exact absurd (Finset.mem_univ j) h
            intro j hj
            rw [hrepr j]
            rcases j with j | j
            · exact (hfil₁ i x').mp hx_i j hj
            · rfl
          · intro hzero
            have hzero_inr : ∀ j : Fin d₂, b.repr x (Sum.inr j) = 0 := fun j =>
              hzero (Sum.inr j) (by dsimp [w]; omega)
            have hx_sum : x = ∑ j : ι₁, b.repr x (Sum.inl j) • v (Sum.inl j) := by
              have h1 := (b.sum_repr x).symm
              rw [Fintype.sum_sum_type] at h1
              have h2 : ∑ j : Fin d₂, b.repr x (Sum.inr j) • b (Sum.inr j) = 0 :=
                Finset.sum_eq_zero fun j _ => by rw [hzero_inr j, zero_smul]
              rw [h2, add_zero] at h1
              simpa [b] using h1
            have hx_r1 : x.1 ∈ M.fil (p - 1 - t) := by
              rw [hx_sum, AddSubmonoidClass.coe_finsetSum]
              refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (b₁ j).2
            let x' : M.fil (p - 1 - t) := ⟨x.1, hx_r1⟩
            have hrepr_inl : ∀ j : ι₁, b₁.repr x' j = b.repr x (Sum.inl j) := by
              have hx'_eq : x' = ∑ j : ι₁, b.repr x (Sum.inl j) • b₁ j := by
                apply Subtype.ext
                have h1 := congrArg Subtype.val hx_sum
                rw [AddSubmonoidClass.coe_finsetSum] at h1 ⊢
                exact h1
              intro j
              rw [hx'_eq, map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single j]
              · simp [b₁.repr_self]
              · intro j' _ hj'
                simp [b₁.repr_self, hj']
              · intro h; exact absurd (Finset.mem_univ j) h
            exact (hfil₁ i x').mpr fun j hj => by rw [hrepr_inl j]; exact hzero (Sum.inl j) hj
  obtain ⟨ι, hfin, b₀, w₀, hw₀, hfil₀⟩ := hind (p - 1) le_rfl
  have htop : M.fil (p - 1 - (p - 1)) = ⊤ := by rw [Nat.sub_self, M.fil_zero]
  let eTop : M.fil (p - 1 - (p - 1)) ≃ₗ[W] M.Carrier :=
    (LinearEquiv.ofEq _ _ htop).trans Submodule.topEquiv
  let bM : Module.Basis ι W M.Carrier := b₀.map eTop
  have hcard : Fintype.card ι = Module.finrank W M.Carrier := by
    rw [Module.finrank_eq_card_basis bM]
  let eqFin : ι ≃ Fin (Module.finrank W M.Carrier) := Fintype.equivFinOfCardEq hcard
  let b : Module.Basis (Fin (Module.finrank W M.Carrier)) W M.Carrier := bM.reindex eqFin
  let w : Fin (Module.finrank W M.Carrier) → ℕ := fun j => w₀ (eqFin.symm j)
  refine ⟨b, w, fun j => (hw₀ (eqFin.symm j)).2, fun i x => ?_⟩
  have hx' := hfil₀ i (eTop.symm x)
  have hval : (eTop.symm x).1 = x := rfl
  rw [hval] at hx'
  rw [hx']
  constructor
  · intro h j hj
    have := h (eqFin.symm j) hj
    simpa [b, bM] using this
  · intro h j hj
    have := h (eqFin j) (by simpa [w] using hj)
    simpa [b, bM] using this

end Section2AlgClosureAndBasis

/-! ============================================================================================
## Section 3: Mod-`p` Finiteness & Exact Cardinality `|T_1| = p^d` over `W(k)`
============================================================================================ -/

section Section3UnramModPCardinality

variable {p : ℕ} [hp : ThePrime p]

/-- In `WittVector p k` (for a perfect field `k` of char `p`), `w ∈ Ideal.span {p ^ 1} ↔ w.coeff 0 = 0`. -/
lemma WittVector.mem_span_p_one_iff_coeff_zero {k : Type*} [Field k] [CharP k p] [PerfectRing k p]
    (w : WittVector p k) :
    w ∈ Ideal.span {(p : WittVector p k) ^ 1} ↔ w.coeff 0 = 0 := by
  have : Fact p.Prime := ⟨hp.out⟩
  let eq1 : WittMod p k 1 ≃+* k := WittMod.equivModOne p (perfectRing_frob_surj (p := p) k)
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  change WittMod.mk p k 1 w = 0 ↔ _
  rw [← eq1.map_eq_zero_iff, WittMod.equivModOne_mk]

/-- For a finite free `W(k)`-FL module `M` of rank `d`, its mod-`p` reduction `M_k` over `k`
is finite-dimensional of `k`-dimension `d`. -/
private lemma modOne_witt_finite_and_finrank
    {k : Type*} [Field k] [CharP k p] [PerfectRing k p]
    (M : FLModule (WittVector p k) (wittFrob p k) p)
    [Module.Finite (WittVector p k) M.Carrier] [Module.Free (WittVector p k) M.Carrier]
    (hsat_p : ∀ (i : ℕ) (x : M.Carrier), (p : WittVector p k) • x ∈ M.fil i → x ∈ M.fil i) :
    haveI : Fact p.Prime := ⟨hp.out⟩
    let eq1 : WittMod p k 1 ≃+* k := WittMod.equivModOne p (perfectRing_frob_surj (p := p) k)
    let M₁ := M.modPowWitt hsat_p 1
    let M_k : FLModule k (frobenius k p) p :=
      M₁.restrictScalars eq1.symm.toRingHom
        (WittMod.equivModOne_symm_frob (p := p) k (perfectRing_frob_surj (p := p) k))
        (WittMod.frob_surjective p (perfectRing_frob_surj (p := p) k) 1)
    Module.Finite k M_k.Carrier ∧ Module.finrank k M_k.Carrier = Module.finrank (WittVector p k) M.Carrier := by
  have : Fact p.Prime := ⟨hp.out⟩
  let hperf := perfectRing_frob_surj (p := p) k
  let eq1 : WittMod p k 1 ≃+* k := WittMod.equivModOne p hperf
  let M₁ := M.modPowWitt hsat_p 1
  let M_k : FLModule k (frobenius k p) p :=
    M₁.restrictScalars eq1.symm.toRingHom
      (WittMod.equivModOne_symm_frob (p := p) k hperf)
      (WittMod.frob_surjective p hperf 1)
  let d := Module.finrank (WittVector p k) M.Carrier
  let bM : Module.Basis (Fin d) (WittVector p k) M.Carrier := Module.finBasis (WittVector p k) M.Carrier
  let I : Ideal (WittVector p k) := Ideal.span {(p : WittVector p k) ^ 1}
  let mkQ : M.Carrier →ₗ[WittVector p k] (M.Carrier ⧸ (I • (⊤ : Submodule (WittVector p k) M.Carrier))) :=
    Submodule.mkQ (I • (⊤ : Submodule (WittVector p k) M.Carrier))
  have hteich_eq : ∀ c : k, eq1.symm c = WittMod.mk p k 1 (WittVector.teichmuller p c) := fun c => by
    apply eq1.injective
    rw [RingEquiv.apply_symm_apply, WittMod.equivModOne_mk, WittVector.teichmuller_coeff_zero]
  let φK : (Fin d → k) →ₗ[k] M_k.Carrier :=
    { toFun := fun v => mkQ (∑ j : Fin d, WittVector.teichmuller p (v j) • bM j)
      map_add' := fun v w => by
        change mkQ (∑ j : Fin d, WittVector.teichmuller p (v j + w j) • bM j) =
          mkQ (∑ j : Fin d, WittVector.teichmuller p (v j) • bM j) +
          mkQ (∑ j : Fin d, WittVector.teichmuller p (w j) • bM j)
        rw [map_sum, map_sum, map_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← map_add, ← add_smul, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, ← sub_smul]
        have hdiff : WittVector.teichmuller p (v j + w j) -
            (WittVector.teichmuller p (v j) + WittVector.teichmuller p (w j)) ∈ I := by
          rw [WittVector.mem_span_p_one_iff_coeff_zero, ← WittVector.constantCoeff_apply,
            map_sub WittVector.constantCoeff, map_add WittVector.constantCoeff,
            WittVector.constantCoeff_apply, WittVector.constantCoeff_apply,
            WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero,
            WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero, sub_self]
        exact Submodule.smul_mem_smul hdiff trivial
      map_smul' := fun c v => by
        simp only [RingHom.id_apply]
        change mkQ (∑ j : Fin d, WittVector.teichmuller p (c * v j) • bM j) =
          (eq1.symm c) • mkQ (∑ j : Fin d, WittVector.teichmuller p (v j) • bM j)
        rw [hteich_eq c]
        change mkQ (∑ j : Fin d, WittVector.teichmuller p (c * v j) • bM j) =
          mkQ (WittVector.teichmuller p c • ∑ j : Fin d, WittVector.teichmuller p (v j) • bM j)
        rw [Finset.smul_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_smul, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, ← sub_smul]
        have hdiff : WittVector.teichmuller p (c * v j) -
            WittVector.teichmuller p c * WittVector.teichmuller p (v j) ∈ I := by
          rw [WittVector.mem_span_p_one_iff_coeff_zero, ← WittVector.constantCoeff_apply,
            map_sub WittVector.constantCoeff, map_mul WittVector.constantCoeff,
            WittVector.constantCoeff_apply, WittVector.constantCoeff_apply,
            WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero,
            WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero, sub_self]
        exact Submodule.smul_mem_smul hdiff trivial }
  have hbij : Function.Bijective φK := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro v hv
      have hmem : ∑ j : Fin d, WittVector.teichmuller p (v j) • bM j ∈
          I • (⊤ : Submodule (WittVector p k) M.Carrier) :=
        (Submodule.Quotient.mk_eq_zero _).mp hv
      have hex : ∃ y : M.Carrier, ((p : WittVector p k) ^ 1) • y =
          ∑ j : Fin d, WittVector.teichmuller p (v j) • bM j := by
        refine Submodule.smul_induction_on hmem ?_ ?_
        · intro a ha m _
          rcases Ideal.mem_span_singleton.mp ha with ⟨q, rfl⟩
          exact ⟨q • m, by rw [smul_smul]⟩
        · rintro _ _ ⟨y₁, rfl⟩ ⟨y₂, rfl⟩
          exact ⟨y₁ + y₂, smul_add _ y₁ y₂⟩
      rcases hex with ⟨y, hy⟩
      funext j
      have hj := congrArg (fun z => bM.repr z j) hy.symm
      rw [map_smul, map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single j] at hj
      · simp only [map_smul, bM.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
          smul_eq_mul, mul_one, pow_one] at hj
        have h0 := congrArg (fun w : WittVector p k => w.coeff 0) hj
        rw [WittVector.teichmuller_coeff_zero, WittVector.mul_coeff_zero,
          WittVector.coeff_p_zero, zero_mul] at h0
        exact h0
      · intro l _ hlj
        simp [bM.repr_self, hlj]
      · intro h; exact absurd (Finset.mem_univ j) h
    · intro q
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
      refine ⟨fun j => (bM.repr x j).coeff 0, ?_⟩
      change mkQ (∑ j : Fin d, WittVector.teichmuller p ((bM.repr x j).coeff 0) • bM j) = mkQ x
      conv_rhs => rw [← bM.sum_repr x]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, ← sub_smul]
      have hdiff : WittVector.teichmuller p ((bM.repr x j).coeff 0) - bM.repr x j ∈ I := by
        rw [WittVector.mem_span_p_one_iff_coeff_zero, ← WittVector.constantCoeff_apply,
          map_sub, WittVector.constantCoeff_apply, WittVector.constantCoeff_apply,
          WittVector.teichmuller_coeff_zero, sub_self]
      exact Submodule.smul_mem_smul hdiff trivial
  let eK : (Fin d → k) ≃ₗ[k] M_k.Carrier := LinearEquiv.ofBijective φK hbij
  exact ⟨Module.Finite.equiv eK, by rw [← eK.finrank_eq, Module.finrank_pi, Fintype.card_fin]⟩

/-- **Mod-`p` Finiteness and Exact Cardinality `|T_1| = p^d` over `W(k)`:**
For any perfect field `k` of characteristic `p` (in particular any finite field `𝔽_{p^f}`, `f ≥ 1`),
any `ι : k →+* OFlat (p := p)` fixed by `ψ : Γ →* Gp p`, and any finite free `p`-saturated
`W(k)`-FL module `M` of `W(k)`-rank `d`, `T_cris^*(M, A_cris / p)` is finite of exact
cardinality `p ^ d`. -/
theorem TcrisHom.finite_and_natCard_modOne_unram_eq_pow
    {k : Type*} [Field k] [CharP k p] [PerfectRing k p]
    (ι : k →+* OFlat (p := p))
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p)
    (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (M : FLModule (WittVector p k) (wittFrob p k) p)
    [Module.Finite (WittVector p k) M.Carrier] [Module.Free (WittVector p k) M.Carrier]
    (hsat_p : ∀ (i : ℕ) (x : M.Carrier), (p : WittVector p k) • x ∈ M.fil i → x ∈ M.fil i) :
    Finite (TcrisHom M (AcrisModUnramTarget.ofWitt (p := p) ι 1 ψ hfix)) ∧
    Nat.card (TcrisHom M (AcrisModUnramTarget.ofWitt (p := p) ι 1 ψ hfix)) =
      p ^ (Module.finrank (WittVector p k) M.Carrier) := by
  have : Fact p.Prime := ⟨hp.out⟩
  let d := Module.finrank (WittVector p k) M.Carrier
  let hperf_k := perfectRing_frob_surj (p := p) k
  let eq1_k : WittMod p k 1 ≃+* k := WittMod.equivModOne p hperf_k
  let M₁ := M.modPowWitt hsat_p 1
  let eMod := TcrisHom.modPowWittEquiv (p := p) ι ψ hfix M hsat_p 1
  let M_k : FLModule k (frobenius k p) p :=
    M₁.restrictScalars eq1_k.symm.toRingHom
      (WittMod.equivModOne_symm_frob (p := p) k hperf_k)
      (WittMod.frob_surjective p hperf_k 1)
  obtain ⟨hfin_k, hfr_k⟩ := modOne_witt_finite_and_finrank (p := p) M hsat_p
  -- Step 2: Base change `M_k` to `kbar = AlgebraicClosure k` and apply `HasCyclicSimpleDevissage`.
  let kbar := AlgebraicClosure k
  have : CharP kbar p := charP_of_injective_algebraMap (algebraMap k kbar).injective p
  let hperf_bar := frobenius_surjective_of_isAlgClosed (p := p) kbar
  let hσ : ∀ c : k, algebraMap k kbar (frobenius k p c) = frobenius kbar p (algebraMap k kbar c) :=
    fun c => by rw [frobenius_def, frobenius_def, map_pow]
  let Mbar := M_k.baseChange kbar (frobenius kbar p) hσ
  let eq1_bar : WittMod p kbar 1 ≃+* kbar := WittMod.equivModOne p hperf_bar
  let MbarW := Mbar.restrictScalars eq1_bar.toRingHom (WittMod.equivModOne_frob p hperf_bar) hperf_bar
  have hdev : FLModule.HasCyclicSimpleDevissage (p := p) hperf_bar MbarW :=
    FLModule.baseChange_algClosure_hasCyclicSimpleDevissage (p := p) k M_k
  obtain ⟨ιbar, hιbar⟩ := exists_algClosure_embed_OFlat_extending (p := p) ι
  let hfix_unit : ∀ (g : Unit) (x : kbar), (1 : Unit →* Gp p) g • ιbar x = ιbar x :=
    fun _ _ => one_smul _ _
  let Pbar := AcrisModUnramTarget (p := p) ιbar 1 (1 : Unit →* Gp p) hfix_unit
  obtain ⟨hfin_bar, hcard_bar⟩ :=
    TcrisHom.finite_and_natCard_of_hasCyclicSimpleDevissage (p := p) hperf_bar ιbar (1 : Unit →* Gp p) hfix_unit hdev
  have hfr_bar : @Module.finrank kbar MbarW.Carrier _ _ (Module.compHom MbarW.Carrier eq1_bar.symm.toRingHom) = d := by
    let : Module kbar MbarW.Carrier := Module.compHom MbarW.Carrier eq1_bar.symm.toRingHom
    let eSame : MbarW.Carrier ≃ₗ[kbar] Mbar.Carrier :=
      { toFun := fun x => x, invFun := fun x => x, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
        map_add' := fun _ _ => rfl,
        map_smul' := fun c x => by
          let x' : Mbar.Carrier := x
          change (eq1_bar (eq1_bar.symm c)) • x' = c • x'
          rw [RingEquiv.apply_symm_apply] }
    rw [eSame.finrank_eq]
    change Module.finrank kbar (kbar ⊗[k] M_k.Carrier) = d
    rw [Module.finrank_tensorProduct, Module.finrank_self, one_mul, hfr_k]
  rw [hfr_bar] at hcard_bar
  -- Step 3: Chain equivalences `TcrisHom MbarW Pbar ≃ TcrisHom Mbar Pkbar ≃ TcrisHom M_k Pk ≃ TcrisHom M₁ P₁ ≃ TcrisHom M P₁_ofWitt`.
  have hσ_eq1 : ∀ c : kbar, eq1_bar.symm (frobenius kbar p c) = WittMod.frob p kbar 1 (eq1_bar.symm c) :=
    WittMod.equivModOne_symm_frob (p := p) kbar hperf_bar
  let Pkbar : FLPeriodTarget kbar (frobenius kbar p) p Unit := Pbar.restrictScalars eq1_bar.symm.toRingHom hσ_eq1
  let Pk : FLPeriodTarget k (frobenius k p) p Unit := Pkbar.restrictScalars (algebraMap k kbar) hσ
  let eW : TcrisHom MbarW Pbar ≃ TcrisHom Mbar Pkbar :=
    { toFun := fun t =>
        { toLinearMap :=
            { toFun := fun x => t.toLinearMap x
              map_add' := fun x y => map_add t.toLinearMap x y
              map_smul' := fun c x => by
                have h := t.toLinearMap.map_smul' (eq1_bar.symm c) x
                change t.toLinearMap ((eq1_bar (eq1_bar.symm c)) • x) = _ at h
                rwa [RingEquiv.apply_symm_apply] at h }
          map_fil := fun i hi => t.map_fil i hi
          comm_divFrob := fun i hi x => t.comm_divFrob i hi x }
      invFun := fun t =>
        { toLinearMap :=
            { toFun := fun x => t.toLinearMap x
              map_add' := fun x y => map_add t.toLinearMap x y
              map_smul' := fun c x => by
                let x' : Mbar.Carrier := x
                have h := t.toLinearMap.map_smul' (eq1_bar c) x'
                let y : Pbar.Carrier := t.toLinearMap x'
                change t.toLinearMap ((eq1_bar c) • x') = (eq1_bar.symm (eq1_bar c)) • y at h
                rwa [RingEquiv.symm_apply_apply] at h }
          map_fil := fun i hi => t.map_fil i hi
          comm_divFrob := fun i hi x => t.comm_divFrob i hi x }
      left_inv := fun _ => TcrisHom.ext fun _ => rfl
      right_inv := fun _ => TcrisHom.ext fun _ => rfl }
  let eBC := (TcrisHom.baseChangeEquiv hσ M_k Pkbar).toEquiv
  let P₁ := AcrisModUnramTarget (p := p) ι 1 ψ hfix
  have hsmul_compat : ∀ (c : WittMod p k 1) (y : AcrisMod (p := p) 1),
      AcrisMod.ofWittMod (p := p) ιbar 1 (eq1_bar.symm (algebraMap k kbar (eq1_k c))) * y =
      AcrisMod.ofWittMod (p := p) ι 1 c * y := fun c y =>
    congrArg (· * y) (AcrisMod.ofWittMod_algClosure_compat (p := p) ι ιbar hιbar c)
  let eKmod : TcrisHom M_k Pk ≃ TcrisHom M₁ P₁ :=
    { toFun := fun t =>
        { toLinearMap :=
            { toFun := fun x => t.toLinearMap x
              map_add' := fun x y => map_add t.toLinearMap x y
              map_smul' := fun c x => by
                have h := t.toLinearMap.map_smul' (eq1_k c) x
                let y : AcrisMod (p := p) 1 := t.toLinearMap x
                change t.toLinearMap ((eq1_k.symm (eq1_k c)) • x) =
                  AcrisMod.ofWittMod (p := p) ιbar 1 (eq1_bar.symm (algebraMap k kbar (eq1_k c))) * y at h
                rw [RingEquiv.symm_apply_apply] at h
                exact h.trans (hsmul_compat c y) }
          map_fil := fun i hi => t.map_fil i hi
          comm_divFrob := fun i hi x => t.comm_divFrob i hi x }
      invFun := fun t =>
        { toLinearMap :=
            { toFun := fun x => t.toLinearMap x
              map_add' := fun x y => map_add t.toLinearMap x y
              map_smul' := fun c x => by
                have h := t.toLinearMap.map_smul' (eq1_k.symm c) x
                let y : AcrisMod (p := p) 1 := t.toLinearMap x
                have hsm := hsmul_compat (eq1_k.symm c) y
                rw [RingEquiv.apply_symm_apply] at hsm
                exact h.trans hsm.symm }
          map_fil := fun i hi => t.map_fil i hi
          comm_divFrob := fun i hi x => t.comm_divFrob i hi x }
      left_inv := fun _ => TcrisHom.ext fun _ => rfl
      right_inv := fun _ => TcrisHom.ext fun _ => rfl }
  let eTotal := ((eW.trans eBC).trans eKmod).trans eMod.toEquiv
  exact ⟨Finite.of_equiv _ eTotal, (Nat.card_congr eTotal.symm).trans hcard_bar⟩

/-- Corollary for `M.modPowWitt hsat_p 1`: `T_cris^*(M / pM, AcrisModUnramTarget ι 1 ψ hfix)`
is finite of exact cardinality `p ^ d`. -/
theorem TcrisHom.finite_and_natCard_modPowWitt_one_eq_pow
    {k : Type*} [Field k] [CharP k p] [PerfectRing k p]
    (ι : k →+* OFlat (p := p))
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p)
    (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (M : FLModule (WittVector p k) (wittFrob p k) p)
    [Module.Finite (WittVector p k) M.Carrier] [Module.Free (WittVector p k) M.Carrier]
    (hsat_p : ∀ (i : ℕ) (x : M.Carrier), (p : WittVector p k) • x ∈ M.fil i → x ∈ M.fil i) :
    Finite (TcrisHom (M.modPowWitt hsat_p 1) (AcrisModUnramTarget (p := p) ι 1 ψ hfix)) ∧
    Nat.card (TcrisHom (M.modPowWitt hsat_p 1) (AcrisModUnramTarget (p := p) ι 1 ψ hfix)) =
      p ^ (Module.finrank (WittVector p k) M.Carrier) := by
  obtain ⟨hfin, hcard⟩ :=
    TcrisHom.finite_and_natCard_modOne_unram_eq_pow (p := p) ι ψ hfix M hsat_p
  let e := (TcrisHom.modPowWittEquiv (p := p) ι ψ hfix M hsat_p 1).toEquiv
  exact ⟨Finite.of_equiv _ e.symm, (Nat.card_congr e).trans hcard⟩

end Section3UnramModPCardinality

/-! ============================================================================================
## Section 4: Transition Surjectivity `TcrisHom.projAcrisModUnram_surjective`
============================================================================================ -/

section Section4UnramTransitionSurjectivity

variable {p : ℕ} [hp : ThePrime p]

/-- `AcrisMod.mulPow n` commutes with multiplication by `AcrisMod.ofWittMod ι`. -/
lemma AcrisMod.mulPow_ofWittMod {k : Type*} [CommRing k]
    (ι : k →+* OFlat (p := p)) (n : ℕ) (w : WittVector p k) (x : AcrisMod (p := p) 1) :
    AcrisMod.mulPow (p := p) n (AcrisMod.ofWittMod (p := p) ι 1 (@WittMod.mk p ⟨hp.out⟩ k _ 1 w) * x) =
      AcrisMod.ofWittMod (p := p) ι (n + 1) (@WittMod.mk p ⟨hp.out⟩ k _ (n + 1) w) *
        AcrisMod.mulPow (p := p) n x := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {(p : Acris (p := p)) ^ 1}) x
  rw [AcrisMod.ofWittMod_mk, AcrisMod.ofWittMod_mk]
  change AcrisMod.mulPow (p := p) n (AcrisMod.mk (p := p) 1 (Acris.ofWitt (p := p) ι w) * AcrisMod.mk (p := p) 1 a) =
    AcrisMod.mk (p := p) (n + 1) (Acris.ofWitt (p := p) ι w) * AcrisMod.mulPow (p := p) n (AcrisMod.mk (p := p) 1 a)
  rw [← map_mul, AcrisMod.mulPow_mk, AcrisMod.mulPow_mk, ← map_mul]
  congr 1
  ring

/-- **Mod-`p` Obstruction Surjectivity over any Perfect Field `k` of Char `p`:**
For any finite-dimensional `M_k : FLModule k (frobenius k p) p` and any `ι : k →+* OFlat (p := p)`,
every family of `frobenius k p`-semilinear obstructions `c i : M_k.fil i →ₛₗ[frobenius k p] AcrisMod 1`
vanishing on `M_k.fil (i + 1)` is solved by a filtration-preserving `k`-linear map
`y : M_k.Carrier →ₗ[k] AcrisMod 1`. -/
private lemma modPObsSurj_field_of_finite
    {k : Type*} [Field k] [CharP k p] [PerfectRing k p]
    (ι : k →+* OFlat (p := p))
    (M_k : FLModule k (frobenius k p) p)
    [Module.Finite k M_k.Carrier] :
    haveI : Fact p.Prime := ⟨hp.out⟩
    let eq1_k : WittMod p k 1 ≃+* k := WittMod.equivModOne p (perfectRing_frob_surj (p := p) k)
    letI : Module k (AcrisMod (p := p) 1) :=
      Module.compHom (AcrisMod (p := p) 1) ((AcrisMod.ofWittMod (p := p) ι 1).comp eq1_k.symm.toRingHom)
    ∀ (c : ∀ i : Fin (p - 1), M_k.fil i.1 →ₛₗ[frobenius k p] AcrisMod (p := p) 1),
      (∀ (i : Fin (p - 1)) (x : M_k.Carrier) (hx : x ∈ M_k.fil (i.1 + 1)),
        c i ⟨x, M_k.fil_antitone (Nat.le_succ i.1) hx⟩ = 0) →
      ∃ (y : M_k.Carrier →ₗ[k] AcrisMod (p := p) 1),
        (∀ (i : ℕ), i ≤ p - 1 → ∀ x : M_k.Carrier, x ∈ M_k.fil i → y x ∈ AcrisMod.fil (p := p) 1 i) ∧
        (∀ (i : Fin (p - 1)) (x : M_k.fil i.1) (hyx : y x.1 ∈ AcrisMod.fil (p := p) 1 i.1),
          AcrisMod.divFrob (p := p) 1 i.1 (Nat.le_of_lt i.2) ⟨y x.1, hyx⟩ - y (M_k.divFrob i.1 x) = c i x) := by
  have : Fact p.Prime := ⟨hp.out⟩
  let hperf_k := perfectRing_frob_surj (p := p) k
  let eq1_k : WittMod p k 1 ≃+* k := WittMod.equivModOne p hperf_k
  letI modK : Module k (AcrisMod (p := p) 1) :=
    Module.compHom (AcrisMod (p := p) 1) ((AcrisMod.ofWittMod (p := p) ι 1).comp eq1_k.symm.toRingHom)
  dsimp only
  intro c hc
  let kbar := AlgebraicClosure k
  have : CharP kbar p := charP_of_injective_algebraMap (algebraMap k kbar).injective p
  let hperf_bar := frobenius_surjective_of_isAlgClosed (p := p) kbar
  let hσ : ∀ a : k, algebraMap k kbar (frobenius k p a) = frobenius kbar p (algebraMap k kbar a) :=
    fun a => by rw [frobenius_def, frobenius_def, map_pow]
  let Mbar := M_k.baseChange kbar (frobenius kbar p) hσ
  let eq1_bar : WittMod p kbar 1 ≃+* kbar := WittMod.equivModOne p hperf_bar
  let MbarW := Mbar.restrictScalars eq1_bar.toRingHom (WittMod.equivModOne_frob p hperf_bar) hperf_bar
  have hdev : FLModule.HasCyclicSimpleDevissage (p := p) hperf_bar MbarW :=
    FLModule.baseChange_algClosure_hasCyclicSimpleDevissage (p := p) k M_k
  obtain ⟨ιbar, hιbar⟩ := exists_algClosure_embed_OFlat_extending (p := p) ι
  let hfix : ∀ (g : Unit) (x : kbar), (1 : Unit →* Gp p) g • ιbar x = ιbar x :=
    fun _ _ => one_smul _ _
  let Pbar := AcrisModUnramTarget (p := p) ιbar 1 (1 : Unit →* Gp p) hfix
  have hcompat : ∀ a : k,
      AcrisMod.ofWittMod (p := p) ιbar 1 (eq1_bar.symm (algebraMap k kbar a)) =
        AcrisMod.ofWittMod (p := p) ι 1 (eq1_k.symm a) := fun a => by
    have h := AcrisMod.ofWittMod_algClosure_compat (p := p) ι ιbar hιbar (eq1_k.symm a)
    rwa [RingEquiv.apply_symm_apply] at h
  -- Lift `c i : M_k.fil i →ₛₗ[frobenius k p] AcrisMod 1` to `cbar i : MbarW.fil i →ₛₗ[WittMod.frob] Pbar.Carrier`.
  let filMap (i : ℕ) : (kbar ⊗[k] M_k.fil i) →ₗ[kbar] (kbar ⊗[k] M_k.Carrier) :=
    LinearMap.baseChange kbar (M_k.fil i).subtype
  have hfil_inj : ∀ i : ℕ, Function.Injective (filMap i) := fun i =>
    Module.Flat.lTensor_preserves_injective_linearMap (M_k.fil i).subtype Subtype.val_injective
  let filEquiv (i : ℕ) : (kbar ⊗[k] M_k.fil i) ≃ₗ[kbar] Mbar.fil i :=
    LinearEquiv.ofInjective (filMap i) (hfil_inj i)
  -- Use the `frobenius k p`-twisted `k`-module structure inside a `have` block so it doesn't pollute `Module k (AcrisMod 1)`.
  have hex_cTensor : ∃ cTensor : ∀ i : Fin (p - 1), (kbar ⊗[k] M_k.fil i.1) →+ AcrisMod (p := p) 1,
      ∀ (i : Fin (p - 1)) (a : kbar) (x : M_k.fil i.1),
        cTensor i (a ⊗ₜ[k] x) =
          AcrisMod.ofWittMod (p := p) ιbar 1 (eq1_bar.symm (frobenius kbar p a)) * c i x := by
    let AcrisTwisted : Type _ := AcrisMod (p := p) 1
    let : AddCommGroup AcrisTwisted := inferInstanceAs (AddCommGroup (AcrisMod (p := p) 1))
    let : Module k AcrisTwisted :=
      Module.compHom (AcrisMod (p := p) 1)
        (((AcrisMod.ofWittMod (p := p) ι 1).comp eq1_k.symm.toRingHom).comp (frobenius k p))
    let bilin (i : Fin (p - 1)) : kbar →ₗ[k] (M_k.fil i.1 →ₗ[k] AcrisTwisted) :=
      { toFun := fun a =>
          { toFun := fun x => AcrisMod.ofWittMod (p := p) ιbar 1 (eq1_bar.symm (frobenius kbar p a)) * c i x
            map_add' := fun x₁ x₂ => by rw [map_add, mul_add]
            map_smul' := fun r x => by
              change AcrisMod.ofWittMod (p := p) ιbar 1 (eq1_bar.symm (frobenius kbar p a)) * c i (r • x) =
                AcrisMod.ofWittMod (p := p) ι 1 (eq1_k.symm (frobenius k p r)) *
                  (AcrisMod.ofWittMod (p := p) ιbar 1 (eq1_bar.symm (frobenius kbar p a)) * c i x)
              have hcsm := map_smulₛₗ (c i) r x
              change c i (r • x) = AcrisMod.ofWittMod (p := p) ι 1 (eq1_k.symm (frobenius k p r)) * c i x at hcsm
              rw [hcsm]
              ring }
        map_add' := fun a₁ a₂ => by
          ext x
          change AcrisMod.ofWittMod (p := p) ιbar 1 (eq1_bar.symm (frobenius kbar p (a₁ + a₂))) * c i x =
            AcrisMod.ofWittMod (p := p) ιbar 1 (eq1_bar.symm (frobenius kbar p a₁)) * c i x +
            AcrisMod.ofWittMod (p := p) ιbar 1 (eq1_bar.symm (frobenius kbar p a₂)) * c i x
          rw [map_add, map_add, map_add, add_mul]
        map_smul' := fun r a => by
          ext x
          change AcrisMod.ofWittMod (p := p) ιbar 1 (eq1_bar.symm (frobenius kbar p (r • a))) * c i x =
            AcrisMod.ofWittMod (p := p) ι 1 (eq1_k.symm (frobenius k p r)) *
              (AcrisMod.ofWittMod (p := p) ιbar 1 (eq1_bar.symm (frobenius kbar p a)) * c i x)
          have hsm : r • a = algebraMap k kbar r * a := Algebra.smul_def r a
          rw [hsm, map_mul, ← hσ r, map_mul, map_mul, hcompat (frobenius k p r), mul_assoc] }
    exact ⟨fun i => (TensorProduct.lift (bilin i)).toAddMonoidHom, fun i a x => rfl⟩
  obtain ⟨cTensor, hcTensor_tmul⟩ := hex_cTensor
  have hcTensor_smul : ∀ (i : Fin (p - 1)) (s : WittMod p kbar 1) (w : kbar ⊗[k] M_k.fil i.1),
      cTensor i (eq1_bar s • w) =
        AcrisMod.ofWittMod (p := p) ιbar 1 (WittMod.frob p kbar 1 s) * cTensor i w := by
    intro i s w
    induction w using TensorProduct.inductionOn with
    | tmul a x =>
      rw [TensorProduct.smul_tmul', hcTensor_tmul, hcTensor_tmul]
      change AcrisMod.ofWittMod (p := p) ιbar 1 (eq1_bar.symm (frobenius kbar p (eq1_bar s * a))) * c i x =
        AcrisMod.ofWittMod (p := p) ιbar 1 (WittMod.frob p kbar 1 s) *
          (AcrisMod.ofWittMod (p := p) ιbar 1 (eq1_bar.symm (frobenius kbar p a)) * c i x)
      rw [map_mul, map_mul, map_mul, mul_assoc]
      congr 2
      apply eq1_bar.injective
      rw [RingEquiv.apply_symm_apply, WittMod.equivModOne_frob]
    | add w₁ w₂ hw₁ hw₂ =>
      rw [smul_add, map_add, map_add, mul_add, hw₁, hw₂]
  let cbar : ∀ i : Fin (p - 1), MbarW.fil i.1 →ₛₗ[WittMod.frob p kbar 1] Pbar.Carrier := fun i =>
    { toFun := fun z => cTensor i ((filEquiv i.1).symm z)
      map_add' := fun z₁ z₂ => by
        let z₁' : Mbar.fil i.1 := z₁
        let z₂' : Mbar.fil i.1 := z₂
        change cTensor i ((filEquiv i.1).symm (z₁' + z₂')) = _
        rw [map_add, map_add]; rfl
      map_smul' := fun s z => by
        let z' : Mbar.fil i.1 := z
        change cTensor i ((filEquiv i.1).symm (eq1_bar s • z')) =
          AcrisMod.ofWittMod (p := p) ιbar 1 (WittMod.frob p kbar 1 s) *
            cTensor i ((filEquiv i.1).symm z')
        rw [map_smul]
        exact hcTensor_smul i s ((filEquiv i.1).symm z') }
  have hcbar : ∀ (i : Fin (p - 1)) (z : MbarW.Carrier) (hz : z ∈ MbarW.fil (i.1 + 1)),
      cbar i ⟨z, MbarW.fil_antitone (Nat.le_succ i.1) hz⟩ = 0 := by
    intro i z hz
    obtain ⟨w, hw⟩ := (filEquiv (i.1 + 1)).surjective ⟨z, hz⟩
    let incl : M_k.fil (i.1 + 1) →ₗ[k] M_k.fil i.1 :=
      Submodule.inclusion (M_k.fil_antitone (Nat.le_succ i.1))
    have hcomm : ∀ u : kbar ⊗[k] M_k.fil (i.1 + 1),
        filMap (i.1 + 1) u = filMap i.1 (LinearMap.baseChange kbar incl u) := fun u => by
      induction u using TensorProduct.inductionOn with
      | tmul a x => rfl
      | add u₁ u₂ hu₁ hu₂ => rw [map_add, map_add, map_add, hu₁, hu₂]
    have hsymm : (filEquiv i.1).symm ⟨z, MbarW.fil_antitone (Nat.le_succ i.1) hz⟩ =
        LinearMap.baseChange kbar incl w := by
      apply (filEquiv i.1).injective
      rw [(filEquiv i.1).apply_symm_apply]
      apply Subtype.ext
      have hz_eq : (z : kbar ⊗[k] M_k.Carrier) = filMap (i.1 + 1) w := (congrArg Subtype.val hw).symm
      exact hz_eq.trans (hcomm w)
    change cTensor i ((filEquiv i.1).symm ⟨z, MbarW.fil_antitone (Nat.le_succ i.1) hz⟩) = 0
    rw [hsymm]
    clear hw hsymm
    induction w using TensorProduct.inductionOn with
    | tmul a x =>
      change cTensor i (a ⊗ₜ[k] ⟨x.1, M_k.fil_antitone (Nat.le_succ i.1) x.2⟩) = 0
      rw [hcTensor_tmul, hc i x.1 x.2, mul_zero]
    | add u₁ u₂ hu₁ hu₂ => rw [map_add, map_add, hu₁, hu₂, add_zero]
  obtain ⟨ybar, hybar_fil, hybar_eq⟩ :=
    modPObsSurj_of_hasCyclicSimpleDevissage (p := p) hperf_bar ιbar hdev cbar hcbar
  let y : M_k.Carrier →ₗ[k] AcrisMod (p := p) 1 :=
    { toFun := fun x => ybar ((1 : kbar) ⊗ₜ[k] x)
      map_add' := fun x₁ x₂ => by
        have hadd : ((1 : kbar) ⊗ₜ[k] (x₁ + x₂) : MbarW.Carrier) =
            ((1 : kbar) ⊗ₜ[k] x₁ : MbarW.Carrier) + ((1 : kbar) ⊗ₜ[k] x₂ : MbarW.Carrier) :=
          TensorProduct.tmul_add _ _ _
        exact (congrArg ybar hadd).trans (map_add ybar _ _)
      map_smul' := fun r x => by
        simp only [RingHom.id_apply]
        let t1 : MbarW.Carrier := (1 : kbar) ⊗ₜ[k] x
        let t2 : MbarW.Carrier := (1 : kbar) ⊗ₜ[k] (r • x)
        have htm : t2 = (eq1_bar.symm (algebraMap k kbar r)) • t1 := by
          change (1 : kbar) ⊗ₜ[k] (r • x) = (eq1_bar (eq1_bar.symm (algebraMap k kbar r))) • ((1 : kbar) ⊗ₜ[k] x)
          rw [RingEquiv.apply_symm_apply, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
            TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        have h1 := (congrArg ybar htm).trans (ybar.map_smul' (eq1_bar.symm (algebraMap k kbar r)) t1)
        change asAcrisModUnram 1 (ybar t2) =
          AcrisMod.ofWittMod (p := p) ι 1 (eq1_k.symm r) * asAcrisModUnram 1 (ybar t1)
        rw [← hcompat r]
        exact h1 }
  refine ⟨y, ?_, ?_⟩
  · intro i hi x hx
    have hmem : ((1 : kbar) ⊗ₜ[k] x) ∈ MbarW.fil i := ⟨(1 : kbar) ⊗ₜ[k] ⟨x, hx⟩, rfl⟩
    exact hybar_fil i hi ⟨_, hmem, rfl⟩
  · intro i x hyx
    have hmem : ((1 : kbar) ⊗ₜ[k] x.1) ∈ MbarW.fil i.1 := ⟨(1 : kbar) ⊗ₜ[k] x, rfl⟩
    have heq := hybar_eq i ⟨(1 : kbar) ⊗ₜ[k] x.1, hmem⟩ hyx
    have hsymm : (filEquiv i.1).symm ⟨(1 : kbar) ⊗ₜ[k] x.1, hmem⟩ = (1 : kbar) ⊗ₜ[k] x := by
      apply (filEquiv i.1).injective
      rw [(filEquiv i.1).apply_symm_apply]; rfl
    have hc_eq : cbar i ⟨(1 : kbar) ⊗ₜ[k] x.1, hmem⟩ = c i x := by
      change cTensor i ((filEquiv i.1).symm ⟨(1 : kbar) ⊗ₜ[k] x.1, hmem⟩) = c i x
      rw [hsymm, hcTensor_tmul, map_one, map_one, map_one, one_mul]
    have hdiv_eq : MbarW.divFrob i.1 ⟨(1 : kbar) ⊗ₜ[k] x.1, hmem⟩ =
        (1 : kbar) ⊗ₜ[k] (M_k.divFrob i.1 x) := by
      have hsub : (⟨(1 : kbar) ⊗ₜ[k] x.1, hmem⟩ : Mbar.fil i.1) =
          filEquiv i.1 ((1 : kbar) ⊗ₜ[k] x) := Subtype.ext rfl
      change Mbar.divFrob i.1 ⟨(1 : kbar) ⊗ₜ[k] x.1, hmem⟩ = _
      rw [hsub]
      dsimp only [Mbar, FLModule.baseChange, LinearMap.comp_apply]
      have hsym := (filEquiv i.1).symm_apply_apply ((1 : kbar) ⊗ₜ[k] x)
      exact (congrArg _ hsym).trans (by change (frobenius kbar p 1) ⊗ₜ[k] M_k.divFrob i.1 x = _; rw [map_one])
    rw [hc_eq, hdiv_eq] at heq
    exact heq

/-- Filtration-preserving lift of `fn : TcrisHom M (AcrisModUnramTarget.ofWitt ι n ψ hfix)` to
a `W(k)`-linear map `fTilde : M.Carrier →ₗ[W(k)] AcrisMod (n + 1)` using an adapted `W(k)`-basis. -/
private lemma exists_filPreserving_lift_witt
    {k : Type*} [Field k] [CharP k p] [PerfectRing k p]
    (ι : k →+* OFlat (p := p))
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p)
    (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (M : FLModule (WittVector p k) (wittFrob p k) p)
    [Module.Finite (WittVector p k) M.Carrier] [Module.Free (WittVector p k) M.Carrier]
    (hsat_p : ∀ (i : ℕ) (x : M.Carrier), (p : WittVector p k) • x ∈ M.fil i → x ∈ M.fil i)
    (n : ℕ)
    (fn : TcrisHom M (AcrisModUnramTarget.ofWitt (p := p) ι n ψ hfix)) :
    ∃ fTilde : M.Carrier →ₗ[WittVector p k] (AcrisModUnramTarget.ofWitt (p := p) ι (n + 1) ψ hfix).Carrier,
      (∀ x : M.Carrier, AcrisMod.proj (p := p) (Nat.le_succ n) (asAcrisModU (n + 1) (fTilde x)) =
        asAcrisModU n (fn.toLinearMap x)) ∧
      (∀ (i : ℕ) (x : M.Carrier), x ∈ M.fil i →
        asAcrisModU (n + 1) (fTilde x) ∈ AcrisMod.fil (p := p) (n + 1) i) := by
  set d := Module.finrank (WittVector p k) M.Carrier
  obtain ⟨b, w, hw, hbw_char⟩ := FLModule.exists_adaptedBasis_witt (p := p) M hsat_p
  have hbw_mem : ∀ j : Fin d, b j ∈ M.fil (w j) := fun j =>
    (hbw_char (w j) (b j)).mpr fun l hl => by
      rw [b.repr_self, Finsupp.single_eq_of_ne (fun h => by subst h; exact lt_irrefl _ hl)]
  have hlift : ∀ j : Fin d, ∃ x : AcrisMod (p := p) (n + 1),
      x ∈ AcrisMod.fil (p := p) (n + 1) (w j) ∧
      AcrisMod.proj (p := p) (Nat.le_succ n) x = asAcrisModU n (fn.toLinearMap (b j)) := by
    intro j
    have hmem : asAcrisModU n (fn.toLinearMap (b j)) ∈ AcrisMod.fil (p := p) n (w j) :=
      fn.map_fil (w j) (Nat.le_of_lt (hw j)) (Submodule.mem_map_of_mem (hbw_mem j))
    obtain ⟨a, ha, ha_eq⟩ := (AcrisMod.mem_fil_iff (p := p) n (w j) _).mp hmem
    exact ⟨AcrisMod.mk (p := p) (n + 1) a,
      (AcrisMod.mem_fil_iff (p := p) (n + 1) (w j) _).mpr ⟨a, ha, rfl⟩,
      (AcrisMod.proj_mk (p := p) (Nat.le_succ n) a).trans ha_eq⟩
  let Psucc := AcrisModUnramTarget.ofWitt (p := p) ι (n + 1) ψ hfix
  let xLift : Fin d → Psucc.Carrier := fun j => (hlift j).choose
  have hxLift_fil : ∀ j : Fin d, asAcrisModU (n + 1) (xLift j) ∈ AcrisMod.fil (p := p) (n + 1) (w j) :=
    fun j => (hlift j).choose_spec.1
  have hxLift_proj : ∀ j : Fin d,
      AcrisMod.proj (p := p) (Nat.le_succ n) (asAcrisModU (n + 1) (xLift j)) =
        asAcrisModU n (fn.toLinearMap (b j)) :=
    fun j => (hlift j).choose_spec.2
  refine ⟨b.constr (WittVector p k) xLift, ?_, ?_⟩
  · intro x
    rw [← b.sum_repr x, map_sum, map_sum]
    change AcrisMod.proj (p := p) (Nat.le_succ n)
      (∑ j : Fin d, asAcrisModU (n + 1) (b.constr (WittVector p k) xLift (b.repr x j • b j))) =
      ∑ j : Fin d, asAcrisModU n (fn.toLinearMap (b.repr x j • b j))
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, Module.Basis.constr_basis]
    have hsm1 : AcrisMod.proj (p := p) (Nat.le_succ n) (asAcrisModU (n + 1) (b.repr x j • xLift j)) =
        AcrisMod.ofWittMod (p := p) ι n (@WittMod.mk p ⟨hp.out⟩ k _ n (b.repr x j)) *
          AcrisMod.proj (p := p) (Nat.le_succ n) (asAcrisModU (n + 1) (xLift j)) := by
      change AcrisMod.proj (p := p) (Nat.le_succ n)
        (AcrisMod.ofWittMod (p := p) ι (n + 1) (@WittMod.mk p ⟨hp.out⟩ k _ (n + 1) (b.repr x j)) *
          asAcrisModU (n + 1) (xLift j)) = _
      rw [map_mul, AcrisMod.ofWittMod_mk, AcrisMod.ofWittMod_mk, AcrisMod.proj_mk]
    rw [hsm1, hxLift_proj j]
    exact (fn.toLinearMap.map_smul' (b.repr x j) (b j)).symm
  · intro i x hx
    rw [← b.sum_repr x, map_sum]
    refine Submodule.sum_mem (Psucc.fil i) fun j _ => ?_
    rw [map_smul, Module.Basis.constr_basis]
    by_cases hiw : i ≤ w j
    · exact Submodule.smul_mem (Psucc.fil i) _ (AcrisMod.fil_antitone (p := p) (n + 1) hiw (hxLift_fil j))
    · have h0 : b.repr x j = 0 := (hbw_char i x).mp hx j (lt_of_not_ge hiw)
      rw [h0, zero_smul]
      exact Submodule.zero_mem _

/-- Extract the mod-`p` semilinear obstruction `obs` from a filtration-preserving lift `fTilde`. -/
private lemma exists_obs_of_filPreserving_lift_witt
    {k : Type*} [CommRing k] [CharP k p]
    (ι : k →+* OFlat (p := p))
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p)
    (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (M : FLModule (WittVector p k) (wittFrob p k) p)
    (n : ℕ)
    (fn : TcrisHom M (AcrisModUnramTarget.ofWitt (p := p) ι n ψ hfix))
    (fTilde : M.Carrier →ₗ[WittVector p k] (AcrisModUnramTarget.ofWitt (p := p) ι (n + 1) ψ hfix).Carrier)
    (hfTilde_proj : ∀ x : M.Carrier,
      AcrisMod.proj (p := p) (Nat.le_succ n) (asAcrisModU (n + 1) (fTilde x)) =
        asAcrisModU n (fn.toLinearMap x))
    (hfTilde_fil : ∀ (i : ℕ) (x : M.Carrier), x ∈ M.fil i →
      asAcrisModU (n + 1) (fTilde x) ∈ AcrisMod.fil (p := p) (n + 1) i) :
    ∃ obs : ∀ i : Fin (p - 1), M.fil i.1 →ₛₗ[wittFrob p k] (AcrisModUnramTarget.ofWitt (p := p) ι 1 ψ hfix).Carrier,
      (∀ (i : Fin (p - 1)) (x : M.fil i.1),
        AcrisMod.mulPow (p := p) n (asAcrisModU 1 (obs i x)) =
          AcrisMod.divFrob (p := p) (n + 1) i.1 (Nat.le_of_lt i.2) ⟨asAcrisModU (n + 1) (fTilde x.1), hfTilde_fil i.1 x.1 x.2⟩ -
            asAcrisModU (n + 1) (fTilde (M.divFrob i.1 x))) ∧
      (∀ (i : Fin (p - 1)) (x : M.Carrier) (hx : x ∈ M.fil (i.1 + 1)),
        obs i ⟨x, M.fil_antitone (Nat.le_succ i.1) hx⟩ = 0) := by
  let P1 := AcrisModUnramTarget.ofWitt (p := p) ι 1 ψ hfix
  let Psucc := AcrisModUnramTarget.ofWitt (p := p) ι (n + 1) ψ hfix
  have hproj_zero : ∀ (r : ℕ) (hr : r ≤ p - 1) (x : M.fil r),
      AcrisMod.proj (p := p) (Nat.le_succ n)
        (AcrisMod.divFrob (p := p) (n + 1) r hr ⟨asAcrisModU (n + 1) (fTilde x.1), hfTilde_fil r x.1 x.2⟩ -
          asAcrisModU (n + 1) (fTilde (M.divFrob r x))) = 0 := by
    intro r hr x
    rw [map_sub, AcrisMod.proj_divFrob (p := p) (Nat.le_succ n) r hr,
      hfTilde_proj (M.divFrob r x)]
    have hsub : (⟨AcrisMod.proj (p := p) (Nat.le_succ n) (asAcrisModU (n + 1) (fTilde x.1)),
        AcrisMod.proj_mem_fil (p := p) (Nat.le_succ n) r (hfTilde_fil r x.1 x.2)⟩ :
        (AcrisMod.fil (p := p) n r).restrictScalars ℤ_[p]) =
        ⟨asAcrisModU n (fn.toLinearMap x.1), fn.map_fil r hr (Submodule.mem_map_of_mem x.2)⟩ :=
      Subtype.ext (hfTilde_proj x.1)
    have hdiv := congrArg (AcrisMod.divFrob (p := p) n r hr) hsub
    have hcomm : asAcrisModU n (fn.toLinearMap (M.divFrob r x)) =
        AcrisMod.divFrob (p := p) n r hr
          ⟨asAcrisModU n (fn.toLinearMap x.1), fn.map_fil r hr (Submodule.mem_map_of_mem x.2)⟩ :=
      fn.comm_divFrob r hr x
    rw [hdiv, ← hcomm]
    exact sub_self (asAcrisModU n (fn.toLinearMap (M.divFrob r x)))
  let obsRaw (i : Fin (p - 1)) : M.fil i.1 →ₛₗ[wittFrob p k] Psucc.Carrier :=
    { toFun := fun x =>
        AcrisMod.divFrob (p := p) (n + 1) i.1 (Nat.le_of_lt i.2) ⟨asAcrisModU (n + 1) (fTilde x.1), hfTilde_fil i.1 x.1 x.2⟩ -
          asAcrisModU (n + 1) (fTilde (M.divFrob i.1 x))
      map_add' := fun x₁ x₂ => by
        have hsub : (⟨asAcrisModU (n + 1) (fTilde (x₁ + x₂).1), hfTilde_fil i.1 (x₁ + x₂).1 (x₁ + x₂).2⟩ :
            (AcrisMod.fil (p := p) (n + 1) i.1).restrictScalars ℤ_[p]) =
            ⟨asAcrisModU (n + 1) (fTilde x₁.1), hfTilde_fil i.1 x₁.1 x₁.2⟩ +
            ⟨asAcrisModU (n + 1) (fTilde x₂.1), hfTilde_fil i.1 x₂.1 x₂.2⟩ :=
          Subtype.ext (map_add fTilde x₁.1 x₂.1)
        have hdiv : AcrisMod.divFrob (p := p) (n + 1) i.1 (Nat.le_of_lt i.2)
            ⟨asAcrisModU (n + 1) (fTilde (x₁ + x₂).1), hfTilde_fil i.1 (x₁ + x₂).1 (x₁ + x₂).2⟩ =
            AcrisMod.divFrob (p := p) (n + 1) i.1 (Nat.le_of_lt i.2) ⟨asAcrisModU (n + 1) (fTilde x₁.1), hfTilde_fil i.1 x₁.1 x₁.2⟩ +
            AcrisMod.divFrob (p := p) (n + 1) i.1 (Nat.le_of_lt i.2) ⟨asAcrisModU (n + 1) (fTilde x₂.1), hfTilde_fil i.1 x₂.1 x₂.2⟩ :=
          (congrArg (AcrisMod.divFrob (p := p) (n + 1) i.1 (Nat.le_of_lt i.2)) hsub).trans (map_add _ _ _)
        have h1 : asAcrisModU (n + 1) (fTilde (M.divFrob i.1 (x₁ + x₂))) =
            asAcrisModU (n + 1) (fTilde (M.divFrob i.1 x₁)) + asAcrisModU (n + 1) (fTilde (M.divFrob i.1 x₂)) :=
          (congrArg fTilde (map_add (M.divFrob i.1) x₁ x₂)).trans (map_add fTilde _ _)
        exact (congrArg₂ (· - ·) hdiv h1).trans (by abel)
      map_smul' := fun w x => by
        have hsub : (⟨fTilde (w • x).1, hfTilde_fil i.1 (w • x).1 (w • x).2⟩ : Psucc.fil i.1) =
            w • ⟨fTilde x.1, hfTilde_fil i.1 x.1 x.2⟩ :=
          Subtype.ext (map_smul fTilde w x.1)
        have hdiv : Psucc.divFrob i.1 (Nat.le_of_lt i.2) ⟨fTilde (w • x).1, hfTilde_fil i.1 (w • x).1 (w • x).2⟩ =
            (wittFrob p k w) • Psucc.divFrob i.1 (Nat.le_of_lt i.2) ⟨fTilde x.1, hfTilde_fil i.1 x.1 x.2⟩ :=
          (congrArg (Psucc.divFrob i.1 (Nat.le_of_lt i.2)) hsub).trans (map_smulₛₗ _ w _)
        have h1 : fTilde (M.divFrob i.1 (w • x)) = (wittFrob p k w) • fTilde (M.divFrob i.1 x) :=
          (congrArg fTilde (map_smulₛₗ (M.divFrob i.1) w x)).trans (map_smul fTilde (wittFrob p k w) _)
        exact (congrArg₂ (· - ·) hdiv h1).trans (smul_sub (wittFrob p k w) _ _).symm }
  have hobs_exists : ∀ (i : Fin (p - 1)) (x : M.fil i.1),
      ∃ u : AcrisMod (p := p) 1, AcrisMod.mulPow (p := p) n u = asAcrisModU (n + 1) (obsRaw i x) := fun i x =>
    (AcrisMod.mem_range_mulPow_iff_proj_eq_zero (p := p) n _).mpr (hproj_zero i.1 (Nat.le_of_lt i.2) x)
  let obs : ∀ i : Fin (p - 1), M.fil i.1 →ₛₗ[wittFrob p k] P1.Carrier := fun i =>
    { toFun := fun x => (hobs_exists i x).choose
      map_add' := fun x₁ x₂ => by
        apply AcrisMod.mulPow_injective (p := p) n
        exact (hobs_exists i (x₁ + x₂)).choose_spec.trans <|
          (map_add (obsRaw i) x₁ x₂).trans <|
          (congrArg₂ (· + ·) (hobs_exists i x₁).choose_spec.symm (hobs_exists i x₂).choose_spec.symm).trans
          (map_add (AcrisMod.mulPow (p := p) n) _ _).symm
      map_smul' := fun w x => by
        apply AcrisMod.mulPow_injective (p := p) n
        have hsm : asAcrisModU (n + 1) (obsRaw i (w • x)) =
            AcrisMod.ofWittMod (p := p) ι (n + 1) (@WittMod.mk p ⟨hp.out⟩ k _ (n + 1) (wittFrob p k w)) *
              asAcrisModU (n + 1) (obsRaw i x) := map_smulₛₗ (obsRaw i) w x
        have hch : AcrisMod.mulPow (p := p) n (hobs_exists i x).choose = asAcrisModU (n + 1) (obsRaw i x) :=
          (hobs_exists i x).choose_spec
        calc AcrisMod.mulPow (p := p) n (hobs_exists i (w • x)).choose
            = asAcrisModU (n + 1) (obsRaw i (w • x)) := (hobs_exists i (w • x)).choose_spec
          _ = AcrisMod.ofWittMod (p := p) ι (n + 1) (@WittMod.mk p ⟨hp.out⟩ k _ (n + 1) (wittFrob p k w)) *
                asAcrisModU (n + 1) (obsRaw i x) := hsm
          _ = AcrisMod.ofWittMod (p := p) ι (n + 1) (@WittMod.mk p ⟨hp.out⟩ k _ (n + 1) (wittFrob p k w)) *
                AcrisMod.mulPow (p := p) n (hobs_exists i x).choose := congrArg _ hch.symm
          _ = AcrisMod.mulPow (p := p) n
                (AcrisMod.ofWittMod (p := p) ι 1 (@WittMod.mk p ⟨hp.out⟩ k _ 1 (wittFrob p k w)) *
                  (hobs_exists i x).choose) :=
              (AcrisMod.mulPow_ofWittMod (p := p) ι n (wittFrob p k w) (hobs_exists i x).choose).symm }
  refine ⟨obs, fun i x => (hobs_exists i x).choose_spec, fun i x hx => ?_⟩
  apply AcrisMod.mulPow_injective (p := p) n
  have h0_mp : AcrisMod.mulPow (p := p) n (0 : AcrisMod (p := p) 1) = 0 := map_zero _
  change AcrisMod.mulPow (p := p) n (asAcrisModU 1 (obs i ⟨x, M.fil_antitone (Nat.le_succ i.1) hx⟩)) =
    AcrisMod.mulPow (p := p) n (0 : AcrisMod (p := p) 1)
  rw [h0_mp]
  refine ((hobs_exists i ⟨x, M.fil_antitone (Nat.le_succ i.1) hx⟩).choose_spec).trans ?_
  have hA : AcrisMod.divFrob (p := p) (n + 1) i.1 (Nat.le_of_lt i.2)
      ⟨asAcrisModU (n + 1) (fTilde x), hfTilde_fil i.1 x (M.fil_antitone (Nat.le_succ i.1) hx)⟩ =
      p • AcrisMod.divFrob (p := p) (n + 1) (i.1 + 1) (Nat.succ_le_of_lt i.2)
        ⟨asAcrisModU (n + 1) (fTilde x), hfTilde_fil (i.1 + 1) x hx⟩ :=
    AcrisMod.divFrob_succ (p := p) (n + 1) (Nat.succ_le_of_lt i.2)
      ⟨asAcrisModU (n + 1) (fTilde x), hfTilde_fil (i.1 + 1) x hx⟩
  have hM : asAcrisModU (n + 1) (fTilde (M.divFrob i.1 ⟨x, M.fil_antitone (Nat.le_succ i.1) hx⟩)) =
      p • asAcrisModU (n + 1) (fTilde (M.divFrob (i.1 + 1) ⟨x, hx⟩)) :=
    (congrArg fTilde (M.divFrob_succ i.1 ⟨x, hx⟩)).trans (map_nsmul fTilde p _)
  obtain ⟨u, hu⟩ := (AcrisMod.mem_range_mulPow_iff_proj_eq_zero (p := p) n _).mpr
    (hproj_zero (i.1 + 1) (Nat.succ_le_of_lt i.2) ⟨x, hx⟩)
  refine (congrArg₂ (· - ·) hA hM).trans ?_
  have hp0 : (p : ℤ_[p]) • u = 0 := by
    rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
    have hp1 : (p : AcrisMod (p := p) 1) = 0 := by
      change AcrisMod.mk (p := p) 1 (p : Acris (p := p)) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [pow_one]; exact Ideal.subset_span rfl)
    rw [hp1, zero_mul]
  rw [← smul_sub, ← hu, ← map_nsmul, ← Nat.cast_smul_eq_nsmul ℤ_[p], hp0, map_zero]

/-- **Mod-`p` Obstruction Solution on a Finite Free `W(k)`-FL Module**:
given `M : FLModule (WittVector p k) (wittFrob p k) p` finite free and `p`-saturated, and
`wittFrob`-semilinear obstructions `obs i : M.fil i →ₛₗ[wittFrob p k] AcrisMod 1` vanishing
on `M.fil (i + 1)`, there exists a filtration-preserving `W(k)`-linear map `y : M →ₗ[W(k)] AcrisMod 1`
solving `AcrisMod.divFrob 1 i (y x) - y (M.divFrob i x) = obs i x`. -/
private lemma exists_modPObs_solution_witt
    {k : Type*} [Field k] [CharP k p] [PerfectRing k p]
    (ι : k →+* OFlat (p := p))
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p)
    (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (M : FLModule (WittVector p k) (wittFrob p k) p)
    [Module.Finite (WittVector p k) M.Carrier] [Module.Free (WittVector p k) M.Carrier]
    (hsat_p : ∀ (i : ℕ) (x : M.Carrier), (p : WittVector p k) • x ∈ M.fil i → x ∈ M.fil i)
    (obs : ∀ i : Fin (p - 1), M.fil i.1 →ₛₗ[wittFrob p k] (AcrisModUnramTarget.ofWitt (p := p) ι 1 ψ hfix).Carrier)
    (hobs_succ : ∀ (i : Fin (p - 1)) (x : M.Carrier) (hx : x ∈ M.fil (i.1 + 1)),
      obs i ⟨x, M.fil_antitone (Nat.le_succ i.1) hx⟩ = 0) :
    ∃ y : M.Carrier →ₗ[WittVector p k] (AcrisModUnramTarget.ofWitt (p := p) ι 1 ψ hfix).Carrier,
      (∀ (i : ℕ), i ≤ p - 1 → ∀ x : M.Carrier, x ∈ M.fil i →
        asAcrisModU 1 (y x) ∈ AcrisMod.fil (p := p) 1 i) ∧
      (∀ (i : Fin (p - 1)) (x : M.fil i.1) (hyx : asAcrisModU 1 (y x.1) ∈ AcrisMod.fil (p := p) 1 i.1),
        AcrisMod.divFrob (p := p) 1 i.1 (Nat.le_of_lt i.2) ⟨asAcrisModU 1 (y x.1), hyx⟩ -
          asAcrisModU 1 (y (M.divFrob i.1 x)) = asAcrisModU 1 (obs i x)) := by
  have : Fact p.Prime := ⟨hp.out⟩
  let hperf := perfectRing_frob_surj (p := p) k
  let eq1 : WittMod p k 1 ≃+* k := WittMod.equivModOne p hperf
  let M₁ := M.modPowWitt hsat_p 1
  let M_k : FLModule k (frobenius k p) p :=
    M₁.restrictScalars eq1.symm.toRingHom
      (WittMod.equivModOne_symm_frob (p := p) k hperf)
      (WittMod.frob_surjective p hperf 1)
  haveI : Module.Finite k M_k.Carrier := (modOne_witt_finite_and_finrank (p := p) M hsat_p).1
  letI : Module k (AcrisMod (p := p) 1) :=
    Module.compHom (AcrisMod (p := p) 1) ((AcrisMod.ofWittMod (p := p) ι 1).comp eq1.symm.toRingHom)
  let I : Ideal (WittVector p k) := Ideal.span {(p : WittVector p k) ^ 1}
  let qM : M.Carrier →ₗ[WittVector p k] (M.Carrier ⧸ (I • (⊤ : Submodule (WittVector p k) M.Carrier))) :=
    Submodule.mkQ (I • (⊤ : Submodule (WittVector p k) M.Carrier))
  have hobs_ker_p : ∀ (i : Fin (p - 1)) (x : M.fil i.1), qM x.1 = 0 → obs i x = 0 := by
    intro i x hx
    have hmem : x.1 ∈ I • (⊤ : Submodule (WittVector p k) M.Carrier) :=
      (Submodule.Quotient.mk_eq_zero _).mp hx
    have hex : ∃ z : M.Carrier, (p : WittVector p k) • z = x.1 := by
      refine Submodule.smul_induction_on hmem ?_ ?_
      · intro a ha m _
        dsimp only [I] at ha
        rw [pow_one] at ha
        rcases Ideal.mem_span_singleton.mp ha with ⟨q, rfl⟩
        exact ⟨q • m, by rw [smul_smul]⟩
      · rintro _ _ ⟨z₁, rfl⟩ ⟨z₂, rfl⟩
        exact ⟨z₁ + z₂, smul_add _ z₁ z₂⟩
    rcases hex with ⟨z, hz⟩
    have hz_fil : z ∈ M.fil i.1 := hsat_p i.1 z (hz.symm ▸ x.2)
    have hx_eq : x = (p : WittVector p k) • (⟨z, hz_fil⟩ : M.fil i.1) := Subtype.ext hz.symm
    have hsm := congrArg (obs i) hx_eq
    rw [map_smulₛₗ, map_natCast] at hsm
    rw [hsm]
    change AcrisMod.ofWittMod (p := p) ι 1 (WittMod.mk p k 1 (p : WittVector p k)) * asAcrisModU 1 (obs i ⟨z, hz_fil⟩) = 0
    have h0 : WittMod.mk p k 1 (p : WittVector p k) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [pow_one]; exact Ideal.subset_span rfl)
    rw [h0, map_zero, zero_mul]
  have hqM_fil_surj : ∀ (i : ℕ) (q : M_k.fil i), ∃ x : M.fil i, qM x.1 = q.1 := fun i q => by
    rcases q.2 with ⟨x, hx, hxq⟩
    exact ⟨⟨x, hx⟩, hxq⟩
  let cK : ∀ i : Fin (p - 1), M_k.fil i.1 →ₛₗ[frobenius k p] AcrisMod (p := p) 1 := fun i =>
    { toFun := fun q => asAcrisModU 1 (obs i (hqM_fil_surj i.1 q).choose)
      map_add' := fun q₁ q₂ => by
        let x₁ := (hqM_fil_surj i.1 q₁).choose
        let x₂ := (hqM_fil_surj i.1 q₂).choose
        let x₁₂ := (hqM_fil_surj i.1 (q₁ + q₂)).choose
        have h0 : qM (x₁₂ - (x₁ + x₂)).1 = 0 := by
          change qM (x₁₂.1 - (x₁.1 + x₂.1)) = 0
          rw [map_sub, map_add, (hqM_fil_surj i.1 (q₁ + q₂)).choose_spec,
            (hqM_fil_surj i.1 q₁).choose_spec, (hqM_fil_surj i.1 q₂).choose_spec]
          exact sub_self _
        have h := hobs_ker_p i (x₁₂ - (x₁ + x₂)) h0
        rw [map_sub, map_add] at h
        exact sub_eq_zero.mp h
      map_smul' := fun r q => by
        let x := (hqM_fil_surj i.1 q).choose
        let rx := (hqM_fil_surj i.1 (r • q)).choose
        let w : WittVector p k := WittVector.teichmuller p r
        have hw_mk : WittMod.mk p k 1 w = eq1.symm r := by
          apply eq1.injective
          rw [RingEquiv.apply_symm_apply, WittMod.equivModOne_mk, WittVector.teichmuller_coeff_zero]
        have h0 : qM (rx - w • x).1 = 0 := by
          change qM (rx.1 - w • x.1) = 0
          rw [map_sub, map_smul, (hqM_fil_surj i.1 (r • q)).choose_spec, (hqM_fil_surj i.1 q).choose_spec]
          let q1 : M₁.Carrier := q.1
          change (eq1.symm r) • q1 - (WittMod.mk p k 1 w) • q1 = 0
          rw [hw_mk, sub_self]
        have h := hobs_ker_p i (rx - w • x) h0
        rw [map_sub, map_smulₛₗ] at h
        have hsub := sub_eq_zero.mp h
        change asAcrisModU 1 (obs i rx) =
          AcrisMod.ofWittMod (p := p) ι 1 (eq1.symm (frobenius k p r)) * asAcrisModU 1 (obs i x)
        have hfw : WittMod.mk p k 1 (wittFrob p k w) = eq1.symm (frobenius k p r) := by
          rw [← WittMod.frob_mk, hw_mk, WittMod.equivModOne_symm_frob (p := p) k hperf]
        rw [← hfw]
        exact hsub }
  have hcK_apply : ∀ (i : Fin (p - 1)) (x : M.fil i.1),
      cK i ⟨qM x.1, ⟨x.1, x.2, rfl⟩⟩ = asAcrisModU 1 (obs i x) := by
    intro i x
    let q : M_k.fil i.1 := ⟨qM x.1, ⟨x.1, x.2, rfl⟩⟩
    let x' := (hqM_fil_surj i.1 q).choose
    have h0 : qM (x' - x).1 = 0 := by
      change qM (x'.1 - x.1) = 0
      rw [map_sub, (hqM_fil_surj i.1 q).choose_spec, sub_self]
    have h := hobs_ker_p i (x' - x) h0
    rw [map_sub] at h
    exact sub_eq_zero.mp h
  have hcK_succ : ∀ (i : Fin (p - 1)) (q : M_k.Carrier) (hq : q ∈ M_k.fil (i.1 + 1)),
      cK i ⟨q, M_k.fil_antitone (Nat.le_succ i.1) hq⟩ = 0 := by
    intro i q hq
    obtain ⟨x, hx⟩ := hqM_fil_surj (i.1 + 1) ⟨q, hq⟩
    have hq_eq : (⟨q, M_k.fil_antitone (Nat.le_succ i.1) hq⟩ : M_k.fil i.1) =
        ⟨qM x.1, ⟨x.1, M.fil_antitone (Nat.le_succ i.1) x.2, rfl⟩⟩ :=
      Subtype.ext hx.symm
    rw [hq_eq, hcK_apply i ⟨x.1, M.fil_antitone (Nat.le_succ i.1) x.2⟩]
    exact hobs_succ i x.1 x.2
  obtain ⟨yK, hyK_fil, hyK_eq⟩ := modPObsSurj_field_of_finite (p := p) ι M_k cK hcK_succ
  let y : M.Carrier →ₗ[WittVector p k] (AcrisModUnramTarget.ofWitt (p := p) ι 1 ψ hfix).Carrier :=
    { toFun := fun x => yK (qM x)
      map_add' := fun x₁ x₂ => (congrArg yK (map_add qM x₁ x₂)).trans (map_add yK _ _)
      map_smul' := fun w x => by
        let qxK : M_k.Carrier := qM x
        let qx1 : M₁.Carrier := qM x
        have hq : (qM (w • x) : M_k.Carrier) = (w.coeff 0) • qxK := by
          change (WittMod.mk p k 1 w) • qx1 = (eq1.symm (w.coeff 0)) • qx1
          congr 1
          apply eq1.injective
          rw [RingEquiv.apply_symm_apply, WittMod.equivModOne_mk]
        have h1 := (congrArg yK hq).trans (map_smul yK (w.coeff 0) qxK)
        change yK (qM (w • x)) = AcrisMod.ofWittMod (p := p) ι 1 (WittMod.mk p k 1 w) * yK (qM x)
        have hw : eq1.symm (w.coeff 0) = WittMod.mk p k 1 w := by
          apply eq1.injective
          rw [RingEquiv.apply_symm_apply, WittMod.equivModOne_mk]
        rw [← hw]
        exact h1 }
  refine ⟨y, fun i hi x hx => hyK_fil i hi (qM x) ⟨x, hx, rfl⟩, fun i x hyx => ?_⟩
  have hdiv_M₁ : M_k.divFrob i.1 ⟨qM x.1, ⟨x.1, x.2, rfl⟩⟩ = qM (M.divFrob i.1 x) :=
    FLModule.modPowWitt_divFrob_mk (p := p) M hsat_p 1 i.1 x.1 x.2 ⟨qM x.1, ⟨x.1, x.2, rfl⟩⟩ rfl
  have hsol := hyK_eq i ⟨qM x.1, ⟨x.1, x.2, rfl⟩⟩ hyx
  rw [hdiv_M₁, hcK_apply i x] at hsol
  exact hsol

private lemma acrisMod_sub_rearr_u (n : ℕ) (a b c d : AcrisMod (p := p) n) (h : a - b = c - d) :
    d - b = c - a := by
  rw [sub_eq_sub_iff_sub_eq_sub] at h
  rw [← neg_inj, neg_sub, neg_sub]
  exact h.symm

set_option maxHeartbeats 2000000 in
/-- **Unramified Transition Surjectivity (`hsurj`)** (Fontaine–Laffaille 1982, §3 & §8.3):
for any perfect field `k` of char `p` (in particular any finite field `k = 𝔽_{p^f}`, `f ≥ 1`),
any `ι : k →+* OFlat (p := p)` fixed by `ψ : Γ →* Gp p`, any finite free `p`-saturated `W(k)`-FL
module `M`, and every `n : ℕ`, the transition map
`TcrisHom.projAcrisModUnram ι ψ hfix M (Nat.le_succ n) : T_{n+1} → T_n` is surjective. -/
theorem TcrisHom.projAcrisModUnram_surjective
    {k : Type*} [Field k] [CharP k p] [PerfectRing k p]
    (ι : k →+* OFlat (p := p))
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p)
    (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (M : FLModule (WittVector p k) (wittFrob p k) p)
    [Module.Finite (WittVector p k) M.Carrier] [Module.Free (WittVector p k) M.Carrier]
    (hsat_p : ∀ (i : ℕ) (x : M.Carrier), (p : WittVector p k) • x ∈ M.fil i → x ∈ M.fil i)
    (n : ℕ) :
    Function.Surjective (TcrisHom.projAcrisModUnram (p := p) ι ψ hfix M (Nat.le_succ n)) := by
  intro fn
  obtain ⟨fTilde, hfTilde_proj, hfTilde_fil⟩ :=
    exists_filPreserving_lift_witt (p := p) ι ψ hfix M hsat_p n fn
  obtain ⟨obs, hobs_spec, hobs_succ⟩ :=
    exists_obs_of_filPreserving_lift_witt (p := p) ι ψ hfix M n fn fTilde hfTilde_proj hfTilde_fil
  obtain ⟨y, hy_fil, hy_eq⟩ := exists_modPObs_solution_witt (p := p) ι ψ hfix M hsat_p obs hobs_succ
  let Psucc := AcrisModUnramTarget.ofWitt (p := p) ι (n + 1) ψ hfix
  let mulPowY : M.Carrier →ₗ[WittVector p k] Psucc.Carrier :=
    { toFun := fun x => AcrisMod.mulPow (p := p) n (asAcrisModU 1 (y x))
      map_add' := fun x₁ x₂ => (congrArg (AcrisMod.mulPow (p := p) n) (map_add y x₁ x₂)).trans
        (map_add (AcrisMod.mulPow (p := p) n) _ _)
      map_smul' := fun w x => by
        change AcrisMod.mulPow (p := p) n (asAcrisModU 1 (y (w • x))) =
          AcrisMod.ofWittMod (p := p) ι (n + 1) (@WittMod.mk p ⟨hp.out⟩ k _ (n + 1) w) *
            AcrisMod.mulPow (p := p) n (asAcrisModU 1 (y x))
        have hyw : asAcrisModU 1 (y (w • x)) =
            AcrisMod.ofWittMod (p := p) ι 1 (@WittMod.mk p ⟨hp.out⟩ k _ 1 w) * asAcrisModU 1 (y x) :=
          y.map_smul' w x
        rw [hyw]
        exact AcrisMod.mulPow_ofWittMod (p := p) ι n w (asAcrisModU 1 (y x)) }
  let f_succ_lin : M.Carrier →ₗ[WittVector p k] Psucc.Carrier := fTilde - mulPowY
  have hf_succ_fil : ∀ (i : ℕ), i ≤ p - 1 → Submodule.map f_succ_lin (M.fil i) ≤ Psucc.fil i := by
    intro i hi
    rintro _ ⟨x, hx, rfl⟩
    refine Submodule.sub_mem (Psucc.fil i) (hfTilde_fil i x hx) ?_
    exact AcrisMod.mulPow_mem_fil (p := p) n i (hy_fil i hi x hx)
  let f_succ : TcrisHom M Psucc :=
    { toLinearMap := f_succ_lin
      map_fil := hf_succ_fil
      comm_divFrob := fun i hi x => by
        by_cases hilt : i < p - 1
        · have hyx : asAcrisModU 1 (y x.1) ∈ AcrisMod.fil (p := p) 1 i := hy_fil i hi x.1 x.2
          have hsub : (⟨asAcrisModU (n + 1) (f_succ_lin x.1), hf_succ_fil i hi (Submodule.mem_map_of_mem x.2)⟩ :
              (AcrisMod.fil (p := p) (n + 1) i).restrictScalars ℤ_[p]) =
              ⟨asAcrisModU (n + 1) (fTilde x.1), hfTilde_fil i x.1 x.2⟩ -
              ⟨AcrisMod.mulPow (p := p) n (asAcrisModU 1 (y x.1)), AcrisMod.mulPow_mem_fil (p := p) n i hyx⟩ :=
            Subtype.ext rfl
          have hhi_eq : AcrisMod.divFrob (p := p) (n + 1) i hi =
              AcrisMod.divFrob (p := p) (n + 1) i (Nat.le_of_lt hilt) :=
            congrArg (AcrisMod.divFrob (p := p) (n + 1) i) (Subsingleton.elim hi (Nat.le_of_lt hilt))
          have hdiv : AcrisMod.divFrob (p := p) (n + 1) i hi
              ⟨asAcrisModU (n + 1) (f_succ_lin x.1), hf_succ_fil i hi (Submodule.mem_map_of_mem x.2)⟩ =
              AcrisMod.divFrob (p := p) (n + 1) i (Nat.le_of_lt hilt)
                ⟨asAcrisModU (n + 1) (fTilde x.1), hfTilde_fil i x.1 x.2⟩ -
              AcrisMod.mulPow (p := p) n (AcrisMod.divFrob (p := p) 1 i (Nat.le_of_lt hilt) ⟨asAcrisModU 1 (y x.1), hyx⟩) := by
            rw [hhi_eq]
            exact (congrArg (AcrisMod.divFrob (p := p) (n + 1) i (Nat.le_of_lt hilt)) hsub).trans <|
              (map_sub (AcrisMod.divFrob (p := p) (n + 1) i (Nat.le_of_lt hilt)) _ _).trans <|
              congrArg (AcrisMod.divFrob (p := p) (n + 1) i (Nat.le_of_lt hilt)
                ⟨asAcrisModU (n + 1) (fTilde x.1), hfTilde_fil i x.1 x.2⟩ - ·)
                (AcrisMod.mulPow_divFrob (p := p) n i (Nat.le_of_lt hilt) ⟨asAcrisModU 1 (y x.1), hyx⟩).symm
          have hsol := hy_eq ⟨i, hilt⟩ x hyx
          have hobs := hobs_spec ⟨i, hilt⟩ x
          dsimp only at hsol hobs
          rw [← hsol, map_sub] at hobs
          change asAcrisModU (n + 1) (fTilde (M.divFrob i x)) -
              AcrisMod.mulPow (p := p) n (asAcrisModU 1 (y (M.divFrob i x))) =
            AcrisMod.divFrob (p := p) (n + 1) i hi
              ⟨asAcrisModU (n + 1) (f_succ_lin x.1), hf_succ_fil i hi (Submodule.mem_map_of_mem x.2)⟩
          rw [hdiv]
          exact acrisMod_sub_rearr_u (p := p) (n + 1) _ _ _ _ hobs
        · have hi_eq : i = p - 1 := by omega
          subst hi_eq
          have hx0 : x = 0 := Subtype.ext (by rcases x with ⟨v, hv⟩; rw [M.fil_top, Submodule.mem_bot] at hv; exact hv)
          subst hx0
          have h0 : (⟨asAcrisModU (n + 1) (f_succ_lin (0 : M.fil (p - 1)).1),
              hf_succ_fil (p - 1) hi (Submodule.mem_map_of_mem (0 : M.fil (p - 1)).2)⟩ :
              (AcrisMod.fil (p := p) (n + 1) (p - 1)).restrictScalars ℤ_[p]) = 0 :=
            Subtype.ext (map_zero f_succ_lin)
          have h1 : f_succ_lin (M.divFrob (p - 1) 0) = 0 :=
            (congrArg f_succ_lin (map_zero (M.divFrob (p - 1)))).trans (map_zero f_succ_lin)
          have h2 : AcrisMod.divFrob (p := p) (n + 1) (p - 1) hi
              ⟨asAcrisModU (n + 1) (f_succ_lin (0 : M.fil (p - 1)).1),
               hf_succ_fil (p - 1) hi (Submodule.mem_map_of_mem (0 : M.fil (p - 1)).2)⟩ = 0 :=
            (congrArg (AcrisMod.divFrob (p := p) (n + 1) (p - 1) hi) h0).trans (map_zero _)
          exact h1.trans h2.symm }
  refine ⟨f_succ, ?_⟩
  ext x
  rw [TcrisHom.projAcrisModUnram_apply]
  change AcrisMod.proj (p := p) (Nat.le_succ n)
    (asAcrisModU (n + 1) (fTilde x) - AcrisMod.mulPow (p := p) n (asAcrisModU 1 (y x))) =
    asAcrisModU n (fn.toLinearMap x)
  rw [map_sub, hfTilde_proj x]
  have h0 : AcrisMod.proj (p := p) (Nat.le_succ n) (AcrisMod.mulPow (p := p) n (asAcrisModU 1 (y x))) = 0 :=
    (AcrisMod.mem_range_mulPow_iff_proj_eq_zero (p := p) n _).mp ⟨asAcrisModU 1 (y x), rfl⟩
  rw [h0]
  exact sub_zero (asAcrisModU n (fn.toLinearMap x))

end Section4UnramTransitionSurjectivity

/-! ============================================================================================
## Section 5: Arbitrary-Level Cardinality `|T_n| = p^{n * d}`, `ℤ_[p]`-Basis, & Mod-`p^n` Bijectivity
============================================================================================ -/

section Section5UnramBasisAndBijectivity

variable {p : ℕ} [hp : ThePrime p]

/-- Exact-sequence inclusion `T_1 →ₗ[ℤ_[p]] T_{n+1}` via `AcrisMod.mulPow n`. -/
def TcrisHom.mulPowUnram {k : Type*} [CommRing k] [CharP k p]
    (ι : k →+* OFlat (p := p))
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p)
    (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (M : FLModule (WittVector p k) (wittFrob p k) p) (n : ℕ) :
    TcrisHom M (AcrisModUnramTarget.ofWitt (p := p) ι 1 ψ hfix) →ₗ[ℤ_[p]]
      TcrisHom M (AcrisModUnramTarget.ofWitt (p := p) ι (n + 1) ψ hfix) where
  toFun f :=
    { toLinearMap :=
        { toFun := fun x => AcrisMod.mulPow (p := p) n (asAcrisModU 1 (f.toLinearMap x))
          map_add' := fun x₁ x₂ => (congrArg (AcrisMod.mulPow (p := p) n) (map_add f.toLinearMap x₁ x₂)).trans
            (map_add (AcrisMod.mulPow (p := p) n) _ _)
          map_smul' := fun w x => by
            change AcrisMod.mulPow (p := p) n (asAcrisModU 1 (f.toLinearMap (w • x))) =
              AcrisMod.ofWittMod (p := p) ι (n + 1) (@WittMod.mk p ⟨hp.out⟩ k _ (n + 1) w) *
                AcrisMod.mulPow (p := p) n (asAcrisModU 1 (f.toLinearMap x))
            have hf : asAcrisModU 1 (f.toLinearMap (w • x)) =
                AcrisMod.ofWittMod (p := p) ι 1 (@WittMod.mk p ⟨hp.out⟩ k _ 1 w) *
                  asAcrisModU 1 (f.toLinearMap x) := f.toLinearMap.map_smul' w x
            rw [hf]
            exact AcrisMod.mulPow_ofWittMod (p := p) ι n w _ }
      map_fil := fun r hr => by
        rintro _ ⟨x, hx, rfl⟩
        exact AcrisMod.mulPow_mem_fil (p := p) n r (f.map_fil r hr ⟨x, hx, rfl⟩)
      comm_divFrob := fun r hr x => by
        change AcrisMod.mulPow (p := p) n (asAcrisModU 1 (f.toLinearMap (M.divFrob r x))) =
          AcrisMod.divFrob (p := p) (n + 1) r hr
            ⟨AcrisMod.mulPow (p := p) n (asAcrisModU 1 (f.toLinearMap x.1)),
              AcrisMod.mulPow_mem_fil (p := p) n r (f.map_fil r hr ⟨x.1, x.2, rfl⟩)⟩
        have hc := f.comm_divFrob r hr x
        exact (congrArg (AcrisMod.mulPow (p := p) n) hc).trans
          (AcrisMod.mulPow_divFrob (p := p) n r hr ⟨asAcrisModU 1 (f.toLinearMap x.1), f.map_fil r hr ⟨x.1, x.2, rfl⟩⟩) }
  map_add' _ _ := TcrisHom.ext fun _ => map_add (AcrisMod.mulPow (p := p) n) _ _
  map_smul' c f := TcrisHom.ext fun x => by
    change AcrisMod.mulPow (p := p) n (asAcrisModU 1 ((c • f).toLinearMap x)) =
      c • AcrisMod.mulPow (p := p) n (asAcrisModU 1 (f.toLinearMap x))
    rw [TcrisHom.smul_acrisModUnramOfWitt_apply]
    exact map_smul (AcrisMod.mulPow (p := p) n) c (asAcrisModU 1 (f.toLinearMap x))

/-- Exactness `0 → T_1 → T_{n+1} → T_n` at `T_1` and `T_{n+1}`. -/
lemma TcrisHom.mulPowUnram_exact {k : Type*} [CommRing k] [CharP k p]
    (ι : k →+* OFlat (p := p))
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p)
    (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (M : FLModule (WittVector p k) (wittFrob p k) p) (n : ℕ) :
    Function.Injective (TcrisHom.mulPowUnram (p := p) ι ψ hfix M n) ∧
    ∀ f : TcrisHom M (AcrisModUnramTarget.ofWitt (p := p) ι (n + 1) ψ hfix),
      TcrisHom.projAcrisModUnram (p := p) ι ψ hfix M (Nat.le_succ n) f = 0 ↔
        ∃ g, TcrisHom.mulPowUnram (p := p) ι ψ hfix M n g = f := by
  constructor
  · intro g₁ g₂ h
    ext x
    exact AcrisMod.mulPow_injective (p := p) n (congrArg (fun t => asAcrisModU (n + 1) (t.toLinearMap x)) h)
  · intro f
    constructor
    · intro hf
      have hex : ∀ x : M.Carrier, ∃ u : AcrisMod (p := p) 1,
          AcrisMod.mulPow (p := p) n u = asAcrisModU (n + 1) (f.toLinearMap x) := fun x => by
        have h0 := congrArg (fun t => asAcrisModU n (t.toLinearMap x)) hf
        rw [TcrisHom.projAcrisModUnram_apply] at h0
        exact (AcrisMod.mem_range_mulPow_iff_proj_eq_zero (p := p) n _).mpr h0
      choose gFun hgFun using hex
      let P1 := AcrisModUnramTarget.ofWitt (p := p) ι 1 ψ hfix
      let gLin : M.Carrier →ₗ[WittVector p k] P1.Carrier :=
        { toFun := gFun
          map_add' := fun x₁ x₂ => AcrisMod.mulPow_injective (p := p) n (by
            change AcrisMod.mulPow (p := p) n (gFun (x₁ + x₂)) =
              AcrisMod.mulPow (p := p) n (gFun x₁ + gFun x₂)
            rw [map_add, hgFun, hgFun, hgFun, map_add]; rfl)
          map_smul' := fun w x => AcrisMod.mulPow_injective (p := p) n (by
            change AcrisMod.mulPow (p := p) n (gFun (w • x)) =
              AcrisMod.mulPow (p := p) n (AcrisMod.ofWittMod (p := p) ι 1 (@WittMod.mk p ⟨hp.out⟩ k _ 1 w) * gFun x)
            rw [AcrisMod.mulPow_ofWittMod, hgFun, hgFun]
            exact f.toLinearMap.map_smul' w x) }
      have hg_fil : ∀ (r : ℕ) (hr : r ≤ p - 1), Submodule.map gLin (M.fil r) ≤ P1.fil r := by
        intro r hr
        rintro _ ⟨x, hx, rfl⟩
        have hmem : AcrisMod.mulPow (p := p) n (gFun x) ∈ AcrisMod.fil (p := p) (n + 1) r := by
          rw [hgFun x]; exact f.map_fil r hr ⟨x, hx, rfl⟩
        obtain ⟨a, ha, ha_eq⟩ := (AcrisMod.mem_fil_iff (p := p) (n + 1) r _).mp hmem
        obtain ⟨b, hb_eq⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {(p : Acris (p := p)) ^ 1}) (gFun x)
        have hb_mk : AcrisMod.mk (p := p) 1 b = gFun x := hb_eq
        have hmk : AcrisMod.mk (p := p) (n + 1) ((p : Acris (p := p)) ^ n * b) = AcrisMod.mk (p := p) (n + 1) a := by
          rw [← AcrisMod.mulPow_mk, hb_mk, ha_eq]
        rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hmk) with ⟨q, hq⟩
        have hpb_pd : (p : Acris (p := p)) ^ n * (b - (p : Acris (p := p)) * q) ∈ Acris.pdFil (p := p) r := by
          have heq : (p : Acris (p := p)) ^ n * (b - (p : Acris (p := p)) * q) = a := by
            have hpow : (p : Acris (p := p)) ^ (n + 1) = (p : Acris (p := p)) ^ n * (p : Acris (p := p)) := pow_succ _ n
            linear_combination hq - q * hpow
          rw [heq]; exact ha
        have hb_pd : b - (p : Acris (p := p)) * q ∈ Acris.pdFil (p := p) r :=
          Acris.pdFil_p_pow_saturated (by omega) n hpb_pd
        have hgb : gFun x = AcrisMod.mk (p := p) 1 (b - (p : Acris (p := p)) * q) := by
          rw [← hb_mk, map_sub, map_mul]
          have hp0 : AcrisMod.mk (p := p) 1 (p : Acris (p := p)) = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [pow_one]; exact Ideal.subset_span rfl)
          rw [hp0, zero_mul, sub_zero]
        change gFun x ∈ AcrisMod.fil (p := p) 1 r
        rw [hgb]
        exact Ideal.mem_map_of_mem (AcrisMod.mk (p := p) 1).toRingHom hb_pd
      refine ⟨{ toLinearMap := gLin
                map_fil := hg_fil
                comm_divFrob := fun r hr x => AcrisMod.mulPow_injective (p := p) n (by
                  change AcrisMod.mulPow (p := p) n (gFun (M.divFrob r x)) =
                    AcrisMod.mulPow (p := p) n (AcrisMod.divFrob (p := p) 1 r hr ⟨gFun x.1, hg_fil r hr ⟨x.1, x.2, rfl⟩⟩)
                  rw [hgFun (M.divFrob r x),
                    AcrisMod.mulPow_divFrob (p := p) n r hr ⟨gFun x.1, hg_fil r hr ⟨x.1, x.2, rfl⟩⟩]
                  have hsub : (⟨AcrisMod.mulPow (p := p) n (gFun x.1),
                      AcrisMod.mulPow_mem_fil (p := p) n r (hg_fil r hr ⟨x.1, x.2, rfl⟩)⟩ :
                      (AcrisMod.fil (p := p) (n + 1) r).restrictScalars ℤ_[p]) =
                      ⟨asAcrisModU (n + 1) (f.toLinearMap x.1), f.map_fil r hr ⟨x.1, x.2, rfl⟩⟩ :=
                    Subtype.ext (hgFun x.1)
                  rw [hsub]
                  exact f.comm_divFrob r hr x) },
        TcrisHom.ext fun x => hgFun x⟩
    · rintro ⟨g, rfl⟩
      ext x
      exact (AcrisMod.mem_range_mulPow_iff_proj_eq_zero (p := p) n _).mp ⟨asAcrisModU 1 (g.toLinearMap x), rfl⟩

/-- **Finite-Level Cardinality `|T_n| = p^{n * d}` over `W(k)`** for all `n : ℕ`. -/
theorem TcrisHom.natCard_acrisModUnram_eq_pow_unconditional
    {k : Type*} [Field k] [CharP k p] [PerfectRing k p]
    (ι : k →+* OFlat (p := p))
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p)
    (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (M : FLModule (WittVector p k) (wittFrob p k) p)
    [Module.Finite (WittVector p k) M.Carrier] [Module.Free (WittVector p k) M.Carrier]
    (hsat_p : ∀ (i : ℕ) (x : M.Carrier), (p : WittVector p k) • x ∈ M.fil i → x ∈ M.fil i)
    (d : ℕ) (hd : Module.finrank (WittVector p k) M.Carrier = d) :
    ∀ n : ℕ,
      Finite (TcrisHom M (AcrisModUnramTarget.ofWitt (p := p) ι n ψ hfix)) ∧
      Nat.card (TcrisHom M (AcrisModUnramTarget.ofWitt (p := p) ι n ψ hfix)) = p ^ (n * d) := by
  obtain ⟨hfin1, hcard1⟩ :=
    TcrisHom.finite_and_natCard_modOne_unram_eq_pow (p := p) ι ψ hfix M hsat_p
  rw [hd] at hcard1
  intro n
  induction n with
  | zero =>
    have hsubA : Subsingleton (AcrisMod (p := p) 0) := by
      refine ⟨fun x y => ?_⟩
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {(p : Acris (p := p)) ^ 0}) x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {(p : Acris (p := p)) ^ 0}) y
      exact Ideal.Quotient.eq.mpr (by rw [pow_zero, Ideal.span_singleton_one]; trivial)
    have hsubT : Subsingleton (TcrisHom M (AcrisModUnramTarget.ofWitt (p := p) ι 0 ψ hfix)) :=
      ⟨fun f₁ f₂ => TcrisHom.ext fun m => hsubA.elim _ _⟩
    exact ⟨Finite.of_subsingleton, by rw [zero_mul, pow_zero]; exact Nat.card_unique⟩
  | succ n ih =>
    obtain ⟨hfin_n, hcard_n⟩ := ih
    have hsurj := TcrisHom.projAcrisModUnram_surjective (p := p) ι ψ hfix M hsat_p n
    obtain ⟨hinj, hex⟩ := TcrisHom.mulPowUnram_exact (p := p) ι ψ hfix M n
    choose sec hsec using hsurj
    let iHom := (TcrisHom.mulPowUnram (p := p) ι ψ hfix M n).toAddMonoidHom
    let πHom := (TcrisHom.projAcrisModUnram (p := p) ι ψ hfix M (Nat.le_succ n)).toAddMonoidHom
    have hbij : Function.Bijective (fun q :
        TcrisHom M (AcrisModUnramTarget.ofWitt (p := p) ι 1 ψ hfix) ×
        TcrisHom M (AcrisModUnramTarget.ofWitt (p := p) ι n ψ hfix) => iHom q.1 + sec q.2) := by
      constructor
      · rintro ⟨a₁, c₁⟩ ⟨a₂, c₂⟩ h
        have hc : c₁ = c₂ := by
          have h1 := congrArg πHom h
          rw [map_add, map_add] at h1
          have hsec1 : πHom (sec c₁) = c₁ := hsec c₁
          have hsec2 : πHom (sec c₂) = c₂ := hsec c₂
          have hi1 : πHom (iHom a₁) = 0 := (hex (iHom a₁)).mpr ⟨a₁, rfl⟩
          have hi2 : πHom (iHom a₂) = 0 := (hex (iHom a₂)).mpr ⟨a₂, rfl⟩
          simpa [hi1, hi2, hsec1, hsec2] using h1
        subst hc
        exact Prod.ext (hinj (add_right_cancel h)) rfl
      · intro b
        have h0 : πHom (b - sec (πHom b)) = 0 := by
          rw [map_sub]
          have hsb : πHom (sec (πHom b)) = πHom b := hsec (πHom b)
          rw [hsb, sub_self]
        rcases (hex (b - sec (πHom b))).mp h0 with ⟨a, ha⟩
        exact ⟨(a, πHom b), by
          change TcrisHom.mulPowUnram (p := p) ι ψ hfix M n a + sec (πHom b) = b
          rw [ha, sub_add_cancel]⟩
    let e := Equiv.ofBijective _ hbij
    refine ⟨Finite.of_equiv _ e, ?_⟩
    rw [← Nat.card_congr e, Nat.card_prod, hcard1, hcard_n, ← pow_add, Nat.succ_mul, add_comm]

/-- `ZMod p`-module structure on `TcrisHom M (AcrisModUnramTarget.ofWitt ι 1 ψ hfix)`. -/
@[instance_reducible]
def TcrisHom.instModuleZModOneUnram {k : Type*} [CommRing k] [CharP k p]
    (ι : k →+* OFlat (p := p))
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p)
    (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (M : FLModule (WittVector p k) (wittFrob p k) p) :
    Module (ZMod p) (TcrisHom M (AcrisModUnramTarget.ofWitt (p := p) ι 1 ψ hfix)) :=
  haveI : Fact p.Prime := ⟨hp.out⟩
  { smul := fun c f => (c.val : ℤ_[p]) • f
    one_smul := fun f => by
      have h1 : ((1 : ZMod p).val : ℤ_[p]) = 1 := by
        rw [ZMod.val_one]; simp
      change ((1 : ZMod p).val : ℤ_[p]) • f = f
      rw [h1, one_smul]
    mul_smul := fun c₁ c₂ f => by
      ext m
      have hp0 : (p : AcrisMod (p := p) 1) = 0 := by
        change AcrisMod.mk (p := p) 1 (p : Acris (p := p)) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [pow_one]; exact Ideal.subset_span rfl)
      change asAcrisModU 1 ((((c₁ * c₂).val : ℤ_[p]) • f).toLinearMap m) =
        asAcrisModU 1 (((c₁.val : ℤ_[p]) • ((c₂.val : ℤ_[p]) • f)).toLinearMap m)
      rw [TcrisHom.smul_acrisModUnramOfWitt_apply, TcrisHom.smul_acrisModUnramOfWitt_apply,
        TcrisHom.smul_acrisModUnramOfWitt_apply, smul_smul, Algebra.smul_def, Algebra.smul_def,
        map_mul, map_natCast, map_natCast, map_natCast]
      have hdiv : ((c₁ * c₂).val : ℤ) ≡ (c₁.val * c₂.val : ℤ) [ZMOD p] := by
        rw [← ZMod.intCast_eq_intCast_iff]; simp
      rcases Int.modEq_iff_dvd.mp hdiv.symm with ⟨q, hq⟩
      have hcast : ((c₁ * c₂).val : AcrisMod (p := p) 1) =
          (c₁.val : AcrisMod (p := p) 1) * (c₂.val : AcrisMod (p := p) 1) := by
        have hq' := congrArg (Int.cast (R := AcrisMod (p := p) 1)) hq
        simp only [Int.cast_sub, Int.cast_natCast, Int.cast_mul, hp0, zero_mul] at hq'
        exact sub_eq_zero.mp hq'
      rw [hcast]
    smul_zero := fun c => smul_zero (c.val : ℤ_[p])
    smul_add := fun c f₁ f₂ => smul_add (c.val : ℤ_[p]) f₁ f₂
    add_smul := fun c₁ c₂ f => by
      ext m
      have hp0 : (p : AcrisMod (p := p) 1) = 0 := by
        change AcrisMod.mk (p := p) 1 (p : Acris (p := p)) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [pow_one]; exact Ideal.subset_span rfl)
      change asAcrisModU 1 ((((c₁ + c₂).val : ℤ_[p]) • f).toLinearMap m) =
        asAcrisModU 1 (((c₁.val : ℤ_[p]) • f).toLinearMap m) +
        asAcrisModU 1 (((c₂.val : ℤ_[p]) • f).toLinearMap m)
      rw [TcrisHom.smul_acrisModUnramOfWitt_apply, TcrisHom.smul_acrisModUnramOfWitt_apply,
        TcrisHom.smul_acrisModUnramOfWitt_apply, ← add_smul, Algebra.smul_def, Algebra.smul_def,
        map_add, map_natCast, map_natCast, map_natCast]
      have hdiv : ((c₁ + c₂).val : ℤ) ≡ (c₁.val + c₂.val : ℤ) [ZMOD p] := by
        rw [← ZMod.intCast_eq_intCast_iff]; simp
      rcases Int.modEq_iff_dvd.mp hdiv.symm with ⟨q, hq⟩
      have hcast : ((c₁ + c₂).val : AcrisMod (p := p) 1) =
          (c₁.val : AcrisMod (p := p) 1) + (c₂.val : AcrisMod (p := p) 1) := by
        have hq' := congrArg (Int.cast (R := AcrisMod (p := p) 1)) hq
        simp only [Int.cast_sub, Int.cast_natCast, Int.cast_add, Int.cast_mul, hp0, zero_mul] at hq'
        exact sub_eq_zero.mp hq'
      rw [hcast]
    zero_smul := fun f => by
      change ((0 : ZMod p).val : ℤ_[p]) • f = 0
      simp }

/-- Helper: `ℤ_[p]` is `p`-adically complete (every `p`-adic Cauchy sequence converges in `ℤ_[p]`). -/
private lemma padicInt_exists_limit_of_cauchy_pow_unram (S : ℕ → ℤ_[p])
    (hcauchy : ∀ {m n : ℕ}, m ≤ n → (p : ℤ_[p]) ^ m ∣ S n - S m) :
    ∃ c : ℤ_[p], ∀ k : ℕ, (p : ℤ_[p]) ^ k ∣ c - S k := by
  have : Fact p.Prime := ⟨hp.out⟩
  have hnorm_p : ‖(p : ℤ_[p])‖ = (p : ℝ)⁻¹ := by
    change ‖((p : ℤ_[p]) : ℚ_[p])‖ = (p : ℝ)⁻¹
    simp [Padic.norm_p]
  have hcauchySeq : CauchySeq S := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hp1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp.out.one_lt
    have hinv_lt : ((p : ℝ)⁻¹) < 1 := inv_lt_one_of_one_lt₀ hp1
    have hinv_nonneg : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hinv_lt
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    have hle : ‖S m - S n‖ ≤ ((p : ℝ)⁻¹) ^ N := by
      rcases le_total m n with hmn | hnm
      · rcases hcauchy (hm.trans hmn) with ⟨w₁, hw₁⟩
        rcases hcauchy hm with ⟨w₂, hw₂⟩
        have hdiff : S m - S n = (p : ℤ_[p]) ^ N * (w₂ - w₁) := by linear_combination hw₂ - hw₁
        rw [hdiff, norm_mul, norm_pow, hnorm_p]
        calc ((p : ℝ)⁻¹) ^ N * ‖w₂ - w₁‖ ≤ ((p : ℝ)⁻¹) ^ N * 1 :=
              mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (pow_nonneg hinv_nonneg N)
          _ = ((p : ℝ)⁻¹) ^ N := mul_one _
      · rcases hcauchy (hn.trans hnm) with ⟨w₁, hw₁⟩
        rcases hcauchy hn with ⟨w₂, hw₂⟩
        have hdiff : S m - S n = (p : ℤ_[p]) ^ N * (w₁ - w₂) := by linear_combination hw₁ - hw₂
        rw [hdiff, norm_mul, norm_pow, hnorm_p]
        calc ((p : ℝ)⁻¹) ^ N * ‖w₁ - w₂‖ ≤ ((p : ℝ)⁻¹) ^ N * 1 :=
              mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (pow_nonneg hinv_nonneg N)
          _ = ((p : ℝ)⁻¹) ^ N := mul_one _
    exact hle.trans_lt hN
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete hcauchySeq
  refine ⟨c, fun k => ?_⟩
  rw [Metric.tendsto_atTop] at hc
  have hpos : (0 : ℝ) < ((p : ℝ)⁻¹) ^ k := by
    have : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
    positivity
  obtain ⟨N, hN⟩ := hc (((p : ℝ)⁻¹) ^ k) hpos
  let n := max k N
  have hcn : ‖c - S n‖ < ((p : ℝ)⁻¹) ^ k := by
    rw [norm_sub_rev, ← dist_eq_norm]
    exact hN n (le_max_right k N)
  have hsn : ‖S n - S k‖ ≤ ((p : ℝ)⁻¹) ^ k := by
    rcases hcauchy (le_max_left k N) with ⟨w, hw⟩
    rw [hw, norm_mul, norm_pow, hnorm_p]
    calc ((p : ℝ)⁻¹) ^ k * ‖w‖ ≤ ((p : ℝ)⁻¹) ^ k * 1 :=
          mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (le_of_lt hpos)
      _ = ((p : ℝ)⁻¹) ^ k := mul_one _
  have hck : ‖c - S k‖ ≤ ((p : ℝ)⁻¹) ^ k := by
    have hsplit : c - S k = (c - S n) + (S n - S k) := by ring
    rw [hsplit]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (le_of_lt hcn) hsn)
  exact Ideal.mem_span_singleton.mp
    ((PadicInt.norm_le_pow_iff_mem_span_pow (c - S k) k).mp (by simpa using hck))

/-- Helper: `ℤ_[p]` is `p`-adically separated (`(∀ k, p^k ∣ c) → c = 0`). -/
private lemma padicInt_eq_zero_of_p_pow_dvd_forall_unram {c : ℤ_[p]}
    (h : ∀ k : ℕ, (p : ℤ_[p]) ^ k ∣ c) : c = 0 := by
  have : Fact p.Prime := ⟨hp.out⟩
  by_contra hc
  have hpos : (0 : ℝ) < ‖c‖ := norm_pos_iff.mpr hc
  have hp1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp.out.one_lt
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hpos (inv_lt_one_of_one_lt₀ hp1)
  have hle : ‖c‖ ≤ ((p : ℝ)⁻¹) ^ k := by
    simpa using (PadicInt.norm_le_pow_iff_mem_span_pow c k).mpr (Ideal.mem_span_singleton.mpr (h k))
  linarith

/-- **`ℤ_[p]`-Basis of `T_cris^*(M, A_cris)` over `W(k)`**
(Fontaine–Laffaille 1982, §8.3):
for any perfect field `k` of char `p` (in particular any finite field `k = 𝔽_{p^f}`, `f ≥ 1`),
any `ι : k →+* OFlat (p := p)` fixed by `ψ : Γ →* Gp p`, and any finite free `p`-saturated
`W(k)`-FL module `M` of `W(k)`-rank `d`, `T_cris^*(M, A_cris)` admits an explicit `ℤ_[p]`-basis
of size `d`. -/
noncomputable def TcrisHom.basisOfCardModOne_unram_unconditional
    {k : Type*} [Field k] [CharP k p] [PerfectRing k p]
    (ι : k →+* OFlat (p := p))
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p)
    (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (M : FLModule (WittVector p k) (wittFrob p k) p)
    [Module.Finite (WittVector p k) M.Carrier] [Module.Free (WittVector p k) M.Carrier]
    (hsat_p : ∀ (i : ℕ) (x : M.Carrier), (p : WittVector p k) • x ∈ M.fil i → x ∈ M.fil i)
    (d : ℕ) (hd : Module.finrank (WittVector p k) M.Carrier = d) :
    Module.Basis (Fin d) ℤ_[p]
      (TcrisHom M (AcrisUnramTarget (p := p) ι ψ hfix)) := by
  letI : Fact p.Prime := ⟨hp.out⟩
  have hsurj := TcrisHom.projAcrisModUnram_surjective (p := p) ι ψ hfix M hsat_p
  obtain ⟨hfin1, hcard1⟩ :=
    TcrisHom.finite_and_natCard_modOne_unram_eq_pow (p := p) ι ψ hfix M hsat_p
  rw [hd] at hcard1
  haveI : Finite (TcrisHom M (AcrisModUnramTarget.ofWitt (p := p) ι 1 ψ hfix)) := hfin1
  letI : Module (ZMod p) (TcrisHom M (AcrisModUnramTarget.ofWitt (p := p) ι 1 ψ hfix)) :=
    TcrisHom.instModuleZModOneUnram (p := p) ι ψ hfix M
  haveI : Module.Finite (ZMod p) (TcrisHom M (AcrisModUnramTarget.ofWitt (p := p) ι 1 ψ hfix)) :=
    Module.Finite.of_finite
  have hfinrank : Module.finrank (ZMod p)
      (TcrisHom M (AcrisModUnramTarget.ofWitt (p := p) ι 1 ψ hfix)) = d := by
    have hcard_eq := Module.natCard_eq_pow_finrank (K := ZMod p)
      (V := TcrisHom M (AcrisModUnramTarget.ofWitt (p := p) ι 1 ψ hfix))
    rw [hcard1, Nat.card_zmod] at hcard_eq
    exact (Nat.pow_right_injective hp.out.two_le hcard_eq).symm
  let e1 : Module.Basis (Fin d) (ZMod p)
      (TcrisHom M (AcrisModUnramTarget.ofWitt (p := p) ι 1 ψ hfix)) :=
    (Module.finBasis (ZMod p) _).reindex (finCongr hfinrank)
  have hsurj1 := TcrisHom.reduceAcrisToModUnram_surjective_of_proj_surj (p := p) ι ψ hfix M hsurj 1
  choose v hv using fun i : Fin d => hsurj1 (e1 i)
  have hred_smul : ∀ (c : ℤ_[p]) (f : TcrisHom M (AcrisUnramTarget (p := p) ι ψ hfix)),
      TcrisHom.reduceAcrisToModUnram (p := p) ι ψ hfix M 1 (c • f) =
        (PadicInt.toZMod c) • TcrisHom.reduceAcrisToModUnram (p := p) ι ψ hfix M 1 f := by
    intro c f
    ext m
    change asAcrisModU 1 ((TcrisHom.reduceAcrisToModUnram (p := p) ι ψ hfix M 1 (c • f)).toLinearMap m) =
      asAcrisModU 1 ((((PadicInt.toZMod c).val : ℤ_[p]) • TcrisHom.reduceAcrisToModUnram (p := p) ι ψ hfix M 1 f).toLinearMap m)
    rw [TcrisHom.reduceAcrisToModUnram_apply, TcrisHom.smul_acrisUnram_apply,
      TcrisHom.smul_acrisModUnramOfWitt_apply, TcrisHom.reduceAcrisToModUnram_apply]
    rw [← map_smul]
    apply sub_eq_zero.mp
    rw [← map_sub, ← sub_smul, Algebra.smul_def]
    have hker : RingHom.ker (PadicInt.toZMod (p := p)) = IsLocalRing.maximalIdeal ℤ_[p] :=
      PadicInt.ker_toZMod
    have hmem : c - ((PadicInt.toZMod c).val : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
      rw [← hker, RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
    have hdvd : (p : ℤ_[p]) ∣ c - ((PadicInt.toZMod c).val : ℤ_[p]) := by
      by_cases h0 : c - ((PadicInt.toZMod c).val : ℤ_[p]) = 0
      · rw [h0]; exact dvd_zero _
      · have hspec := PadicInt.unitCoeff_spec h0
        have hv0 : (c - ((PadicInt.toZMod c).val : ℤ_[p])).valuation ≠ 0 := by
          intro hvz
          rw [hvz, pow_zero, mul_one] at hspec
          exact ((IsLocalRing.mem_maximalIdeal _).mp hmem) (hspec ▸ (PadicInt.unitCoeff h0).isUnit)
        rw [hspec]
        exact dvd_mul_of_dvd_right (dvd_pow_self _ hv0) _
    rcases hdvd with ⟨q, hq⟩
    rw [hq, map_mul (algebraMap ℤ_[p] (Acris (p := p))), map_natCast, mul_assoc, map_mul]
    have hp0 : AcrisMod.mk (p := p) 1 (p : Acris (p := p)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [pow_one]; exact Ideal.subset_span rfl)
    rw [hp0, zero_mul]
  have hp_dvd_of_toZMod : ∀ c : ℤ_[p], PadicInt.toZMod c = 0 → (p : ℤ_[p]) ∣ c := by
    intro c hc
    by_cases h0 : c = 0
    · rw [h0]; exact dvd_zero _
    · have hmem : c ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
        rw [← PadicInt.ker_toZMod, RingHom.mem_ker]; exact hc
      have hspec := PadicInt.unitCoeff_spec h0
      have hv0 : c.valuation ≠ 0 := by
        intro hvz
        rw [hvz, pow_zero, mul_one] at hspec
        exact ((IsLocalRing.mem_maximalIdeal _).mp hmem) (hspec ▸ (PadicInt.unitCoeff h0).isUnit)
      rw [hspec]
      exact dvd_mul_of_dvd_right (dvd_pow_self _ hv0) _
  let Φ : (Fin d → ℤ_[p]) →ₗ[ℤ_[p]] TcrisHom M (AcrisUnramTarget (p := p) ι ψ hfix) :=
    { toFun := fun c => ∑ i : Fin d, c i • v i
      map_add' := fun c₁ c₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c => by simp [Finset.smul_sum, smul_smul] }
  have hbij : Function.Bijective Φ := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro c hc
      have hstep : ∀ c' : Fin d → ℤ_[p], Φ c' = 0 →
          ∃ c'' : Fin d → ℤ_[p], c' = (p : ℤ_[p]) • c'' ∧ Φ c'' = 0 := by
        intro c' hc'
        have hmod : ∑ i : Fin d, (PadicInt.toZMod (c' i)) • e1 i = 0 := by
          have h1 := congrArg (TcrisHom.reduceAcrisToModUnram (p := p) ι ψ hfix M 1) hc'
          change TcrisHom.reduceAcrisToModUnram (p := p) ι ψ hfix M 1 (∑ i : Fin d, c' i • v i) =
            TcrisHom.reduceAcrisToModUnram (p := p) ι ψ hfix M 1 0 at h1
          rw [map_zero, map_sum] at h1
          simpa [hv, hred_smul] using h1
        have h0_mod : ∀ i : Fin d, PadicInt.toZMod (c' i) = 0 := fun i =>
          (Fintype.linearIndependent_iff.mp e1.linearIndependent) (fun j => PadicInt.toZMod (c' j)) hmod i
        choose c'' hc'' using fun i => hp_dvd_of_toZMod (c' i) (h0_mod i)
        have hceq : c' = (p : ℤ_[p]) • c'' := funext fun i => hc'' i
        refine ⟨c'', hceq, ?_⟩
        apply TcrisHom.p_torsion_free_unram (p := p) ι ψ hfix M
        rw [← map_smul, ← hceq, hc']
      have hpow : ∀ t : ℕ, ∃ c' : Fin d → ℤ_[p], c = ((p : ℤ_[p]) ^ t) • c' ∧ Φ c' = 0 := by
        intro t
        induction t with
        | zero => exact ⟨c, by simp, hc⟩
        | succ t ih =>
          rcases ih with ⟨c', hc'_eq, hc'_0⟩
          rcases hstep c' hc'_0 with ⟨c'', hc''_eq, hc''_0⟩
          refine ⟨c'', ?_, hc''_0⟩
          rw [hc'_eq, hc''_eq, smul_smul, pow_succ]
      funext i
      apply padicInt_eq_zero_of_p_pow_dvd_forall_unram
      intro t
      rcases hpow t with ⟨c', hc'_eq, _⟩
      exact ⟨c' i, congrFun hc'_eq i⟩
    · intro f
      have happrox : ∀ r : TcrisHom M (AcrisUnramTarget (p := p) ι ψ hfix),
          ∃ (a : Fin d → ℤ_[p]) (r' : TcrisHom M (AcrisUnramTarget (p := p) ι ψ hfix)),
            r - Φ a = (p : ℤ_[p]) • r' := by
        intro r
        let coeff : Fin d → ZMod p :=
          fun i => e1.repr (TcrisHom.reduceAcrisToModUnram (p := p) ι ψ hfix M 1 r) i
        let a : Fin d → ℤ_[p] := fun i => ((coeff i).val : ℤ_[p])
        have hdiff_ker : r - Φ a ∈
            LinearMap.ker (TcrisHom.reduceAcrisToModUnram (p := p) ι ψ hfix M 1) := by
          rw [LinearMap.mem_ker, map_sub]
          have hsum : TcrisHom.reduceAcrisToModUnram (p := p) ι ψ hfix M 1 (Φ a) =
              TcrisHom.reduceAcrisToModUnram (p := p) ι ψ hfix M 1 r := by
            change TcrisHom.reduceAcrisToModUnram (p := p) ι ψ hfix M 1 (∑ i : Fin d, a i • v i) = _
            rw [map_sum]
            conv_rhs => rw [← e1.sum_repr (TcrisHom.reduceAcrisToModUnram (p := p) ι ψ hfix M 1 r)]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_smul, hv i]; rfl
          rw [hsum, sub_self]
        rw [TcrisHom.ker_reduceAcrisToModUnram, pow_one] at hdiff_ker
        have hex : ∃ r', (p : ℤ_[p]) • r' = r - Φ a := by
          refine Submodule.smul_induction_on hdiff_ker ?_ ?_
          · intro s hs y _
            rcases Ideal.mem_span_singleton.mp hs with ⟨w, rfl⟩
            exact ⟨w • y, by rw [mul_comm, mul_smul, smul_comm]⟩
          · rintro _ _ ⟨y₁, rfl⟩ ⟨y₂, rfl⟩
            exact ⟨y₁ + y₂, smul_add _ y₁ y₂⟩
        rcases hex with ⟨r', hr'⟩
        exact ⟨a, r', hr'.symm⟩
      let rem : ℕ → TcrisHom M (AcrisUnramTarget (p := p) ι ψ hfix) :=
        Nat.rec f (fun _ prev => (happrox prev).choose_spec.choose)
      let aSeq : ℕ → Fin d → ℤ_[p] := fun t => (happrox (rem t)).choose
      have hrem_step : ∀ t : ℕ, rem t - Φ (aSeq t) = (p : ℤ_[p]) • rem (t + 1) :=
        fun t => (happrox (rem t)).choose_spec.choose_spec
      let partialSum : ℕ → Fin d → ℤ_[p] := fun t i =>
        ∑ j ∈ Finset.range t, (p : ℤ_[p]) ^ j * aSeq j i
      have hrem_inv : ∀ t : ℕ, f - Φ (partialSum t) = ((p : ℤ_[p]) ^ t) • rem t := by
        intro t
        induction t with
        | zero =>
          have hz : partialSum 0 = 0 := funext fun _ => by simp [partialSum]
          rw [hz, map_zero, sub_zero, pow_zero, one_smul]; rfl
        | succ t ih =>
          have hps : partialSum (t + 1) = partialSum t + ((p : ℤ_[p]) ^ t) • aSeq t := by
            ext i; simp [partialSum, Finset.sum_range_succ]
          rw [hps, map_add, map_smul, sub_add_eq_sub_sub, ih, ← smul_sub, hrem_step t,
            smul_smul, pow_succ]
      have hlim : ∀ i : Fin d, ∃ c_i : ℤ_[p], ∀ t : ℕ, (p : ℤ_[p]) ^ t ∣ c_i - partialSum t i := by
        intro i
        apply padicInt_exists_limit_of_cauchy_pow_unram (fun t => partialSum t i)
        intro m n hmn
        have hsum : partialSum n i - partialSum m i =
            ∑ j ∈ Finset.Ico m n, (p : ℤ_[p]) ^ j * aSeq j i := by
          simp only [partialSum]
          have hsplit := Finset.sum_range_add_sum_Ico (fun j => (p : ℤ_[p]) ^ j * aSeq j i) hmn
          linear_combination -hsplit
        rw [hsum]
        refine Finset.dvd_sum fun j hj => ?_
        exact dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ_[p]) (Finset.mem_Ico.mp hj).1) _
      choose c hc using hlim
      refine ⟨c, ?_⟩
      apply sub_eq_zero.mp
      apply (TcrisHom.isAdicComplete_unram (p := p) ι ψ hfix M).toIsHausdorff.haus'
      intro t
      rw [SModEq.zero, Ideal.span_singleton_pow, ← TcrisHom.ker_reduceAcrisToModUnram, LinearMap.mem_ker]
      have hsplit : Φ c - f = Φ (c - partialSum t) - (f - Φ (partialSum t)) := by
        rw [map_sub]; abel
      rw [hsplit, map_sub, hrem_inv t]
      have h1 : TcrisHom.reduceAcrisToModUnram (p := p) ι ψ hfix M t (Φ (c - partialSum t)) = 0 := by
        choose q hq using fun i => hc i t
        have hdiff_eq : c - partialSum t = ((p : ℤ_[p]) ^ t) • q := funext fun i => hq i
        rw [hdiff_eq, map_smul]
        have hmem : ((p : ℤ_[p]) ^ t) • Φ q ∈
            LinearMap.ker (TcrisHom.reduceAcrisToModUnram (p := p) ι ψ hfix M t) := by
          rw [TcrisHom.ker_reduceAcrisToModUnram]
          exact Submodule.smul_mem_smul (Ideal.subset_span rfl) trivial
        exact hmem
      have h2 : TcrisHom.reduceAcrisToModUnram (p := p) ι ψ hfix M t (((p : ℤ_[p]) ^ t) • rem t) = 0 := by
        have hmem : ((p : ℤ_[p]) ^ t) • rem t ∈
            LinearMap.ker (TcrisHom.reduceAcrisToModUnram (p := p) ι ψ hfix M t) := by
          rw [TcrisHom.ker_reduceAcrisToModUnram]
          exact Submodule.smul_mem_smul (Ideal.subset_span rfl) trivial
        exact hmem
      rw [h1, h2, sub_self]
  exact Module.Basis.ofEquivFun (LinearEquiv.ofBijective Φ hbij).symm

/-- **Finite-Generated & Free Rank-`d` Theorem** for `T_cris^*(M, A_cris)` over `W(k)`. -/
theorem TcrisHom.finite_free_unram_unconditional
    {k : Type*} [Field k] [CharP k p] [PerfectRing k p]
    (ι : k →+* OFlat (p := p))
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p)
    (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (M : FLModule (WittVector p k) (wittFrob p k) p)
    [Module.Finite (WittVector p k) M.Carrier] [Module.Free (WittVector p k) M.Carrier]
    (hsat_p : ∀ (i : ℕ) (x : M.Carrier), (p : WittVector p k) • x ∈ M.fil i → x ∈ M.fil i)
    (d : ℕ) (hd : Module.finrank (WittVector p k) M.Carrier = d) :
    Module.Finite ℤ_[p] (TcrisHom M (AcrisUnramTarget (p := p) ι ψ hfix)) ∧
    Module.Free ℤ_[p] (TcrisHom M (AcrisUnramTarget (p := p) ι ψ hfix)) ∧
    Module.finrank ℤ_[p] (TcrisHom M (AcrisUnramTarget (p := p) ι ψ hfix)) = d := by
  let b := TcrisHom.basisOfCardModOne_unram_unconditional (p := p) ι ψ hfix M hsat_p d hd
  refine ⟨Module.Finite.of_basis b, Module.Free.of_basis b, ?_⟩
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin]

/-- Induced mod-`p^n` evaluation map
`L / p^n L →ₗ[ℤ_[p]] TcrisHom (M.modPowWitt hsat_p n) (AcrisModUnramTarget ι n ψ hfix)`
from any `ℤ_[p]`-linear map `evalL : L →ₗ[ℤ_[p]] TcrisHom M (AcrisUnramTarget ι ψ hfix)`. -/
def TcrisHom.evalLModUnram
    {k : Type*} [CommRing k] [CharP k p]
    (ι : k →+* OFlat (p := p))
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p)
    (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (M : FLModule (WittVector p k) (wittFrob p k) p)
    (hsat_p : ∀ (i : ℕ) (x : M.Carrier), (p : WittVector p k) • x ∈ M.fil i → x ∈ M.fil i)
    {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    (evalL : L →ₗ[ℤ_[p]] TcrisHom M (AcrisUnramTarget (p := p) ι ψ hfix))
    (n : ℕ) :
    (L ⧸ (Ideal.span {(p : ℤ_[p]) ^ n} • (⊤ : Submodule ℤ_[p] L))) →ₗ[ℤ_[p]]
      TcrisHom (M.modPowWitt hsat_p n) (AcrisModUnramTarget (p := p) ι n ψ hfix) :=
  let comp : L →ₗ[ℤ_[p]] TcrisHom (M.modPowWitt hsat_p n) (AcrisModUnramTarget (p := p) ι n ψ hfix) :=
    (TcrisHom.modPowWittEquiv (p := p) ι ψ hfix M hsat_p n).symm.toLinearMap.comp
      ((TcrisHom.reduceAcrisToModUnram (p := p) ι ψ hfix M n).comp evalL)
  Submodule.liftQ (Ideal.span {(p : ℤ_[p]) ^ n} • (⊤ : Submodule ℤ_[p] L)) comp (by
    rw [Submodule.smul_le]
    intro a ha ℓ _
    rcases Ideal.mem_span_singleton.mp ha with ⟨c, rfl⟩
    rw [LinearMap.mem_ker]
    change (TcrisHom.modPowWittEquiv (p := p) ι ψ hfix M hsat_p n).symm
      (TcrisHom.reduceAcrisToModUnram (p := p) ι ψ hfix M n (evalL (((p : ℤ_[p]) ^ n * c) • ℓ))) = 0
    have h0 : TcrisHom.reduceAcrisToModUnram (p := p) ι ψ hfix M n (evalL (((p : ℤ_[p]) ^ n * c) • ℓ)) = 0 := by
      rw [map_smul, ← LinearMap.mem_ker, TcrisHom.ker_reduceAcrisToModUnram]
      exact Submodule.smul_mem_smul (Ideal.mul_mem_right c _ (Ideal.subset_span rfl)) trivial
    rw [h0, map_zero])

/-- The unramified finite-level evaluation agrees on quotient classes with reduction of the
integral evaluation. This is the reduction square needed when transporting a prescribed
`AcrisUnramTarget` evaluation to `AcrisModUnramTarget`. -/
theorem TcrisHom.evalLModUnram_comm_reduce
    {k : Type*} [CommRing k] [CharP k p]
    (ι : k →+* OFlat (p := p))
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p)
    (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (M : FLModule (WittVector p k) (wittFrob p k) p)
    (hsat_p : ∀ (i : ℕ) (x : M.Carrier), (p : WittVector p k) • x ∈ M.fil i → x ∈ M.fil i)
    {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    (evalL : L →ₗ[ℤ_[p]] TcrisHom M (AcrisUnramTarget (p := p) ι ψ hfix))
    (n : ℕ) (x : L) :
    TcrisHom.evalLModUnram (p := p) ι ψ hfix M hsat_p evalL n (Submodule.Quotient.mk x) =
      (TcrisHom.modPowWittEquiv (p := p) ι ψ hfix M hsat_p n).symm
        (TcrisHom.reduceAcrisToModUnram (p := p) ι ψ hfix M n (evalL x)) := by
  rfl

/-- **Mod-`p^n` Bijectivity of `evalLModUnram` for all `n : ℕ`:**
For any finite free `p`-saturated `W(k)`-FL module `M` and any `ℤ_[p]`-linear bijection
`evalL : L →ₗ[ℤ_[p]] TcrisHom M (AcrisUnramTarget ι ψ hfix)`, the induced mod-`p^n` map
`L / p^n L →ₗ[ℤ_[p]] T_cris^*(M / p^n M, A_cris / p^n)` is bijective for every `n : ℕ`. -/
theorem TcrisHom.evalLModUnram_bijective_of_evalL_bijective_unconditional
    {k : Type*} [Field k] [CharP k p] [PerfectRing k p]
    (ι : k →+* OFlat (p := p))
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p)
    (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (M : FLModule (WittVector p k) (wittFrob p k) p)
    [Module.Finite (WittVector p k) M.Carrier] [Module.Free (WittVector p k) M.Carrier]
    (hsat_p : ∀ (i : ℕ) (x : M.Carrier), (p : WittVector p k) • x ∈ M.fil i → x ∈ M.fil i)
    {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    (evalL : L →ₗ[ℤ_[p]] TcrisHom M (AcrisUnramTarget (p := p) ι ψ hfix))
    (hbij : Function.Bijective evalL)
    (n : ℕ) :
    Function.Bijective (TcrisHom.evalLModUnram (p := p) ι ψ hfix M hsat_p evalL n) := by
  have hsurj := TcrisHom.projAcrisModUnram_surjective (p := p) ι ψ hfix M hsat_p
  have hsurj_n := TcrisHom.reduceAcrisToModUnram_surjective_of_proj_surj (p := p) ι ψ hfix M hsurj n
  have hker_n := TcrisHom.ker_reduceAcrisToModUnram (p := p) ι ψ hfix M n
  let eMod := TcrisHom.modPowWittEquiv (p := p) ι ψ hfix M hsat_p n
  constructor
  · rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨ℓ, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have h0 : TcrisHom.reduceAcrisToModUnram (p := p) ι ψ hfix M n (evalL ℓ) = 0 := by
      have h1 := congrArg eMod hq
      rw [map_zero] at h1
      change eMod (eMod.symm (TcrisHom.reduceAcrisToModUnram (p := p) ι ψ hfix M n (evalL ℓ))) = 0 at h1
      rwa [eMod.apply_symm_apply] at h1
    have hmem : evalL ℓ ∈ Ideal.span {(p : ℤ_[p]) ^ n} • (⊤ : Submodule ℤ_[p] _) :=
      hker_n ▸ LinearMap.mem_ker.mpr h0
    have hex : ∃ g, ((p : ℤ_[p]) ^ n) • g = evalL ℓ := by
      refine Submodule.smul_induction_on hmem ?_ ?_
      · intro a ha y _
        rcases Ideal.mem_span_singleton.mp ha with ⟨c, rfl⟩
        exact ⟨c • y, by rw [mul_comm, mul_smul, smul_comm]⟩
      · rintro _ _ ⟨y₁, rfl⟩ ⟨y₂, rfl⟩
        exact ⟨y₁ + y₂, smul_add _ y₁ y₂⟩
    rcases hex with ⟨g, hg⟩
    obtain ⟨ℓ', rfl⟩ := hbij.2 g
    have hℓ_eq : ((p : ℤ_[p]) ^ n) • ℓ' = ℓ := hbij.1 (by rw [map_smul, hg])
    rw [Submodule.Quotient.mk_eq_zero, ← hℓ_eq]
    exact Submodule.smul_mem_smul (Ideal.subset_span rfl) trivial
  · intro y
    obtain ⟨f, hf⟩ := hsurj_n (eMod y)
    obtain ⟨ℓ, rfl⟩ := hbij.2 f
    refine ⟨Submodule.Quotient.mk ℓ, ?_⟩
    apply eMod.injective
    change eMod (eMod.symm (TcrisHom.reduceAcrisToModUnram (p := p) ι ψ hfix M n (evalL ℓ))) = eMod y
    rw [eMod.apply_symm_apply]
    exact hf

end Section5UnramBasisAndBijectivity

end New.Congruences.FontaineLaffaille
