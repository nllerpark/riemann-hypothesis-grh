/-
Copyright (c) 2026 Park Junhu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Park Junhu
-/
import New.Congruences.FontaineLaffaille.StronglyDivisibleLattice
import Lib.ClassField.LocalDuality.CrystallineDuality

/-!
# Integral Crystalline Cocycle Descent (`B_max → B_cris → A_cris`)

This module treats the descent of integral crystalline cocycle witnesses from `B_max` to `A_cris`
in four parts:

1. **`New.Period.crysCocycles`, Frobenius Descent (`B_max → B_cris`), and the Exact
   Obstruction to Unrestricted `B_max → A_cris` Descent**:
   - `crysCocycles_toBcris_witness`: every `c ∈ crysCocycles ρ` descends from a
     `B_max`-coboundary witness to a `B_cris = A_cris[1/t]`-coboundary witness via
     `Bmax.frobToBcris`.
   - `crysCocycles_cyclotomicRep_toBcris_witness`: for `cyclotomicRep r`, yields `v : Bcris` with
     `g • v - v = (c g) • algebraMap Acris Bcris (Acris.tFontaine ^ r)`.
   - `Bcris.exists_tPeriod_pow_mul_eq_acris` / `Bcris.exists_tPeriod_pow_smul_eq_acris`: exact
     `tPeriod^k`-denominator clearing from `B_cris` (and `B_cris ⊗ T`) into `A_cris` (and
     `A_cris ⊗ T`).
   - Exact obstruction (`Amax.p_not_isUnit`, `Acris.toBmax_p_inv_not_mem_range`,
     `crysCocycles_witness_add_fixed`, `not_all_bmax_witness_mem_acris`,
     `exists_bmax_witness_not_in_acris_of_acrisWitness`): shifting any `B_max`-witness by a
     `Γ`-invariant element `d ∈ fixedPeriods ρ Bmax ⊤` preserves the coboundary equation. In
     particular, `p⁻¹ ⊗ 1 ∈ B_max ⊗ ℤ_[p]` is a nonzero `B_max`-witness for the integral cocycle
     `0 ∈ crysCocycles (cyclotomicRep 0)` that does not lie in `A_cris ⊗ ℤ_[p]`. Thus
     unrestricted `B_max → A_cris` descent is false without either modifying by
     `B_max^{G_{K_v}}` or descending via an integral FL realization of the crystalline extension.

2. **Integral `A_cris` / `A_cris / p^n` Cocycle Witness from an Integral FL Realization of `E_c`**:
   - `SplitExtensionData.ofFilteredSection_divFrob_eq`: exact divided-Frobenius splitting identity
     `M₂.divFrob i (s_M m₁) = s_M (M₁.divFrob i m₁) + S.ι (e.offDiag i m₁)` for the canonical
     `SplitExtensionData.ofFilteredSection`.
   - `periodWitness_of_flExtensionRealization`: for any `FLPeriodTarget P`, any `G`-equivariant
     realization `Φ : cocycleRep ρ₁ ρ₃ c ≃ TcrisHom M₂ P` compatible with `ι₁`, `ι₃` produces an
     explicit period coboundary witness `y : T₃ →ₗ[R] (M₁ →ₗ[R] P)` satisfying `hy_fil`,
     `hy_divFrob`, and `hy_gal` (matching `TcrisHom.extensionEquiv_of_periodLift` and
     `TcrisHom.extensionEquiv_of_periodLift_galAct`).
   - `acrisWitness_of_flExtensionRealization` & `acrisModWitness_of_flExtensionRealization`:
     specializations to `A_cris` and `A_cris / p^n` for rank-1 extensions (`M₁ = rankOne r`,
     `M₃ = rankOne 0`), connecting directly to `flExtension_of_crysCocycleWitness`.
   - `periodWitness_of_extRepRealization`: general-rank specialization for the crystalline
     extension `0 → T → E_c → ℤ_[p] → 0`
     (`extensionRep (LinearMap.toSpanSingleton ℤ_[p] (crysCocycles ρ) ⟨c, hc⟩)`), without
     direct `B_max → A_cris` denominator clearing.

3. **Direct Rank-1 / Weight-`r` `B_cris → A_cris` `p`-Denominator Descent**:
   - `Acris.p_pow_mul_mem_pdFil_iff` & `Acris.divFrob_p_pow_mul`: `p`-saturation and linearity
     of `Acris.pdFil r` and `Acris.divFrob r`.
   - `exists_galois_cyclotomicGp_pow_sub_one_isUnit`: for `1 ≤ r < p - 1`, there exists `g : Gp p`
     with `IsUnit ((cyclotomicGp g : ℤ_[p]) ^ r - 1)` (via `exists_inertia_cyclotomicGp_eq` and
     cyclicity of `(ZMod p)ˣ`).
   - `direct_acris_p_pow_descent_zero` (`r = 0`), `direct_acris_p_pow_descent_pos` (`1 ≤ r < p - 1`),
     and `direct_acris_p_pow_descent` (all `r < p - 1`): if `a ∈ Acris.pdFil r` satisfies
     `φ_r(a) - a = p^k * w` and `g • a - a = (p^k * c g) • t₀^r`, then `AcrisMod.ker_divFrob_sub_id`
     and `Acris.pdFil_p_pow_saturated` descend `a` to an integral witness `y ∈ Acris.pdFil r` with
     `φ_r(y) - y = w` and `g • y - y = c g • t₀^r` (requiring a `G_p`-invariant shift `b • 1` at
     `r = 0`, and proving `p^k ∣ a` on the nose for `1 ≤ r < p - 1`).
   - `flExtension_of_p_pow_crysCocycleWitness`: connects directly to
     `StronglyDivisibleLattice.flExtension_of_crysCocycleWitness`.

4. **Nonzero Examples**:
   - `regression_obstruction_p_inv_nonzero`: a nonzero `B_max`-witness outside `A_cris`.
   - `regression_p_pow_descent_shifted_zero`: an `r = 0` descent where `a` is not divisible
     by `p`, yet `a - 1` descends to an integral witness with `φ_0(y) - y = 1 ≠ 0`.
   - `regression_roundtrip_realization_to_acrisWitness`: the composite from
     `crysCocycle_of_rankOneExtension` through `acrisWitness_of_flExtensionRealization` recovering
     a nonzero integral `A_cris` witness with `φ_r(y) - y = 1`.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 80000

namespace New.Congruences.FontaineLaffaille

open New New.Period New.Lift New.Variety Submodule TensorProduct Nat

/-- Canonical `OverGp (Gp p) p` instance via the identity homomorphism on `Gp p`. -/
local instance instOverGpSelfDescent {p : ℕ} [ThePrime p] : OverGp (Gp p) p where
  toGp := MonoidHom.id (Gp p)
  isOpen_range := ⟨by simp⟩

private lemma acrisMod_mk_sub {p : ℕ} [ThePrime p] (n : ℕ) (a b : Acris (p := p)) :
    AcrisMod.mk n (a - b) = AcrisMod.mk n a - AcrisMod.mk n b :=
  RingHom.map_sub (AcrisMod.mk (p := p) n).toRingHom a b

private lemma acrisMod_mk_smul {p : ℕ} [ThePrime p] (n : ℕ) (c : ℤ_[p]) (a : Acris (p := p)) :
    AcrisMod.mk n (c • a) = c • AcrisMod.mk n a :=
  LinearMap.map_smul (AcrisMod.mk (p := p) n).toLinearMap c a

private lemma acris_galAct_sub {p : ℕ} [ThePrime p] (g : Gp p) (a b : Acris (p := p)) :
    Acris.galAct g (a - b) = Acris.galAct g a - Acris.galAct g b :=
  RingHom.map_sub (Acris.galAct (p := p) g).toRingHom a b

private lemma acris_galAct_add {p : ℕ} [ThePrime p] (g : Gp p) (a b : Acris (p := p)) :
    Acris.galAct g (a + b) = Acris.galAct g a + Acris.galAct g b :=
  RingHom.map_add (Acris.galAct (p := p) g).toRingHom a b

private lemma acris_galAct_mul {p : ℕ} [ThePrime p] (g : Gp p) (a b : Acris (p := p)) :
    Acris.galAct g (a * b) = Acris.galAct g a * Acris.galAct g b :=
  RingHom.map_mul (Acris.galAct (p := p) g).toRingHom a b

private lemma acris_galAct_pow {p : ℕ} [ThePrime p] (g : Gp p) (a : Acris (p := p)) (k : ℕ) :
    Acris.galAct g (a ^ k) = Acris.galAct g a ^ k :=
  RingHom.map_pow (Acris.galAct (p := p) g).toRingHom a k

private lemma acris_galAct_smul {p : ℕ} [ThePrime p] (g : Gp p) (c : ℤ_[p]) (a : Acris (p := p)) :
    Acris.galAct g (c • a) = c • Acris.galAct g a :=
  LinearMap.map_smul (Acris.galAct (p := p) g).toLinearMap c a

private lemma acris_galAct_one {p : ℕ} [ThePrime p] (g : Gp p) :
    Acris.galAct g (1 : Acris (p := p)) = 1 :=
  RingHom.map_one (Acris.galAct (p := p) g).toRingHom

private lemma acris_galAct_natCast {p : ℕ} [ThePrime p] (g : Gp p) (m : ℕ) :
    Acris.galAct g (m : Acris (p := p)) = (m : Acris (p := p)) :=
  map_natCast (Acris.galAct (p := p) g).toRingHom m

private lemma acris_mem_pdFil_zero {p : ℕ} [ThePrime p] (x : Acris (p := p)) :
    x ∈ Acris.pdFil (p := p) 0 := by
  rw [Acris.pdFil_zero]
  exact Submodule.mem_top

lemma Acris.one_ne_zero {p : ℕ} [ThePrime p] : (1 : Acris (p := p)) ≠ 0 := fun h =>
  _root_.one_ne_zero (α := Amax (p := p))
    (by simpa [map_one, map_zero] using congrArg (Acris.toAmax (p := p)) h)

/-! ============================================================================================
## Section 1: `crysCocycles`, Frobenius Descent (`B_max → B_cris`), and Exact Obstruction
============================================================================================ -/

section BmaxToBcrisDescentAndObstruction

variable {p : ℕ} [hp : ThePrime p]

/-- **Frobenius Descent of Crystalline Cocycle Witnesses (`B_max → B_cris`)**:
Every `c ∈ New.Period.crysCocycles ρ` (defined by existence of a coboundary witness in `B_max ⊗ T`)
admits a coboundary witness in `B_cris ⊗ T` (where `B_cris = A_cris[1/t]`),
obtained by applying `Bmax.frobToBcris ⊗ id`. -/
theorem crysCocycles_toBcris_witness
    {Γ R T : Type*} [Group Γ] [OverGp Γ p] [CommRing R] [AddCommGroup T] [Module R T]
    [Algebra ℤ_[p] R] [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T]
    {ρ : Representation R Γ T} {c : Γ → T} (hc : c ∈ crysCocycles ρ) :
    ∃ z : Bcris (p := p) ⊗[ℤ_[p]] T,
      ∀ g : Γ, (1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] c g =
        tensorAction (Bcris (p := p)) (toGp g) (ρ g) z - z := by
  rcases hc with ⟨y, hy⟩
  let Φ : Bmax (p := p) ⊗[ℤ_[p]] T →ₗ[ℤ_[p]] Bcris (p := p) ⊗[ℤ_[p]] T :=
    TensorProduct.map (Bmax.frobToBcris (p := p)).toLinearMap LinearMap.id
  have hΦ_equiv : ∀ (g : Γ) (w : Bmax (p := p) ⊗[ℤ_[p]] T),
      Φ (tensorAction (Bmax (p := p)) (toGp g) (ρ g) w) =
        tensorAction (Bcris (p := p)) (toGp g) (ρ g) (Φ w) := by
    intro g w
    induction w using TensorProduct.inductionOn with
    | tmul b t =>
      simp only [Φ, TensorProduct.map_tmul, AlgHom.toLinearMap_apply, LinearMap.id_coe, id_eq,
        tensorAction, DistribSMul.toLinearMap_apply]
      rw [Bmax.frobToBcris_galAct]
    | add w₁ w₂ hw₁ hw₂ => simp only [map_add, hw₁, hw₂]
  refine ⟨Φ y, fun g => ?_⟩
  have h1 := congrArg Φ (hy g)
  rw [map_sub, hΦ_equiv g y] at h1
  simpa [Φ] using h1

/-- **Denominator Clearing in `B_cris = A_cris[1/t]`**:
Every element `z : B_cris` becomes integral (`∈ A_cris`) after multiplying by a power of
`Acris.tPeriod`. -/
lemma Bcris.exists_tPeriod_pow_mul_eq_acris (z : Bcris (p := p)) :
    ∃ (k : ℕ) (a : Acris (p := p)),
      algebraMap (Acris (p := p)) (Bcris (p := p)) (Acris.tPeriod (p := p) ^ k) * z =
        algebraMap (Acris (p := p)) (Bcris (p := p)) a := by
  obtain ⟨⟨a, s⟩, hz⟩ := IsLocalization.surj (Submonoid.powers (Acris.tPeriod (p := p))) z
  rcases s.2 with ⟨k, hk⟩
  dsimp only at hk
  refine ⟨k, a, ?_⟩
  rw [hk, mul_comm]
  exact hz

/-- **Denominator Clearing in `B_cris ⊗_{ℤ_p} T`**:
Every element `z : B_cris ⊗_{ℤ_p} T` becomes integral (`∈ image(A_cris ⊗ T → B_cris ⊗ T)`) after
scaling by a power of `Acris.tPeriod`. -/
lemma Bcris.exists_tPeriod_pow_smul_eq_acris
    {T : Type*} [AddCommGroup T] [Module ℤ_[p] T]
    (z : Bcris (p := p) ⊗[ℤ_[p]] T) :
    ∃ (k : ℕ) (a : Acris (p := p) ⊗[ℤ_[p]] T),
      (algebraMap (Acris (p := p)) (Bcris (p := p)) (Acris.tPeriod (p := p) ^ k)) • z =
        TensorProduct.map
          (IsScalarTower.toAlgHom ℤ_[p] (Acris (p := p)) (Bcris (p := p))).toLinearMap
          (LinearMap.id : T →ₗ[ℤ_[p]] T) a := by
  let incl : Acris (p := p) →ₗ[ℤ_[p]] Bcris (p := p) :=
    (IsScalarTower.toAlgHom ℤ_[p] (Acris (p := p)) (Bcris (p := p))).toLinearMap
  induction z using TensorProduct.inductionOn with
  | tmul b t =>
    obtain ⟨k, a, ha⟩ := Bcris.exists_tPeriod_pow_mul_eq_acris (p := p) b
    refine ⟨k, a ⊗ₜ[ℤ_[p]] t, ?_⟩
    simp only [smul_tmul', smul_eq_mul, TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
      IsScalarTower.coe_toAlgHom', LinearMap.id_coe, id_eq, ha]
  | add z₁ z₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨k₁, a₁, h₁⟩
    rcases ih₂ with ⟨k₂, a₂, h₂⟩
    refine ⟨k₁ + k₂,
      (Acris.tPeriod (p := p) ^ k₂) • a₁ + (Acris.tPeriod (p := p) ^ k₁) • a₂, ?_⟩
    have hsmul_map : ∀ (r : Acris (p := p)) (x : Acris (p := p) ⊗[ℤ_[p]] T),
        TensorProduct.map incl (LinearMap.id : T →ₗ[ℤ_[p]] T) (r • x) =
          (algebraMap (Acris (p := p)) (Bcris (p := p)) r) •
            TensorProduct.map incl (LinearMap.id : T →ₗ[ℤ_[p]] T) x := by
      intro r x
      induction x using TensorProduct.inductionOn with
      | tmul c t =>
        simp only [incl, smul_tmul', smul_eq_mul, TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
          IsScalarTower.coe_toAlgHom', LinearMap.id_coe, id_eq, map_mul]
      | add x₁ x₂ hx₁ hx₂ => simp only [smul_add, map_add, hx₁, hx₂]
    change (algebraMap (Acris (p := p)) (Bcris (p := p)) (Acris.tPeriod (p := p) ^ (k₁ + k₂))) •
        (z₁ + z₂) =
      TensorProduct.map incl (LinearMap.id : T →ₗ[ℤ_[p]] T)
        ((Acris.tPeriod (p := p) ^ k₂) • a₁ + (Acris.tPeriod (p := p) ^ k₁) • a₂)
    rw [map_add, hsmul_map, hsmul_map, ← h₁, ← h₂, smul_add, smul_smul, smul_smul,
      ← map_mul, ← map_mul, ← pow_add, ← pow_add, Nat.add_comm k₂ k₁]

/-- **Rank-1 `B_cris` Coboundary Witness for `c ∈ crysCocycles (cyclotomicRep r)`**:
Multiplying the `B_cris`-witness `w` by `t₀^r` yields `v : B_cris` satisfying
`∀ g : Gp p, g • v - v = (c g) • algebraMap Acris Bcris (Acris.tFontaine ^ r)`. -/
theorem crysCocycles_cyclotomicRep_toBcris_witness {r : ℕ} {c : Gp p → ℤ_[p]}
    (hc : c ∈ crysCocycles (cyclotomicRep (p := p) r)) :
    ∃ v : Bcris (p := p),
      ∀ g : Gp p, g • v - v =
        (c g) • algebraMap (Acris (p := p)) (Bcris (p := p)) (Acris.tFontaine (p := p) ^ r) := by
  obtain ⟨z, hz⟩ := crysCocycles_toBcris_witness (p := p) hc
  let e : Bcris (p := p) ⊗[ℤ_[p]] ℤ_[p] ≃ₗ[ℤ_[p]] Bcris (p := p) :=
    TensorProduct.rid ℤ_[p] (Bcris (p := p))
  let w : Bcris (p := p) := e z
  have hw_eq : z = w ⊗ₜ[ℤ_[p]] (1 : ℤ_[p]) := by
    apply e.injective
    simp [w, e]
  have hw : ∀ g : Gp p, ((cyclotomicGp g : ℤ_[p]) ^ r) • (g • w) - w =
      algebraMap ℤ_[p] (Bcris (p := p)) (c g) := by
    intro g
    have hg := congrArg e (hz g)
    rw [hw_eq] at hg
    simp only [e, TensorProduct.rid_tmul, map_sub, tensorAction, TensorProduct.map_tmul,
      DistribSMul.toLinearMap_apply] at hg
    change (c g) • (1 : Bcris (p := p)) =
      (((cyclotomicGp g : ℤ_[p]) ^ r) • (1 : ℤ_[p])) • (g • w) - (1 : ℤ_[p]) • w at hg
    rw [smul_eq_mul, mul_one, one_smul, ← Algebra.algebraMap_eq_smul_one] at hg
    exact hg.symm
  refine ⟨w * algebraMap (Acris (p := p)) (Bcris (p := p)) (Acris.tFontaine (p := p) ^ r), fun g => ?_⟩
  have hgt : g • algebraMap (Acris (p := p)) (Bcris (p := p)) (Acris.tFontaine (p := p) ^ r) =
      ((cyclotomicGp g : ℤ_[p]) ^ r) •
        algebraMap (Acris (p := p)) (Bcris (p := p)) (Acris.tFontaine (p := p) ^ r) := by
    change Bcris.galActHom g (algebraMap (Acris (p := p)) (Bcris (p := p))
      (Acris.tFontaine (p := p) ^ r)) = _
    rw [Bcris.galActHom_algebraMap, Acris.galAct_tFontaine_pow, Algebra.smul_def, map_mul,
      ← IsScalarTower.algebraMap_apply ℤ_[p] (Acris (p := p)) (Bcris (p := p)),
      ← Algebra.smul_def]
  rw [smul_mul', hgt, mul_smul_comm, ← smul_mul_assoc, ← sub_mul, hw g, Algebra.smul_def]

/-- **Invariant-Shift Symmetry of `B_max` Witnesses**:
Adding any `Γ`-invariant element `d ∈ fixedPeriods ρ Bmax ⊤` to a `B_max`-coboundary witness `y`
for `c ∈ crysCocycles ρ` produces another valid `B_max`-coboundary witness for the exact same `c`. -/
lemma crysCocycles_witness_add_fixed
    {Γ R T : Type*} [Group Γ] [OverGp Γ p] [CommRing R] [AddCommGroup T] [Module R T]
    [Algebra ℤ_[p] R] [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T]
    {ρ : Representation R Γ T} {c : Γ → T}
    {y d : Bmax (p := p) ⊗[ℤ_[p]] T}
    (hy : ∀ g : Γ, (1 : Bmax (p := p)) ⊗ₜ[ℤ_[p]] c g =
      tensorAction (Bmax (p := p)) (toGp g) (ρ g) y - y)
    (hd : d ∈ fixedPeriods ρ (Bmax (p := p)) ⊤) :
    ∀ g : Γ, (1 : Bmax (p := p)) ⊗ₜ[ℤ_[p]] c g =
      tensorAction (Bmax (p := p)) (toGp g) (ρ g) (y + d) - (y + d) := by
  intro g
  have hdg : tensorAction (Bmax (p := p)) (toGp g) (ρ g) d = d := by
    rw [mem_fixedPeriods_iff, Filter.eventually_top] at hd
    exact hd g
  rw [map_add, hdg, add_sub_add_right_eq_sub, hy g]

/-- `(p : Amax)` is not a unit in `Amax` (since `Amax` is nontrivial and `p`-adically Hausdorff). -/
lemma Amax.p_not_isUnit : ¬ IsUnit (p : Amax (p := p)) := by
  intro hu
  have h10 : (1 : Amax (p := p)) = 0 := by
    refine IsHausdorff.haus' (I := Ideal.span {(p : Amax (p := p))}) (1 : Amax (p := p)) fun m => ?_
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact (hu.pow m).dvd
  exact one_ne_zero h10

/-- `p⁻¹ ∈ ℚ_[p] ⊂ B_max^{G_p}` does not lie in the image of `Acris.toBmax : A_cris → B_max`. -/
theorem Acris.toBmax_p_inv_not_mem_range :
    algebraMap ℚ_[p] (Bmax (p := p)) ((p : ℚ_[p])⁻¹) ∉ Set.range (Acris.toBmax (p := p)) := by
  rintro ⟨a, ha⟩
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hmul_bmax : (p : Bmax (p := p)) * Acris.toBmax a = 1 := by
    rw [ha]
    have hp_eq : (p : Bmax (p := p)) = algebraMap ℚ_[p] (Bmax (p := p)) (p : ℚ_[p]) := by
      rw [map_natCast]
    rw [hp_eq, ← map_mul, mul_inv_cancel₀ hp0, map_one]
  have hmul_amax : (p : Amax (p := p)) * Acris.toAmax a = 1 := by
    apply injective_Amax_BPlus
    apply injective_BPlus_Bmax
    change algebraMap (BPlus (p := p)) (Bmax (p := p))
        (algebraMap (Amax (p := p)) (BPlus (p := p)) ((p : Amax (p := p)) * Acris.toAmax a)) =
      algebraMap (BPlus (p := p)) (Bmax (p := p))
        (algebraMap (Amax (p := p)) (BPlus (p := p)) 1)
    have h1 : algebraMap (BPlus (p := p)) (Bmax (p := p))
        (algebraMap (Amax (p := p)) (BPlus (p := p)) ((p : Amax (p := p)) * Acris.toAmax a)) =
        (p : Bmax (p := p)) * Acris.toBmax a := by
      simp only [map_mul, map_natCast]
      rfl
    rw [h1, hmul_bmax, map_one, map_one]
  exact Amax.p_not_isUnit (p := p) (isUnit_iff_exists_inv.mpr ⟨Acris.toAmax a, hmul_amax⟩)

/-- **Exact Obstruction to Unrestricted `B_max → A_cris` Cocycle Descent**:
Even for the zero crystalline cocycle `0 ∈ crysCocycles (cyclotomicRep 0)`, there exists a valid
`B_max`-coboundary witness `y : B_max ⊗_{ℤ_p} ℤ_[p]` (namely `p⁻¹ ⊗ 1`) that does not lie in
the image of `A_cris ⊗_{ℤ_p} ℤ_[p] → B_max ⊗_{ℤ_p} ℤ_[p]`. -/
theorem not_all_bmax_witness_mem_acris :
    ∃ y : Bmax (p := p) ⊗[ℤ_[p]] ℤ_[p],
      (∀ g : Gp p, (1 : Bmax (p := p)) ⊗ₜ[ℤ_[p]] (0 : ℤ_[p]) =
        tensorAction (Bmax (p := p)) g (cyclotomicRep (p := p) 0 g) y - y) ∧
      y ∉ Set.range
        (TensorProduct.map (Acris.toBmax (p := p)).toLinearMap
          (LinearMap.id : ℤ_[p] →ₗ[ℤ_[p]] ℤ_[p])) := by
  let pinv : Bmax (p := p) := algebraMap ℚ_[p] (Bmax (p := p)) ((p : ℚ_[p])⁻¹)
  refine ⟨pinv ⊗ₜ[ℤ_[p]] (1 : ℤ_[p]), ?_, ?_⟩
  · intro g
    have hpinv_fix : g • pinv = pinv := smul_algebraMap g ((p : ℚ_[p])⁻¹)
    have htriv : (cyclotomicRep (p := p) 0 g).restrictScalars ℤ_[p] (1 : ℤ_[p]) = 1 := by
      change ((cyclotomicGp g : ℤ_[p]) ^ 0) • (1 : ℤ_[p]) = 1
      simp
    simp only [tmul_zero, tensorAction, TensorProduct.map_tmul, DistribSMul.toLinearMap_apply,
      hpinv_fix, htriv, sub_self]
  · rintro ⟨a, ha⟩
    let eB : Bmax (p := p) ⊗[ℤ_[p]] ℤ_[p] ≃ₗ[ℤ_[p]] Bmax (p := p) :=
      TensorProduct.rid ℤ_[p] (Bmax (p := p))
    let eA : Acris (p := p) ⊗[ℤ_[p]] ℤ_[p] ≃ₗ[ℤ_[p]] Acris (p := p) :=
      TensorProduct.rid ℤ_[p] (Acris (p := p))
    have hcomm : ∀ x : Acris (p := p) ⊗[ℤ_[p]] ℤ_[p],
        eB (TensorProduct.map (Acris.toBmax (p := p)).toLinearMap LinearMap.id x) =
          Acris.toBmax (eA x) := by
      intro x
      induction x using TensorProduct.inductionOn with
      | tmul r c =>
        change c • Acris.toBmax r = Acris.toBmax (c • r)
        exact (map_smul (Acris.toBmax (p := p)) c r).symm
      | add x₁ x₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    have hpinv_mem : pinv ∈ Set.range (Acris.toBmax (p := p)) := by
      refine ⟨eA a, ?_⟩
      rw [← hcomm a, ha]
      change (1 : ℤ_[p]) • pinv = pinv
      exact one_smul _ _
    exact Acris.toBmax_p_inv_not_mem_range (p := p) hpinv_mem

/-- **Obstruction for any Weight-0 Crystalline Cocycle**:
If `c : Gp p → ℤ_[p]` admits an integral `A_cris`-witness `y₀`, then shifting `Acris.toBmax y₀ ⊗ 1`
by the `G_p`-invariant element `p⁻¹ ⊗ 1` produces a valid `B_max`-coboundary witness for `c` that
does not lie in the image of `A_cris ⊗ ℤ_[p]`. -/
theorem exists_bmax_witness_not_in_acris_of_acrisWitness {c : Gp p → ℤ_[p]}
    (y₀ : Acris (p := p))
    (hy₀ : ∀ g : Gp p, Acris.galAct g y₀ - y₀ = (c g) • (1 : Acris (p := p))) :
    ∃ y : Bmax (p := p) ⊗[ℤ_[p]] ℤ_[p],
      (∀ g : Gp p, (1 : Bmax (p := p)) ⊗ₜ[ℤ_[p]] c g =
        tensorAction (Bmax (p := p)) g (cyclotomicRep (p := p) 0 g) y - y) ∧
      y ∉ Set.range
        (TensorProduct.map (Acris.toBmax (p := p)).toLinearMap
          (LinearMap.id : ℤ_[p] →ₗ[ℤ_[p]] ℤ_[p])) := by
  let pinv : Bmax (p := p) := algebraMap ℚ_[p] (Bmax (p := p)) ((p : ℚ_[p])⁻¹)
  let yA : Bmax (p := p) ⊗[ℤ_[p]] ℤ_[p] := Acris.toBmax y₀ ⊗ₜ[ℤ_[p]] (1 : ℤ_[p])
  let d : Bmax (p := p) ⊗[ℤ_[p]] ℤ_[p] := pinv ⊗ₜ[ℤ_[p]] (1 : ℤ_[p])
  have hyA : ∀ g : Gp p, (1 : Bmax (p := p)) ⊗ₜ[ℤ_[p]] c g =
      tensorAction (Bmax (p := p)) g (cyclotomicRep (p := p) 0 g) yA - yA := by
    intro g
    have htriv : (cyclotomicRep (p := p) 0 g).restrictScalars ℤ_[p] (1 : ℤ_[p]) = 1 := by
      change ((cyclotomicGp g : ℤ_[p]) ^ 0) • (1 : ℤ_[p]) = 1; simp
    have hgy : g • Acris.toBmax y₀ - Acris.toBmax y₀ = (c g) • (1 : Bmax (p := p)) := by
      have h := congrArg (Acris.toBmax (p := p)) (hy₀ g)
      rw [map_sub, Acris.toBmax_galAct, map_smul, map_one] at h
      exact h
    change (1 : Bmax (p := p)) ⊗ₜ[ℤ_[p]] c g =
      (g • Acris.toBmax y₀) ⊗ₜ[ℤ_[p]] ((cyclotomicRep (p := p) 0 g).restrictScalars ℤ_[p] 1) -
        Acris.toBmax y₀ ⊗ₜ[ℤ_[p]] (1 : ℤ_[p])
    rw [htriv, ← sub_tmul, hgy, TensorProduct.smul_tmul, smul_eq_mul, mul_one]
  have hd : d ∈ fixedPeriods (cyclotomicRep (p := p) 0) (Bmax (p := p)) ⊤ := by
    rw [mem_fixedPeriods_iff, Filter.eventually_top]
    intro g
    have hpinv_fix : toGp (Γ := Gp p) g • pinv = pinv := smul_algebraMap g ((p : ℚ_[p])⁻¹)
    have htriv : (cyclotomicRep (p := p) 0 g).restrictScalars ℤ_[p] (1 : ℤ_[p]) = 1 := by
      change ((cyclotomicGp g : ℤ_[p]) ^ 0) • (1 : ℤ_[p]) = 1; simp
    change (toGp (Γ := Gp p) g • pinv) ⊗ₜ[ℤ_[p]]
        ((cyclotomicRep (p := p) 0 g).restrictScalars ℤ_[p] 1) = pinv ⊗ₜ[ℤ_[p]] (1 : ℤ_[p])
    rw [hpinv_fix, htriv]
  refine ⟨yA + d, crysCocycles_witness_add_fixed hyA hd, ?_⟩
  rintro ⟨a, ha⟩
  let eB : Bmax (p := p) ⊗[ℤ_[p]] ℤ_[p] ≃ₗ[ℤ_[p]] Bmax (p := p) :=
    TensorProduct.rid ℤ_[p] (Bmax (p := p))
  let eA : Acris (p := p) ⊗[ℤ_[p]] ℤ_[p] ≃ₗ[ℤ_[p]] Acris (p := p) :=
    TensorProduct.rid ℤ_[p] (Acris (p := p))
  have hcomm : ∀ x : Acris (p := p) ⊗[ℤ_[p]] ℤ_[p],
      eB (TensorProduct.map (Acris.toBmax (p := p)).toLinearMap LinearMap.id x) =
        Acris.toBmax (eA x) := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul r s =>
      change s • Acris.toBmax r = Acris.toBmax (s • r)
      exact (map_smul (Acris.toBmax (p := p)) s r).symm
    | add x₁ x₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  have heB_yA : eB yA = Acris.toBmax y₀ := by
    change (1 : ℤ_[p]) • Acris.toBmax y₀ = Acris.toBmax y₀
    exact one_smul _ _
  have heB_d : eB d = pinv := by
    change (1 : ℤ_[p]) • pinv = pinv
    exact one_smul _ _
  have heq : Acris.toBmax (eA a) = Acris.toBmax y₀ + pinv := by
    rw [← hcomm a, ha, map_add, heB_yA, heB_d]
  have hpinv_mem : pinv ∈ Set.range (Acris.toBmax (p := p)) := by
    refine ⟨eA a - y₀, ?_⟩
    rw [map_sub, heq, add_sub_cancel_left]
  exact Acris.toBmax_p_inv_not_mem_range (p := p) hpinv_mem

end BmaxToBcrisDescentAndObstruction

/-! ============================================================================================
## Section 2: Integral `A_cris` / `A_cris / p^n` Cocycle Witness from FL Realization of `E_c`
============================================================================================ -/

section WitnessFromFLRealization

/-- Exact divided-Frobenius splitting identity for `SplitExtensionData.ofFilteredSection`:
`M₂.divFrob i (s_M m₁) = s_M (M₁.divFrob i m₁) + S.ι (e.offDiag i m₁)`. -/
lemma SplitExtensionData.ofFilteredSection_divFrob_eq
    {R : Type*} [CommRing R] {p : ℕ}
    {M₁ M₂ M₃ : FLModule R (RingHom.id R) p}
    (S : FLModule.StrictShortExact M₃ M₂ M₁)
    (s_M : M₁.Carrier →ₗ[R] M₂.Carrier)
    (hs_sec : S.π.toLinearMap.comp s_M = LinearMap.id)
    (hs_fil : ∀ i : ℕ, Submodule.map s_M (M₁.fil i) ≤ M₂.fil i)
    (i : ℕ) (m₁ : M₁.fil i) :
    M₂.divFrob i ⟨s_M m₁.1, hs_fil i ⟨m₁.1, m₁.2, rfl⟩⟩ =
      s_M (M₁.divFrob i m₁) +
        S.ι.toLinearMap ((SplitExtensionData.ofFilteredSection S s_M hs_sec hs_fil).offDiag i m₁) := by
  have hπ_s : ∀ x : M₁.Carrier, S.π.toLinearMap (s_M x) = x := fun x =>
    LinearMap.congr_fun hs_sec x
  have h1 : S.ι.toLinearMap ((SplitExtensionData.ofFilteredSection S s_M hs_sec hs_fil).offDiag i m₁) =
      M₂.divFrob i ⟨s_M m₁.1, hs_fil i ⟨m₁.1, m₁.2, rfl⟩⟩ -
        s_M (S.π.toLinearMap (M₂.divFrob i ⟨s_M m₁.1, hs_fil i ⟨m₁.1, m₁.2, rfl⟩⟩)) := by
    dsimp only [SplitExtensionData.ofFilteredSection, LinearMap.comp_apply, LinearMap.coe_mk,
      AddHom.coe_mk]
    exact congrArg Subtype.val ((LinearEquiv.ofInjective S.ι.toLinearMap S.inj).apply_symm_apply _)
  have hcomm := S.π.comm_divFrob i ⟨s_M m₁.1, hs_fil i ⟨m₁.1, m₁.2, rfl⟩⟩
  have hsub : (⟨S.π.toLinearMap (s_M m₁.1),
      S.π.map_fil i ⟨s_M m₁.1, hs_fil i ⟨m₁.1, m₁.2, rfl⟩, rfl⟩⟩ : M₁.fil i) = m₁ :=
    Subtype.ext (hπ_s m₁.1)
  rw [hsub] at hcomm
  rw [h1, hcomm, add_sub_cancel]

/-- **General Period Cocycle Witness from an Integral FL Realization of `E_c`**:
Given any `FLPeriodTarget P` (in particular `AcrisPeriodTarget` or `AcrisModPeriodTarget n`),
a Galois extension `cocycleRep ρ₁ ρ₃ c`, a strict short exact sequence
`S : 0 → M₃ → M₂ → M₁ → 0` with a filtered `R`-linear section `s_M` of `S.π`, and a `G`-equivariant
realization `Φ : cocycleRep ρ₁ ρ₃ c ≃ₗ[R] TcrisHom M₂ P` compatible with `ι₁ : T₁ ≃ TcrisHom M₁ P`
and `ι₃ : T₃ ≃ TcrisHom M₃ P`, the explicit period map
`y(t₃)(m₁) := (Φ (0, t₃)).toLinearMap (s_M m₁)`
satisfies all three hypotheses (`hy_fil`, `hy_divFrob`, `hy_gal`) of
`TcrisHom.extensionEquiv_of_periodLift` and `TcrisHom.extensionEquiv_of_periodLift_galAct`. -/
theorem periodWitness_of_flExtensionRealization
    {R : Type*} [CommRing R] {G : Type*} [Group G] {p : ℕ}
    {T₁ T₃ : Type*} [AddCommGroup T₁] [Module R T₁] [AddCommGroup T₃] [Module R T₃]
    {ρ₁ : Representation R G T₁} {ρ₃ : Representation R G T₃}
    (c : GalExtensionCocycle ρ₁ ρ₃)
    {M₁ M₂ M₃ : FLModule R (RingHom.id R) p}
    (S : FLModule.StrictShortExact M₃ M₂ M₁)
    (s_M : M₁.Carrier →ₗ[R] M₂.Carrier)
    (hs_sec : S.π.toLinearMap.comp s_M = LinearMap.id)
    (hs_fil : ∀ i : ℕ, Submodule.map s_M (M₁.fil i) ≤ M₂.fil i)
    (P : FLPeriodTarget R (RingHom.id R) p G)
    (ι₁ : T₁ ≃ₗ[R] TcrisHom M₁ P)
    (ι₃ : T₃ ≃ₗ[R] TcrisHom M₃ P)
    (Φ : (T₁ × T₃) ≃ₗ[R] TcrisHom M₂ P)
    (hΦ_gal : ∀ (g : G) (x : T₁ × T₃),
      Φ (cocycleRep ρ₁ ρ₃ c g x) = TcrisHom.rep M₂ P g (Φ x))
    (hΦ_inl : ∀ (t₁ : T₁) (m₂ : M₂.Carrier),
      (Φ (t₁, 0)).toLinearMap m₂ = (ι₁ t₁).toLinearMap (S.π.toLinearMap m₂))
    (hΦ_ι : ∀ (x : T₁ × T₃) (m₃ : M₃.Carrier),
      (Φ x).toLinearMap (S.ι.toLinearMap m₃) = (ι₃ x.2).toLinearMap m₃) :
    let e := SplitExtensionData.ofFilteredSection S s_M hs_sec hs_fil
    ∃ (y : T₃ →ₗ[R] (M₁.Carrier →ₗ[R] P.Carrier))
      (hy_fil : ∀ (t₃ : T₃) (i : ℕ), i ≤ p - 1 → ∀ m₁ ∈ M₁.fil i, y t₃ m₁ ∈ P.fil i),
      (∀ (t₃ : T₃) (i : ℕ) (hi : i ≤ p - 1) (m₁ : M₁.fil i),
        P.divFrob i hi ⟨y t₃ m₁.1, hy_fil t₃ i hi m₁.1 m₁.2⟩ =
          y t₃ (M₁.divFrob i m₁) + (ι₃ t₃).toLinearMap (e.offDiag i m₁)) ∧
      (∀ (g : G) (t₃ : T₃) (m₁ : M₁.Carrier),
        P.galAct g (y t₃ m₁) = y (ρ₃ g t₃) m₁ + (ι₁ (c.toFun g t₃)).toLinearMap m₁) := by
  intro e
  let y : T₃ →ₗ[R] (M₁.Carrier →ₗ[R] P.Carrier) :=
    { toFun := fun t₃ => (Φ (0, t₃)).toLinearMap.comp s_M
      map_add' := fun a b => LinearMap.ext fun m₁ => by
        change (Φ (0, a + b)).toLinearMap (s_M m₁) =
          (Φ (0, a)).toLinearMap (s_M m₁) + (Φ (0, b)).toLinearMap (s_M m₁)
        have hpair : ((0 : T₁), a + b) = ((0 : T₁), a) + ((0 : T₁), b) := by
          ext <;> simp
        rw [hpair, map_add]
        rfl
      map_smul' := fun r a => LinearMap.ext fun m₁ => by
        change (Φ (0, r • a)).toLinearMap (s_M m₁) = r • (Φ (0, a)).toLinearMap (s_M m₁)
        have hpair : ((0 : T₁), r • a) = r • ((0 : T₁), a) := by
          ext <;> simp
        rw [hpair, map_smul]
        rfl }
  have hy_fil : ∀ (t₃ : T₃) (i : ℕ), i ≤ p - 1 → ∀ m₁ ∈ M₁.fil i, y t₃ m₁ ∈ P.fil i :=
    fun t₃ i hi m₁ hm₁ => (Φ (0, t₃)).map_fil i hi ⟨s_M m₁, hs_fil i ⟨m₁, hm₁, rfl⟩, rfl⟩
  refine ⟨y, hy_fil, ?_, ?_⟩
  · intro t₃ i hi m₁
    have hcomm := (Φ (0, t₃)).comm_divFrob i hi ⟨s_M m₁.1, hs_fil i ⟨m₁.1, m₁.2, rfl⟩⟩
    have hdiv := SplitExtensionData.ofFilteredSection_divFrob_eq S s_M hs_sec hs_fil i m₁
    change P.divFrob i hi ⟨(Φ (0, t₃)).toLinearMap (s_M m₁.1), _⟩ =
      (Φ (0, t₃)).toLinearMap (s_M (M₁.divFrob i m₁)) + (ι₃ t₃).toLinearMap (e.offDiag i m₁)
    rw [← hcomm, hdiv, map_add, hΦ_ι (0, t₃) (e.offDiag i m₁)]
  · intro g t₃ m₁
    change P.galAct g ((Φ (0, t₃)).toLinearMap (s_M m₁)) =
      (Φ (0, ρ₃ g t₃)).toLinearMap (s_M m₁) + (ι₁ (c.toFun g t₃)).toLinearMap m₁
    have hgal := congrArg (fun f : TcrisHom M₂ P => f.toLinearMap (s_M m₁)) (hΦ_gal g (0, t₃))
    have hcoc : cocycleRep ρ₁ ρ₃ c g (0, t₃) = (c.toFun g t₃, 0) + (0, ρ₃ g t₃) := by
      ext
      · change ρ₁ g 0 + c.toFun g t₃ = c.toFun g t₃ + 0
        rw [map_zero, zero_add, add_zero]
      · change ρ₃ g t₃ = 0 + ρ₃ g t₃
        rw [zero_add]
    rw [hcoc, map_add] at hgal
    have hadd : (Φ (c.toFun g t₃, 0) + Φ (0, ρ₃ g t₃)).toLinearMap (s_M m₁) =
        (Φ (c.toFun g t₃, 0)).toLinearMap (s_M m₁) + (Φ (0, ρ₃ g t₃)).toLinearMap (s_M m₁) := rfl
    have hπ_s : S.π.toLinearMap (s_M m₁) = m₁ := LinearMap.congr_fun hs_sec m₁
    rw [hadd, hΦ_inl (c.toFun g t₃) (s_M m₁), hπ_s] at hgal
    change (TcrisHom.rep M₂ P g (Φ (0, t₃))).toLinearMap (s_M m₁) = _
    rw [← hgal, add_comm]

section AcrisRealizationSpecializations

variable {p : ℕ} [hp : ThePrime p]

/-- **Integral `A_cris` Witness from an Integral FL Realization of a Rank-1 Extension**:
Given a `Gp p`-equivariant realization
`Φ : cocycleRep (cyclotomicRep r) (cyclotomicRep 0) c ≃ TcrisHom M₂ AcrisPeriodTarget`
for `S : 0 → rankOne 0 → M₂ → rankOne r → 0` with a filtered section `s_M`,
extracts `y : Acris.pdFil r` and `α : ℤ_[p]` directly satisfying the hypotheses of
`StronglyDivisibleLattice.flExtension_of_crysCocycleWitness`. -/
theorem acrisWitness_of_flExtensionRealization
    {r : ℕ} (hr : r < p - 1)
    (c : GalExtensionCocycle (cyclotomicRep (p := p) r) (cyclotomicRep (p := p) 0))
    {M₂ : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p}
    (S : FLModule.StrictShortExact
      (FLModule.rankOne ℤ_[p] (RingHom.id ℤ_[p]) p 0 (by omega))
      M₂
      (FLModule.rankOne ℤ_[p] (RingHom.id ℤ_[p]) p r hr))
    (s_M : (FLModule.rankOne ℤ_[p] (RingHom.id ℤ_[p]) p r hr).Carrier →ₗ[ℤ_[p]] M₂.Carrier)
    (hs_sec : S.π.toLinearMap.comp s_M = LinearMap.id)
    (hs_fil : ∀ i : ℕ,
      Submodule.map s_M ((FLModule.rankOne ℤ_[p] (RingHom.id ℤ_[p]) p r hr).fil i) ≤ M₂.fil i)
    (Φ : (ℤ_[p] × ℤ_[p]) ≃ₗ[ℤ_[p]] TcrisHom M₂ (AcrisPeriodTarget (p := p)))
    (hΦ_gal : ∀ (g : Gp p) (x : ℤ_[p] × ℤ_[p]),
      Φ (cocycleRep (cyclotomicRep (p := p) r) (cyclotomicRep (p := p) 0) c g x) =
        TcrisHom.rep M₂ (AcrisPeriodTarget (p := p)) g (Φ x))
    (hΦ_inl : ∀ (t₁ : ℤ_[p]) (m₂ : M₂.Carrier),
      (Φ (t₁, 0)).toLinearMap m₂ =
        ((TcrisHom.equivCyclotomicAcris (p := p) r hr).symm t₁).toLinearMap (S.π.toLinearMap m₂))
    (hΦ_ι : ∀ (x : ℤ_[p] × ℤ_[p]) (m₃ : ℤ_[p]),
      (Φ x).toLinearMap (S.ι.toLinearMap m₃) =
        ((TcrisHom.equivCyclotomicAcris (p := p) 0 (by omega)).symm x.2).toLinearMap m₃) :
    ∃ (y : Acris.pdFil (p := p) r) (α : ℤ_[p]),
      Acris.divFrob (p := p) r (Nat.le_of_lt hr) y =
        y.1 + algebraMap ℤ_[p] (Acris (p := p)) α ∧
      ∀ g : Gp p, Acris.galAct g y.1 = y.1 + (c.toFun g 1) • Acris.tFontaine (p := p) ^ r := by
  have hr0 : 0 < p - 1 := by omega
  let ι₁ := (TcrisHom.equivCyclotomicAcris (p := p) r hr).symm
  let ι₃ := (TcrisHom.equivCyclotomicAcris (p := p) 0 hr0).symm
  obtain ⟨yLin, hy_fil, hy_div, hy_gal⟩ :=
    periodWitness_of_flExtensionRealization c S s_M hs_sec hs_fil (AcrisPeriodTarget (p := p))
      ι₁ ι₃ Φ hΦ_gal hΦ_inl hΦ_ι
  have h1_mem : (1 : ℤ_[p]) ∈ (FLModule.rankOne ℤ_[p] (RingHom.id ℤ_[p]) p r hr).fil r := by
    simp [FLModule.rankOne]
  let e := SplitExtensionData.ofFilteredSection S s_M hs_sec hs_fil
  let y : Acris.pdFil (p := p) r := ⟨yLin 1 1, hy_fil 1 r (Nat.le_of_lt hr) 1 h1_mem⟩
  let α : ℤ_[p] := e.offDiag r ⟨1, h1_mem⟩
  refine ⟨y, α, ?_, ?_⟩
  · have hd := hy_div 1 r (Nat.le_of_lt hr) ⟨1, h1_mem⟩
    have hdiv1 : (FLModule.rankOne ℤ_[p] (RingHom.id ℤ_[p]) p r hr).divFrob r ⟨1, h1_mem⟩ = 1 := by
      simp [FLModule.rankOne]
    have hι3 : (ι₃ 1).toLinearMap α = algebraMap ℤ_[p] (Acris (p := p)) α := by
      have h := TcrisHom.equivCyclotomicAcris_symm_apply (p := p) 0 hr0 1 α
      change (ι₃ 1).toLinearMap α = _
      rw [h, pow_zero, one_smul, Algebra.smul_def, mul_one]
    rw [hdiv1, hι3] at hd
    exact hd
  · intro g
    have hg := hy_gal g 1 1
    have htriv : cyclotomicRep (p := p) 0 g (1 : ℤ_[p]) = 1 := by
      change ((cyclotomicGp g : ℤ_[p]) ^ 0) • (1 : ℤ_[p]) = 1; simp
    have hι1 : (ι₁ (c.toFun g 1)).toLinearMap (1 : ℤ_[p]) =
        (c.toFun g 1) • Acris.tFontaine (p := p) ^ r := by
      have h := TcrisHom.equivCyclotomicAcris_symm_apply (p := p) r hr (c.toFun g 1) 1
      change (ι₁ (c.toFun g 1)).toLinearMap (1 : ℤ_[p]) = _
      rw [h, one_smul]
    rw [htriv, hι1] at hg
    exact hg

set_option maxHeartbeats 400000 in
/-- **Mod-`p^n` `A_cris / p^n` Witness from a Torsion FL Realization of a Rank-1 Extension**:
Given a `Gp p`-equivariant mod-`p^n` realization
`Φ : cocycleRep (cyclotomicModRep n r) (cyclotomicModRep n 0) c ≃ TcrisHom M₂ (AcrisModPeriodTarget n)`
for `S : 0 → rankOne 0 → M₂ → rankOne r → 0` with a filtered section `s_M`,
extracts `y : AcrisMod.fil n r` and `α : ℤ_[p]` with explicit divided-Frobenius and Galois
coboundary equations in `A_cris / p^n`. -/
theorem acrisModWitness_of_flExtensionRealization
    (n : ℕ) {r : ℕ} (hr : r < p - 1)
    (c : GalExtensionCocycle (cyclotomicModRep (p := p) n r) (cyclotomicModRep (p := p) n 0))
    {M₂ : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p}
    (S : FLModule.StrictShortExact
      (FLModule.rankOne ℤ_[p] (RingHom.id ℤ_[p]) p 0 (by omega))
      M₂
      (FLModule.rankOne ℤ_[p] (RingHom.id ℤ_[p]) p r hr))
    (s_M : (FLModule.rankOne ℤ_[p] (RingHom.id ℤ_[p]) p r hr).Carrier →ₗ[ℤ_[p]] M₂.Carrier)
    (hs_sec : S.π.toLinearMap.comp s_M = LinearMap.id)
    (hs_fil : ∀ i : ℕ,
      Submodule.map s_M ((FLModule.rankOne ℤ_[p] (RingHom.id ℤ_[p]) p r hr).fil i) ≤ M₂.fil i)
    (Φ : ((ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ n}) × (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ n})) ≃ₗ[ℤ_[p]]
      TcrisHom M₂ (AcrisModPeriodTarget (p := p) n))
    (hΦ_gal : ∀ (g : Gp p) (x : (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ n}) ×
        (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ n})),
      Φ (cocycleRep (cyclotomicModRep (p := p) n r) (cyclotomicModRep (p := p) n 0) c g x) =
        TcrisHom.rep M₂ (AcrisModPeriodTarget (p := p) n) g (Φ x))
    (hΦ_inl : ∀ (t₁ : ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ n}) (m₂ : M₂.Carrier),
      (Φ (t₁, 0)).toLinearMap m₂ =
        ((TcrisHom.equivCyclotomicAcrisMod (p := p) n r hr).symm t₁).toLinearMap
          (S.π.toLinearMap m₂))
    (hΦ_ι : ∀ (x : (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ n}) ×
        (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ n})) (m₃ : ℤ_[p]),
      (Φ x).toLinearMap (S.ι.toLinearMap m₃) =
        ((TcrisHom.equivCyclotomicAcrisMod (p := p) n 0 (by omega)).symm x.2).toLinearMap m₃) :
    ∃ (y : (AcrisMod.fil (p := p) n r).restrictScalars ℤ_[p]) (α : ℤ_[p]),
      AcrisMod.divFrob (p := p) n r (Nat.le_of_lt hr) y =
        y.1 + AcrisMod.mk n (algebraMap ℤ_[p] (Acris (p := p)) α) ∧
      ∀ g : Gp p, AcrisMod.galAct n g y.1 =
        y.1 + (show AcrisMod (p := p) n from
          ((TcrisHom.equivCyclotomicAcrisMod (p := p) n r hr).symm
            (c.toFun g 1)).toLinearMap 1) := by
  have hr0 : 0 < p - 1 := by omega
  let ι₁ := (TcrisHom.equivCyclotomicAcrisMod (p := p) n r hr).symm
  let ι₃ := (TcrisHom.equivCyclotomicAcrisMod (p := p) n 0 hr0).symm
  obtain ⟨yLin, hy_fil, hy_div, hy_gal⟩ :=
    periodWitness_of_flExtensionRealization c S s_M hs_sec hs_fil (AcrisModPeriodTarget (p := p) n)
      ι₁ ι₃ Φ hΦ_gal hΦ_inl hΦ_ι
  have h1_mem : (1 : ℤ_[p]) ∈ (FLModule.rankOne ℤ_[p] (RingHom.id ℤ_[p]) p r hr).fil r := by
    simp [FLModule.rankOne]
  let e := SplitExtensionData.ofFilteredSection S s_M hs_sec hs_fil
  let y : (AcrisMod.fil (p := p) n r).restrictScalars ℤ_[p] :=
    ⟨yLin 1 1, hy_fil 1 r (Nat.le_of_lt hr) 1 h1_mem⟩
  let α : ℤ_[p] := e.offDiag r ⟨1, h1_mem⟩
  refine ⟨y, α, ?_, ?_⟩
  · have hd := hy_div 1 r (Nat.le_of_lt hr) ⟨1, h1_mem⟩
    have hdiv1 : (FLModule.rankOne ℤ_[p] (RingHom.id ℤ_[p]) p r hr).divFrob r ⟨1, h1_mem⟩ = 1 := by
      simp [FLModule.rankOne]
    have hι3 : (show AcrisMod (p := p) n from (ι₃ 1).toLinearMap α) =
        AcrisMod.mk n (algebraMap ℤ_[p] (Acris (p := p)) α) := by
      have h := TcrisHom.equivCyclotomicAcrisMod_symm_mk_apply (p := p) n 0 hr0 (1 : ℤ_[p]) α
      change (show AcrisMod (p := p) n from
        (ι₃ (Submodule.Quotient.mk (1 : ℤ_[p]))).toLinearMap α) = _
      rw [h, pow_zero]
      have h1 : (1 : ℤ_[p]) • AcrisMod.mk n (1 : Acris (p := p)) =
          AcrisMod.mk n (1 : Acris (p := p)) := one_smul _ _
      rw [h1, ← acrisMod_mk_smul, Algebra.smul_def, mul_one]
    change AcrisMod.divFrob (p := p) n r (Nat.le_of_lt hr) y =
      y.1 + AcrisMod.mk n (algebraMap ℤ_[p] (Acris (p := p)) α)
    rw [hdiv1] at hd
    exact hd.trans (congrArg (y.1 + ·) hι3)
  · intro g
    have hg := hy_gal g 1 1
    have htriv : cyclotomicModRep (p := p) n 0 g (1 : ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ n}) = 1 := by
      change ((cyclotomicGp g : ℤ_[p]) ^ 0) • (1 : ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ n}) = 1
      simp
    rw [htriv] at hg
    exact hg

/-- **General-Rank Integral Witness for a Crystalline Extension `E_c` of `ℤ_[p]` by `T`**:
Given any `ℤ_[p]`-representation `ρ : Representation ℤ_[p] Γ T` and any crystalline cocycle
`c ∈ crysCocycles ρ`, let `E_c` be the crystalline extension `0 → T → E_c → ℤ_[p] → 0`
(`extensionRep (LinearMap.toSpanSingleton ℤ_[p] (crysCocycles ρ) ⟨c, hc⟩)`).
Whenever `E_c` admits an FL realization `Φ : E_c ≃ TcrisHom M₂ P` (for `P = AcrisPeriodTarget` or
`P = AcrisModPeriodTarget n`, composed with `toGp`) sitting in a strict short exact sequence
`S : 0 → M₃ → M₂ → M₁ → 0` with a filtered section `s_M` of `S.π`, the map
`y(m₁) := (Φ (0, 1)).toLinearMap (s_M m₁) ∈ P`
is an explicit integral period coboundary witness for `c`:
- `m₁ ∈ M₁.fil i → y m₁ ∈ P.fil i` (`i ≤ p - 1`),
- `P.divFrob i hi ⟨y m₁, _⟩ = y (M₁.divFrob i m₁) + (ι₃ 1).toLinearMap (e.offDiag i m₁)`,
- `∀ g : Γ, P.galAct g (y m₁) - y m₁ = (ι₁ (c g)).toLinearMap m₁`.
This bypasses direct `B_max → A_cris` denominator clearing. -/
theorem periodWitness_of_extRepRealization
    {Γ T : Type} [Group Γ] [OverGp Γ p] [AddCommGroup T] [Module ℤ_[p] T] [Module.Free ℤ_[p] T]
    {ρ : Representation ℤ_[p] Γ T} {c : Γ → T} (hc : c ∈ crysCocycles ρ)
    {M₁ M₂ M₃ : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p}
    (S : FLModule.StrictShortExact M₃ M₂ M₁)
    (s_M : M₁.Carrier →ₗ[ℤ_[p]] M₂.Carrier)
    (hs_sec : S.π.toLinearMap.comp s_M = LinearMap.id)
    (hs_fil : ∀ i : ℕ, Submodule.map s_M (M₁.fil i) ≤ M₂.fil i)
    (P : FLPeriodTarget ℤ_[p] (RingHom.id ℤ_[p]) p Γ)
    (ι₁ : T ≃ₗ[ℤ_[p]] TcrisHom M₁ P)
    (ι₃ : ℤ_[p] ≃ₗ[ℤ_[p]] TcrisHom M₃ P)
    (Φ : (T × ℤ_[p]) ≃ₗ[ℤ_[p]] TcrisHom M₂ P)
    (hΦ_gal : ∀ (g : Γ) (x : T × ℤ_[p]),
      Φ (extensionRep (LinearMap.toSpanSingleton ℤ_[p] (crysCocycles ρ) ⟨c, hc⟩) g x) =
        TcrisHom.rep M₂ P g (Φ x))
    (hΦ_inl : ∀ (v : T) (m₂ : M₂.Carrier),
      (Φ (v, 0)).toLinearMap m₂ = (ι₁ v).toLinearMap (S.π.toLinearMap m₂))
    (hΦ_ι : ∀ (x : T × ℤ_[p]) (m₃ : M₃.Carrier),
      (Φ x).toLinearMap (S.ι.toLinearMap m₃) = (ι₃ x.2).toLinearMap m₃) :
    let e := SplitExtensionData.ofFilteredSection S s_M hs_sec hs_fil
    ∃ (y : M₁.Carrier →ₗ[ℤ_[p]] P.Carrier)
      (hy_fil : ∀ (i : ℕ), i ≤ p - 1 → ∀ m₁ ∈ M₁.fil i, y m₁ ∈ P.fil i),
      (∀ (i : ℕ) (hi : i ≤ p - 1) (m₁ : M₁.fil i),
        P.divFrob i hi ⟨y m₁.1, hy_fil i hi m₁.1 m₁.2⟩ =
          y (M₁.divFrob i m₁) + (ι₃ 1).toLinearMap (e.offDiag i m₁)) ∧
      (∀ (g : Γ) (m₁ : M₁.Carrier),
        P.galAct g (y m₁) - y m₁ = (ι₁ (c g)).toLinearMap m₁) := by
  intro e
  let cExt : GalExtensionCocycle ρ (Representation.trivial ℤ_[p] Γ ℤ_[p]) :=
    { toFun := fun g => LinearMap.toSpanSingleton ℤ_[p] T (c g)
      cocycle := fun g₁ g₂ o => by
        change o • c (g₁ * g₂) = ρ g₁ (o • c g₂) + o • c g₁
        rw [crysCocycles.apply_mul hc g₁ g₂, smul_add, map_smul, add_comm] }
  have hrep_eq : ∀ (g : Γ) (x : T × ℤ_[p]),
      cocycleRep ρ (Representation.trivial ℤ_[p] Γ ℤ_[p]) cExt g x =
        extensionRep (LinearMap.toSpanSingleton ℤ_[p] (crysCocycles ρ) ⟨c, hc⟩) g x := by
    intro g ⟨v, o⟩
    rfl
  obtain ⟨yLin, hy_fil, hy_div, hy_gal⟩ :=
    periodWitness_of_flExtensionRealization cExt S s_M hs_sec hs_fil P ι₁ ι₃ Φ
      (fun g x => by rw [hrep_eq]; exact hΦ_gal g x) hΦ_inl hΦ_ι
  refine ⟨yLin 1, hy_fil 1, hy_div 1, fun g m₁ => ?_⟩
  have hg := hy_gal g 1 m₁
  have hc1 : cExt.toFun g 1 = c g := by
    change (1 : ℤ_[p]) • c g = c g
    exact one_smul _ _
  have htriv : Representation.trivial ℤ_[p] Γ ℤ_[p] g (1 : ℤ_[p]) = 1 := rfl
  rw [htriv, hc1] at hg
  rw [hg, add_sub_cancel_left]

end AcrisRealizationSpecializations

end WitnessFromFLRealization

/-! ============================================================================================
## Section 3: Direct Rank-1 / Weight-`r` `B_cris → A_cris` `p`-Denominator Descent
============================================================================================ -/

section DirectRankOneDescent

variable {p : ℕ} [hp : ThePrime p]

/-- Exact `p^k`-saturation equivalence for `Acris.pdFil r` (`r ≤ p`). -/
lemma Acris.p_pow_mul_mem_pdFil_iff {r : ℕ} (hr : r ≤ p) (k : ℕ) (x : Acris (p := p)) :
    (p : Acris (p := p)) ^ k * x ∈ Acris.pdFil (p := p) r ↔ x ∈ Acris.pdFil (p := p) r :=
  ⟨Acris.pdFil_p_pow_saturated hr k, fun hx => Ideal.mul_mem_left _ _ hx⟩

/-- Scaling `Acris.divFrob` by `(p : Acris) ^ k`. -/
lemma Acris.divFrob_p_pow_mul {r : ℕ} (hr : r ≤ p - 1) (k : ℕ)
    (x : Acris.pdFil (p := p) r) :
    Acris.divFrob (p := p) r hr
        ⟨(p : Acris (p := p)) ^ k * x.1, Ideal.mul_mem_left _ _ x.2⟩ =
      (p : Acris (p := p)) ^ k * Acris.divFrob (p := p) r hr x := by
  have hsub : (⟨(p : Acris (p := p)) ^ k * x.1, Ideal.mul_mem_left _ _ x.2⟩ :
      Acris.pdFil (p := p) r) = ((p : ℤ_[p]) ^ k) • x := by
    apply Subtype.ext
    change (p : Acris (p := p)) ^ k * x.1 = ((p : ℤ_[p]) ^ k) • x.1
    rw [Algebra.smul_def, map_pow, map_natCast]
  rw [hsub, LinearMap.map_smul, Algebra.smul_def, map_pow, map_natCast]

/-- For every `1 ≤ r < p - 1`, there exists `g : Gp p` such that `χ(g)^r - 1` is a unit in `ℤ_[p]`
(proved from cyclicity of `(ZMod p)ˣ` and `New.Selmer.exists_inertia_cyclotomicGp_eq`). -/
lemma exists_galois_cyclotomicGp_pow_sub_one_isUnit {r : ℕ} (hr0 : 0 < r) (hr : r < p - 1) :
    ∃ g : Gp p, IsUnit (((cyclotomicGp (p := p) g : ℤ_[p]) ^ r) - 1) := by
  have : Fact p.Prime := ⟨hp.out⟩
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf u = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_eq_fintype_card, ZMod.card_units]
  have hu_pow_ne : u ^ r ≠ 1 := by
    intro h1
    have hdvd := orderOf_dvd_of_pow_eq_one h1
    rw [hord] at hdvd
    have hle := Nat.le_of_dvd hr0 hdvd
    omega
  let a : ℕ := (u : ZMod p).val
  have ha_cast : (a : ZMod p) = (u : ZMod p) := ZMod.natCast_zmod_val (u : ZMod p)
  have ha_cop : p.Coprime a := by
    have hu_nz : (u : ZMod p) ≠ 0 := Units.ne_zero u
    rw [← ha_cast] at hu_nz
    have hnotdvd : ¬ p ∣ a := fun h => hu_nz ((ZMod.natCast_eq_zero_iff a p).mpr h)
    exact hp.out.coprime_iff_not_dvd.mpr hnotdvd
  obtain ⟨g, -, hg⟩ := New.Selmer.exists_inertia_cyclotomicGp_eq (p := p) a ha_cop
  refine ⟨g, ?_⟩
  rw [hg, PadicInt.isUnit_iff]
  by_contra hlt
  have hdvd_zp : (p : ℤ_[p]) ∣ (a : ℤ_[p]) ^ r - 1 := by
    have hnorm : ‖((a : ℤ_[p]) ^ r - 1)‖ < 1 := by
      have hle : ‖((a : ℤ_[p]) ^ r - 1)‖ ≤ 1 := PadicInt.norm_le_one _
      exact lt_of_le_of_ne hle hlt
    exact (PadicInt.norm_lt_one_iff_dvd _).mp hnorm
  rcases hdvd_zp with ⟨q, hq⟩
  have hmod : ((a : ZMod p) ^ r - 1 : ZMod p) = 0 := by
    have h1 := congrArg (PadicInt.toZMod (p := p)) hq
    simp only [map_sub, map_pow, map_natCast, map_one, map_mul, ZMod.natCast_self, zero_mul] at h1
    exact h1
  have hu_pow_eq : (u : ZMod p) ^ r = 1 := by
    rw [← ha_cast]
    exact sub_eq_zero.mp hmod
  exact hu_pow_ne (Units.ext (by simpa [Units.val_pow_eq_pow_val] using hu_pow_eq))

/-- **Direct `p^k`-Denominator Descent at Weight `r = 0`**:
Given `a ∈ Acris.pdFil 0` with `φ_0(a) - a = p^k * w` and `g • a - a = (p^k * c g) • 1`,
`AcrisMod.ker_divFrob_sub_id` finds a `G_p`-invariant shift `b • 1` (`b : ℤ_[p]`) such that
`a - b • 1 = p^k * y` for an integral `y ∈ Acris.pdFil 0` satisfying `φ_0(y) - y = w` and
`g • y - y = c g • 1` on the nose. -/
theorem direct_acris_p_pow_descent_zero (k : ℕ)
    (c : Gp p → ℤ_[p]) (a : Acris.pdFil (p := p) 0) (w : Acris (p := p))
    (ha_div : Acris.divFrob (p := p) 0 (Nat.zero_le _) a - a.1 = (p : Acris (p := p)) ^ k * w)
    (ha_gal : ∀ g : Gp p, Acris.galAct g a.1 - a.1 =
      ((p : ℤ_[p]) ^ k * c g) • Acris.tFontaine (p := p) ^ 0) :
    ∃ (b : ℤ_[p]) (y : Acris.pdFil (p := p) 0),
      a.1 - b • (1 : Acris (p := p)) = (p : Acris (p := p)) ^ k * y.1 ∧
      Acris.divFrob (p := p) 0 (Nat.zero_le _) y - y.1 = w ∧
      ∀ g : Gp p, Acris.galAct g y.1 - y.1 = (c g) • Acris.tFontaine (p := p) ^ 0 := by
  have hr0 : 0 < p - 1 := by
    have := hp.out.two_le
    omega
  have hmk_fix : AcrisMod.divFrob (p := p) k 0 (Nat.zero_le _)
      ⟨AcrisMod.mk k a.1, Ideal.mem_map_of_mem _ a.2⟩ = AcrisMod.mk k a.1 := by
    rw [AcrisMod.divFrob_mk]
    apply sub_eq_zero.mp
    rw [← acrisMod_mk_sub, ha_div]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨w, rfl⟩)
  obtain ⟨b, hb⟩ := (AcrisMod.ker_divFrob_sub_id (p := p) k 0 hr0
    ⟨AcrisMod.mk k a.1, Ideal.mem_map_of_mem _ a.2⟩).mp hmk_fix
  have hmem_span : a.1 - b • (1 : Acris (p := p)) ∈ Ideal.span {(p : Acris (p := p)) ^ k} := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change AcrisMod.mk k (a.1 - b • (1 : Acris (p := p))) = 0
    rw [acrisMod_mk_sub, acrisMod_mk_smul]
    have hb' : b • AcrisMod.mk k (1 : Acris (p := p)) = AcrisMod.mk k a.1 := by
      simpa [pow_zero] using hb
    rw [hb', sub_self]
  rcases Ideal.mem_span_singleton.mp hmem_span with ⟨y₀, hy₀⟩
  let y : Acris.pdFil (p := p) 0 := ⟨y₀, acris_mem_pdFil_zero y₀⟩
  refine ⟨b, y, hy₀, ?_, ?_⟩
  · apply Acris.p_pow_regular (p := p) k
    change (p : Acris (p := p)) ^ k * (Acris.divFrob 0 (Nat.zero_le _) y - y.1) =
      (p : Acris (p := p)) ^ k * w
    rw [mul_sub, ← Acris.divFrob_p_pow_mul (Nat.zero_le _) k y]
    have h1_pd : (1 : Acris (p := p)) ∈ Acris.pdFil (p := p) 0 := acris_mem_pdFil_zero 1
    have hsub : (⟨(p : Acris (p := p)) ^ k * y.1, Ideal.mul_mem_left _ _ y.2⟩ :
        Acris.pdFil (p := p) 0) = a - b • ⟨(1 : Acris (p := p)), h1_pd⟩ :=
      Subtype.ext hy₀.symm
    have hdiv1 : Acris.divFrob (p := p) 0 (Nat.zero_le _) ⟨(1 : Acris (p := p)), h1_pd⟩ = 1 := by
      simpa [pow_zero] using Acris.divFrob_tFontaine_pow (p := p) 0 (Nat.zero_le _)
    rw [hsub, map_sub, LinearMap.map_smul, hdiv1, ← hy₀, ← ha_div]
    ring
  · intro g
    apply Acris.p_pow_regular (p := p) k
    change (p : Acris (p := p)) ^ k * (Acris.galAct g y.1 - y.1) =
      (p : Acris (p := p)) ^ k * ((c g) • Acris.tFontaine (p := p) ^ 0)
    have hmul_gal : (p : Acris (p := p)) ^ k * Acris.galAct g y.1 =
        Acris.galAct g ((p : Acris (p := p)) ^ k * y.1) := by
      rw [acris_galAct_mul, acris_galAct_pow, acris_galAct_natCast]
    rw [mul_sub, hmul_gal, ← hy₀, acris_galAct_sub, acris_galAct_smul, acris_galAct_one]
    have hsub : Acris.galAct g a.1 - b • (1 : Acris (p := p)) - (a.1 - b • (1 : Acris (p := p))) =
        Acris.galAct g a.1 - a.1 := by ring
    rw [hsub, ha_gal g, pow_zero, Algebra.smul_def, Algebra.smul_def, map_mul, map_pow, map_natCast]
    ring

set_option maxHeartbeats 400000 in
/-- **Direct `p^k`-Denominator Descent at Weight `1 ≤ r < p - 1`**:
Given `a ∈ Acris.pdFil r` with `φ_r(a) - a = p^k * w` and `g • a - a = (p^k * c g) • t₀^r`,
`AcrisMod.ker_divFrob_sub_id`, `exists_galois_cyclotomicGp_pow_sub_one_isUnit`, and
`Acris.pdFil_p_pow_saturated` force `p^k ∣ a` directly in `Acris.pdFil r`.
Thus `a = p^k * y` for a unique `y ∈ Acris.pdFil r` satisfying `φ_r(y) - y = w` and
`g • y - y = c g • t₀^r`. -/
theorem direct_acris_p_pow_descent_pos {r : ℕ} (hr0 : 0 < r) (hr : r < p - 1) (k : ℕ)
    (c : Gp p → ℤ_[p]) (a : Acris.pdFil (p := p) r) (w : Acris (p := p))
    (ha_div : Acris.divFrob (p := p) r (Nat.le_of_lt hr) a - a.1 = (p : Acris (p := p)) ^ k * w)
    (ha_gal : ∀ g : Gp p, Acris.galAct g a.1 - a.1 =
      ((p : ℤ_[p]) ^ k * c g) • Acris.tFontaine (p := p) ^ r) :
    ∃ y : Acris.pdFil (p := p) r,
      a.1 = (p : Acris (p := p)) ^ k * y.1 ∧
      Acris.divFrob (p := p) r (Nat.le_of_lt hr) y - y.1 = w ∧
      ∀ g : Gp p, Acris.galAct g y.1 - y.1 = (c g) • Acris.tFontaine (p := p) ^ r := by
  have hrp : r ≤ p := by omega
  have hmk_fix : AcrisMod.divFrob (p := p) k r (Nat.le_of_lt hr)
      ⟨AcrisMod.mk k a.1, Ideal.mem_map_of_mem _ a.2⟩ = AcrisMod.mk k a.1 := by
    rw [AcrisMod.divFrob_mk]
    apply sub_eq_zero.mp
    rw [← acrisMod_mk_sub, ha_div]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨w, rfl⟩)
  obtain ⟨b, hb⟩ := (AcrisMod.ker_divFrob_sub_id (p := p) k r hr
    ⟨AcrisMod.mk k a.1, Ideal.mem_map_of_mem _ a.2⟩).mp hmk_fix
  -- Because `1 ≤ r < p - 1`, Galois equivariance forces `p^k ∣ b`.
  obtain ⟨g₀, hg₀_unit⟩ := exists_galois_cyclotomicGp_pow_sub_one_isUnit (p := p) hr0 hr
  have hpk_dvd_b_mul : (p : ℤ_[p]) ^ k ∣ b * (((cyclotomicGp (p := p) g₀ : ℤ_[p]) ^ r) - 1) := by
    rw [← AcrisMod.smul_tFontaine_pow_eq_zero_iff (p := p) hr k]
    have hgal_mk : AcrisMod.galAct k g₀ (AcrisMod.mk k a.1) - AcrisMod.mk k a.1 = 0 := by
      rw [AcrisMod.galAct_mk, ← acrisMod_mk_sub, ha_gal g₀]
      have hmul : ((p : ℤ_[p]) ^ k * c g₀) • Acris.tFontaine (p := p) ^ r =
          (p : Acris (p := p)) ^ k * ((c g₀) • Acris.tFontaine (p := p) ^ r) := by
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_pow, map_natCast, mul_assoc]
      rw [hmul]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨_, rfl⟩)
    have hb' : b • AcrisMod.mk k (Acris.tFontaine (p := p) ^ r) = AcrisMod.mk k a.1 := hb
    rw [← hb'] at hgal_mk
    have hgal_b : AcrisMod.galAct k g₀ (b • AcrisMod.mk k (Acris.tFontaine (p := p) ^ r)) =
        (b * ((cyclotomicGp (p := p) g₀ : ℤ_[p]) ^ r)) •
          AcrisMod.mk k (Acris.tFontaine (p := p) ^ r) := by
      rw [← acrisMod_mk_smul, AcrisMod.galAct_mk,
        acris_galAct_smul, Acris.galAct_tFontaine_pow,
        smul_smul, acrisMod_mk_smul]
    rw [hgal_b] at hgal_mk
    have hsub_smul : (b * ((cyclotomicGp (p := p) g₀ : ℤ_[p]) ^ r)) •
          AcrisMod.mk k (Acris.tFontaine (p := p) ^ r) -
        b • AcrisMod.mk k (Acris.tFontaine (p := p) ^ r) =
        (b * (((cyclotomicGp (p := p) g₀ : ℤ_[p]) ^ r) - 1)) •
          AcrisMod.mk k (Acris.tFontaine (p := p) ^ r) := by
      rw [← acrisMod_mk_smul, ← acrisMod_mk_smul, ← acrisMod_mk_smul, ← acrisMod_mk_sub]
      congr 1
      rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, map_sub, map_one]
      ring
    rw [← hsub_smul]
    exact hgal_mk
  have hpk_dvd_b : (p : ℤ_[p]) ^ k ∣ b := hg₀_unit.dvd_mul_right.mp hpk_dvd_b_mul
  have ha_zero_mk : AcrisMod.mk k a.1 = 0 := by
    have hb' : b • AcrisMod.mk k (Acris.tFontaine (p := p) ^ r) = AcrisMod.mk k a.1 := hb
    rw [← hb']
    exact (AcrisMod.smul_tFontaine_pow_eq_zero_iff (p := p) hr k b).mpr hpk_dvd_b
  have ha_mem_span : a.1 ∈ Ideal.span {(p : Acris (p := p)) ^ k} :=
    Ideal.Quotient.eq_zero_iff_mem.mp ha_zero_mk
  rcases Ideal.mem_span_singleton.mp ha_mem_span with ⟨y₀, hy₀⟩
  have hy_pd : y₀ ∈ Acris.pdFil (p := p) r :=
    Acris.pdFil_p_pow_saturated hrp k (hy₀ ▸ a.2)
  let y : Acris.pdFil (p := p) r := ⟨y₀, hy_pd⟩
  refine ⟨y, hy₀, ?_, ?_⟩
  · apply Acris.p_pow_regular (p := p) k
    change (p : Acris (p := p)) ^ k * (Acris.divFrob r (Nat.le_of_lt hr) y - y.1) =
      (p : Acris (p := p)) ^ k * w
    rw [mul_sub, ← Acris.divFrob_p_pow_mul (Nat.le_of_lt hr) k y]
    have hsub : (⟨(p : Acris (p := p)) ^ k * y.1, Ideal.mul_mem_left _ _ y.2⟩ :
        Acris.pdFil (p := p) r) = a := Subtype.ext hy₀.symm
    rw [hsub, ← hy₀, ha_div]
  · intro g
    apply Acris.p_pow_regular (p := p) k
    change (p : Acris (p := p)) ^ k * (Acris.galAct g y.1 - y.1) =
      (p : Acris (p := p)) ^ k * ((c g) • Acris.tFontaine (p := p) ^ r)
    have hmul_gal : (p : Acris (p := p)) ^ k * Acris.galAct g y.1 =
        Acris.galAct g ((p : Acris (p := p)) ^ k * y.1) := by
      rw [acris_galAct_mul, acris_galAct_pow, acris_galAct_natCast]
    rw [mul_sub, hmul_gal, ← hy₀, ha_gal g, Algebra.smul_def, Algebra.smul_def,
      map_mul, map_pow, map_natCast, mul_assoc]

/-- **Unified Direct `p^k`-Denominator Descent for All Weights `r < p - 1`**:
Combines `direct_acris_p_pow_descent_zero` (`r = 0`, using a `G_p`-invariant shift `b • 1`) and
`direct_acris_p_pow_descent_pos` (`1 ≤ r < p - 1`, where `p^k ∣ a` on the nose). -/
theorem direct_acris_p_pow_descent {r : ℕ} (hr : r < p - 1) (k : ℕ)
    (c : Gp p → ℤ_[p]) (a : Acris.pdFil (p := p) r) (w : Acris (p := p))
    (ha_div : Acris.divFrob (p := p) r (Nat.le_of_lt hr) a - a.1 = (p : Acris (p := p)) ^ k * w)
    (ha_gal : ∀ g : Gp p, Acris.galAct g a.1 - a.1 =
      ((p : ℤ_[p]) ^ k * c g) • Acris.tFontaine (p := p) ^ r) :
    ∃ y : Acris.pdFil (p := p) r,
      Acris.divFrob (p := p) r (Nat.le_of_lt hr) y - y.1 = w ∧
      ∀ g : Gp p, Acris.galAct g y.1 - y.1 = (c g) • Acris.tFontaine (p := p) ^ r := by
  by_cases hr0 : r = 0
  · subst hr0
    obtain ⟨_, y, _, hdiv, hgal⟩ := direct_acris_p_pow_descent_zero k c a w ha_div ha_gal
    exact ⟨y, hdiv, hgal⟩
  · obtain ⟨y, _, hdiv, hgal⟩ :=
      direct_acris_p_pow_descent_pos (Nat.pos_of_ne_zero hr0) hr k c a w ha_div ha_gal
    exact ⟨y, hdiv, hgal⟩

/-- **FL Extension Realization from a `p^k`-Denominator Crystalline Cocycle Witness**:
Directly connects `direct_acris_p_pow_descent` to
`StronglyDivisibleLattice.flExtension_of_crysCocycleWitness`. -/
theorem flExtension_of_p_pow_crysCocycleWitness {r : ℕ} (hr : r < p - 1) (k : ℕ)
    (c : GalExtensionCocycle (cyclotomicRep (p := p) r) (cyclotomicRep (p := p) 0))
    (a : Acris.pdFil (p := p) r) (α : ℤ_[p])
    (ha_div : Acris.divFrob (p := p) r (Nat.le_of_lt hr) a - a.1 =
      (p : Acris (p := p)) ^ k * algebraMap ℤ_[p] (Acris (p := p)) α)
    (ha_gal : ∀ g : Gp p, Acris.galAct g a.1 - a.1 =
      ((p : ℤ_[p]) ^ k * c.toFun g 1) • Acris.tFontaine (p := p) ^ r) :
    let e := SplitExtensionData.rankOneScalar (R := ℤ_[p]) (p := p) r hr α
    let M₂ := twoStepFL e
    M₂.toFilteredModule.IsSaturated ∧
    FLModule.HasRankOneDevissage M₂ ∧
    (fun g : Gp p => c.toFun g 1) ∈ New.Period.crysCocycles (cyclotomicRep (p := p) r) ∧
    (∃ Φ : (ℤ_[p] × ℤ_[p]) ≃ₗ[ℤ_[p]] TcrisHom M₂ (AcrisPeriodTarget (p := p)),
      ∀ (g : Gp p) (x : ℤ_[p] × ℤ_[p]),
        Φ (cocycleRep (cyclotomicRep (p := p) r) (cyclotomicRep (p := p) 0) c g x) =
          TcrisHom.rep M₂ (AcrisPeriodTarget (p := p)) g (Φ x)) := by
  obtain ⟨y, hy_div, hy_gal⟩ :=
    direct_acris_p_pow_descent hr k (fun g => c.toFun g 1) a
      (algebraMap ℤ_[p] (Acris (p := p)) α) ha_div ha_gal
  exact flExtension_of_crysCocycleWitness hr c y α
    (eq_add_of_sub_eq' hy_div)
    (fun g => eq_add_of_sub_eq' (hy_gal g))

end DirectRankOneDescent

/-! ============================================================================================
## Section 4: Nonzero Examples
============================================================================================ -/

section Regressions

variable {p : ℕ} [hp : ThePrime p]

/-- **Example 1 (Nonzero Obstruction)**:
`p⁻¹ ⊗ 1 ∈ B_max ⊗ ℤ_[p]` is a nonzero `B_max`-coboundary witness for the zero cocycle
`0 ∈ crysCocycles (cyclotomicRep 0)` that does not lie in the image of `A_cris ⊗ ℤ_[p]`. -/
theorem regression_obstruction_p_inv_nonzero :
    ∃ y : Bmax (p := p) ⊗[ℤ_[p]] ℤ_[p],
      y ≠ 0 ∧
      (∀ g : Gp p, (1 : Bmax (p := p)) ⊗ₜ[ℤ_[p]] (0 : ℤ_[p]) =
        tensorAction (Bmax (p := p)) g (cyclotomicRep (p := p) 0 g) y - y) ∧
      y ∉ Set.range
        (TensorProduct.map (Acris.toBmax (p := p)).toLinearMap
          (LinearMap.id : ℤ_[p] →ₗ[ℤ_[p]] ℤ_[p])) := by
  obtain ⟨y, hy_cob, hy_not⟩ := not_all_bmax_witness_mem_acris (p := p)
  refine ⟨y, ?_, hy_cob, hy_not⟩
  intro hy0
  apply hy_not
  exact ⟨0, by rw [map_zero, hy0]⟩

set_option maxHeartbeats 400000 in
/-- **Example 2 (Nonzero `p`-Denominator Descent with a `G_p`-Invariant Shift at `r = 0`)**:
Constructs `a = p * y₀ + 1 ∈ Acris.pdFil 0` (not divisible by `p`) for a weight-0 crystalline
cocycle with `φ_0(y₀) - y₀ = 1 ≠ 0`, and shows that `direct_acris_p_pow_descent_zero` strips the
`G_p`-invariant shift `1` and recovers an integral witness `y` with `φ_0(y) - y = 1 ≠ 0`. -/
theorem regression_p_pow_descent_shifted_zero :
    ∃ (c : Gp p → ℤ_[p]) (a : Acris.pdFil (p := p) 0),
      (¬ (p : Acris (p := p)) ∣ a.1) ∧
      (Acris.divFrob (p := p) 0 (Nat.zero_le _) a - a.1 =
        (p : Acris (p := p)) ^ 1 * (1 : Acris (p := p))) ∧
      (∀ g : Gp p, Acris.galAct g a.1 - a.1 =
        ((p : ℤ_[p]) ^ 1 * c g) • Acris.tFontaine (p := p) ^ 0) ∧
      (∃ y : Acris.pdFil (p := p) 0,
        Acris.divFrob (p := p) 0 (Nat.zero_le _) y - y.1 = (1 : Acris (p := p)) ∧
        (1 : Acris (p := p)) ≠ 0 ∧
        ∀ g : Gp p, Acris.galAct g y.1 - y.1 = (c g) • Acris.tFontaine (p := p) ^ 0) := by
  have hr0 : 0 < p - 1 := by
    have := hp.out.two_le
    omega
  obtain ⟨y₀, hy₀⟩ := Acris.exists_divFrob_sub_self_eq (p := p) 0 hr0 (1 : Acris (p := p))
  have hker : ∀ g : Gp p, ∃ b : ℤ_[p],
      b • Acris.tFontaine (p := p) ^ 0 = Acris.galAct g y₀.1 - y₀.1 := by
    intro g
    have hmem : Acris.galAct g y₀.1 - y₀.1 ∈ Acris.pdFil (p := p) 0 :=
      acris_mem_pdFil_zero _
    refine (Acris.ker_divFrob_sub_id (p := p) 0 hr0 ⟨Acris.galAct g y₀.1 - y₀.1, hmem⟩).mp ?_
    have hsub : (⟨Acris.galAct g y₀.1 - y₀.1, hmem⟩ : Acris.pdFil (p := p) 0) =
        ⟨Acris.galAct g y₀.1, Acris.galAct_mem_pdFil g 0 y₀.2⟩ - y₀ := Subtype.ext rfl
    have hdiv_sub : Acris.divFrob (p := p) 0 (Nat.zero_le _) ⟨Acris.galAct g y₀.1 - y₀.1, hmem⟩ =
        Acris.divFrob (p := p) 0 (Nat.zero_le _) ⟨Acris.galAct g y₀.1, Acris.galAct_mem_pdFil g 0 y₀.2⟩ -
          Acris.divFrob (p := p) 0 (Nat.zero_le _) y₀ :=
      (congrArg (Acris.divFrob (p := p) 0 (Nat.zero_le _)) hsub).trans (map_sub _ _ _)
    have hy₀' : Acris.divFrob (p := p) 0 (Nat.zero_le _) y₀ = y₀.1 + 1 := eq_add_of_sub_eq' hy₀
    rw [hdiv_sub, ← Acris.galAct_divFrob g 0 (Nat.zero_le _) y₀, hy₀', acris_galAct_add,
      acris_galAct_one]
    ring
  choose c hc using hker
  let a : Acris.pdFil (p := p) 0 := ⟨(p : Acris (p := p)) * y₀.1 + 1, acris_mem_pdFil_zero _⟩
  have ha_not_dvd : ¬ (p : Acris (p := p)) ∣ a.1 := by
    rintro ⟨q, hq⟩
    have h1 : (p : Acris (p := p)) * (q - y₀.1) = 1 := by
      change (p : Acris (p := p)) * y₀.1 + 1 = (p : Acris (p := p)) * q at hq
      linear_combination -hq
    have h1_amax : (p : Amax (p := p)) * Acris.toAmax (q - y₀.1) = 1 := by
      have h := congrArg (Acris.toAmax (p := p)) h1
      simpa [map_mul, map_natCast, map_one] using h
    exact Amax.p_not_isUnit (p := p) (isUnit_iff_exists_inv.mpr ⟨Acris.toAmax (q - y₀.1), h1_amax⟩)
  have ha_div : Acris.divFrob (p := p) 0 (Nat.zero_le _) a - a.1 =
      (p : Acris (p := p)) ^ 1 * (1 : Acris (p := p)) := by
    have h1_mem : (1 : Acris (p := p)) ∈ Acris.pdFil (p := p) 0 := acris_mem_pdFil_zero 1
    have ha_eq : a = ⟨(p : Acris (p := p)) ^ 1 * y₀.1, Ideal.mul_mem_left _ _ y₀.2⟩ +
        ⟨(1 : Acris (p := p)), h1_mem⟩ := Subtype.ext (by simp [a])
    have hdiv1 : Acris.divFrob (p := p) 0 (Nat.zero_le _) ⟨(1 : Acris (p := p)), h1_mem⟩ = 1 := by
      simpa [pow_zero] using Acris.divFrob_tFontaine_pow (p := p) 0 (Nat.zero_le _)
    rw [ha_eq, map_add, Acris.divFrob_p_pow_mul (Nat.zero_le _) 1 y₀, hdiv1]
    change (p : Acris (p := p)) ^ 1 * Acris.divFrob 0 (Nat.zero_le _) y₀ + 1 -
        ((p : Acris (p := p)) ^ 1 * y₀.1 + 1) = (p : Acris (p := p)) ^ 1 * 1
    have hsub : (p : Acris (p := p)) ^ 1 * Acris.divFrob 0 (Nat.zero_le _) y₀ + 1 -
        ((p : Acris (p := p)) ^ 1 * y₀.1 + 1) =
        (p : Acris (p := p)) ^ 1 * (Acris.divFrob 0 (Nat.zero_le _) y₀ - y₀.1) := by ring
    rw [hsub, hy₀]
  have ha_gal : ∀ g : Gp p, Acris.galAct g a.1 - a.1 =
      ((p : ℤ_[p]) ^ 1 * c g) • Acris.tFontaine (p := p) ^ 0 := by
    intro g
    change Acris.galAct g ((p : Acris (p := p)) * y₀.1 + 1) - ((p : Acris (p := p)) * y₀.1 + 1) = _
    rw [acris_galAct_add, acris_galAct_mul, acris_galAct_natCast, acris_galAct_one]
    have hsub : (p : Acris (p := p)) * Acris.galAct g y₀.1 + 1 - ((p : Acris (p := p)) * y₀.1 + 1) =
        (p : Acris (p := p)) * (Acris.galAct g y₀.1 - y₀.1) := by ring
    rw [hsub, ← hc g, pow_zero, pow_one, Algebra.smul_def, Algebra.smul_def, map_mul, map_natCast,
      mul_assoc]
  obtain ⟨_, y, _, hy_div, hy_gal⟩ :=
    direct_acris_p_pow_descent_zero 1 c a (1 : Acris (p := p)) ha_div ha_gal
  refine ⟨c, a, ha_not_dvd, ha_div, ha_gal, y, hy_div, Acris.one_ne_zero, hy_gal⟩

/-- **Example 3 (Nonzero Integral `A_cris` Witness at Weight `r < p - 1`)**:
For any weight `r < p - 1`, constructs directly from `Acris.exists_divFrob_sub_self_eq`
and `Acris.ker_divFrob_sub_id` a crystalline Galois extension cocycle `c` together with
an integral witness `y : Acris.pdFil r` satisfying `φ_r(y) = y + 1` (with `1 ≠ 0` in `A_cris`)
and `g • y = y + (c g 1) • t₀^r`. -/
theorem regression_roundtrip_realization_to_acrisWitness {r : ℕ} (hr : r < p - 1) :
    ∃ (c : GalExtensionCocycle (cyclotomicRep (p := p) r) (cyclotomicRep (p := p) 0))
      (y : Acris.pdFil (p := p) r),
      Acris.divFrob (p := p) r (Nat.le_of_lt hr) y = y.1 + (1 : Acris (p := p)) ∧
      (1 : Acris (p := p)) ≠ 0 ∧
      ∀ g : Gp p, Acris.galAct g y.1 = y.1 + (c.toFun g 1) • Acris.tFontaine (p := p) ^ r := by
  obtain ⟨y₀, hy₀⟩ := Acris.exists_divFrob_sub_self_eq (p := p) r hr (1 : Acris (p := p))
  have hy₀_div : Acris.divFrob (p := p) r (Nat.le_of_lt hr) y₀ = y₀.1 + 1 := eq_add_of_sub_eq' hy₀
  have hker : ∀ g : Gp p, ∃ b : ℤ_[p],
      b • Acris.tFontaine (p := p) ^ r = Acris.galAct g y₀.1 - y₀.1 := by
    intro g
    have hmem : Acris.galAct g y₀.1 - y₀.1 ∈ Acris.pdFil (p := p) r :=
      Submodule.sub_mem _ (Acris.galAct_mem_pdFil g r y₀.2) y₀.2
    refine (Acris.ker_divFrob_sub_id (p := p) r hr ⟨Acris.galAct g y₀.1 - y₀.1, hmem⟩).mp ?_
    have hsub : (⟨Acris.galAct g y₀.1 - y₀.1, hmem⟩ : Acris.pdFil (p := p) r) =
        ⟨Acris.galAct g y₀.1, Acris.galAct_mem_pdFil g r y₀.2⟩ - y₀ := Subtype.ext rfl
    have hdiv_sub : Acris.divFrob (p := p) r (Nat.le_of_lt hr) ⟨Acris.galAct g y₀.1 - y₀.1, hmem⟩ =
        Acris.divFrob (p := p) r (Nat.le_of_lt hr) ⟨Acris.galAct g y₀.1, Acris.galAct_mem_pdFil g r y₀.2⟩ -
          Acris.divFrob (p := p) r (Nat.le_of_lt hr) y₀ :=
      (congrArg (Acris.divFrob (p := p) r (Nat.le_of_lt hr)) hsub).trans (map_sub _ _ _)
    rw [hdiv_sub, ← Acris.galAct_divFrob g r (Nat.le_of_lt hr) y₀, hy₀_div, acris_galAct_add,
      acris_galAct_one]
    ring
  choose b hb using hker
  have hb_unique : ∀ {a₁ a₂ : ℤ_[p]},
      a₁ • Acris.tFontaine (p := p) ^ r = a₂ • Acris.tFontaine (p := p) ^ r → a₁ = a₂ := by
    intro a₁ a₂ h
    apply (TcrisHom.equivCyclotomicAcris (p := p) r hr).symm.injective
    ext s
    rw [TcrisHom.equivCyclotomicAcris_symm_apply, TcrisHom.equivCyclotomicAcris_symm_apply, h]
  let c' : GalExtensionCocycle (cyclotomicRep (p := p) r) (cyclotomicRep (p := p) 0) :=
    { toFun := fun g => (b g) • LinearMap.id
      cocycle := fun g₁ g₂ t₃ => by
        change b (g₁ * g₂) * t₃ = ((cyclotomicGp g₁ : ℤ_[p]) ^ r * (b g₂ * t₃)) +
          b g₁ * ((cyclotomicGp g₂ : ℤ_[p]) ^ 0 * t₃)
        rw [pow_zero, one_mul]
        have hcoc : b (g₁ * g₂) = (cyclotomicGp g₁ : ℤ_[p]) ^ r * b g₂ + b g₁ := by
          apply hb_unique
          rw [add_smul, mul_smul, hb (g₁ * g₂), hb g₁]
          have hgal_mul : Acris.galAct (g₁ * g₂) y₀.1 = Acris.galAct g₁ (Acris.galAct g₂ y₀.1) := by
            change Acris.act (1, g₁ * g₂) y₀.1 = Acris.act (1, g₁) (Acris.act (1, g₂) y₀.1)
            rw [show ((1, g₁ * g₂) : FrobGal (p := p)) = (1, g₁) * (1, g₂) by ext <;> simp,
              Acris.act_mul]
            rfl
          have hgy2 : Acris.galAct g₂ y₀.1 = y₀.1 + b g₂ • Acris.tFontaine (p := p) ^ r :=
            eq_add_of_sub_eq' (hb g₂).symm
          rw [hgal_mul, hgy2, acris_galAct_add, acris_galAct_smul, Acris.galAct_tFontaine_pow,
            Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
          ring
        rw [hcoc]; ring }
  refine ⟨c', y₀, hy₀_div, Acris.one_ne_zero, fun g => ?_⟩
  change Acris.galAct g y₀.1 = y₀.1 + (b g * 1) • Acris.tFontaine (p := p) ^ r
  rw [mul_one]
  exact eq_add_of_sub_eq' (hb g).symm

end Regressions

end New.Congruences.FontaineLaffaille
