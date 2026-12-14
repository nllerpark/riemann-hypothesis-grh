/-
Copyright (c) 2026 Park Junhu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Park Junhu
-/
import New.Congruences.FontaineLaffaille.O5ChartFreeFixedRatios
import Lib.PadicHodge.Crystalline.HodgeTateJumps
import New.Congruences.FontaineLaffaille.AcrisSaturation
import New.Congruences.FontaineLaffaille.AcrisHigherFundSeq
import New.Congruences.FontaineLaffaille.TcrisExactness

/-!
# Essential Image of Crystalline Lattices (Fontaine–Laffaille 1982 & Laffaille 1980)

Connects the definition `New.Period.IsCrystalline` in
`Lib.PadicHodge.Crystalline.Basic` to the Fontaine–Laffaille category `FLModule` and
realization functor `T_cris^* = TcrisHom · P`:

1. **Filtered `φ`-module `D_cris(L)` from `New.Period.IsCrystalline`**:
   - `BmaxFixed Γ`: the fixed field `B_max^Γ` (proved to be a `Field` via chart-free Ax–Sen–Tate),
     stable under Frobenius `frobEnd`.
   - `Dcris ρ`: `fixedPeriods ρ Bmax ⊤` as a `BmaxFixed Γ`-submodule of `Bmax ⊗[ℤ_[p]] T`,
     equipped with Frobenius `Dcris.frob`, Hodge filtration `Dcris.hodgeFil` pulled back from
     `t^r • (BdRPlus ⊗[ℤ_[p]] T)` in `BdR ⊗[ℤ_[p]] T`, and the canonical comparison isomorphism
     `Dcris.compEquiv_of_isCrystalline : Bmax ⊗[BmaxFixed Γ] Dcris ρ ≃ₗ[Bmax] Bmax ⊗[ℤ_[p]] T`.
   - Specialization `DcrisLat L` for `L : GalLattice O Γ` preserving the `O`-action.

2. **`B_max → B_cris = A_cris[1/t]` Frobenius descent (`galois_local_derivation.tex:104-108`)**:
   - `Amax.frobToAcris : Amax →ₐ[ℤ_[p]] Acris` lifting `φ(ξ/p) = φ(ξ)/p ∈ A_cris`, with
     `Acris.toAmax (Amax.frobToAcris x) = frobEnd x`, `Amax.frobToAcris (Acris.toAmax y) = Acris.frob y`,
     and `Gp p`-equivariance.
   - `Bcris := Localization.Away (Acris.tPeriod : Acris)` with `Bcris.toBmax`, `Bmax.frobToBcris`,
     and `IsCrystalline.span_fixedPeriods_Bcris` (any `B_max`-crystalline representation already has
     invariant generating columns over `A_cris[1/t]`).

3. **Fontaine's primitive period `t₀ = tPeriod / p` and fundamental kernel for all `0 ≤ r < p - 1`**:
   - `Acris.tFontaine` associated to `μ`, `p * tFontaine = tPeriod`, `φ(t₀) = p t₀`, `g • t₀ = χ(g) t₀`,
     `t₀^r ∈ Acris.pdFil r`, `φ_r(t₀^r) = t₀^r`, and `¬ (p ∣ t₀^r)` in `A_cris` for `r < p - 1`.
   - `Acris.exists_divFrob_sub_self_eq`, `Acris.ker_divFrob_sub_id`, and
     `AcrisMod.ker_divFrob_sub_id` for all `0 ≤ r < p - 1` and all `n : ℕ`.
   - `TcrisHom.equivCyclotomicAcris` and `TcrisHom.equivCyclotomicAcrisMod`:
     `T_cris^*(rankOne ℤ_[p] id p r hr, A_cris / p^n) ≃ ℤ_[p] / p^n (r)` `Gp p`-equivariantly.

4. **Integral and torsion dual functor `D_cris^*(T) = Hom_Γ(T, P)` and adjunction unit**:
   - `PreFLModule`, `DcrisHom ρ P`, its filtration and divided Frobenius, contravariant
     functoriality `DcrisHom.map`, and canonical `Γ`-equivariant functorial adjunction unit
     `DcrisHom.adjUnit`.
   - For `T = ℤ_[p](r)` and `T_n = ℤ_[p]/p^n(r)` (`0 ≤ r < p - 1`), canonical embedding of
     `rankOne ℤ_[p] id p r hr` into `DcrisHom` via `t₀^r` and proof that the adjunction unit
     into `T_cris^*(rankOne r)` is a `Gp p`-equivariant isomorphism.

5. **Strongly divisible lattices, saturated mod-`p^n` reduction, and projective graded pieces**:
   - Over a PID `O`, any `p`-saturated finite free filtered module has free (hence projective)
     graded pieces `gr^i M` over `O`, and its mod-`p^n` reduction `M / p^n M` has free (hence
     projective) graded pieces over `O / p^n`.
   - Over a finite product ring `∏_ι (O / p^n)` (modeling `R_n = O_{K_v} ⊗_{ℤ_p} (O / p^n)`),
     factorwise-free modules are projective.
   - Reduction `FLModule.modPow` and invariance `TcrisHom (M.modPow n) (AcrisModPeriodTarget n) ≃
     TcrisHom M (AcrisModPeriodTarget n)`.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 80000

namespace New.Congruences.FontaineLaffaille

open New New.Period New.Lift New.Variety Submodule TensorProduct

/-! ### Section 1: Filtered `φ`-Module `D_cris(L)` from `New.Period.IsCrystalline` -/

section DcrisModule

variable {p : ℕ} [hp : ThePrime p] {Γ : Type*} [Group Γ] [𝒥 : OverGp Γ p]

/-- The `ℚ_[p]`-subalgebra `B_max^Γ` of elements of `B_max` fixed by `toGp g` for all `g : Γ`. -/
def BmaxFixed (Γ : Type*) [Group Γ] [OverGp Γ p] : Subalgebra ℚ_[p] (Bmax (p := p)) where
  carrier := {b : Bmax (p := p) | ∀ g : Γ, toGp g • b = b}
  mul_mem' {a b} ha hb g := by rw [smul_mul', ha g, hb g]
  one_mem' g := smul_one (toGp g)
  add_mem' {a b} ha hb g := by rw [smul_add, ha g, hb g]
  zero_mem' g := smul_zero (toGp g)
  algebraMap_mem' c g := by
    rw [Algebra.algebraMap_eq_smul_one, smul_comm, smul_one]

lemma BmaxFixed.mem_iff {b : Bmax (p := p)} :
    b ∈ BmaxFixed (p := p) Γ ↔ ∀ g : Γ, toGp g • b = b := Iff.rfl

/-- Frobenius `φ` on `BmaxFixed Γ`, induced by `frobEnd` on `Bmax` (which commutes with `Gp p`). -/
def BmaxFixed.frob (Γ : Type*) [Group Γ] [OverGp Γ p] :
    BmaxFixed (p := p) Γ →ₐ[ℚ_[p]] BmaxFixed (p := p) Γ where
  toFun b := ⟨frobEnd b.1, fun g => by
    rw [smul_frobEnd, b.2 g]⟩
  map_one' := Subtype.ext (map_one frobEnd)
  map_mul' a b := Subtype.ext (map_mul frobEnd a.1 b.1)
  map_zero' := Subtype.ext (map_zero frobEnd)
  map_add' a b := Subtype.ext (map_add frobEnd a.1 b.1)
  commutes' c := Subtype.ext (by
    change frobEnd (algebraMap ℚ_[p] (Bmax (p := p)) c) = algebraMap ℚ_[p] (Bmax (p := p)) c
    rw [Algebra.algebraMap_eq_smul_one,
      show frobEnd (c • (1 : Bmax (p := p))) = ((Multiplicative.ofAdd 1, 1) : FrobGal (p := p)) •
        (c • (1 : Bmax (p := p))) from rfl,
      smul_comm, smul_one])

/-- `B_max^Γ` is a field, via chart-free Ax–Sen–Tate (`O5ChartFree.BmaxFixedCF.instField`). -/
noncomputable instance BmaxFixed.instField : Field (BmaxFixed (p := p) Γ) :=
  { (inferInstance : CommRing (BmaxFixed (p := p) Γ)) with
    exists_pair_ne := (O5ChartFree.BmaxFixedCF.instField (p := p) (Γ := Γ)).exists_pair_ne
    inv := (O5ChartFree.BmaxFixedCF.instField (p := p) (Γ := Γ)).inv
    inv_zero := (O5ChartFree.BmaxFixedCF.instField (p := p) (Γ := Γ)).inv_zero
    mul_inv_cancel := (O5ChartFree.BmaxFixedCF.instField (p := p) (Γ := Γ)).mul_inv_cancel
    nnqsmul := _
    nnqsmul_def := fun _ _ => rfl
    qsmul := _
    qsmul_def := fun _ _ => rfl }

section Rep

variable {R T : Type*} [CommRing R] [AddCommGroup T] [Module R T]
  [Algebra ℤ_[p] R] [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T]
  (ρ : Representation R Γ T)

/-- `D_cris(ρ) = (B_max ⊗_{ℤ_p} T)^Γ` as a `B_max^Γ`-submodule of `B_max ⊗_{ℤ_p} T`.
Its underlying carrier is `New.Period.fixedPeriods ρ Bmax ⊤`. -/
def Dcris : Submodule (BmaxFixed (p := p) Γ) (Bmax (p := p) ⊗[ℤ_[p]] T) where
  carrier := fixedPeriods ρ (Bmax (p := p)) ⊤
  add_mem' {x y} hx hy := by
    rw [mem_fixedPeriods_iff, Filter.eventually_top] at hx hy ⊢
    intro g
    rw [map_add, hx g, hy g]
  zero_mem' := by
    rw [mem_fixedPeriods_iff, Filter.eventually_top]
    intro g
    exact map_zero _
  smul_mem' c {x} hx := by
    rw [mem_fixedPeriods_iff, Filter.eventually_top] at hx ⊢
    intro g
    change tensorAction (Bmax (p := p)) (toGp g) (ρ g) (c.1 • x) = c.1 • x
    rw [tensorAction_smul, c.2 g, hx g]

lemma Dcris.mem_iff {x : Bmax (p := p) ⊗[ℤ_[p]] T} :
    x ∈ Dcris (p := p) ρ ↔ ∀ g : Γ, tensorAction (Bmax (p := p)) (toGp g) (ρ g) x = x := by
  change x ∈ fixedPeriods ρ (Bmax (p := p)) ⊤ ↔ _
  rw [mem_fixedPeriods_iff, Filter.eventually_top]

/-- The Frobenius `φ : D_cris(ρ) → D_cris(ρ)` induced by `frobEnd ⊗ id` on `B_max ⊗ T`,
semilinear over `BmaxFixed.frob Γ`. -/
def Dcris.frob : Dcris (p := p) ρ →ₛₗ[(BmaxFixed.frob (p := p) Γ).toRingHom] Dcris (p := p) ρ where
  toFun d :=
    ⟨tensorAction (Bmax (p := p)) ((Multiplicative.ofAdd 1, 1) : FrobGal (p := p)) 1 d.1, by
      rw [Dcris.mem_iff]
      intro g
      have hcomm : ((1, toGp g) : FrobGal (p := p)) * (Multiplicative.ofAdd 1, 1) =
          (Multiplicative.ofAdd 1, 1) * (1, toGp g) := by
        ext <;> simp
      have h1 : tensorAction (Bmax (p := p)) (toGp g) (ρ g)
          (tensorAction (Bmax (p := p)) ((Multiplicative.ofAdd 1, 1) : FrobGal (p := p)) 1 d.1) =
          tensorAction (Bmax (p := p))
            (((1, toGp g) : FrobGal (p := p)) * (Multiplicative.ofAdd 1, 1)) (ρ g * 1) d.1 :=
        tensorAction_tensorAction (B := Bmax (p := p)) ((1, toGp g) : FrobGal (p := p))
          ((Multiplicative.ofAdd 1, 1) : FrobGal (p := p)) (ρ g) 1 d.1
      rw [h1, hcomm, mul_one, ← one_mul (ρ g), ← tensorAction_tensorAction]
      have hd : tensorAction (Bmax (p := p)) ((1, toGp g) : FrobGal (p := p)) (ρ g) d.1 = d.1 :=
        (Dcris.mem_iff ρ).mp d.2 g
      rw [hd]⟩
  map_add' d₁ d₂ := Subtype.ext (map_add _ d₁.1 d₂.1)
  map_smul' c d := Subtype.ext (by
    change tensorAction (Bmax (p := p)) ((Multiplicative.ofAdd 1, 1) : FrobGal (p := p)) 1
        (c.1 • d.1) =
      frobEnd c.1 •
        tensorAction (Bmax (p := p)) ((Multiplicative.ofAdd 1, 1) : FrobGal (p := p)) 1 d.1
    exact tensorAction_smul ((Multiplicative.ofAdd 1, 1) : FrobGal (p := p)) 1 c.1 d.1)

/-- `D_cris(ρ)` Frobenius viewed as a `ℚ_[p]`-linear endomorphism. -/
def Dcris.frobQp : Dcris (p := p) ρ →ₗ[ℚ_[p]] Dcris (p := p) ρ where
  toFun := Dcris.frob (p := p) ρ
  map_add' := (Dcris.frob (p := p) ρ).map_add'
  map_smul' q d := by
    have hq : BmaxFixed.frob (p := p) Γ (algebraMap ℚ_[p] (BmaxFixed (p := p) Γ) q) =
        algebraMap ℚ_[p] (BmaxFixed (p := p) Γ) q :=
      (BmaxFixed.frob (p := p) Γ).commutes q
    have h1 : Dcris.frob (p := p) ρ (algebraMap ℚ_[p] (BmaxFixed (p := p) Γ) q • d) =
        (BmaxFixed.frob (p := p) Γ (algebraMap ℚ_[p] (BmaxFixed (p := p) Γ) q)) •
          Dcris.frob (p := p) ρ d :=
      (Dcris.frob (p := p) ρ).map_smul' (algebraMap ℚ_[p] (BmaxFixed (p := p) Γ) q) d
    rw [hq] at h1
    simpa only [algebraMap_smul, RingHom.id_apply] using h1

/-- The `r`-th Hodge filtration step `t^r • (B_dR^+ ⊗_{ℤ_p} T)` inside `B_dR ⊗_{ℤ_p} T`. -/
def BdRHodgeFil (r : ℤ) : Submodule (BdRPlus (p := p)) (BdR (p := p) ⊗[ℤ_[p]] T) :=
  Submodule.map
    (((tUnit (p := p) ^ r : (BdR (p := p))ˣ) : BdR (p := p)) •
      periodTensorMap (BdRPlus (p := p)) (BdR (p := p)) (LinearMap.id : T →ₗ[ℤ_[p]] T)) ⊤

lemma BdRHodgeFil_antitone {r₁ r₂ : ℤ} (h : r₁ ≤ r₂) :
    BdRHodgeFil (p := p) (T := T) r₂ ≤ BdRHodgeFil (p := p) (T := T) r₁ := by
  rintro _ ⟨x, -, rfl⟩
  set k : ℕ := (r₂ - r₁).toNat
  have hk : r₁ + (k : ℤ) = r₂ := by omega
  refine ⟨(tPeriod (p := p) ^ k) • x, trivial, ?_⟩
  change (((tUnit (p := p) ^ r₁ : (BdR (p := p))ˣ) : BdR (p := p)) •
      periodTensorMap (BdRPlus (p := p)) (BdR (p := p)) LinearMap.id
        ((tPeriod (p := p) ^ k) • x)) =
    (((tUnit (p := p) ^ r₂ : (BdR (p := p))ˣ) : BdR (p := p)) •
      periodTensorMap (BdRPlus (p := p)) (BdR (p := p)) LinearMap.id x)
  rw [map_smul, smul_comm, ← algebraMap_smul (BdR (p := p)) (tPeriod (p := p) ^ k),
    show algebraMap (BdRPlus (p := p)) (BdR (p := p)) (tPeriod (p := p) ^ k) =
      (((tUnit (p := p) ^ (k : ℤ) : (BdR (p := p))ˣ) : BdR (p := p))) by
      simp [tUnit, zpow_natCast],
    smul_smul, ← Units.val_mul, ← zpow_add, add_comm, hk]

/-- The Hodge filtration `Fil^r D_cris(ρ)` pulled back from `t^r • (B_dR^+ ⊗ T)` along
`D_cris(ρ) ↪ B_max ⊗ T → B_dR ⊗ T`. -/
def Dcris.hodgeFil (r : ℤ) : Submodule (BmaxFixed (p := p) Γ) (Dcris (p := p) ρ) where
  carrier := {d : Dcris (p := p) ρ |
    periodTensorMap (Bmax (p := p)) (BdR (p := p)) LinearMap.id d.1 ∈
      BdRHodgeFil (p := p) (T := T) r}
  add_mem' {d₁ d₂} h₁ h₂ := by
    show periodTensorMap (Bmax (p := p)) (BdR (p := p)) LinearMap.id (d₁.1 + d₂.1) ∈
      BdRHodgeFil (p := p) (T := T) r
    rw [map_add]
    exact Submodule.add_mem _ h₁ h₂
  zero_mem' := by
    show periodTensorMap (Bmax (p := p)) (BdR (p := p)) LinearMap.id 0 ∈
      BdRHodgeFil (p := p) (T := T) r
    rw [map_zero]
    exact Submodule.zero_mem _
  smul_mem' c {d} hd := by
    -- Every `c ∈ BmaxFixed Γ` lies in `B_dR^+` (by chart-free `O5ChartFree.BmaxFixedCF.mem_BdRPlus`),
    -- hence preserves `BdRHodgeFil r`.
    have hc_bdrPlus : ∃ a : BdRPlus (p := p),
        algebraMap (BdRPlus (p := p)) (BdR (p := p)) a =
          algebraMap (Bmax (p := p)) (BdR (p := p)) c.1 :=
      O5ChartFree.BmaxFixedCF.mem_BdRPlus (p := p) (Γ := Γ) c
    rcases hc_bdrPlus with ⟨a, ha⟩
    show periodTensorMap (Bmax (p := p)) (BdR (p := p)) LinearMap.id (c.1 • d.1) ∈
      BdRHodgeFil (p := p) (T := T) r
    rw [map_smul,
      show c.1 • periodTensorMap (Bmax (p := p)) (BdR (p := p)) LinearMap.id d.1 =
        a • periodTensorMap (Bmax (p := p)) (BdR (p := p)) LinearMap.id d.1 by
        rw [← algebraMap_smul (BdR (p := p)) c.1, ← algebraMap_smul (BdR (p := p)) a, ha]]
    exact Submodule.smul_mem _ a hd

lemma Dcris.hodgeFil_antitone : Antitone (Dcris.hodgeFil (p := p) ρ) :=
  fun _ _ h _ hd => BdRHodgeFil_antitone h hd

/-- Canonical `B_max`-linear comparison map `B_max ⊗_{B_max^Γ} D_cris(ρ) → B_max ⊗_{ℤ_p} T`
sending `b ⊗ d ↦ b • d.1`. -/
def Dcris.compMap :
    Bmax (p := p) ⊗[BmaxFixed (p := p) Γ] Dcris (p := p) ρ →ₗ[Bmax (p := p)]
      Bmax (p := p) ⊗[ℤ_[p]] T :=
  AlgebraTensorModule.lift
    { toFun := fun b => b • (Dcris (p := p) ρ).subtype
      map_add' := fun b₁ b₂ => by ext d; exact add_smul b₁ b₂ d.1
      map_smul' := fun c b => by
        ext d
        change (c * b) • d.1 = c • (b • d.1)
        exact mul_smul c b d.1 }

@[simp]
lemma Dcris.compMap_tmul (b : Bmax (p := p)) (d : Dcris (p := p) ρ) :
    Dcris.compMap (p := p) ρ (b ⊗ₜ[BmaxFixed (p := p) Γ] d) = b • d.1 := rfl

/-- The comparison map `B_max ⊗_{B_max^Γ} D_cris(ρ) → B_max ⊗_{ℤ_p} T` is `Γ`-equivariant
(with `Γ` acting on the left factor `B_max` on the LHS, and diagonally on the RHS). -/
lemma Dcris.compMap_galEquivariant (g : Γ)
    (x : Bmax (p := p) ⊗[BmaxFixed (p := p) Γ] Dcris (p := p) ρ) :
    tensorAction (Bmax (p := p)) (toGp g) (ρ g) (Dcris.compMap (p := p) ρ x) =
      Dcris.compMap (p := p) ρ
        (TensorProduct.map
          { toFun := fun b : Bmax (p := p) => toGp g • b
            map_add' := fun b₁ b₂ => smul_add (toGp g) b₁ b₂
            map_smul' := fun c b => by
              change toGp g • (c.1 * b) = c.1 * (toGp g • b)
              rw [smul_mul', c.2 g] }
          (LinearMap.id : Dcris (p := p) ρ →ₗ[BmaxFixed (p := p) Γ] Dcris (p := p) ρ) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul b d =>
    simp only [Dcris.compMap_tmul, TensorProduct.map_tmul, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.id_coe, id_eq]
    rw [tensorAction_smul, (Dcris.mem_iff ρ).mp d.2 g]
  | add x₁ x₂ hx₁ hx₂ => simp only [map_add, hx₁, hx₂]

/-- Helper: `Bmax` is a domain (injects into the field `BdR`). -/
private lemma bmax_isDomain : IsDomain (Bmax (p := p)) :=
  Function.Injective.isDomain (algebraMap (Bmax (p := p)) (BdR (p := p)))
    (fun _ _ h => (algebraMap.coe_inj (Bmax (p := p)) (BdR (p := p))).mp h)

/-- Helper: `Bmax ⊗[ℤ_[p]] T` is `Bmax`-torsion-free (`b • x = 0 → b = 0 ∨ x = 0`), since
`Bmax ⊗[ℤ_[p]] T ≃ Bmax ⊗[ℚ_[p]] (ℚ_[p] ⊗[ℤ_[p]] T)` is a free `Bmax`-module over the domain `Bmax`. -/
private lemma bmax_smul_eq_zero_iff {b : Bmax (p := p)} {x : Bmax (p := p) ⊗[ℤ_[p]] T}
    (hbx : b • x = 0) : b = 0 ∨ x = 0 := by
  have : IsDomain (Bmax (p := p)) := bmax_isDomain (p := p)
  by_cases hb : b = 0
  · exact Or.inl hb
  · right
    let eCancel := AlgebraTensorModule.cancelBaseChange ℤ_[p] ℚ_[p] (Bmax (p := p)) (Bmax (p := p)) T
    let bQ := Module.Basis.ofVectorSpace ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] T)
    let bB := (bQ.baseChange (Bmax (p := p))).map eCancel
    apply bB.repr.injective
    ext i
    have hi : b * bB.repr x i = 0 := by
      have h1 := congrArg (fun z => bB.repr z i) hbx
      simpa [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] using h1
    exact (mul_eq_zero.mp hi).resolve_left hb

/-- Helper: `Γ` acts on a `Bmax`-linear combination of `Γ`-fixed elements through the coefficients. -/
private lemma tensorAction_linearCombination_fixed {ι : Type*}
    {v : ι → Bmax (p := p) ⊗[ℤ_[p]] T}
    (hv : ∀ i : ι, v i ∈ fixedPeriods ρ (Bmax (p := p)) ⊤)
    (c : ι →₀ Bmax (p := p)) (g : Γ) :
    tensorAction (Bmax (p := p)) (toGp g) (ρ g) (Finsupp.linearCombination (Bmax (p := p)) v c) =
      Finsupp.linearCombination (Bmax (p := p)) v (toGp g • c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c₁ c₂ h₁ h₂ => simp [map_add, smul_add, h₁, h₂]
  | single i b =>
    have hvi : tensorAction (Bmax (p := p)) (toGp g) (ρ g) (v i) = v i :=
      Filter.eventually_top.mp (hv i) g
    simp [Finsupp.linearCombination_single, tensorAction_smul, hvi]

/-- **Chart-Free Basis Theorem from `New.Period.IsCrystalline`**:
Over any unramified base (`O5ChartFree.IsUnramifiedBaseCF Γ`), from `New.Period.IsCrystalline ρ`,
`D_cris(ρ)` admits a `B_max^Γ`-basis which is also a `B_max`-basis of `B_max ⊗_{ℤ_p} T`. -/
theorem Dcris.exists_basis_of_isCrystalline (h : IsCrystalline ρ)
    (hunram : O5ChartFree.IsUnramifiedBaseCF (p := p) Γ) :
    ∃ (s : Set (fixedPeriods ρ (Bmax (p := p)) ⊤))
      (v : Module.Basis s (Bmax (p := p)) (Bmax (p := p) ⊗[ℤ_[p]] T))
      (w : Module.Basis s (BmaxFixed (p := p) Γ) (Dcris (p := p) ρ)),
      ∀ i : s, (w i : Bmax (p := p) ⊗[ℤ_[p]] T) = v i := by
  classical
  have : IsDomain (Bmax (p := p)) := bmax_isDomain (p := p)
  let w₀ := Module.Basis.ofVectorSpace (BmaxFixed (p := p) Γ) (Dcris (p := p) ρ)
  let ι := Module.Basis.ofVectorSpaceIndex (BmaxFixed (p := p) Γ) (Dcris (p := p) ρ)
  let v₀ : ι → Bmax (p := p) ⊗[ℤ_[p]] T := fun i => (w₀ i).1
  have hv₀_fix : ∀ i : ι, v₀ i ∈ fixedPeriods ρ (Bmax (p := p)) ⊤ := fun i => (w₀ i).2
  -- Prove `v₀` is `Bmax`-linearly independent via minimal-support descent + Ax–Sen–Tate.
  have hv₀_indep : LinearIndependent (Bmax (p := p)) v₀ := by
    rw [linearIndependent_iff']
    by_contra hnot
    push Not at hnot
    have hex_n : ∃ n : ℕ, ∃ c : ι →₀ Bmax (p := p),
        c ≠ 0 ∧ c.support.card = n ∧ Finsupp.linearCombination (Bmax (p := p)) v₀ c = 0 := by
      rcases hnot with ⟨t, g, hsum, i, hi, hgi⟩
      let c : ι →₀ Bmax (p := p) := Finsupp.onFinset t (fun j => if j ∈ t then g j else 0)
        (fun j hj => by by_contra hnt; simp [hnt] at hj)
      refine ⟨c.support.card, c, ?_, rfl, ?_⟩
      · intro hc0
        have : c i = 0 := by rw [hc0]; rfl
        simp [c, hi] at this
        exact hgi this
      · rw [Finsupp.linearCombination_apply,
          Finsupp.sum_of_support_subset c Finsupp.support_onFinset_subset
            (fun i a => a • v₀ i) (fun _ _ => zero_smul _ _)]
        refine (Finset.sum_congr rfl fun j hj => ?_).trans hsum
        simp [c, hj]
    let n := Nat.find hex_n
    obtain ⟨c, hc_ne, hc_card, hc_sum⟩ := Nat.find_spec hex_n
    obtain ⟨i₀, hi₀⟩ : c.support.Nonempty := Finsupp.support_nonempty_iff.mpr hc_ne
    have hci₀_ne : c i₀ ≠ 0 := Finsupp.mem_support_iff.mp hi₀
    -- For every `g : Γ`, `(toGp g • c i₀) • c - (c i₀) • (toGp g • c) = 0` by minimality.
    have hratio : ∀ (g : Γ) (i : ι), (toGp g • c i₀) * c i = c i₀ * (toGp g • c i) := by
      intro g i
      let d : ι →₀ Bmax (p := p) := (toGp g • c i₀) • c - (c i₀) • (toGp g • c)
      have hd_sum : Finsupp.linearCombination (Bmax (p := p)) v₀ d = 0 := by
        have hgc : Finsupp.linearCombination (Bmax (p := p)) v₀ (toGp g • c) = 0 := by
          rw [← tensorAction_linearCombination_fixed (p := p) ρ hv₀_fix c g, hc_sum, map_zero]
        simp [d, map_sub, map_smul, hc_sum, hgc]
      have hdi₀ : d i₀ = 0 := by
        simp [d, Finsupp.coe_sub, Finsupp.coe_smul, smul_eq_mul, mul_comm]
      have hd_sub : d.support ⊆ c.support.erase i₀ := by
        intro j hj
        rw [Finset.mem_erase]
        refine ⟨fun hji => by subst hji; exact Finsupp.mem_support_iff.mp hj hdi₀, ?_⟩
        by_contra hjc
        have hcj0 : c j = 0 := Finsupp.notMem_support_iff.mp hjc
        have hdj0 : d j = 0 := by
          simp [d, Finsupp.coe_sub, Finsupp.coe_smul, hcj0]
        exact Finsupp.mem_support_iff.mp hj hdj0
      have hd_lt : d.support.card < n := by
        change d.support.card < Nat.find hex_n
        rw [← hc_card]
        exact (Finset.card_le_card hd_sub).trans_lt (Finset.card_erase_lt_of_mem hi₀)
      have hd0 : d = 0 := by
        by_contra hd_ne
        exact Nat.find_min hex_n hd_lt ⟨d, hd_ne, rfl, hd_sum⟩
      have hdi : d i = 0 := by rw [hd0]; rfl
      simp only [d, Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, sub_eq_zero] at hdi
      exact hdi
    -- For each `i`, `c i / c i₀ ∈ BdR^Γ = localFieldOf Γ = BmaxFixed Γ`.
    have hci₀_bdr_ne : algebraMap (Bmax (p := p)) (BdR (p := p)) (c i₀) ≠ 0 := by
      intro h0
      exact hci₀_ne ((algebraMap.coe_inj (Bmax (p := p)) (BdR (p := p))).mp (h0.trans (map_zero _).symm))
    have hquot : ∀ i : ι, ∃ q : BmaxFixed (p := p) Γ, c i = c i₀ * q.1 := by
      intro i
      let r : BdR (p := p) :=
        algebraMap (Bmax (p := p)) (BdR (p := p)) (c i) /
          algebraMap (Bmax (p := p)) (BdR (p := p)) (c i₀)
      have hr_fix : ∀ g : Γ,
          toGp g • r - r ∈ (⊥ : Submodule (BdRPlus (p := p)) (BdR (p := p))) := by
        intro g
        rw [Submodule.mem_bot, sub_eq_zero]
        have hg_ne : algebraMap (Bmax (p := p)) (BdR (p := p)) (toGp g • c i₀) ≠ 0 := by
          intro h0
          have h1 : toGp g • c i₀ = 0 :=
            (algebraMap.coe_inj (Bmax (p := p)) (BdR (p := p))).mp (h0.trans (map_zero _).symm)
          have h2 := congrArg ((toGp g)⁻¹ • ·) h1
          simp only [inv_smul_smul, smul_zero] at h2
          exact hci₀_ne h2
        have hsmul_r : toGp g • r =
            algebraMap (Bmax (p := p)) (BdR (p := p)) (toGp g • c i) /
              algebraMap (Bmax (p := p)) (BdR (p := p)) (toGp g • c i₀) := by
          change MulSemiringAction.toRingHom (Gp p) (BdR (p := p)) (toGp g) r = _
          simp only [r, map_div₀]
          change (toGp g • algebraMap (Bmax (p := p)) (BdR (p := p)) (c i)) /
              (toGp g • algebraMap (Bmax (p := p)) (BdR (p := p)) (c i₀)) = _
          rw [smul_algebraMap_eq_algebraMap_smul, smul_algebraMap_eq_algebraMap_smul]
        rw [hsmul_r, div_eq_div_iff hg_ne hci₀_bdr_ne]
        have hrat := congrArg (algebraMap (Bmax (p := p)) (BdR (p := p))) (hratio g i)
        simpa [map_mul, mul_comm] using hrat.symm
      obtain ⟨a, ha⟩ := BdR.exists_sub_mem_of_smul_sub_mem (p := p) Γ ⊥ hr_fix
      rw [Submodule.mem_bot, sub_eq_zero] at ha
      change r = algebraMap (PadicAlgCl p) (BdR (p := p)) a.1 at ha
      obtain ⟨q, hq⟩ := hunram a.1 a.2
      refine ⟨q, ?_⟩
      apply (algebraMap.coe_inj (Bmax (p := p)) (BdR (p := p))).mp
      change algebraMap (Bmax (p := p)) (BdR (p := p)) (c i) =
        algebraMap (Bmax (p := p)) (BdR (p := p)) (c i₀ * q.1)
      rw [map_mul, hq, ← ha]
      exact (mul_div_cancel₀ _ hci₀_bdr_ne).symm
    choose qfun hqfun using hquot
    -- Build `q : ι →₀ BmaxFixed Γ` with `c i = c i₀ * (q i).1`.
    let q : ι →₀ BmaxFixed (p := p) Γ :=
      Finsupp.onFinset c.support (fun i => if i ∈ c.support then qfun i else 0)
        (fun i hi => by by_contra hnt; simp [hnt] at hi)
    have hq_spec : ∀ i : ι, c i = c i₀ * (q i).1 := by
      intro i
      by_cases hi : i ∈ c.support
      · simp only [q, Finsupp.onFinset_apply, hi, ↓reduceIte]
        exact hqfun i
      · simp only [q, Finsupp.onFinset_apply, hi, ↓reduceIte, ZeroMemClass.coe_zero, mul_zero]
        exact Finsupp.notMem_support_iff.mp hi
    have hlc_eq : c i₀ • (Finsupp.linearCombination (BmaxFixed (p := p) Γ) w₀ q).1 =
        Finsupp.linearCombination (Bmax (p := p)) v₀ c := by
      rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
        Finsupp.sum_of_support_subset q Finsupp.support_onFinset_subset
          (fun i a => a • w₀ i) (fun _ _ => zero_smul _ _),
        Finsupp.sum, AddSubmonoidClass.coe_finsetSum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      change c i₀ • ((q j).1 • v₀ j) = c j • v₀ j
      rw [smul_smul, ← hq_spec j]
    rw [hc_sum] at hlc_eq
    have hzero : Finsupp.linearCombination (BmaxFixed (p := p) Γ) w₀ q = 0 :=
      Subtype.ext ((bmax_smul_eq_zero_iff (p := p) hlc_eq).resolve_left hci₀_ne)
    have hq0 : q = 0 := w₀.linearIndependent (hzero.trans (map_zero _).symm)
    have hqi₀_zero : (q i₀).1 = 0 := congrArg (fun f : ι →₀ BmaxFixed (p := p) Γ => (f i₀).1) hq0
    have hci₀_zero : c i₀ = 0 := by rw [hq_spec i₀, hqi₀_zero, mul_zero]
    exact hci₀_ne hci₀_zero
  -- `v₀` spans `Bmax ⊗[ℤ_[p]] T` since every element of `fixedPeriods ρ Bmax ⊤` lies in `Dcris ρ`.
  have hv₀_span : ⊤ ≤ Submodule.span (Bmax (p := p)) (Set.range v₀) := by
    rw [← h, Submodule.span_le]
    intro x hx
    have hx_mem : (⟨x, hx⟩ : Dcris (p := p) ρ) ∈ Submodule.span (BmaxFixed (p := p) Γ) (Set.range w₀) :=
      w₀.span_eq.symm ▸ Submodule.mem_top
    rw [← Finsupp.range_linearCombination] at hx_mem
    rcases hx_mem with ⟨a, ha⟩
    rw [SetLike.mem_coe, ← Finsupp.range_linearCombination]
    refine ⟨a.mapRange (fun b => b.1) rfl, ?_⟩
    have hval := congrArg Subtype.val ha
    rw [Finsupp.linearCombination_apply, Finsupp.sum, AddSubmonoidClass.coe_finsetSum] at hval
    rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp), Finsupp.sum]
    exact hval
  -- Reindex from `ι` to `s = Set.range (fun i => ⟨v₀ i, hv₀_fix i⟩)`.
  let emb : ι → fixedPeriods ρ (Bmax (p := p)) ⊤ := fun i => ⟨v₀ i, hv₀_fix i⟩
  have hemb_inj : Function.Injective emb := fun i j hij =>
    w₀.injective (Subtype.ext (congrArg Subtype.val hij))
  let s : Set (fixedPeriods ρ (Bmax (p := p)) ⊤) := Set.range emb
  let eIdx : ι ≃ s := Equiv.ofInjective emb hemb_inj
  let v : Module.Basis s (Bmax (p := p)) (Bmax (p := p) ⊗[ℤ_[p]] T) :=
    (Module.Basis.mk hv₀_indep hv₀_span).reindex eIdx
  let w : Module.Basis s (BmaxFixed (p := p) Γ) (Dcris (p := p) ρ) :=
    w₀.reindex eIdx
  refine ⟨s, v, w, fun i => ?_⟩
  simp [v, w, Module.Basis.reindex_apply, v₀]

/-- **Crystalline Comparison Isomorphism from `New.Period.IsCrystalline`**:
For any crystalline representation `ρ` (`New.Period.IsCrystalline ρ`) over an unramified base
(`O5ChartFree.IsUnramifiedBaseCF Γ`), the canonical `B_max`-linear comparison map
`B_max ⊗_{B_max^Γ} D_cris(ρ) → B_max ⊗_{ℤ_p} T` is an isomorphism. -/
noncomputable def Dcris.compEquiv_of_isCrystalline (h : IsCrystalline ρ)
    (hunram : O5ChartFree.IsUnramifiedBaseCF (p := p) Γ) :
    (Bmax (p := p) ⊗[BmaxFixed (p := p) Γ] Dcris (p := p) ρ) ≃ₗ[Bmax (p := p)]
      (Bmax (p := p) ⊗[ℤ_[p]] T) := by
  let hex := Dcris.exists_basis_of_isCrystalline (p := p) ρ h hunram
  let s := hex.choose
  let v := hex.choose_spec.choose
  let w := hex.choose_spec.choose_spec.choose
  have hwv : ∀ i : s, (w i : Bmax (p := p) ⊗[ℤ_[p]] T) = v i :=
    hex.choose_spec.choose_spec.choose_spec
  refine LinearEquiv.ofBijective (Dcris.compMap (p := p) ρ) ?_
  have hbase : ∀ i : s, Dcris.compMap (p := p) ρ ((w.baseChange (Bmax (p := p))) i) = v i := by
    intro i
    rw [Module.Basis.baseChange_apply, Dcris.compMap_tmul, one_smul, hwv i]
  have heq : Dcris.compMap (p := p) ρ = ((w.baseChange (Bmax (p := p))).equiv v (Equiv.refl s)).toLinearMap := by
    apply (w.baseChange (Bmax (p := p))).ext
    intro i
    rw [hbase i]
    change v i = ((w.baseChange (Bmax (p := p))).equiv v (Equiv.refl s)) ((w.baseChange (Bmax (p := p))) i)
    rw [Module.Basis.equiv_apply]
    rfl
  rw [heq]
  exact ((w.baseChange (Bmax (p := p))).equiv v (Equiv.refl s)).bijective

end Rep

end DcrisModule

/-! ### Section 2: `B_max → B_cris = A_cris[1/t]` Frobenius Descent (`galois_local_derivation.tex:104-108`) -/

section BmaxToBcris

variable {p : ℕ} [hp : ThePrime p]

private instance : IsAdicComplete (Ideal.span {(p : Acris (p := p))}) (Acris (p := p)) :=
  (AcrisObj (p := p)).property.complete

private def Amax.frobToAcrisHom : Amax (p := p) →+* Acris (p := p) :=
  (Amax.exists_lift
    (R := Acris (p := p))
    ((Acris.frob (p := p)).comp (Acris.ofAinf (p := p))).toRingHom
    ((Acris.associated_p_frob_ofAinf_xi (p := p)).choose : Acris (p := p))
    (Acris.associated_p_frob_ofAinf_xi (p := p)).choose_spec.symm).choose

private lemma Amax.frobToAcrisHom_ainf (a : Ainf (p := p)) :
    Amax.frobToAcrisHom (algebraMap (Ainf (p := p)) (Amax (p := p)) a) =
      Acris.frob (Acris.ofAinf a) :=
  (Amax.exists_lift
    (R := Acris (p := p))
    ((Acris.frob (p := p)).comp (Acris.ofAinf (p := p))).toRingHom
    ((Acris.associated_p_frob_ofAinf_xi (p := p)).choose : Acris (p := p))
    (Acris.associated_p_frob_ofAinf_xi (p := p)).choose_spec.symm).choose_spec.1 a

/-- The Frobenius descent map `A_max →ₐ[ℤ_[p]] A_cris` sending `a ∈ A_inf` to `φ(ofAinf a)` and
`ξ / p` to `φ(ξ) / p ∈ A_cris` (via `Amax.exists_lift` and `Acris.associated_p_frob_ofAinf_xi`). -/
def Amax.frobToAcris : Amax (p := p) →ₐ[ℤ_[p]] Acris (p := p) :=
  { Amax.frobToAcrisHom (p := p) with
    commutes' := fun c => by
      change Amax.frobToAcrisHom (algebraMap ℤ_[p] (Amax (p := p)) c) =
        algebraMap ℤ_[p] (Acris (p := p)) c
      rw [IsScalarTower.algebraMap_apply ℤ_[p] (Ainf (p := p)) (Amax (p := p)),
        Amax.frobToAcrisHom_ainf]
      change Acris.frob (Acris.ofAinf (algebraMap ℤ_[p] (Ainf (p := p)) c)) =
        algebraMap ℤ_[p] (Acris (p := p)) c
      rw [AlgHom.commutes, AlgHom.commutes] }

lemma Amax.frobToAcris_algebraMap_ainf (a : Ainf (p := p)) :
    Amax.frobToAcris (algebraMap (Ainf (p := p)) (Amax (p := p)) a) =
      Acris.frob (Acris.ofAinf a) :=
  Amax.frobToAcrisHom_ainf a

private lemma Amax.ringHom_ext_of_ainf {S : Type*} [CommRing S]
    [IsHausdorff (Ideal.span {(p : S)}) S]
    (hreg : IsSMulRegular S (p : S))
    {F G : Amax (p := p) →+* S}
    (h : ∀ a : Ainf (p := p), F (algebraMap Ainf Amax a) = G (algebraMap Ainf Amax a)) :
    F = G := by
  ext y
  refine sub_eq_zero.mp (IsHausdorff.haus' (I := Ideal.span {(p : S)}) (F y - G y) fun n => ?_)
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  have hpow : ∀ k : ℕ, IsSMulRegular S ((p : S) ^ k) := by
    intro k
    induction k with
    | zero => intro x₁ x₂ hx; simpa [smul_eq_mul] using hx
    | succ k ih =>
      intro x₁ x₂ hx
      apply ih
      apply hreg
      have hx' : (p : S) ^ (k + 1) * x₁ = (p : S) ^ (k + 1) * x₂ := hx
      simpa [smul_eq_mul, _root_.pow_succ', mul_assoc] using hx'
  obtain ⟨d, a, w, ha⟩ := Amax.exists_algebraMap_eq_p_pow_mul_sub y n
  have hsub_eq : F (y - (p : Amax (p := p)) ^ n * w) = G (y - (p : Amax (p := p)) ^ n * w) := by
    apply hpow d
    have h1 := congrArg F ha
    have h2 := congrArg G ha
    simp only [map_mul, map_pow, map_natCast] at h1 h2
    change (p : S) ^ d * F (y - (p : Amax (p := p)) ^ n * w) =
      (p : S) ^ d * G (y - (p : Amax (p := p)) ^ n * w)
    rw [← h1, ← h2]
    exact h a
  refine ⟨F w - G w, ?_⟩
  simp only [map_sub, map_mul, map_pow, map_natCast] at hsub_eq
  linear_combination hsub_eq

/-- `Acris.toAmax ∘ Amax.frobToAcris = frobEnd` on `A_max`. -/
lemma Acris.toAmax_frobToAcris (x : Amax (p := p)) :
    Acris.toAmax (Amax.frobToAcris x) = frobEnd x := by
  have hreg : IsSMulRegular (Amax (p := p)) (p : Amax (p := p)) := fun x₁ x₂ h =>
    sub_eq_zero.mp ((mem_nonZeroDivisors_iff_left.mp (Amax.p_mem_nonZeroDivisors (p := p))) _
      (by simpa [smul_eq_mul, mul_sub, sub_eq_zero] using h))
  have heq : (Acris.toAmax (p := p)).toRingHom.comp (Amax.frobToAcris (p := p)).toRingHom =
      (frobEnd : Amax (p := p) →+* Amax (p := p)) := by
    refine Amax.ringHom_ext_of_ainf hreg fun a => ?_
    change Acris.toAmax (Amax.frobToAcris (algebraMap Ainf Amax a)) =
      frobEnd (algebraMap Ainf Amax a)
    rw [Amax.frobToAcris_algebraMap_ainf, Acris.toAmax_frob, Acris.toAmax_ofAinf]
  exact DFunLike.congr_fun heq x

/-- `Amax.frobToAcris ∘ Acris.toAmax = Acris.frob` on `A_cris`. -/
lemma Amax.frobToAcris_toAmax (y : Acris (p := p)) :
    Amax.frobToAcris (Acris.toAmax y) = Acris.frob y := by
  let h : Ainf (p := p) →ₐ[ℤ_[p]] (AcrisObj (p := p)).obj :=
    (Acris.frob (p := p)).comp (Acris.ofAinf (p := p))
  have hJ : ∀ x ∈ ({xi (p := p)} : Set (Ainf (p := p))), h x ∈ pdIdeal (AcrisObj (p := p)).obj := by
    rintro _ rfl
    change Acris.frob (Acris.ofAinf (xi (p := p))) ∈ pdIdeal (Acris (p := p))
    rw [Acris.frob, Acris.act_ofAinf]
    exact Acris.ofAinf_smul_xi_mem_pdIdeal (Multiplicative.ofAdd 1, 1)
  have huniq :
      (⟨CommAlgCat.ofHom ((Amax.frobToAcris (p := p)).comp (Acris.toAmax (p := p)))⟩ :
        AcrisObj (p := p) ⟶ AcrisObj (p := p)) =
      ⟨CommAlgCat.ofHom (Acris.frob (p := p))⟩ := by
    refine (Envelope.existsUnique_lift ℤ_[p] ({xi (p := p)} : Set (Ainf (p := p))) h hJ).unique ?_ ?_
    · exact AlgHom.ext fun a => by
        change Amax.frobToAcris (Acris.toAmax (Acris.ofAinf a)) = Acris.frob (Acris.ofAinf a)
        rw [Acris.toAmax_ofAinf, Amax.frobToAcris_algebraMap_ainf]
    · exact AlgHom.ext fun _ => rfl
  exact AlgHom.congr_fun (congrArg (fun f => f.hom.hom) huniq) y

/-- `Amax.frobToAcris` is `Gp p`-equivariant. -/
lemma Amax.frobToAcris_galAct (g : Gp p) (x : Amax (p := p)) :
    Amax.frobToAcris (g • x) = Acris.galAct g (Amax.frobToAcris x) := by
  have heq : (Amax.frobToAcris (p := p)).toRingHom.comp
        (MulSemiringAction.toRingHom (Gp p) (Amax (p := p)) g) =
      (Acris.galAct (p := p) g).toRingHom.comp (Amax.frobToAcris (p := p)).toRingHom := by
    refine Amax.ringHom_ext_of_ainf (Acris.p_regular (p := p)) fun a => ?_
    change Amax.frobToAcris (g • algebraMap Ainf Amax a) =
      Acris.galAct g (Amax.frobToAcris (algebraMap Ainf Amax a))
    rw [smul_algebraMap_eq_algebraMap_smul, Amax.frobToAcris_algebraMap_ainf,
      Amax.frobToAcris_algebraMap_ainf, Acris.frob, Acris.galAct, Acris.act_ofAinf,
      Acris.act_ofAinf, Acris.act_ofAinf]
    change Acris.ofAinf (((Multiplicative.ofAdd 1, 1) : FrobGal (p := p)) •
        ((1, g) : FrobGal (p := p)) • a) =
      Acris.ofAinf (((1, g) : FrobGal (p := p)) •
        ((Multiplicative.ofAdd 1, 1) : FrobGal (p := p)) • a)
    rw [← mul_smul, ← mul_smul]
    have hcomm : ((Multiplicative.ofAdd 1, 1) : FrobGal (p := p)) * (1, g) =
        (1, g) * (Multiplicative.ofAdd 1, 1) := by ext <;> simp
    rw [hcomm]
  exact DFunLike.congr_fun heq x

/-- Fontaine's crystalline period ring `B_cris = A_cris[1/t]` (inverting `Acris.tPeriod`, which
simultaneously inverts `p` and `μ` since `tPeriod` is associated to `μ * p`). -/
def Bcris : Type := Localization.Away (Acris.tPeriod (p := p))
  deriving CommRing, Algebra (Acris (p := p)), Algebra ℤ_[p], IsScalarTower ℤ_[p] (Acris (p := p))

instance : IsLocalization.Away (Acris.tPeriod (p := p)) (Bcris (p := p)) :=
  Localization.isLocalization

lemma Bcris.isUnit_p : IsUnit (p : Bcris (p := p)) := by
  obtain ⟨u, hu⟩ := Acris.associated_mu_mul_p_tPeriod (p := p)
  have ht : IsUnit (algebraMap (Acris (p := p)) (Bcris (p := p)) (Acris.tPeriod (p := p))) :=
    IsLocalization.Away.algebraMap_isUnit (Acris.tPeriod (p := p))
  rw [← hu, map_mul, map_mul, map_natCast] at ht
  exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left ht)

lemma Bcris.isUnit_ofAinf_mu :
    IsUnit (algebraMap (Acris (p := p)) (Bcris (p := p)) (Acris.ofAinf (mu (p := p)))) := by
  obtain ⟨u, hu⟩ := Acris.associated_mu_mul_p_tPeriod (p := p)
  have ht : IsUnit (algebraMap (Acris (p := p)) (Bcris (p := p)) (Acris.tPeriod (p := p))) :=
    IsLocalization.Away.algebraMap_isUnit (Acris.tPeriod (p := p))
  rw [← hu, map_mul, map_mul] at ht
  exact isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left ht)

private lemma Bcris.galActHom_isUnit (g : Gp p) :
    IsUnit (((IsScalarTower.toAlgHom ℤ_[p] (Acris (p := p)) (Bcris (p := p))).comp
      (Acris.galAct g)).toRingHom (Acris.tPeriod (p := p))) := by
  change IsUnit (algebraMap (Acris (p := p)) (Bcris (p := p))
    (Acris.galAct g (Acris.tPeriod (p := p))))
  rw [Acris.galAct_tPeriod, Algebra.smul_def, map_mul,
    ← IsScalarTower.algebraMap_apply ℤ_[p] (Acris (p := p)) (Bcris (p := p))]
  exact ((cyclotomicGp g).isUnit.map (algebraMap ℤ_[p] (Bcris (p := p)))).mul
    (IsLocalization.Away.algebraMap_isUnit (Acris.tPeriod (p := p)))

/-- `Gp p` acts on `B_cris = A_cris[1/t]` by `ℤ_[p]`-algebra automorphisms, extending
`Acris.galAct` via `g • t = χ(g) • t`. -/
def Bcris.galActHom (g : Gp p) : Bcris (p := p) →ₐ[ℤ_[p]] Bcris (p := p) :=
  { IsLocalization.Away.lift (Acris.tPeriod (p := p)) (Bcris.galActHom_isUnit g) with
    commutes' := fun c => by
      change IsLocalization.Away.lift (Acris.tPeriod (p := p)) (Bcris.galActHom_isUnit g)
        (algebraMap ℤ_[p] (Bcris (p := p)) c) = algebraMap ℤ_[p] (Bcris (p := p)) c
      rw [IsScalarTower.algebraMap_apply ℤ_[p] (Acris (p := p)) (Bcris (p := p)),
        IsLocalization.Away.lift_eq]
      exact ((IsScalarTower.toAlgHom ℤ_[p] (Acris (p := p)) (Bcris (p := p))).comp
        (Acris.galAct g)).commutes c }

lemma Bcris.galActHom_algebraMap (g : Gp p) (x : Acris (p := p)) :
    Bcris.galActHom g (algebraMap (Acris (p := p)) (Bcris (p := p)) x) =
      algebraMap (Acris (p := p)) (Bcris (p := p)) (Acris.galAct g x) :=
  IsLocalization.Away.lift_eq (Acris.tPeriod (p := p)) (Bcris.galActHom_isUnit g) x

private lemma Bcris.ringHom_ext {S : Type*} [CommRing S] {F G : Bcris (p := p) →+* S}
    (h : ∀ a : Acris (p := p), F (algebraMap (Acris (p := p)) (Bcris (p := p)) a) =
      G (algebraMap (Acris (p := p)) (Bcris (p := p)) a)) : F = G :=
  IsLocalization.ringHom_ext (Submonoid.powers (Acris.tPeriod (p := p))) (RingHom.ext h)

instance Bcris.instMulSemiringAction : MulSemiringAction (Gp p) (Bcris (p := p)) where
  smul g x := Bcris.galActHom g x
  one_smul x := by
    have heq : (Bcris.galActHom (p := p) 1).toRingHom = RingHom.id (Bcris (p := p)) := by
      refine Bcris.ringHom_ext fun a => ?_
      change Bcris.galActHom 1 (algebraMap (Acris (p := p)) (Bcris (p := p)) a) =
        algebraMap (Acris (p := p)) (Bcris (p := p)) a
      rw [Bcris.galActHom_algebraMap]
      have h1 : Acris.galAct (p := p) 1 a = a := by
        simp only [Acris.galAct]
        rw [show ((1, 1) : FrobGal (p := p)) = 1 from rfl, Acris.act_one]
        rfl
      rw [h1]
    exact DFunLike.congr_fun heq x
  mul_smul g₁ g₂ x := by
    have heq : (Bcris.galActHom (p := p) (g₁ * g₂)).toRingHom =
        ((Bcris.galActHom (p := p) g₁).comp (Bcris.galActHom (p := p) g₂)).toRingHom := by
      refine Bcris.ringHom_ext fun a => ?_
      change Bcris.galActHom (g₁ * g₂) (algebraMap (Acris (p := p)) (Bcris (p := p)) a) =
        Bcris.galActHom g₁ (Bcris.galActHom g₂ (algebraMap (Acris (p := p)) (Bcris (p := p)) a))
      rw [Bcris.galActHom_algebraMap, Bcris.galActHom_algebraMap, Bcris.galActHom_algebraMap]
      have hmul : Acris.galAct (p := p) (g₁ * g₂) a =
          Acris.galAct g₁ (Acris.galAct g₂ a) := by
        simp only [Acris.galAct]
        rw [show ((1, g₁ * g₂) : FrobGal (p := p)) = (1, g₁) * (1, g₂) by ext <;> simp,
          Acris.act_mul]
        rfl
      rw [hmul]
    exact DFunLike.congr_fun heq x
  smul_zero g := map_zero (Bcris.galActHom g)
  smul_add g x y := map_add (Bcris.galActHom g) x y
  smul_one g := map_one (Bcris.galActHom g)
  smul_mul g x y := map_mul (Bcris.galActHom g) x y

instance Bcris.instSMulCommClass : SMulCommClass (Gp p) ℤ_[p] (Bcris (p := p)) where
  smul_comm g c x := by
    change Bcris.galActHom g (c • x) = c • Bcris.galActHom g x
    exact map_smul (Bcris.galActHom g) c x

private lemma Bcris.toBmax_isUnit :
    IsUnit (((IsScalarTower.toAlgHom ℤ_[p] (BPlus (p := p)) (Bmax (p := p))).comp
      (Acris.toBPlus (p := p))).toRingHom (Acris.tPeriod (p := p))) := by
  let f : Acris (p := p) →ₐ[ℤ_[p]] Bmax (p := p) :=
    (IsScalarTower.toAlgHom ℤ_[p] (BPlus (p := p)) (Bmax (p := p))).comp (Acris.toBPlus (p := p))
  change IsUnit (f (Acris.tPeriod (p := p)))
  obtain ⟨u, hu⟩ := Acris.associated_mu_mul_p_tPeriod (p := p)
  rw [← hu, map_mul, map_mul]
  have hmu : IsUnit (f (Acris.ofAinf (mu (p := p)))) := by
    change IsUnit (algebraMap (BPlus (p := p)) (Bmax (p := p))
      (Acris.toBPlus (Acris.ofAinf (mu (p := p)))))
    rw [Acris.toBPlus_ofAinf]
    exact IsLocalization.Away.algebraMap_isUnit (algebraMap Ainf BPlus (mu (p := p)))
  have hp_u : IsUnit (f (p : Acris (p := p))) := by
    rw [map_natCast]
    simpa using (BPlus.isUnit_p (p := p)).map (algebraMap BPlus (Bmax (p := p)))
  exact (hmu.mul hp_u).mul (u.isUnit.map f)

/-- Canonical `ℤ_[p]`-algebra map `B_cris →ₐ[ℤ_[p]] B_max` lifting `Acris.toAmax`. -/
def Bcris.toBmax : Bcris (p := p) →ₐ[ℤ_[p]] Bmax (p := p) :=
  { IsLocalization.Away.lift (Acris.tPeriod (p := p)) (Bcris.toBmax_isUnit (p := p)) with
    commutes' := fun c => by
      change IsLocalization.Away.lift (Acris.tPeriod (p := p)) (Bcris.toBmax_isUnit (p := p))
        (algebraMap ℤ_[p] (Bcris (p := p)) c) = algebraMap ℤ_[p] (Bmax (p := p)) c
      rw [IsScalarTower.algebraMap_apply ℤ_[p] (Acris (p := p)) (Bcris (p := p)),
        IsLocalization.Away.lift_eq]
      exact ((IsScalarTower.toAlgHom ℤ_[p] (BPlus (p := p)) (Bmax (p := p))).comp
        (Acris.toBPlus (p := p))).commutes c }

lemma Bcris.toBmax_algebraMap (x : Acris (p := p)) :
    Bcris.toBmax (algebraMap (Acris (p := p)) (Bcris (p := p)) x) =
      algebraMap (BPlus (p := p)) (Bmax (p := p)) (Acris.toBPlus x) :=
  IsLocalization.Away.lift_eq (Acris.tPeriod (p := p)) (Bcris.toBmax_isUnit (p := p)) x

private lemma BPlus.frobToBcris_isUnit :
    IsUnit (((IsScalarTower.toAlgHom ℤ_[p] (Acris (p := p)) (Bcris (p := p))).comp
      (Amax.frobToAcris (p := p))).toRingHom (p : Amax (p := p))) := by
  rw [map_natCast]
  exact Bcris.isUnit_p (p := p)

/-- Intermediate Frobenius descent `B^+ →ₐ[ℤ_[p]] B_cris`. -/
def BPlus.frobToBcris : BPlus (p := p) →ₐ[ℤ_[p]] Bcris (p := p) :=
  { IsLocalization.Away.lift (p : Amax (p := p)) (BPlus.frobToBcris_isUnit (p := p)) with
    commutes' := fun c => by
      change IsLocalization.Away.lift (p : Amax (p := p)) (BPlus.frobToBcris_isUnit (p := p))
        (algebraMap ℤ_[p] (BPlus (p := p)) c) = algebraMap ℤ_[p] (Bcris (p := p)) c
      rw [IsScalarTower.algebraMap_apply ℤ_[p] (Amax (p := p)) (BPlus (p := p)),
        IsLocalization.Away.lift_eq]
      exact ((IsScalarTower.toAlgHom ℤ_[p] (Acris (p := p)) (Bcris (p := p))).comp
        (Amax.frobToAcris (p := p))).commutes c }

lemma BPlus.frobToBcris_algebraMap_amax (x : Amax (p := p)) :
    BPlus.frobToBcris (algebraMap (Amax (p := p)) (BPlus (p := p)) x) =
      algebraMap (Acris (p := p)) (Bcris (p := p)) (Amax.frobToAcris x) :=
  IsLocalization.Away.lift_eq (p : Amax (p := p)) (BPlus.frobToBcris_isUnit (p := p)) x

private lemma Bmax.frobToBcris_isUnit :
    IsUnit ((BPlus.frobToBcris (p := p)).toRingHom
      (algebraMap Ainf (BPlus (p := p)) (mu (p := p)))) := by
  change IsUnit (BPlus.frobToBcris (algebraMap Ainf (BPlus (p := p)) (mu (p := p))))
  rw [IsScalarTower.algebraMap_apply Ainf Amax BPlus, BPlus.frobToBcris_algebraMap_amax,
    Amax.frobToAcris_algebraMap_ainf]
  obtain ⟨u, hu⟩ := Acris.associated_p_frob_ofAinf_xi (p := p)
  have hfrob_mu : Acris.frob (Acris.ofAinf (mu (p := p))) =
      (p : Acris (p := p)) * (u : Acris (p := p)) * Acris.ofAinf (mu (p := p)) := by
    have hmul : Acris.ofAinf (mu (p := p)) =
        Acris.ofAinf (xi (p := p)) * Acris.ofAinf (tau (p := p)) := by
      rw [← xi_mul_tau, map_mul]
    have hfrob_tau : Acris.frob (Acris.ofAinf (tau (p := p))) = Acris.ofAinf (mu (p := p)) := by
      rw [Acris.frob, Acris.act_ofAinf]
      change Acris.ofAinf (frobEnd (tau (p := p))) = _
      rw [frobEnd_tau]
    calc Acris.frob (Acris.ofAinf (mu (p := p)))
        = Acris.frob (Acris.ofAinf (xi (p := p)) * Acris.ofAinf (tau (p := p))) := by rw [hmul]
      _ = Acris.frob (Acris.ofAinf (xi (p := p))) * Acris.frob (Acris.ofAinf (tau (p := p))) :=
          map_mul _ _ _
      _ = (p : Acris (p := p)) * (u : Acris (p := p)) * Acris.ofAinf (mu (p := p)) := by
          rw [← hu, hfrob_tau]
  rw [hfrob_mu, map_mul, map_mul, map_natCast]
  exact ((Bcris.isUnit_p (p := p)).mul (u.isUnit.map (algebraMap Acris Bcris))).mul
    (Bcris.isUnit_ofAinf_mu (p := p))

/-- **Frobenius Descent `B_max →ₐ[ℤ_[p]] B_cris` (`galois_local_derivation.tex:104-108`)**:
implements `φ(B_max) ⊂ B_cris ⊂ B_max`, satisfying `Bcris.toBmax (Bmax.frobToBcris x) = frobEnd x`
and `Gp p`-equivariance. -/
def Bmax.frobToBcris : Bmax (p := p) →ₐ[ℤ_[p]] Bcris (p := p) :=
  { IsLocalization.Away.lift (algebraMap Ainf (BPlus (p := p)) (mu (p := p)))
      (Bmax.frobToBcris_isUnit (p := p)) with
    commutes' := fun c => by
      change IsLocalization.Away.lift (algebraMap Ainf (BPlus (p := p)) (mu (p := p)))
        (Bmax.frobToBcris_isUnit (p := p))
        (algebraMap ℤ_[p] (Bmax (p := p)) c) = algebraMap ℤ_[p] (Bcris (p := p)) c
      rw [IsScalarTower.algebraMap_apply ℤ_[p] (BPlus (p := p)) (Bmax (p := p)),
        IsLocalization.Away.lift_eq]
      exact (BPlus.frobToBcris (p := p)).commutes c }

lemma Bmax.frobToBcris_algebraMap_bplus (x : BPlus (p := p)) :
    Bmax.frobToBcris (algebraMap (BPlus (p := p)) (Bmax (p := p)) x) =
      BPlus.frobToBcris x :=
  IsLocalization.Away.lift_eq (algebraMap Ainf (BPlus (p := p)) (mu (p := p)))
    (Bmax.frobToBcris_isUnit (p := p)) x

lemma Bcris.toBmax_frobToBcris (x : Bmax (p := p)) :
    Bcris.toBmax (Bmax.frobToBcris x) = frobEnd x := by
  have heq : (Bcris.toBmax (p := p)).toRingHom.comp (Bmax.frobToBcris (p := p)).toRingHom =
      (frobEnd : Bmax (p := p) →+* Bmax (p := p)) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (algebraMap Ainf (BPlus (p := p)) (mu (p := p))))
    apply IsLocalization.ringHom_ext (Submonoid.powers (p : Amax (p := p)))
    refine RingHom.ext fun a => ?_
    change Bcris.toBmax (Bmax.frobToBcris (algebraMap BPlus Bmax (algebraMap Amax BPlus a))) =
      frobEnd (algebraMap BPlus Bmax (algebraMap Amax BPlus a))
    rw [Bmax.frobToBcris_algebraMap_bplus, BPlus.frobToBcris_algebraMap_amax,
      Bcris.toBmax_algebraMap]
    change algebraMap BPlus Bmax (algebraMap Amax BPlus (Acris.toAmax (Amax.frobToAcris a))) = _
    rw [Acris.toAmax_frobToAcris, frobEnd_algebraMap, frobEnd_algebraMap]
  exact DFunLike.congr_fun heq x

lemma Bmax.frobToBcris_galAct (g : Gp p) (x : Bmax (p := p)) :
    Bmax.frobToBcris (g • x) = g • Bmax.frobToBcris x := by
  have heq : (Bmax.frobToBcris (p := p)).toRingHom.comp
        (MulSemiringAction.toRingHom (Gp p) (Bmax (p := p)) g) =
      (Bcris.galActHom (p := p) g).toRingHom.comp (Bmax.frobToBcris (p := p)).toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (algebraMap Ainf (BPlus (p := p)) (mu (p := p))))
    apply IsLocalization.ringHom_ext (Submonoid.powers (p : Amax (p := p)))
    refine RingHom.ext fun a => ?_
    change Bmax.frobToBcris (g • algebraMap BPlus Bmax (algebraMap Amax BPlus a)) =
      Bcris.galActHom g (Bmax.frobToBcris (algebraMap BPlus Bmax (algebraMap Amax BPlus a)))
    rw [smul_algebraMap_eq_algebraMap_smul, smul_algebraMap_eq_algebraMap_smul,
      Bmax.frobToBcris_algebraMap_bplus, Bmax.frobToBcris_algebraMap_bplus,
      BPlus.frobToBcris_algebraMap_amax, BPlus.frobToBcris_algebraMap_amax,
      Bcris.galActHom_algebraMap, Amax.frobToAcris_galAct]
  exact DFunLike.congr_fun heq x

/-- **Frobenius Descent for Crystalline Representations (`galois_local_derivation.tex:104-108`)**:
Any `B_max`-crystalline representation (`New.Period.IsCrystalline ρ`) already has `Γ`-invariant
spanning periods over `B_cris = A_cris[1/t]`. -/
theorem IsCrystalline.span_fixedPeriods_Bcris
    {Γ R T : Type*} [Group Γ] [OverGp Γ p] [CommRing R] [AddCommGroup T] [Module R T]
    [Algebra ℤ_[p] R] [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T]
    {ρ : Representation R Γ T} (h : IsCrystalline ρ) :
    Submodule.span (Bcris (p := p)) (fixedPeriods ρ (Bcris (p := p)) ⊤) = ⊤ := by
  let Φ : Bmax (p := p) ⊗[ℤ_[p]] T →ₗ[ℤ_[p]] Bcris (p := p) ⊗[ℤ_[p]] T :=
    TensorProduct.map (Bmax.frobToBcris (p := p)).toLinearMap LinearMap.id
  have hΦ_smul : ∀ (b : Bmax (p := p)) (y : Bmax (p := p) ⊗[ℤ_[p]] T),
      Φ (b • y) = Bmax.frobToBcris b • Φ y := by
    intro b y
    induction y using TensorProduct.inductionOn with
    | tmul b' t => simp [Φ, smul_tmul', map_mul]
    | add y₁ y₂ hy₁ hy₂ => simp only [smul_add, map_add, hy₁, hy₂]
  have hΦ_equiv : ∀ (g : Γ) (y : Bmax (p := p) ⊗[ℤ_[p]] T),
      tensorAction (Bcris (p := p)) (toGp g) (ρ g) (Φ y) =
        Φ (tensorAction (Bmax (p := p)) (toGp g) (ρ g) y) := by
    intro g y
    induction y using TensorProduct.inductionOn with
    | tmul b t =>
      simp only [Φ, TensorProduct.map_tmul, AlgHom.toLinearMap_apply, LinearMap.id_coe, id_eq,
        tensorAction, DistribSMul.toLinearMap_apply]
      rw [Bmax.frobToBcris_galAct]
    | add y₁ y₂ hy₁ hy₂ => simp only [map_add, hy₁, hy₂]
  have hΦ_fixed : ∀ d ∈ fixedPeriods ρ (Bmax (p := p)) ⊤,
      Φ d ∈ fixedPeriods ρ (Bcris (p := p)) ⊤ := by
    intro d hd
    rw [mem_fixedPeriods_iff, Filter.eventually_top] at hd ⊢
    intro g
    rw [hΦ_equiv g d, hd g]
  rw [eq_top_iff]
  intro z _
  clear ‹z ∈ ⊤›
  induction z using TensorProduct.inductionOn with
  | tmul c t =>
    have h1t : (1 : Bmax (p := p)) ⊗ₜ[ℤ_[p]] t ∈
        Submodule.span (Bmax (p := p)) (fixedPeriods ρ (Bmax (p := p)) ⊤) :=
      h.ge Submodule.mem_top
    have hΦ1t : (1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] t ∈
        Submodule.span (Bcris (p := p)) (fixedPeriods ρ (Bcris (p := p)) ⊤) := by
      have h_eq : Φ ((1 : Bmax (p := p)) ⊗ₜ[ℤ_[p]] t) = (1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] t := by
        simp [Φ]
      rw [← h_eq]
      refine Submodule.span_induction (p := fun y _ => Φ y ∈
        Submodule.span (Bcris (p := p)) (fixedPeriods ρ (Bcris (p := p)) ⊤)) ?_ ?_ ?_ ?_ h1t
      · intro d hd
        exact Submodule.subset_span (hΦ_fixed d hd)
      · rw [map_zero]; exact Submodule.zero_mem _
      · intro y₁ y₂ _ _ hy₁ hy₂
        rw [map_add]; exact Submodule.add_mem _ hy₁ hy₂
      · intro b y _ hy
        rw [hΦ_smul]; exact Submodule.smul_mem _ _ hy
    have hct : c ⊗ₜ[ℤ_[p]] t = c • ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] t) := by
      simp [smul_tmul']
    rw [hct]
    exact Submodule.smul_mem _ c hΦ1t
  | add z₁ z₂ hz₁ hz₂ => exact Submodule.add_mem _ hz₁ hz₂

/-- Matrix form of Frobenius descent (`galois_local_derivation.tex:104-108`): if `U` is a matrix
of `Γ`-invariant columns over `B_max` with right inverse `V`, then `U.map Bmax.frobToBcris` is a
matrix of `Γ`-invariant columns over `B_cris = A_cris[1/t]` with right inverse `V.map Bmax.frobToBcris`. -/
lemma Bmax.frobToBcris_invariant_matrix
    {Γ ι κ : Type*} [Group Γ] [OverGp Γ p] [Fintype ι] [Fintype κ] [DecidableEq ι]
    {N : Γ → Matrix ι ι ℤ_[p]}
    {U : Matrix ι κ (Bmax (p := p))} {V : Matrix κ ι (Bmax (p := p))}
    (hUV : U * V = 1)
    (hinv : ∀ g : Γ, (N g).map (algebraMap ℤ_[p] (Bmax (p := p))) *
      U.map (fun b => toGp g • b) = U) :
    U.map (Bmax.frobToBcris (p := p)) * V.map (Bmax.frobToBcris (p := p)) = 1 ∧
    ∀ g : Γ, (N g).map (algebraMap ℤ_[p] (Bcris (p := p))) *
      (U.map (Bmax.frobToBcris (p := p))).map (fun b => toGp g • b) =
        U.map (Bmax.frobToBcris (p := p)) := by
  constructor
  · rw [← Matrix.map_mul, hUV, Matrix.map_one _ (map_zero _) (map_one _)]
  · intro g
    have h1 := congrArg (Matrix.map · (Bmax.frobToBcris (p := p))) (hinv g)
    rw [Matrix.map_mul] at h1
    convert h1 using 2
    · ext i j
      simp [AlgHom.commutes]
    · ext i j
      simp [Bmax.frobToBcris_galAct]

end BmaxToBcris

/-! ### Section 3: Fontaine's Primitive Period `t₀ = tPeriod / p` and Fundamental Kernel for All `0 ≤ r < p - 1` -/

section FundamentalKernel

variable {p : ℕ} [hp : ThePrime p]

/-- Fontaine's primitive crystalline period `t₀ = Acris.tPeriod / p ∈ A_cris`:
associated to `μ` (not `μ * p`), so `t₀` is non-divisible by `p` in `A_cris` and its powers
`t₀^r` (`0 ≤ r < p - 1`) generate `(Fil^r (A_cris / p^n))^{φ_r = 1} ≃ ℤ_[p] / p^n (r)`. -/
def Acris.tFontaine : Acris (p := p) :=
  Acris.ofAinf (mu (p := p)) *
    ((Acris.associated_mu_mul_p_tPeriod (p := p)).choose : Acris (p := p))

lemma Acris.p_mul_tFontaine :
    (p : Acris (p := p)) * Acris.tFontaine (p := p) = Acris.tPeriod (p := p) := by
  have h := (Acris.associated_mu_mul_p_tPeriod (p := p)).choose_spec
  dsimp only [Acris.tFontaine]
  linear_combination h

lemma Acris.associated_mu_tFontaine :
    Associated (Acris.ofAinf (mu (p := p))) (Acris.tFontaine (p := p)) :=
  ⟨(Acris.associated_mu_mul_p_tPeriod (p := p)).choose, rfl⟩

lemma Acris.frob_tFontaine :
    Acris.frob (Acris.tFontaine (p := p)) = (p : Acris (p := p)) * Acris.tFontaine (p := p) := by
  apply Acris.p_regular (p := p)
  change (p : Acris (p := p)) * Acris.frob (Acris.tFontaine (p := p)) =
    (p : Acris (p := p)) * ((p : Acris (p := p)) * Acris.tFontaine (p := p))
  have h1 : (p : Acris (p := p)) * Acris.frob (Acris.tFontaine (p := p)) =
      Acris.frob ((p : Acris (p := p)) * Acris.tFontaine (p := p)) := by
    rw [map_mul, map_natCast]
  rw [h1, Acris.p_mul_tFontaine, Acris.frob_tPeriod]

lemma Acris.galAct_tFontaine (g : Gp p) :
    Acris.galAct g (Acris.tFontaine (p := p)) =
      (cyclotomicGp g : ℤ_[p]) • Acris.tFontaine (p := p) := by
  apply Acris.p_regular (p := p)
  change (p : Acris (p := p)) * Acris.galAct g (Acris.tFontaine (p := p)) =
    (p : Acris (p := p)) * ((cyclotomicGp g : ℤ_[p]) • Acris.tFontaine (p := p))
  have h1 : (p : Acris (p := p)) * Acris.galAct g (Acris.tFontaine (p := p)) =
      Acris.galAct g ((p : Acris (p := p)) * Acris.tFontaine (p := p)) := by
    rw [map_mul, map_natCast]
  rw [h1, Acris.p_mul_tFontaine, Acris.galAct_tPeriod, ← Acris.p_mul_tFontaine, mul_smul_comm]

lemma Acris.galAct_tFontaine_pow (r : ℕ) (g : Gp p) :
    Acris.galAct g (Acris.tFontaine (p := p) ^ r) =
      ((cyclotomicGp g : ℤ_[p]) ^ r) • Acris.tFontaine (p := p) ^ r := by
  rw [map_pow, Acris.galAct_tFontaine, smul_pow]

lemma Acris.tFontaine_pow_mem_pdFil (r : ℕ) :
    Acris.tFontaine (p := p) ^ r ∈ Acris.pdFil (p := p) r := by
  obtain ⟨u, hu⟩ := Acris.associated_mu_tFontaine (p := p)
  rw [Acris.pdFil, Ideal.mem_iInf]
  intro m
  refine Ideal.mem_sup_left ?_
  have htr_eq : Acris.tFontaine (p := p) ^ r =
      ((Nat.factorial r : Acris (p := p)) *
        (Acris.ofAinf (tau (p := p)) * (u : Acris (p := p))) ^ r) *
        Acris.pd r (Acris.ofAinf (xi (p := p))) Acris.ofAinf_xi_mem_pdIdeal := by
    have hfac := Acris.factorial_mul_pd r (Acris.ofAinf (xi (p := p))) Acris.ofAinf_xi_mem_pdIdeal
    have hbase : Acris.ofAinf (mu (p := p)) * (u : Acris (p := p)) =
        Acris.ofAinf (xi (p := p)) *
          (Acris.ofAinf (tau (p := p)) * (u : Acris (p := p))) := by
      rw [← xi_mul_tau, map_mul, mul_assoc]
    calc Acris.tFontaine (p := p) ^ r
        = (Acris.ofAinf (mu (p := p)) * (u : Acris (p := p))) ^ r := by rw [hu]
      _ = (Acris.ofAinf (xi (p := p)) *
            (Acris.ofAinf (tau (p := p)) * (u : Acris (p := p)))) ^ r := by rw [hbase]
      _ = (Acris.ofAinf (xi (p := p))) ^ r *
            (Acris.ofAinf (tau (p := p)) * (u : Acris (p := p))) ^ r := mul_pow _ _ _
      _ = ((Nat.factorial r : Acris (p := p)) *
            Acris.pd r (Acris.ofAinf (xi (p := p))) Acris.ofAinf_xi_mem_pdIdeal) *
            (Acris.ofAinf (tau (p := p)) * (u : Acris (p := p))) ^ r := by rw [hfac]
      _ = _ := by ring
  rw [htr_eq]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨r, le_rfl, rfl⟩)

lemma Acris.divFrob_tFontaine_pow (r : ℕ) (hr : r ≤ p - 1) :
    Acris.divFrob (p := p) r hr
      ⟨Acris.tFontaine (p := p) ^ r, Acris.tFontaine_pow_mem_pdFil r⟩ =
      Acris.tFontaine (p := p) ^ r := by
  apply Acris.p_pow_regular (p := p) r
  change (p : Acris (p := p)) ^ r *
      Acris.divFrob r hr ⟨Acris.tFontaine (p := p) ^ r, Acris.tFontaine_pow_mem_pdFil r⟩ =
    (p : Acris (p := p)) ^ r * Acris.tFontaine (p := p) ^ r
  rw [Acris.p_pow_mul_divFrob, map_pow, Acris.frob_tFontaine, mul_pow]

/-- **Primitive `p`-nondivisibility of `t₀^r` in `A_cris`**: for every `0 ≤ r < p - 1`,
`p` does not divide `Acris.tFontaine ^ r` in `A_cris`. -/
theorem Acris.not_p_dvd_tFontaine_pow {r : ℕ} (hr : r < p - 1) :
    ¬ ((p : Acris (p := p)) ∣ Acris.tFontaine (p := p) ^ r) := by
  intro hdvd
  obtain ⟨u, hu⟩ := Acris.associated_mu_tFontaine (p := p)
  have hdvd_mu : (p : Acris (p := p)) ∣ Acris.ofAinf (mu (p := p) ^ r) := by
    rw [map_pow]
    have h1 : (Acris.ofAinf (mu (p := p))) ^ r =
        Acris.tFontaine (p := p) ^ r * ((u⁻¹ : (Acris (p := p))ˣ) : Acris (p := p)) ^ r := by
      rw [← hu, mul_pow, mul_assoc, ← mul_pow, Units.mul_inv, one_pow, mul_one]
    rw [h1]
    exact dvd_mul_of_dvd_left hdvd _
  rcases hdvd_mu with ⟨z, hz⟩
  obtain ⟨b, y, hy, rfl⟩ := Acris.exists_ofAinf_add_mem_pdFil z
  have hsub_mem : Acris.ofAinf (mu (p := p) ^ r - (p : Ainf (p := p)) * b) ∈
      Acris.fil (p := p) p := by
    refine Acris.pdFil_le_fil p ?_
    have heq : Acris.ofAinf (mu (p := p) ^ r - (p : Ainf (p := p)) * b) =
        (p : Acris (p := p)) * y := by
      rw [map_sub, map_mul, map_natCast, hz]
      ring
    rw [heq]
    exact Ideal.mul_mem_left _ _ hy
  have hdvd_bdr : (algebraMap Ainf (BdRPlus (p := p)) (xi (p := p))) ^ p ∣
      algebraMap Ainf (BdRPlus (p := p)) (mu (p := p) ^ r - (p : Ainf (p := p)) * b) := by
    rw [Acris.fil, Ideal.mem_comap, Ideal.mem_span_singleton, Acris.toBdRPlus_ofAinf] at hsub_mem
    exact hsub_mem
  have hdvd_bplus : (algebraMap Ainf (BPlus (p := p)) (xi (p := p))) ^ p ∣
      algebraMap Ainf (BPlus (p := p)) (mu (p := p) ^ r - (p : Ainf (p := p)) * b) := by
    rw [IsScalarTower.algebraMap_apply Ainf BPlus BdRPlus] at hdvd_bdr
    exact BdRPlus.xi_pow_dvd_iff.mp hdvd_bdr
  have hdvd_ainf : xi (p := p) ^ p ∣ mu (p := p) ^ r - (p : Ainf (p := p)) * b :=
    xi_pow_dvd_of_algebraMap_BPlus_dvd hdvd_bplus
  have hdvd_oflat : (WittVector.constantCoeff (xi (p := p))) ^ p ∣
      (WittVector.constantCoeff (mu (p := p))) ^ r := by
    have hmap := map_dvd (WittVector.constantCoeff (p := p) (R := OFlat (p := p))) hdvd_ainf
    rw [map_pow, map_sub, map_pow, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul, sub_zero] at hmap
    exact hmap
  have hmu_tau : WittVector.constantCoeff (mu (p := p)) =
      (WittVector.constantCoeff (tau (p := p))) ^ p := by
    rw [← frobEnd_tau, constantCoeff_frobEnd]
  have htau_ne : WittVector.constantCoeff (tau (p := p)) ≠ 0 := by
    intro h0
    apply constantCoeff_mu_ne_zero (p := p)
    rw [hmu_tau, h0, zero_pow hp.out.ne_zero]
  have hxi_tau : WittVector.constantCoeff (xi (p := p)) =
      (WittVector.constantCoeff (tau (p := p))) ^ (p - 1) := by
    have hmul : WittVector.constantCoeff (xi (p := p)) * WittVector.constantCoeff (tau (p := p)) =
        (WittVector.constantCoeff (tau (p := p))) ^ p := by
      rw [← map_mul, xi_mul_tau, hmu_tau]
    have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.out.one_lt.le).symm
    have hpow_tau : (WittVector.constantCoeff (tau (p := p))) ^ p =
        (WittVector.constantCoeff (tau (p := p))) ^ (p - 1) *
          WittVector.constantCoeff (tau (p := p)) := by
      rw [← pow_succ, Nat.sub_add_cancel hp.out.one_lt.le]
    rw [hpow_tau] at hmul
    exact mul_right_cancel₀ htau_ne hmul
  rw [hxi_tau, hmu_tau, ← pow_mul, ← pow_mul] at hdvd_oflat
  rcases hdvd_oflat with ⟨c, hc⟩
  have hexp : p * r + ((p - 1) * p - p * r) = (p - 1) * p := by
    have hlt : p * r < (p - 1) * p := by
      rw [mul_comm (p - 1) p]
      exact Nat.mul_lt_mul_of_pos_left hr hp.out.pos
    omega
  have hpos : 0 < (p - 1) * p - p * r := by
    have hlt : p * r < (p - 1) * p := by
      rw [mul_comm (p - 1) p]
      exact Nat.mul_lt_mul_of_pos_left hr hp.out.pos
    omega
  have hunit_pow : (WittVector.constantCoeff (tau (p := p))) ^ ((p - 1) * p - p * r) * c = 1 := by
    apply mul_left_cancel₀ (pow_ne_zero (p * r) htau_ne)
    rw [mul_one, ← mul_assoc, ← pow_add, hexp, ← hc]
  have hunit_tau : IsUnit (WittVector.constantCoeff (tau (p := p))) := by
    have h1 : IsUnit ((WittVector.constantCoeff (tau (p := p))) ^ ((p - 1) * p - p * r)) :=
      isUnit_iff_exists_inv.mpr ⟨c, hunit_pow⟩
    exact (isUnit_pow_iff hpos.ne').mp h1
  have hunit_xi : IsUnit (WittVector.constantCoeff (xi (p := p))) := by
    rw [hxi_tau]
    exact hunit_tau.pow (p - 1)
  have hunit_xi_ainf : IsUnit (xi (p := p)) :=
    Ainf.isUnit_iff_isUnit_constantCoeff.mpr hunit_xi
  have htheta_unit : IsUnit (theta (xi (p := p))) := hunit_xi_ainf.map theta
  rw [theta_xi] at htheta_unit
  exact not_isUnit_zero htheta_unit

private lemma AcrisMod.mk_smul (n : ℕ) (c : ℤ_[p]) (x : Acris (p := p)) :
    AcrisMod.mk n (c • x) = c • AcrisMod.mk n x :=
  LinearMap.map_smul (AcrisMod.mk (p := p) n).toLinearMap c x

/-- Exact `p^n`-annihilator of `AcrisMod.mk n (Acris.tFontaine ^ r)` for `0 ≤ r < p - 1`:
`b • t₀^r = 0` in `A_cris / p^n` if and only if `p^n ∣ b` in `ℤ_[p]`. -/
theorem AcrisMod.smul_tFontaine_pow_eq_zero_iff {r : ℕ} (hr : r < p - 1) (n : ℕ) (b : ℤ_[p]) :
    b • AcrisMod.mk n (Acris.tFontaine (p := p) ^ r) = 0 ↔ (p : ℤ_[p]) ^ n ∣ b := by
  have hp_not_dvd : ¬ ((p : Acris (p := p)) ∣ Acris.tFontaine (p := p) ^ r) :=
    Acris.not_p_dvd_tFontaine_pow hr
  have hmain : ∀ m (a : ℤ_[p]),
      (p : Acris (p := p)) ^ m ∣ a • Acris.tFontaine (p := p) ^ r → (p : ℤ_[p]) ^ m ∣ a := by
    intro m
    induction m with
    | zero => intro a _; simp
    | succ m ih =>
      intro a hdvd_acris
      have hp_dvd_a : (p : ℤ_[p]) ∣ a := by
        by_contra hndvd
        have : Fact p.Prime := ⟨hp.out⟩
        have ha0 : a ≠ 0 := fun h0 => hndvd (h0 ▸ dvd_zero _)
        obtain ⟨k, u, hu⟩ :=
          IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha0 (PadicInt.prime_p (p := p)).irreducible
        have hk0 : k = 0 := by
          cases k with
          | zero => rfl
          | succ k =>
            exfalso
            apply hndvd
            rw [hu, _root_.pow_succ']
            exact ⟨(u : ℤ_[p]) * (p : ℤ_[p]) ^ k, by ring⟩
        have hunit_a : IsUnit a := by
          rw [hu, hk0, pow_zero, mul_one]
          exact u.isUnit
        rcases hunit_a.exists_left_inv with ⟨ainv, hainv⟩
        have hdvd1 : (p : Acris (p := p)) ∣ a • Acris.tFontaine (p := p) ^ r :=
          (dvd_pow_self _ (Nat.succ_ne_zero m)).trans hdvd_acris
        rcases hdvd1 with ⟨w, hw⟩
        apply hp_not_dvd
        refine ⟨ainv • w, ?_⟩
        calc Acris.tFontaine (p := p) ^ r
            = (1 : ℤ_[p]) • Acris.tFontaine (p := p) ^ r := (one_smul _ _).symm
          _ = (ainv * a) • Acris.tFontaine (p := p) ^ r := by rw [hainv]
          _ = ainv • (a • Acris.tFontaine (p := p) ^ r) := mul_smul _ _ _
          _ = ainv • ((p : Acris (p := p)) * w) := by rw [hw]
          _ = (p : Acris (p := p)) * (ainv • w) := (mul_smul_comm ainv (p : Acris (p := p)) w).symm
      rcases hp_dvd_a with ⟨a', rfl⟩
      have hdvd_m : (p : Acris (p := p)) ^ m ∣ a' • Acris.tFontaine (p := p) ^ r := by
        rcases hdvd_acris with ⟨w, hw⟩
        refine ⟨w, ?_⟩
        apply Acris.p_regular (p := p)
        change (p : Acris (p := p)) * (a' • Acris.tFontaine (p := p) ^ r) =
          (p : Acris (p := p)) * ((p : Acris (p := p)) ^ m * w)
        rw [← mul_assoc, ← _root_.pow_succ', ← hw, mul_smul, Algebra.smul_def, Algebra.smul_def,
          map_natCast]
      rcases ih a' hdvd_m with ⟨c, rfl⟩
      refine ⟨c, ?_⟩
      rw [_root_.pow_succ', mul_assoc]
  constructor
  · intro h0
    have hmk : AcrisMod.mk n (b • Acris.tFontaine (p := p) ^ r) = 0 := by
      rw [AcrisMod.mk_smul]
      exact h0
    have hdvd_acris : (p : Acris (p := p)) ^ n ∣ b • Acris.tFontaine (p := p) ^ r :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hmk)
    exact hmain n b hdvd_acris
  · rintro ⟨c, rfl⟩
    rw [← AcrisMod.mk_smul, mul_smul, Algebra.smul_def, map_pow, map_natCast]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨_, rfl⟩)

set_option maxHeartbeats 400000 in
/-- Surjectivity of `φ_r - 1 : Acris.pdFil r → Acris` for all `0 ≤ r < p - 1`, lifted from
`Acris.exists_divFrob_sub_self_mod_p` by `p`-adic completeness of `A_cris` and `Acris.pdFil r`. -/
theorem Acris.exists_divFrob_sub_self_eq (r : ℕ) (hr : r < p - 1) (y : Acris (p := p)) :
    ∃ x : Acris.pdFil (p := p) r,
      Acris.divFrob r (Nat.le_of_lt hr) x - x.1 = y := by
  have hstep : ∀ w : Acris (p := p),
      ∃ (d : Acris.pdFil (p := p) r) (w' : Acris (p := p)),
        Acris.divFrob r (Nat.le_of_lt hr) d - d.1 = w + (p : Acris (p := p)) * w' :=
    fun w => Acris.exists_divFrob_sub_self_mod_p r hr w
  choose dStep wStep hdwStep using hstep
  let rem : ℕ → Acris (p := p) := Nat.rec y (fun _ cur => -(wStep cur))
  let S : ℕ → Acris.pdFil (p := p) r := fun m =>
    ∑ k ∈ Finset.range m, ((p : ℤ_[p]) ^ k) • dStep (rem k)
  have hS_eq : ∀ m : ℕ,
      Acris.divFrob r (Nat.le_of_lt hr) (S m) - (S m).1 =
        y - (p : Acris (p := p)) ^ m * rem m := by
    intro m
    induction m with
    | zero => simp [S, rem]
    | succ m ih =>
      have hSm : S (m + 1) = S m + ((p : ℤ_[p]) ^ m) • dStep (rem m) :=
        Finset.sum_range_succ _ m
      have hval : (((p : ℤ_[p]) ^ m) • dStep (rem m)).1 =
          (p : Acris (p := p)) ^ m * (dStep (rem m)).1 := by
        change ((p : ℤ_[p]) ^ m) • (dStep (rem m)).1 = _
        rw [Algebra.smul_def, map_pow, map_natCast]
      have hfrob : Acris.divFrob r (Nat.le_of_lt hr) (((p : ℤ_[p]) ^ m) • dStep (rem m)) =
          (p : Acris (p := p)) ^ m * Acris.divFrob r (Nat.le_of_lt hr) (dStep (rem m)) := by
        rw [map_smul, Algebra.smul_def, map_pow, map_natCast]
      have hstep_m := hdwStep (rem m)
      have hrem_succ : rem (m + 1) = -(wStep (rem m)) := rfl
      rw [hSm, map_add, AddSubmonoid.coe_add, hfrob, hval, hrem_succ, pow_succ]
      linear_combination ih + (p : Acris (p := p)) ^ m * hstep_m
  have hS_cauchy : ∀ {m n : ℕ}, m ≤ n →
      (S m).1 ≡ (S n).1 [SMOD (Ideal.span {(p : Acris (p := p))} ^ m • (⊤ : Submodule (Acris (p := p)) (Acris (p := p))))] := by
    intro m n hmn
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    have hdiff : (S n).1 - (S m).1 =
        ∑ k ∈ Finset.Ico m n, (p : Acris (p := p)) ^ k * (dStep (rem k)).1 := by
      have hsplit := Finset.sum_range_add_sum_Ico
        (fun k => ((p : ℤ_[p]) ^ k) • dStep (rem k)) hmn
      have hval : (S m).1 + (∑ k ∈ Finset.Ico m n, ((p : ℤ_[p]) ^ k) • dStep (rem k)).1 =
          (S n).1 := congrArg Subtype.val hsplit
      have hterm : ∀ k, (((p : ℤ_[p]) ^ k) • dStep (rem k)).1 =
          (p : Acris (p := p)) ^ k * (dStep (rem k)).1 := fun k => by
        change ((p : ℤ_[p]) ^ k) • (dStep (rem k)).1 = _
        rw [Algebra.smul_def, map_pow, map_natCast]
      have hico : (∑ k ∈ Finset.Ico m n, ((p : ℤ_[p]) ^ k) • dStep (rem k)).1 =
          ∑ k ∈ Finset.Ico m n, (p : Acris (p := p)) ^ k * (dStep (rem k)).1 := by
        rw [AddSubmonoidClass.coe_finsetSum]
        exact Finset.sum_congr rfl fun k _ => hterm k
      rw [hico] at hval
      linear_combination -hval
    rw [show (S m).1 - (S n).1 = -((S n).1 - (S m).1) by ring, hdiff]
    refine dvd_neg.mpr (Finset.dvd_sum fun k hk => ?_)
    exact (pow_dvd_pow _ (Finset.mem_Ico.mp hk).1).trans (dvd_mul_right _ _)
  obtain ⟨x, hx_lim⟩ := IsPrecomplete.prec' (fun m => (S m).1) hS_cauchy
  have hx_mem : x ∈ Acris.pdFil (p := p) r := by
    rw [Acris.pdFil, Ideal.mem_iInf]
    intro m
    have hm := hx_lim m
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton] at hm
    rcases hm with ⟨c, hc⟩
    have hSm_m : (S m).1 ∈ Acris.pdFilAlg (p := p) r ⊔ Ideal.span {(p : Acris (p := p)) ^ m} :=
      Ideal.mem_iInf.mp (S m).2 m
    have hx_eq : x = (S m).1 - (p : Acris (p := p)) ^ m * c := by linear_combination -hc
    rw [hx_eq]
    exact Submodule.sub_mem _ hSm_m (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨c, rfl⟩))
  refine ⟨⟨x, hx_mem⟩, ?_⟩
  refine sub_eq_zero.mp (IsHausdorff.haus' (I := Ideal.span {(p : Acris (p := p))})
    (Acris.divFrob r (Nat.le_of_lt hr) ⟨x, hx_mem⟩ - x - y) fun m => ?_)
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  have hm := hx_lim m
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton] at hm
  rcases hm with ⟨c, hc⟩
  have hc_pd : c ∈ Acris.pdFil (p := p) r :=
    Acris.pdFil_p_pow_saturated (by omega) m (hc ▸ Submodule.sub_mem _ (S m).2 hx_mem)
  have hsub_frob : Acris.divFrob r (Nat.le_of_lt hr) (S m) -
      Acris.divFrob r (Nat.le_of_lt hr) ⟨x, hx_mem⟩ =
      (p : Acris (p := p)) ^ m * Acris.divFrob r (Nat.le_of_lt hr) ⟨c, hc_pd⟩ := by
    apply Acris.p_pow_regular (p := p) r
    have hsm := Acris.p_pow_mul_divFrob r (Nat.le_of_lt hr) (S m)
    have hx' := Acris.p_pow_mul_divFrob r (Nat.le_of_lt hr) ⟨x, hx_mem⟩
    have hc' := Acris.p_pow_mul_divFrob r (Nat.le_of_lt hr) ⟨c, hc_pd⟩
    have h1 := congrArg (Acris.frob (p := p)) hc
    have hsub_f : Acris.frob ((S m).1 - x) = Acris.frob (S m).1 - Acris.frob x :=
      RingHom.map_sub (Acris.frob (p := p)).toRingHom _ _
    have hmul_f : Acris.frob ((p : Acris (p := p)) ^ m * c) =
        (p : Acris (p := p)) ^ m * Acris.frob c := by
      change (Acris.frob (p := p)).toRingHom ((p : Acris (p := p)) ^ m * c) = _
      rw [RingHom.map_mul, RingHom.map_pow, map_natCast]
      rfl
    rw [hsub_f, hmul_f] at h1
    calc (p : Acris (p := p)) ^ r *
          (Acris.divFrob r (Nat.le_of_lt hr) (S m) -
            Acris.divFrob r (Nat.le_of_lt hr) ⟨x, hx_mem⟩)
        = (p : Acris (p := p)) ^ r * Acris.divFrob r (Nat.le_of_lt hr) (S m) -
            (p : Acris (p := p)) ^ r * Acris.divFrob r (Nat.le_of_lt hr) ⟨x, hx_mem⟩ :=
            mul_sub _ _ _
      _ = Acris.frob (S m).1 - Acris.frob x := congrArg₂ (· - ·) hsm hx'
      _ = (p : Acris (p := p)) ^ m * Acris.frob c := h1
      _ = (p : Acris (p := p)) ^ m *
            ((p : Acris (p := p)) ^ r * Acris.divFrob r (Nat.le_of_lt hr) ⟨c, hc_pd⟩) :=
            congrArg _ hc'.symm
      _ = (p : Acris (p := p)) ^ r *
            ((p : Acris (p := p)) ^ m * Acris.divFrob r (Nat.le_of_lt hr) ⟨c, hc_pd⟩) := by
            ring
  refine ⟨-(Acris.divFrob r (Nat.le_of_lt hr) ⟨c, hc_pd⟩ - c + rem m), ?_⟩
  linear_combination hS_eq m - hsub_frob + hc

set_option maxHeartbeats 400000 in
/-- **Fundamental Kernel Theorem on `A_cris` for all `0 ≤ r < p - 1`**:
`{ x ∈ Acris.pdFil r | φ_r(x) = x } = ℤ_[p] • t₀^r`. -/
theorem Acris.ker_divFrob_sub_id (r : ℕ) (hr : r < p - 1) (x : Acris.pdFil (p := p) r) :
    Acris.divFrob r (Nat.le_of_lt hr) x = x.1 ↔
      ∃ b : ℤ_[p], b • Acris.tFontaine (p := p) ^ r = x.1 := by
  constructor
  · intro hx
    have hfrob_x : Acris.frob x.1 = (p : Acris (p := p)) ^ r * x.1 := by
      rw [← Acris.p_pow_mul_divFrob r (Nat.le_of_lt hr) x, hx]
    -- Map to `B_max` and divide by `(toBmax t₀)^r`.
    let toBmax : Acris (p := p) →ₐ[ℤ_[p]] Bmax (p := p) :=
      (IsScalarTower.toAlgHom ℤ_[p] (BPlus (p := p)) (Bmax (p := p))).comp (Acris.toBPlus (p := p))
    have ht0_unit : IsUnit (toBmax (Acris.tFontaine (p := p))) := by
      obtain ⟨u, hu⟩ := Acris.associated_mu_tFontaine (p := p)
      rw [← hu, map_mul]
      have hmu : IsUnit (toBmax (Acris.ofAinf (mu (p := p)))) := by
        change IsUnit (algebraMap (BPlus (p := p)) (Bmax (p := p))
          (Acris.toBPlus (Acris.ofAinf (mu (p := p)))))
        rw [Acris.toBPlus_ofAinf]
        exact IsLocalization.Away.algebraMap_isUnit (algebraMap Ainf BPlus (mu (p := p)))
      exact hmu.mul (u.isUnit.map toBmax)
    let ut : (Bmax (p := p))ˣ := ht0_unit.unit
    let z : Bmax (p := p) := toBmax x.1 * ((ut⁻¹ : (Bmax (p := p))ˣ) : Bmax (p := p)) ^ r
    have htoBmax_frob : ∀ a : Acris (p := p), toBmax (Acris.frob a) = frobEnd (toBmax a) := fun a => by
      change algebraMap (BPlus (p := p)) (Bmax (p := p))
        (algebraMap (Amax (p := p)) (BPlus (p := p)) (Acris.toAmax (Acris.frob a))) =
        frobEnd (algebraMap (BPlus (p := p)) (Bmax (p := p))
          (algebraMap (Amax (p := p)) (BPlus (p := p)) (Acris.toAmax a)))
      rw [Acris.toAmax_frob]
      exact (congrArg (algebraMap (BPlus (p := p)) (Bmax (p := p)))
        (frobEnd_algebraMap (S := Amax (p := p)) (A := BPlus (p := p)) (Acris.toAmax a)).symm).trans
        (frobEnd_algebraMap (S := BPlus (p := p)) (A := Bmax (p := p)) _).symm
    have hfrob_ut : frobEnd (ut : Bmax (p := p)) = (p : Bmax (p := p)) * (ut : Bmax (p := p)) := by
      change frobEnd (toBmax (Acris.tFontaine (p := p))) =
        (p : Bmax (p := p)) * toBmax (Acris.tFontaine (p := p))
      rw [← htoBmax_frob, Acris.frob_tFontaine, map_mul, map_natCast]
    have hz_frob : frobEnd z = z := by
      have hmul : frobEnd z * ((p : Bmax (p := p)) * (ut : Bmax (p := p))) ^ r =
          z * ((p : Bmax (p := p)) * (ut : Bmax (p := p))) ^ r := by
        have h1 : frobEnd z * ((p : Bmax (p := p)) * (ut : Bmax (p := p))) ^ r =
            frobEnd (toBmax x.1) := by
          rw [← hfrob_ut, ← map_pow, ← map_mul]
          congr 1
          dsimp only [z]
          rw [mul_assoc, ← mul_pow, Units.inv_mul, one_pow, mul_one]
        rw [h1, ← htoBmax_frob, hfrob_x, map_mul, map_pow, map_natCast, mul_pow]
        dsimp only [z]
        calc (p : Bmax (p := p)) ^ r * toBmax x.1
            = toBmax x.1 * (((ut⁻¹ : (Bmax (p := p))ˣ) : Bmax (p := p)) ^ r *
                (ut : Bmax (p := p)) ^ r) * (p : Bmax (p := p)) ^ r := by
                rw [← mul_pow, Units.inv_mul, one_pow, mul_one, mul_comm]
          _ = _ := by ring
      have hp_u : IsUnit (p : Bmax (p := p)) := by
        simpa using (BPlus.isUnit_p (p := p)).map (algebraMap BPlus (Bmax (p := p)))
      have hp_unit : IsUnit ((p : Bmax (p := p)) * (ut : Bmax (p := p))) :=
        hp_u.mul ut.isUnit
      exact (hp_unit.pow r).mul_right_cancel hmul
    -- Show `z` lies in `BdRPlus` inside `BdR`.
    have hz_bdrPlus : ∃ w : BdRPlus (p := p),
        algebraMap (BdRPlus (p := p)) (BdR (p := p)) w =
          algebraMap (Bmax (p := p)) (BdR (p := p)) z := by
      have hx_fil : x.1 ∈ Acris.fil (p := p) r := Acris.pdFil_le_fil r x.2
      rcases Ideal.mem_span_singleton.mp hx_fil with ⟨q, hq⟩
      obtain ⟨u, hu⟩ := Acris.associated_mu_tFontaine (p := p)
      have htau_unit : IsUnit (algebraMap Ainf (BdRPlus (p := p)) (tau (p := p))) := by
        rw [BdRPlus.isUnit_iff, IsScalarTower.algebraMap_apply Ainf BPlus BdRPlus,
          thetaBdR_algebraMap_BPlus, thetaBPlus_ainf]
        exact Subtype.coe_ne_coe.mpr theta_tau_ne_zero
      have ht0_bdr : Acris.toBdRPlus (Acris.tFontaine (p := p)) =
          algebraMap Ainf (BdRPlus (p := p)) (xi (p := p)) *
            (algebraMap Ainf (BdRPlus (p := p)) (tau (p := p)) *
              Acris.toBdRPlus (u : Acris (p := p))) := by
        rw [← hu, map_mul, ← xi_mul_tau, map_mul, map_mul, Acris.toBdRPlus_ofAinf,
          Acris.toBdRPlus_ofAinf, mul_assoc]
      have hv_unit : IsUnit (algebraMap Ainf (BdRPlus (p := p)) (tau (p := p)) *
          Acris.toBdRPlus (u : Acris (p := p))) :=
        htau_unit.mul (u.isUnit.map (Acris.toBdRPlus (p := p)))
      rcases (hv_unit.pow r).exists_right_inv with ⟨vinv, hvinv⟩
      refine ⟨q * vinv, ?_⟩
      have hmul_bdr : algebraMap (BdRPlus (p := p)) (BdR (p := p)) (q * vinv) *
          algebraMap (Bmax (p := p)) (BdR (p := p)) ((ut : Bmax (p := p)) ^ r) =
          algebraMap (Bmax (p := p)) (BdR (p := p)) (toBmax x.1) := by
        have hcomp : ∀ a : Acris (p := p),
            algebraMap (Bmax (p := p)) (BdR (p := p)) (toBmax a) =
              algebraMap (BdRPlus (p := p)) (BdR (p := p)) (Acris.toBdRPlus a) := fun a => by
          change algebraMap (Bmax (p := p)) (BdR (p := p))
            (algebraMap (BPlus (p := p)) (Bmax (p := p)) (Acris.toBPlus a)) =
            algebraMap (BdRPlus (p := p)) (BdR (p := p))
              (algebraMap (BPlus (p := p)) (BdRPlus (p := p)) (Acris.toBPlus a))
          rw [← IsScalarTower.algebraMap_apply BPlus Bmax BdR,
            ← IsScalarTower.algebraMap_apply BPlus BdRPlus BdR]
        rw [map_pow, show (ut : Bmax (p := p)) = toBmax (Acris.tFontaine (p := p)) from rfl,
          hcomp, hcomp, ← map_pow, ← map_mul]
        congr 1
        rw [ht0_bdr, mul_pow, hq]
        calc q * vinv * ((algebraMap Ainf (BdRPlus (p := p)) (xi (p := p))) ^ r *
              (algebraMap Ainf (BdRPlus (p := p)) (tau (p := p)) *
                Acris.toBdRPlus (u : Acris (p := p))) ^ r)
            = (algebraMap Ainf (BdRPlus (p := p)) (xi (p := p))) ^ r * q *
              ((algebraMap Ainf (BdRPlus (p := p)) (tau (p := p)) *
                Acris.toBdRPlus (u : Acris (p := p))) ^ r * vinv) := by ring
          _ = (algebraMap Ainf (BdRPlus (p := p)) (xi (p := p))) ^ r * q := by
              rw [hvinv, mul_one]
      have hunit_bdr : IsUnit (algebraMap (Bmax (p := p)) (BdR (p := p)) ((ut : Bmax (p := p)) ^ r)) :=
        (ut.isUnit.pow r).map (algebraMap Bmax BdR)
      apply hunit_bdr.mul_right_cancel
      rw [hmul_bdr, ← map_mul]
      congr 1
      dsimp only [z]
      rw [mul_assoc, ← mul_pow, Units.inv_mul, one_pow, mul_one]
    rcases hz_bdrPlus with ⟨w, hw⟩
    obtain ⟨c, hc⟩ := Bmax.exists_padic_eq_of_frobEnd_fixed_chartFree hz_frob hw.symm
    -- Write `c ∈ ℚ_[p]` as `b / p^k` with `b ∈ ℤ_[p]` and clear denominators.
    obtain ⟨k, b, hb⟩ : ∃ (k : ℕ) (b : ℤ_[p]), (p : ℚ_[p]) ^ k * c = b := by
      obtain ⟨⟨b, ⟨d, hd⟩⟩, hb⟩ := IsLocalization.surj (nonZeroDivisors ℤ_[p]) c
      have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
      have : Fact p.Prime := ⟨hp.out⟩
      obtain ⟨k, u, hu⟩ :=
        IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hd0 (PadicInt.prime_p (p := p)).irreducible
      refine ⟨k, (u⁻¹ : ℤ_[p]ˣ) * b, ?_⟩
      have h1 : algebraMap ℤ_[p] ℚ_[p] ((u : ℤ_[p]ˣ) * (p : ℤ_[p]) ^ k) * c =
          algebraMap ℤ_[p] ℚ_[p] b := by
        rw [← hu, mul_comm]
        exact hb
      have h2 := congrArg (algebraMap ℤ_[p] ℚ_[p] (u⁻¹ : ℤ_[p]ˣ) * ·) h1
      have h3 : (p : ℚ_[p]) ^ k * c = algebraMap ℤ_[p] ℚ_[p] ((u⁻¹ : ℤ_[p]ˣ) * b) := by
        rw [map_mul, ← h2]
        rw [map_mul, map_pow, map_natCast, ← mul_assoc, ← mul_assoc, ← map_mul, Units.inv_mul,
          map_one, one_mul]
      exact h3
    have htoBmax_eq : toBmax ((p : Acris (p := p)) ^ k * x.1 - b • Acris.tFontaine (p := p) ^ r) = 0 := by
      have hzx : toBmax x.1 = z * (ut : Bmax (p := p)) ^ r := by
        dsimp only [z]
        rw [mul_assoc, ← mul_pow, Units.inv_mul, one_pow, mul_one]
      have hsub_map : toBmax ((p : Acris (p := p)) ^ k * x.1 - b • Acris.tFontaine (p := p) ^ r) =
          (p : Bmax (p := p)) ^ k * toBmax x.1 - b • (toBmax (Acris.tFontaine (p := p))) ^ r := by
        have h1 : toBmax ((p : Acris (p := p)) ^ k * x.1 - b • Acris.tFontaine (p := p) ^ r) =
            toBmax ((p : Acris (p := p)) ^ k * x.1) - toBmax (b • Acris.tFontaine (p := p) ^ r) :=
          RingHom.map_sub toBmax.toRingHom _ _
        have h2 : toBmax ((p : Acris (p := p)) ^ k * x.1) = (p : Bmax (p := p)) ^ k * toBmax x.1 := by
          change toBmax.toRingHom ((p : Acris (p := p)) ^ k * x.1) = _
          rw [RingHom.map_mul, RingHom.map_pow, map_natCast]
          rfl
        have h3 : toBmax (b • Acris.tFontaine (p := p) ^ r) =
            b • (toBmax (Acris.tFontaine (p := p))) ^ r := by
          have hs : toBmax (b • Acris.tFontaine (p := p) ^ r) =
              b • toBmax (Acris.tFontaine (p := p) ^ r) :=
            LinearMap.map_smul toBmax.toLinearMap b _
          rw [hs]
          congr 1
          exact RingHom.map_pow toBmax.toRingHom _ r
        rw [h1, h2, h3]
      rw [hsub_map, hzx, ← hc]
      change (p : Bmax (p := p)) ^ k * (algebraMap ℚ_[p] (Bmax (p := p)) c * (ut : Bmax (p := p)) ^ r) -
        b • (ut : Bmax (p := p)) ^ r = 0
      rw [← mul_assoc, Algebra.smul_def,
        show algebraMap ℤ_[p] (Bmax (p := p)) b = algebraMap ℚ_[p] (Bmax (p := p)) (b : ℚ_[p]) from
          IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Bmax (p := p)) b,
        ← hb, map_mul, map_pow, map_natCast, sub_self]
    have htoAmax_eq : Acris.toAmax ((p : Acris (p := p)) ^ k * x.1 - b • Acris.tFontaine (p := p) ^ r) = 0 := by
      apply injective_Amax_BPlus
      apply injective_BPlus_Bmax
      have h0 : (algebraMap (BPlus (p := p)) (Bmax (p := p)))
          ((algebraMap (Amax (p := p)) (BPlus (p := p))) 0) = 0 := by simp
      exact htoBmax_eq.trans h0.symm
    have hfrob_diff0 : Acris.frob ((p : Acris (p := p)) ^ k * x.1 - b • Acris.tFontaine (p := p) ^ r) = 0 := by
      rw [← Amax.frobToAcris_toAmax, htoAmax_eq, map_zero]
    have hfrob_diff_pr : Acris.frob ((p : Acris (p := p)) ^ k * x.1 - b • Acris.tFontaine (p := p) ^ r) =
        (p : Acris (p := p)) ^ r * ((p : Acris (p := p)) ^ k * x.1 - b • Acris.tFontaine (p := p) ^ r) := by
      have hf1 : Acris.frob ((p : Acris (p := p)) ^ k * x.1 - b • Acris.tFontaine (p := p) ^ r) =
          (p : Acris (p := p)) ^ k * Acris.frob x.1 -
            b • (Acris.frob (Acris.tFontaine (p := p))) ^ r := by
        have h1 : Acris.frob ((p : Acris (p := p)) ^ k * x.1 - b • Acris.tFontaine (p := p) ^ r) =
            Acris.frob ((p : Acris (p := p)) ^ k * x.1) - Acris.frob (b • Acris.tFontaine (p := p) ^ r) :=
          RingHom.map_sub (Acris.frob (p := p)).toRingHom _ _
        have h2 : Acris.frob ((p : Acris (p := p)) ^ k * x.1) = (p : Acris (p := p)) ^ k * Acris.frob x.1 := by
          change (Acris.frob (p := p)).toRingHom ((p : Acris (p := p)) ^ k * x.1) = _
          rw [RingHom.map_mul, RingHom.map_pow, map_natCast]
          rfl
        have h3 : Acris.frob (b • Acris.tFontaine (p := p) ^ r) =
            b • (Acris.frob (Acris.tFontaine (p := p))) ^ r := by
          have hs : Acris.frob (b • Acris.tFontaine (p := p) ^ r) =
              b • Acris.frob (Acris.tFontaine (p := p) ^ r) :=
            LinearMap.map_smul (Acris.frob (p := p)).toLinearMap b _
          rw [hs]
          congr 1
          exact RingHom.map_pow (Acris.frob (p := p)).toRingHom _ r
        rw [h1, h2, h3]
      rw [hf1, hfrob_x, Acris.frob_tFontaine, mul_pow, Algebra.smul_def, Algebra.smul_def]
      ring
    have hdiff0 : (p : Acris (p := p)) ^ k * x.1 - b • Acris.tFontaine (p := p) ^ r = 0 := by
      apply Acris.p_pow_regular (p := p) r
      change (p : Acris (p := p)) ^ r * ((p : Acris (p := p)) ^ k * x.1 - b • Acris.tFontaine (p := p) ^ r) =
        (p : Acris (p := p)) ^ r * 0
      rw [← hfrob_diff_pr, hfrob_diff0, mul_zero]
    have hpk_eq : (p : Acris (p := p)) ^ k * x.1 = b • Acris.tFontaine (p := p) ^ r :=
      sub_eq_zero.mp hdiff0
    have hpk_dvd : (p : ℤ_[p]) ^ k ∣ b := by
      rw [← AcrisMod.smul_tFontaine_pow_eq_zero_iff hr k b]
      rw [← AcrisMod.mk_smul, ← hpk_eq]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨x.1, rfl⟩)
    rcases hpk_dvd with ⟨b', rfl⟩
    refine ⟨b', ?_⟩
    apply Acris.p_pow_regular (p := p) k
    have hpk_smul : (p : Acris (p := p)) ^ k * (b' • Acris.tFontaine (p := p) ^ r) =
        ((p : ℤ_[p]) ^ k) • (b' • Acris.tFontaine (p := p) ^ r) := by
      rw [Algebra.smul_def ((p : ℤ_[p]) ^ k),
        RingHom.map_pow (algebraMap ℤ_[p] (Acris (p := p))), map_natCast]
    calc (p : Acris (p := p)) ^ k * (b' • Acris.tFontaine (p := p) ^ r)
        = ((p : ℤ_[p]) ^ k) • (b' • Acris.tFontaine (p := p) ^ r) := hpk_smul
      _ = ((p : ℤ_[p]) ^ k * b') • Acris.tFontaine (p := p) ^ r := (mul_smul _ _ _).symm
      _ = (p : Acris (p := p)) ^ k * x.1 := hpk_eq.symm
  · rintro ⟨b, hb⟩
    have hsub : x = b • ⟨Acris.tFontaine (p := p) ^ r, Acris.tFontaine_pow_mem_pdFil r⟩ :=
      Subtype.ext hb.symm
    rw [hsub, LinearMap.map_smul (Acris.divFrob r (Nat.le_of_lt hr)),
      Acris.divFrob_tFontaine_pow r (Nat.le_of_lt hr)]
    rfl

set_option maxHeartbeats 600000 in
/-- **Fundamental Kernel Theorem on `A_cris / p^n` for all `0 ≤ r < p - 1` and all `n : ℕ`**:
`{ y ∈ Fil^r (A_cris / p^n) | φ_r(y) = y } = (ℤ_[p] / p^n) • t₀^r`. -/
theorem AcrisMod.ker_divFrob_sub_id (n r : ℕ) (hr : r < p - 1)
    (y : (AcrisMod.fil (p := p) n r).restrictScalars ℤ_[p]) :
    AcrisMod.divFrob n r (Nat.le_of_lt hr) y = y.1 ↔
      ∃ b : ℤ_[p], b • AcrisMod.mk n (Acris.tFontaine (p := p) ^ r) = y.1 := by
  constructor
  · intro hy
    obtain ⟨x₀, hx₀_pd, hx₀_mk⟩ := (AcrisMod.mem_fil_iff n r y.1).mp y.2
    set d : Acris (p := p) := Acris.divFrob r (Nat.le_of_lt hr) ⟨x₀, hx₀_pd⟩ - x₀ with hd_def
    have hsub0 : AcrisMod.mk n d = 0 := by
      have h1 : AcrisMod.divFrob n r (Nat.le_of_lt hr)
          ⟨AcrisMod.mk n x₀, Ideal.mem_map_of_mem _ hx₀_pd⟩ = AcrisMod.mk n x₀ := by
        have hsub : (⟨AcrisMod.mk n x₀, Ideal.mem_map_of_mem _ hx₀_pd⟩ :
            (AcrisMod.fil (p := p) n r).restrictScalars ℤ_[p]) = y := Subtype.ext hx₀_mk
        rw [hsub, hy, hx₀_mk]
      have h1' := AcrisMod.divFrob_mk n r (Nat.le_of_lt hr) ⟨x₀, hx₀_pd⟩
      rw [h1'] at h1
      rw [hd_def,
        show AcrisMod.mk n (Acris.divFrob r (Nat.le_of_lt hr) ⟨x₀, hx₀_pd⟩ - x₀) =
          AcrisMod.mk n (Acris.divFrob r (Nat.le_of_lt hr) ⟨x₀, hx₀_pd⟩) - AcrisMod.mk n x₀ from
          RingHom.map_sub (AcrisMod.mk (p := p) n).toRingHom _ _, h1, sub_self]
    have hmem : d ∈ Ideal.span {(p : Acris (p := p)) ^ n} :=
      Ideal.Quotient.eq_zero_iff_mem.mp (by simpa [AcrisMod.mk] using hsub0)
    rcases Ideal.mem_span_singleton.mp hmem with ⟨w, hw⟩
    rw [hd_def] at hw
    obtain ⟨z, hz⟩ := Acris.exists_divFrob_sub_self_eq r hr w
    let x : Acris.pdFil (p := p) r := ⟨x₀, hx₀_pd⟩ - ((p : ℤ_[p]) ^ n) • z
    have hz_val : (((p : ℤ_[p]) ^ n) • z).1 = (p : Acris (p := p)) ^ n * z.1 := by
      change ((p : ℤ_[p]) ^ n) • z.1 = _
      rw [Algebra.smul_def, map_pow, map_natCast]
    have hx_val : x.1 = x₀ - (p : Acris (p := p)) ^ n * z.1 := by
      change x₀ - (((p : ℤ_[p]) ^ n) • z).1 = _
      rw [hz_val]
    have hx_fix : Acris.divFrob r (Nat.le_of_lt hr) x = x.1 := by
      apply Acris.p_pow_regular (p := p) r
      change (p : Acris (p := p)) ^ r * Acris.divFrob r (Nat.le_of_lt hr) x =
        (p : Acris (p := p)) ^ r * x.1
      rw [Acris.p_pow_mul_divFrob, hx_val]
      have hf1 : Acris.frob (x₀ - (p : Acris (p := p)) ^ n * z.1) =
          Acris.frob x₀ - (p : Acris (p := p)) ^ n * Acris.frob z.1 := by
        have h1 : Acris.frob (x₀ - (p : Acris (p := p)) ^ n * z.1) =
            Acris.frob x₀ - Acris.frob ((p : Acris (p := p)) ^ n * z.1) :=
          RingHom.map_sub (Acris.frob (p := p)).toRingHom _ _
        have h2 : Acris.frob ((p : Acris (p := p)) ^ n * z.1) =
            (p : Acris (p := p)) ^ n * Acris.frob z.1 := by
          change (Acris.frob (p := p)).toRingHom ((p : Acris (p := p)) ^ n * z.1) = _
          rw [RingHom.map_mul, RingHom.map_pow, map_natCast]
          rfl
        rw [h1, h2]
      rw [hf1,
        ← Acris.p_pow_mul_divFrob r (Nat.le_of_lt hr) ⟨x₀, hx₀_pd⟩,
        ← Acris.p_pow_mul_divFrob r (Nat.le_of_lt hr) z]
      linear_combination (p : Acris (p := p)) ^ r * (hw - (p : Acris (p := p)) ^ n * hz)
    obtain ⟨b, hb⟩ := (Acris.ker_divFrob_sub_id r hr x).mp hx_fix
    refine ⟨b, ?_⟩
    have hpnz : AcrisMod.mk n ((p : Acris (p := p)) ^ n * z.1) = 0 := by
      rw [AcrisMod.mk, Ideal.Quotient.mkₐ_eq_mk]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨z.1, rfl⟩)
    calc b • AcrisMod.mk n (Acris.tFontaine (p := p) ^ r)
        = AcrisMod.mk n (b • Acris.tFontaine (p := p) ^ r) := (AcrisMod.mk_smul n b _).symm
      _ = AcrisMod.mk n x.1 := congrArg (AcrisMod.mk n) hb
      _ = AcrisMod.mk n (x₀ - (p : Acris (p := p)) ^ n * z.1) := congrArg (AcrisMod.mk n) hx_val
      _ = AcrisMod.mk n x₀ - AcrisMod.mk n ((p : Acris (p := p)) ^ n * z.1) :=
          RingHom.map_sub (AcrisMod.mk (p := p) n).toRingHom _ _
      _ = y.1 := by rw [hpnz, sub_zero, hx₀_mk]
  · rintro ⟨b, hb⟩
    have hmem : b • AcrisMod.mk n (Acris.tFontaine (p := p) ^ r) =
        AcrisMod.mk n (b • Acris.tFontaine (p := p) ^ r) := (AcrisMod.mk_smul n b _).symm
    have hpd : b • Acris.tFontaine (p := p) ^ r ∈ Acris.pdFil (p := p) r := by
      rw [Algebra.smul_def]
      exact Ideal.mul_mem_left _ _ (Acris.tFontaine_pow_mem_pdFil r)
    have hsub : y = ⟨AcrisMod.mk n (b • Acris.tFontaine (p := p) ^ r),
        Ideal.mem_map_of_mem _ hpd⟩ := Subtype.ext (hb.symm.trans hmem)
    have hmk := AcrisMod.divFrob_mk n r (Nat.le_of_lt hr) ⟨b • Acris.tFontaine (p := p) ^ r, hpd⟩
    rw [hsub, hmk]
    have hdiv : Acris.divFrob r (Nat.le_of_lt hr) ⟨b • Acris.tFontaine (p := p) ^ r, hpd⟩ =
        b • Acris.tFontaine (p := p) ^ r := by
      have h1 := (Acris.ker_divFrob_sub_id r hr ⟨b • Acris.tFontaine (p := p) ^ r, hpd⟩).mpr ⟨b, rfl⟩
      exact h1
    rw [hdiv]

/-- **Rank-1 Integral Realization Isomorphism**:
`T_cris^*(rankOne ℤ_[p] id p r hr, A_cris) ≃ₗ[ℤ_[p]] ℤ_[p]` (`0 ≤ r < p - 1`),
`Gp p`-equivariantly with respect to `χ ^ r`. -/
noncomputable def TcrisHom.equivCyclotomicAcris (r : ℕ) (hr : r < p - 1) :
    TcrisHom (FLModule.rankOne ℤ_[p] (RingHom.id ℤ_[p]) p r hr) (AcrisPeriodTarget (p := p)) ≃ₗ[ℤ_[p]]
      ℤ_[p] := by
  let f : ℤ_[p] →ₗ[ℤ_[p]]
      TcrisHom (FLModule.rankOne ℤ_[p] (RingHom.id ℤ_[p]) p r hr) (AcrisPeriodTarget (p := p)) :=
    { toFun := fun b =>
        (TcrisHom.equivRankOne (AcrisPeriodTarget (p := p)) r hr).symm
          ⟨⟨b • Acris.tFontaine (p := p) ^ r, by
            change b • Acris.tFontaine (p := p) ^ r ∈ Acris.pdFil (p := p) r
            rw [Algebra.smul_def]
            exact Ideal.mul_mem_left _ _ (Acris.tFontaine_pow_mem_pdFil r)⟩, by
            change Acris.divFrob r (Nat.le_of_lt hr) ⟨b • Acris.tFontaine (p := p) ^ r, _⟩ =
              b • Acris.tFontaine (p := p) ^ r
            exact (Acris.ker_divFrob_sub_id r hr _).mpr ⟨b, rfl⟩⟩
      map_add' := fun b₁ b₂ => by
        ext a
        change a • ((b₁ + b₂) • Acris.tFontaine (p := p) ^ r) =
          a • (b₁ • Acris.tFontaine (p := p) ^ r) + a • (b₂ • Acris.tFontaine (p := p) ^ r)
        rw [add_smul, smul_add]
      map_smul' := fun c b => by
        ext a
        change a • ((c * b) • Acris.tFontaine (p := p) ^ r) =
          c • (a • (b • Acris.tFontaine (p := p) ^ r))
        rw [mul_smul, smul_comm] }
  have hbij : Function.Bijective f := by
    constructor
    · intro b₁ b₂ h
      have hval := congrArg (fun g => g.toLinearMap 1) h
      have hval' : b₁ • Acris.tFontaine (p := p) ^ r = b₂ • Acris.tFontaine (p := p) ^ r := by
        change (1 : ℤ_[p]) • (b₁ • Acris.tFontaine (p := p) ^ r) =
          (1 : ℤ_[p]) • (b₂ • Acris.tFontaine (p := p) ^ r) at hval
        rwa [one_smul, one_smul] at hval
      have hsub : (b₁ - b₂) • Acris.tFontaine (p := p) ^ r = 0 := by
        rw [sub_smul, hval', sub_self]
      have hdiv : ∀ n : ℕ, (p : ℤ_[p]) ^ n ∣ (b₁ - b₂) := fun n => by
        rw [← AcrisMod.smul_tFontaine_pow_eq_zero_iff hr n (b₁ - b₂),
          ← AcrisMod.mk_smul, hsub]
        exact RingHom.map_zero (AcrisMod.mk (p := p) n).toRingHom
      have : Fact p.Prime := ⟨hp.out⟩
      have h0 : b₁ - b₂ = 0 := by
        by_contra hne
        obtain ⟨k, u, hu⟩ :=
          IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hne (PadicInt.prime_p (p := p)).irreducible
        obtain ⟨c, hc⟩ := hdiv (k + 1)
        have h1 : (p : ℤ_[p]) ^ k * ((u : ℤ_[p]) - (p : ℤ_[p]) * c) = 0 := by
          have : (u : ℤ_[p]) * (p : ℤ_[p]) ^ k = (p : ℤ_[p]) ^ (k + 1) * c := hu.symm.trans hc
          rw [_root_.pow_succ'] at this
          linear_combination this
        have h2 : (u : ℤ_[p]) = (p : ℤ_[p]) * c := by
          have hpk : (p : ℤ_[p]) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hp.out.ne_zero)
          exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hpk)
        have hp_unit : IsUnit (p : ℤ_[p]) := isUnit_of_mul_isUnit_left (h2 ▸ u.isUnit)
        exact (PadicInt.prime_p (p := p)).not_isUnit hp_unit
      exact sub_eq_zero.mp h0
    · intro g
      let y := TcrisHom.equivRankOne (AcrisPeriodTarget (p := p)) r hr g
      obtain ⟨b, hb⟩ := (Acris.ker_divFrob_sub_id r hr ⟨y.1.1, y.1.2⟩).mp y.2
      refine ⟨b, ?_⟩
      ext a
      have h1 : g.toLinearMap a = a • g.toLinearMap 1 := by
        rw [← map_smul, smul_eq_mul, mul_one]
      rw [h1]
      change a • (b • Acris.tFontaine (p := p) ^ r) = a • y.1.1
      exact congrArg (a • ·) hb
  exact (LinearEquiv.ofBijective f hbij).symm

lemma TcrisHom.equivCyclotomicAcris_symm_apply (r : ℕ) (hr : r < p - 1) (b a : ℤ_[p]) :
    ((TcrisHom.equivCyclotomicAcris r hr).symm b).toLinearMap a =
      a • (b • Acris.tFontaine (p := p) ^ r) := rfl

lemma TcrisHom.equivCyclotomicAcris_galAct (r : ℕ) (hr : r < p - 1) (g : Gp p)
    (φ : TcrisHom (FLModule.rankOne ℤ_[p] (RingHom.id ℤ_[p]) p r hr) (AcrisPeriodTarget (p := p))) :
    TcrisHom.equivCyclotomicAcris r hr (TcrisHom.galAction _ _ g φ) =
      ((cyclotomicGp g : ℤ_[p]) ^ r) • TcrisHom.equivCyclotomicAcris r hr φ := by
  apply (TcrisHom.equivCyclotomicAcris r hr).symm.injective
  rw [LinearEquiv.symm_apply_apply, map_smul]
  set b := TcrisHom.equivCyclotomicAcris r hr φ
  have hφ : φ = (TcrisHom.equivCyclotomicAcris r hr).symm b :=
    ((TcrisHom.equivCyclotomicAcris r hr).symm_apply_apply φ).symm
  rw [hφ]
  ext a
  change Acris.galAct g (((TcrisHom.equivCyclotomicAcris r hr).symm b).toLinearMap a) =
    ((cyclotomicGp g : ℤ_[p]) ^ r) • (((TcrisHom.equivCyclotomicAcris r hr).symm b).toLinearMap a)
  rw [TcrisHom.equivCyclotomicAcris_symm_apply]
  have hsmul : ∀ (c : ℤ_[p]) (x : Acris (p := p)),
      Acris.galAct g (c • x) = c • Acris.galAct g x :=
    fun c x => LinearMap.map_smul (Acris.galAct (p := p) g).toLinearMap c x
  rw [hsmul, hsmul, Acris.galAct_tFontaine_pow, smul_comm b, smul_comm a]
  rfl

/-- **Rank-1 Torsion Realization Isomorphism**:
`T_cris^*(rankOne ℤ_[p] id p r hr, A_cris / p^n) ≃ₗ[ℤ_[p]] QuotSpan (p^n)` (`0 ≤ r < p - 1`),
`Gp p`-equivariantly with respect to `χ ^ r`. -/
noncomputable def TcrisHom.equivCyclotomicAcrisMod (n r : ℕ) (hr : r < p - 1) :
    TcrisHom (FLModule.rankOne ℤ_[p] (RingHom.id ℤ_[p]) p r hr) (AcrisModPeriodTarget (p := p) n) ≃ₗ[ℤ_[p]]
      QuotSpan ((p : ℤ_[p]) ^ n) := by
  let f₀ : ℤ_[p] →ₗ[ℤ_[p]]
      TcrisHom (FLModule.rankOne ℤ_[p] (RingHom.id ℤ_[p]) p r hr) (AcrisModPeriodTarget (p := p) n) :=
    { toFun := fun b =>
        (TcrisHom.equivRankOne (AcrisModPeriodTarget (p := p) n) r hr).symm
          ⟨⟨b • AcrisMod.mk n (Acris.tFontaine (p := p) ^ r), by
            change b • AcrisMod.mk n (Acris.tFontaine (p := p) ^ r) ∈ AcrisMod.fil (p := p) n r
            rw [← AcrisMod.mk_smul]
            refine Ideal.mem_map_of_mem _ ?_
            rw [Algebra.smul_def]
            exact Ideal.mul_mem_left _ _ (Acris.tFontaine_pow_mem_pdFil r)⟩, by
            change AcrisMod.divFrob n r (Nat.le_of_lt hr)
                ⟨b • AcrisMod.mk n (Acris.tFontaine (p := p) ^ r), _⟩ =
              b • AcrisMod.mk n (Acris.tFontaine (p := p) ^ r)
            exact (AcrisMod.ker_divFrob_sub_id n r hr _).mpr ⟨b, rfl⟩⟩
      map_add' := fun b₁ b₂ => by
        ext a
        change a • ((b₁ + b₂) • AcrisMod.mk n (Acris.tFontaine (p := p) ^ r)) =
          a • (b₁ • AcrisMod.mk n (Acris.tFontaine (p := p) ^ r)) +
            a • (b₂ • AcrisMod.mk n (Acris.tFontaine (p := p) ^ r))
        rw [add_smul, smul_add]
      map_smul' := fun c b => by
        ext a
        change a • ((c * b) • AcrisMod.mk n (Acris.tFontaine (p := p) ^ r)) =
          c • (a • (b • AcrisMod.mk n (Acris.tFontaine (p := p) ^ r)))
        rw [mul_smul, smul_comm] }
  have hker : Ideal.span {(p : ℤ_[p]) ^ n} ≤ LinearMap.ker f₀ := by
    intro b hb
    rw [LinearMap.mem_ker]
    have hdvd : (p : ℤ_[p]) ^ n ∣ b := Ideal.mem_span_singleton.mp hb
    have h0 : b • AcrisMod.mk n (Acris.tFontaine (p := p) ^ r) = 0 :=
      (AcrisMod.smul_tFontaine_pow_eq_zero_iff hr n b).mpr hdvd
    ext a
    change a • (b • AcrisMod.mk n (Acris.tFontaine (p := p) ^ r)) = 0
    rw [h0, smul_zero]
  let f : QuotSpan ((p : ℤ_[p]) ^ n) →ₗ[ℤ_[p]]
      TcrisHom (FLModule.rankOne ℤ_[p] (RingHom.id ℤ_[p]) p r hr) (AcrisModPeriodTarget (p := p) n) :=
    Submodule.liftQ (Ideal.span {(p : ℤ_[p]) ^ n}) f₀ hker
  have hbij : Function.Bijective f := by
    constructor
    · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro q hq
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      have h0 : f₀ b = 0 := LinearMap.mem_ker.mp hq
      have hval := congrArg (fun g => g.toLinearMap 1) h0
      have hval' : b • AcrisMod.mk n (Acris.tFontaine (p := p) ^ r) = 0 := by
        change (1 : ℤ_[p]) • (b • AcrisMod.mk n (Acris.tFontaine (p := p) ^ r)) = 0 at hval
        rwa [one_smul] at hval
      have hdvd : (p : ℤ_[p]) ^ n ∣ b := (AcrisMod.smul_tFontaine_pow_eq_zero_iff hr n b).mp hval'
      rw [Submodule.mem_bot]
      exact (Submodule.Quotient.mk_eq_zero _).mpr (Ideal.mem_span_singleton.mpr hdvd)
    · intro g
      let y := TcrisHom.equivRankOne (AcrisModPeriodTarget (p := p) n) r hr g
      obtain ⟨b, hb⟩ := (AcrisMod.ker_divFrob_sub_id n r hr y.1).mp y.2
      refine ⟨Submodule.Quotient.mk b, ?_⟩
      ext a
      have h1 : g.toLinearMap a = a • g.toLinearMap 1 := by
        rw [← map_smul, smul_eq_mul, mul_one]
      rw [h1]
      change a • (b • AcrisMod.mk n (Acris.tFontaine (p := p) ^ r)) = a • y.1.1
      exact congrArg (a • ·) hb
  exact (LinearEquiv.ofBijective f hbij).symm

lemma TcrisHom.equivCyclotomicAcrisMod_symm_mk_apply (n r : ℕ) (hr : r < p - 1) (b a : ℤ_[p]) :
    ((TcrisHom.equivCyclotomicAcrisMod n r hr).symm (Submodule.Quotient.mk b)).toLinearMap a =
      a • (b • AcrisMod.mk n (Acris.tFontaine (p := p) ^ r)) := rfl

lemma TcrisHom.equivCyclotomicAcrisMod_galAct (n r : ℕ) (hr : r < p - 1) (g : Gp p)
    (φ : TcrisHom (FLModule.rankOne ℤ_[p] (RingHom.id ℤ_[p]) p r hr) (AcrisModPeriodTarget (p := p) n)) :
    TcrisHom.equivCyclotomicAcrisMod n r hr (TcrisHom.galAction _ _ g φ) =
      ((cyclotomicGp g : ℤ_[p]) ^ r) • TcrisHom.equivCyclotomicAcrisMod n r hr φ := by
  apply (TcrisHom.equivCyclotomicAcrisMod n r hr).symm.injective
  rw [LinearEquiv.symm_apply_apply, map_smul]
  set q := TcrisHom.equivCyclotomicAcrisMod n r hr φ
  have hφ : φ = (TcrisHom.equivCyclotomicAcrisMod n r hr).symm q :=
    ((TcrisHom.equivCyclotomicAcrisMod n r hr).symm_apply_apply φ).symm
  obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ q
  rw [hφ, ← hb]
  ext a
  change AcrisMod.galAct n g
      (((TcrisHom.equivCyclotomicAcrisMod n r hr).symm (Submodule.Quotient.mk b)).toLinearMap a) =
    ((cyclotomicGp g : ℤ_[p]) ^ r) •
      (((TcrisHom.equivCyclotomicAcrisMod n r hr).symm (Submodule.Quotient.mk b)).toLinearMap a)
  rw [TcrisHom.equivCyclotomicAcrisMod_symm_mk_apply]
  have hsmul : ∀ (c : ℤ_[p]) (x : AcrisMod (p := p) n),
      AcrisMod.galAct n g (c • x) = c • AcrisMod.galAct n g x :=
    fun c x => LinearMap.map_smul (AcrisMod.galAct (p := p) n g).toLinearMap c x
  rw [hsmul, hsmul, AcrisMod.galAct_mk, Acris.galAct_tFontaine_pow, AcrisMod.mk_smul,
    smul_comm b, smul_comm a]
  rfl

end FundamentalKernel

/-! ### Section 4: Integral & Torsion Dual Functor `D_cris^*(T) = Hom_Γ(T, P)` and Adjunction Unit -/

section DualFunctor

/-- A pre-Fontaine–Laffaille module over `(R, σ, p)`: a decreasingly filtered `R`-module
with divided Frobenius operators `divFrob r : fil r →ₛₗ[σ] Carrier` for `r ≤ p - 1`
satisfying `divFrob_succ`, without yet imposing `fil (p - 1) = ⊥` or image generation. -/
structure PreFLModule (R : Type*) [CommRing R] (σ : R →+* R) (p : ℕ) where
  Carrier : Type*
  [addCommGroup : AddCommGroup Carrier]
  [module : Module R Carrier]
  fil : ℕ → Submodule R Carrier
  fil_zero : fil 0 = ⊤
  fil_antitone : Antitone fil
  divFrob : ∀ (r : ℕ), r ≤ p - 1 → fil r →ₛₗ[σ] Carrier
  divFrob_succ : ∀ (r : ℕ) (hr : r + 1 ≤ p - 1) (x : fil (r + 1)),
    divFrob r (Nat.le_of_succ_le hr) ⟨x.1, fil_antitone (Nat.le_succ r) x.2⟩ =
      p • divFrob (r + 1) hr x

attribute [instance] PreFLModule.addCommGroup PreFLModule.module

/-- Morphism of pre-Fontaine–Laffaille modules: a filtered `R`-linear map commuting with
every `divFrob r` (`r ≤ p - 1`). -/
structure PreFLModule.Hom {R : Type*} [CommRing R] {σ : R →+* R} {p : ℕ}
    (A B : PreFLModule R σ p) where
  toLinearMap : A.Carrier →ₗ[R] B.Carrier
  map_fil : ∀ (r : ℕ), r ≤ p - 1 → Submodule.map toLinearMap (A.fil r) ≤ B.fil r
  comm_divFrob : ∀ (r : ℕ) (hr : r ≤ p - 1) (x : A.fil r),
    toLinearMap (A.divFrob r hr x) =
      B.divFrob r hr ⟨toLinearMap x.1, map_fil r hr ⟨x.1, x.2, rfl⟩⟩

@[ext]
lemma PreFLModule.Hom.ext {R : Type*} [CommRing R] {σ : R →+* R} {p : ℕ}
    {A B : PreFLModule R σ p} {f g : PreFLModule.Hom A B}
    (h : ∀ x, f.toLinearMap x = g.toLinearMap x) : f = g := by
  cases f; cases g
  congr
  exact LinearMap.ext h

/-- Forgetful map from `FLModule` to `PreFLModule`. -/
def FLModule.toPreFLModule {R : Type*} [CommRing R] {σ : R →+* R} {p : ℕ}
    (M : FLModule R σ p) : PreFLModule R σ p where
  Carrier := M.Carrier
  fil := M.fil
  fil_zero := M.fil_zero
  fil_antitone := M.fil_antitone
  divFrob r _ := M.divFrob r
  divFrob_succ r _ x := M.divFrob_succ r x

/-- Filtered, divided-Frobenius-compatible maps from a `PreFLModule` into a period target `P`. -/
structure PreTcrisHom {R : Type*} [CommRing R] {σ : R →+* R} {p : ℕ} {G : Type*} [Group G]
    (M : PreFLModule R σ p) (P : FLPeriodTarget R σ p G) where
  toLinearMap : M.Carrier →ₗ[R] P.Carrier
  map_fil : ∀ (r : ℕ), r ≤ p - 1 → Submodule.map toLinearMap (M.fil r) ≤ P.fil r
  comm_divFrob : ∀ (r : ℕ) (hr : r ≤ p - 1) (x : M.fil r),
    toLinearMap (M.divFrob r hr x) =
      P.divFrob r hr ⟨toLinearMap x.1, map_fil r hr ⟨x.1, x.2, rfl⟩⟩

@[ext]
lemma PreTcrisHom.ext {R : Type*} [CommRing R] {σ : R →+* R} {p : ℕ} {G : Type*} [Group G]
    {M : PreFLModule R σ p} {P : FLPeriodTarget R σ p G} {f₁ f₂ : PreTcrisHom M P}
    (h : ∀ x, f₁.toLinearMap x = f₂.toLinearMap x) : f₁ = f₂ := by
  cases f₁; cases f₂
  congr
  exact LinearMap.ext h

instance PreTcrisHom.instZero {R : Type*} [CommRing R] {σ : R →+* R} {p : ℕ}
    {G : Type*} [Group G] (M : PreFLModule R σ p) (P : FLPeriodTarget R σ p G) :
    Zero (PreTcrisHom M P) where
  zero :=
    { toLinearMap := 0
      map_fil := fun _ _ => by simp
      comm_divFrob := fun r hr _ => (map_zero (P.divFrob r hr)).symm }

instance PreTcrisHom.instAdd {R : Type*} [CommRing R] {σ : R →+* R} {p : ℕ}
    {G : Type*} [Group G] (M : PreFLModule R σ p) (P : FLPeriodTarget R σ p G) :
    Add (PreTcrisHom M P) where
  add f₁ f₂ :=
    { toLinearMap := f₁.toLinearMap + f₂.toLinearMap
      map_fil := fun r hr => by
        rintro _ ⟨x, hx, rfl⟩
        exact Submodule.add_mem _ (f₁.map_fil r hr ⟨x, hx, rfl⟩) (f₂.map_fil r hr ⟨x, hx, rfl⟩)
      comm_divFrob := fun r hr x => by
        have h1 : f₁.toLinearMap x.1 ∈ P.fil r := f₁.map_fil r hr ⟨x.1, x.2, rfl⟩
        have h2 : f₂.toLinearMap x.1 ∈ P.fil r := f₂.map_fil r hr ⟨x.1, x.2, rfl⟩
        change f₁.toLinearMap (M.divFrob r hr x) + f₂.toLinearMap (M.divFrob r hr x) =
          P.divFrob r hr (⟨f₁.toLinearMap x.1, h1⟩ + ⟨f₂.toLinearMap x.1, h2⟩)
        rw [map_add, f₁.comm_divFrob, f₂.comm_divFrob] }

instance PreTcrisHom.instNeg {R : Type*} [CommRing R] {σ : R →+* R} {p : ℕ}
    {G : Type*} [Group G] (M : PreFLModule R σ p) (P : FLPeriodTarget R σ p G) :
    Neg (PreTcrisHom M P) where
  neg f :=
    { toLinearMap := -f.toLinearMap
      map_fil := fun r hr => by
        rintro _ ⟨x, hx, rfl⟩
        exact Submodule.neg_mem _ (f.map_fil r hr ⟨x, hx, rfl⟩)
      comm_divFrob := fun r hr x => by
        have h1 : f.toLinearMap x.1 ∈ P.fil r := f.map_fil r hr ⟨x.1, x.2, rfl⟩
        change -(f.toLinearMap (M.divFrob r hr x)) = P.divFrob r hr (-⟨f.toLinearMap x.1, h1⟩)
        rw [map_neg, f.comm_divFrob] }

instance PreTcrisHom.instAddCommGroup {R : Type*} [CommRing R] {σ : R →+* R} {p : ℕ}
    {G : Type*} [Group G] (M : PreFLModule R σ p) (P : FLPeriodTarget R σ p G) :
    AddCommGroup (PreTcrisHom M P) where
  add_assoc _ _ _ := PreTcrisHom.ext fun _ => add_assoc _ _ _
  zero_add _ := PreTcrisHom.ext fun _ => zero_add _
  add_zero _ := PreTcrisHom.ext fun _ => add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := PreTcrisHom.ext fun _ => neg_add_cancel _
  add_comm _ _ := PreTcrisHom.ext fun _ => add_comm _ _

instance PreTcrisHom.instModuleId {R : Type*} [CommRing R] {p : ℕ} {G : Type*} [Group G]
    (M : PreFLModule R (RingHom.id R) p) (P : FLPeriodTarget R (RingHom.id R) p G) :
    Module R (PreTcrisHom M P) where
  smul c f :=
    { toLinearMap := c • f.toLinearMap
      map_fil := fun r hr => by
        rintro _ ⟨x, hx, rfl⟩
        exact Submodule.smul_mem _ c (f.map_fil r hr ⟨x, hx, rfl⟩)
      comm_divFrob := fun r hr x => by
        have h1 : f.toLinearMap x.1 ∈ P.fil r := f.map_fil r hr ⟨x.1, x.2, rfl⟩
        change c • f.toLinearMap (M.divFrob r hr x) = P.divFrob r hr (c • ⟨f.toLinearMap x.1, h1⟩)
        rw [map_smul, f.comm_divFrob] }
  one_smul _ := PreTcrisHom.ext fun _ => one_smul _ _
  mul_smul _ _ _ := PreTcrisHom.ext fun _ => mul_smul _ _ _
  smul_zero _ := PreTcrisHom.ext fun _ => smul_zero _
  smul_add _ _ _ := PreTcrisHom.ext fun _ => smul_add _ _ _
  add_smul _ _ _ := PreTcrisHom.ext fun _ => add_smul _ _ _
  zero_smul _ := PreTcrisHom.ext fun _ => zero_smul R _

/-- `G`-action on `PreTcrisHom M P`. -/
def PreTcrisHom.galAction {R : Type*} [CommRing R] {σ : R →+* R} {p : ℕ} {G : Type*} [Group G]
    (M : PreFLModule R σ p) (P : FLPeriodTarget R σ p G) (g : G) (f : PreTcrisHom M P) :
    PreTcrisHom M P where
  toLinearMap := (P.galAct g).comp f.toLinearMap
  map_fil r hr := by
    rintro _ ⟨x, hx, rfl⟩
    exact P.galAct_fil g r (f.map_fil r hr ⟨x, hx, rfl⟩)
  comm_divFrob r hr x := by
    change P.galAct g (f.toLinearMap (M.divFrob r hr x)) =
      P.divFrob r hr ⟨P.galAct g (f.toLinearMap x.1), _⟩
    rw [f.comm_divFrob r hr x, P.galAct_divFrob]

/-- Contravariant functoriality on `PreTcrisHom`. -/
def PreTcrisHom.map {R : Type*} [CommRing R] {p : ℕ} {G : Type*} [Group G]
    {M N : PreFLModule R (RingHom.id R) p} (P : FLPeriodTarget R (RingHom.id R) p G)
    (u : PreFLModule.Hom M N) :
    PreTcrisHom N P →ₗ[R] PreTcrisHom M P where
  toFun f :=
    { toLinearMap := f.toLinearMap.comp u.toLinearMap
      map_fil := fun r hr => by
        rw [Submodule.map_comp]
        exact (Submodule.map_mono (u.map_fil r hr)).trans (f.map_fil r hr)
      comm_divFrob := fun r hr x => by
        change f.toLinearMap (u.toLinearMap (M.divFrob r hr x)) =
          P.divFrob r hr ⟨f.toLinearMap (u.toLinearMap x.1), _⟩
        rw [u.comm_divFrob r hr x, f.comm_divFrob r hr] }
  map_add' _ _ := PreTcrisHom.ext fun _ => rfl
  map_smul' _ _ := PreTcrisHom.ext fun _ => rfl

section DcrisHomDef

variable {R : Type*} [CommRing R] {p : ℕ} {G : Type*} [Group G]
  {T : Type*} [AddCommGroup T] [Module R T]

/-- The `R`-submodule `Hom_{R[G]}(T, P)` of `G`-equivariant `R`-linear maps from a
representation `ρ` on `T` into a period target `P`. -/
def DcrisHom.submodule (ρ : Representation R G T)
    (P : FLPeriodTarget R (RingHom.id R) p G) : Submodule R (T →ₗ[R] P.Carrier) where
  carrier := {f : T →ₗ[R] P.Carrier | ∀ (g : G) (x : T), f (ρ g x) = P.galAct g (f x)}
  add_mem' {f₁ f₂} h₁ h₂ g x := by
    simp only [LinearMap.add_apply, h₁ g x, h₂ g x, map_add]
  zero_mem' g x := by simp
  smul_mem' c {f} hf g x := by
    simp only [LinearMap.smul_apply, hf g x, map_smul]

/-- **Integral/Torsion Dual Functor `D_cris^*(T) = Hom_{R[G]}(T, P)`** equipped with its
decreasing filtration `Fil^r D_cris^*(T) = {f | ∀ x, f x ∈ Fil^r P}` and divided Frobenius
operators `Φ^r f = φ_r ∘ f` (`r ≤ p - 1`). -/
def DcrisHom.preFL (ρ : Representation R G T)
    (P : FLPeriodTarget R (RingHom.id R) p G) : PreFLModule R (RingHom.id R) p where
  Carrier := DcrisHom.submodule ρ P
  fil r :=
    { carrier := {f : DcrisHom.submodule ρ P | ∀ x : T, f.1 x ∈ P.fil r}
      add_mem' := fun {f₁ f₂} h₁ h₂ x => Submodule.add_mem _ (h₁ x) (h₂ x)
      zero_mem' := fun _ => Submodule.zero_mem _
      smul_mem' := fun c {f} hf x => Submodule.smul_mem _ c (hf x) }
  fil_zero := by
    ext f
    simp only [Submodule.mem_top, iff_true]
    intro x
    rw [P.fil_zero]
    trivial
  fil_antitone := fun _ _ h _ hf x => P.fil_antitone h (hf x)
  divFrob r hr :=
    { toFun := fun f =>
        ⟨{ toFun := fun x => P.divFrob r hr ⟨f.1.1 x, f.2 x⟩
           map_add' := fun x y => by
             have h1 : (⟨f.1.1 (x + y), f.2 (x + y)⟩ : P.fil r) =
                 ⟨f.1.1 x, f.2 x⟩ + ⟨f.1.1 y, f.2 y⟩ := Subtype.ext (map_add f.1.1 x y)
             rw [h1, LinearMap.map_add (P.divFrob r hr)]
           map_smul' := fun c x => by
             have h1 : (⟨f.1.1 (c • x), f.2 (c • x)⟩ : P.fil r) =
                 c • ⟨f.1.1 x, f.2 x⟩ := Subtype.ext (map_smul f.1.1 c x)
             rw [h1]
             exact LinearMap.map_smul (P.divFrob r hr) c ⟨f.1.1 x, f.2 x⟩ },
         fun g x => by
           change P.divFrob r hr ⟨f.1.1 (ρ g x), f.2 (ρ g x)⟩ =
             P.galAct g (P.divFrob r hr ⟨f.1.1 x, f.2 x⟩)
           rw [P.galAct_divFrob]
           congr 1
           exact Subtype.ext (f.1.2 g x)⟩
      map_add' := fun f₁ f₂ => Subtype.ext (LinearMap.ext fun x => by
        change P.divFrob r hr (⟨f₁.1.1 x, f₁.2 x⟩ + ⟨f₂.1.1 x, f₂.2 x⟩) = _
        exact LinearMap.map_add (P.divFrob r hr) ⟨f₁.1.1 x, f₁.2 x⟩ ⟨f₂.1.1 x, f₂.2 x⟩)
      map_smul' := fun c f => Subtype.ext (LinearMap.ext fun x => by
        change P.divFrob r hr (c • ⟨f.1.1 x, f.2 x⟩) = _
        exact LinearMap.map_smul (P.divFrob r hr) c ⟨f.1.1 x, f.2 x⟩) }
  divFrob_succ r hr f := Subtype.ext (LinearMap.ext fun x => P.divFrob_succ r hr ⟨f.1.1 x, f.2 x⟩)

/-- Contravariant functoriality `D_cris^*(u) : D_cris^*(T₂) → D_cris^*(T₁)` for any
`G`-equivariant `R`-linear map `u : T₁ →ₗ[R] T₂`. -/
def DcrisHom.map {T₁ T₂ : Type*} [AddCommGroup T₁] [Module R T₁] [AddCommGroup T₂] [Module R T₂]
    {ρ₁ : Representation R G T₁} {ρ₂ : Representation R G T₂}
    (P : FLPeriodTarget R (RingHom.id R) p G)
    (u : T₁ →ₗ[R] T₂) (hu : ∀ (g : G) (x : T₁), u (ρ₁ g x) = ρ₂ g (u x)) :
    PreFLModule.Hom (DcrisHom.preFL ρ₂ P) (DcrisHom.preFL ρ₁ P) where
  toLinearMap :=
    { toFun := fun f =>
        ⟨f.1.comp u, fun g x => by
          change f.1 (u (ρ₁ g x)) = P.galAct g (f.1 (u x))
          rw [hu g x, f.2 g (u x)]⟩
      map_add' := fun _ _ => Subtype.ext (LinearMap.ext fun _ => rfl)
      map_smul' := fun _ _ => Subtype.ext (LinearMap.ext fun _ => rfl) }
  map_fil r _ := by
    rintro _ ⟨f, hf, rfl⟩ x
    exact hf (u x)
  comm_divFrob r hr f := Subtype.ext (LinearMap.ext fun _ => rfl)

/-- **Canonical Evaluation Map (Adjunction Unit)**
`η_T : T →ₗ[R] PreTcrisHom (D_cris^*(T)) P`, sending `x ↦ (f ↦ f x)`. -/
def DcrisHom.adjUnit (ρ : Representation R G T)
    (P : FLPeriodTarget R (RingHom.id R) p G) :
    T →ₗ[R] PreTcrisHom (DcrisHom.preFL ρ P) P where
  toFun x :=
    { toLinearMap :=
        { toFun := fun f => f.1 x
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      map_fil := fun r _ => by
        rintro _ ⟨f, hf, rfl⟩
        exact hf x
      comm_divFrob := fun _ _ _ => rfl }
  map_add' x y := PreTcrisHom.ext fun f => map_add f.1 x y
  map_smul' c x := PreTcrisHom.ext fun f => map_smul f.1 c x

/-- The adjunction unit `T → PreTcrisHom (D_cris^*(T)) P` is `G`-equivariant. -/
lemma DcrisHom.adjUnit_galAct (ρ : Representation R G T)
    (P : FLPeriodTarget R (RingHom.id R) p G) (g : G) (x : T) :
    DcrisHom.adjUnit ρ P (ρ g x) =
      PreTcrisHom.galAction (DcrisHom.preFL ρ P) P g (DcrisHom.adjUnit ρ P x) :=
  PreTcrisHom.ext fun f => f.2 g x

/-- Naturality (functoriality) of the adjunction unit `η_T`. -/
lemma DcrisHom.adjUnit_natural
    {T₁ T₂ : Type*} [AddCommGroup T₁] [Module R T₁] [AddCommGroup T₂] [Module R T₂]
    {ρ₁ : Representation R G T₁} {ρ₂ : Representation R G T₂}
    (P : FLPeriodTarget R (RingHom.id R) p G)
    (u : T₁ →ₗ[R] T₂) (hu : ∀ (g : G) (x : T₁), u (ρ₁ g x) = ρ₂ g (u x)) (x : T₁) :
    PreTcrisHom.map P (DcrisHom.map P u hu) (DcrisHom.adjUnit ρ₁ P x) =
      DcrisHom.adjUnit ρ₂ P (u x) :=
  PreTcrisHom.ext fun _ => rfl

/-- Given any `FLModule` `M` with a `PreFLModule.Hom` `ι : M → D_cris^*(T)`, the induced
`G`-equivariant evaluation map `T →ₗ[R] TcrisHom M P`. -/
def DcrisHom.adjUnitOfHom {ρ : Representation R G T}
    {P : FLPeriodTarget R (RingHom.id R) p G} {M : FLModule R (RingHom.id R) p}
    (ι : PreFLModule.Hom M.toPreFLModule (DcrisHom.preFL ρ P)) :
    T →ₗ[R] TcrisHom M P where
  toFun x :=
    { toLinearMap :=
        { toFun := fun m => (ι.toLinearMap m).1 x
          map_add' := fun m₁ m₂ => by
            have h := LinearMap.map_add ι.toLinearMap m₁ m₂
            exact congrArg (fun f : DcrisHom.submodule ρ P => f.1 x) h
          map_smul' := fun c m => by
            have h := LinearMap.map_smul ι.toLinearMap c m
            exact congrArg (fun f : DcrisHom.submodule ρ P => f.1 x) h }
      map_fil := fun r hr => by
        rintro _ ⟨m, hm, rfl⟩
        exact ι.map_fil r hr ⟨m, hm, rfl⟩ x
      comm_divFrob := fun r hr m => by
        change (ι.toLinearMap (M.divFrob r m)).1 x =
          P.divFrob r hr ⟨(ι.toLinearMap m.1).1 x, _⟩
        have h := ι.comm_divFrob r hr m
        exact congrArg (fun f : DcrisHom.submodule ρ P => f.1 x) h }
  map_add' x y := TcrisHom.ext fun m => map_add (ι.toLinearMap m).1 x y
  map_smul' c x := TcrisHom.ext fun m => map_smul (ι.toLinearMap m).1 c x

lemma DcrisHom.adjUnitOfHom_galAct {ρ : Representation R G T}
    {P : FLPeriodTarget R (RingHom.id R) p G} {M : FLModule R (RingHom.id R) p}
    (ι : PreFLModule.Hom M.toPreFLModule (DcrisHom.preFL ρ P)) (g : G) (x : T) :
    DcrisHom.adjUnitOfHom ι (ρ g x) = TcrisHom.rep M P g (DcrisHom.adjUnitOfHom ι x) :=
  TcrisHom.ext fun m => (ι.toLinearMap m).2 g x

/-- **Adjunction Counit** `ε_M : M → D_cris^*(T_cris^*(M))`, sending `m ↦ (f ↦ f m)`. -/
def DcrisHom.adjCounit (M : FLModule R (RingHom.id R) p)
    (P : FLPeriodTarget R (RingHom.id R) p G) :
    PreFLModule.Hom M.toPreFLModule (DcrisHom.preFL (TcrisHom.rep M P) P) where
  toLinearMap :=
    { toFun := fun m =>
        ⟨{ toFun := fun f => f.toLinearMap m
           map_add' := fun _ _ => rfl
           map_smul' := fun _ _ => rfl },
         fun _ _ => rfl⟩
      map_add' := fun m₁ m₂ => Subtype.ext (LinearMap.ext fun f => map_add f.toLinearMap m₁ m₂)
      map_smul' := fun c m => Subtype.ext (LinearMap.ext fun f => map_smul f.toLinearMap c m) }
  map_fil r hr := by
    rintro _ ⟨m, hm, rfl⟩ f
    exact f.map_fil r hr ⟨m, hm, rfl⟩
  comm_divFrob r hr m := Subtype.ext (LinearMap.ext fun f => f.comm_divFrob r hr m)

/-- **Full Contravariant Adjunction** `Hom_{PreFL}(M, D_cris^*(T)) ≃ Hom_{R[G]}(T, T_cris^*(M))`. -/
def DcrisHom.adjEquiv (M : FLModule R (RingHom.id R) p) (ρ : Representation R G T)
    (P : FLPeriodTarget R (RingHom.id R) p G) :
    PreFLModule.Hom M.toPreFLModule (DcrisHom.preFL ρ P) ≃
      {φ : T →ₗ[R] TcrisHom M P // ∀ (g : G) (x : T), φ (ρ g x) = TcrisHom.rep M P g (φ x)} where
  toFun ι := ⟨DcrisHom.adjUnitOfHom ι, DcrisHom.adjUnitOfHom_galAct ι⟩
  invFun φ :=
    { toLinearMap :=
        { toFun := fun m =>
            ⟨{ toFun := fun x => (φ.1 x).toLinearMap m
               map_add' := fun x y => by
                 rw [map_add]; rfl
               map_smul' := fun c x => by
                 change (φ.1 (c • x)).toLinearMap m = _
                 rw [map_smul]; rfl },
             fun g x => by
               change (φ.1 (ρ g x)).toLinearMap m = P.galAct g ((φ.1 x).toLinearMap m)
               rw [φ.2 g x]; rfl⟩
          map_add' := fun m₁ m₂ => Subtype.ext (LinearMap.ext fun x => map_add (φ.1 x).toLinearMap m₁ m₂)
          map_smul' := fun c m => Subtype.ext (LinearMap.ext fun x => map_smul (φ.1 x).toLinearMap c m) }
      map_fil := fun r hr => by
        rintro _ ⟨m, hm, rfl⟩ x
        exact (φ.1 x).map_fil r hr ⟨m, hm, rfl⟩
      comm_divFrob := fun r hr m => Subtype.ext (LinearMap.ext fun x => (φ.1 x).comm_divFrob r hr m) }
  left_inv ι := PreFLModule.Hom.ext fun m => Subtype.ext (LinearMap.ext fun x => rfl)
  right_inv φ := Subtype.ext (LinearMap.ext fun x => TcrisHom.ext fun m => rfl)

end DcrisHomDef

section RankOneAdjunction

variable {p : ℕ} [hp : ThePrime p]

/-- The `r`-th cyclotomic character representation `ℤ_[p](r)` of `Gp p`. -/
def cyclotomicRep (r : ℕ) : Representation ℤ_[p] (Gp p) ℤ_[p] where
  toFun g := ((cyclotomicGp g : ℤ_[p]) ^ r) • LinearMap.id
  map_one' := by ext; simp
  map_mul' g₁ g₂ := by
    ext
    simp only [Module.End.mul_apply, LinearMap.smul_apply, LinearMap.id_apply, map_mul,
      Units.val_mul, mul_pow, mul_smul]

/-- The `r`-th torsion cyclotomic character representation `ℤ_[p]/p^n(r)` of `Gp p`. -/
def cyclotomicModRep (n r : ℕ) : Representation ℤ_[p] (Gp p) (QuotSpan ((p : ℤ_[p]) ^ n)) where
  toFun g := ((cyclotomicGp g : ℤ_[p]) ^ r) • LinearMap.id
  map_one' := by ext; simp
  map_mul' g₁ g₂ := by
    refine LinearMap.ext fun x => ?_
    change ((cyclotomicGp (g₁ * g₂) : ℤ_[p]) ^ r) • x =
      ((cyclotomicGp g₁ : ℤ_[p]) ^ r) • (((cyclotomicGp g₂ : ℤ_[p]) ^ r) • x)
    rw [map_mul, Units.val_mul, mul_pow, mul_smul]

/-- Canonical `PreFLModule` embedding `rankOne ℤ_[p] id p r hr → D_cris^*(ℤ_[p](r), A_cris)`
sending `a ↦ (b ↦ a • b • t₀^r)`. -/
def rankOneToDcrisAcris (r : ℕ) (hr : r < p - 1) :
    PreFLModule.Hom (FLModule.rankOne ℤ_[p] (RingHom.id ℤ_[p]) p r hr).toPreFLModule
      (DcrisHom.preFL (cyclotomicRep (p := p) r) (AcrisPeriodTarget (p := p))) :=
  (DcrisHom.adjEquiv (FLModule.rankOne ℤ_[p] (RingHom.id ℤ_[p]) p r hr)
    (cyclotomicRep (p := p) r) (AcrisPeriodTarget (p := p))).symm
    ⟨(TcrisHom.equivCyclotomicAcris r hr).symm.toLinearMap, fun g x => by
      apply (TcrisHom.equivCyclotomicAcris r hr).injective
      change TcrisHom.equivCyclotomicAcris r hr
          ((TcrisHom.equivCyclotomicAcris r hr).symm (((cyclotomicGp g : ℤ_[p]) ^ r) • x)) =
        TcrisHom.equivCyclotomicAcris r hr
          (TcrisHom.galAction _ _ g ((TcrisHom.equivCyclotomicAcris r hr).symm x))
      rw [TcrisHom.equivCyclotomicAcris_galAct, LinearEquiv.apply_symm_apply,
        LinearEquiv.apply_symm_apply]⟩

/-- **Rank-1 Integral Adjunction Unit Isomorphism**:
for `T = ℤ_[p](r)` (`0 ≤ r < p - 1`), the canonical evaluation map
`ℤ_[p](r) → T_cris^*(rankOne r, A_cris)` induced by `rankOneToDcrisAcris` is a
`Gp p`-equivariant isomorphism. -/
theorem adjUnit_rankOne_acris_bijective (r : ℕ) (hr : r < p - 1) :
    Function.Bijective (DcrisHom.adjUnitOfHom (rankOneToDcrisAcris (p := p) r hr)) := by
  have heq : DcrisHom.adjUnitOfHom (rankOneToDcrisAcris (p := p) r hr) =
      (TcrisHom.equivCyclotomicAcris r hr).symm.toLinearMap :=
    LinearMap.ext fun _ => TcrisHom.ext fun _ => rfl
  rw [heq]
  exact (TcrisHom.equivCyclotomicAcris r hr).symm.bijective

/-- Canonical `PreFLModule` embedding `rankOne ℤ_[p] id p r hr → D_cris^*(ℤ_[p]/p^n(r), A_cris / p^n)`
sending `a ↦ (q ↦ a • q • (t₀^r mod p^n))`. -/
def rankOneToDcrisAcrisMod (n r : ℕ) (hr : r < p - 1) :
    PreFLModule.Hom (FLModule.rankOne ℤ_[p] (RingHom.id ℤ_[p]) p r hr).toPreFLModule
      (DcrisHom.preFL (cyclotomicModRep (p := p) n r) (AcrisModPeriodTarget (p := p) n)) :=
  (DcrisHom.adjEquiv (FLModule.rankOne ℤ_[p] (RingHom.id ℤ_[p]) p r hr)
    (cyclotomicModRep (p := p) n r) (AcrisModPeriodTarget (p := p) n)).symm
    ⟨(TcrisHom.equivCyclotomicAcrisMod n r hr).symm.toLinearMap, fun g x => by
      apply (TcrisHom.equivCyclotomicAcrisMod n r hr).injective
      change TcrisHom.equivCyclotomicAcrisMod n r hr
          ((TcrisHom.equivCyclotomicAcrisMod n r hr).symm (((cyclotomicGp g : ℤ_[p]) ^ r) • x)) =
        TcrisHom.equivCyclotomicAcrisMod n r hr
          (TcrisHom.galAction _ _ g ((TcrisHom.equivCyclotomicAcrisMod n r hr).symm x))
      rw [TcrisHom.equivCyclotomicAcrisMod_galAct, LinearEquiv.apply_symm_apply,
        LinearEquiv.apply_symm_apply]⟩

/-- **Rank-1 Torsion Adjunction Unit Isomorphism**:
for `T_n = ℤ_[p]/p^n(r)` (`0 ≤ r < p - 1`), the canonical evaluation map
`ℤ_[p]/p^n(r) → T_cris^*(rankOne r, A_cris / p^n)` induced by `rankOneToDcrisAcrisMod` is a
`Gp p`-equivariant isomorphism. -/
theorem adjUnit_rankOne_acrisMod_bijective (n r : ℕ) (hr : r < p - 1) :
    Function.Bijective (DcrisHom.adjUnitOfHom (rankOneToDcrisAcrisMod (p := p) n r hr)) := by
  have heq : DcrisHom.adjUnitOfHom (rankOneToDcrisAcrisMod (p := p) n r hr) =
      (TcrisHom.equivCyclotomicAcrisMod n r hr).symm.toLinearMap :=
    LinearMap.ext fun _ => TcrisHom.ext fun _ => rfl
  rw [heq]
  exact (TcrisHom.equivCyclotomicAcrisMod n r hr).symm.bijective

end RankOneAdjunction

end DualFunctor

/-! ### Section 5: Strongly Divisible Lattices, Mod-`p^n` Reduction, and Projective Graded Pieces over `R_n` -/

section StronglyDivisible

/-- A `FilteredModule` over a domain `O` has a saturated filtration if every step `Fil^i M`
is saturated: `a • x ∈ Fil^i M` with `a ≠ 0` implies `x ∈ Fil^i M`. -/
def FilteredModule.IsSaturated {O : Type*} [CommRing O] {N : ℕ} (M : FilteredModule O N) : Prop :=
  ∀ (i : ℕ) (a : O) (x : M.Carrier), a ≠ 0 → a • x ∈ M.fil i → x ∈ M.fil i

lemma FilteredModule.gr_isTorsionFree_of_saturated {O : Type*} [CommRing O] [IsDomain O] {N : ℕ}
    {M : FilteredModule O N} (hsat : M.IsSaturated) (i : ℕ) :
    Module.IsTorsionFree O (M.gr i) := by
  rw [Module.isTorsionFree_iff_smul_eq_zero]
  intro a q haq
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [← Submodule.Quotient.mk_smul] at haq
    rw [Submodule.Quotient.mk_eq_zero] at haq ⊢
    exact hsat (i + 1) a x.1 ha haq

/-- Over a PID `O`, every graded piece `gr^i M` of a finite, saturated filtered `O`-module
is free (and hence projective) over `O` (`galois_local_derivation.tex:144`). -/
theorem FilteredModule.gr_free_of_saturated {O : Type*} [CommRing O] [IsDomain O]
    [IsPrincipalIdealRing O] {N : ℕ}
    {M : FilteredModule O N} [Module.Finite O M.Carrier] (hsat : M.IsSaturated) (i : ℕ) :
    Module.Free O (M.gr i) := by
  have : Module.IsTorsionFree O (M.gr i) := M.gr_isTorsionFree_of_saturated hsat i
  have : Module.Finite O (M.fil i) := Module.Finite.of_injective (M.fil i).subtype Subtype.val_injective
  have : Module.Finite O (M.gr i) := Module.Finite.of_surjective _ (Submodule.mkQ_surjective _)
  exact Module.free_of_finite_type_torsion_free'

theorem FilteredModule.gr_projective_of_saturated {O : Type*} [CommRing O] [IsDomain O]
    [IsPrincipalIdealRing O] {N : ℕ}
    {M : FilteredModule O N} [Module.Finite O M.Carrier] (hsat : M.IsSaturated) (i : ℕ) :
    Module.Projective O (M.gr i) := by
  have : Module.Free O (M.gr i) := M.gr_free_of_saturated hsat i
  infer_instance

private lemma mem_span_singleton_smul_iff {O M : Type*} [CommRing O] [AddCommGroup M] [Module O M]
    (a : O) (N : Submodule O M) (x : M) :
    x ∈ Ideal.span {a} • N ↔ ∃ y ∈ N, a • y = x := by
  constructor
  · intro hx
    refine Submodule.smul_induction_on hx ?_ ?_
    · intro r hr y hy
      rcases Ideal.mem_span_singleton.mp hr with ⟨c, rfl⟩
      exact ⟨c • y, Submodule.smul_mem _ c hy, by rw [mul_comm, mul_smul, smul_comm]⟩
    · rintro _ _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, rfl⟩
      exact ⟨y₁ + y₂, Submodule.add_mem _ hy₁ hy₂, smul_add a y₁ y₂⟩
  · rintro ⟨y, hy, rfl⟩
    exact Submodule.smul_mem_smul (Ideal.subset_span rfl) hy

/-- For any `p`-saturated `FLModule` `M` over `(O, id, p)` (with `O` a `CommRing`),
`Fil^i M ∩ (p^n) M = (p^n) Fil^i M` for every `i` and `n`. -/
lemma FLModule.fil_inf_p_pow_eq {O : Type*} [CommRing O] {p : ℕ}
    (M : FLModule O (RingHom.id O) p)
    (hsat_p : ∀ (i : ℕ) (x : M.Carrier), (p : O) • x ∈ M.fil i → x ∈ M.fil i)
    (i n : ℕ) :
    M.fil i ⊓ (Ideal.span {(p : O) ^ n} • (⊤ : Submodule O M.Carrier)) =
      Ideal.span {(p : O) ^ n} • M.fil i := by
  have hsat_pow : ∀ (m : ℕ) (x : M.Carrier), (p : O) ^ m • x ∈ M.fil i → x ∈ M.fil i := by
    intro m
    induction m with
    | zero => intro x hx; simpa using hx
    | succ m ih =>
      intro x hx
      apply ih
      apply hsat_p
      simpa [_root_.pow_succ', mul_smul] using hx
  refine le_antisymm ?_ ?_
  · rintro x ⟨hx_fil, hx_pn⟩
    rcases (mem_span_singleton_smul_iff ((p : O) ^ n) ⊤ x).mp hx_pn with ⟨y, -, rfl⟩
    exact (mem_span_singleton_smul_iff ((p : O) ^ n) (M.fil i) _).mpr ⟨y, hsat_pow n y hx_fil, rfl⟩
  · intro x hx
    rcases (mem_span_singleton_smul_iff ((p : O) ^ n) (M.fil i) x).mp hx with ⟨y, hy, rfl⟩
    exact ⟨Submodule.smul_mem _ _ hy,
      (mem_span_singleton_smul_iff ((p : O) ^ n) ⊤ _).mpr ⟨y, trivial, rfl⟩⟩

/-- **Mod-`p^n` Reduction of a `p`-Saturated `FLModule`**:
Given a `p`-saturated `FLModule` `M` over `(O, id, p)`, its quotient `M / p^n M` carries a
canonical `FLModule` structure over the torsion ring `O_n = O ⧸ Ideal.span {(p : O) ^ n}`
(with `divFrob` well-defined via `FLModule.fil_inf_p_pow_eq`). -/
def FLModule.modPow {O : Type*} [CommRing O] {p : ℕ}
    (M : FLModule O (RingHom.id O) p)
    (hsat_p : ∀ (i : ℕ) (x : M.Carrier), (p : O) • x ∈ M.fil i → x ∈ M.fil i)
    (n : ℕ) : FLModule (O ⧸ Ideal.span {(p : O) ^ n}) (RingHom.id _) p := by
  let I : Ideal O := Ideal.span {(p : O) ^ n}
  let Q := M.Carrier ⧸ (I • (⊤ : Submodule O M.Carrier))
  let mkQ : M.Carrier →ₗ[O] Q := Submodule.mkQ (I • (⊤ : Submodule O M.Carrier))
  let filQ : ℕ → Submodule (O ⧸ I) Q := fun i =>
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
      rw [← M.fil_inf_p_pow_eq hsat_p i n]
      exact ⟨Submodule.sub_mem _ hx₁ hx₂, hdiff⟩
    rcases (mem_span_singleton_smul_iff ((p : O) ^ n) (M.fil i) _).mp hinf with ⟨y, hy, hy_eq⟩
    have hsub : (⟨x₁, hx₁⟩ : M.fil i) - ⟨x₂, hx₂⟩ = ((p : O) ^ n) • (⟨y, hy⟩ : M.fil i) :=
      Subtype.ext hy_eq.symm
    have hfd : M.divFrob i ⟨x₁, hx₁⟩ - M.divFrob i ⟨x₂, hx₂⟩ =
        ((p : O) ^ n) • M.divFrob i ⟨y, hy⟩ := by
      rw [← map_sub, hsub, map_smul]
    change Submodule.Quotient.mk (M.divFrob i ⟨x₁, hx₁⟩) = Submodule.Quotient.mk (M.divFrob i ⟨x₂, hx₂⟩)
    rw [Submodule.Quotient.eq, hfd]
    exact Submodule.smul_mem_smul (Ideal.subset_span rfl) trivial
  let divFrobVal : ∀ (i : ℕ) (q : Q), q ∈ filQ i → Q := fun i q hq =>
    let h := (hmem_filQ i q).mp hq
    mkQ (M.divFrob i ⟨h.choose, h.choose_spec.1⟩)
  have hdivVal_congr : ∀ (i : ℕ) {q₁ q₂ : Q} (h₁ : q₁ ∈ filQ i) (h₂ : q₂ ∈ filQ i),
      q₁ = q₂ → divFrobVal i q₁ h₁ = divFrobVal i q₂ h₂ := by
    rintro i _ _ h₁ h₂ rfl; rfl
  have hdivVal_mk : ∀ (i : ℕ) {x : M.Carrier} (hx : x ∈ M.fil i) (hq : mkQ x ∈ filQ i),
      divFrobVal i (mkQ x) hq = mkQ (M.divFrob i ⟨x, hx⟩) := fun i x hx hq =>
    hwell i ((hmem_filQ i (mkQ x)).mp hq).choose_spec.1 hx
      ((hmem_filQ i (mkQ x)).mp hq).choose_spec.2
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
            have h12 : mkQ (x₁ + x₂) = q₁.1 + q₂.1 := by rw [map_add, hq₁, hq₂]
            have hq12 : mkQ (x₁ + x₂) ∈ filQ i := h12.symm ▸ (q₁ + q₂).2
            change divFrobVal i (q₁ + q₂).1 (q₁ + q₂).2 =
              divFrobVal i q₁.1 q₁.2 + divFrobVal i q₂.1 q₂.2
            rw [hdivVal_congr i (q₁ + q₂).2 hq12 h12.symm,
              hdivVal_congr i q₁.2 (hq₁.symm ▸ q₁.2) hq₁.symm,
              hdivVal_congr i q₂.2 (hq₂.symm ▸ q₂.2) hq₂.symm,
              hdivVal_mk i (Submodule.add_mem _ hx₁ hx₂) hq12,
              hdivVal_mk i hx₁ (hq₁.symm ▸ q₁.2), hdivVal_mk i hx₂ (hq₂.symm ▸ q₂.2), ← map_add]
            exact congrArg mkQ (map_add (M.divFrob i) ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩)
          map_smul' := fun c q => by
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
            obtain ⟨x, hx, hq⟩ := (hmem_filQ i q.1).mp q.2
            have hax : mkQ (a • x) = Ideal.Quotient.mk I a • q.1 := by
              rw [map_smul, hq]; rfl
            have hqax : mkQ (a • x) ∈ filQ i := hax.symm ▸ (Ideal.Quotient.mk I a • q).2
            change divFrobVal i (Ideal.Quotient.mk I a • q).1 (Ideal.Quotient.mk I a • q).2 =
              Ideal.Quotient.mk I a • divFrobVal i q.1 q.2
            rw [hdivVal_congr i (Ideal.Quotient.mk I a • q).2 hqax hax.symm,
              hdivVal_congr i q.2 (hq.symm ▸ q.2) hq.symm,
              hdivVal_mk i (Submodule.smul_mem _ a hx) hqax, hdivVal_mk i hx (hq.symm ▸ q.2)]
            have hfd : M.divFrob i ⟨a • x, Submodule.smul_mem _ a hx⟩ = a • M.divFrob i ⟨x, hx⟩ :=
              map_smul (M.divFrob i) a ⟨x, hx⟩
            rw [hfd, map_smul]; rfl }
      divFrob_succ := fun i q => by
        obtain ⟨x, hx, hq⟩ := (hmem_filQ (i + 1) q.1).mp q.2
        have hq_i : q.1 ∈ filQ i := by
          rcases q.2 with ⟨y, hy, hyq⟩; exact ⟨y, M.fil_antitone (Nat.le_succ i) hy, hyq⟩
        change divFrobVal i q.1 hq_i = p • divFrobVal (i + 1) q.1 q.2
        rw [hdivVal_congr i hq_i ⟨x, M.fil_antitone (Nat.le_succ i) hx, rfl⟩ hq.symm,
          hdivVal_congr (i + 1) q.2 (hq.symm ▸ q.2) hq.symm,
          hdivVal_mk i (M.fil_antitone (Nat.le_succ i) hx) ⟨x, M.fil_antitone (Nat.le_succ i) hx, rfl⟩,
          hdivVal_mk (i + 1) hx (hq.symm ▸ q.2),
          M.divFrob_succ i ⟨x, hx⟩, map_nsmul]
      span_range_divFrob := by
        rw [eq_top_iff]
        intro q _
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
        have hx : x ∈ Submodule.span O (⋃ i : Fin (p - 1), Set.range (M.divFrob i.1)) :=
          M.span_range_divFrob.ge Submodule.mem_top
        refine Submodule.span_induction
          (p := fun y _ => mkQ y ∈ Submodule.span (O ⧸ I)
            (⋃ i : Fin (p - 1), Set.range (fun z : filQ i.1 => divFrobVal i.1 z.1 z.2)))
          ?_ ?_ ?_ ?_ hx
        · rintro _ ⟨_, ⟨i, rfl⟩, ⟨z, rfl⟩⟩
          refine Submodule.subset_span ?_
          refine Set.mem_iUnion.mpr ⟨i, ⟨⟨mkQ z.1, ⟨z.1, z.2, rfl⟩⟩, ?_⟩⟩
          exact hdivVal_mk i.1 z.2 ⟨z.1, z.2, rfl⟩
        · rw [map_zero]; exact Submodule.zero_mem _
        · intro y₁ y₂ _ _ h₁ h₂
          rw [map_add]; exact Submodule.add_mem _ h₁ h₂
        · intro a y _ hy
          rw [map_smul]
          exact Submodule.smul_mem _ (Ideal.Quotient.mk I a) hy }

/-- **Projective Graded Pieces over the Torsion Ring `O / p^n`**
(`galois_local_derivation.tex:144-145`):
If `M` is a finite, saturated `FLModule` over a PID `O`, then every graded piece
`gr^i (M / p^n M)` is free (hence projective) over `O / p^n`. -/
theorem FLModule.modPow_gr_free_of_saturated {O : Type*} [CommRing O] [IsDomain O]
    [IsPrincipalIdealRing O] {p : ℕ}
    (M : FLModule O (RingHom.id O) p) [Module.Finite O M.Carrier]
    (hsat : M.toFilteredModule.IsSaturated)
    (hp_ne : (p : O) ≠ 0) (n i : ℕ) :
    Module.Free (O ⧸ Ideal.span {(p : O) ^ n})
      ((M.modPow (fun j x hx => hsat j (p : O) x hp_ne hx) n).gr i) := by
  let I : Ideal O := Ideal.span {(p : O) ^ n}
  have hsat_p : ∀ (j : ℕ) (x : M.Carrier), (p : O) • x ∈ M.fil j → x ∈ M.fil j :=
    fun j x hx => hsat j (p : O) x hp_ne hx
  have : Module.Free O (M.gr i) := M.toFilteredModule.gr_free_of_saturated hsat i
  let M_n := M.modPow hsat_p n
  let _ : Module O M_n.Carrier := Module.compHom M_n.Carrier (Ideal.Quotient.mk I)
  let _ : IsScalarTower O (O ⧸ I) M_n.Carrier :=
    ⟨fun a c x => by
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective c
      change Ideal.Quotient.mk I (a * b) • x = Ideal.Quotient.mk I a • (Ideal.Quotient.mk I b • x)
      rw [map_mul, mul_smul]⟩
  let mkQ : M.Carrier →ₗ[O] M_n.Carrier := Submodule.mkQ (I • (⊤ : Submodule O M.Carrier))
  let toFil : M.fil i →ₗ[O] M_n.fil i :=
    { toFun := fun x => ⟨mkQ x.1, ⟨x.1, x.2, rfl⟩⟩
      map_add' := fun _ _ => Subtype.ext (map_add mkQ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul mkQ _ _) }
  let f₁ : M.fil i →ₗ[O] M_n.gr i :=
    ((Submodule.mkQ ((M_n.fil (i + 1)).submoduleOf (M_n.fil i))).restrictScalars O).comp toFil
  have hker₁ : (M.fil (i + 1)).submoduleOf (M.fil i) ≤ LinearMap.ker f₁ := by
    intro x hx
    rw [LinearMap.mem_ker]
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact ⟨x.1, hx, rfl⟩
  let f₂ : M.gr i →ₗ[O] M_n.gr i := Submodule.liftQ _ f₁ hker₁
  have hker₂ : I • (⊤ : Submodule O (M.gr i)) ≤ LinearMap.ker f₂ := by
    rw [Submodule.smul_le]
    intro a ha q _
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [LinearMap.mem_ker]
    rcases Ideal.mem_span_singleton.mp ha with ⟨c, rfl⟩
    change Submodule.Quotient.mk (⟨mkQ (((p : O) ^ n * c) • x.1), _⟩ : M_n.fil i) = (0 : M_n.gr i)
    have h0 : mkQ (((p : O) ^ n * c) • x.1) = 0 := by
      change Submodule.Quotient.mk (((p : O) ^ n * c) • x.1) = (0 : M.Carrier ⧸ (I • (⊤ : Submodule O M.Carrier)))
      rw [Submodule.Quotient.mk_eq_zero, mul_smul]
      exact Submodule.smul_mem_smul (Ideal.subset_span rfl) trivial
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    change mkQ (((p : O) ^ n * c) • x.1) ∈ M_n.fil (i + 1)
    rw [h0]
    exact Submodule.zero_mem _
  let f₃ : (M.gr i ⧸ (I • (⊤ : Submodule O (M.gr i)))) →ₗ[O] M_n.gr i :=
    Submodule.liftQ _ f₂ hker₂
  have hf₃_bij : Function.Bijective f₃ := by
    constructor
    · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro q hq
      obtain ⟨q₀, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q₀
      have hf1_0 : f₁ x = 0 := LinearMap.mem_ker.mp hq
      have hmem_succ : mkQ x.1 ∈ M_n.fil (i + 1) :=
        (Submodule.Quotient.mk_eq_zero ((M_n.fil (i + 1)).submoduleOf (M_n.fil i))).mp hf1_0
      rcases hmem_succ with ⟨y, hy_succ, hy_eq⟩
      have hdiff_pn : x.1 - y ∈ I • (⊤ : Submodule O M.Carrier) :=
        (Submodule.Quotient.eq _).mp hy_eq.symm
      have hdiff_inf : x.1 - y ∈ I • M.fil i := by
        rw [← M.fil_inf_p_pow_eq hsat_p i n]
        exact ⟨Submodule.sub_mem _ x.2 (M.fil_antitone (Nat.le_succ i) hy_succ), hdiff_pn⟩
      rcases (mem_span_singleton_smul_iff ((p : O) ^ n) (M.fil i) _).mp hdiff_inf with ⟨z, hz_fil, hz_eq⟩
      rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
      have hq0_eq : (Submodule.Quotient.mk x : M.gr i) =
          ((p : O) ^ n) • (Submodule.Quotient.mk ⟨z, hz_fil⟩ : M.gr i) := by
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
        change x.1 - ((p : O) ^ n) • z ∈ M.fil (i + 1)
        have : x.1 - ((p : O) ^ n) • z = y := by
          rw [hz_eq, sub_sub_cancel]
        rw [this]
        exact hy_succ
      rw [hq0_eq]
      exact Submodule.smul_mem_smul (Ideal.subset_span rfl) trivial
    · intro q
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      rcases y.2 with ⟨x, hx, hxq⟩
      refine ⟨Submodule.Quotient.mk (Submodule.Quotient.mk ⟨x, hx⟩), ?_⟩
      change Submodule.Quotient.mk (⟨mkQ x, _⟩ : M_n.fil i) = Submodule.Quotient.mk y
      congr 1
      exact Subtype.ext hxq
  let e : (M.gr i ⧸ (I • (⊤ : Submodule O (M.gr i)))) ≃ₗ[O ⧸ I] M_n.gr i :=
    LinearEquiv.ofBijective
      { toFun := f₃
        map_add' := f₃.map_add'
        map_smul' := fun c q => by
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
          exact f₃.map_smul' a q }
      hf₃_bij
  have : Module.Free (O ⧸ I) ((O ⧸ I) ⊗[O] M.gr i) := inferInstance
  let eQuotO := quotTensorEquivQuotSMul (M.gr i) I
  let eQuot : (O ⧸ I) ⊗[O] M.gr i ≃ₗ[O ⧸ I] (M.gr i ⧸ (I • (⊤ : Submodule O (M.gr i)))) :=
    LinearEquiv.ofBijective
      { toFun := eQuotO
        map_add' := eQuotO.map_add'
        map_smul' := fun c x => by
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
          exact eQuotO.map_smul a x }
      eQuotO.bijective
  exact Module.Free.of_equiv (eQuot.trans e)

theorem FLModule.modPow_gr_projective_of_saturated {O : Type*} [CommRing O] [IsDomain O]
    [IsPrincipalIdealRing O] {p : ℕ}
    (M : FLModule O (RingHom.id O) p) [Module.Finite O M.Carrier]
    (hsat : M.toFilteredModule.IsSaturated)
    (hp_ne : (p : O) ≠ 0) (n i : ℕ) :
    Module.Projective (O ⧸ Ideal.span {(p : O) ^ n})
      ((M.modPow (fun j x hx => hsat j (p : O) x hp_ne hx) n).gr i) := by
  have : Module.Free (O ⧸ Ideal.span {(p : O) ^ n})
      ((M.modPow (fun j x hx => hsat j (p : O) x hp_ne hx) n).gr i) :=
    M.modPow_gr_free_of_saturated hsat hp_ne n i
  infer_instance

/-- **Projectivity over Product Rings `R_n = ∏_σ (O / p^n)`**
(`galois_local_derivation.tex:141-145`):
If `R_n = (i : ι) → A i` is a finite product of commutative rings and `N i` is a finite free
`A i`-module for each `i`, then `∏_i N i` is projective over `R_n`. -/
theorem projective_pi_of_finite_free_factors {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → Type*) [∀ i, CommRing (A i)]
    (N : ι → Type*) [∀ i, AddCommGroup (N i)] [∀ i, Module (A i) (N i)]
    (d : ι → ℕ) (b : ∀ i, Module.Basis (Fin (d i)) (A i) (N i)) :
    Module.Projective ((i : ι) → A i) ((i : ι) → N i) := by
  let R := (i : ι) → A i
  let M := (i : ι) → N i
  let D : ℕ := Finset.univ.sup d
  have hd : ∀ i : ι, d i ≤ D := fun i => Finset.le_sup (Finset.mem_univ i)
  -- Embed `M` as a direct summand of the free `R`-module `Fin D → R`.
  let ιMap : M →ₗ[R] (Fin D → R) :=
    { toFun := fun x k i => if hk : k.1 < d i then (b i).repr (x i) ⟨k.1, hk⟩ else 0
      map_add' := fun x y => by
        funext k i
        change (if hk : k.1 < d i then (b i).repr (x i + y i) ⟨k.1, hk⟩ else 0) =
          (if hk : k.1 < d i then (b i).repr (x i) ⟨k.1, hk⟩ else 0) +
            (if hk : k.1 < d i then (b i).repr (y i) ⟨k.1, hk⟩ else 0)
        by_cases hk : k.1 < d i <;> simp [hk, map_add]
      map_smul' := fun r x => by
        funext k i
        change (if hk : k.1 < d i then (b i).repr (r i • x i) ⟨k.1, hk⟩ else 0) =
          r i * (if hk : k.1 < d i then (b i).repr (x i) ⟨k.1, hk⟩ else 0)
        by_cases hk : k.1 < d i <;> simp [hk, map_smul, smul_eq_mul] }
  let πMap : (Fin D → R) →ₗ[R] M :=
    { toFun := fun f i => ∑ j : Fin (d i), f ⟨j.1, Nat.lt_of_lt_of_le j.2 (hd i)⟩ i • b i j
      map_add' := fun f g => by
        funext i
        change ∑ j : Fin (d i), (f ⟨j.1, _⟩ i + g ⟨j.1, _⟩ i) • b i j =
          (∑ j : Fin (d i), f ⟨j.1, _⟩ i • b i j) + ∑ j : Fin (d i), g ⟨j.1, _⟩ i • b i j
        simp only [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r f => by
        funext i
        change ∑ j : Fin (d i), (r i * f ⟨j.1, _⟩ i) • b i j =
          r i • ∑ j : Fin (d i), f ⟨j.1, _⟩ i • b i j
        simp only [mul_smul, Finset.smul_sum] }
  have hsec : πMap.comp ιMap = LinearMap.id := by
    ext x i
    change ∑ j : Fin (d i),
      (if hk : j.1 < d i then (b i).repr (x i) ⟨j.1, hk⟩ else 0) • b i j = x i
    have hsum : ∑ j : Fin (d i),
        (if hk : j.1 < d i then (b i).repr (x i) ⟨j.1, hk⟩ else 0) • b i j =
        ∑ j : Fin (d i), (b i).repr (x i) j • b i j :=
      Finset.sum_congr rfl fun j _ => by simp [j.2]
    rw [hsum, (b i).sum_repr]
  exact Module.Projective.of_split ιMap πMap hsec

end StronglyDivisible

end New.Congruences.FontaineLaffaille
