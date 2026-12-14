/-
Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
-/
import New.Congruences.FontaineLaffaille.O5ChartFreeClosure

/-!
# General Unramified Crystalline Comparison (`B_cris`-Comparison for Arbitrary Residue Degree `f ≥ 1`)

The strongly divisible lattices and the `B_cris`-comparison isomorphism of
`O4CrystallineComparison.lean` are constructed there under the restriction `f = 1`
(`hsurj : Function.Surjective toGp` / `BmaxFixed Γ = ℚ_[p]`). This module constructs them for any
unramified local field `Γ` of arbitrary finite residue degree `f ≥ 1` (`IsUnramifiedBase Γ`, in
particular `IsUnramifiedLocalField Γ` and `unramifiedSubgroup p f` with
`K₀ = BmaxFixed Γ ≃ₐ[ℚ_[p]] ℚ_[p](μ_{p^f - 1})`), without charts:

1. **Ring of Integers `𝒪_{K₀} = BmaxFixedInt Γ` (`Section 1`)**:
   - Defines `BmaxFixedInt Γ := { c ∈ BmaxFixed Γ | ∃ a : Ainf, algebraMap Ainf Bmax a = c.1 }`
     as a `ℤ_[p]`-subalgebra of `K₀ = BmaxFixed Γ`.
   - Proves `BmaxFixedInt Γ` is finite free over `ℤ_[p]` of rank `[K₀ : ℚ_[p]]`, Noetherian,
     a PID (`IsPrincipalIdealRing`, every nonzero element is `p^m * u`), and carries the
     Frobenius automorphism `BmaxFixedInt.frobEquiv Γ` of order `[K₀ : ℚ_[p]]`.
   - Constructs canonical `Γ`-invariant, `φ`-equivariant embeddings
     `toAinf : 𝒪_{K₀} →ₐ[ℤ_[p]] A_inf`, `toAcris : 𝒪_{K₀} →ₐ[ℤ_[p]] A_cris`,
     `toBcris : 𝒪_{K₀} →ₐ[ℤ_[p]] B_cris`, and `BmaxFixed.toBcris : K₀ →+* B_cris`.

2. **General Unramified `D_cris` Dimension & `K₀`-Structure (`Section 2`)**:
   - Proves `Dcris.finiteDimensional_K0_and_finrank_of_isCrystalline` for arbitrary
     `IsUnramifiedBase Γ` (no `hK0` assumption):
     `FiniteDimensional K₀ (Dcris ρ)`, `finrank K₀ (Dcris ρ) = Fintype.card ι`,
     `FiniteDimensional ℚ_[p] (Dcris ρ)`, and
     `finrank ℚ_[p] (Dcris ρ) = finrank ℚ_[p] K₀ * Fintype.card ι`
     (and `= f * Fintype.card ι` when `localFieldOf Γ = unramifiedField p f`).
   - Proves `Dcris.liftToBcris` is `K₀`-linear (and `𝒪_{K₀}`-linear) with respect to
     `BmaxFixed.toBcris` / `BmaxFixedInt.toBcris`.

3. **Unramified Strongly Divisible `𝒪_{K₀}`-Lattices (`Section 3`)**:
   - Packages `Dcris ρ` as a `SemilinearFilteredPhiModule` over `(𝒪_{K₀}, K₀, φ)`.
   - Defines `IsStronglyDivisibleO ρ M₀`, `toFLModuleO : FLModule 𝒪_{K₀} φ p`, proves
     automatic saturation (`IsStronglyDivisibleO.isSaturatedO`), freeness of rank `Fintype.card ι`
     over the PID `𝒪_{K₀}`, and existence
     `Dcris.exists_isStronglyDivisibleO_of_isCrystalline` for arbitrary `IsUnramifiedBase Γ`.

4. **Unramified `B_cris`-Comparison Isomorphism `eComp` over `B_cris` (`Section 4`)**:
   - Constructs `AcrisPeriodTargetUnram Γ : FLPeriodTarget 𝒪_{K₀} φ p Γ`.
   - Constructs `IsStronglyDivisibleO.bcrisCompEquiv_of_isCrystalline`:
     `(Bcris ⊗[𝒪_{K₀}] M₀) ≃ₗ[Bcris] (Bcris ⊗[ℤ_[p]] T)` for arbitrary `IsUnramifiedBase Γ`.
   - Proves all four compatibilities for arbitrary `f ≥ 1`:
     `heComp_gal`, `heComp_frob`, `heComp_toBmax`, and `hfil0` (`BdRPlus`-integrality via
     filtered inverse `bcrisCompEquiv_symm_filtered` and `compToBcrisDualO_mem_BdRPlus_of_filtered`).

5. **Lattices and Comparison for `f ≥ 1`; an `f = 2` Rank-2 Example (`Section 5`)**:
   - Proves `exists_stronglyDivisible_and_bcrisComp_of_isCrystalline_unram` (for any
     `IsUnramifiedBase Γ`), plus corollaries for `IsUnramifiedLocalField Γ` and
     `unramifiedSubgroup p f` (`f : ℕ+`), with no `hsurj` restriction and no Kummer-chart imports.
   - States the `f = 2`, rank-2 case of these results on `unramifiedSubgroup p 2`.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 400000

namespace New.Congruences.FontaineLaffaille

open New New.Period New.Lift New.Variety TensorProduct
open New.Congruences.FontaineLaffaille.O5ChartFree

/-! ============================================================================================
## Section 1: Ring of Integers `𝒪_{K₀} = BmaxFixedInt Γ`, PID Property, and `A_cris`/`B_cris` Maps
============================================================================================ -/

section BmaxFixedIntTheory

variable {p : ℕ} [hp : ThePrime p]

/-- `algebraMap Ainf Bmax` is injective (since `Ainf → Bmax → BdR` is injective). -/
lemma algebraMap_ainf_bmax_injective :
    Function.Injective (algebraMap (Ainf (p := p)) (Bmax (p := p))) := by
  intro a b hab
  apply (algebraMap.coe_inj (Ainf (p := p)) (BdR (p := p))).mp
  change algebraMap (Ainf (p := p)) (BdR (p := p)) a =
    algebraMap (Ainf (p := p)) (BdR (p := p)) b
  rw [IsScalarTower.algebraMap_apply (Ainf (p := p)) (Bmax (p := p)) (BdR (p := p)),
    IsScalarTower.algebraMap_apply (Ainf (p := p)) (Bmax (p := p)) (BdR (p := p)), hab]

variable (Γ : Type*) [Group Γ] [OverGp Γ p]

/-- The ring of integers `𝒪_{K₀} = BmaxFixedInt Γ` of `K₀ = BmaxFixed Γ`: elements of
`BmaxFixed Γ` that lie in the image of `A_inf → B_max` (equivalently `W(𝔽_{p^f})`). -/
def BmaxFixedInt : Subalgebra ℤ_[p] (BmaxFixed (p := p) Γ) where
  carrier := {c : BmaxFixed (p := p) Γ |
    ∃ a : Ainf (p := p), algebraMap (Ainf (p := p)) (Bmax (p := p)) a = c.1}
  mul_mem' := by
    rintro c₁ c₂ ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩
    exact ⟨a₁ * a₂, by rw [map_mul, ha₁, ha₂]; rfl⟩
  one_mem' := ⟨1, map_one _⟩
  add_mem' := by
    rintro c₁ c₂ ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩
    exact ⟨a₁ + a₂, by rw [map_add, ha₁, ha₂]; rfl⟩
  zero_mem' := ⟨0, map_zero _⟩
  algebraMap_mem' z := ⟨algebraMap ℤ_[p] (Ainf (p := p)) z, by
    rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (BmaxFixed (p := p) Γ)]
    change algebraMap (Ainf (p := p)) (Bmax (p := p)) (algebraMap ℤ_[p] (Ainf (p := p)) z) =
      algebraMap ℚ_[p] (Bmax (p := p)) (algebraMap ℤ_[p] ℚ_[p] z)
    rw [← IsScalarTower.algebraMap_apply ℤ_[p] (Ainf (p := p)) (Bmax (p := p)),
      ← IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Bmax (p := p))]⟩

variable {Γ}

lemma BmaxFixedInt.mem_iff {c : BmaxFixed (p := p) Γ} :
    c ∈ BmaxFixedInt (p := p) Γ ↔
      ∃ a : Ainf (p := p), algebraMap (Ainf (p := p)) (Bmax (p := p)) a = c.1 :=
  Iff.rfl

instance BmaxFixedInt.instIsDomain : IsDomain (BmaxFixedInt (p := p) Γ) :=
  inferInstance

/-- Canonical `ℤ_[p]`-algebra embedding `𝒪_{K₀} = BmaxFixedInt Γ →ₐ[ℤ_[p]] A_inf`. -/
def BmaxFixedInt.toAinf (Γ : Type*) [Group Γ] [OverGp Γ p] :
    BmaxFixedInt (p := p) Γ →ₐ[ℤ_[p]] Ainf (p := p) where
  toFun c := c.2.choose
  map_one' := algebraMap_ainf_bmax_injective (p := p) (by
    rw [(1 : BmaxFixedInt (p := p) Γ).2.choose_spec, map_one]; rfl)
  map_mul' x y := algebraMap_ainf_bmax_injective (p := p) (by
    rw [(x * y).2.choose_spec, map_mul, x.2.choose_spec, y.2.choose_spec]; rfl)
  map_zero' := algebraMap_ainf_bmax_injective (p := p) (by
    rw [(0 : BmaxFixedInt (p := p) Γ).2.choose_spec, map_zero]; rfl)
  map_add' x y := algebraMap_ainf_bmax_injective (p := p) (by
    rw [(x + y).2.choose_spec, map_add, x.2.choose_spec, y.2.choose_spec]; rfl)
  commutes' z := algebraMap_ainf_bmax_injective (p := p) (by
    rw [(algebraMap ℤ_[p] (BmaxFixedInt (p := p) Γ) z).2.choose_spec]
    change (algebraMap ℤ_[p] (BmaxFixed (p := p) Γ) z).1 =
      algebraMap (Ainf (p := p)) (Bmax (p := p)) (algebraMap ℤ_[p] (Ainf (p := p)) z)
    rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (BmaxFixed (p := p) Γ)]
    change algebraMap ℚ_[p] (Bmax (p := p)) (algebraMap ℤ_[p] ℚ_[p] z) =
      algebraMap (Ainf (p := p)) (Bmax (p := p)) (algebraMap ℤ_[p] (Ainf (p := p)) z)
    rw [← IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Bmax (p := p)),
      ← IsScalarTower.algebraMap_apply ℤ_[p] (Ainf (p := p)) (Bmax (p := p))])

@[simp]
lemma BmaxFixedInt.algebraMap_toAinf (c : BmaxFixedInt (p := p) Γ) :
    algebraMap (Ainf (p := p)) (Bmax (p := p)) (BmaxFixedInt.toAinf (p := p) Γ c) = c.1.1 :=
  c.2.choose_spec

lemma BmaxFixedInt.toAinf_injective (Γ : Type*) [Group Γ] [OverGp Γ p] :
    Function.Injective (BmaxFixedInt.toAinf (p := p) Γ) := by
  intro x y hxy
  apply Subtype.ext
  apply Subtype.ext
  rw [← BmaxFixedInt.algebraMap_toAinf x, ← BmaxFixedInt.algebraMap_toAinf y, hxy]

/-- Every element of `BmaxFixedInt Γ` maps to a `Γ`-invariant element of `A_inf`. -/
lemma BmaxFixedInt.toAinf_galAct (g : Γ) (c : BmaxFixedInt (p := p) Γ) :
    toGp g • BmaxFixedInt.toAinf (p := p) Γ c = BmaxFixedInt.toAinf (p := p) Γ c := by
  apply algebraMap_ainf_bmax_injective (p := p)
  rw [show algebraMap (Ainf (p := p)) (Bmax (p := p)) (toGp g • BmaxFixedInt.toAinf (p := p) Γ c) =
      toGp g • algebraMap (Ainf (p := p)) (Bmax (p := p)) (BmaxFixedInt.toAinf (p := p) Γ c) from
    (smul_algebraMap_eq_algebraMap_smul (toGp g) _).symm,
    BmaxFixedInt.algebraMap_toAinf, c.1.2 g]

/-- Canonical `ℤ_[p]`-algebra embedding `𝒪_{K₀} = BmaxFixedInt Γ →ₐ[ℤ_[p]] A_cris`. -/
def BmaxFixedInt.toAcris (Γ : Type*) [Group Γ] [OverGp Γ p] :
    BmaxFixedInt (p := p) Γ →ₐ[ℤ_[p]] Acris (p := p) :=
  (Acris.ofAinf (p := p)).comp (BmaxFixedInt.toAinf (p := p) Γ)

/-- Canonical `ℤ_[p]`-algebra embedding `𝒪_{K₀} = BmaxFixedInt Γ →ₐ[ℤ_[p]] B_cris`. -/
def BmaxFixedInt.toBcris (Γ : Type*) [Group Γ] [OverGp Γ p] :
    BmaxFixedInt (p := p) Γ →ₐ[ℤ_[p]] Bcris (p := p) :=
  (IsScalarTower.toAlgHom ℤ_[p] (Acris (p := p)) (Bcris (p := p))).comp
    (BmaxFixedInt.toAcris (p := p) Γ)

/-- Canonical `ℤ_[p]`-algebra embedding `𝒪_{K₀} = BmaxFixedInt Γ →ₐ[ℤ_[p]] B_max`. -/
def BmaxFixedInt.toBmax (Γ : Type*) [Group Γ] [OverGp Γ p] :
    BmaxFixedInt (p := p) Γ →ₐ[ℤ_[p]] Bmax (p := p) :=
  ((BmaxFixed (p := p) Γ).val.restrictScalars ℤ_[p]).comp (BmaxFixedInt (p := p) Γ).val

@[simp]
lemma BmaxFixedInt.toBmax_apply (c : BmaxFixedInt (p := p) Γ) :
    BmaxFixedInt.toBmax (p := p) Γ c = c.1.1 := rfl

/-- `Bcris.toBmax ∘ BmaxFixedInt.toBcris = BmaxFixedInt.toBmax`. -/
@[simp]
lemma BmaxFixedInt.toBmax_toBcris (c : BmaxFixedInt (p := p) Γ) :
    Bcris.toBmax (p := p) (BmaxFixedInt.toBcris (p := p) Γ c) = c.1.1 := by
  change Bcris.toBmax (algebraMap (Acris (p := p)) (Bcris (p := p))
    (Acris.ofAinf (BmaxFixedInt.toAinf (p := p) Γ c))) = c.1.1
  rw [Bcris.toBmax_algebraMap]
  change algebraMap (BPlus (p := p)) (Bmax (p := p))
    (algebraMap (Amax (p := p)) (BPlus (p := p))
      (Acris.toAmax (Acris.ofAinf (BmaxFixedInt.toAinf (p := p) Γ c)))) = c.1.1
  rw [Acris.toAmax_ofAinf', ← IsScalarTower.algebraMap_apply (Ainf (p := p)) (Amax (p := p)) (BPlus (p := p)),
    ← IsScalarTower.algebraMap_apply (Ainf (p := p)) (BPlus (p := p)) (Bmax (p := p)),
    BmaxFixedInt.algebraMap_toAinf]

/-- `Acris.galAct (toGp g)` fixes `BmaxFixedInt.toAcris c`. -/
lemma BmaxFixedInt.toAcris_galAct (g : Γ) (c : BmaxFixedInt (p := p) Γ) :
    Acris.galAct (p := p) (toGp g) (BmaxFixedInt.toAcris (p := p) Γ c) =
      BmaxFixedInt.toAcris (p := p) Γ c := by
  change Acris.act (1, toGp g) (Acris.ofAinf (BmaxFixedInt.toAinf (p := p) Γ c)) = _
  rw [Acris.act_ofAinf]
  change Acris.ofAinf (toGp g • BmaxFixedInt.toAinf (p := p) Γ c) = _
  rw [BmaxFixedInt.toAinf_galAct]
  rfl

/-- `Bcris.galActHom (toGp g)` fixes `BmaxFixedInt.toBcris c`. -/
lemma BmaxFixedInt.toBcris_galAct (g : Γ) (c : BmaxFixedInt (p := p) Γ) :
    Bcris.galActHom (p := p) (toGp g) (BmaxFixedInt.toBcris (p := p) Γ c) =
      BmaxFixedInt.toBcris (p := p) Γ c := by
  change Bcris.galActHom (p := p) (toGp g)
    (algebraMap (Acris (p := p)) (Bcris (p := p)) (BmaxFixedInt.toAcris (p := p) Γ c)) = _
  rw [Bcris.galActHom_algebraMap, BmaxFixedInt.toAcris_galAct]
  rfl

/-- `BmaxFixed.frobEquiv Γ` maps `BmaxFixedInt Γ` into itself. -/
lemma BmaxFixedInt.frob_mem {c : BmaxFixed (p := p) Γ} (hc : c ∈ BmaxFixedInt (p := p) Γ) :
    BmaxFixed.frobEquiv (p := p) (Γ := Γ) c ∈ BmaxFixedInt (p := p) Γ := by
  rcases hc with ⟨a, ha⟩
  refine ⟨frobEnd a, ?_⟩
  rw [← Bmax.frobEnd_algebraMap_Ainf, ha]
  rfl

/-- `BmaxFixed.frobEquiv Γ` maps `BmaxFixedInt Γ` bijectively onto itself (since `frobEquiv` has
finite order). -/
lemma BmaxFixedInt.frob_symm_mem {c : BmaxFixed (p := p) Γ} (hc : c ∈ BmaxFixedInt (p := p) Γ) :
    (BmaxFixed.frobEquiv (p := p) (Γ := Γ)).symm c ∈ BmaxFixedInt (p := p) Γ := by
  let σ := BmaxFixed.frobEquiv (p := p) (Γ := Γ)
  have hfin : Finite (BmaxFixed (p := p) Γ ≃ₐ[ℚ_[p]] BmaxFixed (p := p) Γ) := inferInstance
  have hord : IsOfFinOrder σ := isOfFinOrder_of_finite σ
  have hpos : 0 < orderOf σ := hord.orderOf_pos
  have hpow : σ ^ orderOf σ = 1 := pow_orderOf_eq_one σ
  have hsymm_eq : σ.symm c = (σ ^ (orderOf σ - 1)) c := by
    apply σ.injective
    rw [AlgEquiv.apply_symm_apply, ← AlgEquiv.mul_apply, ← pow_succ',
      Nat.sub_add_cancel hpos, hpow]
    rfl
  rw [hsymm_eq]
  have hiter : ∀ (n : ℕ) (x : BmaxFixed (p := p) Γ),
      x ∈ BmaxFixedInt (p := p) Γ → (σ ^ n) x ∈ BmaxFixedInt (p := p) Γ := by
    intro n
    induction n with
    | zero => intro x hx; simpa using hx
    | succ n ih =>
      intro x hx
      rw [pow_succ', AlgEquiv.mul_apply]
      exact BmaxFixedInt.frob_mem (ih x hx)
  exact hiter (orderOf σ - 1) c hc

/-- Frobenius `ℤ_[p]`-algebra automorphism `φ : 𝒪_{K₀} ≃ₐ[ℤ_[p]] 𝒪_{K₀}`. -/
def BmaxFixedInt.frobEquiv (Γ : Type*) [Group Γ] [OverGp Γ p] :
    BmaxFixedInt (p := p) Γ ≃ₐ[ℤ_[p]] BmaxFixedInt (p := p) Γ where
  toFun c := ⟨BmaxFixed.frobEquiv (p := p) (Γ := Γ) c.1, BmaxFixedInt.frob_mem c.2⟩
  invFun c := ⟨(BmaxFixed.frobEquiv (p := p) (Γ := Γ)).symm c.1, BmaxFixedInt.frob_symm_mem c.2⟩
  left_inv c := Subtype.ext ((BmaxFixed.frobEquiv (p := p) (Γ := Γ)).symm_apply_apply c.1)
  right_inv c := Subtype.ext ((BmaxFixed.frobEquiv (p := p) (Γ := Γ)).apply_symm_apply c.1)
  map_mul' x y := Subtype.ext (map_mul (BmaxFixed.frobEquiv (p := p) (Γ := Γ)) x.1 y.1)
  map_add' x y := Subtype.ext (map_add (BmaxFixed.frobEquiv (p := p) (Γ := Γ)) x.1 y.1)
  commutes' z := Subtype.ext (by
    change BmaxFixed.frobEquiv (p := p) (Γ := Γ) (algebraMap ℤ_[p] (BmaxFixed (p := p) Γ) z) =
      algebraMap ℤ_[p] (BmaxFixed (p := p) Γ) z
    rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (BmaxFixed (p := p) Γ),
      AlgEquiv.commutes])

/-- Frobenius ring endomorphism `φ : 𝒪_{K₀} →+* 𝒪_{K₀}`. -/
abbrev BmaxFixedInt.frobHom (Γ : Type*) [Group Γ] [OverGp Γ p] :
    BmaxFixedInt (p := p) Γ →+* BmaxFixedInt (p := p) Γ :=
  (BmaxFixedInt.frobEquiv (p := p) Γ).toRingHom

@[simp]
lemma BmaxFixedInt.frobEquiv_val (c : BmaxFixedInt (p := p) Γ) :
    (BmaxFixedInt.frobEquiv (p := p) Γ c).1 = BmaxFixed.frobEquiv (p := p) (Γ := Γ) c.1 := rfl

lemma BmaxFixedInt.toAinf_frob (c : BmaxFixedInt (p := p) Γ) :
    BmaxFixedInt.toAinf (p := p) Γ (BmaxFixedInt.frobEquiv (p := p) Γ c) =
      frobEnd (BmaxFixedInt.toAinf (p := p) Γ c) := by
  apply algebraMap_ainf_bmax_injective (p := p)
  rw [BmaxFixedInt.algebraMap_toAinf, ← Bmax.frobEnd_algebraMap_Ainf,
    BmaxFixedInt.algebraMap_toAinf]
  rfl

lemma BmaxFixedInt.toAcris_frob (c : BmaxFixedInt (p := p) Γ) :
    BmaxFixedInt.toAcris (p := p) Γ (BmaxFixedInt.frobEquiv (p := p) Γ c) =
      Acris.frob (BmaxFixedInt.toAcris (p := p) Γ c) := by
  change Acris.ofAinf (BmaxFixedInt.toAinf (p := p) Γ (BmaxFixedInt.frobEquiv (p := p) Γ c)) =
    Acris.act (Multiplicative.ofAdd 1, 1) (Acris.ofAinf (BmaxFixedInt.toAinf (p := p) Γ c))
  rw [Acris.act_ofAinf, BmaxFixedInt.toAinf_frob]
  rfl

lemma BmaxFixedInt.toBcris_frob (c : BmaxFixedInt (p := p) Γ) :
    BmaxFixedInt.toBcris (p := p) Γ (BmaxFixedInt.frobEquiv (p := p) Γ c) =
      Bcris.frob (BmaxFixedInt.toBcris (p := p) Γ c) := by
  change algebraMap (Acris (p := p)) (Bcris (p := p))
      (BmaxFixedInt.toAcris (p := p) Γ (BmaxFixedInt.frobEquiv (p := p) Γ c)) =
    Bcris.frob (algebraMap (Acris (p := p)) (Bcris (p := p)) (BmaxFixedInt.toAcris (p := p) Γ c))
  rw [Bcris.frob_algebraMap, BmaxFixedInt.toAcris_frob]

/-- Canonical ring homomorphism `K₀ = BmaxFixed Γ →+* B_cris` via Frobenius descent
`c ↦ Bmax.frobToBcris ((φ⁻¹ c).1)`. -/
def BmaxFixed.toBcris (Γ : Type*) [Group Γ] [OverGp Γ p] :
    BmaxFixed (p := p) Γ →+* Bcris (p := p) :=
  ((Bmax.frobToBcris (p := p)).toRingHom.comp (BmaxFixed (p := p) Γ).val.toRingHom).comp
    (BmaxFixed.frobEquiv (p := p) (Γ := Γ)).symm.toRingHom

@[simp]
lemma BmaxFixed.toBcris_apply (c : BmaxFixed (p := p) Γ) :
    BmaxFixed.toBcris (p := p) Γ c =
      Bmax.frobToBcris (p := p) ((BmaxFixed.frobEquiv (p := p) (Γ := Γ)).symm c).1 := rfl

lemma BmaxFixed.toBmax_toBcris (c : BmaxFixed (p := p) Γ) :
    Bcris.toBmax (p := p) (BmaxFixed.toBcris (p := p) Γ c) = c.1 := by
  rw [BmaxFixed.toBcris_apply, Bcris.toBmax_frobToBcris]
  change (BmaxFixed.frobEquiv (p := p) (Γ := Γ)
    ((BmaxFixed.frobEquiv (p := p) (Γ := Γ)).symm c)).1 = c.1
  rw [AlgEquiv.apply_symm_apply]

lemma BmaxFixed.frob_toBcris (c : BmaxFixed (p := p) Γ) :
    Bcris.frob (p := p) (BmaxFixed.toBcris (p := p) Γ c) =
      BmaxFixed.toBcris (p := p) Γ (BmaxFixed.frobEquiv (p := p) (Γ := Γ) c) := by
  rw [BmaxFixed.toBcris_apply, BmaxFixed.toBcris_apply, AlgEquiv.symm_apply_apply,
    Bcris.frob_frobToBcris]
  change Bmax.frobToBcris (BmaxFixed.frobEquiv (p := p) (Γ := Γ)
    ((BmaxFixed.frobEquiv (p := p) (Γ := Γ)).symm c)).1 = Bmax.frobToBcris c.1
  rw [AlgEquiv.apply_symm_apply]

lemma BmaxFixed.galAct_toBcris (g : Γ) (c : BmaxFixed (p := p) Γ) :
    Bcris.galActHom (p := p) (toGp g) (BmaxFixed.toBcris (p := p) Γ c) =
      BmaxFixed.toBcris (p := p) Γ c := by
  rw [BmaxFixed.toBcris_apply]
  change toGp g • Bmax.frobToBcris ((BmaxFixed.frobEquiv (p := p) (Γ := Γ)).symm c).1 = _
  rw [← Bmax.frobToBcris_galAct, ((BmaxFixed.frobEquiv (p := p) (Γ := Γ)).symm c).2 g]

/-- On `𝒪_{K₀} = BmaxFixedInt Γ`, `BmaxFixed.toBcris` agrees with `BmaxFixedInt.toBcris`. -/
lemma BmaxFixedInt.toBcris_eq_bmaxFixed_toBcris (c : BmaxFixedInt (p := p) Γ) :
    BmaxFixed.toBcris (p := p) Γ c.1 = BmaxFixedInt.toBcris (p := p) Γ c := by
  let b : BmaxFixedInt (p := p) Γ := (BmaxFixedInt.frobEquiv (p := p) Γ).symm c
  have hbc : BmaxFixedInt.frobEquiv (p := p) Γ b = c :=
    (BmaxFixedInt.frobEquiv (p := p) Γ).apply_symm_apply c
  have hb_val : ((BmaxFixed.frobEquiv (p := p) (Γ := Γ)).symm c.1).1 =
      algebraMap (Ainf (p := p)) (Bmax (p := p)) (BmaxFixedInt.toAinf (p := p) Γ b) := by
    rw [BmaxFixedInt.algebraMap_toAinf]; rfl
  rw [BmaxFixed.toBcris_apply, hb_val,
    IsScalarTower.algebraMap_apply (Ainf (p := p)) (BPlus (p := p)) (Bmax (p := p)),
    Bmax.frobToBcris_algebraMap_bplus,
    IsScalarTower.algebraMap_apply (Ainf (p := p)) (Amax (p := p)) (BPlus (p := p)),
    BPlus.frobToBcris_algebraMap_amax, Amax.frobToAcris_algebraMap_ainf]
  change algebraMap (Acris (p := p)) (Bcris (p := p))
      (Acris.frob (BmaxFixedInt.toAcris (p := p) Γ b)) =
    BmaxFixedInt.toBcris (p := p) Γ c
  rw [← BmaxFixedInt.toAcris_frob, hbc]
  rfl

/-- Every element of `K₀ = BmaxFixed Γ` can be cleared into `𝒪_{K₀} = BmaxFixedInt Γ` by a power of `p`. -/
lemma BmaxFixedInt.exists_pow_p_mul_mem (c : BmaxFixed (p := p) Γ) :
    ∃ k : ℕ, ((p : ℚ_[p]) ^ k) • c ∈ BmaxFixedInt (p := p) Γ := by
  obtain ⟨f, n, w, hw⟩ := BmaxFixedCF.exists_witt_chartFree (p := p) (BmaxFixed.algEquivCF (p := p) Γ c)
  refine ⟨n, algebraMap (WittFq (p := p) f) (Ainf (p := p)) w, ?_⟩
  rw [← hw, BmaxFixed.algEquivCF_val]
  change (p : Bmax (p := p)) ^ n * c.1 = ((p : ℚ_[p]) ^ n) • c.1
  rw [Algebra.smul_def]
  simp

/-- `𝒪_{K₀} = BmaxFixedInt Γ` spans `K₀ = BmaxFixed Γ` over `ℚ_[p]`. -/
lemma BmaxFixedInt.span_eq_top (Γ : Type*) [Group Γ] [OverGp Γ p] :
    Submodule.span ℚ_[p] ((algebraMap (BmaxFixedInt (p := p) Γ) (BmaxFixed (p := p) Γ)) '' Set.univ) = ⊤ := by
  rw [eq_top_iff]
  intro c _
  obtain ⟨k, hk⟩ := BmaxFixedInt.exists_pow_p_mul_mem (p := p) c
  have hpk : ((p : ℚ_[p]) ^ k) ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have hEq : c = ((p : ℚ_[p]) ^ k)⁻¹ • (((p : ℚ_[p]) ^ k) • c) := by
    rw [smul_smul, inv_mul_cancel₀ hpk, one_smul]
  rw [hEq]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨_, hk⟩, Set.mem_univ _, rfl⟩)

/-- `𝒪_{K₀} = BmaxFixedInt Γ` is finitely generated over `ℤ_[p]` (via `p`-adic separatedness in `A_inf`). -/
instance BmaxFixedInt.instModuleFiniteZp (Γ : Type*) [Group Γ] [OverGp Γ p] :
    Module.Finite ℤ_[p] (BmaxFixedInt (p := p) Γ) := by
  have hsep : ∀ x ∈ (BmaxFixedInt (p := p) Γ).toSubmodule,
      (∀ k : ℕ, ∃ y ∈ (BmaxFixedInt (p := p) Γ).toSubmodule, ((p : ℤ_[p]) ^ k) • y = x) → x = 0 := by
    intro x hx hdiv
    have hcoeff : ∀ n : ℕ, (BmaxFixedInt.toAinf (p := p) Γ ⟨x, hx⟩).coeff n = 0 := by
      intro n
      obtain ⟨y, hy, hyx⟩ := hdiv (n + 1)
      have hsub : (⟨x, hx⟩ : BmaxFixedInt (p := p) Γ) =
          (p : BmaxFixedInt (p := p) Γ) ^ (n + 1) * ⟨y, hy⟩ := by
        apply Subtype.ext
        change x = ((p : BmaxFixed (p := p) Γ) ^ (n + 1)) * y
        rw [← hyx, Algebra.smul_def, map_pow, map_natCast]
      have hdvd : (p : WittVector p (OFlat (p := p))) ^ (n + 1) ∣
          BmaxFixedInt.toAinf (p := p) Γ ⟨x, hx⟩ - 0 := by
        rw [sub_zero, hsub, map_mul, map_pow, map_natCast]
        exact dvd_mul_right _ _
      rw [Witt.pow_dvd_sub_iff_coeff_eq] at hdvd
      simpa using hdvd n (Nat.lt_succ_self n)
    have ha0 : BmaxFixedInt.toAinf (p := p) Γ ⟨x, hx⟩ = 0 :=
      WittVector.ext fun n => by simpa using hcoeff n
    have hx0 : (⟨x, hx⟩ : BmaxFixedInt (p := p) Γ) = 0 :=
      BmaxFixedInt.toAinf_injective (p := p) Γ (ha0.trans (map_zero _).symm)
    exact congrArg Subtype.val hx0
  have hfg : (BmaxFixedInt (p := p) Γ).toSubmodule.FG :=
    Submodule.fg_of_padic_separated (p := p) (V := BmaxFixed (p := p) Γ)
      (BmaxFixedInt (p := p) Γ).toSubmodule hsep
  exact Module.Finite.iff_fg.mpr hfg

/-- `𝒪_{K₀} = BmaxFixedInt Γ` is Noetherian (finite over `ℤ_[p]`). -/
instance BmaxFixedInt.instIsNoetherianRing (Γ : Type*) [Group Γ] [OverGp Γ p] :
    IsNoetherianRing (BmaxFixedInt (p := p) Γ) :=
  Algebra.FiniteType.isNoetherianRing ℤ_[p] (BmaxFixedInt (p := p) Γ)

/-- `𝒪_{K₀} = BmaxFixedInt Γ` is finite free over `ℤ_[p]`. -/
instance BmaxFixedInt.instModuleFreeZp (Γ : Type*) [Group Γ] [OverGp Γ p] :
    Module.Free ℤ_[p] (BmaxFixedInt (p := p) Γ) := by
  have _ : Module.IsTorsionFree ℤ_[p] (BmaxFixedInt (p := p) Γ) := by
    refine (Module.isTorsionFree_iff_smul_eq_zero (R := ℤ_[p]) (M := BmaxFixedInt (p := p) Γ)).mpr
      fun r x hrx => ?_
    have h1 : (algebraMap ℤ_[p] ℚ_[p] r) • x.1 = 0 := by
      rw [algebraMap_smul]; exact congrArg Subtype.val hrx
    rcases smul_eq_zero.mp h1 with hr | hx
    · exact Or.inl (FaithfulSMul.algebraMap_injective ℤ_[p] ℚ_[p] (hr.trans (map_zero _).symm))
    · exact Or.inr (Subtype.ext hx)
  exact Module.free_of_finite_type_torsion_free'

/-- Every nonzero element `x ∈ 𝒪_{K₀} = BmaxFixedInt Γ` factors as `p ^ m * u` with `m : ℕ`
and `u : (𝒪_{K₀})ˣ`. -/
theorem BmaxFixedInt.exists_p_pow_mul_unit {x : BmaxFixedInt (p := p) Γ} (hx : x ≠ 0) :
    ∃ (m : ℕ) (u : (BmaxFixedInt (p := p) Γ)ˣ),
      x = (p : BmaxFixedInt (p := p) Γ) ^ m * u.val := by
  have hx1 : x.1 ≠ 0 := fun h => hx (Subtype.ext h)
  obtain ⟨m, uA, hm⟩ := BmaxFixed.exists_p_zpow_mul_ainfUnit (p := p) hx1
  have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  -- Show `0 ≤ m`: otherwise `p ^ (-m) * toAinf x = uA` in `Ainf`, contradicting `IsUnit uA`.
  have hm_nonneg : 0 ≤ m := by
    by_contra hlt
    push Not at hlt
    let k : ℕ := (-m).toNat
    have hk_pos : 0 < k := by omega
    have hk_eq : (k : ℤ) = -m := Int.toNat_of_nonneg (by omega)
    have hainf : (p : Ainf (p := p)) ^ k * BmaxFixedInt.toAinf (p := p) Γ x = uA.val := by
      apply algebraMap_ainf_bmax_injective (p := p)
      rw [map_mul, map_pow, map_natCast, BmaxFixedInt.algebraMap_toAinf, hm, ← mul_assoc]
      have hcancel : (p : Bmax (p := p)) ^ k *
          algebraMap ℚ_[p] (Bmax (p := p)) ((p : ℚ_[p]) ^ m) = 1 := by
        rw [show (p : Bmax (p := p)) ^ k =
            algebraMap ℚ_[p] (Bmax (p := p)) ((p : ℚ_[p]) ^ (k : ℤ)) by simp [zpow_natCast],
          ← map_mul, ← zpow_add₀ hp_ne, hk_eq, neg_add_cancel, zpow_zero, map_one]
      rw [hcancel, one_mul]
    have hconst : WittVector.constantCoeff uA.val = 0 := by
      rw [← hainf, map_mul, map_pow, map_natCast, CharP.cast_eq_zero,
        zero_pow (Nat.ne_of_gt hk_pos), zero_mul]
    have hunit_const : IsUnit (WittVector.constantCoeff uA.val) :=
      (Ainf.isUnit_iff_isUnit_constantCoeff (p := p)).mp uA.isUnit
    rw [hconst] at hunit_const
    exact not_isUnit_zero hunit_const
  let n : ℕ := m.toNat
  have hn_eq : (n : ℤ) = m := Int.toNat_of_nonneg hm_nonneg
  -- `uK := p^{-n} * x.1` lies in `BmaxFixedInt Γ` with inverse `p^n * (x.1)⁻¹` also in `BmaxFixedInt Γ`.
  let uK : BmaxFixed (p := p) Γ :=
    algebraMap ℚ_[p] (BmaxFixed (p := p) Γ) ((p : ℚ_[p]) ^ (-m)) * x.1
  have huK_val : uK.1 = algebraMap (Ainf (p := p)) (Bmax (p := p)) uA.val := by
    change algebraMap ℚ_[p] (Bmax (p := p)) ((p : ℚ_[p]) ^ (-m)) * x.1.1 = _
    rw [hm, ← mul_assoc, ← map_mul, ← zpow_add₀ hp_ne, neg_add_cancel, zpow_zero, map_one, one_mul]
  have huK_mem : uK ∈ BmaxFixedInt (p := p) Γ := ⟨uA.val, huK_val.symm⟩
  have huK_ne : uK ≠ 0 := by
    intro h0
    have h1 : algebraMap (Ainf (p := p)) (Bmax (p := p)) uA.val = 0 := by
      rw [← huK_val, h0]; rfl
    exact (uA.isUnit.map (algebraMap (Ainf (p := p)) (Bmax (p := p)))).ne_zero h1
  have huK_inv_val : (uK⁻¹).1 = algebraMap (Ainf (p := p)) (Bmax (p := p)) (uA⁻¹ : (Ainf (p := p))ˣ).val := by
    have hmul : uK.1 * (uK⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel₀ huK_ne)
    have hmul2 : uK.1 * algebraMap (Ainf (p := p)) (Bmax (p := p)) (uA⁻¹ : (Ainf (p := p))ˣ).val = 1 := by
      rw [huK_val, ← map_mul, Units.mul_inv, map_one]
    have hu_unit : IsUnit uK.1 := by
      rw [huK_val]; exact uA.isUnit.map (algebraMap (Ainf (p := p)) (Bmax (p := p)))
    exact hu_unit.mul_left_cancel (hmul.trans hmul2.symm)
  have huK_inv_mem : uK⁻¹ ∈ BmaxFixedInt (p := p) Γ := ⟨(uA⁻¹ : (Ainf (p := p))ˣ).val, huK_inv_val.symm⟩
  let u : (BmaxFixedInt (p := p) Γ)ˣ :=
    { val := ⟨uK, huK_mem⟩
      inv := ⟨uK⁻¹, huK_inv_mem⟩
      val_inv := Subtype.ext (mul_inv_cancel₀ huK_ne)
      inv_val := Subtype.ext (inv_mul_cancel₀ huK_ne) }
  refine ⟨n, u, Subtype.ext ?_⟩
  change x.1 = (p : BmaxFixed (p := p) Γ) ^ n * uK
  simp only [uK, ← mul_assoc]
  have hcancel : (p : BmaxFixed (p := p) Γ) ^ n *
      algebraMap ℚ_[p] (BmaxFixed (p := p) Γ) ((p : ℚ_[p]) ^ (-m)) = 1 := by
    rw [show (p : BmaxFixed (p := p) Γ) ^ n =
        algebraMap ℚ_[p] (BmaxFixed (p := p) Γ) ((p : ℚ_[p]) ^ (n : ℤ)) by simp [zpow_natCast],
      ← map_mul, ← zpow_add₀ hp_ne, hn_eq, add_neg_cancel, zpow_zero, map_one]
  rw [hcancel, one_mul]

/-- **`𝒪_{K₀} = BmaxFixedInt Γ` is a PID (`IsPrincipalIdealRing`)**. -/
instance BmaxFixedInt.instIsPrincipalIdealRing (Γ : Type*) [Group Γ] [OverGp Γ p] :
    IsPrincipalIdealRing (BmaxFixedInt (p := p) Γ) := by
  classical
  refine ⟨fun I => ?_⟩
  by_cases hI : I = ⊥
  · refine ⟨0, ?_⟩
    rw [hI, Submodule.span_zero_singleton]
  · have hex : ∃ n : ℕ, ∃ x ∈ I, x ≠ 0 ∧ ∃ u : (BmaxFixedInt (p := p) Γ)ˣ,
        x = (p : BmaxFixedInt (p := p) Γ) ^ n * u.val := by
      obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
      obtain ⟨n, u, hnu⟩ := BmaxFixedInt.exists_p_pow_mul_unit (p := p) hx0
      exact ⟨n, x, hxI, hx0, u, hnu⟩
    let n₀ : ℕ := Nat.find hex
    obtain ⟨x₀, hx₀I, _, u₀, hx₀_eq⟩ := Nat.find_spec hex
    refine ⟨x₀, le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem x₀ I).mpr hx₀I)⟩
    intro y hyI
    by_cases hy0 : y = 0
    · rw [hy0]; exact Ideal.zero_mem _
    · obtain ⟨n, u, hy_eq⟩ := BmaxFixedInt.exists_p_pow_mul_unit (p := p) hy0
      have hle : n₀ ≤ n := Nat.find_min' hex ⟨y, hyI, hy0, u, hy_eq⟩
      rw [Ideal.mem_span_singleton]
      refine ⟨(p : BmaxFixedInt (p := p) Γ) ^ (n - n₀) * (u₀⁻¹ * u).val, ?_⟩
      rw [hy_eq, hx₀_eq]
      calc (p : BmaxFixedInt (p := p) Γ) ^ n * u.val
          = ((p : BmaxFixedInt (p := p) Γ) ^ n₀ * (p : BmaxFixedInt (p := p) Γ) ^ (n - n₀)) *
              (u₀.val * (u₀⁻¹ * u).val) := by
            rw [← pow_add, Nat.add_sub_cancel' hle, ← Units.val_mul, ← mul_assoc, mul_inv_cancel, one_mul]
        _ = (p : BmaxFixedInt (p := p) Γ) ^ n₀ * u₀.val *
              ((p : BmaxFixedInt (p := p) Γ) ^ (n - n₀) * (u₀⁻¹ * u).val) := by ring

/-- `𝒪_{K₀}`-algebra structures on `A_cris`, `B_cris`, `B_max`, `B_dR⁺`, and `B_dR`
(compatible with `ℤ_[p]`). -/
instance BmaxFixedInt.instAlgebraAcris (Γ : Type*) [Group Γ] [OverGp Γ p] :
    Algebra (BmaxFixedInt (p := p) Γ) (Acris (p := p)) :=
  (BmaxFixedInt.toAcris (p := p) Γ).toRingHom.toAlgebra

instance BmaxFixedInt.instIsScalarTowerAcris (Γ : Type*) [Group Γ] [OverGp Γ p] :
    IsScalarTower ℤ_[p] (BmaxFixedInt (p := p) Γ) (Acris (p := p)) :=
  IsScalarTower.of_algebraMap_eq fun z =>
    ((BmaxFixedInt.toAcris (p := p) Γ).commutes z).symm

instance BmaxFixedInt.instAlgebraBcris (Γ : Type*) [Group Γ] [OverGp Γ p] :
    Algebra (BmaxFixedInt (p := p) Γ) (Bcris (p := p)) :=
  (BmaxFixedInt.toBcris (p := p) Γ).toRingHom.toAlgebra

instance BmaxFixedInt.instIsScalarTowerBcris (Γ : Type*) [Group Γ] [OverGp Γ p] :
    IsScalarTower ℤ_[p] (BmaxFixedInt (p := p) Γ) (Bcris (p := p)) :=
  IsScalarTower.of_algebraMap_eq fun z =>
    ((BmaxFixedInt.toBcris (p := p) Γ).commutes z).symm

instance BmaxFixedInt.instIsScalarTowerAcrisBcris (Γ : Type*) [Group Γ] [OverGp Γ p] :
    IsScalarTower (BmaxFixedInt (p := p) Γ) (Acris (p := p)) (Bcris (p := p)) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

instance BmaxFixedInt.instAlgebraBmax (Γ : Type*) [Group Γ] [OverGp Γ p] :
    Algebra (BmaxFixedInt (p := p) Γ) (Bmax (p := p)) :=
  (BmaxFixedInt.toBmax (p := p) Γ).toRingHom.toAlgebra

instance BmaxFixedInt.instIsScalarTowerBmax (Γ : Type*) [Group Γ] [OverGp Γ p] :
    IsScalarTower ℤ_[p] (BmaxFixedInt (p := p) Γ) (Bmax (p := p)) :=
  IsScalarTower.of_algebraMap_eq fun z =>
    ((BmaxFixedInt.toBmax (p := p) Γ).commutes z).symm

instance BmaxFixedInt.instAlgebraBdR (Γ : Type*) [Group Γ] [OverGp Γ p] :
    Algebra (BmaxFixedInt (p := p) Γ) (BdR (p := p)) :=
  ((algebraMap (Bmax (p := p)) (BdR (p := p))).comp
    (BmaxFixedInt.toBmax (p := p) Γ).toRingHom).toAlgebra

instance BmaxFixedInt.instIsScalarTowerBdR (Γ : Type*) [Group Γ] [OverGp Γ p] :
    IsScalarTower ℤ_[p] (BmaxFixedInt (p := p) Γ) (BdR (p := p)) :=
  IsScalarTower.of_algebraMap_eq fun z => by
    change algebraMap ℤ_[p] (BdR (p := p)) z =
      algebraMap (Bmax (p := p)) (BdR (p := p))
        (BmaxFixedInt.toBmax (p := p) Γ (algebraMap ℤ_[p] (BmaxFixedInt (p := p) Γ) z))
    rw [(BmaxFixedInt.toBmax (p := p) Γ).commutes z,
      ← IsScalarTower.algebraMap_apply ℤ_[p] (Bmax (p := p)) (BdR (p := p))]

instance BmaxFixedInt.instIsScalarTowerBmaxBdR (Γ : Type*) [Group Γ] [OverGp Γ p] :
    IsScalarTower (BmaxFixedInt (p := p) Γ) (Bmax (p := p)) (BdR (p := p)) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- `Bcris.toBmax` upgraded to an `𝒪_{K₀}`-algebra homomorphism `B_cris →ₐ[𝒪_{K₀}] B_max`. -/
def Bcris.toBmaxAlgHomO (Γ : Type*) [Group Γ] [OverGp Γ p] :
    Bcris (p := p) →ₐ[BmaxFixedInt (p := p) Γ] Bmax (p := p) where
  toRingHom := (Bcris.toBmax (p := p)).toRingHom
  commutes' c := BmaxFixedInt.toBmax_toBcris (p := p) c

/-- Composition `B_cris → B_max → B_dR` as an `𝒪_{K₀}`-algebra homomorphism. -/
def Bcris.toBdRAlgHomO (Γ : Type*) [Group Γ] [OverGp Γ p] :
    Bcris (p := p) →ₐ[BmaxFixedInt (p := p) Γ] BdR (p := p) :=
  (IsScalarTower.toAlgHom (BmaxFixedInt (p := p) Γ) (Bmax (p := p)) (BdR (p := p))).comp
    (Bcris.toBmaxAlgHomO (p := p) Γ)

end BmaxFixedIntTheory

/-! ============================================================================================
## Section 2: General Unramified `D_cris` Dimension & `K₀`-Structure (Arbitrary `f ≥ 1`)
============================================================================================ -/

section UnramifiedDcrisDimension

variable {p : ℕ} [hp : ThePrime p] {Γ : Type*} [Group Γ] [OverGp Γ p]
variable {T : Type*} [AddCommGroup T] [Module ℤ_[p] T]

/-- **General Unramified `D_cris` Dimension Theorem (Arbitrary `f ≥ 1`, no `hK0` assumption)**:
For any `Γ` with `IsUnramifiedBase Γ` and any crystalline representation `ρ` on a finite free
`ℤ_[p]`-module `T` with basis `bT : Module.Basis ι ℤ_[p] T`:
- `D_cris(ρ)` is finite-dimensional over `K₀ = BmaxFixed Γ` of dimension `Fintype.card ι`,
- `D_cris(ρ)` is finite-dimensional over `ℚ_[p]` of dimension `[K₀ : ℚ_[p]] * Fintype.card ι`. -/
theorem Dcris.finiteDimensional_K0_and_finrank_of_isCrystalline
    {ι : Type*} [Fintype ι] (bT : Module.Basis ι ℤ_[p] T)
    {ρ : Representation ℤ_[p] Γ T} (hcris : IsCrystalline (p := p) ρ)
    (hunram : IsUnramifiedBase (p := p) Γ) :
    FiniteDimensional (BmaxFixed (p := p) Γ) (Dcris (p := p) ρ) ∧
    Module.finrank (BmaxFixed (p := p) Γ) (Dcris (p := p) ρ) = Fintype.card ι ∧
    FiniteDimensional ℚ_[p] (Dcris (p := p) ρ) ∧
    Module.finrank ℚ_[p] (Dcris (p := p) ρ) =
      Module.finrank ℚ_[p] (BmaxFixed (p := p) Γ) * Fintype.card ι := by
  obtain ⟨s, v, w, -⟩ := Dcris.exists_basis_of_isCrystalline (p := p) ρ hcris hunram
  let bT_fin : Module.Basis (Fin (Fintype.card ι)) ℤ_[p] T := bT.reindex (Fintype.equivFin ι)
  have hcard_s : Cardinal.mk s = Cardinal.mk (ULift (Fin (Fintype.card ι))) := by
    have h1 := v.mk_eq_rank''
    have h2 := ((bT_fin.baseChange (Bmax (p := p))).reindex Equiv.ulift.symm).mk_eq_rank''
    rw [h1, h2]
  have eIdx : s ≃ Fin (Fintype.card ι) :=
    (Classical.choice (Cardinal.eq.mp hcard_s)).trans Equiv.ulift
  let wι : Module.Basis (Fin (Fintype.card ι)) (BmaxFixed (p := p) Γ) (Dcris (p := p) ρ) :=
    w.reindex eIdx
  have hfd_K0 : FiniteDimensional (BmaxFixed (p := p) Γ) (Dcris (p := p) ρ) :=
    Module.Finite.of_basis wι
  have _ : Module.Free (BmaxFixed (p := p) Γ) (Dcris (p := p) ρ) :=
    Module.Free.of_basis wι
  have _ : FiniteDimensional ℚ_[p] (BmaxFixed (p := p) Γ) :=
    BmaxFixed.instFiniteDimensionalChartFree (p := p) Γ
  have _ : Module.Free ℚ_[p] (BmaxFixed (p := p) Γ) :=
    Module.Free.of_divisionRing ℚ_[p] (BmaxFixed (p := p) Γ)
  have hfd_Qp : FiniteDimensional ℚ_[p] (Dcris (p := p) ρ) :=
    Module.Finite.trans (BmaxFixed (p := p) Γ) (Dcris (p := p) ρ)
  have hrank_K0 : Module.finrank (BmaxFixed (p := p) Γ) (Dcris (p := p) ρ) = Fintype.card ι := by
    simpa using Module.finrank_eq_card_basis wι
  refine ⟨hfd_K0, hrank_K0, hfd_Qp, ?_⟩
  rw [← Module.finrank_mul_finrank ℚ_[p] (BmaxFixed (p := p) Γ) (Dcris (p := p) ρ), hrank_K0]

/-- When `localFieldOf Γ = unramifiedField p f` (`f : ℕ+`), `finrank ℚ_[p] (BmaxFixed Γ) = f`
and `finrank ℚ_[p] (Dcris ρ) = f * Fintype.card ι`. -/
theorem Dcris.finrank_of_localFieldOf_eq_unramifiedField
    {ι : Type*} [Fintype ι] (bT : Module.Basis ι ℤ_[p] T)
    {ρ : Representation ℤ_[p] Γ T} (hcris : IsCrystalline (p := p) ρ)
    (f : ℕ+) (heq : localFieldOf (p := p) Γ = unramifiedField p f) :
    Module.finrank ℚ_[p] (BmaxFixed (p := p) Γ) = f.val ∧
    Module.finrank (BmaxFixed (p := p) Γ) (Dcris (p := p) ρ) = Fintype.card ι ∧
    Module.finrank ℚ_[p] (Dcris (p := p) ρ) = f.val * Fintype.card ι := by
  have hunram : IsUnramifiedBase (p := p) Γ :=
    isUnramifiedBase_of_localFieldOf_eq_unramifiedField (p := p) f heq
  have eK0 : BmaxFixed (p := p) Γ ≃ₐ[ℚ_[p]] unramifiedField p f :=
    (BmaxFixed.algEquivLocalField (p := p) hunram).trans (IntermediateField.equivOfEq heq)
  have hdim_K0 : Module.finrank ℚ_[p] (BmaxFixed (p := p) Γ) = f.val := by
    rw [eK0.toLinearEquiv.finrank_eq, unramifiedField.finrank_eq (p := p) f]
  obtain ⟨_, hK0, _, hQp⟩ :=
    Dcris.finiteDimensional_K0_and_finrank_of_isCrystalline (p := p) bT hcris hunram
  rw [hdim_K0] at hQp
  exact ⟨hdim_K0, hK0, hQp⟩

/-- `(Dcris.frobQpEquiv_of_isCrystalline ρ hcris hunram).symm` is `σ⁻¹`-semilinear over `K₀`. -/
lemma Dcris.frobQpEquiv_symm_smul_K0
    (ρ : Representation ℤ_[p] Γ T) (hcris : IsCrystalline (p := p) ρ)
    (hunram : IsUnramifiedBase (p := p) Γ)
    [FiniteDimensional ℚ_[p] (Dcris (p := p) ρ)]
    (c : BmaxFixed (p := p) Γ) (x : Dcris (p := p) ρ) :
    (Dcris.frobQpEquiv_of_isCrystalline (p := p) ρ hcris hunram).symm (c • x) =
      (BmaxFixed.frobEquiv (p := p) (Γ := Γ)).symm c •
        (Dcris.frobQpEquiv_of_isCrystalline (p := p) ρ hcris hunram).symm x := by
  apply (Dcris.frobQpEquiv_of_isCrystalline (p := p) ρ hcris hunram).injective
  rw [LinearEquiv.apply_symm_apply]
  change c • x = Dcris.frob (p := p) ρ
    ((BmaxFixed.frobEquiv (p := p) (Γ := Γ)).symm c •
      (Dcris.frobQpEquiv_of_isCrystalline (p := p) ρ hcris hunram).symm x)
  rw [map_smulₛₗ]
  change c • x = (BmaxFixed.frobEquiv (p := p) (Γ := Γ)
      ((BmaxFixed.frobEquiv (p := p) (Γ := Γ)).symm c)) •
    (Dcris.frobQpEquiv_of_isCrystalline (p := p) ρ hcris hunram
      ((Dcris.frobQpEquiv_of_isCrystalline (p := p) ρ hcris hunram).symm x))
  rw [AlgEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- `Dcris.liftToBcris` is `K₀`-linear with respect to `BmaxFixed.toBcris Γ`. -/
lemma Dcris.liftToBcris_smul_K0
    (ρ : Representation ℤ_[p] Γ T) (hcris : IsCrystalline (p := p) ρ)
    (hunram : IsUnramifiedBase (p := p) Γ)
    [FiniteDimensional ℚ_[p] (Dcris (p := p) ρ)]
    (c : BmaxFixed (p := p) Γ) (x : Dcris (p := p) ρ) :
    Dcris.liftToBcris (p := p) ρ hcris hunram (c • x) =
      (BmaxFixed.toBcris (p := p) Γ c) • Dcris.liftToBcris (p := p) ρ hcris hunram x := by
  rw [Dcris.liftToBcris_apply, Dcris.liftToBcris_apply, Dcris.frobQpEquiv_symm_smul_K0]
  have hsmul : ∀ (b : Bmax (p := p)) (y : Bmax (p := p) ⊗[ℤ_[p]] T),
      TensorProduct.map (Bmax.frobToBcris (p := p)).toLinearMap (LinearMap.id : T →ₗ[ℤ_[p]] T)
          (b • y) =
        (Bmax.frobToBcris (p := p) b) •
          TensorProduct.map (Bmax.frobToBcris (p := p)).toLinearMap LinearMap.id y := by
    intro b y
    induction y using TensorProduct.inductionOn with
    | tmul b' t =>
      simp only [smul_tmul', TensorProduct.map_tmul, AlgHom.toLinearMap_apply, LinearMap.id_coe,
        id_eq, smul_eq_mul, map_mul]
    | add y₁ y₂ hy₁ hy₂ => simp only [smul_add, map_add, hy₁, hy₂]
  exact hsmul ((BmaxFixed.frobEquiv (p := p) (Γ := Γ)).symm c).1 _

/-- `Dcris.liftToBcris` is `𝒪_{K₀}`-linear with respect to `BmaxFixedInt.toBcris Γ`. -/
lemma Dcris.liftToBcris_smul_O
    (ρ : Representation ℤ_[p] Γ T) (hcris : IsCrystalline (p := p) ρ)
    (hunram : IsUnramifiedBase (p := p) Γ)
    [FiniteDimensional ℚ_[p] (Dcris (p := p) ρ)]
    (a : BmaxFixedInt (p := p) Γ) (x : Dcris (p := p) ρ) :
    Dcris.liftToBcris (p := p) ρ hcris hunram (a • x) =
      (BmaxFixedInt.toBcris (p := p) Γ a) • Dcris.liftToBcris (p := p) ρ hcris hunram x := by
  change Dcris.liftToBcris (p := p) ρ hcris hunram (a.1 • x) = _
  rw [Dcris.liftToBcris_smul_K0, BmaxFixedInt.toBcris_eq_bmaxFixed_toBcris]

end UnramifiedDcrisDimension

/-! ============================================================================================
## Section 3: Unramified Strongly Divisible `𝒪_{K₀}`-Lattices (`IsStronglyDivisibleO`)
============================================================================================ -/

section UnramifiedStronglyDivisible

variable {p : ℕ} [hp : ThePrime p] {Γ : Type*} [Group Γ] [OverGp Γ p]
variable {T : Type*} [AddCommGroup T] [Module ℤ_[p] T]

/-- `D_cris(ρ)` packaged as a `SemilinearFilteredPhiModule` over `(𝒪_{K₀}, K₀, φ)`. -/
@[reducible]
def Dcris.toSemilinearFilteredPhiModule (ρ : Representation ℤ_[p] Γ T)
    (hfil_zero : Dcris.hodgeFil (p := p) ρ 0 = ⊤)
    (hfil_top : Dcris.hodgeFil (p := p) ρ ((p - 1 : ℕ) : ℤ) = ⊥) :
    SemilinearFilteredPhiModule p (BmaxFixedInt (p := p) Γ) (BmaxFixed (p := p) Γ)
      (BmaxFixed.frobEquiv (p := p) (Γ := Γ)).toRingEquiv where
  σ_fixes_qp q := (BmaxFixed.frobEquiv (p := p) (Γ := Γ)).commutes q
  σ_O_mem a := ⟨BmaxFixedInt.frobEquiv (p := p) Γ a, rfl⟩
  σ_O_surj a := ⟨(BmaxFixedInt.frobEquiv (p := p) Γ).symm a,
    congrArg Subtype.val ((BmaxFixedInt.frobEquiv (p := p) Γ).apply_symm_apply a)⟩
  Carrier := Dcris (p := p) ρ
  addCommGroup := Submodule.addCommGroup _
  moduleK0 := inferInstance
  moduleO := inferInstance
  moduleQp := inferInstance
  moduleZp := inferInstance
  towerOK0 := inferInstance
  towerQpK0 := inferInstance
  towerZpQp := inferInstance
  towerZpO := inferInstance
  fil i := Dcris.hodgeFil (p := p) ρ (i : ℤ)
  fil_zero := hfil_zero
  fil_top := hfil_top
  fil_antitone _ _ hij := Dcris.hodgeFil_antitone (p := p) ρ (Int.ofNat_le.mpr hij)
  frob := Dcris.frob (p := p) ρ

/-- **Unramified Strongly Divisible `𝒪_{K₀}`-Lattice in `D_cris(ρ)`**:
An `𝒪_{K₀}`-submodule `M ⊂ D_cris(ρ)` with weights in `[0, p - 2]` such that
`p^{-i} φ(M ∩ Fil^i D_cris(ρ)) ⊆ M` for all `i` and
`∑_{i < p - 1} p^{-i} φ(M ∩ Fil^i D_cris(ρ)) = M`. -/
structure IsStronglyDivisibleO (ρ : Representation ℤ_[p] Γ T)
    (M : Submodule (BmaxFixedInt (p := p) Γ) (Dcris (p := p) ρ)) : Prop where
  fil_zero : ∀ d ∈ M, d ∈ Dcris.hodgeFil (p := p) ρ 0
  fil_top : ∀ d ∈ M, d ∈ Dcris.hodgeFil (p := p) ρ ((p - 1 : ℕ) : ℤ) → d = 0
  divFrob_mem : ∀ (i : ℕ) (d : Dcris (p := p) ρ),
    d ∈ M → d ∈ Dcris.hodgeFil (p := p) ρ (i : ℤ) →
      ((p : ℚ_[p]) ^ i)⁻¹ • Dcris.frobQp (p := p) ρ d ∈ M
  span_divFrob :
    Submodule.span (BmaxFixedInt (p := p) Γ)
      (⋃ i : Fin (p - 1),
        { y : Dcris (p := p) ρ |
          ∃ d ∈ M, d ∈ Dcris.hodgeFil (p := p) ρ (i.1 : ℤ) ∧
            y = ((p : ℚ_[p]) ^ i.1)⁻¹ • Dcris.frobQp (p := p) ρ d }) = M

set_option maxHeartbeats 600000 in
/-- Every strongly divisible `𝒪_{K₀}`-lattice `M ⊂ D_cris(ρ)` canonically defines an
`FLModule (BmaxFixedInt Γ) (BmaxFixedInt.frobHom Γ) p`. -/
@[reducible]
def IsStronglyDivisibleO.toFLModuleO {ρ : Representation ℤ_[p] Γ T}
    {M : Submodule (BmaxFixedInt (p := p) Γ) (Dcris (p := p) ρ)}
    (hM : IsStronglyDivisibleO (p := p) ρ M) :
    FLModule (BmaxFixedInt (p := p) Γ) (BmaxFixedInt.frobHom (p := p) Γ) p :=
  let filM : ℕ → Submodule (BmaxFixedInt (p := p) Γ) M := fun i =>
    { carrier := {x : M | x.1 ∈ Dcris.hodgeFil (p := p) ρ (i : ℤ)}
      add_mem' := fun hx hy => Submodule.add_mem (Dcris.hodgeFil (p := p) ρ (i : ℤ)) hx hy
      zero_mem' := Submodule.zero_mem (Dcris.hodgeFil (p := p) ρ (i : ℤ))
      smul_mem' := fun a _ hx => (Dcris.hodgeFil (p := p) ρ (i : ℤ)).smul_mem a.1 hx }
  let divFrobM : ∀ i : ℕ, filM i →ₛₗ[BmaxFixedInt.frobHom (p := p) Γ] M := fun i =>
    { toFun := fun x =>
        ⟨((p : ℚ_[p]) ^ i)⁻¹ • Dcris.frobQp (p := p) ρ x.1.1,
          hM.divFrob_mem i x.1.1 x.1.2 x.2⟩
      map_add' := fun x y => Subtype.ext (by
        change ((p : ℚ_[p]) ^ i)⁻¹ • Dcris.frobQp (p := p) ρ (x.1.1 + y.1.1) = _
        rw [map_add, smul_add]; rfl)
      map_smul' := fun a x => Subtype.ext (by
        change ((p : ℚ_[p]) ^ i)⁻¹ • Dcris.frob (p := p) ρ (a.1 • x.1.1) =
          (BmaxFixedInt.frobEquiv (p := p) Γ a).1 •
            (((p : ℚ_[p]) ^ i)⁻¹ • Dcris.frob (p := p) ρ x.1.1)
        rw [map_smulₛₗ]
        change ((p : ℚ_[p]) ^ i)⁻¹ • ((BmaxFixedInt.frobEquiv (p := p) Γ a).1 •
            Dcris.frob (p := p) ρ x.1.1) = _
        rw [← algebraMap_smul (BmaxFixed (p := p) Γ) (((p : ℚ_[p]) ^ i)⁻¹), smul_comm,
          algebraMap_smul]) }
  { Carrier := M
    addCommGroup := inferInstance
    module := inferInstance
    fil := filM
    fil_zero := by
      ext x
      simp only [Submodule.mem_top, iff_true]
      exact hM.fil_zero x.1 x.2
    fil_top := by
      ext x
      simp only [Submodule.mem_bot]
      constructor
      · intro hx; exact Subtype.ext (hM.fil_top x.1 x.2 hx)
      · rintro rfl; exact Submodule.zero_mem _
    fil_antitone := fun _ _ hij _ hx =>
      Dcris.hodgeFil_antitone (p := p) ρ (Int.ofNat_le.mpr hij) hx
    divFrob := divFrobM
    divFrob_succ := fun i x => Subtype.ext (by
      have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
      change ((p : ℚ_[p]) ^ i)⁻¹ • Dcris.frobQp (p := p) ρ x.1.1 =
        (p • divFrobM (i + 1) x).1
      rw [AddSubmonoidClass.coe_nsmul]
      change ((p : ℚ_[p]) ^ i)⁻¹ • Dcris.frobQp (p := p) ρ x.1.1 =
        p • (((p : ℚ_[p]) ^ (i + 1))⁻¹ • Dcris.frobQp (p := p) ρ x.1.1)
      rw [← Nat.cast_smul_eq_nsmul ℚ_[p] p, smul_smul]
      congr 1
      rw [pow_succ', mul_inv, ← mul_assoc, mul_inv_cancel₀ hp_ne, one_mul])
    span_range_divFrob := by
      rw [eq_top_iff]
      intro x _
      set S : Submodule (BmaxFixedInt (p := p) Γ) M :=
        Submodule.span (BmaxFixedInt (p := p) Γ)
          (⋃ i : Fin (p - 1), Set.range (divFrobM i.1))
      have hx : x.1 ∈ Submodule.span (BmaxFixedInt (p := p) Γ)
          (⋃ i : Fin (p - 1),
            { y : Dcris (p := p) ρ |
              ∃ d ∈ M, d ∈ Dcris.hodgeFil (p := p) ρ (i.1 : ℤ) ∧
                y = ((p : ℚ_[p]) ^ i.1)⁻¹ • Dcris.frobQp (p := p) ρ d }) := by
        rw [hM.span_divFrob]; exact x.2
      have hsub : ∀ z ∈ Submodule.span (BmaxFixedInt (p := p) Γ)
          (⋃ i : Fin (p - 1),
            { y : Dcris (p := p) ρ |
              ∃ d ∈ M, d ∈ Dcris.hodgeFil (p := p) ρ (i.1 : ℤ) ∧
                y = ((p : ℚ_[p]) ^ i.1)⁻¹ • Dcris.frobQp (p := p) ρ d }),
          ∀ hz : z ∈ M, (⟨z, hz⟩ : M) ∈ S := by
        intro z hz_span
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hz_span
        · rintro _ ⟨_, ⟨i, rfl⟩, ⟨d, hdM, hdFil, rfl⟩⟩ hz
          exact Submodule.subset_span (Set.mem_iUnion.mpr ⟨i, ⟨⟨⟨d, hdM⟩, hdFil⟩, Subtype.ext rfl⟩⟩)
        · intro hz
          have h0 : (⟨0, hz⟩ : M) = 0 := Subtype.ext rfl
          rw [h0]; exact S.zero_mem
        · intro z₁ z₂ hz₁ hz₂ ih₁ ih₂ hz12
          have hm1 : z₁ ∈ M := hM.span_divFrob ▸ hz₁
          have hm2 : z₂ ∈ M := hM.span_divFrob ▸ hz₂
          have hadd : (⟨z₁ + z₂, hz12⟩ : M) = ⟨z₁, hm1⟩ + ⟨z₂, hm2⟩ := Subtype.ext rfl
          rw [hadd]; exact S.add_mem (ih₁ hm1) (ih₂ hm2)
        · intro a z₁ hz₁ ih₁ haz
          have hm1 : z₁ ∈ M := hM.span_divFrob ▸ hz₁
          have hsm : (⟨a • z₁, haz⟩ : M) = a • ⟨z₁, hm1⟩ := Subtype.ext rfl
          rw [hsm]; exact S.smul_mem a (ih₁ hm1)
      exact hsub x.1 hx x.2 }

/-- Automatic saturation of the filtration on `hM.toFLModuleO` over `𝒪_{K₀}`. -/
theorem IsStronglyDivisibleO.isSaturatedO {ρ : Representation ℤ_[p] Γ T}
    {M : Submodule (BmaxFixedInt (p := p) Γ) (Dcris (p := p) ρ)}
    (hM : IsStronglyDivisibleO (p := p) ρ M) :
    (hM.toFLModuleO).toFilteredModule.IsSaturated := by
  intro i a x ha hax
  have ha1 : a.1 ≠ 0 := fun h => ha (Subtype.ext h)
  have h1 := (Dcris.hodgeFil (p := p) ρ (i : ℤ)).smul_mem a.1⁻¹ hax
  change a.1⁻¹ • (a.1 • x.1) ∈ Dcris.hodgeFil (p := p) ρ (i : ℤ) at h1
  rwa [smul_smul, inv_mul_cancel₀ ha1, one_smul] at h1

/-- Any strongly divisible `𝒪_{K₀}`-lattice restricts to a strongly divisible `ℤ_[p]`-lattice. -/
theorem IsStronglyDivisibleO.toIsStronglyDivisibleZp {ρ : Representation ℤ_[p] Γ T}
    {M : Submodule (BmaxFixedInt (p := p) Γ) (Dcris (p := p) ρ)}
    (hM : IsStronglyDivisibleO (p := p) ρ M)
    (hfil_zero : Dcris.hodgeFil (p := p) ρ 0 = ⊤)
    (hfil_top : Dcris.hodgeFil (p := p) ρ ((p - 1 : ℕ) : ℤ) = ⊥) :
    IsStronglyDivisible (p := p) ρ
      (Dcris.toCoeffSubmodule (p := p) ρ (M.restrictScalars ℤ_[p])) := by
  let D := Dcris.toSemilinearFilteredPhiModule (p := p) ρ hfil_zero hfil_top
  have hle_eq : D.toFilteredPhiModule.laffailleOp (M.restrictScalars ℤ_[p]) = M.restrictScalars ℤ_[p] := by
    apply le_antisymm
    · rw [FilteredPhiModule.laffailleOp_eq_span, Submodule.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, ⟨d, hdM, hdFil, rfl⟩⟩
      exact hM.divFrob_mem i.1 d hdM hdFil
    · intro x hx
      have hx' : x ∈ Submodule.span (BmaxFixedInt (p := p) Γ)
          (⋃ i : Fin (p - 1),
            { y : Dcris (p := p) ρ |
              ∃ d ∈ M, d ∈ Dcris.hodgeFil (p := p) ρ (i.1 : ℤ) ∧
                y = ((p : ℚ_[p]) ^ i.1)⁻¹ • Dcris.frobQp (p := p) ρ d }) := by
        rw [hM.span_divFrob]; exact hx
      refine Submodule.span_induction ?_ (Submodule.zero_mem _)
        (fun _ _ _ _ h₁ h₂ => Submodule.add_mem _ h₁ h₂) ?_ hx'
      · rintro _ ⟨_, ⟨i, rfl⟩, ⟨d, hdM, hdFil, rfl⟩⟩
        rw [FilteredPhiModule.laffailleOp_eq_span]
        exact Submodule.subset_span (Set.mem_iUnion.mpr ⟨i, ⟨d, hdM, hdFil, rfl⟩⟩)
      · intro a z _ hz
        exact (D.laffailleOpO M).smul_mem a hz
  exact Dcris.isStronglyDivisible_of_laffailleOp_eq (p := p) ρ hfil_zero hfil_top
    (M.restrictScalars ℤ_[p]) hle_eq

/-- Any `M : Submodule 𝒪_{K₀} (Dcris ρ)` with `laffailleOpO M = M` satisfies `IsStronglyDivisibleO`. -/
lemma Dcris.isStronglyDivisibleO_of_laffailleOpO_eq (ρ : Representation ℤ_[p] Γ T)
    (hfil_zero : Dcris.hodgeFil (p := p) ρ 0 = ⊤)
    (hfil_top : Dcris.hodgeFil (p := p) ρ ((p - 1 : ℕ) : ℤ) = ⊥)
    (M : Submodule (BmaxFixedInt (p := p) Γ) (Dcris (p := p) ρ))
    (hM_eq : (Dcris.toSemilinearFilteredPhiModule (p := p) ρ hfil_zero hfil_top).laffailleOpO M = M) :
    IsStronglyDivisibleO (p := p) ρ M where
  fil_zero d _ := by rw [hfil_zero]; trivial
  fil_top d _ htop := by rw [hfil_top] at htop; exact htop
  divFrob_mem i d hdM hdFil := by
    by_cases hi : i < p - 1
    · rw [← hM_eq]
      change ((p : ℚ_[p]) ^ i)⁻¹ • Dcris.frobQp (p := p) ρ d ∈
        (Dcris.toSemilinearFilteredPhiModule (p := p) ρ hfil_zero hfil_top).toFilteredPhiModule.laffailleOp
          (M.restrictScalars ℤ_[p])
      rw [FilteredPhiModule.laffailleOp_eq_span]
      exact Submodule.subset_span (Set.mem_iUnion.mpr ⟨⟨i, hi⟩, ⟨d, hdM, hdFil, rfl⟩⟩)
    · have htop : d ∈ Dcris.hodgeFil (p := p) ρ ((p - 1 : ℕ) : ℤ) :=
        Dcris.hodgeFil_antitone (p := p) ρ (Int.ofNat_le.mpr (by omega)) hdFil
      rw [hfil_top] at htop
      have hd0 : d = 0 := htop
      rw [hd0, map_zero, smul_zero]
      exact M.zero_mem
  span_divFrob := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, ⟨d, hdM, hdFil, rfl⟩⟩
      rw [← hM_eq]
      change ((p : ℚ_[p]) ^ i.1)⁻¹ • Dcris.frobQp (p := p) ρ d ∈
        (Dcris.toSemilinearFilteredPhiModule (p := p) ρ hfil_zero hfil_top).toFilteredPhiModule.laffailleOp
          (M.restrictScalars ℤ_[p])
      rw [FilteredPhiModule.laffailleOp_eq_span]
      exact Submodule.subset_span (Set.mem_iUnion.mpr ⟨i, ⟨d, hdM, hdFil, rfl⟩⟩)
    · intro x hx
      rw [← hM_eq] at hx
      change x ∈ (Dcris.toSemilinearFilteredPhiModule (p := p) ρ hfil_zero hfil_top).toFilteredPhiModule.laffailleOp
        (M.restrictScalars ℤ_[p]) at hx
      rw [FilteredPhiModule.laffailleOp_eq_span] at hx
      refine Submodule.span_induction ?_ (Submodule.zero_mem _)
        (fun _ _ _ _ h₁ h₂ => Submodule.add_mem _ h₁ h₂) ?_ hx
      · rintro _ ⟨_, ⟨i, rfl⟩, ⟨d, hdM, hdFil, rfl⟩⟩
        exact Submodule.subset_span (Set.mem_iUnion.mpr ⟨i, ⟨d, hdM, hdFil, rfl⟩⟩)
      · intro c z _ hz
        rw [← algebraMap_smul (BmaxFixedInt (p := p) Γ) c]
        exact Submodule.smul_mem _ _ hz

/-- Helper: given a `BmaxFixedInt Γ`-basis `bM` of a full `𝒪_{K₀}`-submodule `M₀ ⊂ D_cris(ρ)`,
the underlying vectors `(bM j).1` form a `K₀ = BmaxFixed Γ`-basis of `D_cris(ρ)`. -/
def Dcris.basisK0OfOLatticeBasis
    {ρ : Representation ℤ_[p] Γ T}
    {M₀ : Submodule (BmaxFixedInt (p := p) Γ) (Dcris (p := p) ρ)}
    (hM₀_full : ∀ x : Dcris (p := p) ρ, ∃ k : ℕ, ((p : ℚ_[p]) ^ k) • x ∈ M₀)
    {κ : Type*} [Fintype κ]
    (bM : Module.Basis κ (BmaxFixedInt (p := p) Γ) M₀) :
    Module.Basis κ (BmaxFixed (p := p) Γ) (Dcris (p := p) ρ) := by
  have hindep : LinearIndependent (BmaxFixed (p := p) Γ) (fun j : κ => (bM j).1) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    choose k hk using fun j : κ => BmaxFixedInt.exists_pow_p_mul_mem (p := p) (c j)
    let K : ℕ := Finset.univ.sup k
    let z : κ → BmaxFixedInt (p := p) Γ := fun j =>
      ⟨((p : ℚ_[p]) ^ K) • c j, by
        have hle : k j ≤ K := Finset.le_sup (f := k) (Finset.mem_univ j)
        have heq : ((p : ℚ_[p]) ^ K) • c j =
            ((p : ℤ_[p]) ^ (K - k j)) • (((p : ℚ_[p]) ^ (k j)) • c j) := by
          rw [← algebraMap_smul ℚ_[p] ((p : ℤ_[p]) ^ (K - k j)), smul_smul, map_pow, map_natCast,
            ← pow_add, Nat.sub_add_cancel hle]
        rw [heq]
        exact (BmaxFixedInt (p := p) Γ).smul_mem (hk j) _⟩
    have hsum : ∑ j : κ, z j • bM j = 0 := by
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum, ZeroMemClass.coe_zero]
      have hscale : ∑ j : κ, (z j • bM j).1 = ((p : ℚ_[p]) ^ K) • ∑ j : κ, c j • (bM j).1 := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        change (((p : ℚ_[p]) ^ K) • c j) • (bM j).1 = ((p : ℚ_[p]) ^ K) • (c j • (bM j).1)
        rw [smul_assoc]
      rw [hscale, hc, smul_zero]
    have hz0 := Fintype.linearIndependent_iff.mp bM.linearIndependent z hsum
    intro j
    have hpk : ((p : ℚ_[p]) ^ K) ≠ 0 := pow_ne_zero K (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    have hcj : ((p : ℚ_[p]) ^ K) • c j = 0 := congrArg Subtype.val (hz0 j)
    exact (smul_eq_zero.mp hcj).resolve_left hpk
  have hspan : ⊤ ≤ Submodule.span (BmaxFixed (p := p) Γ) (Set.range (fun j : κ => (bM j).1)) := by
    intro x _
    obtain ⟨k, hk⟩ := hM₀_full x
    let m : M₀ := ⟨((p : ℚ_[p]) ^ k) • x, hk⟩
    have hm_eq : m = ∑ j : κ, (bM.repr m j) • bM j := (bM.sum_repr m).symm
    have hcoe : m.1 = ∑ j : κ, (bM.repr m j).1 • (bM j).1 := by
      have h1 := congrArg Subtype.val hm_eq
      rw [AddSubmonoidClass.coe_finsetSum] at h1
      exact h1
    have hpk : ((p : ℚ_[p]) ^ k) ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    have hx_eq : x = (algebraMap ℚ_[p] (BmaxFixed (p := p) Γ) (((p : ℚ_[p]) ^ k)⁻¹)) • m.1 := by
      rw [algebraMap_smul]
      change x = ((p : ℚ_[p]) ^ k)⁻¹ • (((p : ℚ_[p]) ^ k) • x)
      rw [smul_smul, inv_mul_cancel₀ hpk, one_smul]
    rw [hx_eq, hcoe, Finset.smul_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  exact Module.Basis.mk hindep hspan

@[simp]
lemma Dcris.basisK0OfOLatticeBasis_apply
    {ρ : Representation ℤ_[p] Γ T}
    {M₀ : Submodule (BmaxFixedInt (p := p) Γ) (Dcris (p := p) ρ)}
    (hM₀_full : ∀ x : Dcris (p := p) ρ, ∃ k : ℕ, ((p : ℚ_[p]) ^ k) • x ∈ M₀)
    {κ : Type*} [Fintype κ]
    (bM : Module.Basis κ (BmaxFixedInt (p := p) Γ) M₀) (j : κ) :
    Dcris.basisK0OfOLatticeBasis (p := p) hM₀_full bM j = (bM j).1 := by
  dsimp only [Dcris.basisK0OfOLatticeBasis]
  exact Module.Basis.mk_apply _ _ j

/-- Any finitely generated full `𝒪_{K₀}`-lattice `M₀ ⊂ D_cris(ρ)` is finite free over the PID
`𝒪_{K₀} = BmaxFixedInt Γ` of rank `Fintype.card ι`. -/
theorem IsStronglyDivisibleO.finite_free_and_finrank
    {ι : Type*} [Fintype ι] (bT : Module.Basis ι ℤ_[p] T)
    {ρ : Representation ℤ_[p] Γ T} (hcris : IsCrystalline (p := p) ρ)
    (hunram : IsUnramifiedBase (p := p) Γ)
    {M₀ : Submodule (BmaxFixedInt (p := p) Γ) (Dcris (p := p) ρ)}
    (hM₀_fg : M₀.FG)
    (hM₀_full : ∀ x : Dcris (p := p) ρ, ∃ k : ℕ, ((p : ℚ_[p]) ^ k) • x ∈ M₀) :
    Module.Finite (BmaxFixedInt (p := p) Γ) M₀ ∧
    Module.Free (BmaxFixedInt (p := p) Γ) M₀ ∧
    Module.finrank (BmaxFixedInt (p := p) Γ) M₀ = Fintype.card ι := by
  have hfin : Module.Finite (BmaxFixedInt (p := p) Γ) M₀ := Module.Finite.iff_fg.mpr hM₀_fg
  have htf : Module.IsTorsionFree (BmaxFixedInt (p := p) Γ) M₀ := by
    refine (Module.isTorsionFree_iff_smul_eq_zero (R := BmaxFixedInt (p := p) Γ) (M := M₀)).mpr
      fun a m ham => ?_
    have h1 : a.1 • m.1 = 0 := congrArg Subtype.val ham
    rcases smul_eq_zero.mp h1 with ha | hm
    · exact Or.inl (Subtype.ext ha)
    · exact Or.inr (Subtype.ext hm)
  have hfree : Module.Free (BmaxFixedInt (p := p) Γ) M₀ :=
    Module.free_of_finite_type_torsion_free'
  let bM := Module.finBasis (BmaxFixedInt (p := p) Γ) M₀
  let bM_K0 := Dcris.basisK0OfOLatticeBasis (p := p) hM₀_full bM
  obtain ⟨hfd_K0, hrank_K0, _, _⟩ :=
    Dcris.finiteDimensional_K0_and_finrank_of_isCrystalline (p := p) bT hcris hunram
  have h1 : Module.finrank (BmaxFixed (p := p) Γ) (Dcris (p := p) ρ) =
      Module.finrank (BmaxFixedInt (p := p) Γ) M₀ := by
    simpa using Module.finrank_eq_card_basis bM_K0
  exact ⟨hfin, hfree, h1.symm.trans hrank_K0⟩

/-- **Existence of Strongly Divisible `𝒪_{K₀}`-Lattices for Arbitrary Unramified `f ≥ 1`**:
From `IsCrystalline ρ` and `IsUnramifiedBase Γ` (with weights in `[0, p - 2]`), produces a
finitely generated, full, finite free (of rank `Fintype.card ι`) strongly divisible
`𝒪_{K₀}`-lattice `M₀ ⊂ D_cris(ρ)`. -/
theorem Dcris.exists_isStronglyDivisibleO_of_isCrystalline
    {ι : Type*} [Fintype ι] (bT : Module.Basis ι ℤ_[p] T)
    {ρ : Representation ℤ_[p] Γ T} (hcris : IsCrystalline (p := p) ρ)
    (hfil_zero : Dcris.hodgeFil (p := p) ρ 0 = ⊤)
    (hfil_top : Dcris.hodgeFil (p := p) ρ ((p - 1 : ℕ) : ℤ) = ⊥)
    (hunram : IsUnramifiedBase (p := p) Γ) :
    ∃ (M₀ : Submodule (BmaxFixedInt (p := p) Γ) (Dcris (p := p) ρ)),
      IsStronglyDivisibleO (p := p) ρ M₀ ∧
      M₀.FG ∧
      (∀ x : Dcris (p := p) ρ, ∃ k : ℕ, ((p : ℚ_[p]) ^ k) • x ∈ M₀) ∧
      Module.Finite (BmaxFixedInt (p := p) Γ) M₀ ∧
      Module.Free (BmaxFixedInt (p := p) Γ) M₀ ∧
      Module.finrank (BmaxFixedInt (p := p) Γ) M₀ = Fintype.card ι := by
  obtain ⟨hfd_K0, _, hfd_Qp, _⟩ :=
    Dcris.finiteDimensional_K0_and_finrank_of_isCrystalline (p := p) bT hcris hunram
  have _ : FiniteDimensional (BmaxFixed (p := p) Γ) (Dcris (p := p) ρ) := hfd_K0
  have _ : FiniteDimensional ℚ_[p] (Dcris (p := p) ρ) := hfd_Qp
  let D := Dcris.toSemilinearFilteredPhiModule (p := p) ρ hfil_zero hfil_top
  have hwa : D.toFilteredPhiModule.IsWeaklyAdmissible :=
    Dcris.isWeaklyAdmissible_of_isCrystalline (p := p) ρ hcris hfil_zero hfil_top hunram
  obtain ⟨M₀, hM₀_fullO, hM₀_eq⟩ :=
    D.exists_stronglyDivisible_O_lattice (BmaxFixedInt.span_eq_top (p := p) Γ) hwa
  have hSD : IsStronglyDivisibleO (p := p) ρ M₀ :=
    Dcris.isStronglyDivisibleO_of_laffailleOpO_eq (p := p) ρ hfil_zero hfil_top M₀ hM₀_eq
  have hM₀_full : ∀ x : Dcris (p := p) ρ, ∃ k : ℕ, ((p : ℚ_[p]) ^ k) • x ∈ M₀ := by
    intro x
    have hx : x ∈ Submodule.span (BmaxFixed (p := p) Γ) (M₀ : Set (Dcris (p := p) ρ)) := by
      rw [hM₀_fullO.2]; trivial
    refine Submodule.span_induction
      (p := fun y _ => ∃ k : ℕ, ((p : ℚ_[p]) ^ k) • y ∈ M₀) ?_ ?_ ?_ ?_ hx
    · intro y hy; exact ⟨0, by simpa using hy⟩
    · exact ⟨0, by simp⟩
    · rintro y₁ y₂ _ _ ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
      refine ⟨max k₁ k₂, ?_⟩
      rw [smul_add]
      refine M₀.add_mem ?_ ?_
      · have h1 : ((p : ℚ_[p]) ^ max k₁ k₂) • y₁ =
            (algebraMap ℤ_[p] (BmaxFixedInt (p := p) Γ) ((p : ℤ_[p]) ^ (max k₁ k₂ - k₁))) •
              (((p : ℚ_[p]) ^ k₁) • y₁) := by
          rw [algebraMap_smul, ← algebraMap_smul ℚ_[p] ((p : ℤ_[p]) ^ (max k₁ k₂ - k₁)),
            smul_smul, map_pow, map_natCast, ← pow_add, Nat.sub_add_cancel (le_max_left k₁ k₂)]
        rw [h1]; exact M₀.smul_mem _ hk₁
      · have h2 : ((p : ℚ_[p]) ^ max k₁ k₂) • y₂ =
            (algebraMap ℤ_[p] (BmaxFixedInt (p := p) Γ) ((p : ℤ_[p]) ^ (max k₁ k₂ - k₂))) •
              (((p : ℚ_[p]) ^ k₂) • y₂) := by
          rw [algebraMap_smul, ← algebraMap_smul ℚ_[p] ((p : ℤ_[p]) ^ (max k₁ k₂ - k₂)),
            smul_smul, map_pow, map_natCast, ← pow_add, Nat.sub_add_cancel (le_max_right k₁ k₂)]
        rw [h2]; exact M₀.smul_mem _ hk₂
    · rintro c y _ ⟨k, hk⟩
      obtain ⟨m, hm⟩ := BmaxFixedInt.exists_pow_p_mul_mem (p := p) c
      refine ⟨m + k, ?_⟩
      have h1 : ((p : ℚ_[p]) ^ (m + k)) • (c • y) =
          (⟨((p : ℚ_[p]) ^ m) • c, hm⟩ : BmaxFixedInt (p := p) Γ) • (((p : ℚ_[p]) ^ k) • y) := by
        change ((p : ℚ_[p]) ^ (m + k)) • (c • y) = (((p : ℚ_[p]) ^ m) • c) • (((p : ℚ_[p]) ^ k) • y)
        rw [pow_add, mul_smul, smul_assoc,
          ← algebraMap_smul (BmaxFixed (p := p) Γ) ((p : ℚ_[p]) ^ k), smul_comm c,
          algebraMap_smul]
      rw [h1]; exact M₀.smul_mem _ hk
  obtain ⟨hfin, hfree, hrank⟩ :=
    IsStronglyDivisibleO.finite_free_and_finrank (p := p) bT hcris hunram hM₀_fullO.1 hM₀_full
  exact ⟨M₀, hSD, hM₀_fullO.1, hM₀_full, hfin, hfree, hrank⟩

end UnramifiedStronglyDivisible

/-! ============================================================================================
## Section 4: Unramified `B_cris`-Comparison Isomorphism `eComp` over `B_cris` & Compatibilities
============================================================================================ -/

section UnramifiedBcrisComparison

variable {p : ℕ} [hp : ThePrime p] {Γ : Type*} [Group Γ] [OverGp Γ p]
variable {T : Type*} [AddCommGroup T] [Module ℤ_[p] T]

/-- `AcrisPeriodTargetUnram Γ`: Fontaine's period ring `A_cris` as an `FLPeriodTarget` over
`(𝒪_{K₀}, φ, p)` with the `Γ`-action (via `toGp`), where `𝒪_{K₀} = BmaxFixedInt Γ` acts via
`BmaxFixedInt.toAcris Γ`. -/
def AcrisPeriodTargetUnram (Γ : Type*) [Group Γ] [OverGp Γ p] :
    FLPeriodTarget (BmaxFixedInt (p := p) Γ) (BmaxFixedInt.frobHom (p := p) Γ) p Γ where
  Carrier := Acris (p := p)
  addCommGroup := inferInstance
  module := Algebra.toModule
  fil r := (Acris.pdFil (p := p) r).restrictScalars (BmaxFixedInt (p := p) Γ)
  fil_zero := by
    ext x
    change x ∈ Acris.pdFil (p := p) 0 ↔ True
    rw [Acris.pdFil_zero]
    simp
  fil_antitone := fun _ _ h _ hx => Acris.pdFil_antitone h hx
  divFrob r hr :=
    { toFun := fun x => Acris.divFrob (p := p) r hr ⟨x.1, x.2⟩
      map_add' := fun x y => (Acris.divFrob (p := p) r hr).map_add' ⟨x.1, x.2⟩ ⟨y.1, y.2⟩
      map_smul' := fun a x => by
        apply Acris.p_pow_regular (p := p) r
        change (p : Acris (p := p)) ^ r *
            Acris.divFrob (p := p) r hr ⟨BmaxFixedInt.toAcris (p := p) Γ a * x.1, _⟩ =
          (p : Acris (p := p)) ^ r *
            (BmaxFixedInt.toAcris (p := p) Γ (BmaxFixedInt.frobEquiv (p := p) Γ a) *
              Acris.divFrob (p := p) r hr ⟨x.1, x.2⟩)
        rw [Acris.p_pow_mul_divFrob, map_mul, ← BmaxFixedInt.toAcris_frob,
          mul_left_comm, Acris.p_pow_mul_divFrob] }
  divFrob_succ r hr x := by
    change Acris.divFrob (p := p) r (Nat.le_of_succ_le hr) ⟨x.1, Acris.pdFil_antitone (Nat.le_succ r) x.2⟩ =
      p • Acris.divFrob (p := p) (r + 1) hr ⟨x.1, x.2⟩
    have h := Acris.divFrob_succ (p := p) hr ⟨x.1, x.2⟩
    simpa [nsmul_eq_mul] using h
  galAct :=
    { toFun := fun g =>
        { toFun := Acris.galAct (p := p) (toGp g)
          map_add' := map_add _
          map_smul' := fun a x => by
            change Acris.galAct (p := p) (toGp g) (BmaxFixedInt.toAcris (p := p) Γ a * x) =
              BmaxFixedInt.toAcris (p := p) Γ a * Acris.galAct (p := p) (toGp g) x
            rw [map_mul, BmaxFixedInt.toAcris_galAct] }
      map_one' := LinearMap.ext fun a => by
        change Acris.act (1, toGp (1 : Γ)) a = a
        rw [map_one, show ((1, 1) : FrobGal (p := p)) = 1 from rfl, Acris.act_one]
        rfl
      map_mul' := fun g₁ g₂ => LinearMap.ext fun a => by
        change Acris.act (1, toGp (g₁ * g₂)) a =
          Acris.act (1, toGp g₁) (Acris.act (1, toGp g₂) a)
        rw [map_mul]
        have h : ((1, toGp g₁ * toGp g₂) : FrobGal (p := p)) = (1, toGp g₁) * (1, toGp g₂) := by
          ext <;> simp
        rw [h, Acris.act_mul]
        rfl }
  galAct_fil g r _ hx := Acris.galAct_mem_pdFil (toGp g) r hx
  galAct_divFrob g r hr x := Acris.galAct_divFrob (toGp g) r hr ⟨x.1, x.2⟩

/-- The `B_cris`-linear comparison map
`B_cris ⊗_{𝒪_{K₀}} M₀ →ₗ[B_cris] B_cris ⊗_{ℤ_[p]} T`
sending `c ⊗ₜ m ↦ c • Dcris.liftToBcris ρ hcris hunram m.1`. -/
def IsStronglyDivisibleO.bcrisCompMap_of_isCrystalline
    {ρ : Representation ℤ_[p] Γ T} (hcris : IsCrystalline (p := p) ρ)
    (hunram : IsUnramifiedBase (p := p) Γ)
    [FiniteDimensional ℚ_[p] (Dcris (p := p) ρ)]
    {M₀ : Submodule (BmaxFixedInt (p := p) Γ) (Dcris (p := p) ρ)}
    (hM₀ : IsStronglyDivisibleO (p := p) ρ M₀) :
    (Bcris (p := p) ⊗[BmaxFixedInt (p := p) Γ] (hM₀.toFLModuleO).Carrier) →ₗ[Bcris (p := p)]
      (Bcris (p := p) ⊗[ℤ_[p]] T) :=
  let f : (hM₀.toFLModuleO).Carrier →ₗ[BmaxFixedInt (p := p) Γ]
      (Bcris (p := p) ⊗[ℤ_[p]] T) :=
    { toFun := fun m => Dcris.liftToBcris (p := p) ρ hcris hunram m.1
      map_add' := fun m₁ m₂ => map_add (Dcris.liftToBcris (p := p) ρ hcris hunram) m₁.1 m₂.1
      map_smul' := fun a m => by
        change Dcris.liftToBcris (p := p) ρ hcris hunram (a • m.1) =
          (BmaxFixedInt.toBcris (p := p) Γ a) • Dcris.liftToBcris (p := p) ρ hcris hunram m.1
        exact Dcris.liftToBcris_smul_O (p := p) ρ hcris hunram a m.1 }
  AlgebraTensorModule.lift
    { toFun := fun c => c • f
      map_add' := fun c₁ c₂ => by ext m; exact add_smul c₁ c₂ (f m)
      map_smul' := fun r c => by
        ext m
        change (r * c) • f m = r • (c • f m)
        exact mul_smul r c (f m) }

@[simp]
lemma IsStronglyDivisibleO.bcrisCompMap_of_isCrystalline_tmul
    {ρ : Representation ℤ_[p] Γ T} (hcris : IsCrystalline (p := p) ρ)
    (hunram : IsUnramifiedBase (p := p) Γ)
    [FiniteDimensional ℚ_[p] (Dcris (p := p) ρ)]
    {M₀ : Submodule (BmaxFixedInt (p := p) Γ) (Dcris (p := p) ρ)}
    (hM₀ : IsStronglyDivisibleO (p := p) ρ M₀)
    (c : Bcris (p := p)) (m : (hM₀.toFLModuleO).Carrier) :
    hM₀.bcrisCompMap_of_isCrystalline hcris hunram (c ⊗ₜ[BmaxFixedInt (p := p) Γ] m) =
      c • Dcris.liftToBcris (p := p) ρ hcris hunram m.1 := rfl

set_option maxHeartbeats 800000 in
/-- **General Unramified `B_cris`-Comparison Isomorphism `eComp` (Arbitrary `f ≥ 1`, no `hK0`)**:
For any unramified base `Γ` (`IsUnramifiedBase Γ`, arbitrary finite residue degree `f ≥ 1`),
any crystalline representation `ρ` on a finite free `ℤ_[p]`-module `T`, and any finitely generated
full strongly divisible `𝒪_{K₀}`-lattice `M₀ ⊂ D_cris(ρ)`, `bcrisCompMap_of_isCrystalline` is a
`B_cris`-linear isomorphism
`(Bcris ⊗[𝒪_{K₀}] M₀) ≃ₗ[Bcris] (Bcris ⊗[ℤ_[p]] T)`. -/
def IsStronglyDivisibleO.bcrisCompEquiv_of_isCrystalline
    {ι : Type*} [Fintype ι] [DecidableEq ι] (bT : Module.Basis ι ℤ_[p] T)
    {ρ : Representation ℤ_[p] Γ T} (hcris : IsCrystalline (p := p) ρ)
    (hunram : IsUnramifiedBase (p := p) Γ)
    {M₀ : Submodule (BmaxFixedInt (p := p) Γ) (Dcris (p := p) ρ)}
    (hM₀ : IsStronglyDivisibleO (p := p) ρ M₀)
    (hM₀_fg : M₀.FG)
    (hM₀_full : ∀ x : Dcris (p := p) ρ, ∃ k : ℕ, ((p : ℚ_[p]) ^ k) • x ∈ M₀) :
    (Bcris (p := p) ⊗[BmaxFixedInt (p := p) Γ] (hM₀.toFLModuleO).Carrier) ≃ₗ[Bcris (p := p)]
      (Bcris (p := p) ⊗[ℤ_[p]] T) := by
  obtain ⟨hfd_K0, hrank_K0, hfd_Qp, _⟩ :=
    Dcris.finiteDimensional_K0_and_finrank_of_isCrystalline (p := p) bT hcris hunram
  haveI : FiniteDimensional (BmaxFixed (p := p) Γ) (Dcris (p := p) ρ) := hfd_K0
  haveI : FiniteDimensional ℚ_[p] (Dcris (p := p) ρ) := hfd_Qp
  obtain ⟨hfin_O, hfree_O, hrank_O⟩ :=
    IsStronglyDivisibleO.finite_free_and_finrank (p := p) bT hcris hunram hM₀_fg hM₀_full
  haveI : Module.Finite (BmaxFixedInt (p := p) Γ) M₀ := hfin_O
  haveI : Module.Free (BmaxFixedInt (p := p) Γ) M₀ := hfree_O
  let dM : ℕ := Module.finrank (BmaxFixedInt (p := p) Γ) M₀
  let bM : Module.Basis (Fin dM) (BmaxFixedInt (p := p) Γ) M₀ :=
    Module.finBasis (BmaxFixedInt (p := p) Γ) M₀
  let bM_K0 : Module.Basis (Fin dM) (BmaxFixed (p := p) Γ) (Dcris (p := p) ρ) :=
    Dcris.basisK0OfOLatticeBasis (p := p) hM₀_full bM
  have hbM_K0_apply : ∀ j : Fin dM, bM_K0 j = (bM j).1 := fun j =>
    Dcris.basisK0OfOLatticeBasis_apply (p := p) hM₀_full bM j
  let eIdx : ι ≃ Fin dM := (Fintype.equivFin ι).trans (finCongr hrank_O.symm)
  let bT_fin : Module.Basis (Fin dM) ℤ_[p] T := bT.reindex eIdx
  -- Upgrade `bM_K0` to a `Bmax`-basis `bM_Bmax` of `Bmax ⊗[ℤ_[p]] T` via `compEquiv_of_isCrystalline`.
  let eCompBmax := Dcris.compEquiv_of_isCrystalline (p := p) ρ hcris hunram
  let bM_Bmax : Module.Basis (Fin dM) (Bmax (p := p)) (Bmax (p := p) ⊗[ℤ_[p]] T) :=
    (bM_K0.baseChange (Bmax (p := p))).map eCompBmax
  have hbM_Bmax_apply : ∀ j : Fin dM, bM_Bmax j = (bM j).1.1 := fun j => by
    simp [bM_Bmax, eCompBmax, Dcris.compEquiv_of_isCrystalline, Module.Basis.baseChange_apply,
      hbM_K0_apply]
  let bT_Bmax : Module.Basis (Fin dM) (Bmax (p := p)) (Bmax (p := p) ⊗[ℤ_[p]] T) :=
    bT_fin.baseChange (Bmax (p := p))
  -- Change-of-basis matrix `P ∈ GL_{dM}(Bmax)` with inverse `Q`.
  let P : Matrix (Fin dM) (Fin dM) (Bmax (p := p)) := LinearMap.toMatrix bM_Bmax bT_Bmax LinearMap.id
  let Q : Matrix (Fin dM) (Fin dM) (Bmax (p := p)) := LinearMap.toMatrix bT_Bmax bM_Bmax LinearMap.id
  have hPQ : P * Q = 1 := by
    rw [← LinearMap.toMatrix_comp, LinearMap.comp_id, LinearMap.toMatrix_id]
  have hQP : Q * P = 1 := by
    rw [← LinearMap.toMatrix_comp, LinearMap.comp_id, LinearMap.toMatrix_id]
  -- Semilinear Frobenius matrices `A, A_inv ∈ M_{dM}(K₀)` with `A_inv * A.map σ⁻¹ = 1`.
  let σ := BmaxFixed.frobEquiv (p := p) (Γ := Γ)
  let φEquiv := Dcris.frobQpEquiv_of_isCrystalline (p := p) ρ hcris hunram
  let A : Matrix (Fin dM) (Fin dM) (BmaxFixed (p := p) Γ) :=
    fun k j => bM_K0.repr (φEquiv (bM_K0 j)) k
  let A_inv : Matrix (Fin dM) (Fin dM) (BmaxFixed (p := p) Γ) :=
    fun k j => bM_K0.repr (φEquiv.symm (bM_K0 j)) k
  let A_siginv : Matrix (Fin dM) (Fin dM) (BmaxFixed (p := p) Γ) := A.map σ.symm
  have hAinv_Asiginv : A_inv * A_siginv = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h1 : φEquiv.symm (φEquiv (bM_K0 j)) = bM_K0 j := φEquiv.symm_apply_apply (bM_K0 j)
    have h2 : φEquiv (bM_K0 j) = ∑ k : Fin dM, A k j • bM_K0 k := (bM_K0.sum_repr _).symm
    have h3 : φEquiv.symm (φEquiv (bM_K0 j)) =
        ∑ k : Fin dM, σ.symm (A k j) • φEquiv.symm (bM_K0 k) := by
      rw [h2, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact Dcris.frobQpEquiv_symm_smul_K0 (p := p) ρ hcris hunram (A k j) (bM_K0 k)
    have h4 := congrArg (fun x => bM_K0.repr x i) (h3.symm.trans h1)
    rw [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, Module.Basis.repr_self,
      Finsupp.single_apply] at h4
    have h5 : ∑ k : Fin dM, A_inv i k * A_siginv k j =
        ∑ k : Fin dM, (bM_K0.repr (σ.symm (A k j) • φEquiv.symm (bM_K0 k))) i := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
      rfl
    rw [h5, h4]
    by_cases hij : i = j <;> simp [hij, eq_comm]
  have hAsiginv_Ainv : A_siginv * A_inv = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h1 : φEquiv (φEquiv.symm (bM_K0 j)) = bM_K0 j := φEquiv.apply_symm_apply (bM_K0 j)
    have h2 : φEquiv.symm (bM_K0 j) = ∑ k : Fin dM, A_inv k j • bM_K0 k := (bM_K0.sum_repr _).symm
    have h3 : φEquiv (φEquiv.symm (bM_K0 j)) =
        ∑ k : Fin dM, σ (A_inv k j) • φEquiv (bM_K0 k) := by
      rw [h2, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      change Dcris.frob (p := p) ρ (A_inv k j • bM_K0 k) = _
      rw [map_smulₛₗ]
      rfl
    have h4 := congrArg (fun x => σ.symm (bM_K0.repr x i)) (h3.symm.trans h1)
    rw [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, map_sum, Module.Basis.repr_self,
      Finsupp.single_apply] at h4
    have h5 : ∑ k : Fin dM, A_siginv i k * A_inv k j =
        ∑ k : Fin dM, σ.symm ((bM_K0.repr (σ (A_inv k j) • φEquiv (bM_K0 k))) i) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, map_mul,
        AlgEquiv.symm_apply_apply, mul_comm]
      rfl
    rw [h5, h4]
    by_cases hij : i = j <;> simp [hij, eq_comm, map_one, map_zero]
  let Ainv_Bmax : Matrix (Fin dM) (Fin dM) (Bmax (p := p)) :=
    A_inv.map (BmaxFixed (p := p) Γ).val.toRingHom
  let Asiginv_Bmax : Matrix (Fin dM) (Fin dM) (Bmax (p := p)) :=
    A_siginv.map (BmaxFixed (p := p) Γ).val.toRingHom
  have hAinv_mul : Ainv_Bmax * Asiginv_Bmax = 1 := by
    rw [← Matrix.map_mul, hAinv_Asiginv, Matrix.map_one _ (map_zero _) (map_one _)]
  have hAsiginv_mul : Asiginv_Bmax * Ainv_Bmax = 1 := by
    rw [← Matrix.map_mul, hAsiginv_Ainv, Matrix.map_one _ (map_zero _) (map_one _)]
  -- Matrix of `bcrisCompMap_of_isCrystalline` in `(bM_Bcris, bT_Bcris)` is `(P * Ainv_Bmax).map frobToBcris`.
  let bM_Bcris : Module.Basis (Fin dM) (Bcris (p := p))
      (Bcris (p := p) ⊗[BmaxFixedInt (p := p) Γ] (hM₀.toFLModuleO).Carrier) :=
    bM.baseChange (Bcris (p := p))
  let bT_Bcris : Module.Basis (Fin dM) (Bcris (p := p)) (Bcris (p := p) ⊗[ℤ_[p]] T) :=
    bT_fin.baseChange (Bcris (p := p))
  let P_cris : Matrix (Fin dM) (Fin dM) (Bcris (p := p)) :=
    (P * Ainv_Bmax).map (Bmax.frobToBcris (p := p))
  let Q_cris : Matrix (Fin dM) (Fin dM) (Bcris (p := p)) :=
    (Asiginv_Bmax * Q).map (Bmax.frobToBcris (p := p))
  have hPcris_Qcris : P_cris * Q_cris = 1 := by
    dsimp only [P_cris, Q_cris]
    rw [← Matrix.map_mul]
    have h1 : P * Ainv_Bmax * (Asiginv_Bmax * Q) = 1 := by
      rw [mul_assoc, ← mul_assoc Ainv_Bmax Asiginv_Bmax Q, hAinv_mul, one_mul, hPQ]
    rw [h1, Matrix.map_one _ (map_zero _) (map_one _)]
  have hQcris_Pcris : Q_cris * P_cris = 1 := by
    dsimp only [P_cris, Q_cris]
    rw [← Matrix.map_mul]
    have h1 : Asiginv_Bmax * Q * (P * Ainv_Bmax) = 1 := by
      rw [mul_assoc, ← mul_assoc Q P Ainv_Bmax, hQP, one_mul, hAsiginv_mul]
    rw [h1, Matrix.map_one _ (map_zero _) (map_one _)]
  -- Check `toMatrix bM_Bcris bT_Bcris (bcrisCompMap_of_isCrystalline hcris) = P_cris`.
  have hmat_eq : LinearMap.toMatrix bM_Bcris bT_Bcris
      (hM₀.bcrisCompMap_of_isCrystalline hcris hunram) = P_cris := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    have hphi_inv : (φEquiv.symm (bM j).1).1 =
        ∑ k : Fin dM, (A_inv k j).1 • (bM k).1.1 := by
      have h1 : φEquiv.symm (bM_K0 j) = ∑ k : Fin dM, A_inv k j • bM_K0 k :=
        (bM_K0.sum_repr _).symm
      have h2 := congrArg Subtype.val h1
      change (φEquiv.symm (bM j).1).1 = _
      rw [← hbM_K0_apply j, h2, AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun k _ => ?_
      change (A_inv k j).1 • (bM_K0 k).1 = (A_inv k j).1 • (bM k).1.1
      rw [hbM_K0_apply k]
    have hbM_expand : ∀ k : Fin dM, (bM k).1.1 =
        ∑ l : Fin dM, P l k • ((1 : Bmax (p := p)) ⊗ₜ[ℤ_[p]] bT_fin l) := by
      intro k
      conv_lhs => rw [← hbM_Bmax_apply k, ← bT_Bmax.sum_repr (bM_Bmax k)]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [show P l k = bT_Bmax.repr (bM_Bmax k) l from
          LinearMap.toMatrix_apply bM_Bmax bT_Bmax LinearMap.id l k,
        show bT_Bmax l = (1 : Bmax (p := p)) ⊗ₜ[ℤ_[p]] bT_fin l from Module.Basis.baseChange_apply _ _ _]
    have hphi_expand : (φEquiv.symm (bM j).1).1 =
        ∑ l : Fin dM, (P * Ainv_Bmax) l j • ((1 : Bmax (p := p)) ⊗ₜ[ℤ_[p]] bT_fin l) := by
      rw [hphi_inv]
      simp_rw [hbM_expand, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Matrix.mul_apply, Finset.sum_smul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_smul, mul_comm]
      rfl
    have hΦ_apply : hM₀.bcrisCompMap_of_isCrystalline hcris hunram (bM_Bcris j) =
        ∑ l : Fin dM, P_cris l j • bT_Bcris l := by
      rw [show bM_Bcris j = (1 : Bcris (p := p)) ⊗ₜ[BmaxFixedInt (p := p) Γ] bM j from
          Module.Basis.baseChange_apply _ _ _,
        IsStronglyDivisibleO.bcrisCompMap_of_isCrystalline_tmul, one_smul, Dcris.liftToBcris_apply]
      change TensorProduct.map (Bmax.frobToBcris (p := p)).toLinearMap LinearMap.id
          (φEquiv.symm (bM j).1).1 = _
      rw [hphi_expand, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [smul_tmul', smul_eq_mul, mul_one, TensorProduct.map_tmul]
      simp only [AlgHom.toLinearMap_apply, LinearMap.id_coe, id_eq, bT_Bcris,
        Module.Basis.baseChange_apply, smul_tmul', smul_eq_mul, mul_one, P_cris, Matrix.map_apply]
    rw [hΦ_apply, map_sum]
    simp [Module.Basis.repr_self, Finsupp.single_apply]
  refine LinearEquiv.ofBijective (hM₀.bcrisCompMap_of_isCrystalline hcris hunram) ?_
  let invMap : (Bcris (p := p) ⊗[ℤ_[p]] T) →ₗ[Bcris (p := p)]
      (Bcris (p := p) ⊗[BmaxFixedInt (p := p) Γ] (hM₀.toFLModuleO).Carrier) :=
    Matrix.toLin bT_Bcris bM_Bcris Q_cris
  have hleft : invMap.comp (hM₀.bcrisCompMap_of_isCrystalline hcris hunram) = LinearMap.id := by
    apply (LinearMap.toMatrix bM_Bcris bM_Bcris).injective
    rw [LinearMap.toMatrix_comp bM_Bcris bT_Bcris bM_Bcris, hmat_eq,
      LinearMap.toMatrix_toLin, hQcris_Pcris, LinearMap.toMatrix_id]
  have hright : (hM₀.bcrisCompMap_of_isCrystalline hcris hunram).comp invMap = LinearMap.id := by
    apply (LinearMap.toMatrix bT_Bcris bT_Bcris).injective
    rw [LinearMap.toMatrix_comp bT_Bcris bM_Bcris bT_Bcris, hmat_eq,
      LinearMap.toMatrix_toLin, hPcris_Qcris, LinearMap.toMatrix_id]
  exact ⟨Function.LeftInverse.injective (g := invMap) (fun z => by
      simpa using DFunLike.congr_fun hleft z),
    Function.RightInverse.surjective (g := invMap) (fun z => by
      simpa using DFunLike.congr_fun hright z)⟩

@[simp]
lemma IsStronglyDivisibleO.bcrisCompEquiv_of_isCrystalline_apply
    {ι : Type*} [Fintype ι] [DecidableEq ι] (bT : Module.Basis ι ℤ_[p] T)
    {ρ : Representation ℤ_[p] Γ T} (hcris : IsCrystalline (p := p) ρ)
    (hunram : IsUnramifiedBase (p := p) Γ)
    {M₀ : Submodule (BmaxFixedInt (p := p) Γ) (Dcris (p := p) ρ)}
    (hM₀ : IsStronglyDivisibleO (p := p) ρ M₀)
    (hM₀_fg : M₀.FG)
    (hM₀_full : ∀ x : Dcris (p := p) ρ, ∃ k : ℕ, ((p : ℚ_[p]) ^ k) • x ∈ M₀)
    (z : Bcris (p := p) ⊗[BmaxFixedInt (p := p) Γ] (hM₀.toFLModuleO).Carrier) :
    hM₀.bcrisCompEquiv_of_isCrystalline bT hcris hunram hM₀_fg hM₀_full z =
      @IsStronglyDivisibleO.bcrisCompMap_of_isCrystalline p hp Γ _ _ T _ _ ρ hcris hunram
        (Dcris.finiteDimensional_K0_and_finrank_of_isCrystalline (p := p) bT hcris hunram).2.2.1
        M₀ hM₀ z := by
  dsimp [IsStronglyDivisibleO.bcrisCompEquiv_of_isCrystalline]; rfl

/-- Compatibility `heComp_toBmax`: `(Bcris.toBmax ⊗ id) (eComp (1 ⊗ₜ m)) = m.1.1`. -/
theorem IsStronglyDivisibleO.bcrisCompEquiv_toBmax
    {ι : Type*} [Fintype ι] [DecidableEq ι] (bT : Module.Basis ι ℤ_[p] T)
    {ρ : Representation ℤ_[p] Γ T} (hcris : IsCrystalline (p := p) ρ)
    (hunram : IsUnramifiedBase (p := p) Γ)
    {M₀ : Submodule (BmaxFixedInt (p := p) Γ) (Dcris (p := p) ρ)}
    (hM₀ : IsStronglyDivisibleO (p := p) ρ M₀)
    (hM₀_fg : M₀.FG)
    (hM₀_full : ∀ x : Dcris (p := p) ρ, ∃ k : ℕ, ((p : ℚ_[p]) ^ k) • x ∈ M₀)
    (m : (hM₀.toFLModuleO).Carrier) :
    TensorProduct.map (Bcris.toBmax (p := p)).toLinearMap (LinearMap.id : T →ₗ[ℤ_[p]] T)
        (hM₀.bcrisCompEquiv_of_isCrystalline bT hcris hunram hM₀_fg hM₀_full
          ((1 : Bcris (p := p)) ⊗ₜ[BmaxFixedInt (p := p) Γ] m)) = m.1.1 := by
  have _ : FiniteDimensional ℚ_[p] (Dcris (p := p) ρ) :=
    (Dcris.finiteDimensional_K0_and_finrank_of_isCrystalline (p := p) bT hcris hunram).2.2.1
  rw [IsStronglyDivisibleO.bcrisCompEquiv_of_isCrystalline_apply,
    IsStronglyDivisibleO.bcrisCompMap_of_isCrystalline_tmul, one_smul]
  exact Dcris.toBmax_liftToBcris (p := p) ρ hcris hunram m.1

/-- Compatibility `heComp_gal` (on `1 ⊗ₜ m`): `eComp (1 ⊗ₜ m)` is `Γ`-invariant. -/
theorem IsStronglyDivisibleO.bcrisCompEquiv_gal_one_tmul
    {ι : Type*} [Fintype ι] [DecidableEq ι] (bT : Module.Basis ι ℤ_[p] T)
    {ρ : Representation ℤ_[p] Γ T} (hcris : IsCrystalline (p := p) ρ)
    (hunram : IsUnramifiedBase (p := p) Γ)
    {M₀ : Submodule (BmaxFixedInt (p := p) Γ) (Dcris (p := p) ρ)}
    (hM₀ : IsStronglyDivisibleO (p := p) ρ M₀)
    (hM₀_fg : M₀.FG)
    (hM₀_full : ∀ x : Dcris (p := p) ρ, ∃ k : ℕ, ((p : ℚ_[p]) ^ k) • x ∈ M₀)
    (g : Γ) (m : (hM₀.toFLModuleO).Carrier) :
    TensorProduct.map (Bcris.galActHom (p := p) (toGp g)).toLinearMap (ρ g)
        (hM₀.bcrisCompEquiv_of_isCrystalline bT hcris hunram hM₀_fg hM₀_full
          ((1 : Bcris (p := p)) ⊗ₜ[BmaxFixedInt (p := p) Γ] m)) =
      hM₀.bcrisCompEquiv_of_isCrystalline bT hcris hunram hM₀_fg hM₀_full
        ((1 : Bcris (p := p)) ⊗ₜ[BmaxFixedInt (p := p) Γ] m) := by
  have _ : FiniteDimensional ℚ_[p] (Dcris (p := p) ρ) :=
    (Dcris.finiteDimensional_K0_and_finrank_of_isCrystalline (p := p) bT hcris hunram).2.2.1
  rw [IsStronglyDivisibleO.bcrisCompEquiv_of_isCrystalline_apply,
    IsStronglyDivisibleO.bcrisCompMap_of_isCrystalline_tmul, one_smul]
  exact Dcris.galAct_liftToBcris (p := p) ρ hcris hunram g m.1

/-- Compatibility `heComp_frob` (on `1 ⊗ₜ m`):
`eComp (1 ⊗ₜ Φ^0(m)) = (Bcris.frob ⊗ id) (eComp (1 ⊗ₜ m))`. -/
theorem IsStronglyDivisibleO.bcrisCompEquiv_frob_one_tmul
    {ι : Type*} [Fintype ι] [DecidableEq ι] (bT : Module.Basis ι ℤ_[p] T)
    {ρ : Representation ℤ_[p] Γ T} (hcris : IsCrystalline (p := p) ρ)
    (hunram : IsUnramifiedBase (p := p) Γ)
    {M₀ : Submodule (BmaxFixedInt (p := p) Γ) (Dcris (p := p) ρ)}
    (hM₀ : IsStronglyDivisibleO (p := p) ρ M₀)
    (hM₀_fg : M₀.FG)
    (hM₀_full : ∀ x : Dcris (p := p) ρ, ∃ k : ℕ, ((p : ℚ_[p]) ^ k) • x ∈ M₀)
    (m : (hM₀.toFLModuleO).Carrier) :
    hM₀.bcrisCompEquiv_of_isCrystalline bT hcris hunram hM₀_fg hM₀_full
        ((1 : Bcris (p := p)) ⊗ₜ[BmaxFixedInt (p := p) Γ]
          ((hM₀.toFLModuleO).divFrob 0 ⟨m, hM₀.fil_zero m.1 m.2⟩)) =
      TensorProduct.map (Bcris.frob (p := p)).toLinearMap (LinearMap.id : T →ₗ[ℤ_[p]] T)
        (hM₀.bcrisCompEquiv_of_isCrystalline bT hcris hunram hM₀_fg hM₀_full
          ((1 : Bcris (p := p)) ⊗ₜ[BmaxFixedInt (p := p) Γ] m)) := by
  have _ : FiniteDimensional ℚ_[p] (Dcris (p := p) ρ) :=
    (Dcris.finiteDimensional_K0_and_finrank_of_isCrystalline (p := p) bT hcris hunram).2.2.1
  rw [IsStronglyDivisibleO.bcrisCompEquiv_of_isCrystalline_apply,
    IsStronglyDivisibleO.bcrisCompEquiv_of_isCrystalline_apply,
    IsStronglyDivisibleO.bcrisCompMap_of_isCrystalline_tmul,
    IsStronglyDivisibleO.bcrisCompMap_of_isCrystalline_tmul, one_smul, one_smul]
  have hdiv0 : ((hM₀.toFLModuleO).divFrob 0 ⟨m, hM₀.fil_zero m.1 m.2⟩).1 =
      Dcris.frobQp (p := p) ρ m.1 := by
    change ((p : ℚ_[p]) ^ 0)⁻¹ • Dcris.frobQp (p := p) ρ m.1 = Dcris.frobQp (p := p) ρ m.1
    simp
  rw [hdiv0]
  exact Dcris.frob_liftToBcris (p := p) ρ hcris hunram m.1

/-- Helper: `Dcris.hodgeFil ρ 0 = ⊤` and `Dcris.hodgeFil ρ (p - 1) = ⊥` follow
from any full strongly divisible `𝒪_{K₀}`-lattice `M₀ ⊂ D_cris(ρ)`. -/
lemma Dcris.hodgeFil_zero_and_top_of_full_stronglyDivisibleO
    {ρ : Representation ℤ_[p] Γ T}
    {M₀ : Submodule (BmaxFixedInt (p := p) Γ) (Dcris (p := p) ρ)}
    (hM₀ : IsStronglyDivisibleO (p := p) ρ M₀)
    (hM₀_full : ∀ x : Dcris (p := p) ρ, ∃ k : ℕ, ((p : ℚ_[p]) ^ k) • x ∈ M₀) :
    Dcris.hodgeFil (p := p) ρ 0 = ⊤ ∧ Dcris.hodgeFil (p := p) ρ ((p - 1 : ℕ) : ℤ) = ⊥ := by
  constructor
  · rw [eq_top_iff]
    intro x _
    obtain ⟨k, hk⟩ := hM₀_full x
    have h0 : ((p : ℚ_[p]) ^ k) • x ∈ Dcris.hodgeFil (p := p) ρ 0 := hM₀.fil_zero _ hk
    have hpk : ((p : ℚ_[p]) ^ k) ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    have h1 := (Dcris.hodgeFil (p := p) ρ 0).smul_mem
      (algebraMap ℚ_[p] (BmaxFixed (p := p) Γ) (((p : ℚ_[p]) ^ k)⁻¹)) h0
    rwa [algebraMap_smul, smul_smul, inv_mul_cancel₀ hpk, one_smul] at h1
  · rw [eq_bot_iff]
    intro x hx
    obtain ⟨k, hk⟩ := hM₀_full x
    have hpk : ((p : ℚ_[p]) ^ k) ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    have htop_k : ((p : ℚ_[p]) ^ k) • x ∈ Dcris.hodgeFil (p := p) ρ ((p - 1 : ℕ) : ℤ) := by
      have h1 := (Dcris.hodgeFil (p := p) ρ ((p - 1 : ℕ) : ℤ)).smul_mem
        (algebraMap ℚ_[p] (BmaxFixed (p := p) Γ) ((p : ℚ_[p]) ^ k)) hx
      rwa [algebraMap_smul] at h1
    have hzero : ((p : ℚ_[p]) ^ k) • x = 0 := hM₀.fil_top _ hk htop_k
    exact (smul_eq_zero.mp hzero).resolve_left hpk

/-- View an element of `(AcrisPeriodTargetUnram Γ).Carrier` directly as `Acris`. -/
private abbrev asAcrisU {Γ : Type*} [Group Γ] [OverGp Γ p]
    (x : (AcrisPeriodTargetUnram (p := p) Γ).Carrier) : Acris (p := p) := x

/-- `ℤ_[p]`-module structure on `TcrisHom M (AcrisPeriodTargetUnram Γ)` (since `ℤ_[p]` is fixed by
`BmaxFixedInt.frobHom Γ`). -/
instance TcrisHom.instModuleZpUnram
    {M : FLModule (BmaxFixedInt (p := p) Γ) (BmaxFixedInt.frobHom (p := p) Γ) p} :
    Module ℤ_[p] (TcrisHom M (AcrisPeriodTargetUnram (p := p) Γ)) where
  smul c f :=
    { toLinearMap := algebraMap ℤ_[p] (BmaxFixedInt (p := p) Γ) c • f.toLinearMap
      map_fil := fun r hr => by
        rintro _ ⟨x, hx, rfl⟩
        exact ((AcrisPeriodTargetUnram (p := p) Γ).fil r).smul_mem
          (algebraMap ℤ_[p] (BmaxFixedInt (p := p) Γ) c) (f.map_fil r hr ⟨x, hx, rfl⟩)
      comm_divFrob := fun r hr x => by
        change algebraMap ℤ_[p] (BmaxFixedInt (p := p) Γ) c • f.toLinearMap (M.divFrob r x) =
          (AcrisPeriodTargetUnram (p := p) Γ).divFrob r hr
            ⟨algebraMap ℤ_[p] (BmaxFixedInt (p := p) Γ) c • f.toLinearMap x.1, _⟩
        rw [f.comm_divFrob r hr x]
        have hsm : (⟨algebraMap ℤ_[p] (BmaxFixedInt (p := p) Γ) c • f.toLinearMap x.1,
            ((AcrisPeriodTargetUnram (p := p) Γ).fil r).smul_mem
              (algebraMap ℤ_[p] (BmaxFixedInt (p := p) Γ) c)
              (f.map_fil r hr ⟨x.1, x.2, rfl⟩)⟩ :
            (AcrisPeriodTargetUnram (p := p) Γ).fil r) =
            algebraMap ℤ_[p] (BmaxFixedInt (p := p) Γ) c •
              ⟨f.toLinearMap x.1, f.map_fil r hr ⟨x.1, x.2, rfl⟩⟩ := rfl
        rw [hsm, map_smulₛₗ]
        have hfix : BmaxFixedInt.frobHom (p := p) Γ
            (algebraMap ℤ_[p] (BmaxFixedInt (p := p) Γ) c) =
            algebraMap ℤ_[p] (BmaxFixedInt (p := p) Γ) c :=
          (BmaxFixedInt.frobEquiv (p := p) Γ).commutes c
        rw [hfix] }
  one_smul f := TcrisHom.ext fun x => by
    change algebraMap ℤ_[p] (BmaxFixedInt (p := p) Γ) 1 • f.toLinearMap x = f.toLinearMap x
    rw [map_one, one_smul]
  mul_smul c₁ c₂ f := TcrisHom.ext fun x => by
    change algebraMap ℤ_[p] (BmaxFixedInt (p := p) Γ) (c₁ * c₂) • f.toLinearMap x =
      algebraMap ℤ_[p] (BmaxFixedInt (p := p) Γ) c₁ •
        (algebraMap ℤ_[p] (BmaxFixedInt (p := p) Γ) c₂ • f.toLinearMap x)
    rw [map_mul, mul_smul]
  smul_zero c := TcrisHom.ext fun x => by
    change algebraMap ℤ_[p] (BmaxFixedInt (p := p) Γ) c • (0 : Acris (p := p)) = 0
    exact smul_zero _
  smul_add c f₁ f₂ := TcrisHom.ext fun x => by
    change algebraMap ℤ_[p] (BmaxFixedInt (p := p) Γ) c • (f₁.toLinearMap x + f₂.toLinearMap x) =
      algebraMap ℤ_[p] (BmaxFixedInt (p := p) Γ) c • f₁.toLinearMap x +
        algebraMap ℤ_[p] (BmaxFixedInt (p := p) Γ) c • f₂.toLinearMap x
    exact smul_add _ _ _
  add_smul c₁ c₂ f := TcrisHom.ext fun x => by
    change algebraMap ℤ_[p] (BmaxFixedInt (p := p) Γ) (c₁ + c₂) • f.toLinearMap x =
      algebraMap ℤ_[p] (BmaxFixedInt (p := p) Γ) c₁ • f.toLinearMap x +
        algebraMap ℤ_[p] (BmaxFixedInt (p := p) Γ) c₂ • f.toLinearMap x
    rw [map_add, add_smul]
  zero_smul f := TcrisHom.ext fun x => by
    change algebraMap ℤ_[p] (BmaxFixedInt (p := p) Γ) 0 • f.toLinearMap x = 0
    rw [map_zero, zero_smul]

/-- Helper: `B_cris`-linear extension of `f : TcrisHom hM₀.toFLModuleO (AcrisPeriodTargetUnram Γ)`
to `B_cris ⊗_{𝒪_{K₀}} M₀ →ₗ[B_cris] B_cris`. -/
def IsStronglyDivisibleO.liftToBcrisO
    {ρ : Representation ℤ_[p] Γ T}
    {M₀ : Submodule (BmaxFixedInt (p := p) Γ) (Dcris (p := p) ρ)}
    (hM₀ : IsStronglyDivisibleO (p := p) ρ M₀)
    (f : TcrisHom hM₀.toFLModuleO (AcrisPeriodTargetUnram (p := p) Γ)) :
    (Bcris (p := p) ⊗[BmaxFixedInt (p := p) Γ] (hM₀.toFLModuleO).Carrier) →ₗ[Bcris (p := p)]
      Bcris (p := p) :=
  let fB : (hM₀.toFLModuleO).Carrier →ₗ[BmaxFixedInt (p := p) Γ] Bcris (p := p) :=
    { toFun := fun m => algebraMap (Acris (p := p)) (Bcris (p := p)) (asAcrisU (f.toLinearMap m))
      map_add' := fun m₁ m₂ => by
        change algebraMap (Acris (p := p)) (Bcris (p := p))
          (asAcrisU (f.toLinearMap (m₁ + m₂))) = _
        rw [map_add]
        exact map_add (algebraMap (Acris (p := p)) (Bcris (p := p))) _ _
      map_smul' := fun a m => by
        change algebraMap (Acris (p := p)) (Bcris (p := p))
          (asAcrisU (f.toLinearMap (a • m))) = BmaxFixedInt.toBcris (p := p) Γ a *
            algebraMap (Acris (p := p)) (Bcris (p := p)) (asAcrisU (f.toLinearMap m))
        rw [map_smul]
        change algebraMap (Acris (p := p)) (Bcris (p := p))
          (BmaxFixedInt.toAcris (p := p) Γ a * asAcrisU (f.toLinearMap m)) = _
        rw [map_mul]; rfl }
  AlgebraTensorModule.lift
    { toFun := fun c => c • fB
      map_add' := fun c₁ c₂ => by ext m; exact add_smul c₁ c₂ (fB m)
      map_smul' := fun r c => by
        ext m
        change (r * c) • fB m = r • (c • fB m)
        exact mul_smul r c (fB m) }

/-- Unramified comparison map `T_cris^*(M₀, A_cris) →ₗ[ℤ_[p]] (T →ₗ[ℤ_[p]] B_cris)` from
`eComp : (B_cris ⊗[𝒪_{K₀}] M₀) ≃ₗ[B_cris] (B_cris ⊗[ℤ_[p]] T)`. -/
def IsStronglyDivisibleO.compToBcrisDualO
    {ρ : Representation ℤ_[p] Γ T}
    {M₀ : Submodule (BmaxFixedInt (p := p) Γ) (Dcris (p := p) ρ)}
    (hM₀ : IsStronglyDivisibleO (p := p) ρ M₀)
    (eComp : (Bcris (p := p) ⊗[BmaxFixedInt (p := p) Γ] (hM₀.toFLModuleO).Carrier) ≃ₗ[Bcris (p := p)]
      (Bcris (p := p) ⊗[ℤ_[p]] T)) :
    TcrisHom hM₀.toFLModuleO (AcrisPeriodTargetUnram (p := p) Γ) →ₗ[ℤ_[p]]
      (T →ₗ[ℤ_[p]] Bcris (p := p)) where
  toFun f :=
    { toFun := fun t => hM₀.liftToBcrisO f (eComp.symm ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] t))
      map_add' := fun t₁ t₂ => by rw [tmul_add, map_add, map_add]
      map_smul' := fun c t => by
        rw [tmul_smul, ← algebraMap_smul (Bcris (p := p)) c, map_smul, map_smul, algebraMap_smul]
        rfl }
  map_add' f₁ f₂ := LinearMap.ext fun t => by
    change hM₀.liftToBcrisO (f₁ + f₂) (eComp.symm ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] t)) =
      hM₀.liftToBcrisO f₁ (eComp.symm ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] t)) +
        hM₀.liftToBcrisO f₂ (eComp.symm ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] t))
    generalize eComp.symm ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] t) = z
    induction z using TensorProduct.inductionOn with
    | tmul b m =>
      change b * algebraMap (Acris (p := p)) (Bcris (p := p))
          (asAcrisU (f₁.toLinearMap m) + asAcrisU (f₂.toLinearMap m)) =
        b * algebraMap (Acris (p := p)) (Bcris (p := p)) (asAcrisU (f₁.toLinearMap m)) +
          b * algebraMap (Acris (p := p)) (Bcris (p := p)) (asAcrisU (f₂.toLinearMap m))
      rw [map_add, mul_add]
    | add z₁ z₂ hz₁ hz₂ =>
      simp only [map_add, hz₁, hz₂]; abel
  map_smul' c f := LinearMap.ext fun t => by
    change hM₀.liftToBcrisO (c • f) (eComp.symm ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] t)) =
      c • hM₀.liftToBcrisO f (eComp.symm ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] t))
    generalize eComp.symm ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] t) = z
    induction z using TensorProduct.inductionOn with
    | tmul b m =>
      change b * algebraMap (Acris (p := p)) (Bcris (p := p))
          (BmaxFixedInt.toAcris (p := p) Γ (algebraMap ℤ_[p] (BmaxFixedInt (p := p) Γ) c) *
            asAcrisU (f.toLinearMap m)) =
        c • (b * algebraMap (Acris (p := p)) (Bcris (p := p)) (asAcrisU (f.toLinearMap m)))
      rw [(BmaxFixedInt.toAcris (p := p) Γ).commutes c, map_mul,
        ← IsScalarTower.algebraMap_apply ℤ_[p] (Acris (p := p)) (Bcris (p := p)), Algebra.smul_def]
      ring
    | add z₁ z₂ hz₁ hz₂ =>
      simp only [map_add, smul_add, hz₁, hz₂]

set_option maxHeartbeats 1200000 in
/-- **Filteredness of `eComp.symm` over `B_dR` for Arbitrary Unramified `f ≥ 1`**:
For every `t : T`, the base change of `eComp.symm (1 ⊗ₜ t)` to `B_dR ⊗_{𝒪_{K₀}} M₀` lies in
`Fil^0(B_dR ⊗_{𝒪_{K₀}} M₀) = ∑_j t^{-w_j} B_dR⁺ ⊗_{𝒪_{K₀}} Fil^{w_j} M₀` with `w_j ≤ p - 1`. -/
theorem IsStronglyDivisibleO.bcrisCompEquiv_symm_filtered
    {ι : Type*} [Fintype ι] [DecidableEq ι] (bT : Module.Basis ι ℤ_[p] T)
    {ρ : Representation ℤ_[p] Γ T} (hcris : IsCrystalline (p := p) ρ)
    (hunram : IsUnramifiedBase (p := p) Γ)
    {M₀ : Submodule (BmaxFixedInt (p := p) Γ) (Dcris (p := p) ρ)}
    (hM₀ : IsStronglyDivisibleO (p := p) ρ M₀)
    (hM₀_fg : M₀.FG)
    (hM₀_full : ∀ x : Dcris (p := p) ρ, ∃ k : ℕ, ((p : ℚ_[p]) ^ k) • x ∈ M₀)
    (t : T) :
    ∃ (k : ℕ) (idx : Fin k → ℕ) (_ : ∀ j, idx j ≤ p - 1)
      (b : Fin k → BdRPlus (p := p)) (m : ∀ j, (hM₀.toFLModuleO).fil (idx j)),
      TensorProduct.map
          (Bcris.toBdRAlgHomO (p := p) Γ).toLinearMap
          (LinearMap.id : (hM₀.toFLModuleO).Carrier →ₗ[BmaxFixedInt (p := p) Γ]
            (hM₀.toFLModuleO).Carrier)
          ((hM₀.bcrisCompEquiv_of_isCrystalline bT hcris hunram hM₀_fg hM₀_full).symm
            ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] t)) =
        ∑ j : Fin k,
          ((((tUnit (p := p) ^ (-(idx j : ℤ)) : (BdR (p := p))ˣ) : BdR (p := p)) *
            algebraMap (BdRPlus (p := p)) (BdR (p := p)) (b j)) ⊗ₜ[BmaxFixedInt (p := p) Γ]
              (m j).1) := by
  obtain ⟨hfd_K0, hrank_K0, hfd_Qp, _⟩ :=
    Dcris.finiteDimensional_K0_and_finrank_of_isCrystalline (p := p) bT hcris hunram
  have _ : FiniteDimensional (BmaxFixed (p := p) Γ) (Dcris (p := p) ρ) := hfd_K0
  have _ : FiniteDimensional ℚ_[p] (Dcris (p := p) ρ) := hfd_Qp
  have _ : FiniteDimensional ℚ_[p] (BmaxFixed (p := p) Γ) :=
    BmaxFixed.instFiniteDimensionalChartFree (p := p) Γ
  let fDeg : ℕ := Module.finrank ℚ_[p] (BmaxFixed (p := p) Γ)
  have hfDeg_pos : 0 < fDeg := Module.finrank_pos
  let d : ℕ := Module.finrank (BmaxFixed (p := p) Γ) (Dcris (p := p) ρ)
  -- Handle trivial rank-0 case separately.
  by_cases hd0 : d = 0
  · have hcard0 : Fintype.card ι = 0 := by omega
    have _ : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard0
    have ht0 : t = 0 := by
      rw [← bT.sum_repr t]
      exact Finset.sum_eq_zero fun i _ => IsEmpty.elim ‹IsEmpty ι› i
    refine ⟨0, Fin.elim0, fun j => j.elim0, Fin.elim0, fun j => j.elim0, ?_⟩
    rw [ht0, TensorProduct.tmul_zero, map_zero, map_zero]
    exact (Finset.sum_eq_zero fun j _ => j.elim0).symm
  -- Nonzero rank `d > 0`:
  obtain ⟨hfil_zero, hfil_top⟩ :=
    Dcris.hodgeFil_zero_and_top_of_full_stronglyDivisibleO (p := p) hM₀ hM₀_full
  let D := Dcris.toFilteredPhiModule (p := p) ρ hfil_zero hfil_top
  have htN_eq_tH : D.tN = (D.tH : ℤ) :=
    Dcris.tN_eq_tH_of_isCrystalline (p := p) ρ hcris hfil_zero hfil_top hunram
  -- Step 1: Adapted `K₀`-basis `B` of `Dcris ρ`.
  obtain ⟨B⟩ := exists_fieldAdaptedBasis (p := p) (K := BmaxFixed (p := p) Γ) (V := Dcris (p := p) ρ)
    (fun i : ℕ => Dcris.hodgeFil (p := p) ρ (i : ℤ))
    hfil_zero hfil_top
    (fun _ _ hij => Dcris.hodgeFil_antitone (p := p) ρ (Int.ofNat_le.mpr hij))
  have hBrank : B.rank = d := by
    have := Module.finrank_eq_card_basis B.basis
    rw [Fintype.card_fin] at this
    exact this.symm
  let bD : Module.Basis (Fin d) (BmaxFixed (p := p) Γ) (Dcris (p := p) ρ) :=
    B.basis.reindex (finCongr hBrank)
  let w : Fin d → ℕ := fun j => B.weight ((finCongr hBrank).symm j)
  have hw_lt : ∀ j : Fin d, w j < p - 1 := fun j => B.weight_lt ((finCongr hBrank).symm j)
  have hbD_fil : ∀ j : Fin d, bD j ∈ Dcris.hodgeFil (p := p) ρ (w j : ℤ) := fun j => by
    simpa [bD, w, Module.Basis.reindex_apply] using B.mem_fil ((finCongr hBrank).symm j)
  -- Key general-`f` identity: `D.tH = fDeg * ∑ j, w j`.
  have htH_eq : D.tH = fDeg * ∑ j : Fin d, w j := by
    have hsum := B.sum_weight_eq
      (fun _ _ hij => Dcris.hodgeFil_antitone (p := p) ρ (Int.ofNat_le.mpr hij)) hfil_top
    have hsum_reidx : ∑ j : Fin d, w j = ∑ j : Fin B.rank, B.weight j :=
      Fintype.sum_equiv (finCongr hBrank).symm _ _ fun _ => rfl
    rw [hsum_reidx, hsum, Finset.mul_sum, FilteredPhiModule.tH]
    refine Finset.sum_congr rfl fun i _ => ?_
    let _ : AddCommGroup (Dcris (p := p) ρ) := Submodule.addCommGroup (Dcris (p := p) ρ)
    let _ : AddCommGroup (Dcris.hodgeFil (p := p) ρ (i : ℤ)) :=
      Submodule.addCommGroup (Dcris.hodgeFil (p := p) ρ (i : ℤ))
    let Q := (Dcris.hodgeFil (p := p) ρ (i : ℤ)) ⧸
      (Dcris.hodgeFil (p := p) ρ ((i + 1 : ℕ) : ℤ)).submoduleOf (Dcris.hodgeFil (p := p) ρ (i : ℤ))
    have _ : Module.Free ℚ_[p] (BmaxFixed (p := p) Γ) :=
      Module.Free.of_divisionRing ℚ_[p] (BmaxFixed (p := p) Γ)
    have _ : Module.Free (BmaxFixed (p := p) Γ) Q :=
      Module.Free.of_divisionRing (BmaxFixed (p := p) Γ) Q
    have hmul := Module.finrank_mul_finrank ℚ_[p] (BmaxFixed (p := p) Γ) Q
    change i * Module.finrank ℚ_[p] Q = fDeg * (i * Module.finrank (BmaxFixed (p := p) Γ) Q)
    rw [← hmul]
    ring
  -- Step 2: Rational basis `(eT, eB)` and period matrix `P ∈ GL_d(Bmax)`.
  obtain ⟨eT, eB, heB_eq, heB_frob, heB_fil⟩ :=
    Dcris.exists_rational_basis_of_isCrystalline (p := p) ρ hcris hunram
  let eCompBmax := Dcris.compEquiv_of_isCrystalline (p := p) ρ hcris hunram
  let bDB : Module.Basis (Fin d) (Bmax (p := p)) (Bmax (p := p) ⊗[ℤ_[p]] T) :=
    (bD.baseChange (Bmax (p := p))).map eCompBmax
  have hbDB_apply : ∀ j : Fin d, bDB j = (bD j).1 := fun j => by
    simp [bDB, Module.Basis.baseChange_apply, eCompBmax, Dcris.compEquiv_of_isCrystalline]
  let P : Matrix (Fin d) (Fin d) (Bmax (p := p)) := fun i j => eB.repr (bD j).1 i
  let A : Matrix (Fin d) (Fin d) (BmaxFixed (p := p) Γ) :=
    fun k j => bD.repr (Dcris.frob (p := p) ρ (bD j)) k
  have hP_unit : IsUnit P := by
    have hP_eq : P = LinearMap.toMatrix bDB eB LinearMap.id := by
      ext i j; simp [P, LinearMap.toMatrix_apply, hbDB_apply]
    rw [hP_eq]
    exact isUnit_iff_exists_inv.mpr ⟨LinearMap.toMatrix eB bDB LinearMap.id, by
      rw [← LinearMap.toMatrix_comp, LinearMap.comp_id, LinearMap.toMatrix_id]⟩
  let δ : Bmax (p := p) := P.det
  have hδ_unit : IsUnit δ := (Matrix.isUnit_iff_isUnit_det P).mp hP_unit
  have hP_frob : P.map (frobEnd : Bmax (p := p) →+* Bmax (p := p)) = P * A.map Subtype.val := by
    ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply]
    have h1 : tensorAction (R := ℤ_[p]) (Bmax (p := p)) ((Multiplicative.ofAdd 1, 1) : FrobGal (p := p)) 1 (bD j).1 =
        (Dcris.frob (p := p) ρ (bD j)).1 := rfl
    have h2 : (Dcris.frob (p := p) ρ (bD j)).1 = ∑ k : Fin d, (A k j).1 • (bD k).1 := by
      conv_lhs => rw [← bD.sum_repr (Dcris.frob (p := p) ρ (bD j))]
      rw [AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun k _ => rfl
    have h3 : tensorAction (R := ℤ_[p]) (Bmax (p := p)) ((Multiplicative.ofAdd 1, 1) : FrobGal (p := p)) 1 (bD j).1 =
        ∑ l : Fin d, frobEnd (P l j) • eB l := by
      conv_lhs => rw [← eB.sum_repr (bD j).1]
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hact_smul : ∀ (b : Bmax (p := p)) (x : Bmax (p := p) ⊗[ℤ_[p]] T),
          tensorAction (R := ℤ_[p]) (Bmax (p := p)) ((Multiplicative.ofAdd 1, 1) : FrobGal (p := p)) 1 (b • x) =
            frobEnd b • tensorAction (R := ℤ_[p]) (Bmax (p := p)) ((Multiplicative.ofAdd 1, 1) : FrobGal (p := p)) 1 x := by
        intro b x
        induction x using TensorProduct.inductionOn with
        | tmul c s =>
          change (frobEnd (b * c)) ⊗ₜ[ℤ_[p]] s = frobEnd b • (frobEnd c ⊗ₜ[ℤ_[p]] s)
          rw [map_mul, TensorProduct.smul_tmul', smul_eq_mul]
        | add x₁ x₂ hx₁ hx₂ => rw [smul_add, map_add, map_add, smul_add, hx₁, hx₂]
      rw [hact_smul, heB_frob l]
    have h4 : ∑ l : Fin d, frobEnd (P l j) • eB l = ∑ k : Fin d, (A k j).1 • (bD k).1 :=
      h3.symm.trans (h1.trans h2)
    have h5 := congrArg (fun x => eB.repr x i) h4
    have h5L : eB.repr (∑ l : Fin d, frobEnd (P l j) • eB l) i = frobEnd (P i j) := by
      rw [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
      simp [Module.Basis.repr_self, Finsupp.single_apply]
    rw [h5L] at h5
    rw [h5, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  let a : BmaxFixed (p := p) Γ := A.det
  have hδ_frob : frobEnd δ = a.1 * δ := by
    have h1 := congrArg Matrix.det hP_frob
    rw [Matrix.det_mul] at h1
    have hL : (P.map frobEnd).det = frobEnd P.det := by
      change (frobEnd.mapMatrix P).det = _
      exact (RingHom.map_det _ P).symm
    have hR : (A.map Subtype.val).det = A.det.1 := by
      change ((BmaxFixed (p := p) Γ).val.toRingHom.mapMatrix A).det = _
      exact (RingHom.map_det _ A).symm
    rw [hL, hR, mul_comm] at h1
    exact h1
  have ha_ne : a ≠ 0 := by
    intro h0
    have h1 : frobEnd δ = 0 := by rw [hδ_frob, h0, ZeroMemClass.coe_zero, zero_mul]
    rcases hδ_unit.exists_right_inv with ⟨δ_inv, hδ_inv⟩
    have h2 : frobEnd (δ * δ_inv) = 0 := by rw [map_mul, h1, zero_mul]
    rw [hδ_inv, map_one] at h2
    exact one_ne_zero h2
  have hdetQp : LinearMap.det (M := Dcris (p := p) ρ) (Dcris.frobQp (p := p) ρ) =
      (LinearMap.det (BmaxFixed.frob (p := p) Γ).toLinearMap) ^ d * Algebra.norm ℚ_[p] a :=
    det_semilinear_frob_eq (p := p) (Γ := Γ) (V := Dcris (p := p) ρ)
      bD (Dcris.frob (p := p) ρ) (Dcris.frobQp (p := p) ρ) (fun _ => rfl)
  have htN_eq : D.tN = Padic.valuation (Algebra.norm ℚ_[p] a) := by
    have hnorm_ne : Algebra.norm ℚ_[p] a ≠ 0 := by
      intro h0
      have hdet0 : LinearMap.det (M := Dcris (p := p) ρ) (Dcris.frobQp (p := p) ρ) = 0 := by
        rw [hdetQp, h0, mul_zero]
      exact Dcris.det_frobQp_ne_zero_of_isCrystalline ρ hcris hunram hdet0
    have hpow_ne : (LinearMap.det (BmaxFixed.frob (p := p) Γ).toLinearMap) ^ d ≠ 0 :=
      pow_ne_zero d (BmaxFixed.det_frob_ne_zero (p := p) (Γ := Γ))
    rw [FilteredPhiModule.tN, hdetQp, Padic.valuation_mul hpow_ne hnorm_ne,
      Padic.valuation_pow _ _, BmaxFixed.padic_val_det_frob_eq_zero, mul_zero, zero_add]
  -- Step 3: Lift `P i j = Ptilde i j * t^{w j}` with `Ptilde ∈ M_d(BdRPlus)`.
  have hP_lift : ∀ i j : Fin d, ∃ y : BdRPlus (p := p),
      algebraMap (Bmax (p := p)) (BdR (p := p)) (P i j) =
        algebraMap (BdRPlus (p := p)) (BdR (p := p)) y *
          ((tUnit (p := p) ^ (w j : ℤ) : (BdR (p := p))ˣ) : BdR (p := p)) := by
    intro i j
    have hmem : algebraMap (Bmax (p := p)) (BdR (p := p)) (P i j) ∈
        New.Period.hodgeFil (p := p) (w j : ℤ) :=
      (heB_fil (bD j).1 (w j : ℤ)).mp (hbD_fil j) i
    rw [New.Period.mem_hodgeFil] at hmem
    rcases hmem with ⟨y, hy⟩
    exact ⟨y, hy.symm⟩
  obtain ⟨Ptilde, hPtilde⟩ : ∃ Ptilde : Matrix (Fin d) (Fin d) (BdRPlus (p := p)),
      ∀ i j : Fin d,
        algebraMap (Bmax (p := p)) (BdR (p := p)) (P i j) =
          algebraMap (BdRPlus (p := p)) (BdR (p := p)) (Ptilde i j) *
            ((tUnit (p := p) ^ (w j : ℤ) : (BdR (p := p))ˣ) : BdR (p := p)) :=
    ⟨fun i j => (hP_lift i j).choose, fun i j => (hP_lift i j).choose_spec⟩
  have hdet_eq : algebraMap (Bmax (p := p)) (BdR (p := p)) δ =
      algebraMap (BdRPlus (p := p)) (BdR (p := p)) Ptilde.det *
        ((tUnit (p := p) ^ ((∑ j : Fin d, w j : ℕ) : ℤ) : (BdR (p := p))ˣ) : BdR (p := p)) := by
    have hmat : P.map (algebraMap (Bmax (p := p)) (BdR (p := p))) =
        Ptilde.map (algebraMap (BdRPlus (p := p)) (BdR (p := p))) *
          Matrix.diagonal (fun j : Fin d => ((tUnit (p := p) ^ (w j : ℤ) : (BdR (p := p))ˣ) : BdR (p := p))) := by
      funext i j
      simp only [Matrix.map_apply, Matrix.mul_diagonal, hPtilde i j]
    have hdet := congrArg Matrix.det hmat
    rw [Matrix.det_mul, Matrix.det_diagonal] at hdet
    have hL : (P.map (algebraMap (Bmax (p := p)) (BdR (p := p)))).det =
        algebraMap (Bmax (p := p)) (BdR (p := p)) δ :=
      (RingHom.map_det (algebraMap (Bmax (p := p)) (BdR (p := p))) P).symm
    have hR1 : (Ptilde.map (algebraMap (BdRPlus (p := p)) (BdR (p := p)))).det =
        algebraMap (BdRPlus (p := p)) (BdR (p := p)) Ptilde.det :=
      (RingHom.map_det (algebraMap (BdRPlus (p := p)) (BdR (p := p))) Ptilde).symm
    have hR2 : ∏ j : Fin d, ((tUnit (p := p) ^ (w j : ℤ) : (BdR (p := p))ˣ) : BdR (p := p)) =
        ((tUnit (p := p) ^ ((∑ j : Fin d, w j : ℕ) : ℤ) : (BdR (p := p))ˣ) : BdR (p := p)) := by
      simp only [zpow_natCast, Units.val_pow_eq_pow_val, Finset.prod_pow_eq_pow_sum]
    rw [hL, hR1, hR2] at hdet
    exact hdet
  -- Step 4: Deduce `IsUnit Ptilde.det` in `BdRPlus` for arbitrary `f ≥ 1`.
  have hPtilde_det_unit : IsUnit Ptilde.det := by
    by_contra hnot
    have htheta0 : thetaBdR (p := p) Ptilde.det = 0 := by
      by_contra hne
      exact hnot (BdRPlus.isUnit_iff.mpr hne)
    have hxi_dvd : algebraMap (Ainf (p := p)) (BdRPlus (p := p)) (xi (p := p)) ∣ Ptilde.det :=
      thetaBdR_eq_zero_iff.mp htheta0
    have ht_dvd : (tPeriod (p := p) : BdRPlus (p := p)) ∣ Ptilde.det :=
      dvd_trans (BdRPlus.associated_xi_tPeriod (p := p)).symm.dvd hxi_dvd
    rcases ht_dvd with ⟨u, hu⟩
    have hδ_fil : algebraMap (Bmax (p := p)) (BdR (p := p)) δ ∈
        New.Period.hodgeFil (p := p) (((∑ j : Fin d, w j : ℕ) : ℤ) + 1) := by
      rw [New.Period.mem_hodgeFil]
      refine ⟨u, ?_⟩
      rw [hdet_eq, hu, map_mul]
      have ht_val : algebraMap (BdRPlus (p := p)) (BdR (p := p)) (tPeriod (p := p)) =
          (tUnit (p := p) : BdR (p := p)) := rfl
      rw [ht_val]
      have hpow : ((tUnit (p := p) ^ (((∑ j : Fin d, w j : ℕ) : ℤ) + 1) : (BdR (p := p))ˣ) : BdR (p := p)) =
          (tUnit (p := p) : BdR (p := p)) *
            ((tUnit (p := p) ^ ((∑ j : Fin d, w j : ℕ) : ℤ) : (BdR (p := p))ˣ) : BdR (p := p)) := by
        rw [zpow_add_one, Units.val_mul, mul_comm]
      rw [hpow]
      ring
    have hlt : Padic.valuation (Algebra.norm ℚ_[p] a) <
        (Module.finrank ℚ_[p] (BmaxFixed (p := p) Γ) : ℤ) * (((∑ j : Fin d, w j : ℕ) : ℤ) + 1) := by
      rw [← htN_eq, htN_eq_tH, htH_eq, Nat.cast_mul]
      change (fDeg : ℤ) * ((∑ j : Fin d, w j : ℕ) : ℤ) <
        (fDeg : ℤ) * (((∑ j : Fin d, w j : ℕ) : ℤ) + 1)
      have hf_pos : (0 : ℤ) < (fDeg : ℤ) := Int.natCast_pos.mpr hfDeg_pos
      nlinarith
    exact hδ_unit.ne_zero
      (Bmax.eq_zero_of_frobEnd_eq_bmaxFixed_mul_of_mem_hodgeFil ha_ne hlt hδ_frob hδ_fil)
  -- Step 5: Invert `Ptilde` over `BdRPlus`: `Ptilde * Qtilde = 1`.
  have hPtilde_unit : IsUnit Ptilde := (Matrix.isUnit_iff_isUnit_det Ptilde).mpr hPtilde_det_unit
  rcases hPtilde_unit.exists_right_inv with ⟨Qtilde, hPtildeQ⟩
  -- Step 6: Express `(1 : BdR) ⊗ₜ t` in terms of `periodTensorMap Bmax BdR id (bD j).1`.
  let eCancelBdR := AlgebraTensorModule.cancelBaseChange ℤ_[p] ℚ_[p] (BdR (p := p)) (BdR (p := p)) T
  let eBdR : Module.Basis (Fin d) (BdR (p := p)) (BdR (p := p) ⊗[ℤ_[p]] T) :=
    (eT.baseChange (BdR (p := p))).map eCancelBdR
  have hmap_B : ∀ i : Fin d,
      periodTensorMap (Bmax (p := p)) (BdR (p := p)) LinearMap.id (eB i) = eBdR i := by
    intro i
    have hgen : ∀ z : ℚ_[p] ⊗[ℤ_[p]] T,
        periodTensorMap (Bmax (p := p)) (BdR (p := p)) LinearMap.id
          ((AlgebraTensorModule.cancelBaseChange ℤ_[p] ℚ_[p] (Bmax (p := p)) (Bmax (p := p)) T)
            ((1 : Bmax (p := p)) ⊗ₜ[ℚ_[p]] z)) =
        eCancelBdR ((1 : BdR (p := p)) ⊗ₜ[ℚ_[p]] z) := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul q s =>
        have h1 : (AlgebraTensorModule.cancelBaseChange ℤ_[p] ℚ_[p] (Bmax (p := p)) (Bmax (p := p)) T)
            ((1 : Bmax (p := p)) ⊗ₜ[ℚ_[p]] (q ⊗ₜ[ℤ_[p]] s)) =
            (algebraMap ℚ_[p] (Bmax (p := p)) q) ⊗ₜ[ℤ_[p]] s := by
          simp [Algebra.smul_def]
        have h2 : eCancelBdR ((1 : BdR (p := p)) ⊗ₜ[ℚ_[p]] (q ⊗ₜ[ℤ_[p]] s)) =
            (algebraMap ℚ_[p] (BdR (p := p)) q) ⊗ₜ[ℤ_[p]] s := by
          simp [eCancelBdR, Algebra.smul_def]
        rw [h1, h2]
        change (algebraMap (Bmax (p := p)) (BdR (p := p)) (algebraMap ℚ_[p] (Bmax (p := p)) q)) ⊗ₜ[ℤ_[p]] s = _
        rw [← IsScalarTower.algebraMap_apply ℚ_[p] (Bmax (p := p)) (BdR (p := p))]
      | add z₁ z₂ hz₁ hz₂ => rw [tmul_add, tmul_add, map_add, map_add, map_add, hz₁, hz₂]
    rw [heB_eq i]
    simpa [eBdR, Module.Basis.baseChange_apply] using hgen (eT i)
  have hbD_in_eBdR : ∀ j : Fin d,
      periodTensorMap (Bmax (p := p)) (BdR (p := p)) LinearMap.id (bD j).1 =
        ∑ i : Fin d, (algebraMap (BdRPlus (p := p)) (BdR (p := p)) (Ptilde i j) *
          ((tUnit (p := p) ^ (w j : ℤ) : (BdR (p := p))ˣ) : BdR (p := p))) • eBdR i := by
    intro j
    conv_lhs => rw [← eB.sum_repr (bD j).1]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hmap_B i, ← algebraMap_smul (BdR (p := p)), ← hPtilde i j]
  have heBdR_in_bD : ∀ l : Fin d,
      eBdR l = ∑ j : Fin d,
        (((tUnit (p := p) ^ (-(w j : ℤ)) : (BdR (p := p))ˣ) : BdR (p := p)) *
          algebraMap (BdRPlus (p := p)) (BdR (p := p)) (Qtilde j l)) •
        periodTensorMap (Bmax (p := p)) (BdR (p := p)) LinearMap.id (bD j).1 := by
    intro l
    simp_rw [hbD_in_eBdR, Finset.smul_sum]
    rw [Finset.sum_comm]
    have hcoeff : ∀ i : Fin d,
        ∑ j : Fin d,
          (((tUnit (p := p) ^ (-(w j : ℤ)) : (BdR (p := p))ˣ) : BdR (p := p)) *
            algebraMap (BdRPlus (p := p)) (BdR (p := p)) (Qtilde j l)) •
          ((algebraMap (BdRPlus (p := p)) (BdR (p := p)) (Ptilde i j) *
            ((tUnit (p := p) ^ (w j : ℤ) : (BdR (p := p))ˣ) : BdR (p := p))) • eBdR i) =
        (if i = l then (1 : BdR (p := p)) else 0) • eBdR i := by
      intro i
      simp_rw [smul_smul]
      rw [← Finset.sum_smul]
      congr 1
      have hterm : ∀ j : Fin d,
          (((tUnit (p := p) ^ (-(w j : ℤ)) : (BdR (p := p))ˣ) : BdR (p := p)) *
            algebraMap (BdRPlus (p := p)) (BdR (p := p)) (Qtilde j l)) *
          (algebraMap (BdRPlus (p := p)) (BdR (p := p)) (Ptilde i j) *
            ((tUnit (p := p) ^ (w j : ℤ) : (BdR (p := p))ˣ) : BdR (p := p))) =
          algebraMap (BdRPlus (p := p)) (BdR (p := p)) (Ptilde i j * Qtilde j l) := by
        intro j
        have ht1 : ((tUnit (p := p) ^ (-(w j : ℤ)) : (BdR (p := p))ˣ) : BdR (p := p)) *
            ((tUnit (p := p) ^ (w j : ℤ) : (BdR (p := p))ˣ) : BdR (p := p)) = 1 := by
          rw [← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
        rw [map_mul]
        calc (((tUnit (p := p) ^ (-(w j : ℤ)) : (BdR (p := p))ˣ) : BdR (p := p)) *
              algebraMap (BdRPlus (p := p)) (BdR (p := p)) (Qtilde j l)) *
            (algebraMap (BdRPlus (p := p)) (BdR (p := p)) (Ptilde i j) *
              ((tUnit (p := p) ^ (w j : ℤ) : (BdR (p := p))ˣ) : BdR (p := p)))
            = (((tUnit (p := p) ^ (-(w j : ℤ)) : (BdR (p := p))ˣ) : BdR (p := p)) *
                ((tUnit (p := p) ^ (w j : ℤ) : (BdR (p := p))ˣ) : BdR (p := p))) *
              (algebraMap (BdRPlus (p := p)) (BdR (p := p)) (Ptilde i j) *
                algebraMap (BdRPlus (p := p)) (BdR (p := p)) (Qtilde j l)) := by ring
          _ = algebraMap (BdRPlus (p := p)) (BdR (p := p)) (Ptilde i j) *
                algebraMap (BdRPlus (p := p)) (BdR (p := p)) (Qtilde j l) := by rw [ht1, one_mul]
      simp_rw [hterm, ← map_sum]
      have hPQ_il : ∑ j : Fin d, Ptilde i j * Qtilde j l = if i = l then 1 else 0 := by
        have := congrArg (fun M : Matrix (Fin d) (Fin d) (BdRPlus (p := p)) => M i l) hPtildeQ
        simpa [Matrix.mul_apply, Matrix.one_apply] using this
      rw [hPQ_il]
      split_ifs <;> simp
    simp_rw [hcoeff]
    simp
  let qCoeff : Fin d → BdRPlus (p := p) :=
    fun l => algebraMap ℚ_[p] (BdRPlus (p := p)) (eT.repr ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] t) l)
  have h1t_eBdR : (1 : BdR (p := p)) ⊗ₜ[ℤ_[p]] t =
      ∑ l : Fin d, (algebraMap (BdRPlus (p := p)) (BdR (p := p)) (qCoeff l)) • eBdR l := by
    have h1 : (1 : BdR (p := p)) ⊗ₜ[ℤ_[p]] t =
        eCancelBdR ((1 : BdR (p := p)) ⊗ₜ[ℚ_[p]] ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] t)) := by
      simp [eCancelBdR]
    rw [h1, ← eT.sum_repr ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] t), tmul_sum, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [TensorProduct.tmul_smul, ← algebraMap_smul (BdR (p := p)), map_smul,
      show eBdR l = eCancelBdR ((1 : BdR (p := p)) ⊗ₜ[ℚ_[p]] eT l) by
        simp [eBdR, Module.Basis.baseChange_apply],
      IsScalarTower.algebraMap_apply ℚ_[p] (BdRPlus (p := p)) (BdR (p := p))]
  -- Scale each `bD j` into `M₀` using `hM₀_full`.
  choose kj hkj using fun j : Fin d => hM₀_full (bD j)
  have hm_fil : ∀ j : Fin d,
      (⟨((p : ℚ_[p]) ^ kj j) • bD j, hkj j⟩ : (hM₀.toFLModuleO).Carrier) ∈
        (hM₀.toFLModuleO).fil (w j) := by
    intro j
    show ((p : ℚ_[p]) ^ kj j) • bD j ∈ Dcris.hodgeFil (p := p) ρ (w j : ℤ)
    have h1 := (Dcris.hodgeFil (p := p) ρ (w j : ℤ)).smul_mem
      (algebraMap ℚ_[p] (BmaxFixed (p := p) Γ) ((p : ℚ_[p]) ^ kj j)) (hbD_fil j)
    rwa [algebraMap_smul] at h1
  let mVec : ∀ j : Fin d, (hM₀.toFLModuleO).fil (w j) :=
    fun j => ⟨⟨((p : ℚ_[p]) ^ kj j) • bD j, hkj j⟩, hm_fil j⟩
  have hp_unit_plus : IsUnit (p : BdRPlus (p := p)) := by
    simpa using (BPlus.isUnit_p (p := p)).map (algebraMap (BPlus (p := p)) (BdRPlus (p := p)))
  rcases hp_unit_plus.exists_left_inv with ⟨pinv, hpinv⟩
  let bCoeff : Fin d → BdRPlus (p := p) :=
    fun j => pinv ^ kj j * ∑ l : Fin d, Qtilde j l * qCoeff l
  refine ⟨d, w, fun j => Nat.le_of_lt (hw_lt j), bCoeff, mVec, ?_⟩
  -- Step 7: Show `eCompBdR : BdR ⊗[𝒪_{K₀}] M₀ →ₗ[BdR] BdR ⊗[ℤ_[p]] T` is injective and maps both sides to `1 ⊗ₜ t`.
  let incM : (hM₀.toFLModuleO).Carrier →ₗ[BmaxFixedInt (p := p) Γ] (BdR (p := p) ⊗[ℤ_[p]] T) :=
    { toFun := fun m => periodTensorMap (Bmax (p := p)) (BdR (p := p)) LinearMap.id m.1.1
      map_add' := fun m₁ m₂ => map_add _ m₁.1.1 m₂.1.1
      map_smul' := fun r m => by
        change periodTensorMap (Bmax (p := p)) (BdR (p := p)) LinearMap.id (r.1.1 • m.1.1) =
          (algebraMap (Bmax (p := p)) (BdR (p := p)) r.1.1) •
            periodTensorMap (Bmax (p := p)) (BdR (p := p)) LinearMap.id m.1.1
        rw [map_smul, algebraMap_smul] }
  let eCompBdR : (BdR (p := p) ⊗[BmaxFixedInt (p := p) Γ] (hM₀.toFLModuleO).Carrier) →ₗ[BdR (p := p)]
      (BdR (p := p) ⊗[ℤ_[p]] T) :=
    AlgebraTensorModule.lift
      { toFun := fun c => c • incM
        map_add' := fun c₁ c₂ => by ext m; exact add_smul c₁ c₂ (incM m)
        map_smul' := fun r c => by
          ext m
          change (r * c) • incM m = r • (c • incM m)
          exact mul_smul r c (incM m) }
  have heCompBdR_tmul : ∀ (c : BdR (p := p)) (m : (hM₀.toFLModuleO).Carrier),
      eCompBdR (c ⊗ₜ[BmaxFixedInt (p := p) Γ] m) =
        c • periodTensorMap (Bmax (p := p)) (BdR (p := p)) LinearMap.id m.1.1 :=
    fun _ _ => rfl
  have heCompBdR_inj : Function.Injective eCompBdR := by
    let eComp := hM₀.bcrisCompEquiv_of_isCrystalline bT hcris hunram hM₀_fg hM₀_full
    let toBdR_M : (Bcris (p := p) ⊗[BmaxFixedInt (p := p) Γ] (hM₀.toFLModuleO).Carrier) →ₗ[BmaxFixedInt (p := p) Γ]
        (BdR (p := p) ⊗[BmaxFixedInt (p := p) Γ] (hM₀.toFLModuleO).Carrier) :=
      TensorProduct.map (Bcris.toBdRAlgHomO (p := p) Γ).toLinearMap LinearMap.id
    let toBdR_T : (Bcris (p := p) ⊗[ℤ_[p]] T) →ₗ[ℤ_[p]] (BdR (p := p) ⊗[ℤ_[p]] T) :=
      TensorProduct.map
        ((IsScalarTower.toAlgHom ℤ_[p] (Bmax (p := p)) (BdR (p := p))).comp
          (Bcris.toBmax (p := p))).toLinearMap
        LinearMap.id
    let invM : T →ₗ[ℤ_[p]] (BdR (p := p) ⊗[BmaxFixedInt (p := p) Γ] (hM₀.toFLModuleO).Carrier) :=
      (toBdR_M.restrictScalars ℤ_[p]).comp ((eComp.symm.toLinearMap.restrictScalars ℤ_[p]).comp
        (TensorProduct.mk ℤ_[p] (Bcris (p := p)) T (1 : Bcris (p := p))))
    let invBdR : (BdR (p := p) ⊗[ℤ_[p]] T) →ₗ[BdR (p := p)]
        (BdR (p := p) ⊗[BmaxFixedInt (p := p) Γ] (hM₀.toFLModuleO).Carrier) :=
      AlgebraTensorModule.lift
        { toFun := fun c => c • invM
          map_add' := fun c₁ c₂ => by ext s; exact add_smul c₁ c₂ (invM s)
          map_smul' := fun r c => by
            ext s
            change (r * c) • invM s = r • (c • invM s)
            exact mul_smul r c (invM s) }
    have hinv_toBdR_T : ∀ w : Bcris (p := p) ⊗[ℤ_[p]] T,
        invBdR (toBdR_T w) = toBdR_M (eComp.symm w) := by
      intro w
      induction w using TensorProduct.inductionOn with
      | tmul c s =>
        have h1 : toBdR_T (c ⊗ₜ[ℤ_[p]] s) =
            (algebraMap (Bmax (p := p)) (BdR (p := p)) (Bcris.toBmax (p := p) c)) ⊗ₜ[ℤ_[p]] s := rfl
        rw [h1]
        change (algebraMap (Bmax (p := p)) (BdR (p := p)) (Bcris.toBmax (p := p) c)) •
            toBdR_M (eComp.symm ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] s)) =
          toBdR_M (eComp.symm (c ⊗ₜ[ℤ_[p]] s))
        rw [show c ⊗ₜ[ℤ_[p]] s = c • ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] s) by
            rw [smul_tmul', smul_eq_mul, mul_one],
          map_smul]
        generalize eComp.symm ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] s) = u
        induction u using TensorProduct.inductionOn with
        | tmul c' m =>
          simp only [smul_tmul', smul_eq_mul, toBdR_M, TensorProduct.map_tmul,
            AlgHom.toLinearMap_apply, LinearMap.id_coe, id_eq]
          change (algebraMap (Bmax (p := p)) (BdR (p := p)) (Bcris.toBmax (p := p) c) *
              algebraMap (Bmax (p := p)) (BdR (p := p)) (Bcris.toBmax (p := p) c')) ⊗ₜ[_] m =
            (algebraMap (Bmax (p := p)) (BdR (p := p)) (Bcris.toBmax (p := p) (c * c'))) ⊗ₜ[_] m
          rw [map_mul, map_mul]
        | add u₁ u₂ hu₁ hu₂ => simp only [smul_add, map_add, hu₁, hu₂]
      | add w₁ w₂ hw₁ hw₂ => simp only [map_add, hw₁, hw₂]
    have hleft : ∀ z : BdR (p := p) ⊗[BmaxFixedInt (p := p) Γ] (hM₀.toFLModuleO).Carrier,
        invBdR (eCompBdR z) = z := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul c m =>
        rw [heCompBdR_tmul, map_smul]
        have hto : periodTensorMap (Bmax (p := p)) (BdR (p := p)) LinearMap.id m.1.1 =
            toBdR_T (eComp ((1 : Bcris (p := p)) ⊗ₜ[BmaxFixedInt (p := p) Γ] m)) := by
          rw [← hM₀.bcrisCompEquiv_toBmax bT hcris hunram hM₀_fg hM₀_full m]
          generalize eComp ((1 : Bcris (p := p)) ⊗ₜ[BmaxFixedInt (p := p) Γ] m) = w
          induction w using TensorProduct.inductionOn with
          | tmul c' s => rfl
          | add w₁ w₂ hw₁ hw₂ => simp only [map_add, hw₁, hw₂]
        rw [hto, hinv_toBdR_T, LinearEquiv.symm_apply_apply]
        simp only [toBdR_M, TensorProduct.map_tmul, AlgHom.toLinearMap_apply, map_one,
          LinearMap.id_coe, id_eq, smul_tmul', smul_eq_mul, mul_one]
      | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]
    exact Function.LeftInverse.injective hleft
  apply heCompBdR_inj
  have hLHS : eCompBdR (TensorProduct.map
        (Bcris.toBdRAlgHomO (p := p) Γ).toLinearMap
        (LinearMap.id : (hM₀.toFLModuleO).Carrier →ₗ[BmaxFixedInt (p := p) Γ]
          (hM₀.toFLModuleO).Carrier)
        ((hM₀.bcrisCompEquiv_of_isCrystalline bT hcris hunram hM₀_fg hM₀_full).symm
          ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] t))) =
      (1 : BdR (p := p)) ⊗ₜ[ℤ_[p]] t := by
    have hcomm : ∀ z : Bcris (p := p) ⊗[BmaxFixedInt (p := p) Γ] (hM₀.toFLModuleO).Carrier,
        eCompBdR (TensorProduct.map (Bcris.toBdRAlgHomO (p := p) Γ).toLinearMap LinearMap.id z) =
          TensorProduct.map
            ((IsScalarTower.toAlgHom ℤ_[p] (Bmax (p := p)) (BdR (p := p))).comp
              (Bcris.toBmax (p := p))).toLinearMap
            LinearMap.id (hM₀.bcrisCompEquiv_of_isCrystalline bT hcris hunram hM₀_fg hM₀_full z) := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul c m =>
        rw [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, LinearMap.id_coe, id_eq, heCompBdR_tmul,
          ← hM₀.bcrisCompEquiv_toBmax bT hcris hunram hM₀_fg hM₀_full m,
          show c ⊗ₜ[BmaxFixedInt (p := p) Γ] m = c • ((1 : Bcris (p := p)) ⊗ₜ[BmaxFixedInt (p := p) Γ] m) by
            rw [smul_tmul', smul_eq_mul, mul_one],
          map_smul]
        generalize hM₀.bcrisCompEquiv_of_isCrystalline bT hcris hunram hM₀_fg hM₀_full
            ((1 : Bcris (p := p)) ⊗ₜ[BmaxFixedInt (p := p) Γ] m) = w
        induction w using TensorProduct.inductionOn with
        | tmul c' s =>
          simp only [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
            IsScalarTower.coe_toAlgHom', LinearMap.id_coe, id_eq, periodTensorMap,
            AlgebraTensorModule.map_tmul, Algebra.linearMap_apply, smul_tmul', smul_eq_mul, map_mul]
          rfl
        | add w₁ w₂ hw₁ hw₂ => simp only [smul_add, map_add, hw₁, hw₂]
      | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]
    rw [hcomm, LinearEquiv.apply_symm_apply]
    simp
  rw [hLHS, map_sum, h1t_eBdR]
  simp_rw [heBdR_in_bD, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [heCompBdR_tmul]
  have hm_val : (mVec j).1.1.1 = (algebraMap ℚ_[p] (Bmax (p := p)) ((p : ℚ_[p]) ^ kj j)) • (bD j).1 := by
    change (((p : ℚ_[p]) ^ kj j) • bD j).1 = _
    rw [algebraMap_smul]; rfl
  rw [hm_val, map_smul,
    ← algebraMap_smul (BdR (p := p)) (algebraMap ℚ_[p] (Bmax (p := p)) ((p : ℚ_[p]) ^ kj j)),
    smul_smul]
  have hpinv_pow : algebraMap (BdRPlus (p := p)) (BdR (p := p)) (pinv ^ kj j) *
      algebraMap (Bmax (p := p)) (BdR (p := p)) (algebraMap ℚ_[p] (Bmax (p := p)) ((p : ℚ_[p]) ^ kj j)) = 1 := by
    have h1 : algebraMap (BdRPlus (p := p)) (BdR (p := p)) pinv * (p : BdR (p := p)) = 1 := by
      have := congrArg (algebraMap (BdRPlus (p := p)) (BdR (p := p))) hpinv
      simpa [map_mul, map_natCast] using this
    rw [map_pow, ← IsScalarTower.algebraMap_apply ℚ_[p] (Bmax (p := p)) (BdR (p := p)),
      map_pow, map_natCast, ← mul_pow, h1, one_pow]
  have hRHS_coeff :
      (((tUnit (p := p) ^ (-(w j : ℤ)) : (BdR (p := p))ˣ) : BdR (p := p)) *
        algebraMap (BdRPlus (p := p)) (BdR (p := p)) (bCoeff j)) *
      algebraMap (Bmax (p := p)) (BdR (p := p)) (algebraMap ℚ_[p] (Bmax (p := p)) ((p : ℚ_[p]) ^ kj j)) =
      ∑ l : Fin d, algebraMap (BdRPlus (p := p)) (BdR (p := p)) (qCoeff l) *
        (((tUnit (p := p) ^ (-(w j : ℤ)) : (BdR (p := p))ˣ) : BdR (p := p)) *
          algebraMap (BdRPlus (p := p)) (BdR (p := p)) (Qtilde j l)) := by
    dsimp only [bCoeff]
    rw [map_mul, map_sum]
    calc (((tUnit (p := p) ^ (-(w j : ℤ)) : (BdR (p := p))ˣ) : BdR (p := p)) *
          (algebraMap (BdRPlus (p := p)) (BdR (p := p)) (pinv ^ kj j) *
            ∑ l : Fin d, algebraMap (BdRPlus (p := p)) (BdR (p := p)) (Qtilde j l * qCoeff l))) *
        algebraMap (Bmax (p := p)) (BdR (p := p)) (algebraMap ℚ_[p] (Bmax (p := p)) ((p : ℚ_[p]) ^ kj j))
        = (algebraMap (BdRPlus (p := p)) (BdR (p := p)) (pinv ^ kj j) *
            algebraMap (Bmax (p := p)) (BdR (p := p)) (algebraMap ℚ_[p] (Bmax (p := p)) ((p : ℚ_[p]) ^ kj j))) *
          (((tUnit (p := p) ^ (-(w j : ℤ)) : (BdR (p := p))ˣ) : BdR (p := p)) *
            ∑ l : Fin d, algebraMap (BdRPlus (p := p)) (BdR (p := p)) (Qtilde j l * qCoeff l)) := by ring
      _ = ((tUnit (p := p) ^ (-(w j : ℤ)) : (BdR (p := p))ˣ) : BdR (p := p)) *
            ∑ l : Fin d, algebraMap (BdRPlus (p := p)) (BdR (p := p)) (Qtilde j l * qCoeff l) := by
          rw [hpinv_pow, one_mul]
      _ = ∑ l : Fin d, algebraMap (BdRPlus (p := p)) (BdR (p := p)) (qCoeff l) *
            (((tUnit (p := p) ^ (-(w j : ℤ)) : (BdR (p := p))ˣ) : BdR (p := p)) *
              algebraMap (BdRPlus (p := p)) (BdR (p := p)) (Qtilde j l)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [map_mul]; ring
  rw [hRHS_coeff, Finset.sum_smul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [smul_smul]

/-- **Unramified `hfil0` (`B_dR⁺`-Integrality) from Filtered `eComp.symm`**:
For any `f : TcrisHom hM₀.toFLModuleO (AcrisPeriodTargetUnram Γ)` and `t : T`,
if `eComp.symm (1 ⊗ₜ t)` lies in `Fil^0(B_dR ⊗_{𝒪_{K₀}} M₀)`, then `compToBcrisDualO eComp f t`
lies in `B_dR⁺` inside `B_dR`. -/
theorem IsStronglyDivisibleO.compToBcrisDualO_mem_BdRPlus_of_filtered
    {ρ : Representation ℤ_[p] Γ T}
    {M₀ : Submodule (BmaxFixedInt (p := p) Γ) (Dcris (p := p) ρ)}
    (hM₀ : IsStronglyDivisibleO (p := p) ρ M₀)
    (eComp : (Bcris (p := p) ⊗[BmaxFixedInt (p := p) Γ] (hM₀.toFLModuleO).Carrier) ≃ₗ[Bcris (p := p)]
      (Bcris (p := p) ⊗[ℤ_[p]] T))
    (f : TcrisHom hM₀.toFLModuleO (AcrisPeriodTargetUnram (p := p) Γ))
    (t : T)
    (hfilt : ∃ (k : ℕ) (idx : Fin k → ℕ) (_ : ∀ j, idx j ≤ p - 1)
      (b : Fin k → BdRPlus (p := p)) (m : ∀ j, (hM₀.toFLModuleO).fil (idx j)),
      TensorProduct.map
          (Bcris.toBdRAlgHomO (p := p) Γ).toLinearMap
          (LinearMap.id : (hM₀.toFLModuleO).Carrier →ₗ[BmaxFixedInt (p := p) Γ]
            (hM₀.toFLModuleO).Carrier)
          (eComp.symm ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] t)) =
        ∑ j : Fin k,
          ((((tUnit (p := p) ^ (-(idx j : ℤ)) : (BdR (p := p))ˣ) : BdR (p := p)) *
            algebraMap (BdRPlus (p := p)) (BdR (p := p)) (b j)) ⊗ₜ[BmaxFixedInt (p := p) Γ]
              (m j).1)) :
    ∃ x : BdRPlus (p := p),
      algebraMap (BdRPlus (p := p)) (BdR (p := p)) x =
        algebraMap (Bmax (p := p)) (BdR (p := p))
          (Bcris.toBmax (p := p) (hM₀.compToBcrisDualO eComp f t)) := by
  rcases hfilt with ⟨k, idx, hidx, b, m, hsum⟩
  have hdvd_t : ∀ j : Fin k, ∃ q : BdRPlus (p := p),
      Acris.toBdRPlus (p := p) (f.toLinearMap (m j).1) =
        (tPeriod (p := p) : BdRPlus (p := p)) ^ (idx j) * q := by
    intro j
    have hpd : f.toLinearMap (m j).1 ∈ Acris.pdFil (p := p) (idx j) :=
      f.map_fil (idx j) (hidx j) ⟨(m j).1, (m j).2, rfl⟩
    have hidx_j := hidx j
    rw [Acris.pdFil_eq_fil (by omega : idx j ≤ p)] at hpd
    have hxi : (algebraMap (Ainf (p := p)) (BdRPlus (p := p)) (xi (p := p))) ^ (idx j) ∣
        Acris.toBdRPlus (p := p) (f.toLinearMap (m j).1) :=
      Ideal.mem_span_singleton.mp hpd
    have ht_dvd_xi : (tPeriod (p := p) : BdRPlus (p := p)) ∣
        algebraMap (Ainf (p := p)) (BdRPlus (p := p)) (xi (p := p)) :=
      (BdRPlus.associated_xi_tPeriod (p := p)).symm.dvd
    exact dvd_trans (pow_dvd_pow_of_dvd ht_dvd_xi (idx j)) hxi
  choose q hq using hdvd_t
  refine ⟨∑ j : Fin k, b j * q j, ?_⟩
  let fBdR : (hM₀.toFLModuleO).Carrier →ₗ[BmaxFixedInt (p := p) Γ] BdR (p := p) :=
    { toFun := fun x =>
        algebraMap (BdRPlus (p := p)) (BdR (p := p)) (Acris.toBdRPlus (p := p) (asAcrisU (f.toLinearMap x)))
      map_add' := fun x₁ x₂ => by
        rw [map_add]
        exact (map_add ((algebraMap (BdRPlus (p := p)) (BdR (p := p))).comp
          (Acris.toBdRPlus (p := p)).toRingHom) (asAcrisU (f.toLinearMap x₁)) (asAcrisU (f.toLinearMap x₂)))
      map_smul' := fun a x => by
        rw [map_smul]
        change algebraMap (BdRPlus (p := p)) (BdR (p := p))
            (Acris.toBdRPlus (p := p) (BmaxFixedInt.toAcris (p := p) Γ a * asAcrisU (f.toLinearMap x))) =
          algebraMap (Bmax (p := p)) (BdR (p := p)) a.1.1 *
            algebraMap (BdRPlus (p := p)) (BdR (p := p)) (Acris.toBdRPlus (p := p) (asAcrisU (f.toLinearMap x)))
        rw [map_mul, map_mul]
        congr 1
        change algebraMap (BdRPlus (p := p)) (BdR (p := p))
            (algebraMap (BPlus (p := p)) (BdRPlus (p := p))
              (algebraMap (Amax (p := p)) (BPlus (p := p))
                (Acris.toAmax (Acris.ofAinf (BmaxFixedInt.toAinf (p := p) Γ a))))) = _
        rw [Acris.toAmax_ofAinf', ← IsScalarTower.algebraMap_apply (Ainf (p := p)) (Amax (p := p)) (BPlus (p := p)),
          ← IsScalarTower.algebraMap_apply (Ainf (p := p)) (BPlus (p := p)) (BdRPlus (p := p)),
          ← IsScalarTower.algebraMap_apply (Ainf (p := p)) (BdRPlus (p := p)) (BdR (p := p)),
          IsScalarTower.algebraMap_apply (Ainf (p := p)) (Bmax (p := p)) (BdR (p := p)),
          BmaxFixedInt.algebraMap_toAinf] }
  let liftBdR : (BdR (p := p) ⊗[BmaxFixedInt (p := p) Γ] (hM₀.toFLModuleO).Carrier) →ₗ[BdR (p := p)]
      BdR (p := p) :=
    AlgebraTensorModule.lift
      { toFun := fun c => c • fBdR
        map_add' := fun c₁ c₂ => by ext m; exact add_smul c₁ c₂ (fBdR m)
        map_smul' := fun r c => by
          ext m
          change (r * c) • fBdR m = r • (c • fBdR m)
          exact mul_smul r c (fBdR m) }
  have hcomm : ∀ z : Bcris (p := p) ⊗[BmaxFixedInt (p := p) Γ] (hM₀.toFLModuleO).Carrier,
      liftBdR (TensorProduct.map (Bcris.toBdRAlgHomO (p := p) Γ).toLinearMap LinearMap.id z) =
        algebraMap (Bmax (p := p)) (BdR (p := p)) (Bcris.toBmax (p := p) (hM₀.liftToBcrisO f z)) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul c x =>
      simp only [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, LinearMap.id_coe, id_eq,
        liftBdR, IsStronglyDivisibleO.liftToBcrisO, AlgebraTensorModule.lift_tmul,
        LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul]
      change algebraMap (Bmax (p := p)) (BdR (p := p)) (Bcris.toBmax (p := p) c) * fBdR x =
        algebraMap (Bmax (p := p)) (BdR (p := p)) (Bcris.toBmax (p := p)
          (c * algebraMap (Acris (p := p)) (Bcris (p := p)) (asAcrisU (f.toLinearMap x))))
      rw [map_mul, map_mul]
      congr 1
      rw [Bcris.toBmax_algebraMap]
      change algebraMap (BdRPlus (p := p)) (BdR (p := p))
          (algebraMap (BPlus (p := p)) (BdRPlus (p := p))
            (algebraMap (Amax (p := p)) (BPlus (p := p)) (Acris.toAmax (asAcrisU (f.toLinearMap x))))) =
        algebraMap (Bmax (p := p)) (BdR (p := p))
          (algebraMap (BPlus (p := p)) (Bmax (p := p))
            (algebraMap (Amax (p := p)) (BPlus (p := p)) (Acris.toAmax (asAcrisU (f.toLinearMap x)))))
      rw [← IsScalarTower.algebraMap_apply (BPlus (p := p)) (BdRPlus (p := p)) (BdR (p := p)),
        ← IsScalarTower.algebraMap_apply (BPlus (p := p)) (Bmax (p := p)) (BdR (p := p))]
    | add z₁ z₂ hz₁ hz₂ =>
      simp only [map_add, hz₁, hz₂]
  have hEq := (hcomm (eComp.symm ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] t))).symm
  rw [hsum, map_sum] at hEq
  rw [show algebraMap (Bmax (p := p)) (BdR (p := p))
        (Bcris.toBmax (p := p) (hM₀.compToBcrisDualO eComp f t)) =
      ∑ j : Fin k, liftBdR
        ((((tUnit (p := p) ^ (-(idx j : ℤ)) : (BdR (p := p))ˣ) : BdR (p := p)) *
          algebraMap (BdRPlus (p := p)) (BdR (p := p)) (b j)) ⊗ₜ[BmaxFixedInt (p := p) Γ]
            (m j).1) from hEq]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [liftBdR, AlgebraTensorModule.lift_tmul, LinearMap.smul_apply, smul_eq_mul, fBdR,
    LinearMap.coe_mk, AddHom.coe_mk]
  rw [hq j, map_mul, map_mul, map_pow]
  have ht_val : algebraMap (BdRPlus (p := p)) (BdR (p := p)) (tPeriod (p := p)) =
      (tUnit (p := p) : BdR (p := p)) := rfl
  rw [ht_val]
  have hcancel : ((tUnit (p := p) ^ (-(idx j : ℤ)) : (BdR (p := p))ˣ) : BdR (p := p)) *
      (tUnit (p := p) : BdR (p := p)) ^ (idx j) = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← Units.val_mul, ← zpow_add,
      neg_add_cancel, zpow_zero, Units.val_one]
  calc algebraMap (BdRPlus (p := p)) (BdR (p := p)) (b j) *
        algebraMap (BdRPlus (p := p)) (BdR (p := p)) (q j)
      = 1 * (algebraMap (BdRPlus (p := p)) (BdR (p := p)) (b j) *
          algebraMap (BdRPlus (p := p)) (BdR (p := p)) (q j)) := (one_mul _).symm
    _ = (((tUnit (p := p) ^ (-(idx j : ℤ)) : (BdR (p := p))ˣ) : BdR (p := p)) *
          (tUnit (p := p) : BdR (p := p)) ^ (idx j)) *
        (algebraMap (BdRPlus (p := p)) (BdR (p := p)) (b j) *
          algebraMap (BdRPlus (p := p)) (BdR (p := p)) (q j)) := by rw [hcancel]
    _ = (((tUnit (p := p) ^ (-(idx j : ℤ)) : (BdR (p := p))ˣ) : BdR (p := p)) *
          algebraMap (BdRPlus (p := p)) (BdR (p := p)) (b j)) *
        ((tUnit (p := p) : BdR (p := p)) ^ (idx j) *
          algebraMap (BdRPlus (p := p)) (BdR (p := p)) (q j)) := by ring

/-- **Unramified `hfil0` (`B_dR⁺`-Integrality) for Arbitrary `f ≥ 1`**. -/
theorem IsStronglyDivisibleO.bcrisCompEquiv_compToBcrisDualO_mem_BdRPlus
    {ι : Type*} [Fintype ι] [DecidableEq ι] (bT : Module.Basis ι ℤ_[p] T)
    {ρ : Representation ℤ_[p] Γ T} (hcris : IsCrystalline (p := p) ρ)
    (hunram : IsUnramifiedBase (p := p) Γ)
    {M₀ : Submodule (BmaxFixedInt (p := p) Γ) (Dcris (p := p) ρ)}
    (hM₀ : IsStronglyDivisibleO (p := p) ρ M₀)
    (hM₀_fg : M₀.FG)
    (hM₀_full : ∀ x : Dcris (p := p) ρ, ∃ k : ℕ, ((p : ℚ_[p]) ^ k) • x ∈ M₀)
    (f : TcrisHom hM₀.toFLModuleO (AcrisPeriodTargetUnram (p := p) Γ))
    (t : T) :
    ∃ x : BdRPlus (p := p),
      algebraMap (BdRPlus (p := p)) (BdR (p := p)) x =
        algebraMap (Bmax (p := p)) (BdR (p := p))
          (Bcris.toBmax (p := p)
            (hM₀.compToBcrisDualO
              (hM₀.bcrisCompEquiv_of_isCrystalline bT hcris hunram hM₀_fg hM₀_full) f t)) :=
  hM₀.compToBcrisDualO_mem_BdRPlus_of_filtered
    (hM₀.bcrisCompEquiv_of_isCrystalline bT hcris hunram hM₀_fg hM₀_full) f t
    (hM₀.bcrisCompEquiv_symm_filtered bT hcris hunram hM₀_fg hM₀_full t)

end UnramifiedBcrisComparison

/-! ============================================================================================
## Section 5: Lattices and Comparison for `f ≥ 1`; an `f = 2` Rank-2 Example
============================================================================================ -/

section UnramifiedPackage

variable {p : ℕ} [hp : ThePrime p] {Γ : Type*} [Group Γ] [OverGp Γ p]

/-- **Unramified (`f ≥ 1`) Strongly Divisible `𝒪_{K₀}`-Lattice and
`B_cris`-Comparison**:
Given only `IsCrystalline (dualRep ρ)` (with Hodge–Tate weights in `[0, p - 2]`) and
`hunram : IsUnramifiedBase Γ` (arbitrary finite residue degree `f ≥ 1`, no `hsurj` restriction,
no Kummer-chart imports), produces:
- a full finitely generated, finite free (of rank `Fintype.card ι`) strongly divisible
  `𝒪_{K₀}`-lattice `M₀ ⊂ D_cris(dualRep ρ)` with saturated filtration,
- the `B_cris`-comparison isomorphism
  `eComp : (Bcris ⊗[𝒪_{K₀}] M₀) ≃ₗ[Bcris] (Bcris ⊗[ℤ_[p]] Module.Dual ℤ_[p] L)`, and
- all four compatibilities (`heComp_gal`, `heComp_frob`, `heComp_toBmax`, `hfil0`). -/
theorem exists_stronglyDivisible_and_bcrisComp_of_isCrystalline_unram
    {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ_[p] L)
    {ρ : Representation ℤ_[p] Γ L}
    (hcris : IsCrystalline (p := p) (dualRep ρ))
    (hfil_zero : Dcris.hodgeFil (p := p) (dualRep ρ) 0 = ⊤)
    (hfil_top : Dcris.hodgeFil (p := p) (dualRep ρ) ((p - 1 : ℕ) : ℤ) = ⊥)
    (hunram : IsUnramifiedBase (p := p) Γ) :
    ∃ (M₀ : Submodule (BmaxFixedInt (p := p) Γ) (Dcris (p := p) (dualRep ρ)))
      (hM₀ : IsStronglyDivisibleO (p := p) (dualRep ρ) M₀)
      (eComp : (Bcris (p := p) ⊗[BmaxFixedInt (p := p) Γ] (hM₀.toFLModuleO).Carrier) ≃ₗ[Bcris (p := p)]
        (Bcris (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] L)),
      Module.Finite (BmaxFixedInt (p := p) Γ) (hM₀.toFLModuleO).Carrier ∧
      Module.Free (BmaxFixedInt (p := p) Γ) (hM₀.toFLModuleO).Carrier ∧
      Module.finrank (BmaxFixedInt (p := p) Γ) (hM₀.toFLModuleO).Carrier = Fintype.card ι ∧
      (hM₀.toFLModuleO).toFilteredModule.IsSaturated ∧
      (∀ (g : Γ) (m : M₀),
        TensorProduct.map (Bcris.galActHom (p := p) (toGp g)).toLinearMap (dualRep ρ g)
            (eComp ((1 : Bcris (p := p)) ⊗ₜ[BmaxFixedInt (p := p) Γ] m)) =
          eComp ((1 : Bcris (p := p)) ⊗ₜ[BmaxFixedInt (p := p) Γ] m)) ∧
      (∀ m : M₀,
        eComp ((1 : Bcris (p := p)) ⊗ₜ[BmaxFixedInt (p := p) Γ]
            ((hM₀.toFLModuleO).divFrob 0 ⟨m, hM₀.fil_zero m.1 m.2⟩)) =
          TensorProduct.map (Bcris.frob (p := p)).toLinearMap LinearMap.id
            (eComp ((1 : Bcris (p := p)) ⊗ₜ[BmaxFixedInt (p := p) Γ] m))) ∧
      (∀ m : M₀,
        TensorProduct.map (Bcris.toBmax (p := p)).toLinearMap
            (LinearMap.id : Module.Dual ℤ_[p] L →ₗ[ℤ_[p]] Module.Dual ℤ_[p] L)
            (eComp ((1 : Bcris (p := p)) ⊗ₜ[BmaxFixedInt (p := p) Γ] m)) = m.1.1) ∧
      (∀ (f : TcrisHom hM₀.toFLModuleO (AcrisPeriodTargetUnram (p := p) Γ))
        (i : ι), ∃ x : BdRPlus (p := p),
          algebraMap (BdRPlus (p := p)) (BdR (p := p)) x =
            algebraMap (Bmax (p := p)) (BdR (p := p))
              (Bcris.toBmax (p := p) (hM₀.compToBcrisDualO eComp f (b.dualBasis i)))) := by
  obtain ⟨M₀, hM₀, hM₀_fg, hM₀_full, hfin, hfree, hrank⟩ :=
    Dcris.exists_isStronglyDivisibleO_of_isCrystalline (p := p) b.dualBasis hcris
      hfil_zero hfil_top hunram
  refine ⟨M₀, hM₀,
    hM₀.bcrisCompEquiv_of_isCrystalline b.dualBasis hcris hunram hM₀_fg hM₀_full,
    hfin, hfree, hrank, hM₀.isSaturatedO,
    hM₀.bcrisCompEquiv_gal_one_tmul b.dualBasis hcris hunram hM₀_fg hM₀_full,
    hM₀.bcrisCompEquiv_frob_one_tmul b.dualBasis hcris hunram hM₀_fg hM₀_full,
    hM₀.bcrisCompEquiv_toBmax b.dualBasis hcris hunram hM₀_fg hM₀_full,
    fun f i => hM₀.bcrisCompEquiv_compToBcrisDualO_mem_BdRPlus b.dualBasis hcris hunram
      hM₀_fg hM₀_full f (b.dualBasis i)⟩

/-- Corollary for any `Γ` satisfying `IsUnramifiedLocalField Γ` (arbitrary `f ≥ 1`). -/
theorem exists_stronglyDivisible_and_bcrisComp_of_isCrystalline_isUnramifiedLocalField
    {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ_[p] L)
    {ρ : Representation ℤ_[p] Γ L}
    (hcris : IsCrystalline (p := p) (dualRep ρ))
    (hfil_zero : Dcris.hodgeFil (p := p) (dualRep ρ) 0 = ⊤)
    (hfil_top : Dcris.hodgeFil (p := p) (dualRep ρ) ((p - 1 : ℕ) : ℤ) = ⊥)
    (hunram : IsUnramifiedLocalField (p := p) Γ) :
    ∃ (M₀ : Submodule (BmaxFixedInt (p := p) Γ) (Dcris (p := p) (dualRep ρ)))
      (hM₀ : IsStronglyDivisibleO (p := p) (dualRep ρ) M₀)
      (eComp : (Bcris (p := p) ⊗[BmaxFixedInt (p := p) Γ] (hM₀.toFLModuleO).Carrier) ≃ₗ[Bcris (p := p)]
        (Bcris (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] L)),
      Module.Finite (BmaxFixedInt (p := p) Γ) (hM₀.toFLModuleO).Carrier ∧
      Module.Free (BmaxFixedInt (p := p) Γ) (hM₀.toFLModuleO).Carrier ∧
      Module.finrank (BmaxFixedInt (p := p) Γ) (hM₀.toFLModuleO).Carrier = Fintype.card ι ∧
      (hM₀.toFLModuleO).toFilteredModule.IsSaturated ∧
      (∀ (g : Γ) (m : M₀),
        TensorProduct.map (Bcris.galActHom (p := p) (toGp g)).toLinearMap (dualRep ρ g)
            (eComp ((1 : Bcris (p := p)) ⊗ₜ[BmaxFixedInt (p := p) Γ] m)) =
          eComp ((1 : Bcris (p := p)) ⊗ₜ[BmaxFixedInt (p := p) Γ] m)) ∧
      (∀ m : M₀,
        eComp ((1 : Bcris (p := p)) ⊗ₜ[BmaxFixedInt (p := p) Γ]
            ((hM₀.toFLModuleO).divFrob 0 ⟨m, hM₀.fil_zero m.1 m.2⟩)) =
          TensorProduct.map (Bcris.frob (p := p)).toLinearMap LinearMap.id
            (eComp ((1 : Bcris (p := p)) ⊗ₜ[BmaxFixedInt (p := p) Γ] m))) ∧
      (∀ m : M₀,
        TensorProduct.map (Bcris.toBmax (p := p)).toLinearMap
            (LinearMap.id : Module.Dual ℤ_[p] L →ₗ[ℤ_[p]] Module.Dual ℤ_[p] L)
            (eComp ((1 : Bcris (p := p)) ⊗ₜ[BmaxFixedInt (p := p) Γ] m)) = m.1.1) ∧
      (∀ (f : TcrisHom hM₀.toFLModuleO (AcrisPeriodTargetUnram (p := p) Γ))
        (i : ι), ∃ x : BdRPlus (p := p),
          algebraMap (BdRPlus (p := p)) (BdR (p := p)) x =
            algebraMap (Bmax (p := p)) (BdR (p := p))
              (Bcris.toBmax (p := p) (hM₀.compToBcrisDualO eComp f (b.dualBasis i)))) :=
  exists_stronglyDivisible_and_bcrisComp_of_isCrystalline_unram (p := p) b hcris
    hfil_zero hfil_top (isUnramifiedBase_of_isUnramifiedLocalField (p := p) hunram)

/-- Corollary for the canonical unramified subgroup `unramifiedSubgroup p f` (`f : ℕ+`, arbitrary `f ≥ 1`). -/
theorem exists_stronglyDivisible_and_bcrisComp_of_isCrystalline_unramifiedSubgroup
    (f : ℕ+)
    {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ_[p] L)
    {ρ : Representation ℤ_[p] (unramifiedSubgroup p f) L}
    (hcris : IsCrystalline (p := p) (dualRep ρ))
    (hfil_zero : Dcris.hodgeFil (p := p) (dualRep ρ) 0 = ⊤)
    (hfil_top : Dcris.hodgeFil (p := p) (dualRep ρ) ((p - 1 : ℕ) : ℤ) = ⊥) :
    ∃ (M₀ : Submodule (BmaxFixedInt (p := p) (unramifiedSubgroup p f)) (Dcris (p := p) (dualRep ρ)))
      (hM₀ : IsStronglyDivisibleO (p := p) (dualRep ρ) M₀)
      (eComp : (Bcris (p := p) ⊗[BmaxFixedInt (p := p) (unramifiedSubgroup p f)] (hM₀.toFLModuleO).Carrier) ≃ₗ[Bcris (p := p)]
        (Bcris (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] L)),
      Module.finrank ℚ_[p] (BmaxFixed (p := p) (unramifiedSubgroup p f)) = f.val ∧
      Module.finrank (BmaxFixed (p := p) (unramifiedSubgroup p f)) (Dcris (p := p) (dualRep ρ)) = Fintype.card ι ∧
      Module.finrank ℚ_[p] (Dcris (p := p) (dualRep ρ)) = f.val * Fintype.card ι ∧
      Module.Finite (BmaxFixedInt (p := p) (unramifiedSubgroup p f)) (hM₀.toFLModuleO).Carrier ∧
      Module.Free (BmaxFixedInt (p := p) (unramifiedSubgroup p f)) (hM₀.toFLModuleO).Carrier ∧
      Module.finrank (BmaxFixedInt (p := p) (unramifiedSubgroup p f)) (hM₀.toFLModuleO).Carrier = Fintype.card ι ∧
      (hM₀.toFLModuleO).toFilteredModule.IsSaturated ∧
      (∀ (g : unramifiedSubgroup p f) (m : M₀),
        TensorProduct.map (Bcris.galActHom (p := p) (toGp g)).toLinearMap (dualRep ρ g)
            (eComp ((1 : Bcris (p := p)) ⊗ₜ[BmaxFixedInt (p := p) (unramifiedSubgroup p f)] m)) =
          eComp ((1 : Bcris (p := p)) ⊗ₜ[BmaxFixedInt (p := p) (unramifiedSubgroup p f)] m)) ∧
      (∀ m : M₀,
        eComp ((1 : Bcris (p := p)) ⊗ₜ[BmaxFixedInt (p := p) (unramifiedSubgroup p f)]
            ((hM₀.toFLModuleO).divFrob 0 ⟨m, hM₀.fil_zero m.1 m.2⟩)) =
          TensorProduct.map (Bcris.frob (p := p)).toLinearMap LinearMap.id
            (eComp ((1 : Bcris (p := p)) ⊗ₜ[BmaxFixedInt (p := p) (unramifiedSubgroup p f)] m))) ∧
      (∀ m : M₀,
        TensorProduct.map (Bcris.toBmax (p := p)).toLinearMap
            (LinearMap.id : Module.Dual ℤ_[p] L →ₗ[ℤ_[p]] Module.Dual ℤ_[p] L)
            (eComp ((1 : Bcris (p := p)) ⊗ₜ[BmaxFixedInt (p := p) (unramifiedSubgroup p f)] m)) = m.1.1) ∧
      (∀ (φ : TcrisHom hM₀.toFLModuleO (AcrisPeriodTargetUnram (p := p) (unramifiedSubgroup p f)))
        (i : ι), ∃ x : BdRPlus (p := p),
          algebraMap (BdRPlus (p := p)) (BdR (p := p)) x =
            algebraMap (Bmax (p := p)) (BdR (p := p))
              (Bcris.toBmax (p := p) (hM₀.compToBcrisDualO eComp φ (b.dualBasis i)))) := by
  obtain ⟨hf_dim, hK0_dim, hQp_dim⟩ :=
    Dcris.finrank_of_localFieldOf_eq_unramifiedField (p := p) b.dualBasis hcris f
      (localFieldOf_unramifiedSubgroup (p := p) f)
  obtain ⟨M₀, hM₀, eComp, hfin, hfree, hrank, hsat, hgal, hfrob, htoBmax, hfil0⟩ :=
    exists_stronglyDivisible_and_bcrisComp_of_isCrystalline_unram (p := p) b hcris
      hfil_zero hfil_top (isUnramifiedBase_unramifiedSubgroup (p := p) f)
  exact ⟨M₀, hM₀, eComp, hf_dim, hK0_dim, hQp_dim, hfin, hfree, hrank, hsat, hgal, hfrob, htoBmax, hfil0⟩

/-- **Unramified `f = 2`, Rank-2 Crystalline Comparison Example**:
The `f = 2` (`unramifiedSubgroup p 2`, `K₀ = ℚ_[p](μ_{p^2 - 1})`) strongly
divisible `𝒪_{K₀}`-lattice and `B_cris`-comparison on the rank-2 lattice `L = Fin 2 → ℤ_[p]`,
with `[K₀ : ℚ_[p]] = 2`, `dim_{K₀} D_cris = 2`, and `dim_{ℚ_[p]} D_cris = 4`. -/
theorem regression_unramified_f2_rank2_o4_comparison :
    let f2 : ℕ+ := ⟨2, by decide⟩
    let Γ := unramifiedSubgroup p f2
    let L := Fin 2 → ℤ_[p]
    let b : Module.Basis (Fin 2) ℤ_[p] L := Pi.basisFun ℤ_[p] (Fin 2)
    let ρ : Representation ℤ_[p] Γ L := Representation.trivial ℤ_[p] Γ L
    ∃ (_ : IsCrystalline (p := p) (dualRep ρ))
      (M₀ : Submodule (BmaxFixedInt (p := p) Γ) (Dcris (p := p) (dualRep ρ)))
      (hM₀ : IsStronglyDivisibleO (p := p) (dualRep ρ) M₀)
      (eComp : (Bcris (p := p) ⊗[BmaxFixedInt (p := p) Γ] (hM₀.toFLModuleO).Carrier) ≃ₗ[Bcris (p := p)]
        (Bcris (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] L)),
      Module.finrank ℚ_[p] (BmaxFixed (p := p) Γ) = 2 ∧
      Module.finrank (BmaxFixed (p := p) Γ) (Dcris (p := p) (dualRep ρ)) = 2 ∧
      Module.finrank ℚ_[p] (Dcris (p := p) (dualRep ρ)) = 4 ∧
      Module.finrank (BmaxFixedInt (p := p) Γ) (hM₀.toFLModuleO).Carrier = 2 ∧
      (hM₀.toFLModuleO).toFilteredModule.IsSaturated ∧
      (∀ (g : Γ) (m : M₀),
        TensorProduct.map (Bcris.galActHom (p := p) (toGp g)).toLinearMap (dualRep ρ g)
            (eComp ((1 : Bcris (p := p)) ⊗ₜ[BmaxFixedInt (p := p) Γ] m)) =
          eComp ((1 : Bcris (p := p)) ⊗ₜ[BmaxFixedInt (p := p) Γ] m)) ∧
      (∀ m : M₀,
        eComp ((1 : Bcris (p := p)) ⊗ₜ[BmaxFixedInt (p := p) Γ]
            ((hM₀.toFLModuleO).divFrob 0 ⟨m, hM₀.fil_zero m.1 m.2⟩)) =
          TensorProduct.map (Bcris.frob (p := p)).toLinearMap LinearMap.id
            (eComp ((1 : Bcris (p := p)) ⊗ₜ[BmaxFixedInt (p := p) Γ] m))) ∧
      (∀ m : M₀,
        TensorProduct.map (Bcris.toBmax (p := p)).toLinearMap
            (LinearMap.id : Module.Dual ℤ_[p] L →ₗ[ℤ_[p]] Module.Dual ℤ_[p] L)
            (eComp ((1 : Bcris (p := p)) ⊗ₜ[BmaxFixedInt (p := p) Γ] m)) = m.1.1) ∧
      (∀ (φ : TcrisHom hM₀.toFLModuleO (AcrisPeriodTargetUnram (p := p) Γ))
        (i : Fin 2), ∃ x : BdRPlus (p := p),
          algebraMap (BdRPlus (p := p)) (BdR (p := p)) x =
            algebraMap (Bmax (p := p)) (BdR (p := p))
              (Bcris.toBmax (p := p) (hM₀.compToBcrisDualO eComp φ (b.dualBasis i)))) := by
  intro f2 Γ L b ρ
  let eB : Module.Basis (Fin 2) (Bmax (p := p)) (Bmax (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] L) :=
    b.dualBasis.baseChange (Bmax (p := p))
  have hcris : IsCrystalline (p := p) (dualRep ρ) := by
    rw [IsCrystalline, IsAdmissible, eq_top_iff]
    intro x _
    rw [← eB.sum_repr x]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    refine Submodule.subset_span ?_
    refine Filter.eventually_top.mpr fun g => ?_
    simp only [eB, Module.Basis.baseChange_apply, tensorAction, TensorProduct.map_tmul,
      DistribSMul.toLinearMap_apply, smul_one]
    rfl
  -- Every `x : Dcris (dualRep ρ)` has `eB.repr x.1 i ∈ BmaxFixed Γ`, hence lies in `Fil^0` and not `Fil^{p-1}` unless `0`.
  have hcoord_fix : ∀ (x : Dcris (p := p) (dualRep ρ)) (i : Fin 2),
      eB.repr x.1 i ∈ BmaxFixed (p := p) Γ := by
    intro x i g
    have hgx := (Dcris.mem_iff (dualRep ρ)).mp x.2 g
    have hact : ∀ z : Bmax (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] L,
        eB.repr (tensorAction (Bmax (p := p)) (toGp g) (dualRep ρ g) z) i =
          toGp g • eB.repr z i := by
      intro z
      conv_lhs => rw [← eB.sum_repr z]
      rw [map_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
      have hterm : ∀ j : Fin 2,
          eB.repr (tensorAction (Bmax (p := p)) (toGp g) (dualRep ρ g) (eB.repr z j • eB j)) i =
            if j = i then toGp g • eB.repr z j else 0 := by
        intro j
        have heBj : tensorAction (Bmax (p := p)) (toGp g) (dualRep ρ g) (eB.repr z j • eB j) =
            (toGp g • eB.repr z j) • eB j := by
          simp only [eB, Module.Basis.baseChange_apply, smul_tmul', smul_eq_mul, mul_one,
            tensorAction, TensorProduct.map_tmul, DistribSMul.toLinearMap_apply]
          rfl
        rw [heBj, map_smul, Module.Basis.repr_self, Finsupp.coe_smul, Pi.smul_apply,
          Finsupp.single_apply, smul_eq_mul]
        split_ifs <;> simp
      simp_rw [hterm]
      simp
    rw [← hact x.1, hgx]
  let eBdR : Module.Basis (Fin 2) (BdR (p := p)) (BdR (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] L) :=
    b.dualBasis.baseChange (BdR (p := p))
  have hmap_coord : ∀ (z : Bmax (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] L) (i : Fin 2),
      eBdR.repr (periodTensorMap (Bmax (p := p)) (BdR (p := p)) LinearMap.id z) i =
        algebraMap (Bmax (p := p)) (BdR (p := p)) (eB.repr z i) := by
    intro z i
    conv_lhs => rw [← eB.sum_repr z]
    rw [map_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
    have hterm : ∀ j : Fin 2,
        eBdR.repr (periodTensorMap (Bmax (p := p)) (BdR (p := p)) LinearMap.id (eB.repr z j • eB j)) i =
          if j = i then algebraMap (Bmax (p := p)) (BdR (p := p)) (eB.repr z j) else 0 := by
      intro j
      have h1 : periodTensorMap (Bmax (p := p)) (BdR (p := p)) LinearMap.id (eB.repr z j • eB j) =
          (algebraMap (Bmax (p := p)) (BdR (p := p)) (eB.repr z j)) • eBdR j := by
        simp [eB, eBdR, Module.Basis.baseChange_apply, smul_tmul', periodTensorMap, Algebra.smul_def]
      rw [h1, map_smul, Module.Basis.repr_self, Finsupp.coe_smul, Pi.smul_apply,
        Finsupp.single_apply, smul_eq_mul]
      split_ifs <;> simp
    simp_rw [hterm]
    simp
  let bPlus : Module.Basis (Fin 2) (BdRPlus (p := p)) (BdRPlus (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] L) :=
    b.dualBasis.baseChange (BdRPlus (p := p))
  have hfil_zero : Dcris.hodgeFil (p := p) (dualRep ρ) 0 = ⊤ := by
    rw [eq_top_iff]
    intro x _
    choose y hy using fun i : Fin 2 => BmaxFixed.mem_BdRPlus (p := p) ⟨eB.repr x.1 i, hcoord_fix x i⟩
    refine ⟨∑ i : Fin 2, y i • bPlus i, Submodule.mem_top, ?_⟩
    simp only [zpow_zero, Units.val_one, one_smul, map_sum]
    conv_rhs => rw [← eB.sum_repr x.1, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hL : periodTensorMap (BdRPlus (p := p)) (BdR (p := p)) LinearMap.id (y i • bPlus i) =
        (algebraMap (BdRPlus (p := p)) (BdR (p := p)) (y i)) ⊗ₜ[ℤ_[p]] b.dualBasis i := by
      simp [bPlus, Module.Basis.baseChange_apply, smul_tmul', periodTensorMap]
    have hR : periodTensorMap (Bmax (p := p)) (BdR (p := p)) LinearMap.id (eB.repr x.1 i • eB i) =
        (algebraMap (Bmax (p := p)) (BdR (p := p)) (eB.repr x.1 i)) ⊗ₜ[ℤ_[p]] b.dualBasis i := by
      simp [eB, Module.Basis.baseChange_apply, smul_tmul', periodTensorMap]
    rw [hL, hR, hy i]
  have hfil_top : Dcris.hodgeFil (p := p) (dualRep ρ) ((p - 1 : ℕ) : ℤ) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rcases hx with ⟨z, -, hz⟩
    apply Subtype.ext
    rw [← eB.sum_repr x.1]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hmem_fil : algebraMap (Bmax (p := p)) (BdR (p := p)) (eB.repr x.1 i) ∈
        New.Period.hodgeFil (p := p) ((p - 1 : ℕ) : ℤ) := by
      rw [← hmap_coord x.1 i, ← hz, LinearMap.smul_apply]
      have hz_map : periodTensorMap (BdRPlus (p := p)) (BdR (p := p)) LinearMap.id z =
          ∑ j : Fin 2, algebraMap (BdRPlus (p := p)) (BdR (p := p)) (bPlus.repr z j) • eBdR j := by
        conv_lhs => rw [← bPlus.sum_repr z, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [bPlus, eBdR, Module.Basis.baseChange_apply, smul_tmul', periodTensorMap, Algebra.smul_def]
      rw [hz_map, Finset.smul_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
      have hterm : ∀ j : Fin 2,
          eBdR.repr (((tUnit (p := p) ^ ((p - 1 : ℕ) : ℤ) : (BdR (p := p))ˣ) : BdR (p := p)) •
            (algebraMap (BdRPlus (p := p)) (BdR (p := p)) (bPlus.repr z j) • eBdR j)) i =
            if j = i then ((tUnit (p := p) ^ ((p - 1 : ℕ) : ℤ) : (BdR (p := p))ˣ) : BdR (p := p)) *
              algebraMap (BdRPlus (p := p)) (BdR (p := p)) (bPlus.repr z j) else 0 := by
        intro j
        rw [smul_smul, map_smul, Module.Basis.repr_self, Finsupp.coe_smul, Pi.smul_apply,
          Finsupp.single_apply, smul_eq_mul]
        split_ifs <;> simp
      simp_rw [hterm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [New.Period.mem_hodgeFil]
      exact ⟨bPlus.repr z i, mul_comm _ _⟩
    -- `eB.repr x.1 i ∈ BmaxFixed Γ` maps into `localFieldOf Γ ⊆ PadicAlgCl p`, so lying in
    -- `hodgeFil (p - 1)` (with `p - 1 ≥ 1`) forces it to be `0`.
    obtain ⟨a, ha⟩ := BmaxFixedCF.mem_localFieldOf (p := p) ⟨eB.repr x.1 i, hcoord_fix x i⟩
    have ha_fil : algebraMap (PadicAlgCl p) (BdR (p := p)) a.1 ∈
        New.Period.hodgeFil (p := p) ((p - 1 : ℕ) : ℤ) := by
      rw [← ha]; exact hmem_fil
    have hp1 : (0 : ℤ) < ((p - 1 : ℕ) : ℤ) := by
      have := hp.out.one_lt; omega
    have ha0 : a.1 = 0 := (coe_mem_hodgeFil_iff.mp ha_fil) hp1
    have hcoord0 : eB.repr x.1 i = 0 := by
      apply (algebraMap.coe_inj (Bmax (p := p)) (BdR (p := p))).mp
      change algebraMap (Bmax (p := p)) (BdR (p := p)) (eB.repr x.1 i) =
        algebraMap (Bmax (p := p)) (BdR (p := p)) 0
      rw [ha, ha0, map_zero, map_zero]
    rw [hcoord0, zero_smul]
  obtain ⟨M₀, hM₀, eComp, hf_dim, hK0_dim, hQp_dim, _, _, hrank_O, hsat, hgal, hfrob, htoBmax, hfil0⟩ :=
    exists_stronglyDivisible_and_bcrisComp_of_isCrystalline_unramifiedSubgroup (p := p) f2 b hcris
      hfil_zero hfil_top
  exact ⟨hcris, M₀, hM₀, eComp, hf_dim, by simpa using hK0_dim, by simpa [f2] using hQp_dim,
    by simpa using hrank_O, hsat, hgal, hfrob, htoBmax, hfil0⟩

end UnramifiedPackage

/-! ============================================================================================
## Section 6: Bridges — `WittVector p k ≃+* BmaxFixedInt Γ` & Unramified Initial Lattice
============================================================================================ -/

section WittAndInitialLattice

variable {p : ℕ} [hp : ThePrime p] {Γ : Type*} [Group Γ] [OverGp Γ p]

/-! ### Canonical Ring Isomorphism `WittVector p k ≃+* BmaxFixedInt Γ` -/

/-- Canonical ring homomorphism `W(k) →+* BmaxFixedInt Γ` induced by a `Γ`-fixed embedding
`ι : k →+* O^♭`. -/
def wittToBmaxFixedInt
    {k : Type*} [Field k] [CharP k p]
    (ι : k →+* OFlat (p := p))
    (hfix : ∀ (g : Γ) (a : k), toGp g • ι a = ι a) :
    WittVector p k →+* BmaxFixedInt (p := p) Γ :=
  haveI : Fact p.Prime := ⟨hp.out⟩
  { toFun := fun w =>
      ⟨⟨algebraMap (Ainf (p := p)) (Bmax (p := p)) (WittVector.map ι w), fun g => by
          have hgw : toGp g • WittVector.map ι w = WittVector.map ι w := by
            ext m
            change toGp g • (WittVector.map ι w).coeff m = (WittVector.map ι w).coeff m
            simp only [WittVector.map_coeff]
            exact hfix g (w.coeff m)
          rw [smul_algebraMap_eq_algebraMap_smul, hgw]⟩,
        ⟨WittVector.map ι w, rfl⟩⟩
    map_one' := Subtype.ext (Subtype.ext (by
      change algebraMap (Ainf (p := p)) (Bmax (p := p)) (WittVector.map ι 1) = 1
      rw [map_one, map_one]))
    map_mul' := fun w₁ w₂ => Subtype.ext (Subtype.ext (by
      change algebraMap (Ainf (p := p)) (Bmax (p := p)) (WittVector.map ι (w₁ * w₂)) = _
      rw [map_mul, map_mul]; rfl))
    map_zero' := Subtype.ext (Subtype.ext (by
      change algebraMap (Ainf (p := p)) (Bmax (p := p)) (WittVector.map ι 0) = 0
      rw [map_zero, map_zero]))
    map_add' := fun w₁ w₂ => Subtype.ext (Subtype.ext (by
      change algebraMap (Ainf (p := p)) (Bmax (p := p)) (WittVector.map ι (w₁ + w₂)) = _
      rw [map_add, map_add]; rfl)) }

@[simp]
lemma BmaxFixedInt.toAinf_wittToBmaxFixedInt
    {k : Type*} [Field k] [CharP k p]
    (ι : k →+* OFlat (p := p))
    (hfix : ∀ (g : Γ) (a : k), toGp g • ι a = ι a)
    (w : WittVector p k) :
    BmaxFixedInt.toAinf (p := p) Γ (wittToBmaxFixedInt (p := p) ι hfix w) =
      WittVector.map ι w := by
  have : Fact p.Prime := ⟨hp.out⟩
  apply algebraMap_ainf_bmax_injective (p := p)
  rw [BmaxFixedInt.algebraMap_toAinf]
  rfl

/-- **Canonical Ring Isomorphism `WittVector p k ≃+* BmaxFixedInt Γ`**:
For any finite residue field `k` of characteristic `p` with a `Γ`-fixed embedding `ι : k →+* O^♭`
such that every `g : Gp p` fixing `ι(k)` lies in `range (toGp : Γ →* Gp p)`,
`wittToBmaxFixedInt` is a ring isomorphism `W(k) ≃+* 𝒪_{K₀} = BmaxFixedInt Γ`. -/
def wittEquivBmaxFixedInt
    {k : Type*} [Field k] [CharP k p] [Fintype k]
    (ι : k →+* OFlat (p := p))
    (hfix : ∀ (g : Γ) (a : k), toGp g • ι a = ι a)
    (hψ_K0 : ∀ g : Gp p, (∀ a : k, g • ι a = ι a) → g ∈ Set.range (OverGp.toGp (Γ := Γ) (p := p))) :
    WittVector p k ≃+* BmaxFixedInt (p := p) Γ := by
  haveI : Fact p.Prime := ⟨hp.out⟩
  refine RingEquiv.ofBijective (wittToBmaxFixedInt (p := p) ι hfix) ⟨?_, ?_⟩
  · -- Injectivity: `ι : k →+* OFlat` is injective (since `k` is a field and `OFlat` nontrivial).
    intro w₁ w₂ h12
    have ha : WittVector.map ι w₁ = WittVector.map ι w₂ := by
      have h1 := congrArg (BmaxFixedInt.toAinf (p := p) Γ) h12
      simpa only [BmaxFixedInt.toAinf_wittToBmaxFixedInt] using h1
    ext m
    apply ι.injective
    have hm := congrArg (fun v : Ainf (p := p) => v.coeff m) ha
    simpa only [WittVector.map_coeff] using hm
  · -- Surjectivity: `Fintype.card k = p ^ f`, so `ι(k) = flatFq f` and `unramifiedSubgroup p f ≤ range toGp`.
    obtain ⟨f, _, hf_card⟩ := FiniteField.card k p
    have hι_mem : ∀ a : k, ι a ∈ flatFq (p := p) f := by
      intro a
      change iterateFrobenius (OFlat (p := p)) p f.val (ι a) = ι a
      rw [iterateFrobenius_def, ← map_pow, ← hf_card, FiniteField.pow_card]
    let eFq : k → flatFq (p := p) f := fun a => ⟨ι a, hι_mem a⟩
    have heFq_inj : Function.Injective eFq := fun a b hab =>
      ι.injective (congrArg Subtype.val hab)
    have : Fintype (flatFq (p := p) f) := Fintype.ofFinite _
    have hcard_eq : Fintype.card k = Fintype.card (flatFq (p := p) f) := by
      rw [hf_card, ← Nat.card_eq_fintype_card, card_flatFq]
    have heFq_surj : Function.Surjective eFq :=
      (Fintype.bijective_iff_injective_and_card eFq).mpr ⟨heFq_inj, hcard_eq⟩ |>.2
    -- Every `g ∈ unramifiedSubgroup p f` fixes `ι(k)`, hence lies in `range (toGp : Γ →* Gp p)`.
    have hsub_gp : ∀ g : unramifiedSubgroup p f,
        g.1 ∈ Set.range (OverGp.toGp (Γ := Γ) (p := p)) := by
      intro g
      apply hψ_K0 g.1
      intro a
      obtain ⟨ζ, hζ_root, hζ_eq⟩ := exists_unramifiedRoot_eq_teichmuller (p := p) f (eFq a)
      have hζ_mem : ζ ∈ localFieldOf (p := p) (unramifiedSubgroup p f) := by
        rw [localFieldOf_unramifiedSubgroup (p := p) f]
        exact IntermediateField.subset_adjoin ℚ_[p] _ hζ_root
      have hg_ζ : g.1 • algebraMap (PadicAlgCl p) (BdR (p := p)) ζ =
          algebraMap (PadicAlgCl p) (BdR (p := p)) ζ := by
        simpa [toGp] using (mem_localFieldOf (Γ := unramifiedSubgroup p f)).mp hζ_mem g
      have hg_teich : g.1 • WittVector.teichmuller p (ι a) = WittVector.teichmuller p (ι a) := by
        apply (algebraMap.coe_inj (Ainf (p := p)) (BdR (p := p))).mp
        change algebraMap (Ainf (p := p)) (BdR (p := p)) (g.1 • WittVector.teichmuller p (ι a)) =
          algebraMap (Ainf (p := p)) (BdR (p := p)) (WittVector.teichmuller p (ι a))
        rw [show algebraMap (Ainf (p := p)) (BdR (p := p)) (g.1 • WittVector.teichmuller p (ι a)) =
              g.1 • algebraMap (Ainf (p := p)) (BdR (p := p)) (WittVector.teichmuller p (ι a)) from
            (smul_algebraMap_eq_algebraMap_smul g.1 _).symm,
          IsScalarTower.algebraMap_apply (Ainf (p := p)) (Bmax (p := p)) (BdR (p := p)),
          ← hζ_eq, hg_ζ]
      have h0 := congrArg (fun v : Ainf (p := p) => v.coeff 0) hg_teich
      change g.1 • (WittVector.teichmuller p (ι a)).coeff 0 = (WittVector.teichmuller p (ι a)).coeff 0 at h0
      simpa only [WittVector.teichmuller_coeff_zero] using h0
    -- Therefore any `c : BmaxFixedInt Γ` lies in `BmaxFixed (unramifiedSubgroup p f)`, so `φ^f(c) = c`.
    intro c
    let c' : BmaxFixed (p := p) (unramifiedSubgroup p f) :=
      ⟨c.1.1, fun g => by
        obtain ⟨γ, hγ⟩ := hsub_gp g
        change g.1 • c.1.1 = c.1.1
        rw [← hγ]
        exact c.1.2 γ⟩
    have hpow : (BmaxFixed.frobEquiv (p := p) (Γ := unramifiedSubgroup p f)) ^ f.val = 1 := by
      rw [← BmaxFixed.orderOf_frobEquiv_unramifiedSubgroup (p := p) f]
      exact pow_orderOf_eq_one _
    have hiter : ∀ (n : ℕ) (z : BmaxFixed (p := p) (unramifiedSubgroup p f)),
        (((BmaxFixed.frobEquiv (p := p) (Γ := unramifiedSubgroup p f)) ^ n) z).1 =
          (frobEnd (p := p))^[n] z.1 := by
      intro n
      induction n with
      | zero => intro z; rfl
      | succ n ih =>
        intro z
        rw [pow_succ', AlgEquiv.mul_apply, Function.iterate_succ_apply', BmaxFixed.frobEquiv_apply]
        exact congrArg (frobEnd (p := p)) (ih z)
    have hcf : (frobEnd (p := p))^[f.val] c.1.1 = c.1.1 := by
      have h1 := congrArg (fun e => (e c').1) hpow
      rw [hiter f.val c'] at h1
      exact h1
    have haf : (frobEnd (p := p))^[f.val] (BmaxFixedInt.toAinf (p := p) Γ c) =
        BmaxFixedInt.toAinf (p := p) Γ c := by
      apply algebraMap_ainf_bmax_injective (p := p)
      have hcomm : ∀ n : ℕ,
          algebraMap (Ainf (p := p)) (Bmax (p := p)) ((frobEnd (p := p))^[n] (BmaxFixedInt.toAinf (p := p) Γ c)) =
            (frobEnd (p := p))^[n] (algebraMap (Ainf (p := p)) (Bmax (p := p)) (BmaxFixedInt.toAinf (p := p) Γ c)) := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
            ← Bmax.frobEnd_algebraMap_Ainf, ih]
      rw [hcomm f.val, BmaxFixedInt.algebraMap_toAinf, hcf]
    have hcoeff_mem : ∀ n : ℕ, (BmaxFixedInt.toAinf (p := p) Γ c).coeff n ∈ flatFq (p := p) f := by
      intro n
      change iterateFrobenius (OFlat (p := p)) p f.val ((BmaxFixedInt.toAinf (p := p) Γ c).coeff n) = _
      rw [iterateFrobenius_def, ← Ainf.coeff_iterate_frobEnd (p := p) _ f.val n, haf]
      rfl
    choose a ha using fun n : ℕ => heFq_surj ⟨(BmaxFixedInt.toAinf (p := p) Γ c).coeff n, hcoeff_mem n⟩
    refine ⟨WittVector.mk p a, ?_⟩
    apply BmaxFixedInt.toAinf_injective (p := p) Γ
    rw [BmaxFixedInt.toAinf_wittToBmaxFixedInt]
    ext n
    simp only [WittVector.map_coeff]
    exact congrArg Subtype.val (ha n)

/-- `wittEquivBmaxFixedInt` intertwines `WittVector.frobenius` with `BmaxFixedInt.frobHom Γ`. -/
lemma wittEquivBmaxFixedInt_frob
    {k : Type*} [Field k] [CharP k p] [Fintype k]
    (ι : k →+* OFlat (p := p))
    (hfix : ∀ (g : Γ) (a : k), toGp g • ι a = ι a)
    (hψ_K0 : ∀ g : Gp p, (∀ a : k, g • ι a = ι a) → g ∈ Set.range (OverGp.toGp (Γ := Γ) (p := p)))
    (w : WittVector p k) :
    haveI : Fact p.Prime := ⟨hp.out⟩
    BmaxFixedInt.frobHom (p := p) Γ (wittEquivBmaxFixedInt (p := p) ι hfix hψ_K0 w) =
      wittEquivBmaxFixedInt (p := p) ι hfix hψ_K0 (WittVector.frobenius w) := by
  have : Fact p.Prime := ⟨hp.out⟩
  apply BmaxFixedInt.toAinf_injective (p := p) Γ
  change BmaxFixedInt.toAinf (p := p) Γ
      (BmaxFixedInt.frobEquiv (p := p) Γ (wittToBmaxFixedInt (p := p) ι hfix w)) =
    BmaxFixedInt.toAinf (p := p) Γ (wittToBmaxFixedInt (p := p) ι hfix (WittVector.frobenius w))
  rw [BmaxFixedInt.toAinf_frob, BmaxFixedInt.toAinf_wittToBmaxFixedInt,
    BmaxFixedInt.toAinf_wittToBmaxFixedInt, frobEnd_eq_frobenius]
  ext m
  simp [WittVector.coeff_frobenius_charP, map_pow]

/-- `wittEquivBmaxFixedInt` intertwines `Acris.ofWitt ι` with `BmaxFixedInt.toAcris Γ`. -/
lemma wittEquivBmaxFixedInt_toAcris
    {k : Type*} [Field k] [CharP k p] [Fintype k]
    (ι : k →+* OFlat (p := p))
    (hfix : ∀ (g : Γ) (a : k), toGp g • ι a = ι a)
    (hψ_K0 : ∀ g : Gp p, (∀ a : k, g • ι a = ι a) → g ∈ Set.range (OverGp.toGp (Γ := Γ) (p := p)))
    (w : WittVector p k) :
    BmaxFixedInt.toAcris (p := p) Γ (wittEquivBmaxFixedInt (p := p) ι hfix hψ_K0 w) =
      Acris.ofWitt (p := p) ι w := by
  have : Fact p.Prime := ⟨hp.out⟩
  change Acris.ofAinf (BmaxFixedInt.toAinf (p := p) Γ (wittToBmaxFixedInt (p := p) ι hfix w)) =
    Acris.ofAinf (WittVector.map ι w)
  rw [BmaxFixedInt.toAinf_wittToBmaxFixedInt]

/-! ### Unramified Integral Initial-Lattice Realization (`L₀ ⊂ ℚ_[p] ⊗ L` & `evalL`) -/

section UnramifiedInitialLattice

variable {T : Type*} [AddCommGroup T] [Module ℤ_[p] T]

/-- `compToBcrisDualO eComp f t` is `Bcris.frob`-fixed whenever `eComp` is Frobenius-compatible. -/
theorem IsStronglyDivisibleO.compToBcrisDualO_frob_fixed
    {ρ : Representation ℤ_[p] Γ T}
    {M₀ : Submodule (BmaxFixedInt (p := p) Γ) (Dcris (p := p) ρ)}
    (hM₀ : IsStronglyDivisibleO (p := p) ρ M₀)
    (eComp : (Bcris (p := p) ⊗[BmaxFixedInt (p := p) Γ] (hM₀.toFLModuleO).Carrier) ≃ₗ[Bcris (p := p)]
      (Bcris (p := p) ⊗[ℤ_[p]] T))
    (heComp_frob : ∀ m : M₀,
      eComp ((1 : Bcris (p := p)) ⊗ₜ[BmaxFixedInt (p := p) Γ]
          ((hM₀.toFLModuleO).divFrob 0 ⟨m, hM₀.fil_zero m.1 m.2⟩)) =
        TensorProduct.map (Bcris.frob (p := p)).toLinearMap LinearMap.id
          (eComp ((1 : Bcris (p := p)) ⊗ₜ[BmaxFixedInt (p := p) Γ] m)))
    (f : TcrisHom hM₀.toFLModuleO (AcrisPeriodTargetUnram (p := p) Γ))
    (t : T) :
    Bcris.frob (p := p) (hM₀.compToBcrisDualO eComp f t) =
      hM₀.compToBcrisDualO eComp f t := by
  let frobT : (Bcris (p := p) ⊗[ℤ_[p]] T) →ₗ[ℤ_[p]] (Bcris (p := p) ⊗[ℤ_[p]] T) :=
    TensorProduct.map (Bcris.frob (p := p)).toLinearMap LinearMap.id
  let frobM : (Bcris (p := p) ⊗[BmaxFixedInt (p := p) Γ] (hM₀.toFLModuleO).Carrier) →ₗ[ℤ_[p]]
      (Bcris (p := p) ⊗[BmaxFixedInt (p := p) Γ] (hM₀.toFLModuleO).Carrier) :=
    (eComp.symm.toLinearMap.restrictScalars ℤ_[p]).comp
      (frobT.comp (eComp.toLinearMap.restrictScalars ℤ_[p]))
  have hfrobT_smul : ∀ (a : Bcris (p := p)) (w : Bcris (p := p) ⊗[ℤ_[p]] T),
      frobT (a • w) = (Bcris.frob (p := p) a) • frobT w := by
    intro a w
    induction w using TensorProduct.inductionOn with
    | tmul c s =>
      simp only [frobT, smul_tmul', TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
        LinearMap.id_coe, id_eq, smul_eq_mul, map_mul]
    | add w₁ w₂ hw₁ hw₂ => simp only [smul_add, map_add, hw₁, hw₂]
  have hfrobM_tmul : ∀ (c : Bcris (p := p)) (m : M₀),
      frobM (c ⊗ₜ[BmaxFixedInt (p := p) Γ] m) =
        (Bcris.frob (p := p) c) ⊗ₜ[BmaxFixedInt (p := p) Γ]
          ((hM₀.toFLModuleO).divFrob 0 ⟨m, hM₀.fil_zero m.1 m.2⟩) := by
    intro c m
    apply eComp.injective
    change eComp (eComp.symm (frobT (eComp (c ⊗ₜ[BmaxFixedInt (p := p) Γ] m)))) = _
    rw [LinearEquiv.apply_symm_apply,
      show c ⊗ₜ[BmaxFixedInt (p := p) Γ] m = c • ((1 : Bcris (p := p)) ⊗ₜ[BmaxFixedInt (p := p) Γ] m) by
        rw [smul_tmul', smul_eq_mul, mul_one],
      map_smul, hfrobT_smul, ← heComp_frob m,
      show (Bcris.frob (p := p) c) ⊗ₜ[BmaxFixedInt (p := p) Γ]
          ((hM₀.toFLModuleO).divFrob 0 ⟨m, hM₀.fil_zero m.1 m.2⟩) =
        (Bcris.frob (p := p) c) • ((1 : Bcris (p := p)) ⊗ₜ[BmaxFixedInt (p := p) Γ]
          ((hM₀.toFLModuleO).divFrob 0 ⟨m, hM₀.fil_zero m.1 m.2⟩)) by
        rw [smul_tmul', smul_eq_mul, mul_one],
      map_smul]
  have hlift_frob : ∀ z : Bcris (p := p) ⊗[BmaxFixedInt (p := p) Γ] (hM₀.toFLModuleO).Carrier,
      hM₀.liftToBcrisO f (frobM z) = Bcris.frob (p := p) (hM₀.liftToBcrisO f z) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul c m =>
      rw [hfrobM_tmul]
      change Bcris.frob (p := p) c *
          algebraMap (Acris (p := p)) (Bcris (p := p))
            (asAcrisU (f.toLinearMap ((hM₀.toFLModuleO).divFrob 0 ⟨m, hM₀.fil_zero m.1 m.2⟩))) =
        Bcris.frob (p := p) (c * algebraMap (Acris (p := p)) (Bcris (p := p)) (asAcrisU (f.toLinearMap m)))
      have hphi0 : asAcrisU (f.toLinearMap ((hM₀.toFLModuleO).divFrob 0 ⟨m, hM₀.fil_zero m.1 m.2⟩)) =
          Acris.frob (asAcrisU (f.toLinearMap m)) := by
        have h1 := f.comm_divFrob 0 (Nat.zero_le _) ⟨m, hM₀.fil_zero m.1 m.2⟩
        have h2 : Acris.divFrob (p := p) 0 (Nat.zero_le _)
            ⟨asAcrisU (f.toLinearMap m), f.map_fil 0 (Nat.zero_le _) ⟨m, hM₀.fil_zero m.1 m.2, rfl⟩⟩ =
            Acris.frob (asAcrisU (f.toLinearMap m)) := by
          have := Acris.p_pow_mul_divFrob (p := p) 0 (Nat.zero_le _)
            ⟨asAcrisU (f.toLinearMap m), f.map_fil 0 (Nat.zero_le _) ⟨m, hM₀.fil_zero m.1 m.2, rfl⟩⟩
          simpa using this
        exact h1.trans h2
      rw [hphi0, map_mul, Bcris.frob_algebraMap]
    | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]
  have hfix_z : frobM (eComp.symm ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] t)) =
      eComp.symm ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] t) := by
    change eComp.symm (frobT (eComp (eComp.symm ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] t)))) = _
    rw [LinearEquiv.apply_symm_apply]
    simp [frobT]
  change Bcris.frob (p := p) (hM₀.liftToBcrisO f (eComp.symm ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] t))) =
    hM₀.liftToBcrisO f (eComp.symm ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] t))
  rw [← hlift_frob, hfix_z]

/-- `Γ`-equivariance of `compToBcrisDualO`. -/
theorem IsStronglyDivisibleO.compToBcrisDualO_galAct
    {ρ : Representation ℤ_[p] Γ T}
    {M₀ : Submodule (BmaxFixedInt (p := p) Γ) (Dcris (p := p) ρ)}
    (hM₀ : IsStronglyDivisibleO (p := p) ρ M₀)
    (eComp : (Bcris (p := p) ⊗[BmaxFixedInt (p := p) Γ] (hM₀.toFLModuleO).Carrier) ≃ₗ[Bcris (p := p)]
      (Bcris (p := p) ⊗[ℤ_[p]] T))
    (heComp_gal : ∀ (g : Γ) (m : M₀),
      TensorProduct.map (Bcris.galActHom (p := p) (toGp g)).toLinearMap (ρ g)
          (eComp ((1 : Bcris (p := p)) ⊗ₜ[BmaxFixedInt (p := p) Γ] m)) =
        eComp ((1 : Bcris (p := p)) ⊗ₜ[BmaxFixedInt (p := p) Γ] m))
    (g : Γ)
    (f : TcrisHom hM₀.toFLModuleO (AcrisPeriodTargetUnram (p := p) Γ))
    (t : T) :
    hM₀.compToBcrisDualO eComp
        (TcrisHom.galAction hM₀.toFLModuleO (AcrisPeriodTargetUnram (p := p) Γ) g f) (ρ g t) =
      Bcris.galActHom (p := p) (toGp g) (hM₀.compToBcrisDualO eComp f t) := by
  let galT : (Bcris (p := p) ⊗[ℤ_[p]] T) →ₗ[ℤ_[p]] (Bcris (p := p) ⊗[ℤ_[p]] T) :=
    TensorProduct.map (Bcris.galActHom (p := p) (toGp g)).toLinearMap (ρ g)
  let galM : (Bcris (p := p) ⊗[BmaxFixedInt (p := p) Γ] (hM₀.toFLModuleO).Carrier) →ₗ[ℤ_[p]]
      (Bcris (p := p) ⊗[BmaxFixedInt (p := p) Γ] (hM₀.toFLModuleO).Carrier) :=
    (eComp.symm.toLinearMap.restrictScalars ℤ_[p]).comp
      (galT.comp (eComp.toLinearMap.restrictScalars ℤ_[p]))
  have hgalT_smul : ∀ (a : Bcris (p := p)) (w : Bcris (p := p) ⊗[ℤ_[p]] T),
      galT (a • w) = (Bcris.galActHom (p := p) (toGp g) a) • galT w := by
    intro a w
    induction w using TensorProduct.inductionOn with
    | tmul c s =>
      simp only [galT, smul_tmul', TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
        smul_eq_mul, map_mul]
    | add w₁ w₂ hw₁ hw₂ => simp only [smul_add, map_add, hw₁, hw₂]
  have hgalM_tmul : ∀ (c : Bcris (p := p)) (m : M₀),
      galM (c ⊗ₜ[BmaxFixedInt (p := p) Γ] m) =
        (Bcris.galActHom (p := p) (toGp g) c) ⊗ₜ[BmaxFixedInt (p := p) Γ] m := by
    intro c m
    apply eComp.injective
    change eComp (eComp.symm (galT (eComp (c ⊗ₜ[BmaxFixedInt (p := p) Γ] m)))) = _
    rw [LinearEquiv.apply_symm_apply,
      show c ⊗ₜ[BmaxFixedInt (p := p) Γ] m = c • ((1 : Bcris (p := p)) ⊗ₜ[BmaxFixedInt (p := p) Γ] m) by
        rw [smul_tmul', smul_eq_mul, mul_one],
      map_smul, hgalT_smul, heComp_gal g m,
      show (Bcris.galActHom (p := p) (toGp g) c) ⊗ₜ[BmaxFixedInt (p := p) Γ] m =
        (Bcris.galActHom (p := p) (toGp g) c) • ((1 : Bcris (p := p)) ⊗ₜ[BmaxFixedInt (p := p) Γ] m) by
        rw [smul_tmul', smul_eq_mul, mul_one],
      map_smul]
  have hsymm : eComp.symm ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] ρ g t) =
      galM (eComp.symm ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] t)) := by
    change _ = eComp.symm (galT (eComp (eComp.symm ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] t))))
    rw [LinearEquiv.apply_symm_apply]
    simp [galT]
  change hM₀.liftToBcrisO
      (TcrisHom.galAction hM₀.toFLModuleO (AcrisPeriodTargetUnram (p := p) Γ) g f)
      (eComp.symm ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] ρ g t)) =
    Bcris.galActHom (p := p) (toGp g) (hM₀.liftToBcrisO f (eComp.symm ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] t)))
  rw [hsymm]
  generalize eComp.symm ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] t) = z
  induction z using TensorProduct.inductionOn with
  | tmul c m =>
    rw [hgalM_tmul]
    change Bcris.galActHom (p := p) (toGp g) c *
        algebraMap (Acris (p := p)) (Bcris (p := p))
          (Acris.galAct (p := p) (toGp g) (asAcrisU (f.toLinearMap m))) =
      Bcris.galActHom (p := p) (toGp g)
        (c * algebraMap (Acris (p := p)) (Bcris (p := p)) (asAcrisU (f.toLinearMap m)))
    rw [map_mul, Bcris.galActHom_algebraMap]
  | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]

/-- Unramified comparison map `T_cris^*(M₀, A_cris) →ₗ[ℤ_[p]] (B_cris ⊗[ℤ_[p]] L)`. -/
def IsStronglyDivisibleO.compToBcrisLatticeO
    {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ_[p] L)
    {ρ : Representation ℤ_[p] Γ L}
    {M₀ : Submodule (BmaxFixedInt (p := p) Γ) (Dcris (p := p) (dualRep ρ))}
    (hM₀ : IsStronglyDivisibleO (p := p) (dualRep ρ) M₀)
    (eComp : (Bcris (p := p) ⊗[BmaxFixedInt (p := p) Γ] (hM₀.toFLModuleO).Carrier) ≃ₗ[Bcris (p := p)]
      (Bcris (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] L)) :
    TcrisHom hM₀.toFLModuleO (AcrisPeriodTargetUnram (p := p) Γ) →ₗ[ℤ_[p]]
      (Bcris (p := p) ⊗[ℤ_[p]] L) where
  toFun f := ∑ i : ι, (hM₀.compToBcrisDualO eComp f (b.dualBasis i)) ⊗ₜ[ℤ_[p]] b i
  map_add' f₁ f₂ := by
    simp only [map_add, LinearMap.add_apply, add_tmul, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [RingHom.id_apply, map_smul, LinearMap.smul_apply, smul_tmul', Finset.smul_sum]

/-- `Γ`-equivariance of `compToBcrisLatticeO`. -/
theorem IsStronglyDivisibleO.compToBcrisLatticeO_galAct
    {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ_[p] L)
    {ρ : Representation ℤ_[p] Γ L}
    {M₀ : Submodule (BmaxFixedInt (p := p) Γ) (Dcris (p := p) (dualRep ρ))}
    (hM₀ : IsStronglyDivisibleO (p := p) (dualRep ρ) M₀)
    (eComp : (Bcris (p := p) ⊗[BmaxFixedInt (p := p) Γ] (hM₀.toFLModuleO).Carrier) ≃ₗ[Bcris (p := p)]
      (Bcris (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] L))
    (heComp_gal : ∀ (g : Γ) (m : M₀),
      TensorProduct.map (Bcris.galActHom (p := p) (toGp g)).toLinearMap (dualRep ρ g)
          (eComp ((1 : Bcris (p := p)) ⊗ₜ[BmaxFixedInt (p := p) Γ] m)) =
        eComp ((1 : Bcris (p := p)) ⊗ₜ[BmaxFixedInt (p := p) Γ] m))
    (g : Γ)
    (f : TcrisHom hM₀.toFLModuleO (AcrisPeriodTargetUnram (p := p) Γ)) :
    hM₀.compToBcrisLatticeO b eComp
        (TcrisHom.galAction hM₀.toFLModuleO (AcrisPeriodTargetUnram (p := p) Γ) g f) =
      TensorProduct.map (Bcris.galActHom (p := p) (toGp g)).toLinearMap (ρ g)
        (hM₀.compToBcrisLatticeO b eComp f) := by
  -- Check both sides have the same coordinates in `b.baseChange Bcris`.
  let bB := b.baseChange (Bcris (p := p))
  apply bB.repr.injective
  ext i
  have hLHS : bB.repr (hM₀.compToBcrisLatticeO b eComp
        (TcrisHom.galAction hM₀.toFLModuleO (AcrisPeriodTargetUnram (p := p) Γ) g f)) i =
      hM₀.compToBcrisDualO eComp
        (TcrisHom.galAction hM₀.toFLModuleO (AcrisPeriodTargetUnram (p := p) Γ) g f) (b.dualBasis i) := by
    change bB.repr (∑ j : ι, _ ⊗ₜ[ℤ_[p]] b j) i = _
    rw [map_sum, Finsupp.finsetSum_apply]
    have hterm : ∀ j : ι,
        bB.repr ((hM₀.compToBcrisDualO eComp
          (TcrisHom.galAction hM₀.toFLModuleO (AcrisPeriodTargetUnram (p := p) Γ) g f) (b.dualBasis j)) ⊗ₜ[ℤ_[p]] b j) i =
        if j = i then hM₀.compToBcrisDualO eComp
          (TcrisHom.galAction hM₀.toFLModuleO (AcrisPeriodTargetUnram (p := p) Γ) g f) (b.dualBasis j) else 0 := by
      intro j
      rw [show (hM₀.compToBcrisDualO eComp _ (b.dualBasis j)) ⊗ₜ[ℤ_[p]] b j =
          (hM₀.compToBcrisDualO eComp _ (b.dualBasis j)) • bB j by
        rw [Module.Basis.baseChange_apply, smul_tmul', smul_eq_mul, mul_one],
        map_smul, Finsupp.smul_apply, smul_eq_mul, bB.repr_self, Finsupp.single_apply]
      split_ifs <;> simp
    simp_rw [hterm]
    simp
  have hRHS : bB.repr (TensorProduct.map (Bcris.galActHom (p := p) (toGp g)).toLinearMap (ρ g)
        (hM₀.compToBcrisLatticeO b eComp f)) i =
      Bcris.galActHom (p := p) (toGp g) (hM₀.compToBcrisDualO eComp f (dualRep ρ g⁻¹ (b.dualBasis i))) := by
    change bB.repr (TensorProduct.map _ _ (∑ j : ι, _ ⊗ₜ[ℤ_[p]] b j)) i = _
    rw [map_sum, map_sum, Finsupp.finsetSum_apply]
    have hdual_expand : dualRep ρ g⁻¹ (b.dualBasis i) =
        ∑ j : ι, (b.repr (ρ g (b j)) i) • b.dualBasis j := by
      apply b.ext; intro k
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        Module.Basis.dualBasis_apply_self]
      have h1 : dualRep ρ g⁻¹ (b.dualBasis i) (b k) = b.dualBasis i (ρ g (b k)) := by
        change b.dualBasis i (ρ (g⁻¹)⁻¹ (b k)) = _; rw [inv_inv]
      rw [h1]
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [← b.sum_repr (ρ g (b k)), map_sum]
      simp [Finsupp.single_apply]
    rw [hdual_expand, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, map_smul, map_smul]
    conv_lhs => rw [← b.sum_repr (ρ g (b j)), tmul_sum, map_sum, Finsupp.finsetSum_apply]
    have hterm : ∀ k : ι,
        bB.repr (Bcris.galActHom (p := p) (toGp g) (hM₀.compToBcrisDualO eComp f (b.dualBasis j)) ⊗ₜ[ℤ_[p]]
          (b.repr (ρ g (b j)) k • b k)) i =
        if k = i then (b.repr (ρ g (b j)) k) •
          Bcris.galActHom (p := p) (toGp g) (hM₀.compToBcrisDualO eComp f (b.dualBasis j)) else 0 := by
      intro k
      rw [TensorProduct.tmul_smul, ← algebraMap_smul (Bcris (p := p)),
        show (Bcris.galActHom (p := p) (toGp g) (hM₀.compToBcrisDualO eComp f (b.dualBasis j))) ⊗ₜ[ℤ_[p]] b k =
            (Bcris.galActHom (p := p) (toGp g) (hM₀.compToBcrisDualO eComp f (b.dualBasis j))) • bB k by
          rw [Module.Basis.baseChange_apply, smul_tmul', smul_eq_mul, mul_one],
        smul_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, bB.repr_self, Finsupp.single_apply]
      split_ifs <;> simp [Algebra.smul_def]
    simp_rw [hterm]
    simp
  rw [hLHS, hRHS]
  have hdual_inv : dualRep ρ g (dualRep ρ g⁻¹ (b.dualBasis i)) = b.dualBasis i := by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
  have hgal := hM₀.compToBcrisDualO_galAct eComp heComp_gal g f (dualRep ρ g⁻¹ (b.dualBasis i))
  rwa [hdual_inv] at hgal

/-- Coordinate extraction `compToVCoordO f i : ℚ_[p]` via `B_max^{φ = 1} ∩ B_dR⁺ = ℚ_[p]`. -/
def compToVCoordO
    {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ_[p] L)
    {ρ : Representation ℤ_[p] Γ L}
    {M₀ : Submodule (BmaxFixedInt (p := p) Γ) (Dcris (p := p) (dualRep ρ))}
    (hM₀ : IsStronglyDivisibleO (p := p) (dualRep ρ) M₀)
    (eComp : (Bcris (p := p) ⊗[BmaxFixedInt (p := p) Γ] (hM₀.toFLModuleO).Carrier) ≃ₗ[Bcris (p := p)]
      (Bcris (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] L))
    (heComp_frob : ∀ m : M₀,
      eComp ((1 : Bcris (p := p)) ⊗ₜ[BmaxFixedInt (p := p) Γ]
          ((hM₀.toFLModuleO).divFrob 0 ⟨m, hM₀.fil_zero m.1 m.2⟩)) =
        TensorProduct.map (Bcris.frob (p := p)).toLinearMap LinearMap.id
          (eComp ((1 : Bcris (p := p)) ⊗ₜ[BmaxFixedInt (p := p) Γ] m)))
    (hfil0 : ∀ (f : TcrisHom hM₀.toFLModuleO (AcrisPeriodTargetUnram (p := p) Γ))
      (i : ι), ∃ x : BdRPlus (p := p),
        algebraMap (BdRPlus (p := p)) (BdR (p := p)) x =
          algebraMap (Bmax (p := p)) (BdR (p := p))
            (Bcris.toBmax (p := p) (hM₀.compToBcrisDualO eComp f (b.dualBasis i))))
    (f : TcrisHom hM₀.toFLModuleO (AcrisPeriodTargetUnram (p := p) Γ))
    (i : ι) : ℚ_[p] :=
  have hfrob : frobEnd (Bcris.toBmax (p := p) (hM₀.compToBcrisDualO eComp f (b.dualBasis i))) =
      Bcris.toBmax (p := p) (hM₀.compToBcrisDualO eComp f (b.dualBasis i)) := by
    rw [← Bcris.toBmax_frob, hM₀.compToBcrisDualO_frob_fixed eComp heComp_frob f (b.dualBasis i)]
  (Bmax.exists_padic_eq_of_frobEnd_fixed_chartFree hfrob (hfil0 f i).choose_spec.symm).choose

lemma compToVCoordO_spec
    {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ_[p] L)
    {ρ : Representation ℤ_[p] Γ L}
    {M₀ : Submodule (BmaxFixedInt (p := p) Γ) (Dcris (p := p) (dualRep ρ))}
    (hM₀ : IsStronglyDivisibleO (p := p) (dualRep ρ) M₀)
    (eComp : (Bcris (p := p) ⊗[BmaxFixedInt (p := p) Γ] (hM₀.toFLModuleO).Carrier) ≃ₗ[Bcris (p := p)]
      (Bcris (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] L))
    (heComp_frob : ∀ m : M₀,
      eComp ((1 : Bcris (p := p)) ⊗ₜ[BmaxFixedInt (p := p) Γ]
          ((hM₀.toFLModuleO).divFrob 0 ⟨m, hM₀.fil_zero m.1 m.2⟩)) =
        TensorProduct.map (Bcris.frob (p := p)).toLinearMap LinearMap.id
          (eComp ((1 : Bcris (p := p)) ⊗ₜ[BmaxFixedInt (p := p) Γ] m)))
    (hfil0 : ∀ (f : TcrisHom hM₀.toFLModuleO (AcrisPeriodTargetUnram (p := p) Γ))
      (i : ι), ∃ x : BdRPlus (p := p),
        algebraMap (BdRPlus (p := p)) (BdR (p := p)) x =
          algebraMap (Bmax (p := p)) (BdR (p := p))
            (Bcris.toBmax (p := p) (hM₀.compToBcrisDualO eComp f (b.dualBasis i))))
    (f : TcrisHom hM₀.toFLModuleO (AcrisPeriodTargetUnram (p := p) Γ))
    (i : ι) :
    algebraMap ℚ_[p] (Bmax (p := p)) (compToVCoordO (p := p) b hM₀ eComp heComp_frob hfil0 f i) =
      Bcris.toBmax (p := p) (hM₀.compToBcrisDualO eComp f (b.dualBasis i)) := by
  have hfrob : frobEnd (Bcris.toBmax (p := p) (hM₀.compToBcrisDualO eComp f (b.dualBasis i))) =
      Bcris.toBmax (p := p) (hM₀.compToBcrisDualO eComp f (b.dualBasis i)) := by
    rw [← Bcris.toBmax_frob, hM₀.compToBcrisDualO_frob_fixed eComp heComp_frob f (b.dualBasis i)]
  exact (Bmax.exists_padic_eq_of_frobEnd_fixed_chartFree hfrob (hfil0 f i).choose_spec.symm).choose_spec

/-- **Unramified Rational Comparison Map `compToVO : T_cris^*(M₀, A_cris) →ₗ[ℤ_[p]] (ℚ_[p] ⊗ L)`**
for arbitrary unramified `f ≥ 1`. -/
def IsStronglyDivisibleO.compToVO
    {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ_[p] L)
    {ρ : Representation ℤ_[p] Γ L}
    {M₀ : Submodule (BmaxFixedInt (p := p) Γ) (Dcris (p := p) (dualRep ρ))}
    (hM₀ : IsStronglyDivisibleO (p := p) (dualRep ρ) M₀)
    (eComp : (Bcris (p := p) ⊗[BmaxFixedInt (p := p) Γ] (hM₀.toFLModuleO).Carrier) ≃ₗ[Bcris (p := p)]
      (Bcris (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] L))
    (heComp_frob : ∀ m : M₀,
      eComp ((1 : Bcris (p := p)) ⊗ₜ[BmaxFixedInt (p := p) Γ]
          ((hM₀.toFLModuleO).divFrob 0 ⟨m, hM₀.fil_zero m.1 m.2⟩)) =
        TensorProduct.map (Bcris.frob (p := p)).toLinearMap LinearMap.id
          (eComp ((1 : Bcris (p := p)) ⊗ₜ[BmaxFixedInt (p := p) Γ] m)))
    (hfil0 : ∀ (f : TcrisHom hM₀.toFLModuleO (AcrisPeriodTargetUnram (p := p) Γ))
      (i : ι), ∃ x : BdRPlus (p := p),
        algebraMap (BdRPlus (p := p)) (BdR (p := p)) x =
          algebraMap (Bmax (p := p)) (BdR (p := p))
            (Bcris.toBmax (p := p) (hM₀.compToBcrisDualO eComp f (b.dualBasis i)))) :
    TcrisHom hM₀.toFLModuleO (AcrisPeriodTargetUnram (p := p) Γ) →ₗ[ℤ_[p]]
      (ℚ_[p] ⊗[ℤ_[p]] L) where
  toFun f := ∑ i : ι, (compToVCoordO (p := p) b hM₀ eComp heComp_frob hfil0 f i) ⊗ₜ[ℤ_[p]] b i
  map_add' f₁ f₂ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← add_tmul]
    congr 1
    apply (algebraMap ℚ_[p] (Bmax (p := p))).injective
    rw [map_add, compToVCoordO_spec, compToVCoordO_spec, compToVCoordO_spec, map_add,
      LinearMap.add_apply, map_add]
  map_smul' c f := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [TensorProduct.smul_tmul']
    congr 1
    apply (algebraMap ℚ_[p] (Bmax (p := p))).injective
    rw [compToVCoordO_spec, Algebra.smul_def, map_mul,
      ← IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Bmax (p := p)),
      compToVCoordO_spec, map_smul, LinearMap.smul_apply, map_smul, Algebra.smul_def]
    simp only [RingHom.id_apply]

lemma IsStronglyDivisibleO.compToVO_toBmax
    {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ_[p] L)
    {ρ : Representation ℤ_[p] Γ L}
    {M₀ : Submodule (BmaxFixedInt (p := p) Γ) (Dcris (p := p) (dualRep ρ))}
    (hM₀ : IsStronglyDivisibleO (p := p) (dualRep ρ) M₀)
    (eComp : (Bcris (p := p) ⊗[BmaxFixedInt (p := p) Γ] (hM₀.toFLModuleO).Carrier) ≃ₗ[Bcris (p := p)]
      (Bcris (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] L))
    (heComp_frob : ∀ m : M₀,
      eComp ((1 : Bcris (p := p)) ⊗ₜ[BmaxFixedInt (p := p) Γ]
          ((hM₀.toFLModuleO).divFrob 0 ⟨m, hM₀.fil_zero m.1 m.2⟩)) =
        TensorProduct.map (Bcris.frob (p := p)).toLinearMap LinearMap.id
          (eComp ((1 : Bcris (p := p)) ⊗ₜ[BmaxFixedInt (p := p) Γ] m)))
    (hfil0 : ∀ (f : TcrisHom hM₀.toFLModuleO (AcrisPeriodTargetUnram (p := p) Γ))
      (i : ι), ∃ x : BdRPlus (p := p),
        algebraMap (BdRPlus (p := p)) (BdR (p := p)) x =
          algebraMap (Bmax (p := p)) (BdR (p := p))
            (Bcris.toBmax (p := p) (hM₀.compToBcrisDualO eComp f (b.dualBasis i))))
    (f : TcrisHom hM₀.toFLModuleO (AcrisPeriodTargetUnram (p := p) Γ)) :
    TensorProduct.map
        (IsScalarTower.toAlgHom ℤ_[p] ℚ_[p] (Bmax (p := p))).toLinearMap
        (LinearMap.id : L →ₗ[ℤ_[p]] L)
        (hM₀.compToVO b eComp heComp_frob hfil0 f) =
      TensorProduct.map (Bcris.toBmax (p := p)).toLinearMap (LinearMap.id : L →ₗ[ℤ_[p]] L)
        (hM₀.compToBcrisLatticeO b eComp f) := by
  change TensorProduct.map _ _ (∑ i : ι, _ ⊗ₜ[ℤ_[p]] b i) =
    TensorProduct.map _ _ (∑ i : ι, (hM₀.compToBcrisDualO eComp f (b.dualBasis i)) ⊗ₜ[ℤ_[p]] b i)
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, IsScalarTower.coe_toAlgHom',
    LinearMap.id_coe, id_eq, compToVCoordO_spec]

/-- **Injectivity of `compToVO`** (via restriction of scalars to `ℤ_[p]` and
`TcrisHom.eq_zero_of_toBdRPlus_eq_zero`). -/
theorem IsStronglyDivisibleO.compToVO_injective
    {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ_[p] L)
    {ρ : Representation ℤ_[p] Γ L}
    {M₀ : Submodule (BmaxFixedInt (p := p) Γ) (Dcris (p := p) (dualRep ρ))}
    (hM₀ : IsStronglyDivisibleO (p := p) (dualRep ρ) M₀)
    (eComp : (Bcris (p := p) ⊗[BmaxFixedInt (p := p) Γ] (hM₀.toFLModuleO).Carrier) ≃ₗ[Bcris (p := p)]
      (Bcris (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] L))
    (heComp_frob : ∀ m : M₀,
      eComp ((1 : Bcris (p := p)) ⊗ₜ[BmaxFixedInt (p := p) Γ]
          ((hM₀.toFLModuleO).divFrob 0 ⟨m, hM₀.fil_zero m.1 m.2⟩)) =
        TensorProduct.map (Bcris.frob (p := p)).toLinearMap LinearMap.id
          (eComp ((1 : Bcris (p := p)) ⊗ₜ[BmaxFixedInt (p := p) Γ] m)))
    (hfil0 : ∀ (f : TcrisHom hM₀.toFLModuleO (AcrisPeriodTargetUnram (p := p) Γ))
      (i : ι), ∃ x : BdRPlus (p := p),
        algebraMap (BdRPlus (p := p)) (BdR (p := p)) x =
          algebraMap (Bmax (p := p)) (BdR (p := p))
            (Bcris.toBmax (p := p) (hM₀.compToBcrisDualO eComp f (b.dualBasis i)))) :
    Function.Injective (hM₀.compToVO b eComp heComp_frob hfil0) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  let bQ := b.baseChange ℚ_[p]
  have hcoord0 : ∀ i : ι,
      Bcris.toBmax (p := p) (hM₀.compToBcrisDualO eComp f (b.dualBasis i)) = 0 := by
    intro i
    rw [← compToVCoordO_spec b hM₀ eComp heComp_frob hfil0 f i]
    have hq0 : compToVCoordO (p := p) b hM₀ eComp heComp_frob hfil0 f i = 0 := by
      have hrepr := congrArg (fun v => bQ.repr v i) hf
      rw [map_zero, Finsupp.zero_apply] at hrepr
      change bQ.repr (∑ j : ι, (compToVCoordO (p := p) b hM₀ eComp heComp_frob hfil0 f j) ⊗ₜ[ℤ_[p]] b j) i = 0 at hrepr
      rw [map_sum, Finsupp.finsetSum_apply] at hrepr
      have hterm : ∀ j : ι,
          bQ.repr ((compToVCoordO (p := p) b hM₀ eComp heComp_frob hfil0 f j) ⊗ₜ[ℤ_[p]] b j) i =
          if j = i then compToVCoordO (p := p) b hM₀ eComp heComp_frob hfil0 f j else 0 := by
        intro j
        have h1 : (compToVCoordO (p := p) b hM₀ eComp heComp_frob hfil0 f j) ⊗ₜ[ℤ_[p]] b j =
            (compToVCoordO (p := p) b hM₀ eComp heComp_frob hfil0 f j) • bQ j := by
          rw [Module.Basis.baseChange_apply, smul_tmul', smul_eq_mul, mul_one]
        rw [h1, map_smul, Finsupp.smul_apply, smul_eq_mul, bQ.repr_self, Finsupp.single_apply]
        split_ifs <;> simp
      simp_rw [hterm] at hrepr
      simpa using hrepr
    rw [hq0, map_zero]
  have hdual0 : ∀ φ : Module.Dual ℤ_[p] L,
      Bcris.toBmax (p := p) (hM₀.compToBcrisDualO eComp f φ) = 0 := by
    intro φ
    rw [← b.dualBasis.sum_repr φ, map_sum, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul, map_smul, hcoord0 i, smul_zero]
  have hlift_bmax : ∀ z : Bcris (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] L,
      Bcris.toBmax (p := p) (hM₀.liftToBcrisO f (eComp.symm z)) = 0 := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul c φ =>
      have h1 : c ⊗ₜ[ℤ_[p]] φ = c • ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] φ) := by
        rw [smul_tmul', smul_eq_mul, mul_one]
      rw [h1, map_smul, map_smul, smul_eq_mul, map_mul]
      have h2 : hM₀.liftToBcrisO f (eComp.symm ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] φ)) =
          hM₀.compToBcrisDualO eComp f φ := rfl
      rw [h2, hdual0 φ, mul_zero]
    | add z₁ z₂ hz₁ hz₂ => rw [map_add, map_add, map_add, hz₁, hz₂, add_zero]
  -- Restrict `f` to `ℤ_[p]` via `FLModule.restrictScalars` and apply `TcrisHom.eq_zero_of_toBdRPlus_eq_zero`.
  let hcomm_frob : ∀ r : ℤ_[p],
      algebraMap ℤ_[p] (BmaxFixedInt (p := p) Γ) (RingHom.id ℤ_[p] r) =
        BmaxFixedInt.frobHom (p := p) Γ (algebraMap ℤ_[p] (BmaxFixedInt (p := p) Γ) r) :=
    fun r => ((BmaxFixedInt.frobEquiv (p := p) Γ).commutes r).symm
  let hsurj_frob : Function.Surjective (BmaxFixedInt.frobHom (p := p) Γ) :=
    (BmaxFixedInt.frobEquiv (p := p) Γ).surjective
  let Mres : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p :=
    hM₀.toFLModuleO.restrictScalars (algebraMap ℤ_[p] (BmaxFixedInt (p := p) Γ)) hcomm_frob hsurj_frob
  let fres : TcrisHom Mres ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))) :=
    { toLinearMap :=
        { toFun := fun m => asAcrisU (f.toLinearMap m)
          map_add' := fun m₁ m₂ => LinearMap.map_add f.toLinearMap m₁ m₂
          map_smul' := fun c m => by
            let m' : (hM₀.toFLModuleO).Carrier := m
            change asAcrisU (f.toLinearMap (algebraMap ℤ_[p] (BmaxFixedInt (p := p) Γ) c • m')) =
              c • asAcrisU (f.toLinearMap m')
            rw [LinearMap.map_smul]
            change BmaxFixedInt.toAcris (p := p) Γ (algebraMap ℤ_[p] (BmaxFixedInt (p := p) Γ) c) *
                asAcrisU (f.toLinearMap m') = c • asAcrisU (f.toLinearMap m')
            rw [(BmaxFixedInt.toAcris (p := p) Γ).commutes c, Algebra.smul_def] }
      map_fil := fun r hr => by
        rintro _ ⟨m, hm, rfl⟩
        exact f.map_fil r hr ⟨m, hm, rfl⟩
      comm_divFrob := fun r hr x => f.comm_divFrob r hr ⟨x.1, x.2⟩ }
  have hfres0 : fres = 0 := by
    apply TcrisHom.eq_zero_of_toBdRPlus_eq_zero fres
    intro m
    let m' : (hM₀.toFLModuleO).Carrier := m
    have hbmax : Acris.toBmax (p := p) (asAcrisU (f.toLinearMap m')) = 0 := by
      have hm := hlift_bmax (eComp ((1 : Bcris (p := p)) ⊗ₜ[BmaxFixedInt (p := p) Γ] m'))
      rw [LinearEquiv.symm_apply_apply] at hm
      change Bcris.toBmax (p := p) ((1 : Bcris (p := p)) *
          algebraMap (Acris (p := p)) (Bcris (p := p)) (asAcrisU (f.toLinearMap m'))) = 0 at hm
      rw [one_mul, Bcris.toBmax_algebraMap_eq_toBmax] at hm
      exact hm
    apply IsFractionRing.injective (BdRPlus (p := p)) (BdR (p := p))
    rw [map_zero]
    change algebraMap (BdRPlus (p := p)) (BdR (p := p))
        (algebraMap (BPlus (p := p)) (BdRPlus (p := p)) (Acris.toBPlus (asAcrisU (f.toLinearMap m')))) = 0
    rw [← IsScalarTower.algebraMap_apply (BPlus (p := p)) (BdRPlus (p := p)) (BdR (p := p)),
      IsScalarTower.algebraMap_apply (BPlus (p := p)) (Bmax (p := p)) (BdR (p := p))]
    change algebraMap (Bmax (p := p)) (BdR (p := p)) (Acris.toBmax (p := p) (asAcrisU (f.toLinearMap m'))) = 0
    rw [hbmax, map_zero]
  exact TcrisHom.ext fun m => congrArg (fun (g : TcrisHom Mres _) => g.toLinearMap m) hfres0

/-- `Γ`-equivariance of `compToVO`. -/
theorem IsStronglyDivisibleO.compToVO_galAct
    {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ_[p] L)
    {ρ : Representation ℤ_[p] Γ L}
    {M₀ : Submodule (BmaxFixedInt (p := p) Γ) (Dcris (p := p) (dualRep ρ))}
    (hM₀ : IsStronglyDivisibleO (p := p) (dualRep ρ) M₀)
    (eComp : (Bcris (p := p) ⊗[BmaxFixedInt (p := p) Γ] (hM₀.toFLModuleO).Carrier) ≃ₗ[Bcris (p := p)]
      (Bcris (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] L))
    (heComp_gal : ∀ (g : Γ) (m : M₀),
      TensorProduct.map (Bcris.galActHom (p := p) (toGp g)).toLinearMap (dualRep ρ g)
          (eComp ((1 : Bcris (p := p)) ⊗ₜ[BmaxFixedInt (p := p) Γ] m)) =
        eComp ((1 : Bcris (p := p)) ⊗ₜ[BmaxFixedInt (p := p) Γ] m))
    (heComp_frob : ∀ m : M₀,
      eComp ((1 : Bcris (p := p)) ⊗ₜ[BmaxFixedInt (p := p) Γ]
          ((hM₀.toFLModuleO).divFrob 0 ⟨m, hM₀.fil_zero m.1 m.2⟩)) =
        TensorProduct.map (Bcris.frob (p := p)).toLinearMap LinearMap.id
          (eComp ((1 : Bcris (p := p)) ⊗ₜ[BmaxFixedInt (p := p) Γ] m)))
    (hfil0 : ∀ (f : TcrisHom hM₀.toFLModuleO (AcrisPeriodTargetUnram (p := p) Γ))
      (i : ι), ∃ x : BdRPlus (p := p),
        algebraMap (BdRPlus (p := p)) (BdR (p := p)) x =
          algebraMap (Bmax (p := p)) (BdR (p := p))
            (Bcris.toBmax (p := p) (hM₀.compToBcrisDualO eComp f (b.dualBasis i))))
    (g : Γ)
    (f : TcrisHom hM₀.toFLModuleO (AcrisPeriodTargetUnram (p := p) Γ)) :
    hM₀.compToVO b eComp heComp_frob hfil0
        (TcrisHom.galAction hM₀.toFLModuleO (AcrisPeriodTargetUnram (p := p) Γ) g f) =
      rationalRep (p := p) ρ g (hM₀.compToVO b eComp heComp_frob hfil0 f) := by
  have htoBmax_inj : Function.Injective
      (TensorProduct.map
        (IsScalarTower.toAlgHom ℤ_[p] ℚ_[p] (Bmax (p := p))).toLinearMap
        (LinearMap.id : L →ₗ[ℤ_[p]] L)) := by
    let bQ := b.baseChange ℚ_[p]
    let bB := b.baseChange (Bmax (p := p))
    intro v₁ v₂ h12
    apply bQ.repr.injective
    ext i
    apply (algebraMap ℚ_[p] (Bmax (p := p))).injective
    have hcoord : ∀ v : ℚ_[p] ⊗[ℤ_[p]] L,
        bB.repr (TensorProduct.map
          (IsScalarTower.toAlgHom ℤ_[p] ℚ_[p] (Bmax (p := p))).toLinearMap
          (LinearMap.id : L →ₗ[ℤ_[p]] L) v) i =
        algebraMap ℚ_[p] (Bmax (p := p)) (bQ.repr v i) := by
      intro v
      conv_lhs => rw [← bQ.sum_repr v, map_sum, map_sum, Finsupp.finsetSum_apply]
      have hterm : ∀ j : ι,
          bB.repr (TensorProduct.map
            (IsScalarTower.toAlgHom ℤ_[p] ℚ_[p] (Bmax (p := p))).toLinearMap
            (LinearMap.id : L →ₗ[ℤ_[p]] L) (bQ.repr v j • bQ j)) i =
          if j = i then algebraMap ℚ_[p] (Bmax (p := p)) (bQ.repr v j) else 0 := by
        intro j
        have h1 : TensorProduct.map
            (IsScalarTower.toAlgHom ℤ_[p] ℚ_[p] (Bmax (p := p))).toLinearMap
            (LinearMap.id : L →ₗ[ℤ_[p]] L) (bQ.repr v j • bQ j) =
            (algebraMap ℚ_[p] (Bmax (p := p)) (bQ.repr v j)) • bB j := by
          simp [bQ, bB, Module.Basis.baseChange_apply, smul_tmul', Algebra.smul_def]
        rw [h1, map_smul, Finsupp.smul_apply, smul_eq_mul, bB.repr_self, Finsupp.single_apply]
        split_ifs <;> simp
      simp_rw [hterm]
      simp
    rw [← hcoord v₁, ← hcoord v₂, h12]
  apply htoBmax_inj
  rw [hM₀.compToVO_toBmax b eComp heComp_frob hfil0,
    hM₀.compToBcrisLatticeO_galAct b eComp heComp_gal g f]
  have hcomm_Bcris : ∀ z : Bcris (p := p) ⊗[ℤ_[p]] L,
      TensorProduct.map (Bcris.toBmax (p := p)).toLinearMap (LinearMap.id : L →ₗ[ℤ_[p]] L)
          (TensorProduct.map (Bcris.galActHom (p := p) (toGp g)).toLinearMap (ρ g) z) =
        tensorAction (Bmax (p := p)) (toGp g) (ρ g)
          (TensorProduct.map (Bcris.toBmax (p := p)).toLinearMap (LinearMap.id : L →ₗ[ℤ_[p]] L) z) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul c ℓ =>
      simp only [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, LinearMap.id_coe, id_eq,
        tensorAction, DistribSMul.toLinearMap_apply, LinearMap.restrictScalars_apply]
      congr 1
      have hring : ((Bcris.toBmax (p := p)).comp (Bcris.galActHom (p := p) (toGp g))).toRingHom =
          ((MulSemiringAction.toRingHom (Gp p) (Bmax (p := p)) (toGp g)).comp
            (Bcris.toBmax (p := p)).toRingHom) := by
        refine IsLocalization.ringHom_ext (Submonoid.powers (Acris.tPeriod (p := p)))
          (RingHom.ext fun a => ?_)
        change Bcris.toBmax (Bcris.galActHom (toGp g) (algebraMap (Acris (p := p)) (Bcris (p := p)) a)) =
          toGp g • Bcris.toBmax (algebraMap (Acris (p := p)) (Bcris (p := p)) a)
        rw [Bcris.galActHom_algebraMap, Bcris.toBmax_algebraMap_eq_toBmax,
          Bcris.toBmax_algebraMap_eq_toBmax, Acris.toBmax_galAct]
      exact DFunLike.congr_fun hring c
    | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]
  rw [hcomm_Bcris, ← hM₀.compToVO_toBmax b eComp heComp_frob hfil0]
  generalize hM₀.compToVO b eComp heComp_frob hfil0 f = v
  induction v using TensorProduct.inductionOn with
  | tmul q ℓ =>
    simp only [tensorAction, rationalRep, TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
      IsScalarTower.coe_toAlgHom', LinearMap.id_coe, id_eq, DistribSMul.toLinearMap_apply,
      LinearMap.restrictScalars_apply]
    congr 1
    exact (algebraMap ℚ_[p] (BmaxFixed (p := p) Γ) q).2 g
  | add v₁ v₂ hv₁ hv₂ => simp only [map_add, hv₁, hv₂]

/-- **Unramified Initial Integral Lattice `L₀ := im(compToVO) ⊂ V = ℚ_[p] ⊗ L`** (`f ≥ 1`). -/
def IsStronglyDivisibleO.initialLatticeO
    {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ_[p] L)
    {ρ : Representation ℤ_[p] Γ L}
    {M₀ : Submodule (BmaxFixedInt (p := p) Γ) (Dcris (p := p) (dualRep ρ))}
    (hM₀ : IsStronglyDivisibleO (p := p) (dualRep ρ) M₀)
    (eComp : (Bcris (p := p) ⊗[BmaxFixedInt (p := p) Γ] (hM₀.toFLModuleO).Carrier) ≃ₗ[Bcris (p := p)]
      (Bcris (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] L))
    (heComp_frob : ∀ m : M₀,
      eComp ((1 : Bcris (p := p)) ⊗ₜ[BmaxFixedInt (p := p) Γ]
          ((hM₀.toFLModuleO).divFrob 0 ⟨m, hM₀.fil_zero m.1 m.2⟩)) =
        TensorProduct.map (Bcris.frob (p := p)).toLinearMap LinearMap.id
          (eComp ((1 : Bcris (p := p)) ⊗ₜ[BmaxFixedInt (p := p) Γ] m)))
    (hfil0 : ∀ (f : TcrisHom hM₀.toFLModuleO (AcrisPeriodTargetUnram (p := p) Γ))
      (i : ι), ∃ x : BdRPlus (p := p),
        algebraMap (BdRPlus (p := p)) (BdR (p := p)) x =
          algebraMap (Bmax (p := p)) (BdR (p := p))
            (Bcris.toBmax (p := p) (hM₀.compToBcrisDualO eComp f (b.dualBasis i)))) :
    Submodule ℤ_[p] (ℚ_[p] ⊗[ℤ_[p]] L) :=
  LinearMap.range (hM₀.compToVO b eComp heComp_frob hfil0)

/-- `Γ`-stability of `initialLatticeO`. -/
theorem IsStronglyDivisibleO.initialLatticeO_gal_stable
    {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ_[p] L)
    {ρ : Representation ℤ_[p] Γ L}
    {M₀ : Submodule (BmaxFixedInt (p := p) Γ) (Dcris (p := p) (dualRep ρ))}
    (hM₀ : IsStronglyDivisibleO (p := p) (dualRep ρ) M₀)
    (eComp : (Bcris (p := p) ⊗[BmaxFixedInt (p := p) Γ] (hM₀.toFLModuleO).Carrier) ≃ₗ[Bcris (p := p)]
      (Bcris (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] L))
    (heComp_gal : ∀ (g : Γ) (m : M₀),
      TensorProduct.map (Bcris.galActHom (p := p) (toGp g)).toLinearMap (dualRep ρ g)
          (eComp ((1 : Bcris (p := p)) ⊗ₜ[BmaxFixedInt (p := p) Γ] m)) =
        eComp ((1 : Bcris (p := p)) ⊗ₜ[BmaxFixedInt (p := p) Γ] m))
    (heComp_frob : ∀ m : M₀,
      eComp ((1 : Bcris (p := p)) ⊗ₜ[BmaxFixedInt (p := p) Γ]
          ((hM₀.toFLModuleO).divFrob 0 ⟨m, hM₀.fil_zero m.1 m.2⟩)) =
        TensorProduct.map (Bcris.frob (p := p)).toLinearMap LinearMap.id
          (eComp ((1 : Bcris (p := p)) ⊗ₜ[BmaxFixedInt (p := p) Γ] m)))
    (hfil0 : ∀ (f : TcrisHom hM₀.toFLModuleO (AcrisPeriodTargetUnram (p := p) Γ))
      (i : ι), ∃ x : BdRPlus (p := p),
        algebraMap (BdRPlus (p := p)) (BdR (p := p)) x =
          algebraMap (Bmax (p := p)) (BdR (p := p))
            (Bcris.toBmax (p := p) (hM₀.compToBcrisDualO eComp f (b.dualBasis i))))
    (g : Γ) (v : ℚ_[p] ⊗[ℤ_[p]] L)
    (hv : v ∈ hM₀.initialLatticeO b eComp heComp_frob hfil0) :
    rationalRep (p := p) ρ g v ∈ hM₀.initialLatticeO b eComp heComp_frob hfil0 := by
  rcases hv with ⟨f, rfl⟩
  exact ⟨TcrisHom.galAction _ _ g f, hM₀.compToVO_galAct b eComp heComp_gal heComp_frob hfil0 g f⟩

/-- Canonical `Γ`-equivariant `ℤ_[p]`-linear isomorphism `T_cris^*(M₀, A_cris) ≃ₗ[ℤ_[p]] L₀`. -/
def IsStronglyDivisibleO.initialLatticeEquivO
    {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ_[p] L)
    {ρ : Representation ℤ_[p] Γ L}
    {M₀ : Submodule (BmaxFixedInt (p := p) Γ) (Dcris (p := p) (dualRep ρ))}
    (hM₀ : IsStronglyDivisibleO (p := p) (dualRep ρ) M₀)
    (eComp : (Bcris (p := p) ⊗[BmaxFixedInt (p := p) Γ] (hM₀.toFLModuleO).Carrier) ≃ₗ[Bcris (p := p)]
      (Bcris (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] L))
    (heComp_frob : ∀ m : M₀,
      eComp ((1 : Bcris (p := p)) ⊗ₜ[BmaxFixedInt (p := p) Γ]
          ((hM₀.toFLModuleO).divFrob 0 ⟨m, hM₀.fil_zero m.1 m.2⟩)) =
        TensorProduct.map (Bcris.frob (p := p)).toLinearMap LinearMap.id
          (eComp ((1 : Bcris (p := p)) ⊗ₜ[BmaxFixedInt (p := p) Γ] m)))
    (hfil0 : ∀ (f : TcrisHom hM₀.toFLModuleO (AcrisPeriodTargetUnram (p := p) Γ))
      (i : ι), ∃ x : BdRPlus (p := p),
        algebraMap (BdRPlus (p := p)) (BdR (p := p)) x =
          algebraMap (Bmax (p := p)) (BdR (p := p))
            (Bcris.toBmax (p := p) (hM₀.compToBcrisDualO eComp f (b.dualBasis i)))) :
    TcrisHom hM₀.toFLModuleO (AcrisPeriodTargetUnram (p := p) Γ) ≃ₗ[ℤ_[p]]
      hM₀.initialLatticeO b eComp heComp_frob hfil0 :=
  LinearEquiv.ofInjective (hM₀.compToVO b eComp heComp_frob hfil0)
    (hM₀.compToVO_injective b eComp heComp_frob hfil0)

/-- Helper: clearing denominators in `ℚ_[p]` for a finite family. -/
private lemma exists_pow_p_mul_mem_zp_unram (q : ℚ_[p]) :
    ∃ (k : ℕ) (z : ℤ_[p]), ((p : ℚ_[p]) ^ k) * q = (z : ℚ_[p]) := by
  by_cases hq : q = 0
  · exact ⟨0, 0, by simp [hq]⟩
  · let k : ℕ := (-q.valuation).toNat
    have hnorm : ‖((p : ℚ_[p]) ^ k) * q‖ ≤ 1 := by
      rw [norm_mul, norm_pow, Padic.norm_p, Padic.norm_eq_zpow_neg_valuation hq,
        inv_pow, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero)]
      have hle : (-(k : ℤ) + -q.valuation) ≤ 0 := by omega
      exact zpow_le_one_of_nonpos₀ (by exact_mod_cast hp.out.one_le) hle
    exact ⟨k, ⟨((p : ℚ_[p]) ^ k) * q, hnorm⟩, rfl⟩

/-- **Unramified Initial Integral Lattice Realization (`f ≥ 1`, no `hsurj`)**:
Given `IsCrystalline (dualRep ρ)`, `IsUnramifiedBase Γ` (arbitrary finite residue degree `f ≥ 1`),
a full finitely generated strongly divisible `𝒪_{K₀}`-lattice `M₀ ⊂ D_cris(dualRep ρ)`, and a
`ℤ_[p]`-basis `bT : Module.Basis (Fin d) ℤ_[p] (TcrisHom hM₀.toFLModuleO (AcrisPeriodTargetUnram Γ))`
(with `d = Fintype.card ι`), constructs:
- the full-rank `Γ`-stable initial lattice `L₀ ⊂ ℚ_[p] ⊗ L`, and
- the `Γ`-equivariant `ℤ_[p]`-linear isomorphism
  `evalL : L₀ ≃ₗ[ℤ_[p]] TcrisHom hM₀.toFLModuleO (AcrisPeriodTargetUnram Γ)`. -/
theorem initialLattice_unramified_realization_of_isCrystalline
    {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ_[p] L)
    {ρ : Representation ℤ_[p] Γ L}
    (hcris : IsCrystalline (p := p) (dualRep ρ))
    (hunram : IsUnramifiedBase (p := p) Γ)
    {M₀ : Submodule (BmaxFixedInt (p := p) Γ) (Dcris (p := p) (dualRep ρ))}
    (hM₀ : IsStronglyDivisibleO (p := p) (dualRep ρ) M₀)
    (hM₀_fg : M₀.FG)
    (hM₀_full : ∀ x : Dcris (p := p) (dualRep ρ), ∃ k : ℕ, ((p : ℚ_[p]) ^ k) • x ∈ M₀)
    {d : ℕ} (hd : d = Fintype.card ι)
    (bT : Module.Basis (Fin d) ℤ_[p]
      (TcrisHom hM₀.toFLModuleO (AcrisPeriodTargetUnram (p := p) Γ))) :
    let eComp := hM₀.bcrisCompEquiv_of_isCrystalline b.dualBasis hcris hunram hM₀_fg hM₀_full
    let heComp_gal := hM₀.bcrisCompEquiv_gal_one_tmul b.dualBasis hcris hunram hM₀_fg hM₀_full
    let heComp_frob := hM₀.bcrisCompEquiv_frob_one_tmul b.dualBasis hcris hunram hM₀_fg hM₀_full
    let hfil0 := fun f i =>
      hM₀.bcrisCompEquiv_compToBcrisDualO_mem_BdRPlus b.dualBasis hcris hunram hM₀_fg hM₀_full
        f (b.dualBasis i)
    let L₀ := hM₀.initialLatticeO b eComp heComp_frob hfil0
    let hL₀_gal := hM₀.initialLatticeO_gal_stable b eComp heComp_gal heComp_frob hfil0
    let ρ₀ := sublatticeRep (rationalRep (p := p) ρ) L₀ hL₀_gal
    ∃ (evalL : L₀ ≃ₗ[ℤ_[p]] TcrisHom hM₀.toFLModuleO (AcrisPeriodTargetUnram (p := p) Γ)),
      (∀ (g : Γ) (ℓ₀ : L₀), evalL (ρ₀ g ℓ₀) =
        TcrisHom.galAction hM₀.toFLModuleO (AcrisPeriodTargetUnram (p := p) Γ) g (evalL ℓ₀)) ∧
      (∀ (v : ℚ_[p] ⊗[ℤ_[p]] L), ∃ k : ℕ, ((p : ℚ_[p]) ^ k) • v ∈ L₀) ∧
      (hM₀.toFLModuleO).toFilteredModule.IsSaturated := by
  intro eComp heComp_gal heComp_frob hfil0 L₀ hL₀_gal ρ₀
  let eInit := hM₀.initialLatticeEquivO b eComp heComp_frob hfil0
  refine ⟨eInit.symm, ?_, ?_, hM₀.isSaturatedO⟩
  · intro g ℓ₀
    apply eInit.injective
    apply Subtype.ext
    rw [LinearEquiv.apply_symm_apply]
    change (ρ₀ g ℓ₀).1 =
      hM₀.compToVO b eComp heComp_frob hfil0
        (TcrisHom.galAction hM₀.toFLModuleO (AcrisPeriodTargetUnram (p := p) Γ) g (eInit.symm ℓ₀))
    rw [hM₀.compToVO_galAct b eComp heComp_gal heComp_frob hfil0]
    have hEq : hM₀.compToVO b eComp heComp_frob hfil0 (eInit.symm ℓ₀) = ℓ₀.1 :=
      congrArg Subtype.val (eInit.apply_symm_apply ℓ₀)
    rw [hEq]; rfl
  · -- Full-rank: `bT.map eInit` yields `d = finrank ℚ_[p] (ℚ_[p] ⊗ L)` linearly independent vectors.
    by_cases hd0 : d = 0
    · intro v
      have hcard0 : Fintype.card ι = 0 := by omega
      have _ : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard0
      let bV : Module.Basis ι ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] L) := b.baseChange ℚ_[p]
      have hv0 : v = 0 := by
        rw [← bV.sum_repr v]
        exact Finset.sum_eq_zero fun i _ => IsEmpty.elim ‹IsEmpty ι› i
      exact ⟨0, by rw [hv0, smul_zero]; exact L₀.zero_mem⟩
    have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd0⟩⟩
    let bL₀ : Module.Basis (Fin d) ℤ_[p] L₀ := bT.map eInit
    have hindep : LinearIndependent ℚ_[p] (fun j : Fin d => (bL₀ j).1) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      choose k z hkz using fun j : Fin d => exists_pow_p_mul_mem_zp_unram (p := p) (c j)
      let K : ℕ := Finset.univ.sup k
      have hsum : ∑ j : Fin d, (((p : ℤ_[p]) ^ (K - k j) * z j) • bL₀ j) = 0 := by
        apply Subtype.ext
        rw [AddSubmonoidClass.coe_finsetSum, ZeroMemClass.coe_zero]
        have hscale : ∑ j : Fin d, (((p : ℤ_[p]) ^ (K - k j) * z j) • bL₀ j).1 =
            ((p : ℚ_[p]) ^ K) • ∑ j : Fin d, c j • (bL₀ j).1 := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hle : k j ≤ K := Finset.le_sup (f := k) (Finset.mem_univ j)
          change (((p : ℤ_[p]) ^ (K - k j) * z j) • (bL₀ j).1) = _
          rw [← algebraMap_smul ℚ_[p], smul_smul]
          congr 1
          calc algebraMap ℤ_[p] ℚ_[p] ((p : ℤ_[p]) ^ (K - k j) * z j)
              = (p : ℚ_[p]) ^ (K - k j) * (z j : ℚ_[p]) := by simp
            _ = (p : ℚ_[p]) ^ (K - k j) * ((p : ℚ_[p]) ^ (k j) * c j) := by rw [← hkz j]
            _ = (p : ℚ_[p]) ^ K * c j := by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
        rw [hscale, hc, smul_zero]
      have hz0 := Fintype.linearIndependent_iff.mp bL₀.linearIndependent _ hsum
      intro j
      have hle : k j ≤ K := Finset.le_sup (f := k) (Finset.mem_univ j)
      have hmul0 : (p : ℚ_[p]) ^ K * c j = 0 := by
        calc (p : ℚ_[p]) ^ K * c j
            = (p : ℚ_[p]) ^ (K - k j) * ((p : ℚ_[p]) ^ (k j) * c j) := by
              rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
          _ = (p : ℚ_[p]) ^ (K - k j) * (z j : ℚ_[p]) := by rw [hkz j]
          _ = algebraMap ℤ_[p] ℚ_[p] ((p : ℤ_[p]) ^ (K - k j) * z j) := by simp
          _ = 0 := by rw [hz0 j, map_zero]
      exact (mul_eq_zero.mp hmul0).resolve_left
        (pow_ne_zero K (Nat.cast_ne_zero.mpr hp.out.ne_zero))
    let bV : Module.Basis ι ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] L) := b.baseChange ℚ_[p]
    have _ : FiniteDimensional ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] L) := Module.Finite.of_basis bV
    have hcard_eq : Fintype.card (Fin d) = Module.finrank ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] L) := by
      rw [Fintype.card_fin, hd, Module.finrank_eq_card_basis bV]
    let bQ : Module.Basis (Fin d) ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] L) :=
      basisOfLinearIndependentOfCardEqFinrank hindep hcard_eq
    intro v
    choose k z hkz using fun j : Fin d => exists_pow_p_mul_mem_zp_unram (p := p) (bQ.repr v j)
    let K : ℕ := Finset.univ.sup k
    refine ⟨K, ?_⟩
    have hv_eq : ((p : ℚ_[p]) ^ K) • v =
        ∑ j : Fin d, (((p : ℤ_[p]) ^ (K - k j) * z j) • (bL₀ j).1) := by
      conv_lhs => rw [← bQ.sum_repr v, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hle : k j ≤ K := Finset.le_sup (f := k) (Finset.mem_univ j)
      rw [smul_smul, ← algebraMap_smul ℚ_[p] ((p : ℤ_[p]) ^ (K - k j) * z j),
        show bQ j = (bL₀ j).1 from congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hindep hcard_eq) j]
      congr 1
      calc (p : ℚ_[p]) ^ K * bQ.repr v j
          = (p : ℚ_[p]) ^ (K - k j) * ((p : ℚ_[p]) ^ (k j) * bQ.repr v j) := by
            rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
        _ = (p : ℚ_[p]) ^ (K - k j) * (z j : ℚ_[p]) := by rw [hkz j]
        _ = algebraMap ℤ_[p] ℚ_[p] ((p : ℤ_[p]) ^ (K - k j) * z j) := by simp
    rw [hv_eq]
    exact Submodule.sum_mem L₀ fun j _ => L₀.smul_mem _ (bL₀ j).2

end UnramifiedInitialLattice

end WittAndInitialLattice

end New.Congruences.FontaineLaffaille
