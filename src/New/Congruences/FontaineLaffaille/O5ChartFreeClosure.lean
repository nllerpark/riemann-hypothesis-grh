/-
Copyright (c) 2026 Park Junhu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Park Junhu
-/
import New.Congruences.FontaineLaffaille.FontaineWeakAdmissibility
import New.Congruences.FontaineLaffaille.O5ChartFreeFixedRatios
import New.Congruences.FontaineLaffaille.O3FiniteLevelRealization
import New.Congruences.FontaineLaffaille.O4CrystallineComparison

/-!
# Chart-Free Fixed Ratios (`IsUnramifiedBase` for `f ≥ 1`, Exact Residue Degree `f`, and Chart-Free Crystalline-to-Initial-Lattice Realization)

This module uses no Kummer charts. It contains:

1. **Bridging `O5ChartFree.IsUnramifiedBaseCF` ↔ `FontaineWeakAdmissibility.IsUnramifiedBase`**:
   - Proves `BmaxFixed.algEquivCF` and `isUnramifiedBase_iff_isUnramifiedBaseCF`.
   - Proves `FontaineWeakAdmissibility.Dcris.isWeaklyAdmissible_of_isCrystalline` and
     `Dcris.exists_isStronglyDivisible_of_isCrystalline` for all unramified local fields of arbitrary
     residue degree `f : ℕ+` (including `f > 1`), in particular for `O5ChartFree.unramifiedSubgroup p f`.

2. **Chart-Free `BmaxFixed` Equivalence & Exact Residue-Degree Theorem**:
   - Proves `BmaxFixed.algEquivUnramifiedField`:
     `BmaxFixed (unramifiedSubgroup p f) ≃ₐ[ℚ_[p]] unramifiedField p f = ℚ_[p](μ_{p^f - 1})`.
   - Proves `BmaxFixed.orderOf_frobEquiv_unramifiedSubgroup` (`orderOf φ = f`) and
     `BmaxFixed.finrank_unramifiedSubgroup` (`Module.finrank ℚ_[p] (BmaxFixed (unramifiedSubgroup p f)) = f`),
     and consequently `unramifiedField.finrank_eq` (`[ℚ_[p](μ_{p^f - 1}) : ℚ_[p]] = f`),
     without Kummer charts.

3. **Chart-Free Crystalline-to-Initial-Lattice Realization**:
   - Combines `FontaineWeakAdmissibility` + `LaffailleBoundedness` + `O4CrystallineComparison` +
     `O3FiniteLevelRealization` into `chartFree_initialLattice_realization_of_isCrystalline`:
     for any finite free `ℤ_[p]`-lattice `L` of arbitrary rank with `IsCrystalline (dualRep ρ)`
     (weights in `[0, p - 2]`, surjective `toGp`), constructs a strongly divisible lattice
     `M₀ ⊂ D_cris(L^∨)`, a full-rank `Γ`-stable initial lattice `L₀ ⊂ ℚ_[p] ⊗ L`, a transported
     strongly divisible lattice `M₀_L₀ ⊂ D_cris(L₀^∨)`, and an explicit `AcrisIntegralLift` `lift₀`
     with bijective `lift₀.evalL` and bijective `lift₀.evalLMod n` for all `n : ℕ`.

4. **Imports**:
   - The module does not import, directly or transitively, `CrystallineDuality`, `FixedRatios`,
     `Regularity`, `KummerChartExistence`, `CupOrthogonalityBounds`, or `CupProductBound`.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 160000

namespace New.Congruences.FontaineLaffaille

open New New.Period New.Lift New.Variety Submodule TensorProduct
open New.Congruences.FontaineLaffaille.O5ChartFree

/-! ============================================================================================
## Section 1: Bridge `O5ChartFree.IsUnramifiedBaseCF` ↔ `FontaineWeakAdmissibility.IsUnramifiedBase`
============================================================================================ -/

section BridgeSection

variable {p : ℕ} [hp : ThePrime p]

/-- Definitional `ℚ_[p]`-algebra isomorphism between `BmaxFixed Γ` and `O5ChartFree.BmaxFixedCF Γ`. -/
def BmaxFixed.algEquivCF (Γ : Type*) [Group Γ] [OverGp Γ p] :
    BmaxFixed (p := p) Γ ≃ₐ[ℚ_[p]] BmaxFixedCF (p := p) Γ where
  toFun b := ⟨b.1, b.2⟩
  invFun b := ⟨b.1, b.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp]
lemma BmaxFixed.algEquivCF_val {Γ : Type*} [Group Γ] [OverGp Γ p]
    (b : BmaxFixed (p := p) Γ) :
    (BmaxFixed.algEquivCF (p := p) Γ b).1 = b.1 := rfl

@[simp]
lemma BmaxFixed.algEquivCF_symm_val {Γ : Type*} [Group Γ] [OverGp Γ p]
    (b : BmaxFixedCF (p := p) Γ) :
    ((BmaxFixed.algEquivCF (p := p) Γ).symm b).1 = b.1 := rfl

/-- Exact equivalence between `FontaineWeakAdmissibility.IsUnramifiedBase` and
`O5ChartFree.IsUnramifiedBaseCF`. -/
theorem isUnramifiedBase_iff_isUnramifiedBaseCF (Γ : Type*) [Group Γ] [OverGp Γ p] :
    IsUnramifiedBase (p := p) Γ ↔ IsUnramifiedBaseCF (p := p) Γ :=
  ⟨fun h a ha => let ⟨b, hb⟩ := h a ha; ⟨BmaxFixed.algEquivCF (p := p) Γ b, hb⟩,
   fun h a ha => let ⟨b, hb⟩ := h a ha; ⟨(BmaxFixed.algEquivCF (p := p) Γ).symm b, hb⟩⟩

/-- Every unramified local field of arbitrary residue degree `f ≥ 1` (`IsUnramifiedLocalField Γ`)
satisfies `FontaineWeakAdmissibility.IsUnramifiedBase Γ`, chart-free. -/
theorem isUnramifiedBase_of_isUnramifiedLocalField {Γ : Type*} [Group Γ] [OverGp Γ p]
    (h : IsUnramifiedLocalField (p := p) Γ) :
    IsUnramifiedBase (p := p) Γ :=
  (isUnramifiedBase_iff_isUnramifiedBaseCF (p := p) Γ).mpr
    (isUnramifiedBaseCF_of_isUnramifiedLocalField (p := p) h)

/-- If `localFieldOf Γ = unramifiedField p f` for any `f : ℕ+`, then `IsUnramifiedBase Γ` holds
and chart-free. -/
theorem isUnramifiedBase_of_localFieldOf_eq_unramifiedField {Γ : Type*} [Group Γ] [OverGp Γ p]
    (f : ℕ+) (heq : localFieldOf (p := p) Γ = unramifiedField p f) :
    IsUnramifiedBase (p := p) Γ :=
  (isUnramifiedBase_iff_isUnramifiedBaseCF (p := p) Γ).mpr
    (isUnramifiedBaseCF_of_localFieldOf_eq_unramifiedField (p := p) f heq)

/-- **`IsUnramifiedBase` for `unramifiedSubgroup p f` (arbitrary `f : ℕ+`, including `f > 1`)**. -/
theorem isUnramifiedBase_unramifiedSubgroup (f : ℕ+) :
    IsUnramifiedBase (p := p) (unramifiedSubgroup p f) :=
  (isUnramifiedBase_iff_isUnramifiedBaseCF (p := p) (unramifiedSubgroup p f)).mpr
    (isUnramifiedBaseCF_unramifiedSubgroup (p := p) f)

/-- **Chart-Free Fontaine Weak Admissibility for Arbitrary Unramified Local Fields (`f ≥ 1`)**. -/
theorem Dcris.isWeaklyAdmissible_of_isCrystalline_of_isUnramifiedLocalField
    {Γ : Type*} [Group Γ] [OverGp Γ p]
    {T : Type*} [AddCommGroup T] [Module ℤ_[p] T]
    (ρ : Representation ℤ_[p] Γ T) (hcris : IsCrystalline (p := p) ρ)
    (hfil_zero : Dcris.hodgeFil (p := p) ρ 0 = ⊤)
    (hfil_top : Dcris.hodgeFil (p := p) ρ ((p - 1 : ℕ) : ℤ) = ⊥)
    (hunram : IsUnramifiedLocalField (p := p) Γ)
    [FiniteDimensional ℚ_[p] (Dcris (p := p) ρ)] :
    (Dcris.toFilteredPhiModule (p := p) ρ hfil_zero hfil_top).IsWeaklyAdmissible :=
  Dcris.isWeaklyAdmissible_of_isCrystalline ρ hcris hfil_zero hfil_top
    (isUnramifiedBase_of_isUnramifiedLocalField (p := p) hunram)

/-- **Chart-Free Existence of Strongly Divisible Lattices for Arbitrary Unramified Local Fields (`f ≥ 1`)**. -/
theorem Dcris.exists_isStronglyDivisible_of_isCrystalline_of_isUnramifiedLocalField
    {Γ : Type*} [Group Γ] [OverGp Γ p]
    {T : Type*} [AddCommGroup T] [Module ℤ_[p] T]
    (ρ : Representation ℤ_[p] Γ T) (hcris : IsCrystalline (p := p) ρ)
    (hfil_zero : Dcris.hodgeFil (p := p) ρ 0 = ⊤)
    (hfil_top : Dcris.hodgeFil (p := p) ρ ((p - 1 : ℕ) : ℤ) = ⊥)
    (hunram : IsUnramifiedLocalField (p := p) Γ)
    [FiniteDimensional ℚ_[p] (Dcris (p := p) ρ)] :
    ∃ M : Submodule ℤ_[p] (Dcris (p := p) ρ),
      IsStronglyDivisible (p := p) ρ (Dcris.toCoeffSubmodule (p := p) ρ M) ∧ M.FG :=
  Dcris.exists_isStronglyDivisible_of_isCrystalline ρ hcris hfil_zero hfil_top
    (isUnramifiedBase_of_isUnramifiedLocalField (p := p) hunram)

/-- **Chart-Free Fontaine Weak Admissibility for `unramifiedSubgroup p f` (arbitrary `f : ℕ+`, including `f > 1`)**. -/
theorem isWeaklyAdmissible_of_isCrystalline_unramifiedSubgroup
    (f : ℕ+) {T : Type*} [AddCommGroup T] [Module ℤ_[p] T]
    (ρ : Representation ℤ_[p] (unramifiedSubgroup p f) T)
    (hcris : IsCrystalline (p := p) ρ)
    (hfil_zero : Dcris.hodgeFil (p := p) ρ 0 = ⊤)
    (hfil_top : Dcris.hodgeFil (p := p) ρ ((p - 1 : ℕ) : ℤ) = ⊥)
    [FiniteDimensional ℚ_[p] (Dcris (p := p) ρ)] :
    (Dcris.toFilteredPhiModule (p := p) ρ hfil_zero hfil_top).IsWeaklyAdmissible :=
  Dcris.isWeaklyAdmissible_of_isCrystalline ρ hcris hfil_zero hfil_top
    (isUnramifiedBase_unramifiedSubgroup (p := p) f)

/-- **Chart-Free Strongly Divisible Lattice Existence for `unramifiedSubgroup p f` (arbitrary `f : ℕ+`, including `f > 1`)**. -/
theorem exists_isStronglyDivisible_of_isCrystalline_unramifiedSubgroup
    (f : ℕ+) {T : Type*} [AddCommGroup T] [Module ℤ_[p] T]
    (ρ : Representation ℤ_[p] (unramifiedSubgroup p f) T)
    (hcris : IsCrystalline (p := p) ρ)
    (hfil_zero : Dcris.hodgeFil (p := p) ρ 0 = ⊤)
    (hfil_top : Dcris.hodgeFil (p := p) ρ ((p - 1 : ℕ) : ℤ) = ⊥)
    [FiniteDimensional ℚ_[p] (Dcris (p := p) ρ)] :
    ∃ M : Submodule ℤ_[p] (Dcris (p := p) ρ),
      IsStronglyDivisible (p := p) ρ (Dcris.toCoeffSubmodule (p := p) ρ M) ∧ M.FG :=
  Dcris.exists_isStronglyDivisible_of_isCrystalline ρ hcris hfil_zero hfil_top
    (isUnramifiedBase_unramifiedSubgroup (p := p) f)

end BridgeSection

/-! ============================================================================================
## Section 2: Chart-Free `BmaxFixed` Equivalence & Exact Residue-Degree Theorem (`dim = f`)
============================================================================================ -/

section ResidueDegreeSection

variable {p : ℕ} [hp : ThePrime p]

/-- `BmaxFixed Γ` is finite-dimensional over `ℚ_[p]` (chart-free, via `BmaxFixedCF.instFiniteDimensional`). -/
instance BmaxFixed.instFiniteDimensionalChartFree (Γ : Type*) [Group Γ] [OverGp Γ p] :
    FiniteDimensional ℚ_[p] (BmaxFixed (p := p) Γ) :=
  Module.Finite.equiv (BmaxFixed.algEquivCF (p := p) Γ).symm.toLinearEquiv

/-- Canonical `ℚ_[p]`-algebra embedding `BmaxFixed Γ → localFieldOf Γ` via Ax–Sen–Tate. -/
def BmaxFixed.toLocalField (Γ : Type*) [Group Γ] [OverGp Γ p] :
    BmaxFixed (p := p) Γ →ₐ[ℚ_[p]] localFieldOf (p := p) Γ :=
  (BmaxFixedCF.toLocalField (p := p) Γ).comp (BmaxFixed.algEquivCF (p := p) Γ).toAlgHom

lemma BmaxFixed.toLocalField_injective (Γ : Type*) [Group Γ] [OverGp Γ p] :
    Function.Injective (BmaxFixed.toLocalField (p := p) Γ) :=
  (BmaxFixedCF.toLocalField_injective (p := p) (Γ := Γ)).comp
    (BmaxFixed.algEquivCF (p := p) Γ).injective

@[simp]
lemma BmaxFixed.algebraMap_toLocalField {Γ : Type*} [Group Γ] [OverGp Γ p]
    (c : BmaxFixed (p := p) Γ) :
    algebraMap (PadicAlgCl p) (BdR (p := p)) (BmaxFixed.toLocalField (p := p) Γ c).1 =
      algebraMap (Bmax (p := p)) (BdR (p := p)) c.1 :=
  BmaxFixedCF.algebraMap_toLocalField (p := p) (BmaxFixed.algEquivCF (p := p) Γ c)

/-- Whenever `IsUnramifiedBase Γ` holds, `BmaxFixed.toLocalField` is a `ℚ_[p]`-algebra isomorphism
`BmaxFixed Γ ≃ₐ[ℚ_[p]] localFieldOf Γ`. -/
def BmaxFixed.algEquivLocalField {Γ : Type*} [Group Γ] [OverGp Γ p]
    (hunram : IsUnramifiedBase (p := p) Γ) :
    BmaxFixed (p := p) Γ ≃ₐ[ℚ_[p]] localFieldOf (p := p) Γ :=
  AlgEquiv.ofBijective (BmaxFixed.toLocalField (p := p) Γ)
    ⟨BmaxFixed.toLocalField_injective (p := p) Γ, fun a => by
      obtain ⟨b, hb⟩ := hunram a.1 a.2
      refine ⟨b, Subtype.ext ?_⟩
      apply (algebraMap (PadicAlgCl p) (BdR (p := p))).injective
      rw [BmaxFixed.algebraMap_toLocalField (p := p) b, hb]⟩

/-- **Chart-Free `BmaxFixed` Equivalence for `unramifiedSubgroup p f`**:
`BmaxFixed (unramifiedSubgroup p f) ≃ₐ[ℚ_[p]] unramifiedField p f = ℚ_[p](μ_{p^f - 1})`
for arbitrary `f : ℕ+`, with no Kummer charts. -/
def BmaxFixed.algEquivUnramifiedField (f : ℕ+) :
    BmaxFixed (p := p) (unramifiedSubgroup p f) ≃ₐ[ℚ_[p]] unramifiedField p f :=
  (BmaxFixed.algEquivLocalField (p := p) (isUnramifiedBase_unramifiedSubgroup (p := p) f)).trans
    (IntermediateField.equivOfEq (localFieldOf_unramifiedSubgroup (p := p) f))

@[simp]
lemma BmaxFixed.algebraMap_algEquivUnramifiedField (f : ℕ+)
    (c : BmaxFixed (p := p) (unramifiedSubgroup p f)) :
    algebraMap (PadicAlgCl p) (BdR (p := p)) (BmaxFixed.algEquivUnramifiedField (p := p) f c).1 =
      algebraMap (Bmax (p := p)) (BdR (p := p)) c.1 := by
  change algebraMap (PadicAlgCl p) (BdR (p := p))
      (BmaxFixed.toLocalField (p := p) (unramifiedSubgroup p f) c).1 = _
  exact BmaxFixed.algebraMap_toLocalField (p := p) c

/-- **Converse Teichmüller Lift Correspondence (Chart-Free)**:
Every `x ∈ flatFq f` has its Teichmüller lift `[x] ∈ A_inf ↪ B_max` equal in `B_dR` to a root
`ζ ∈ unramifiedRoots p f ⊆ ℚ̄_p` of `X^{p^f} - X = 0`. -/
theorem exists_unramifiedRoot_eq_teichmuller (f : ℕ+) (x : flatFq (p := p) f) :
    ∃ ζ ∈ unramifiedRoots p f,
      algebraMap (PadicAlgCl p) (BdR (p := p)) ζ =
        algebraMap (Bmax (p := p)) (BdR (p := p))
          (algebraMap (Ainf (p := p)) (Bmax (p := p)) (WittVector.teichmuller p x.1)) := by
  classical
  -- Consider `P = X^{p^f} - X` over `PadicAlgCl p` (algebraically closed, char 0).
  let P : Polynomial (PadicAlgCl p) := Polynomial.X ^ (p ^ f.val) - Polynomial.X
  have hpf_gt : 1 < p ^ f.val := one_lt_pow₀ hp.out.one_lt f.ne_zero
  have hP_deg : P.natDegree = p ^ f.val := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow (p ^ f.val)
    · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; exact hpf_gt
  have hP_ne : P ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hP_deg
    exact (Nat.pos_of_ne_zero (pow_ne_zero f.val hp.out.ne_zero)).ne' hP_deg.symm
  -- `P` is separable in characteristic 0 via an explicit Bézout identity `a * P + b * P' = 1`.
  have hP_sep : P.Separable := by
    let c : PadicAlgCl p := ((p ^ f.val : ℕ) : PadicAlgCl p)
    have hc1_ne : c - 1 ≠ 0 := by
      intro h0
      have h1 : ((p ^ f.val : ℕ) : PadicAlgCl p) = (1 : ℕ) := by
        simpa [c, sub_eq_zero] using h0
      have h2 : p ^ f.val = 1 := Nat.cast_injective h1
      omega
    have hderiv : Polynomial.derivative P =
        Polynomial.C c * Polynomial.X ^ (p ^ f.val - 1) - 1 := by
      simp [P, c, Polynomial.derivative_X_pow]
    have hpow2 : p ^ f.val - 2 + 1 = p ^ f.val - 1 := by omega
    refine ⟨-Polynomial.C (c ^ 2 / (c - 1)) * Polynomial.X ^ (p ^ f.val - 2),
      Polynomial.C (c / (c - 1)) * Polynomial.X ^ (p ^ f.val - 1) - 1, ?_⟩
    rw [hderiv]
    have hX1 : (Polynomial.X : Polynomial (PadicAlgCl p)) ^ (p ^ f.val - 2) *
        Polynomial.X ^ (p ^ f.val) =
        Polynomial.X ^ (p ^ f.val - 1) * Polynomial.X ^ (p ^ f.val - 1) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hX2 : (Polynomial.X : Polynomial (PadicAlgCl p)) ^ (p ^ f.val - 2) * Polynomial.X =
        Polynomial.X ^ (p ^ f.val - 1) := by
      rw [← pow_succ, hpow2]
    have hCmul : Polynomial.C (c / (c - 1)) * Polynomial.C c = Polynomial.C (c ^ 2 / (c - 1)) := by
      rw [← map_mul]; congr 1; ring
    have hcoeff : Polynomial.C (c ^ 2 / (c - 1)) - Polynomial.C (c / (c - 1)) - Polynomial.C c = 0 := by
      rw [← map_sub, ← map_sub]
      have h0 : c ^ 2 / (c - 1) - c / (c - 1) - c = 0 := by field_simp [hc1_ne]; ring
      rw [h0, map_zero]
    calc (-Polynomial.C (c ^ 2 / (c - 1)) * Polynomial.X ^ (p ^ f.val - 2)) *
            (Polynomial.X ^ (p ^ f.val) - Polynomial.X) +
          (Polynomial.C (c / (c - 1)) * Polynomial.X ^ (p ^ f.val - 1) - 1) *
            (Polynomial.C c * Polynomial.X ^ (p ^ f.val - 1) - 1)
        = -(Polynomial.C (c ^ 2 / (c - 1)) * (Polynomial.X ^ (p ^ f.val - 2) * Polynomial.X ^ (p ^ f.val))) +
          Polynomial.C (c ^ 2 / (c - 1)) * (Polynomial.X ^ (p ^ f.val - 2) * Polynomial.X) +
          (Polynomial.C (c / (c - 1)) * Polynomial.C c) *
            (Polynomial.X ^ (p ^ f.val - 1) * Polynomial.X ^ (p ^ f.val - 1)) -
          Polynomial.C (c / (c - 1)) * Polynomial.X ^ (p ^ f.val - 1) -
          Polynomial.C c * Polynomial.X ^ (p ^ f.val - 1) + 1 := by ring
      _ = (Polynomial.C (c ^ 2 / (c - 1)) - Polynomial.C (c / (c - 1)) - Polynomial.C c) *
            Polynomial.X ^ (p ^ f.val - 1) + 1 := by
          rw [hX1, hX2, hCmul]; ring
      _ = 1 := by rw [hcoeff, zero_mul, zero_add]
  -- Since `PadicAlgCl p` is algebraically closed and `P` is separable, `P.roots.toFinset.card = p^f`.
  have hroots_nodup : P.roots.Nodup := Polynomial.nodup_roots hP_sep
  have hroots_card : P.roots.toFinset.card = p ^ f.val := by
    rw [Multiset.toFinset_card_of_nodup hroots_nodup,
      ← (IsAlgClosed.splits P).natDegree_eq_card_roots, hP_deg]
  -- Map `P.roots.toFinset → flatFq f` via `exists_teichmuller_eq_of_pow_eq`.
  have hroot_mem : ∀ ζ ∈ P.roots.toFinset, ζ ^ (p ^ f.val) = ζ := by
    intro ζ hζ
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def] at hζ
    simpa [P, sub_eq_zero] using hζ
  let φ : {ζ : PadicAlgCl p // ζ ∈ P.roots.toFinset} → flatFq (p := p) f :=
    fun ζ => (exists_teichmuller_eq_of_pow_eq (p := p) f (hroot_mem ζ.1 ζ.2)).choose
  have hφ_spec : ∀ ζ : {ζ : PadicAlgCl p // ζ ∈ P.roots.toFinset},
      algebraMap (PadicAlgCl p) (BdR (p := p)) ζ.1 =
        algebraMap (Bmax (p := p)) (BdR (p := p))
          (algebraMap (Ainf (p := p)) (Bmax (p := p)) (WittVector.teichmuller p (φ ζ).1)) :=
    fun ζ => (exists_teichmuller_eq_of_pow_eq (p := p) f (hroot_mem ζ.1 ζ.2)).choose_spec
  have hφ_inj : Function.Injective φ := by
    intro ζ₁ ζ₂ h12
    apply Subtype.ext
    apply (algebraMap (PadicAlgCl p) (BdR (p := p))).injective
    rw [hφ_spec ζ₁, hφ_spec ζ₂, h12]
  have : Fintype (flatFq (p := p) f) := Fintype.ofFinite _
  have hcard_eq : Fintype.card {ζ : PadicAlgCl p // ζ ∈ P.roots.toFinset} =
      Fintype.card (flatFq (p := p) f) := by
    rw [Fintype.card_coe, hroots_card, ← Nat.card_eq_fintype_card, card_flatFq]
  have hφ_surj : Function.Surjective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, hcard_eq⟩ |>.2
  obtain ⟨⟨ζ, hζ_mem⟩, hζ_eq⟩ := hφ_surj x
  refine ⟨ζ, hroot_mem ζ hζ_mem, ?_⟩
  rw [hφ_spec ⟨ζ, hζ_mem⟩, hζ_eq]

/-- Every Teichmüller lift `[x]` (`x ∈ flatFq f`) lies in `BmaxFixed (unramifiedSubgroup p f)`. -/
lemma teichmuller_mem_bmaxFixed_unramifiedSubgroup (f : ℕ+) (x : flatFq (p := p) f) :
    algebraMap (Ainf (p := p)) (Bmax (p := p)) (WittVector.teichmuller p x.1) ∈
      BmaxFixed (p := p) (unramifiedSubgroup p f) := by
  obtain ⟨ζ, hζ_root, hζ_eq⟩ := exists_unramifiedRoot_eq_teichmuller (p := p) f x
  have hζ_mem : ζ ∈ localFieldOf (p := p) (unramifiedSubgroup p f) := by
    rw [localFieldOf_unramifiedSubgroup (p := p) f]
    exact IntermediateField.subset_adjoin ℚ_[p] _ hζ_root
  intro g
  apply (algebraMap.coe_inj (Bmax (p := p)) (BdR (p := p))).mp
  change algebraMap (Bmax (p := p)) (BdR (p := p))
      (toGp g • algebraMap (Ainf (p := p)) (Bmax (p := p)) (WittVector.teichmuller p x.1)) =
    algebraMap (Bmax (p := p)) (BdR (p := p))
      (algebraMap (Ainf (p := p)) (Bmax (p := p)) (WittVector.teichmuller p x.1))
  rw [show algebraMap (Bmax (p := p)) (BdR (p := p))
        (toGp g • algebraMap (Ainf (p := p)) (Bmax (p := p)) (WittVector.teichmuller p x.1)) =
      toGp g • algebraMap (Bmax (p := p)) (BdR (p := p))
        (algebraMap (Ainf (p := p)) (Bmax (p := p)) (WittVector.teichmuller p x.1)) from
      (smul_algebraMap_eq_algebraMap_smul (toGp g) _).symm,
    ← hζ_eq]
  simpa using (mem_localFieldOf (Γ := unramifiedSubgroup p f)).mp hζ_mem g

/-- **Exact Order of Frobenius on `BmaxFixed (unramifiedSubgroup p f)`**:
`orderOf (BmaxFixed.frobEquiv (unramifiedSubgroup p f)) = f` for every `f : ℕ+`. -/
theorem BmaxFixed.orderOf_frobEquiv_unramifiedSubgroup (f : ℕ+) :
    orderOf (BmaxFixed.frobEquiv (p := p) (Γ := unramifiedSubgroup p f)) = f.val := by
  let K₀ := BmaxFixed (p := p) (unramifiedSubgroup p f)
  let σ : K₀ ≃ₐ[ℚ_[p]] K₀ := BmaxFixed.frobEquiv (p := p) (Γ := unramifiedSubgroup p f)
  have hiter : ∀ (n : ℕ) (z : K₀), ((σ ^ n) z).1 = (frobEnd (p := p))^[n] z.1 := by
    intro n
    induction n with
    | zero => intro z; rfl
    | succ n ih =>
      intro z
      rw [pow_succ', AlgEquiv.mul_apply, Function.iterate_succ_apply', BmaxFixed.frobEquiv_apply]
      exact congrArg (frobEnd (p := p)) (ih z)
  -- Step 1: `σ ^ f = 1` on `K₀`, by checking on the generators `unramifiedRoots p f` of `unramifiedField p f`.
  have hpow_f : σ ^ f.val = 1 := by
    -- Transport `σ ^ f` across `e : K₀ ≃ₐ[ℚ_[p]] unramifiedField p f`.
    let e := BmaxFixed.algEquivUnramifiedField (p := p) f
    -- The equalizer of `σ^f` and `1` (mapped into `PadicAlgCl p`) is an `IntermediateField` containing `unramifiedRoots p f`.
    let eqAlg : Subalgebra ℚ_[p] (PadicAlgCl p) :=
      { carrier := {a : PadicAlgCl p | ∃ h : a ∈ unramifiedField p f,
          (σ ^ f.val) (e.symm ⟨a, h⟩) = e.symm ⟨a, h⟩}
        mul_mem' := by
          rintro a b ⟨ha, hfa⟩ ⟨hb, hfb⟩
          refine ⟨(unramifiedField p f).mul_mem ha hb, ?_⟩
          have hmul : (⟨a * b, (unramifiedField p f).mul_mem ha hb⟩ : unramifiedField p f) =
              ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
          rw [hmul, map_mul, map_mul, hfa, hfb]
        one_mem' := ⟨(unramifiedField p f).one_mem, by
          have h1 : (⟨1, (unramifiedField p f).one_mem⟩ : unramifiedField p f) = 1 := rfl
          rw [h1, map_one, map_one]⟩
        add_mem' := by
          rintro a b ⟨ha, hfa⟩ ⟨hb, hfb⟩
          refine ⟨(unramifiedField p f).add_mem ha hb, ?_⟩
          have hadd : (⟨a + b, (unramifiedField p f).add_mem ha hb⟩ : unramifiedField p f) =
              ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
          rw [hadd, map_add, map_add, hfa, hfb]
        zero_mem' := ⟨(unramifiedField p f).zero_mem, by
          have h0 : (⟨0, (unramifiedField p f).zero_mem⟩ : unramifiedField p f) = 0 := rfl
          rw [h0, map_zero, map_zero]⟩
        algebraMap_mem' := fun q => ⟨(unramifiedField p f).algebraMap_mem q, by
          have hq : (⟨algebraMap ℚ_[p] (PadicAlgCl p) q, (unramifiedField p f).algebraMap_mem q⟩ :
              unramifiedField p f) = algebraMap ℚ_[p] (unramifiedField p f) q := rfl
          rw [hq, AlgEquiv.commutes, AlgEquiv.commutes]⟩ }
    let eqField : IntermediateField ℚ_[p] (PadicAlgCl p) :=
      { eqAlg with
        inv_mem' := by
          rintro a ⟨ha, hfa⟩
          refine ⟨(unramifiedField p f).inv_mem ha, ?_⟩
          have hinv : (⟨a⁻¹, (unramifiedField p f).inv_mem ha⟩ : unramifiedField p f) =
              (⟨a, ha⟩ : unramifiedField p f)⁻¹ := rfl
          rw [hinv, map_inv₀, map_inv₀, hfa] }
    have hroots_sub : unramifiedRoots p f ⊆ (eqField : Set (PadicAlgCl p)) := by
      intro ζ hζ
      have hζ_mem : ζ ∈ unramifiedField p f := IntermediateField.subset_adjoin ℚ_[p] _ hζ
      refine ⟨hζ_mem, ?_⟩
      obtain ⟨x, hx⟩ := exists_teichmuller_eq_of_pow_eq (p := p) f hζ
      have hval : (e.symm ⟨ζ, hζ_mem⟩).1 =
          algebraMap (Ainf (p := p)) (Bmax (p := p)) (WittVector.teichmuller p x.1) := by
        apply (algebraMap.coe_inj (Bmax (p := p)) (BdR (p := p))).mp
        have h1 := BmaxFixed.algebraMap_algEquivUnramifiedField (p := p) f (e.symm ⟨ζ, hζ_mem⟩)
        rw [AlgEquiv.apply_symm_apply] at h1
        exact h1.symm.trans hx
      apply Subtype.ext
      rw [hiter f.val, hval]
      have hfrob_comm : ∀ k : ℕ,
          (frobEnd (p := p))^[k] (algebraMap (Ainf (p := p)) (Bmax (p := p)) (WittVector.teichmuller p x.1)) =
            algebraMap (Ainf (p := p)) (Bmax (p := p)) ((frobEnd (p := p))^[k] (WittVector.teichmuller p x.1)) := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, Bmax.frobEnd_algebraMap_Ainf]
      rw [hfrob_comm f.val]
      congr 1
      have hfrob_teich : ∀ k : ℕ,
          (frobEnd (p := p))^[k] (WittVector.teichmuller p x.1) =
            WittVector.teichmuller p (x.1 ^ (p ^ k)) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Function.iterate_succ_apply', ih, frobEnd_teichmuller, ← map_pow, ← pow_mul, ← pow_succ]
      rw [hfrob_teich f.val]
      have hx_pow : x.1 ^ (p ^ f.val) = x.1 := by
        have hx2 := x.2
        change iterateFrobenius (OFlat (p := p)) p f.val x.1 = x.1 at hx2
        rwa [iterateFrobenius_def] at hx2
      rw [hx_pow]
    have hle : unramifiedField p f ≤ eqField := IntermediateField.adjoin_le_iff.mpr hroots_sub
    ext c
    have hc : (e c).1 ∈ eqField := hle (e c).2
    rcases hc with ⟨_, hfix⟩
    have hec : e.symm ⟨(e c).1, (e c).2⟩ = c := by
      change e.symm (e c) = c
      exact e.symm_apply_apply c
    rw [hec] at hfix
    exact congrArg Subtype.val hfix
  -- Step 2: `orderOf σ ∣ f.val` and `orderOf σ` cannot be `< f.val`.
  have hdvd : orderOf σ ∣ f.val := orderOf_dvd_of_pow_eq_one hpow_f
  have hord_pos : 0 < orderOf σ := orderOf_pos σ
  have hord_le : orderOf σ ≤ f.val := Nat.le_of_dvd f.pos hdvd
  by_contra hne
  have hlt : orderOf σ < f.val := lt_of_le_of_ne hord_le hne
  -- If `k := orderOf σ < f.val`, then `x^{p^k} = x` for all `x ∈ flatFq f`, contradicting `|flatFq f| = p^f > p^k`.
  let k := orderOf σ
  have hpow_k : σ ^ k = 1 := pow_orderOf_eq_one σ
  have hx_fixed : ∀ x : flatFq (p := p) f, x ^ (p ^ k) = x := by
    intro x
    let c : K₀ := ⟨algebraMap (Ainf (p := p)) (Bmax (p := p)) (WittVector.teichmuller p x.1),
      teichmuller_mem_bmaxFixed_unramifiedSubgroup (p := p) f x⟩
    have hc_eq : ((σ ^ k) c).1 = c.1 := by
      rw [hpow_k]; rfl
    rw [hiter k c] at hc_eq
    have hfrob_comm : ∀ n : ℕ,
        (frobEnd (p := p))^[n] (algebraMap (Ainf (p := p)) (Bmax (p := p)) (WittVector.teichmuller p x.1)) =
          algebraMap (Ainf (p := p)) (Bmax (p := p)) ((frobEnd (p := p))^[n] (WittVector.teichmuller p x.1)) := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, Bmax.frobEnd_algebraMap_Ainf]
    have hfrob_teich : ∀ n : ℕ,
        (frobEnd (p := p))^[n] (WittVector.teichmuller p x.1) =
          WittVector.teichmuller p (x.1 ^ (p ^ n)) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply', ih, frobEnd_teichmuller, ← map_pow, ← pow_mul, ← pow_succ]
    change (frobEnd (p := p))^[k] (algebraMap (Ainf (p := p)) (Bmax (p := p)) (WittVector.teichmuller p x.1)) =
      algebraMap (Ainf (p := p)) (Bmax (p := p)) (WittVector.teichmuller p x.1) at hc_eq
    rw [hfrob_comm k, hfrob_teich k] at hc_eq
    have hinj_ainf : WittVector.teichmuller p (x.1 ^ (p ^ k)) = WittVector.teichmuller p x.1 := by
      apply (algebraMap.coe_inj (Ainf (p := p)) (BdR (p := p))).mp
      have h1 := congrArg (algebraMap (Bmax (p := p)) (BdR (p := p))) hc_eq
      simpa [← IsScalarTower.algebraMap_apply (Ainf (p := p)) (Bmax (p := p)) (BdR (p := p))] using h1
    have hcoeff : x.1 ^ (p ^ k) = x.1 := by
      have h1 := congrArg WittVector.constantCoeff hinj_ainf
      simpa only [WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero] using h1
    exact Subtype.ext hcoeff
  -- Count roots of `X^{p^k} - X` in the field `flatFq f`: at most `p^k < p^f = |flatFq f|`.
  classical
  let Q : Polynomial (flatFq (p := p) f) := Polynomial.X ^ (p ^ k) - Polynomial.X
  have hpk_gt : 1 < p ^ k := one_lt_pow₀ hp.out.one_lt (Nat.ne_of_gt hord_pos)
  have hQ_deg : Q.natDegree = p ^ k := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow (p ^ k)
    · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; exact hpk_gt
  have hQ_ne : Q ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hQ_deg
    exact (Nat.pos_of_ne_zero (pow_ne_zero k hp.out.ne_zero)).ne' hQ_deg.symm
  have : Fintype (flatFq (p := p) f) := Fintype.ofFinite _
  have huniv_sub : (Finset.univ : Finset (flatFq (p := p) f)) ⊆ Q.roots.toFinset := by
    intro x _
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne, Polynomial.IsRoot.def]
    simp [Q, hx_fixed x]
  have hcard_le : p ^ f.val ≤ p ^ k := by
    calc p ^ f.val = Nat.card (flatFq (p := p) f) := (card_flatFq (p := p) f).symm
      _ = (Finset.univ : Finset (flatFq (p := p) f)).card := by
        rw [Finset.card_univ, Nat.card_eq_fintype_card]
      _ ≤ Q.roots.toFinset.card := Finset.card_le_card huniv_sub
      _ ≤ Q.roots.card := Multiset.toFinset_card_le _
      _ ≤ Q.natDegree := Polynomial.card_roots' Q
      _ = p ^ k := hQ_deg
  have hpow_lt : p ^ k < p ^ f.val := Nat.pow_lt_pow_right hp.out.one_lt hlt
  omega

/-- **Chart-Free Exact Residue-Degree Theorem for `BmaxFixed (unramifiedSubgroup p f)`**:
For every `f : ℕ+`, `Module.finrank ℚ_[p] (BmaxFixed (unramifiedSubgroup p f)) = f`,
proved with no Kummer charts. -/
theorem BmaxFixed.finrank_unramifiedSubgroup (f : ℕ+) :
    Module.finrank ℚ_[p] (BmaxFixed (p := p) (unramifiedSubgroup p f)) = f.val := by
  have ⟨_, _, _, hcard_H⟩ := BmaxFixed.isGalois_and_zpowers (p := p) (Γ := unramifiedSubgroup p f)
  rw [← hcard_H, Nat.card_zpowers, BmaxFixed.orderOf_frobEquiv_unramifiedSubgroup (p := p) f]

/-- **Chart-Free Degree of `unramifiedField p f = ℚ_[p](μ_{p^f - 1})`**:
`[ℚ_[p](μ_{p^f - 1}) : ℚ_[p]] = f` for every `f : ℕ+`. -/
theorem unramifiedField.finrank_eq (f : ℕ+) :
    Module.finrank ℚ_[p] (unramifiedField p f) = f.val := by
  rw [← (BmaxFixed.algEquivUnramifiedField (p := p) f).toLinearEquiv.finrank_eq,
    BmaxFixed.finrank_unramifiedSubgroup (p := p) f]

end ResidueDegreeSection

/-! ============================================================================================
## Section 3: Chart-Free Crystalline-to-Initial-Lattice Realization
============================================================================================ -/

section CompleteChartFreeStack

variable {p : ℕ} [hp : ThePrime p]

/-- Helper: every `q : ℚ_[p]` can be cleared of denominators by a power of `p`. -/
private lemma exists_pow_p_mul_mem_zp_o5 (q : ℚ_[p]) :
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

/-- **General `p`-Adic Separatedness Implies Finite Generation over `ℤ_[p]`**:
Every `p`-adically separated `ℤ_[p]`-submodule `M` of a finite-dimensional `ℚ_[p]`-vector space `V`
is finitely generated over `ℤ_[p]`. -/
theorem Submodule.fg_of_padic_separated
    {V : Type*} [AddCommGroup V] [Module ℚ_[p] V] [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V]
    [FiniteDimensional ℚ_[p] V]
    (M : Submodule ℤ_[p] V)
    (hsep : ∀ x ∈ M, (∀ k : ℕ, ∃ y ∈ M, ((p : ℤ_[p]) ^ k) • y = x) → x = 0) :
    M.FG := by
  -- Strong induction on `n = Module.finrank ℚ_[p] V`.
  suffices h : ∀ (n : ℕ) (W : Type _) [AddCommGroup W] [Module ℚ_[p] W] [Module ℤ_[p] W]
      [IsScalarTower ℤ_[p] ℚ_[p] W] [FiniteDimensional ℚ_[p] W],
      Module.finrank ℚ_[p] W = n →
      ∀ (N : Submodule ℤ_[p] W),
        (∀ x ∈ N, (∀ k : ℕ, ∃ y ∈ N, ((p : ℤ_[p]) ^ k) • y = x) → x = 0) →
        N.FG from
    h (Module.finrank ℚ_[p] V) V rfl M hsep
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro W _ _ _ _ _ hfin N hNsep
    classical
    by_cases hbot : N = ⊥
    · rw [hbot]; exact Submodule.fg_bot
    · -- Pick a nonzero element `x ∈ N` and extract a primitive `x₀ ∈ N` (not divisible by `p` in `N`).
      have hex : ∃ x ∈ N, x ≠ 0 := by
        by_contra h0
        push Not at h0
        apply hbot
        rw [eq_bot_iff]
        intro x hx
        exact h0 x hx
      obtain ⟨x, hxN, hx_ne⟩ := hex
      have hnot_all : ∃ k : ℕ, ¬ ∃ y ∈ N, ((p : ℤ_[p]) ^ k) • y = x := by
        by_contra hall
        push Not at hall
        exact hx_ne (hNsep x hxN hall)
      let k₀ : ℕ := Nat.find hnot_all
      have hk₀_spec : ¬ ∃ y ∈ N, ((p : ℤ_[p]) ^ k₀) • y = x := Nat.find_spec hnot_all
      have hk₀_pos : 0 < k₀ := by
        by_contra h0
        have hk0 : k₀ = 0 := by omega
        rw [hk0] at hk₀_spec
        exact hk₀_spec ⟨x, hxN, by simp⟩
      have hprev : ∃ y ∈ N, ((p : ℤ_[p]) ^ (k₀ - 1)) • y = x := by
        by_contra hno
        exact Nat.find_min hnot_all (Nat.sub_lt hk₀_pos Nat.one_pos) hno
      obtain ⟨x₀, hx₀N, hx₀_eq⟩ := hprev
      have hx₀_ne : x₀ ≠ 0 := by
        intro h0
        rw [h0, smul_zero] at hx₀_eq
        exact hx_ne hx₀_eq.symm
      have hx₀_prim : ¬ ∃ y ∈ N, (p : ℤ_[p]) • y = x₀ := by
        rintro ⟨y, hyN, hy_eq⟩
        apply hk₀_spec
        refine ⟨y, hyN, ?_⟩
        rw [← hx₀_eq, ← hy_eq, smul_smul, ← pow_succ, Nat.sub_add_cancel hk₀_pos]
      -- Claim 1: `q • x₀ ∈ N → ‖q‖ ≤ 1` (i.e., `q ∈ ℤ_[p]`).
      have hline : ∀ q : ℚ_[p], q • x₀ ∈ N → ‖q‖ ≤ 1 := by
        intro q hqN
        by_cases hq0 : q = 0
        · simp [hq0]
        · by_contra hgt
          push Not at hgt
          -- `‖q‖ > 1` means `q.valuation < 0`, so `q = p^{-m} * u` with `m ≥ 1`, `u ∈ ℤ_[p]ˣ`.
          have hval_neg : q.valuation < 0 := by
            rw [Padic.norm_eq_zpow_neg_valuation hq0] at hgt
            by_contra hge
            push Not at hge
            have hle : ((p : ℝ) ^ (-q.valuation)) ≤ 1 :=
              zpow_le_one_of_nonpos₀ (by exact_mod_cast hp.out.one_le) (by omega)
            linarith
          let m : ℕ := (-q.valuation).toNat
          have hm_pos : 0 < m := by omega
          have hm_eq : (m : ℤ) = -q.valuation := Int.toNat_of_nonneg (by omega)
          let z_inv : ℚ_[p] := ((p : ℚ_[p]) ^ m) * q
          have hz_norm : ‖z_inv‖ = 1 := by
            rw [norm_mul, norm_pow, Padic.norm_p, Padic.norm_eq_zpow_neg_valuation hq0,
              inv_pow, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero),
              hm_eq, neg_add_cancel, zpow_zero]
          have hz_ne : z_inv ≠ 0 := by
            intro h0; rw [h0, norm_zero] at hz_norm; norm_num at hz_norm
          have hz_inv_norm : ‖z_inv⁻¹‖ ≤ 1 := by rw [norm_inv, hz_norm, inv_one]
          let u_inv : ℤ_[p] := ⟨z_inv⁻¹, hz_inv_norm⟩
          have hu_eq : (p : ℚ_[p]) * (((p : ℚ_[p]) ^ (m - 1)) * (u_inv : ℚ_[p]) * q) = 1 := by
            have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
            calc (p : ℚ_[p]) * (((p : ℚ_[p]) ^ (m - 1)) * (u_inv : ℚ_[p]) * q)
                = ((p : ℚ_[p]) ^ m * q) * z_inv⁻¹ := by
                  have hpow : (p : ℚ_[p]) * (p : ℚ_[p]) ^ (m - 1) = (p : ℚ_[p]) ^ m := by
                    rw [← pow_succ', Nat.sub_add_cancel hm_pos]
                  change (p : ℚ_[p]) * ((p : ℚ_[p]) ^ (m - 1) * z_inv⁻¹ * q) = _
                  rw [← mul_assoc, ← mul_assoc, hpow]; ring
              _ = z_inv * z_inv⁻¹ := rfl
              _ = 1 := mul_inv_cancel₀ hz_ne
          apply hx₀_prim
          refine ⟨(((p : ℤ_[p]) ^ (m - 1)) * u_inv) • (q • x₀), N.smul_mem _ hqN, ?_⟩
          rw [← algebraMap_smul ℚ_[p] (p : ℤ_[p]), ← algebraMap_smul ℚ_[p] ((p : ℤ_[p]) ^ (m - 1) * u_inv),
            smul_smul, smul_smul]
          have hcast : (algebraMap ℤ_[p] ℚ_[p] (p : ℤ_[p])) *
              ((algebraMap ℤ_[p] ℚ_[p] ((p : ℤ_[p]) ^ (m - 1) * u_inv)) * q) = 1 := by
            simpa [map_mul, map_pow, map_natCast, mul_assoc] using hu_eq
          rw [mul_assoc, hcast, one_smul]
      -- Consider the 1-dimensional `ℚ_[p]`-line `L = ℚ_[p] • x₀` and the quotient `Q = W / L`.
      let L : Submodule ℚ_[p] W := Submodule.span ℚ_[p] {x₀}
      let Q := W ⧸ L
      let π : W →ₗ[ℚ_[p]] Q := L.mkQ
      let πZ : W →ₗ[ℤ_[p]] Q := π.restrictScalars ℤ_[p]
      let Nbar : Submodule ℤ_[p] Q := N.map πZ
      -- `finrank Q < n`.
      have hL_dim : Module.finrank ℚ_[p] L = 1 := finrank_span_singleton hx₀_ne
      have hQ_lt : Module.finrank ℚ_[p] Q < n := by
        have hadd := Submodule.finrank_quotient_add_finrank L
        change Module.finrank ℚ_[p] Q + Module.finrank ℚ_[p] L = Module.finrank ℚ_[p] W at hadd
        omega
      -- Claim 2: `Nbar` is `p`-adically separated (using completeness of `ℚ_[p]`).
      have hNbar_sep : ∀ qbar ∈ Nbar,
          (∀ k : ℕ, ∃ zbar ∈ Nbar, ((p : ℤ_[p]) ^ k) • zbar = qbar) → qbar = 0 := by
        rintro _ ⟨y, hyN, rfl⟩ hdiv
        have hstep : ∀ k : ℕ, ∃ (yk : W) (ck : ℚ_[p]),
            yk ∈ N ∧ y - ((p : ℚ_[p]) ^ k) • yk = ck • x₀ := by
          intro k
          obtain ⟨_, ⟨yk, hykN, rfl⟩, heq⟩ := hdiv k
          have hsub_mem : y - ((p : ℚ_[p]) ^ k) • yk ∈ L := by
            rw [← Submodule.Quotient.mk_eq_zero L]
            change π (y - ((p : ℚ_[p]) ^ k) • yk) = 0
            rw [map_sub, map_smul, sub_eq_zero]
            have h2 : ((p : ℤ_[p]) ^ k) • πZ yk = ((p : ℚ_[p]) ^ k) • π yk := by
              rw [← algebraMap_smul ℚ_[p] ((p : ℤ_[p]) ^ k), map_pow, map_natCast]; rfl
            exact (heq.symm.trans h2)
          obtain ⟨ck, hck⟩ := Submodule.mem_span_singleton.mp hsub_mem
          exact ⟨yk, ck, hykN, hck.symm⟩
        choose yseq cseq hyseq hcseq using hstep
        -- Show `(cseq k)` is Cauchy with `‖cseq m - cseq k‖ ≤ (p : ℝ)^(-(k : ℤ))` for `k ≤ m`.
        have hbound : ∀ k m : ℕ, k ≤ m → ‖cseq m - cseq k‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
          intro k m hkm
          have hdiff : (cseq m - cseq k) • x₀ =
              ((p : ℚ_[p]) ^ k) • (yseq k - ((p : ℤ_[p]) ^ (m - k)) • yseq m) := by
            have h1 := hcseq k
            have h2 := hcseq m
            rw [sub_smul, ← h1, ← h2]
            rw [← algebraMap_smul ℚ_[p] ((p : ℤ_[p]) ^ (m - k)), smul_sub, smul_smul,
              map_pow, map_natCast, ← pow_add, Nat.add_sub_cancel' hkm]
            abel
          have hmem : (((p : ℚ_[p]) ^ k)⁻¹ * (cseq m - cseq k)) • x₀ ∈ N := by
            rw [mul_smul, hdiff, smul_smul,
              inv_mul_cancel₀ (pow_ne_zero k (Nat.cast_ne_zero.mpr hp.out.ne_zero)), one_smul]
            exact N.sub_mem (hyseq k) (N.smul_mem _ (hyseq m))
          have hle1 := hline _ hmem
          rw [norm_mul, norm_inv, norm_pow, Padic.norm_p, inv_pow, inv_inv] at hle1
          have hp_pos : (0 : ℝ) < (p : ℝ) ^ k := pow_pos (by exact_mod_cast hp.out.pos) k
          have hle2 : ‖cseq m - cseq k‖ ≤ ((p : ℝ) ^ k)⁻¹ := by
            have hinv_pos : (0 : ℝ) < ((p : ℝ) ^ k)⁻¹ := inv_pos.mpr hp_pos
            have hmul := mul_le_mul_of_nonneg_left hle1 (le_of_lt hinv_pos)
            rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hp_pos), one_mul, mul_one] at hmul
            exact hmul
          simpa [zpow_neg, zpow_natCast] using hle2
        have hcauchy : CauchySeq cseq := by
          rw [Metric.cauchySeq_iff]
          intro ε hε
          -- Find `K` with `(p : ℝ)^(-K : ℤ) < ε`.
          have hlt1 : ((p : ℝ)⁻¹) < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
          have h0_le : (0 : ℝ) ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr (by exact_mod_cast Nat.zero_le p)
          obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hε hlt1
          refine ⟨K, fun m hm n hn => ?_⟩
          rw [dist_eq_norm]
          rcases le_total n m with hnm | hmn
          · calc ‖cseq m - cseq n‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := hbound n m hnm
              _ = ((p : ℝ)⁻¹) ^ n := by rw [zpow_neg, zpow_natCast, inv_pow]
              _ ≤ ((p : ℝ)⁻¹) ^ K := pow_le_pow_of_le_one h0_le (le_of_lt hlt1) hn
              _ < ε := hK
          · rw [norm_sub_rev]
            calc ‖cseq n - cseq m‖ ≤ (p : ℝ) ^ (-(m : ℤ)) := hbound m n hmn
              _ = ((p : ℝ)⁻¹) ^ m := by rw [zpow_neg, zpow_natCast, inv_pow]
              _ ≤ ((p : ℝ)⁻¹) ^ K := pow_le_pow_of_le_one h0_le (le_of_lt hlt1) hm
              _ < ε := hK
        obtain ⟨cinf, hcinf⟩ := cauchySeq_tendsto_of_complete hcauchy
        have hbound_inf : ∀ k : ℕ, ‖cinf - cseq k‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
          intro k
          have htend : Filter.Tendsto (fun m => ‖cseq m - cseq k‖) Filter.atTop (nhds ‖cinf - cseq k‖) :=
            (hcinf.sub tendsto_const_nhds).norm
          refine le_of_tendsto htend ?_
          filter_upwards [Filter.eventually_ge_atTop k] with m hm
          exact hbound k m hm
        -- `w := y - cinf • x₀` lies in `N` and is divisible by `p^k` in `N` for all `k`, hence `w = 0`.
        let z_of : ∀ k : ℕ, ℤ_[p] := fun k =>
          ⟨((p : ℚ_[p]) ^ k)⁻¹ * (cinf - cseq k), by
            show ‖((p : ℚ_[p]) ^ k)⁻¹ * (cinf - cseq k)‖ ≤ 1
            rw [norm_mul, norm_inv, norm_pow, Padic.norm_p, inv_pow, inv_inv]
            have h1 := hbound_inf k
            rw [zpow_neg, zpow_natCast] at h1
            have hp_pos : (0 : ℝ) < (p : ℝ) ^ k := pow_pos (by exact_mod_cast hp.out.pos) k
            calc (p : ℝ) ^ k * ‖cinf - cseq k‖ ≤ (p : ℝ) ^ k * ((p : ℝ) ^ k)⁻¹ :=
                  mul_le_mul_of_nonneg_left h1 (le_of_lt hp_pos)
              _ = 1 := mul_inv_cancel₀ (ne_of_gt hp_pos)⟩
        have hw_eq : ∀ k : ℕ, y - cinf • x₀ = ((p : ℤ_[p]) ^ k) • (yseq k - z_of k • x₀) := by
          intro k
          have h1 := hcseq k
          rw [← algebraMap_smul ℚ_[p] ((p : ℤ_[p]) ^ k), map_pow, map_natCast,
            smul_sub, ← algebraMap_smul ℚ_[p] (z_of k), smul_smul]
          have hzk : (p : ℚ_[p]) ^ k * algebraMap ℤ_[p] ℚ_[p] (z_of k) = cinf - cseq k := by
            change (p : ℚ_[p]) ^ k * (((p : ℚ_[p]) ^ k)⁻¹ * (cinf - cseq k)) = cinf - cseq k
            rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero k (Nat.cast_ne_zero.mpr hp.out.ne_zero)), one_mul]
          rw [hzk]
          have hy_eq : ((p : ℚ_[p]) ^ k) • yseq k = y - cseq k • x₀ := by
            rw [← h1]; abel
          rw [hy_eq, sub_smul]
          abel
        have hwN : y - cinf • x₀ ∈ N := by
          rw [hw_eq 0]
          simpa using N.sub_mem (hyseq 0) (N.smul_mem (z_of 0) hx₀N)
        have hw0 : y - cinf • x₀ = 0 := hNsep _ hwN fun k =>
          ⟨yseq k - z_of k • x₀, N.sub_mem (hyseq k) (N.smul_mem (z_of k) hx₀N), (hw_eq k).symm⟩
        have hy_mem_L : y ∈ L := by
          have hy_eq : y = cinf • x₀ := sub_eq_zero.mp hw0
          rw [hy_eq]
          exact Submodule.mem_span_singleton.mpr ⟨cinf, rfl⟩
        exact (Submodule.Quotient.mk_eq_zero L).mpr hy_mem_L
      -- By IH, `Nbar = N.map πZ` is FG. Also `N ⊓ ker πZ = ℤ_[p] • x₀` is FG.
      have hNbar_fg : Nbar.FG := ih (Module.finrank ℚ_[p] Q) hQ_lt Q rfl Nbar hNbar_sep
      have hker_fg : (N ⊓ LinearMap.ker πZ).FG := by
        have hker_eq : N ⊓ LinearMap.ker πZ = Submodule.span ℤ_[p] {x₀} := by
          apply le_antisymm
          · rintro v ⟨hvN, hvK⟩
            have hvL : v ∈ L := (Submodule.Quotient.mk_eq_zero L).mp hvK
            obtain ⟨q, rfl⟩ := Submodule.mem_span_singleton.mp hvL
            have hnorm : ‖q‖ ≤ 1 := hline q hvN
            let z : ℤ_[p] := ⟨q, hnorm⟩
            exact Submodule.mem_span_singleton.mpr ⟨z, (algebraMap_smul ℚ_[p] z x₀).symm⟩
          · rw [Submodule.span_singleton_le_iff_mem]
            exact ⟨hx₀N, (Submodule.Quotient.mk_eq_zero L).mpr (Submodule.subset_span (Set.mem_singleton x₀))⟩
        rw [hker_eq]
        exact Submodule.fg_span_singleton x₀
      exact Submodule.fg_of_fg_map_of_fg_inf_ker πZ hNbar_fg hker_fg

set_option maxHeartbeats 400000 in
/-- Any strongly divisible lattice `M ⊂ D_cris(dualRep ρ)` carrying an `AcrisIntegralLift`
(for a finite free `ℤ_[p]`-lattice `L` with `FiniteDimensional ℚ_[p] (Dcris (dualRep ρ))`)
is `Module.Finite` and `Module.Free` over `ℤ_[p]`. -/
theorem AcrisIntegralLift.finite_free_of_finiteDimensional
    {Γ : Type*} [Group Γ] [OverGp Γ p]
    {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    {κ : Type*} [Fintype κ] [DecidableEq κ] (bL : Module.Basis κ ℤ_[p] L)
    {ρ : Representation ℤ_[p] Γ L}
    [FiniteDimensional ℚ_[p] (Dcris (p := p) (dualRep ρ))]
    {M : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ))}
    {hM : IsStronglyDivisible (p := p) (dualRep ρ) M}
    (lift : AcrisIntegralLift (p := p) ρ hM) :
    Module.Finite ℤ_[p] hM.toFLModule.Carrier ∧ Module.Free ℤ_[p] hM.toFLModule.Carrier := by
  -- View `M` as a standard `Submodule ℤ_[p] (Dcris (dualRep ρ))` (same carrier, same `ℤ_[p]`-smul).
  let Mstd : Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ)) :=
    { carrier := M.carrier
      add_mem' := M.add_mem'
      zero_mem' := M.zero_mem'
      smul_mem' := fun r x hx => by
        rw [← Dcris.coeffAction_zp_eq_smul (p := p) (dualRep ρ) r x]
        exact @Submodule.smul_mem' _ _ _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ)) M r x hx }
  let eM : Mstd ≃ₗ[ℤ_[p]] hM.toFLModule.Carrier :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => Subtype.ext (Dcris.coeffAction_zp_eq_smul (p := p) (dualRep ρ) r x.1).symm }
  -- Prove `Mstd` is `p`-adically separated via `lift.toAcrisTensor` and `Acris` `p`-adic Hausdorffness.
  have hsep : ∀ x ∈ Mstd, (∀ k : ℕ, ∃ y ∈ Mstd, ((p : ℤ_[p]) ^ k) • y = x) → x = 0 := by
    intro x hx hdiv
    -- Show `lift.toAcrisTensor ⟨x, hx⟩ = 0` by checking all coordinates `bL j`.
    have htoA : lift.toAcrisTensor ⟨x, hx⟩ = 0 := by
      let bD := bL.dualBasis.baseChange (Acris (p := p))
      rw [← bD.sum_repr (lift.toAcrisTensor ⟨x, hx⟩)]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hcoord : bD.repr (lift.toAcrisTensor ⟨x, hx⟩) j = 0 := by
        -- Identify the `j`-th coordinate with `evalAt Acris (bL j) (lift.toAcrisTensor ⟨x, hx⟩)`.
        have heval : evalAt (p := p) (Acris (p := p)) (bL j) (lift.toAcrisTensor ⟨x, hx⟩) =
            bD.repr (lift.toAcrisTensor ⟨x, hx⟩) j := by
          conv_lhs => rw [← bD.sum_repr (lift.toAcrisTensor ⟨x, hx⟩)]
          rw [map_sum]
          have hterm : ∀ i : κ,
              evalAt (p := p) (Acris (p := p)) (bL j) (bD.repr (lift.toAcrisTensor ⟨x, hx⟩) i • bD i) =
                if i = j then bD.repr (lift.toAcrisTensor ⟨x, hx⟩) i else 0 := by
            intro i
            simp only [bD, Module.Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
              evalAt_tmul]
            by_cases hij : i = j
            · subst hij; simp
            · simp [hij]
          simp_rw [hterm]
          rw [Finset.sum_ite_eq']
          simp
        rw [← heval]
        refine IsHausdorff.haus' (I := Ideal.span {(p : Acris (p := p))})
          (self := (AcrisObj (p := p)).property.complete.toIsHausdorff) _ fun k => ?_
        obtain ⟨y, hy, hyx⟩ := hdiv k
        have hxy_sub : (⟨x, hx⟩ : M) = ((p : ℤ_[p]) ^ k) • (⟨y, hy⟩ : M) :=
          Subtype.ext ((Dcris.coeffAction_zp_eq_smul (p := p) (dualRep ρ) ((p : ℤ_[p]) ^ k) y).trans hyx).symm
        rw [SModEq.zero, Ideal.span_singleton_pow, Ideal.smul_top_eq_map]
        refine Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton.mpr ?_)
        refine ⟨evalAt (p := p) (Acris (p := p)) (bL j) (lift.toAcrisTensor ⟨y, hy⟩), ?_⟩
        rw [hxy_sub, map_smul, ← algebraMap_smul (Acris (p := p)) ((p : ℤ_[p]) ^ k)]
        exact ((evalAt (p := p) (Acris (p := p)) (bL j)).map_smul
          (algebraMap ℤ_[p] (Acris (p := p)) ((p : ℤ_[p]) ^ k)) _).trans (by simp)
      rw [hcoord, zero_smul]
    apply Subtype.ext
    rw [← lift.toBmax_eq ⟨x, hx⟩, htoA, map_zero]
    rfl
  have hfg : Mstd.FG := Submodule.fg_of_padic_separated (p := p) (V := Dcris (p := p) (dualRep ρ)) Mstd hsep
  have hfin : Module.Finite ℤ_[p] hM.toFLModule.Carrier := by
    have : Module.Finite ℤ_[p] Mstd := Module.Finite.iff_fg.mpr hfg
    exact Module.Finite.equiv eM
  have htf : NoZeroSMulDivisors ℤ_[p] hM.toFLModule.Carrier := by
    refine ⟨fun {c m} hcm => ?_⟩
    by_cases hc : c = 0
    · exact Or.inl hc
    · right
      apply Subtype.ext
      have h1 : (algebraMap ℤ_[p] ℚ_[p] c) • m.1 = 0 := by
        rw [algebraMap_smul, ← Dcris.coeffAction_zp_eq_smul (p := p) (dualRep ρ) c m.1]
        exact congrArg Subtype.val hcm
      have hcQ : algebraMap ℤ_[p] ℚ_[p] c ≠ 0 := fun h0 =>
        hc (Subtype.val_injective (by simpa using h0))
      exact (smul_eq_zero.mp h1).resolve_left hcQ
  let _ : AddCommGroup hM.toFLModule.Carrier := hM.toFLModule.addCommGroup
  exact ⟨hfin, Module.free_of_finite_type_torsion_free' (R := ℤ_[p]) (M := hM.toFLModule.Carrier)⟩

/-- For any full finitely generated `Γ`-stable lattice `L₀ ⊂ ℚ_[p] ⊗ L`, `D_cris(L₀^∨)` is
finite-dimensional over `ℚ_[p]` whenever `D_cris(L^∨)` is. -/
lemma Dcris.finiteDimensional_of_fullLattice
    {Γ : Type*} [Group Γ] [OverGp Γ p]
    {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ_[p] L)
    {ρ : Representation ℤ_[p] Γ L}
    [FiniteDimensional ℚ_[p] (Dcris (p := p) (dualRep ρ))]
    {L₀ : Submodule ℤ_[p] (ℚ_[p] ⊗[ℤ_[p]] L)}
    (hL₀_gal : ∀ (g : Γ) (v : ℚ_[p] ⊗[ℤ_[p]] L), v ∈ L₀ → rationalRep (p := p) ρ g v ∈ L₀)
    (hL₀_fg : L₀.FG)
    (hL₀_full : ∀ v : ℚ_[p] ⊗[ℤ_[p]] L, ∃ k : ℕ, ((p : ℚ_[p]) ^ k) • v ∈ L₀) :
    FiniteDimensional ℚ_[p] (Dcris (p := p) (dualRep (sublatticeRep (rationalRep (p := p) ρ) L₀ hL₀_gal))) := by
  let ρ₀ := sublatticeRep (rationalRep (p := p) ρ) L₀ hL₀_gal
  let L_in_V : Submodule ℤ_[p] (ℚ_[p] ⊗[ℤ_[p]] L) := LinearMap.range (latticeEmbedV (p := p) (L := L))
  have hfg_L : L_in_V.FG := by
    have : L_in_V = Submodule.map (latticeEmbedV (p := p) (L := L)) ⊤ := LinearMap.range_eq_map _
    rw [this]
    exact (Module.Finite.of_basis b).fg_top.map (latticeEmbedV (p := p) (L := L))
  have hspan_L : ∀ v : ℚ_[p] ⊗[ℤ_[p]] L, ∃ k : ℕ, ((p : ℚ_[p]) ^ k) • v ∈ L_in_V := by
    let bQ := b.baseChange ℚ_[p]
    intro v
    choose k z hkz using fun i : ι => exists_pow_p_mul_mem_zp_o5 (p := p) (bQ.repr v i)
    let K : ℕ := Finset.univ.sup k
    refine ⟨K, ∑ i : ι, ((p : ℤ_[p]) ^ (K - k i) * z i) • b i, ?_⟩
    change (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] (∑ i : ι, ((p : ℤ_[p]) ^ (K - k i) * z i) • b i) =
      ((p : ℚ_[p]) ^ K) • v
    conv_rhs => rw [← bQ.sum_repr v, Finset.smul_sum]
    rw [tmul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hle : k i ≤ K := Finset.le_sup (f := k) (Finset.mem_univ i)
    rw [TensorProduct.tmul_smul, ← algebraMap_smul ℚ_[p], Module.Basis.baseChange_apply,
      TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul, mul_one, mul_one]
    congr 1
    calc algebraMap ℤ_[p] ℚ_[p] ((p : ℤ_[p]) ^ (K - k i) * z i)
        = (p : ℚ_[p]) ^ (K - k i) * (z i : ℚ_[p]) := by simp
      _ = (p : ℚ_[p]) ^ (K - k i) * ((p : ℚ_[p]) ^ (k i) * bQ.repr v i) := by rw [← hkz i]
      _ = (p : ℚ_[p]) ^ K * bQ.repr v i := by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
  obtain ⟨a, b_pow, ha, hb⟩ :=
    exists_pow_p_le_lattice_le (p := p) L_in_V L₀ hfg_L hL₀_fg hspan_L hL₀_full
  have hu₁_ex : ∀ ℓ₀ : L₀, ∃ ℓ : L, (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] ℓ = ((p : ℚ_[p]) ^ b_pow) • ℓ₀.1 :=
    fun ℓ₀ => hb ℓ₀.1 ℓ₀.2
  choose u₁Fun hu₁Fun using hu₁_ex
  let u₁ : L₀ →ₗ[ℤ_[p]] L :=
    { toFun := u₁Fun
      map_add' := fun x y => latticeEmbedV_inj (p := p) b (by
        change (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] u₁Fun (x + y) = (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] (u₁Fun x + u₁Fun y)
        rw [tmul_add, hu₁Fun, hu₁Fun, hu₁Fun, ← smul_add]; rfl)
      map_smul' := fun c x => latticeEmbedV_inj (p := p) b (by
        change (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] u₁Fun (c • x) = (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] (c • u₁Fun x)
        rw [TensorProduct.tmul_smul, hu₁Fun, hu₁Fun, smul_comm]; rfl) }
  have hu₁_gal : ∀ (g : Γ) (x : L₀), u₁ (ρ₀ g x) = ρ g (u₁ x) := fun g x =>
    latticeEmbedV_inj (p := p) b (by
      change (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] u₁Fun (ρ₀ g x) = (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] ρ g (u₁Fun x)
      rw [hu₁Fun (ρ₀ g x)]
      have hr : (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] ρ g (u₁Fun x) =
          rationalRep (p := p) ρ g ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] u₁Fun x) := by simp [rationalRep]
      rw [hr, hu₁Fun x]
      change ((p : ℚ_[p]) ^ b_pow) • rationalRep (p := p) ρ g x.1 =
        rationalRep (p := p) ρ g (((p : ℚ_[p]) ^ b_pow) • x.1)
      generalize x.1 = v
      induction v using TensorProduct.inductionOn with
      | tmul q ℓ => simp [rationalRep, smul_tmul']
      | add v₁ v₂ hv₁ hv₂ => simp only [map_add, smul_add, hv₁, hv₂])
  let u₂ : L →ₗ[ℤ_[p]] L₀ :=
    { toFun := fun ℓ => ⟨((p : ℚ_[p]) ^ a) • ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] ℓ), ha _ ⟨ℓ, rfl⟩⟩
      map_add' := fun ℓ₁ ℓ₂ => Subtype.ext (by dsimp only; rw [tmul_add, smul_add]; rfl)
      map_smul' := fun c ℓ => Subtype.ext (by
        change ((p : ℚ_[p]) ^ a) • ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] (c • ℓ)) =
          c • (((p : ℚ_[p]) ^ a) • ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] ℓ))
        rw [TensorProduct.tmul_smul, smul_comm]) }
  have hu₂_gal : ∀ (g : Γ) (ℓ : L), u₂ (ρ g ℓ) = ρ₀ g (u₂ ℓ) := fun g ℓ => Subtype.ext (by
    change ((p : ℚ_[p]) ^ a) • ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] ρ g ℓ) =
      rationalRep (p := p) ρ g (((p : ℚ_[p]) ^ a) • ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] ℓ))
    simp [rationalRep, smul_tmul'])
  have h12 : ∀ ℓ : L, u₁ (u₂ ℓ) = ((p : ℤ_[p]) ^ (a + b_pow)) • ℓ := fun ℓ =>
    latticeEmbedV_inj (p := p) b (by
      change (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] u₁Fun (u₂ ℓ) = (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] (((p : ℤ_[p]) ^ (a + b_pow)) • ℓ)
      rw [hu₁Fun (u₂ ℓ), TensorProduct.tmul_smul]
      change ((p : ℚ_[p]) ^ b_pow) • (((p : ℚ_[p]) ^ a) • ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] ℓ)) =
        ((p : ℤ_[p]) ^ (a + b_pow)) • ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] ℓ)
      rw [← algebraMap_smul ℚ_[p] ((p : ℤ_[p]) ^ (a + b_pow)), smul_smul, ← pow_add,
        add_comm b_pow a, map_pow, map_natCast])
  have h21 : ∀ x : L₀, u₂ (u₁ x) = ((p : ℤ_[p]) ^ (a + b_pow)) • x := fun x => Subtype.ext (by
    change ((p : ℚ_[p]) ^ a) • ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] u₁Fun x) = ((p : ℤ_[p]) ^ (a + b_pow)) • x.1
    rw [hu₁Fun x, smul_smul, ← pow_add, ← algebraMap_smul ℚ_[p] ((p : ℤ_[p]) ^ (a + b_pow)),
      map_pow, map_natCast])
  let eD := Dcris.latticeDualEquiv (p := p) a b_pow u₁ hu₁_gal u₂ hu₂_gal h12 h21
  exact Module.Finite.equiv eD

set_option maxHeartbeats 600000 in
/-- **Chart-Free Crystalline-To-Initial-Lattice Realization Theorem**:
For any finite free `ℤ_[p]`-lattice `L` of arbitrary rank `d` with `IsCrystalline (dualRep ρ)`
(Hodge–Tate weights in `[0, p - 2]`, surjective `toGp`, e.g. `Γ = Gp p`), there exist:
- a strongly divisible lattice `M₀ ⊂ D_cris(L^∨)`,
- a `B_cris`-comparison isomorphism `eComp` satisfying all compatibilities,
- a full-rank `Γ`-stable initial lattice `L₀ ⊂ ℚ_[p] ⊗ L`,
- a transported strongly divisible lattice `M₀_L₀ ⊂ D_cris(L₀^∨)` (saturated), and
- an explicit `AcrisIntegralLift` `lift₀`,
such that:
1. `lift₀.evalL : L₀ → T_cris^*(M₀_L₀, A_cris)` is bijective (and `Γ`-equivariant), and
2. `lift₀.evalLMod n : L₀ / p^n L₀ → T_cris^*(M₀_L₀ / p^n, A_cris / p^n)` is bijective for all `n : ℕ`.

The proof does not import, directly or transitively, `KummerChartExistence`,
`FixedRatios`, `Regularity`, `CupOrthogonalityBounds`, or `CupProductBound`. -/
theorem chartFree_initialLattice_realization_of_isCrystalline
    {Γ : Type*} [Group Γ] [OverGp Γ p]
    {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ_[p] L)
    {ρ : Representation ℤ_[p] Γ L}
    (hcris : IsCrystalline (p := p) (dualRep ρ))
    (hfil_zero : Dcris.hodgeFil (p := p) (dualRep ρ) 0 = ⊤)
    (hfil_top : Dcris.hodgeFil (p := p) (dualRep ρ) ((p - 1 : ℕ) : ℤ) = ⊥)
    (hsurj : Function.Surjective (OverGp.toGp (Γ := Γ) (p := p))) :
    ∃ (M₀ : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ)))
      (_hM₀ : IsStronglyDivisible (p := p) (dualRep ρ) M₀)
      (L₀ : Submodule ℤ_[p] (ℚ_[p] ⊗[ℤ_[p]] L))
      (hL₀_gal : ∀ (g : Γ) (v : ℚ_[p] ⊗[ℤ_[p]] L), v ∈ L₀ → rationalRep (p := p) ρ g v ∈ L₀),
      let ρ₀ := sublatticeRep (rationalRep (p := p) ρ) L₀ hL₀_gal
      ∃ (M₀_L₀ : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ₀)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ₀)))
        (hM₀_L₀ : IsStronglyDivisible (p := p) (dualRep ρ₀) M₀_L₀)
        (lift₀ : AcrisIntegralLift (p := p) ρ₀ hM₀_L₀),
        Function.Bijective lift₀.evalL ∧
        (∀ n : ℕ, Function.Bijective (lift₀.evalLMod n)) ∧
        (∀ (g : Γ) (ℓ₀ : L₀), lift₀.evalL (ρ₀ g ℓ₀) =
          TcrisHom.galAction hM₀_L₀.toFLModule
            ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))) g (lift₀.evalL ℓ₀)) ∧
        (∀ (v : ℚ_[p] ⊗[ℤ_[p]] L), ∃ k : ℕ, ((p : ℚ_[p]) ^ k) • v ∈ L₀) ∧
        (hM₀_L₀.toFLModule).toFilteredModule.IsSaturated := by
  -- Step 1: Fontaine Weak Admissibility + Laffaille Boundedness + `B_cris`-comparison (`O4CrystallineComparison`).
  have hK0 := BmaxFixed.eq_Qp_of_surjective_toGp (p := p) hsurj
  have hunram := isUnramifiedBase_of_surjective_toGp (p := p) hsurj
  have hfd_D : FiniteDimensional ℚ_[p] (Dcris (p := p) (dualRep ρ)) :=
    (Dcris.finiteDimensional_and_finrank_of_isCrystalline (p := p) b.dualBasis hcris hK0 hunram).1
  have hwa := Dcris.isWeaklyAdmissible_of_isCrystalline_of_surjective_toGp
    (p := p) (dualRep ρ) hcris hfil_zero hfil_top hsurj
  let D := Dcris.toFilteredPhiModule (p := p) (dualRep ρ) hfil_zero hfil_top
  obtain ⟨M, hM_full, -, hM_eq⟩ := D.exists_stronglyDivisible_of_isWeaklyAdmissible hwa.1 hwa
  let M₀ := Dcris.toCoeffSubmodule (p := p) (dualRep ρ) M
  let hM₀ := Dcris.isStronglyDivisible_of_laffailleOp_eq (p := p) (dualRep ρ) hfil_zero hfil_top M hM_eq
  have hM₀_full : ∀ x : Dcris (p := p) (dualRep ρ), ∃ k : ℕ, ((p : ℚ_[p]) ^ k) • x ∈ M₀ := by
    intro x
    have hx : x ∈ Submodule.span ℚ_[p] (M : Set (Dcris (p := p) (dualRep ρ))) := by
      rw [hM_full.2]; trivial
    refine Submodule.span_induction (p := fun y _ => ∃ k : ℕ, ((p : ℚ_[p]) ^ k) • y ∈ M) ?_ ?_ ?_ ?_ hx
    · intro y hy; exact ⟨0, by simpa using hy⟩
    · exact ⟨0, by simp⟩
    · rintro y₁ y₂ _ _ ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
      refine ⟨max k₁ k₂, ?_⟩
      rw [smul_add]
      refine M.add_mem ?_ ?_
      · have h1 : ((p : ℚ_[p]) ^ max k₁ k₂) • y₁ =
            ((p : ℤ_[p]) ^ (max k₁ k₂ - k₁)) • (((p : ℚ_[p]) ^ k₁) • y₁) := by
          rw [← algebraMap_smul ℚ_[p] ((p : ℤ_[p]) ^ (max k₁ k₂ - k₁)), smul_smul, map_pow,
            map_natCast, ← pow_add, Nat.sub_add_cancel (le_max_left k₁ k₂)]
        rw [h1]; exact M.smul_mem _ hk₁
      · have h2 : ((p : ℚ_[p]) ^ max k₁ k₂) • y₂ =
            ((p : ℤ_[p]) ^ (max k₁ k₂ - k₂)) • (((p : ℚ_[p]) ^ k₂) • y₂) := by
          rw [← algebraMap_smul ℚ_[p] ((p : ℤ_[p]) ^ (max k₁ k₂ - k₂)), smul_smul, map_pow,
            map_natCast, ← pow_add, Nat.sub_add_cancel (le_max_right k₁ k₂)]
        rw [h2]; exact M.smul_mem _ hk₂
    · rintro q y _ ⟨k, hk⟩
      obtain ⟨m, z, hmz⟩ := exists_pow_p_mul_mem_zp_o5 (p := p) q
      refine ⟨m + k, ?_⟩
      have h1 : ((p : ℚ_[p]) ^ (m + k)) • (q • y) = z • (((p : ℚ_[p]) ^ k) • y) := by
        rw [smul_smul, ← algebraMap_smul ℚ_[p] z, smul_smul, pow_add, mul_assoc,
          mul_comm ((p : ℚ_[p]) ^ k), ← mul_assoc, hmz]
        rfl
      rw [h1]; exact M.smul_mem z hk
  let eM : M ≃ₗ[ℤ_[p]] hM₀.toFLModule.Carrier :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => Subtype.ext (Dcris.coeffAction_zp_eq_smul (p := p) (dualRep ρ) r x.1).symm }
  have hfin_M : Module.Finite ℤ_[p] M := Module.Finite.iff_fg.mpr hM_full.1
  have hfin_M₀ : Module.Finite ℤ_[p] hM₀.toFLModule.Carrier := Module.Finite.equiv eM
  have htf_M : NoZeroSMulDivisors ℤ_[p] M := by
    refine ⟨fun {c m} hcm => ?_⟩
    by_cases hc : c = 0
    · exact Or.inl hc
    · right
      apply Subtype.ext
      have h1 : (algebraMap ℤ_[p] ℚ_[p] c) • m.1 = 0 := by
        rw [algebraMap_smul]; exact congrArg Subtype.val hcm
      have hcQ : algebraMap ℤ_[p] ℚ_[p] c ≠ 0 := fun h0 => hc (Subtype.val_injective (by simpa using h0))
      exact (smul_eq_zero.mp h1).resolve_left hcQ
  have hfree_M : Module.Free ℤ_[p] M := Module.free_of_finite_type_torsion_free'
  have hfree_M₀ : Module.Free ℤ_[p] hM₀.toFLModule.Carrier := Module.Free.of_equiv eM
  -- `B_cris`-comparison isomorphism (`O4CrystallineComparison`) and all four compatibilities.
  let eComp := hM₀.bcrisCompEquiv_of_isCrystalline b.dualBasis hcris hK0 hunram hM₀_full
  let heComp_gal := hM₀.bcrisCompEquiv_gal_one_tmul b.dualBasis hcris hK0 hunram hM₀_full
  let heComp_frob := hM₀.bcrisCompEquiv_frob_one_tmul b.dualBasis hcris hK0 hunram hM₀_full
  let heComp_toBmax := hM₀.bcrisCompEquiv_toBmax b.dualBasis hcris hK0 hunram hM₀_full
  let hfil0 := fun f i =>
    hM₀.bcrisCompEquiv_compToBcrisDual_mem_BdRPlus b.dualBasis hcris hK0 hunram hM₀_full f (b.dualBasis i)
  -- Step 2: Initial lattice realization (`O3FiniteLevelRealization`, `evalL` bijective).
  let L₀ := hM₀.initialLattice b eComp heComp_frob hfil0
  have hL₀_gal := hM₀.initialLattice_gal_stable b eComp heComp_gal heComp_frob hfil0
  obtain ⟨M₀_L₀, hM₀_L₀, lift₀, hbij, hgal, hfull, hsat⟩ :=
    initialLattice_acrisIntegralLift_and_evalL_bijective_unconditional (p := p) (Γ := Γ)
      b hM₀ eComp heComp_gal heComp_frob heComp_toBmax hfil0
  -- Step 3: Deduce `Module.Finite` & `Module.Free` for `hM₀_L₀.toFLModule.Carrier` and get `evalLMod n` bijective.
  have hfinrank_M₀ : Module.finrank ℤ_[p] hM₀.toFLModule.Carrier = Fintype.card ι := by
    have : Nontrivial (Bcris (p := p)) :=
      RingHom.domain_nontrivial
        ((algebraMap (Bmax (p := p)) (BdR (p := p))).comp (Bcris.toBmax (p := p)).toRingHom)
    let bM := Module.Free.chooseBasis ℤ_[p] hM₀.toFLModule.Carrier
    let bM_B := bM.baseChange (Bcris (p := p))
    let bD_B := b.dualBasis.baseChange (Bcris (p := p))
    have hcard_eq : Fintype.card (Module.Free.ChooseBasisIndex ℤ_[p] hM₀.toFLModule.Carrier) =
        Fintype.card ι := by
      have h1 := Module.finrank_eq_card_basis bM_B
      have h2 := Module.finrank_eq_card_basis bD_B
      rw [eComp.finrank_eq, h2] at h1
      exact h1.symm
    rw [Module.finrank_eq_card_basis bM, hcard_eq]
  let bT : Module.Basis (Fin (Fintype.card ι)) ℤ_[p]
      (TcrisHom hM₀.toFLModule ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ)))) :=
    TcrisHom.basisOfCardModOne_unconditional (p := p) (Γ := Γ)
      hM₀.toFLModule hM₀.sat_p_zp (Fintype.card ι) hfinrank_M₀
  let b₀ : Module.Basis (Fin (Fintype.card ι)) ℤ_[p] L₀ :=
    bT.map (hM₀.initialLatticeEquiv b eComp heComp_frob hfil0)
  have hL₀_fg : L₀.FG := by
    have : Module.Finite ℤ_[p] L₀ := Module.Finite.of_basis b₀
    simpa using (Module.Finite.fg_top (R := ℤ_[p]) (M := L₀)).map L₀.subtype
  have hfd_D0 : FiniteDimensional ℚ_[p]
      (Dcris (p := p) (dualRep (sublatticeRep (rationalRep (p := p) ρ) L₀ hL₀_gal))) :=
    Dcris.finiteDimensional_of_fullLattice (p := p) b hL₀_gal hL₀_fg hfull
  obtain ⟨hfin_M₀L₀, hfree_M₀L₀⟩ :=
    AcrisIntegralLift.finite_free_of_finiteDimensional (p := p) b₀ lift₀
  have : Module.Finite ℤ_[p] hM₀_L₀.toFLModule.Carrier := hfin_M₀L₀
  have : Module.Free ℤ_[p] hM₀_L₀.toFLModule.Carrier := hfree_M₀L₀
  have hbij_mod : ∀ n : ℕ, Function.Bijective (lift₀.evalLMod n) :=
    AcrisIntegralLift.evalLMod_bijective_of_evalL_bijective_unconditional (p := p) (Γ := Γ) lift₀ hbij
  exact ⟨M₀, hM₀, L₀, hL₀_gal, M₀_L₀, hM₀_L₀, lift₀, hbij, hbij_mod, hgal, hfull, hsat⟩

end CompleteChartFreeStack

/-! ============================================================================================
## Section 4: Concrete Chart-Free Examples (`f = 2` Unramified Extension & Rank-2 Realization)
============================================================================================ -/

section ChartFreeRegressions

variable {p : ℕ} [hp : ThePrime p]

/-- Concrete chart-free example for `f = 2` (unramified quadratic extension `ℚ_[p](μ_{p^2 - 1})`):
`IsUnramifiedBase` holds and `Module.finrank ℚ_[p] (BmaxFixed (unramifiedSubgroup p 2)) = 2`. -/
theorem regression_unramified_f2_chartFree :
    let f2 : ℕ+ := ⟨2, by decide⟩
    IsUnramifiedBase (p := p) (unramifiedSubgroup p f2) ∧
      Module.finrank ℚ_[p] (BmaxFixed (p := p) (unramifiedSubgroup p f2)) = 2 ∧
      Module.finrank ℚ_[p] (unramifiedField p f2) = 2 := by
  intro f2
  exact ⟨isUnramifiedBase_unramifiedSubgroup (p := p) f2,
   BmaxFixed.finrank_unramifiedSubgroup (p := p) f2,
   unramifiedField.finrank_eq (p := p) f2⟩

end ChartFreeRegressions

end New.Congruences.FontaineLaffaille
