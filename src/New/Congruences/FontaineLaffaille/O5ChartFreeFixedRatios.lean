/-
Copyright (c) 2026 Park Junhu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Park Junhu
-/
import Lib.PadicHodge.TateSen
import Lib.PadicHodge.Kisin.Charts
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Separable

/-!
# Chart-Free Fixed-Ratio Theory, `B_max^Γ ⊆ W(𝔽_q)[1/p]`, and General Unramified Base `f ≥ 1`

The results of this module do not depend, directly or transitively, on
`Lib.PadicHodge.Crystalline.FixedRatios` and `Lib.PadicHodge.Kisin.KummerChartExistence`
(nor on `CupOrthogonalityBounds` and `CupProductBound`).

## Main results

1. **Chart-free bounded poles and `φ`-fixed kernel (`Section 1`)**:
   - `New.Period.pow_smul_mem_range_BPlus_chartFree`
   - `New.Period.Bmax.exists_padic_eq_of_frobEnd_fixed_chartFree`

2. **Chart-free `BmaxFixed Γ ⊆ W(𝔽_q)[1/p]` via Ax–Sen–Tate (`Section 2`)**:
   - `BmaxFixedCF.mem_localFieldOf`: `B_max^Γ ↪ K = localFieldOf Γ` inside `B_dR`, using
     `New.Period.BdR.exists_sub_mem_of_smul_sub_mem` (Ax–Sen–Tate, `Lib.PadicHodge.TateSen`).
   - `BmaxFixedCF.mem_BdRPlus`: every element of `B_max^Γ` lies in `B_dR⁺`.
   - `BmaxFixedCF.instFiniteDimensional` & `BmaxFixedCF.instField`: `B_max^Γ` is a finite-dimensional
     field over `ℚ_[p]` (without `fontaine_regularity` or Kummer charts).
   - `BmaxFixedCF.exists_witt_chartFree` & `Bmax.exists_witt_of_fixed_near_one_chartFree`:
     every element of `B_max^Γ` (or `B_max` fixed near `1`) lies in `W(𝔽_{p^f})[1/p]`, via
     finite-order Frobenius + `pow_smul_mem_range_BPlus_chartFree` + `exists_Ainf_eq_of_contraction`.
   - `BmaxFixedCF.exists_p_zpow_mul_ainfUnit_chartFree`: every nonzero `a ∈ B_max^Γ` factors as
     `p ^ m * u` with `m : ℤ` and `u ∈ A_infˣ`.

3. **Chart-free `IsUnramifiedBase Γ` for arbitrary unramified residue degree `f ≥ 1` (`Section 3`)**:
   - `exists_teichmuller_eq_of_pow_eq`: every root `ζ ∈ ℚ̄_p` of `X^{p^f} - X` coincides in `B_dR`
     with the Teichmüller lift `[x] ∈ A_inf ↪ B_max` of a unique `x ∈ flatFq f`.
   - `unramifiedField p f`: the unramified extension `ℚ_[p](μ_{p^f - 1}) ⊆ ℚ̄_p` of degree `f ≥ 1`.
   - `isUnramifiedBaseCF_of_isUnramifiedLocalField`: `IsUnramifiedBaseCF Γ` holds
     whenever `localFieldOf Γ` is generated over `ℚ_[p]` by roots of `X^{p^f} - X` (in particular
     whenever `localFieldOf Γ = unramifiedField p f` for any `f : ℕ+`, or for the canonical
     unramified subgroup `unramifiedSubgroup p f ≤ Gp p`).
-/

noncomputable section

/-! ## Section 1: Chart-Free Bounded Poles and `Bmax.exists_padic_eq_of_frobEnd_fixed` -/

namespace New.Period

open Algebra IsScalarTower IsLocalization.Away algebraMap Function

variable {p : ℕ} [ThePrime p]

/-- Chart-free version of `New.Period.pow_smul_mem_range_BPlus`:
Let `y ∈ B_max`, `a ∈ ℕ`, and let `ν ∈ A_inf` be divisible by `μ`. If the image of `φ^n(y)` in
`B_dR` lies in `t^(-a) B_dR⁺` for every `n ≥ 0`, then `ν^a y` lies in the image of `B⁺`. -/
lemma pow_smul_mem_range_BPlus_chartFree (y : Bmax) (a : ℕ) {ν : Ainf} (hν : mu ∣ ν)
    (hy : ∀ n : ℕ, ↑((⟨Multiplicative.ofAdd n, 1⟩ : FrobGal) • y) ∈ hodgeFil (-a)) :
    ∃ c : BPlus, c = ν ^ a • y := by
  obtain ⟨s, hs⟩ : ∃ s : Ainf, ν = mu * s := hν
  obtain ⟨N, c, hc⟩ : ∃ (N : ℕ) (c : BPlus),
      ν ^ a • y * algebraMap BPlus Bmax (mu : BPlus) ^ N = algebraMap BPlus Bmax c :=
    surj (mu : BPlus) (ν ^ a • y)
  induction N generalizing c with
  | zero => exact ⟨c, by simpa using hc.symm⟩
  | succ N ih =>
    obtain ⟨d, rfl⟩ : (mu : BPlus) ∣ c := by
      refine c.dvd_of_thetaBPlus_frobEnd_eq_zero mu_dvd_of_theta_frobEnd fun n ↦ ?_
      rw [← thetaBdR_algebraMap_BPlus, ← algebraMap_mem_hodgeFil_one_iff]
      set w : BdRPlus := ↑(frobEnd^[n] s ^ a) * ↑(frobEnd^[n] mu) ^ (a + (N + 1)) with hw
      have h_eq :
          (((frobEnd^[n] c : BPlus) : BdRPlus) : BdR) = ↑((⟨.ofAdd n, 1⟩ : FrobGal) • y) * ↑w := by
        have hc_frob : (((⟨.ofAdd n, 1⟩ : FrobGal) • algebraMap BPlus Bmax c : Bmax) : BdR) =
            (((⟨.ofAdd n, 1⟩ : FrobGal) •
              (ν ^ a • y * algebraMap BPlus Bmax (mu : BPlus) ^ (N + 1)) : Bmax) : BdR) := by
          rw [hc]
        simpa [hs, hw, smul_def, ← algebraMap_apply, FrobGal.smul_def, pow_add, mul_pow,
          mul_comm, mul_left_comm, mul_assoc] using hc_frob
      have h_xi : xi ∣ frobEnd^[n] mu := theta_eq_zero_iff_xi_dvd.mp (theta_iterate_frobEnd_mu n)
      have hw_mem : (w : BdR) ∈ hodgeFil (a + (N + 1) : ℕ) :=
        algebraMap_mem_hodgeFil_iff_xi_pow_dvd.mpr
          ((pow_dvd_pow_of_dvd (map_dvd _ h_xi) _).mul_left _)
      simpa only [h_eq] using hodgeFil_anti (by lia) (mul_mem_hodgeFil (hy n) hw_mem)
    refine ih d ((algebraMap_isUnit (mu : BPlus)).mul_left_cancel ?_)
    rw [← map_mul, ← hc]
    ring

/-- Chart-free version of `New.Period.Bmax.exists_padic_eq_of_frobEnd_fixed`:
an element `y ∈ B_max` with `φ(y) = y` whose image in `B_dR` lies in `B_dR⁺` belongs to `ℚ_[p]`. -/
lemma Bmax.exists_padic_eq_of_frobEnd_fixed_chartFree {y : Bmax} (hy : frobEnd y = y) {x : BdRPlus}
    (hx : (y : BdR) = x) :
    ∃ a : ℚ_[p], a = y := by
  have h_mem (n : ℕ) :
      ↑((⟨Multiplicative.ofAdd n, 1⟩ : FrobGal) • y) ∈ hodgeFil (-((0 : ℕ) : ℤ)) := by
    simp [FrobGal.smul_def, iterate_fixed hy, hx]
  obtain ⟨c, rfl⟩ : ∃ c : BPlus, c = y := by
    simpa using pow_smul_mem_range_BPlus_chartFree y 0 dvd_rfl h_mem
  have hc : frobEnd c = c := by simpa [injective_BPlus_Bmax.eq_iff] using hy
  obtain ⟨m, w, hw⟩ : ∃ (m : ℕ) (w : Amax), p ^ m * c = w := c.exists_p_pow_mul_eq_amax
  have h_amax : ∀ v ∈ ({p ^ m * c} : Set BPlus), v ∈ amaxImage :=
    fun v hv ↦ ⟨w, hw.symm.trans hv.symm⟩
  have h_frob : ∀ v ∈ ({p ^ m * c} : Set BPlus),
      ∃ w ∈ ({p ^ m * c} : Set BPlus), xi ^ 0 • v = (1 : Ainf) • frobEnd w := by
    simp [hc]
  obtain ⟨a, ha⟩ : ∃ a : Ainf, a = p ^ 1 * (p ^ m * c) :=
    exists_Ainf_eq_of_contraction {p ^ m * c} 0 1 h_amax h_frob _ rfl
  have ha_fixed : frobEnd a = a := (coe_inj _ BPlus).mp (by simp [← frobEnd_algebraMap, ha, hc])
  obtain ⟨b, rfl⟩ : ∃ b : ℤ_[p], algebraMap ℤ_[p] Ainf b = a :=
    exists_algebraMap_eq_of_frobenius_eq a (by rwa [← frobEnd_eq_frobenius])
  refine ⟨b / (p * p ^ m), (coe_inj _ BdR).mp ?_⟩
  simpa [field, algebraMap_apply _ ℚ_[p] BdR b, NeZero.ne, ← algebraMap_apply] using
    congrArg (algebraMap BPlus BdR) ha

end New.Period

/-! ## Section 2: Chart-Free `BmaxFixed Γ ⊆ W(𝔽_q)[1/p]` via Ax–Sen–Tate -/

namespace New.Congruences.FontaineLaffaille.O5ChartFree

open New New.Period New.Lift Algebra IsScalarTower algebraMap

section BmaxFixedChartFree

variable {p : ℕ} [hp : ThePrime p] {Γ : Type*} [Group Γ] [𝒥 : OverGp Γ p]

/-- The `ℚ_[p]`-subalgebra `B_max^Γ` of elements of `B_max` fixed by `toGp g` for all `g : Γ`.
Definitionally identical to `BmaxFixed Γ`. -/
def BmaxFixedCF (Γ : Type*) [Group Γ] [OverGp Γ p] : Subalgebra ℚ_[p] (Bmax (p := p)) where
  carrier := {b : Bmax (p := p) | ∀ g : Γ, toGp g • b = b}
  mul_mem' {a b} ha hb g := by rw [smul_mul', ha g, hb g]
  one_mem' g := smul_one (toGp g)
  add_mem' {a b} ha hb g := by rw [smul_add, ha g, hb g]
  zero_mem' g := smul_zero (toGp g)
  algebraMap_mem' c g := by
    rw [Algebra.algebraMap_eq_smul_one, smul_comm, smul_one]

lemma BmaxFixedCF.mem_iff {b : Bmax (p := p)} :
    b ∈ BmaxFixedCF (p := p) Γ ↔ ∀ g : Γ, toGp g • b = b := Iff.rfl

/-- Frobenius `φ` on `BmaxFixedCF Γ`, induced by `frobEnd` on `Bmax`. -/
def BmaxFixedCF.frob (Γ : Type*) [Group Γ] [OverGp Γ p] :
    BmaxFixedCF (p := p) Γ →ₐ[ℚ_[p]] BmaxFixedCF (p := p) Γ where
  toFun b := ⟨frobEnd b.1, fun g => by rw [smul_frobEnd, b.2 g]⟩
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

/-- **Ax–Sen–Tate for `B_max^Γ`**: every element of `B_max^Γ` maps into `localFieldOf Γ` inside
`B_dR`. Uses only `New.Period.BdR.exists_sub_mem_of_smul_sub_mem` (`Lib.PadicHodge.TateSen`). -/
theorem BmaxFixedCF.mem_localFieldOf (c : BmaxFixedCF (p := p) Γ) :
    ∃ a : localFieldOf (p := p) Γ,
      algebraMap (Bmax (p := p)) (BdR (p := p)) c.1 =
        algebraMap (PadicAlgCl p) (BdR (p := p)) a.1 := by
  have hfix : ∀ g : Γ,
      toGp g • algebraMap (Bmax (p := p)) (BdR (p := p)) c.1 -
        algebraMap (Bmax (p := p)) (BdR (p := p)) c.1 ∈
      (⊥ : Submodule (BdRPlus (p := p)) (BdR (p := p))) := by
    intro g
    rw [Submodule.mem_bot, sub_eq_zero]
    change toGp g • (c.1 : BdR (p := p)) = (c.1 : BdR (p := p))
    rw [smul_algebraMap_eq_algebraMap_smul, c.2 g]
  obtain ⟨a, ha⟩ := BdR.exists_sub_mem_of_smul_sub_mem (p := p) Γ ⊥ hfix
  rw [Submodule.mem_bot, sub_eq_zero] at ha
  exact ⟨a, ha⟩

/-- **Chart-free `BmaxFixed.mem_BdRPlus`**: every element of `B_max^Γ` lies in `B_dR⁺` inside
`B_dR`. -/
theorem BmaxFixedCF.mem_BdRPlus (c : BmaxFixedCF (p := p) Γ) :
    ∃ a : BdRPlus (p := p),
      algebraMap (BdRPlus (p := p)) (BdR (p := p)) a =
        algebraMap (Bmax (p := p)) (BdR (p := p)) c.1 := by
  obtain ⟨a, ha⟩ := BmaxFixedCF.mem_localFieldOf (p := p) c
  refine ⟨algebraMap (PadicAlgCl p) (BdRPlus (p := p)) a.1, ?_⟩
  rw [← IsScalarTower.algebraMap_apply (PadicAlgCl p) (BdRPlus (p := p)) (BdR (p := p)), ha]

/-- The canonical `ℚ_[p]`-algebra embedding `B_max^Γ → localFieldOf Γ` induced by `B_max ↪ B_dR`
and Ax–Sen–Tate. -/
def BmaxFixedCF.toLocalField (Γ : Type*) [Group Γ] [OverGp Γ p] :
    BmaxFixedCF (p := p) Γ →ₐ[ℚ_[p]] localFieldOf (p := p) Γ where
  toFun c := (BmaxFixedCF.mem_localFieldOf (p := p) c).choose
  map_one' := by
    apply Subtype.ext
    apply (algebraMap (PadicAlgCl p) (BdR (p := p))).injective
    rw [← (BmaxFixedCF.mem_localFieldOf (p := p) (1 : BmaxFixedCF (p := p) Γ)).choose_spec]
    simp
  map_mul' x y := by
    apply Subtype.ext
    apply (algebraMap (PadicAlgCl p) (BdR (p := p))).injective
    rw [← (BmaxFixedCF.mem_localFieldOf (p := p) (x * y)).choose_spec]
    change algebraMap (Bmax (p := p)) (BdR (p := p)) (x.1 * y.1) =
      algebraMap (PadicAlgCl p) (BdR (p := p))
        ((BmaxFixedCF.mem_localFieldOf (p := p) x).choose.1 *
          (BmaxFixedCF.mem_localFieldOf (p := p) y).choose.1)
    rw [map_mul, map_mul]
    congr 1
    · exact (BmaxFixedCF.mem_localFieldOf (p := p) x).choose_spec
    · exact (BmaxFixedCF.mem_localFieldOf (p := p) y).choose_spec
  map_zero' := by
    apply Subtype.ext
    apply (algebraMap (PadicAlgCl p) (BdR (p := p))).injective
    rw [← (BmaxFixedCF.mem_localFieldOf (p := p) (0 : BmaxFixedCF (p := p) Γ)).choose_spec]
    simp
  map_add' x y := by
    apply Subtype.ext
    apply (algebraMap (PadicAlgCl p) (BdR (p := p))).injective
    rw [← (BmaxFixedCF.mem_localFieldOf (p := p) (x + y)).choose_spec]
    change algebraMap (Bmax (p := p)) (BdR (p := p)) (x.1 + y.1) =
      algebraMap (PadicAlgCl p) (BdR (p := p))
        ((BmaxFixedCF.mem_localFieldOf (p := p) x).choose.1 +
          (BmaxFixedCF.mem_localFieldOf (p := p) y).choose.1)
    rw [map_add, map_add]
    congr 1
    · exact (BmaxFixedCF.mem_localFieldOf (p := p) x).choose_spec
    · exact (BmaxFixedCF.mem_localFieldOf (p := p) y).choose_spec
  commutes' q := by
    apply Subtype.ext
    apply (algebraMap (PadicAlgCl p) (BdR (p := p))).injective
    rw [← (BmaxFixedCF.mem_localFieldOf (p := p)
      (algebraMap ℚ_[p] (BmaxFixedCF (p := p) Γ) q)).choose_spec]
    change algebraMap (Bmax (p := p)) (BdR (p := p)) (algebraMap ℚ_[p] (Bmax (p := p)) q) =
      algebraMap (PadicAlgCl p) (BdR (p := p)) (algebraMap ℚ_[p] (PadicAlgCl p) q)
    rw [← IsScalarTower.algebraMap_apply ℚ_[p] (Bmax (p := p)) (BdR (p := p)),
      ← IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) (BdR (p := p))]

@[simp]
lemma BmaxFixedCF.algebraMap_toLocalField (c : BmaxFixedCF (p := p) Γ) :
    algebraMap (PadicAlgCl p) (BdR (p := p)) (BmaxFixedCF.toLocalField (p := p) Γ c).1 =
      algebraMap (Bmax (p := p)) (BdR (p := p)) c.1 :=
  (BmaxFixedCF.mem_localFieldOf (p := p) c).choose_spec.symm

lemma BmaxFixedCF.toLocalField_injective :
    Function.Injective (BmaxFixedCF.toLocalField (p := p) Γ) := by
  intro x y hxy
  apply Subtype.ext
  apply (algebraMap.coe_inj (Bmax (p := p)) (BdR (p := p))).mp
  change algebraMap (Bmax (p := p)) (BdR (p := p)) x.1 =
    algebraMap (Bmax (p := p)) (BdR (p := p)) y.1
  rw [← BmaxFixedCF.algebraMap_toLocalField (p := p) x,
    ← BmaxFixedCF.algebraMap_toLocalField (p := p) y, hxy]

/-- `B_max^Γ` is a domain (injects into the field `localFieldOf Γ`). -/
instance BmaxFixedCF.instIsDomain : IsDomain (BmaxFixedCF (p := p) Γ) :=
  Function.Injective.isDomain (BmaxFixedCF.toLocalField (p := p) Γ).toRingHom
    (BmaxFixedCF.toLocalField_injective (p := p))

/-- `B_max^Γ` is finite-dimensional over `ℚ_[p]` (embeds into `localFieldOf Γ`). -/
instance BmaxFixedCF.instFiniteDimensional :
    FiniteDimensional ℚ_[p] (BmaxFixedCF (p := p) Γ) :=
  FiniteDimensional.of_injective
    (BmaxFixedCF.toLocalField (p := p) Γ).toLinearMap
    (BmaxFixedCF.toLocalField_injective (p := p))

/-- **Chart-free `Field (BmaxFixed Γ)`**: `B_max^Γ` is a field, proved directly from
`FiniteDimensional ℚ_[p] (BmaxFixedCF Γ)` and `IsDomain` (no `fontaine_regularity` needed). -/
noncomputable instance BmaxFixedCF.instField : Field (BmaxFixedCF (p := p) Γ) := by
  classical
  have hinv : ∀ x : BmaxFixedCF (p := p) Γ, x ≠ 0 → ∃ y : BmaxFixedCF (p := p) Γ, x * y = 1 := by
    intro x hx
    let f : BmaxFixedCF (p := p) Γ →ₗ[ℚ_[p]] BmaxFixedCF (p := p) Γ := LinearMap.mulLeft ℚ_[p] x
    have hf_inj : Function.Injective f := fun a b hab =>
      mul_left_cancel₀ hx hab
    have hf_surj : Function.Surjective f := LinearMap.surjective_of_injective hf_inj
    exact hf_surj 1
  exact
    { inv := fun x => if hx : x = 0 then 0 else (hinv x hx).choose
      inv_zero := by simp
      mul_inv_cancel := fun x hx => by
        simp only [hx, ↓reduceDIte]
        exact (hinv x hx).choose_spec
      nnqsmul := _
      nnqsmul_def := fun _ _ => rfl
      qsmul := _
      qsmul_def := fun _ _ => rfl }

/-- Frobenius `φ` on `BmaxFixedCF Γ` as a `ℚ_[p]`-algebra automorphism. -/
def BmaxFixedCF.frobEquiv (Γ : Type*) [Group Γ] [OverGp Γ p] :
    BmaxFixedCF (p := p) Γ ≃ₐ[ℚ_[p]] BmaxFixedCF (p := p) Γ :=
  AlgEquiv.ofBijective (BmaxFixedCF.frob (p := p) Γ)
    ⟨(BmaxFixedCF.frob (p := p) Γ).injective,
      LinearMap.surjective_of_injective (f := (BmaxFixedCF.frob (p := p) Γ).toLinearMap)
        (BmaxFixedCF.frob (p := p) Γ).injective⟩

/-- `BmaxFixedCF.frobEquiv` has finite order `f : ℕ+`, so `φ^f = id` on `BmaxFixedCF Γ`. -/
theorem BmaxFixedCF.exists_frob_order (Γ : Type*) [Group Γ] [OverGp Γ p] :
    ∃ f : ℕ+, ∀ y : BmaxFixedCF (p := p) Γ, (frobEnd (p := p))^[f.val] y.1 = y.1 := by
  have : Finite (BmaxFixedCF (p := p) Γ ≃ₐ[ℚ_[p]] BmaxFixedCF (p := p) Γ) := inferInstance
  have hfin : IsOfFinOrder (BmaxFixedCF.frobEquiv (p := p) Γ) := isOfFinOrder_of_finite _
  have hpos : 0 < orderOf (BmaxFixedCF.frobEquiv (p := p) Γ) := hfin.orderOf_pos
  refine ⟨⟨orderOf (BmaxFixedCF.frobEquiv (p := p) Γ), hpos⟩, fun y => ?_⟩
  have hpow : (BmaxFixedCF.frobEquiv (p := p) Γ) ^ orderOf (BmaxFixedCF.frobEquiv (p := p) Γ) = 1 :=
    pow_orderOf_eq_one _
  have hiter : ∀ (n : ℕ) (z : BmaxFixedCF (p := p) Γ),
      ((BmaxFixedCF.frobEquiv (p := p) Γ ^ n) z).1 = (frobEnd (p := p))^[n] z.1 := by
    intro n
    induction n with
    | zero => intro z; rfl
    | succ n ih =>
      intro z
      rw [pow_succ', AlgEquiv.mul_apply, Function.iterate_succ_apply']
      exact congrArg (frobEnd (p := p)) (ih z)
  have hy := congrArg (fun e => (e y).1) hpow
  rw [hiter] at hy
  exact hy

/-- On `A_inf = W(O^♭)`, iterating `frobEnd` `k` times raises each Witt coordinate to the `p^k`-th
power. -/
lemma Ainf.coeff_iterate_frobEnd (a : Ainf (p := p)) (k n : ℕ) :
    ((frobEnd (p := p))^[k] a).coeff n = a.coeff n ^ p ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', frobEnd_eq_frobenius, WittVector.coeff_frobenius_charP,
      ih, ← pow_mul, ← pow_succ]

/-- Any element `a ∈ A_inf` fixed by `φ^f` (`f : ℕ+`) lies in `W(𝔽_{p^f}) = WittFq f`. -/
lemma Ainf.exists_wittFq_of_frobEnd_iterate_fixed {f : ℕ+} {a : Ainf (p := p)}
    (ha : (frobEnd (p := p))^[f.val] a = a) :
    ∃ w : WittFq (p := p) f, algebraMap (WittFq (p := p) f) (Ainf (p := p)) w = a := by
  have hmem : ∀ n : ℕ, a.coeff n ∈ flatFq (p := p) f := fun n => by
    change iterateFrobenius (OFlat (p := p)) p f.val (a.coeff n) = a.coeff n
    rw [iterateFrobenius_def, ← Ainf.coeff_iterate_frobEnd (p := p) a f.val n, ha]
  refine ⟨WittVector.mk p (fun n => ⟨a.coeff n, hmem n⟩), ?_⟩
  ext n
  change ((flatFq (p := p) f).subtype ⟨a.coeff n, hmem n⟩ : OFlat (p := p)) = a.coeff n
  rfl

/-- **Chart-free `B_max^Γ ⊆ W(𝔽_{p^f})[1/p]`**:
For every `y ∈ BmaxFixedCF Γ`, there exist `f : ℕ+`, `n : ℕ`, and `w ∈ WittFq f` such that
`p ^ n * y = w` in `B_max`. -/
theorem BmaxFixedCF.exists_witt_chartFree (y : BmaxFixedCF (p := p) Γ) :
    ∃ (f : ℕ+) (n : ℕ) (w : WittFq (p := p) f),
      (p : Bmax (p := p)) ^ n * y.1 =
        algebraMap (Ainf (p := p)) (Bmax (p := p))
          (algebraMap (WittFq (p := p) f) (Ainf (p := p)) w) := by
  obtain ⟨f, hf⟩ := BmaxFixedCF.exists_frob_order (p := p) Γ
  -- Every `φ^k y` lies in `BmaxFixedCF Γ`, hence in `B_dR⁺ = hodgeFil 0`.
  have h_mem (k : ℕ) :
      ↑((⟨Multiplicative.ofAdd k, 1⟩ : FrobGal (p := p)) • y.1) ∈
        hodgeFil (p := p) (-((0 : ℕ) : ℤ)) := by
    have hk_mem : (frobEnd (p := p))^[k] y.1 ∈ BmaxFixedCF (p := p) Γ := by
      induction k with
      | zero => exact y.2
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact (BmaxFixedCF.frob (p := p) Γ ⟨_, ih⟩).2
    obtain ⟨a, ha⟩ := BmaxFixedCF.mem_BdRPlus (p := p) ⟨(frobEnd (p := p))^[k] y.1, hk_mem⟩
    simp [FrobGal.smul_def, ← ha]
  -- Therefore `y` comes from `c ∈ BPlus`.
  obtain ⟨c, hc_eq⟩ : ∃ c : BPlus (p := p), (c : Bmax (p := p)) = y.1 := by
    simpa using pow_smul_mem_range_BPlus_chartFree (p := p) y.1 0 dvd_rfl h_mem
  have hc_per : (frobEnd (p := p))^[f.val] c = c := by
    apply injective_BPlus_Bmax
    have hcomm : ∀ k : ℕ,
        (((frobEnd (p := p))^[k] c : BPlus (p := p)) : Bmax (p := p)) =
          (frobEnd (p := p))^[k] y.1 := by
      intro k
      induction k with
      | zero => exact hc_eq
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          ← frobEnd_algebraMap, ih]
    rw [hcomm f.val, hf y, hc_eq]
  -- Choose a uniform `m` such that `p^m * φ^i(c) ∈ amaxImage` for all `i < f`.
  have h_ex (i : Fin f.val) :
      ∃ (m : ℕ) (w : Amax (p := p)),
        (p : BPlus (p := p)) ^ m * (frobEnd (p := p))^[i.val] c = w :=
    ((frobEnd (p := p))^[i.val] c).exists_p_pow_mul_eq_amax
  choose ms ws hws using h_ex
  let m : ℕ := Finset.univ.sup ms
  have hm_amax : ∀ i : Fin f.val,
      (p : BPlus (p := p)) ^ m * (frobEnd (p := p))^[i.val] c ∈ amaxImage (p := p) := by
    intro i
    have hle : ms i ≤ m := Finset.le_sup (Finset.mem_univ i)
    refine ⟨(p : Amax (p := p)) ^ (m - ms i) * ws i, ?_⟩
    rw [map_mul, map_pow, map_natCast]
    change (p : BPlus (p := p)) ^ (m - ms i) * (ws i : BPlus (p := p)) = _
    rw [← hws i, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
  -- Apply `exists_Ainf_eq_of_contraction` to the finite Frobenius orbit `V`.
  let V : Set (BPlus (p := p)) :=
    {v | ∃ i : Fin f.val, v = (p : BPlus (p := p)) ^ m * (frobEnd (p := p))^[i.val] c}
  have hV_amax : ∀ v ∈ V, v ∈ amaxImage (p := p) := by
    rintro v ⟨i, rfl⟩
    exact hm_amax i
  have hV_frob : ∀ v ∈ V,
      ∃ w ∈ V, (xi (p := p)) ^ 0 • v = (1 : Ainf (p := p)) • frobEnd (p := p) w := by
    rintro v ⟨i, rfl⟩
    let j : Fin f.val := ⟨(i.val + f.val - 1) % f.val, Nat.mod_lt _ f.pos⟩
    refine ⟨(p : BPlus (p := p)) ^ m * (frobEnd (p := p))^[j.val] c, ⟨j, rfl⟩, ?_⟩
    simp only [pow_zero, one_smul, map_mul, map_pow, map_natCast]
    congr 1
    rw [← Function.iterate_succ_apply' (frobEnd (p := p))]
    by_cases hi : i.val = 0
    · have hj : j.val + 1 = f.val := by
        have hmod : (0 + f.val - 1) % f.val = f.val - 1 := by
          rw [zero_add]
          exact Nat.mod_eq_of_lt (Nat.sub_lt f.pos Nat.one_pos)
        simp only [j, hi, hmod]
        omega
      rw [Nat.succ_eq_add_one, hj, hi, Function.iterate_zero_apply, hc_per]
    · have hj : j.val + 1 = i.val := by
        have hlt : i.val - 1 < f.val := by omega
        have hmod : (i.val + f.val - 1) % f.val = i.val - 1 := by
          have heq : i.val + f.val - 1 = (i.val - 1) + f.val := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
        simp only [j, hmod]
        omega
      rw [Nat.succ_eq_add_one, hj]
  have h0V : (p : BPlus (p := p)) ^ m * c ∈ V :=
    ⟨⟨0, f.pos⟩, by simp⟩
  obtain ⟨a, ha⟩ : ∃ a : Ainf (p := p),
      (a : BPlus (p := p)) = (p : BPlus (p := p)) ^ 1 * ((p : BPlus (p := p)) ^ m * c) :=
    exists_Ainf_eq_of_contraction V 0 1 hV_amax hV_frob _ h0V
  have ha_per : (frobEnd (p := p))^[f.val] a = a := by
    apply (algebraMap.coe_inj (Ainf (p := p)) (BPlus (p := p))).mp
    have hcomm : ∀ k : ℕ,
        (((frobEnd (p := p))^[k] a : Ainf (p := p)) : BPlus (p := p)) =
          (frobEnd (p := p))^[k] (a : BPlus (p := p)) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          ← frobEnd_algebraMap, ih]
    rw [hcomm f.val, ha]
    have hfrob_mul : ∀ k : ℕ,
        (frobEnd (p := p))^[k] ((p : BPlus (p := p)) ^ 1 * ((p : BPlus (p := p)) ^ m * c)) =
          (p : BPlus (p := p)) ^ 1 * ((p : BPlus (p := p)) ^ m * (frobEnd (p := p))^[k] c) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih, map_mul, map_mul, map_pow, map_pow, map_natCast,
          Function.iterate_succ_apply']
    rw [hfrob_mul f.val, hc_per]
  obtain ⟨w, hw⟩ := Ainf.exists_wittFq_of_frobEnd_iterate_fixed (p := p) ha_per
  refine ⟨f, 1 + m, w, ?_⟩
  have ha_bmax := congrArg (algebraMap (BPlus (p := p)) (Bmax (p := p))) ha
  have hc_eq' : algebraMap (BPlus (p := p)) (Bmax (p := p)) c = y.1 := hc_eq
  rw [← IsScalarTower.algebraMap_apply (Ainf (p := p)) (BPlus (p := p)) (Bmax (p := p)),
    ← hw, map_mul, map_mul, map_pow, map_pow, map_natCast, hc_eq', ← mul_assoc, ← pow_add] at ha_bmax
  exact ha_bmax.symm

/-- **Chart-free `B_max`-fixed-near-1 theorem**: any element `y ∈ B_max` fixed by a neighbourhood
of `1` in `G_p` lies in `W(𝔽_{p^f})[1/p]` for some `f : ℕ+`. -/
theorem Bmax.exists_witt_of_fixed_near_one_chartFree {y : Bmax (p := p)}
    (hy : ∀ᶠ g : Gp p in nhds 1, g • y = y) :
    ∃ (f : ℕ+) (n : ℕ) (w : WittFq (p := p) f),
      (p : Bmax (p := p)) ^ n * y =
        algebraMap (Ainf (p := p)) (Bmax (p := p))
          (algebraMap (WittFq (p := p) f) (Ainf (p := p)) w) := by
  let H : Subgroup (Gp p) :=
    { carrier := {g : Gp p | g • y = y}
      mul_mem' := fun {g₁ g₂} h₁ h₂ => by show (g₁ * g₂) • y = y; rw [mul_smul, h₂, h₁]
      one_mem' := one_smul _ _
      inv_mem' := fun {g} hg => by
        show g⁻¹ • y = y
        have := congrArg (g⁻¹ • ·) hg
        simpa [inv_smul_smul] using this.symm }
  have hH_open : IsOpen (H : Set (Gp p)) := by
    rw [isOpen_iff_mem_nhds]
    intro g hg
    have hmul : (fun x => g⁻¹ * x) ⁻¹' (H : Set (Gp p)) = (H : Set (Gp p)) := by
      ext x
      simp only [Set.mem_preimage, SetLike.mem_coe]
      exact ⟨fun h => by simpa using H.mul_mem hg h, fun h => H.mul_mem (H.inv_mem hg) h⟩
    have hcont : ContinuousAt (fun x : Gp p => g⁻¹ * x) g :=
      (continuous_const_mul g⁻¹).continuousAt
    have hH1 : (H : Set (Gp p)) ∈ nhds (1 : Gp p) := hy
    have hmem : (fun x : Gp p => g⁻¹ * x) ⁻¹' (H : Set (Gp p)) ∈ nhds g :=
      hcont.preimage_mem_nhds (by simpa [inv_mul_cancel] using hH1)
    rwa [hmul] at hmem
  let _ : OverGp H p :=
    { toGp := H.subtype
      isOpen_range := ⟨by simpa [Subgroup.coe_subtype, Subtype.range_coe] using hH_open⟩ }
  exact BmaxFixedCF.exists_witt_chartFree (p := p) (Γ := H) ⟨y, fun g => g.2⟩

/-- Every nonzero element of `WittFq f` factors as `p ^ k * u` with `u` mapping to a unit in
`A_inf`. -/
lemma WittFq.exists_p_pow_mul_ainfUnit_chartFree {f : ℕ+} {w : WittFq (p := p) f} (hw : w ≠ 0) :
    ∃ (k : ℕ) (u : (Ainf (p := p))ˣ),
      algebraMap (WittFq (p := p) f) (Ainf (p := p)) w =
        (p : Ainf (p := p)) ^ k * u.val := by
  classical
  have hex : ∃ n : ℕ, w.coeff n ≠ 0 := by
    by_contra h
    push Not at h
    exact hw (WittVector.ext fun n => by simpa using h n)
  let k : ℕ := Nat.find hex
  have hk_ne : w.coeff k ≠ 0 := Nat.find_spec hex
  have hk_lt : ∀ i < k, w.coeff i = 0 := fun i hi => by
    by_contra h
    exact Nat.find_min hex hi h
  have hdvd : (p : WittVector p (flatFq (p := p) f)) ^ k ∣ w - 0 := by
    rw [Witt.pow_dvd_sub_iff_coeff_eq]
    intro i hi
    simpa using hk_lt i hi
  rw [sub_zero] at hdvd
  rcases hdvd with ⟨u, hu⟩
  have hu0 : WittVector.constantCoeff u ≠ 0 := by
    intro h0
    have hdvd1 : (p : WittVector p (flatFq (p := p) f)) ^ 1 ∣ u - 0 := by
      rw [Witt.pow_dvd_sub_iff_coeff_eq]
      intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      simpa [WittVector.constantCoeff_apply] using h0
    rw [sub_zero, pow_one] at hdvd1
    rcases hdvd1 with ⟨u', hu'⟩
    have hdvd_succ : (p : WittVector p (flatFq (p := p) f)) ^ (k + 1) ∣ w - 0 := by
      rw [sub_zero, hu, hu', pow_succ]
      exact ⟨u', by ring⟩
    rw [Witt.pow_dvd_sub_iff_coeff_eq] at hdvd_succ
    have hzk := hdvd_succ k (Nat.lt_succ_self k)
    simp only [WittVector.zero_coeff] at hzk
    exact hk_ne hzk
  have huA_unit : IsUnit (algebraMap (WittFq (p := p) f) (Ainf (p := p)) u) := by
    rw [Ainf.isUnit_iff_isUnit_constantCoeff]
    have hcu : IsUnit (WittVector.constantCoeff u) := isUnit_iff_ne_zero.mpr hu0
    have hconst : WittVector.constantCoeff (algebraMap (WittFq (p := p) f) (Ainf (p := p)) u) =
        (flatFq (p := p) f).subtype (WittVector.constantCoeff u) := rfl
    rw [hconst]
    exact hcu.map (flatFq (p := p) f).subtype
  refine ⟨k, huA_unit.unit, ?_⟩
  rw [hu, map_mul, map_pow, map_natCast]
  rfl

/-- **Chart-free factorization in `BmaxFixed Γ`**:
Every nonzero `a ∈ BmaxFixedCF Γ` factors in `B_max` as `p ^ m * u` for some `m : ℤ` and
`u ∈ A_infˣ`. -/
theorem BmaxFixedCF.exists_p_zpow_mul_ainfUnit_chartFree {a : BmaxFixedCF (p := p) Γ} (ha : a ≠ 0) :
    ∃ (m : ℤ) (u : (Ainf (p := p))ˣ),
      a.1 = algebraMap ℚ_[p] (Bmax (p := p)) ((p : ℚ_[p]) ^ m) *
        algebraMap (Ainf (p := p)) (Bmax (p := p)) u.val := by
  have ha0 : a.1 ≠ 0 := fun h => ha (Subtype.ext h)
  obtain ⟨f, n, w, hw⟩ := BmaxFixedCF.exists_witt_chartFree (p := p) a
  have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hw_ne : w ≠ 0 := by
    intro h0
    have hw0 : (p : Bmax (p := p)) ^ n * a.1 = 0 := by simpa [h0] using hw
    have hp_unit : IsUnit ((p : Bmax (p := p)) ^ n) := by
      have hp1 : IsUnit (p : Bmax (p := p)) := by
        simpa using (BPlus.isUnit_p (p := p)).map (algebraMap (BPlus (p := p)) (Bmax (p := p)))
      exact hp1.pow n
    exact ha0 ((hp_unit.mul_right_eq_zero).mp hw0)
  obtain ⟨k, uA, huA⟩ := WittFq.exists_p_pow_mul_ainfUnit_chartFree (p := p) hw_ne
  refine ⟨(k : ℤ) - (n : ℤ), uA, ?_⟩
  have hmul : (p : Bmax (p := p)) ^ n * a.1 =
      (p : Bmax (p := p)) ^ k * algebraMap (Ainf (p := p)) (Bmax (p := p)) uA.val := by
    rw [hw, huA, map_mul, map_pow, map_natCast]
  have h1 := congrArg (algebraMap ℚ_[p] (Bmax (p := p)) ((p : ℚ_[p]) ^ (-(n : ℤ))) * ·) hmul
  have hleft : algebraMap ℚ_[p] (Bmax (p := p)) ((p : ℚ_[p]) ^ (-(n : ℤ))) *
      (p : Bmax (p := p)) ^ n = 1 := by
    rw [show (p : Bmax (p := p)) ^ n = algebraMap ℚ_[p] (Bmax (p := p)) ((p : ℚ_[p]) ^ (n : ℤ)) by
        simp [zpow_natCast],
      ← map_mul, ← zpow_add₀ hp_ne, neg_add_cancel, zpow_zero, map_one]
  have hright : algebraMap ℚ_[p] (Bmax (p := p)) ((p : ℚ_[p]) ^ (-(n : ℤ))) *
      (p : Bmax (p := p)) ^ k =
      algebraMap ℚ_[p] (Bmax (p := p)) ((p : ℚ_[p]) ^ ((k : ℤ) - (n : ℤ))) := by
    rw [show (p : Bmax (p := p)) ^ k = algebraMap ℚ_[p] (Bmax (p := p)) ((p : ℚ_[p]) ^ (k : ℤ)) by
        simp [zpow_natCast],
      ← map_mul, ← zpow_add₀ hp_ne, sub_eq_add_neg, add_comm]
  calc a.1 = 1 * a.1 := (one_mul _).symm
    _ = (algebraMap ℚ_[p] (Bmax (p := p)) ((p : ℚ_[p]) ^ (-(n : ℤ))) *
          (p : Bmax (p := p)) ^ n) * a.1 := by rw [hleft]
    _ = algebraMap ℚ_[p] (Bmax (p := p)) ((p : ℚ_[p]) ^ (-(n : ℤ))) *
          ((p : Bmax (p := p)) ^ n * a.1) := by ring
    _ = algebraMap ℚ_[p] (Bmax (p := p)) ((p : ℚ_[p]) ^ (-(n : ℤ))) *
          ((p : Bmax (p := p)) ^ k * algebraMap (Ainf (p := p)) (Bmax (p := p)) uA.val) := h1
    _ = (algebraMap ℚ_[p] (Bmax (p := p)) ((p : ℚ_[p]) ^ (-(n : ℤ))) *
          (p : Bmax (p := p)) ^ k) * algebraMap (Ainf (p := p)) (Bmax (p := p)) uA.val := by ring
    _ = algebraMap ℚ_[p] (Bmax (p := p)) ((p : ℚ_[p]) ^ ((k : ℤ) - (n : ℤ))) *
          algebraMap (Ainf (p := p)) (Bmax (p := p)) uA.val := by rw [hright]

end BmaxFixedChartFree

/-! ## Section 3: Chart-Free `IsUnramifiedBase Γ` for General Unramified `f ≥ 1` -/

section GeneralUnramifiedBase

variable {p : ℕ} [hp : ThePrime p]

/-- Chart-free `IsUnramifiedBase`: every element of `K = localFieldOf Γ ⊆ ℚ̄_p` is in the image
of `K₀ = BmaxFixedCF Γ` inside `B_dR`. Definitionally identical to `IsUnramifiedBase`. -/
def IsUnramifiedBaseCF (Γ : Type*) [Group Γ] [OverGp Γ p] : Prop :=
  ∀ a ∈ localFieldOf (p := p) Γ,
    ∃ b : BmaxFixedCF (p := p) Γ,
      algebraMap (Bmax (p := p)) (BdR (p := p)) b.1 =
        algebraMap (PadicAlgCl p) (BdR (p := p)) a

/-- The set of roots of `X^{p^f} - X = 0` in `ℚ̄_p` (i.e., `0` and all `(p^f - 1)`-th roots of
unity). -/
def unramifiedRoots (p : ℕ) [ThePrime p] (f : ℕ+) : Set (PadicAlgCl p) :=
  {ζ : PadicAlgCl p | ζ ^ (p ^ f.val) = ζ}

/-- The canonical unramified extension `ℚ_p^{ur, f} = ℚ_[p](μ_{p^f - 1}) ⊆ ℚ̄_p` of residue
degree `f ≥ 1`. -/
def unramifiedField (p : ℕ) [ThePrime p] (f : ℕ+) : IntermediateField ℚ_[p] (PadicAlgCl p) :=
  IntermediateField.adjoin ℚ_[p] (unramifiedRoots p f)

/-- **Teichmüller Lift Correspondence (Chart-Free)**:
Every root `ζ ∈ ℚ̄_p` of `X^{p^f} - X = 0` coincides in `B_dR` with the Teichmüller lift
`[x] ∈ A_inf ↪ B_max` of a unique `x ∈ flatFq f`. -/
theorem exists_teichmuller_eq_of_pow_eq (f : ℕ+) {ζ : PadicAlgCl p} (hζ : ζ ^ (p ^ f.val) = ζ) :
    ∃ x : flatFq (p := p) f,
      algebraMap (PadicAlgCl p) (BdR (p := p)) ζ =
        algebraMap (Bmax (p := p)) (BdR (p := p))
          (algebraMap (Ainf (p := p)) (Bmax (p := p)) (WittVector.teichmuller p x.1)) := by
  classical
  -- Consider the polynomial `P = X^{p^f} - X` over the field `B_dR`.
  let P : Polynomial (BdR (p := p)) := Polynomial.X ^ (p ^ f.val) - Polynomial.X
  have hpf_gt : 1 < p ^ f.val := one_lt_pow₀ hp.out.one_lt f.ne_zero
  have hP_deg : P.natDegree = p ^ f.val := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow (p ^ f.val)
    · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; exact hpf_gt
  have hP_ne : P ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hP_deg
    exact (Nat.pos_of_ne_zero (pow_ne_zero f.val hp.out.ne_zero)).ne' hP_deg.symm
  -- The map `x ↦ [x]` from `flatFq f` to `B_dR` is injective and lands in the roots of `P`.
  let ι : flatFq (p := p) f → BdR (p := p) := fun x =>
    algebraMap (Ainf (p := p)) (BdR (p := p)) (WittVector.teichmuller p x.1)
  have hι_inj : Function.Injective ι := by
    intro x y hxy
    have h1 : WittVector.teichmuller p x.1 = WittVector.teichmuller p y.1 :=
      (algebraMap.coe_inj (Ainf (p := p)) (BdR (p := p))).mp hxy
    apply Subtype.ext
    have h2 := congrArg WittVector.constantCoeff h1
    simpa using h2
  have hι_root : ∀ x : flatFq (p := p) f, ι x ∈ P.roots := by
    intro x
    rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
    rw [← map_pow]
    congr 1
    have hx_pow : x.1 ^ (p ^ f.val) = x.1 := by
      have hx := x.2
      change iterateFrobenius (OFlat (p := p)) p f.val x.1 = x.1 at hx
      rwa [iterateFrobenius_def] at hx
    rw [← map_pow (WittVector.teichmuller p), hx_pow]
  -- By cardinality (`|flatFq f| = p^f = deg P ≥ |P.roots|`), the image of `ι` is all of `P.roots`.
  have : Fintype (flatFq (p := p) f) := Fintype.ofFinite _
  let S : Finset (BdR (p := p)) := Finset.univ.image ι
  have hS_card : S.card = p ^ f.val := by
    rw [Finset.card_image_of_injective _ hι_inj, Finset.card_univ, ← Nat.card_eq_fintype_card,
      card_flatFq]
  have hS_sub : S ⊆ P.roots.toFinset := by
    intro z hz
    rw [Multiset.mem_toFinset]
    rcases Finset.mem_image.mp hz with ⟨x, -, rfl⟩
    exact hι_root x
  have hroots_le : P.roots.toFinset.card ≤ p ^ f.val := by
    calc P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ = p ^ f.val := hP_deg
  have hS_eq : S = P.roots.toFinset :=
    Finset.eq_of_subset_of_card_le hS_sub (by omega)
  -- `algebraMap (PadicAlgCl p) BdR ζ` is also a root of `P`, hence lies in `S`.
  have hζ_root : algebraMap (PadicAlgCl p) (BdR (p := p)) ζ ∈ P.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
    rw [← map_pow, hζ]
  rw [← hS_eq] at hζ_root
  rcases Finset.mem_image.mp hζ_root with ⟨x, -, hx⟩
  refine ⟨x, ?_⟩
  rw [← hx]
  simp only [ι]
  rw [← IsScalarTower.algebraMap_apply (Ainf (p := p)) (Bmax (p := p)) (BdR (p := p))]

/-- If `ζ ∈ localFieldOf Γ` satisfies `ζ^{p^f} = ζ`, then `ζ` lies in the image of
`BmaxFixedCF Γ` inside `B_dR`. -/
lemma mem_range_bmaxFixedCF_of_pow_eq {Γ : Type*} [Group Γ] [OverGp Γ p] (f : ℕ+)
    {ζ : PadicAlgCl p} (hζ_mem : ζ ∈ localFieldOf (p := p) Γ) (hζ_pow : ζ ^ (p ^ f.val) = ζ) :
    ∃ b : BmaxFixedCF (p := p) Γ,
      algebraMap (Bmax (p := p)) (BdR (p := p)) b.1 =
        algebraMap (PadicAlgCl p) (BdR (p := p)) ζ := by
  obtain ⟨x, hx⟩ := exists_teichmuller_eq_of_pow_eq (p := p) f hζ_pow
  let b0 : Bmax (p := p) := algebraMap (Ainf (p := p)) (Bmax (p := p)) (WittVector.teichmuller p x.1)
  have hb0_fix : ∀ g : Γ, toGp g • b0 = b0 := by
    intro g
    apply (algebraMap.coe_inj (Bmax (p := p)) (BdR (p := p))).mp
    have hx' : (b0 : BdR (p := p)) = (ζ : BdR (p := p)) := hx.symm
    rw [← smul_algebraMap_eq_algebraMap_smul, hx']
    simpa using (mem_localFieldOf (Γ := Γ)).mp hζ_mem g
  exact ⟨⟨b0, hb0_fix⟩, hx.symm⟩

/-- **Intrinsic chart-free unramifiedness predicate for arbitrary residue degree `f ≥ 1`**:
`localFieldOf Γ` is generated over `ℚ_[p]` by roots of `X^{p^f} - X` lying in `localFieldOf Γ`.
This holds for every unramified finite extension `K / ℚ_[p]` of arbitrary degree `f ≥ 1`. -/
def IsUnramifiedLocalField (Γ : Type*) [Group Γ] [OverGp Γ p] : Prop :=
  ∃ f : ℕ+,
    localFieldOf (p := p) Γ ≤
      IntermediateField.adjoin ℚ_[p] (unramifiedRoots p f ∩ (localFieldOf (p := p) Γ : Set (PadicAlgCl p)))

/-- **Main Theorem (Chart-Free `IsUnramifiedBase` for General Unramified `f ≥ 1`)**:
Whenever `Γ` has an unramified base field (`IsUnramifiedLocalField Γ`, for arbitrary residue
degree `f ≥ 1`), `IsUnramifiedBaseCF Γ` holds. -/
theorem isUnramifiedBaseCF_of_isUnramifiedLocalField {Γ : Type*} [Group Γ] [OverGp Γ p]
    (h : IsUnramifiedLocalField (p := p) Γ) :
    IsUnramifiedBaseCF (p := p) Γ := by
  rcases h with ⟨f, hf⟩
  -- The image of `BmaxFixedCF Γ` in `PadicAlgCl p` (via `toLocalField`) is an `IntermediateField`.
  let imgAlg : Subalgebra ℚ_[p] (PadicAlgCl p) :=
    ((localFieldOf (p := p) Γ).val.comp (BmaxFixedCF.toLocalField (p := p) Γ)).range
  let imgField : IntermediateField ℚ_[p] (PadicAlgCl p) :=
    { imgAlg with
      inv_mem' := by
        rintro _ ⟨b, rfl⟩
        by_cases hb : b = 0
        · refine ⟨0, ?_⟩; simp [hb]
        · refine ⟨b⁻¹, ?_⟩
          change ((BmaxFixedCF.toLocalField (p := p) Γ b⁻¹ : localFieldOf (p := p) Γ) : PadicAlgCl p) =
            ((BmaxFixedCF.toLocalField (p := p) Γ b : localFieldOf (p := p) Γ) : PadicAlgCl p)⁻¹
          rw [map_inv₀]
          rfl }
  -- Every root of `X^{p^f} - X` in `localFieldOf Γ` lies in `imgField`.
  have hsub : unramifiedRoots p f ∩ (localFieldOf (p := p) Γ : Set (PadicAlgCl p)) ⊆ imgField := by
    rintro ζ ⟨hζ_pow, hζ_mem⟩
    obtain ⟨b, hb⟩ := mem_range_bmaxFixedCF_of_pow_eq (p := p) f hζ_mem hζ_pow
    refine ⟨b, ?_⟩
    apply (algebraMap (PadicAlgCl p) (BdR (p := p))).injective
    change algebraMap (PadicAlgCl p) (BdR (p := p))
      (BmaxFixedCF.toLocalField (p := p) Γ b).1 = algebraMap (PadicAlgCl p) (BdR (p := p)) ζ
    rw [BmaxFixedCF.algebraMap_toLocalField (p := p) b, hb]
  -- Hence `adjoin ℚ_[p] (unramifiedRoots p f ∩ localFieldOf Γ) ≤ imgField`, so `localFieldOf Γ ≤ imgField`.
  have hle : localFieldOf (p := p) Γ ≤ imgField :=
    hf.trans (IntermediateField.adjoin_le_iff.mpr hsub)
  intro a ha
  obtain ⟨b, hb⟩ := hle ha
  refine ⟨b, ?_⟩
  rw [← BmaxFixedCF.algebraMap_toLocalField (p := p) b]
  exact congrArg (algebraMap (PadicAlgCl p) (BdR (p := p))) hb

/-- Special case: if `localFieldOf Γ = unramifiedField p f` for any `f : ℕ+`, then
`IsUnramifiedBaseCF Γ` holds. -/
theorem isUnramifiedBaseCF_of_localFieldOf_eq_unramifiedField {Γ : Type*} [Group Γ] [OverGp Γ p]
    (f : ℕ+) (heq : localFieldOf (p := p) Γ = unramifiedField p f) :
    IsUnramifiedBaseCF (p := p) Γ := by
  apply isUnramifiedBaseCF_of_isUnramifiedLocalField
  refine ⟨f, ?_⟩
  rw [heq]
  apply IntermediateField.adjoin_le_iff.mpr
  intro ζ hζ
  exact IntermediateField.subset_adjoin ℚ_[p] _ ⟨hζ, IntermediateField.subset_adjoin ℚ_[p] _ hζ⟩

/-- Special case: if `localFieldOf Γ = ℚ_[p](ζ)` for some root `ζ` of `X^{p^f} - X` (e.g. a
primitive `(p^f - 1)`-th root of unity), then `IsUnramifiedBaseCF Γ` holds. -/
theorem isUnramifiedBaseCF_of_adjoin_root {Γ : Type*} [Group Γ] [OverGp Γ p]
    (f : ℕ+) {ζ : PadicAlgCl p} (hζ : ζ ^ (p ^ f.val) = ζ)
    (heq : localFieldOf (p := p) Γ = IntermediateField.adjoin ℚ_[p] {ζ}) :
    IsUnramifiedBaseCF (p := p) Γ := by
  apply isUnramifiedBaseCF_of_isUnramifiedLocalField
  refine ⟨f, ?_⟩
  rw [heq]
  apply IntermediateField.adjoin_le_iff.mpr
  intro x hx
  rcases Set.mem_singleton_iff.mp hx with rfl
  exact IntermediateField.subset_adjoin ℚ_[p] _ ⟨hζ,
    IntermediateField.subset_adjoin ℚ_[p] _ (Set.mem_singleton x)⟩

/-- Special case `f = 1`: if `toGp : Γ →* Gp p` is surjective (e.g. `Γ = Gp p`), then
`IsUnramifiedBaseCF Γ` holds. -/
theorem isUnramifiedBaseCF_of_surjective_toGp {Γ : Type*} [Group Γ] [OverGp Γ p]
    (hsurj : Function.Surjective (OverGp.toGp (Γ := Γ) (p := p))) :
    IsUnramifiedBaseCF (p := p) Γ := by
  apply isUnramifiedBaseCF_of_isUnramifiedLocalField
  refine ⟨1, ?_⟩
  intro a ha
  have hfix : ∀ g : Gp p, g a = a := fun g => by
    obtain ⟨γ, rfl⟩ := hsurj g
    exact (mem_localFieldOf (Γ := Γ)).mp ha γ
  have hmem_bot : a ∈ (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p)) :=
    (fixedFieldOf_fixingSubgroup (Γ := Gp p) (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p))).le
      fun ⟨g, _⟩ => hfix g
  exact (bot_le : (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p)) ≤ _) hmem_bot

/-- `unramifiedField p f` is finite-dimensional over `ℚ_[p]` for every `f : ℕ+`. -/
instance unramifiedField.instFiniteDimensional (f : ℕ+) :
    FiniteDimensional ℚ_[p] (unramifiedField p f) := by
  classical
  have hfin : (unramifiedRoots p f).Finite := by
    let P : Polynomial (PadicAlgCl p) := Polynomial.X ^ (p ^ f.val) - Polynomial.X
    have hpf_gt : 1 < p ^ f.val := one_lt_pow₀ hp.out.one_lt f.ne_zero
    have hP_ne : P ≠ 0 := by
      intro h0
      have hdeg : P.natDegree = p ^ f.val := by
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
        · exact Polynomial.natDegree_X_pow (p ^ f.val)
        · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; exact hpf_gt
      rw [h0, Polynomial.natDegree_zero] at hdeg
      exact (Nat.pos_of_ne_zero (pow_ne_zero f.val hp.out.ne_zero)).ne' hdeg.symm
    refine (P.roots.toFinset.finite_toSet).subset fun ζ hζ => ?_
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
    simp [P, show ζ ^ p ^ f.val = ζ from hζ]
  have halg : ∀ ζ ∈ unramifiedRoots p f, IsIntegral ℚ_[p] ζ := by
    intro ζ hζ
    refine ⟨Polynomial.X ^ (p ^ f.val) - Polynomial.X, ?_, ?_⟩
    · have hpf_gt : 1 < p ^ f.val := one_lt_pow₀ hp.out.one_lt f.ne_zero
      exact (Polynomial.monic_X_pow (p ^ f.val)).sub_of_left
        (by rw [Polynomial.degree_X, Polynomial.degree_X_pow]; exact_mod_cast hpf_gt)
    · simp [show ζ ^ p ^ f.val = ζ from hζ]
  have : Finite (unramifiedRoots p f) := hfin.to_subtype
  exact IntermediateField.finiteDimensional_adjoin fun ζ hζ => halg ζ hζ

/-- The canonical open subgroup `G_{ℚ_p^{ur, f}} ≤ Gp p` fixing the unramified extension of
degree `f ≥ 1`. -/
def unramifiedSubgroup (p : ℕ) [ThePrime p] (f : ℕ+) : Subgroup (Gp p) :=
  (unramifiedField p f).fixingSubgroup

/-- `unramifiedSubgroup p f` is an open subgroup of `Gp p`, giving `OverGp` for every `f : ℕ+`. -/
instance unramifiedSubgroup.instOverGp (f : ℕ+) : OverGp (unramifiedSubgroup p f) p where
  toGp := (unramifiedSubgroup p f).subtype
  isOpen_range := ⟨by
    rw [Subgroup.range_subtype]
    exact (unramifiedField p f).fixingSubgroup_isOpen⟩

/-- The fixed field of `unramifiedSubgroup p f` is `unramifiedField p f`. -/
lemma localFieldOf_unramifiedSubgroup (f : ℕ+) :
    localFieldOf (p := p) (unramifiedSubgroup p f) = unramifiedField p f := by
  change fixedFieldOf (unramifiedSubgroup p f).subtype.range = unramifiedField p f
  rw [Subgroup.range_subtype]
  exact fixedFieldOf_fixingSubgroup (Γ := Gp p) (unramifiedField p f)

/-- **`IsUnramifiedBaseCF` for all unramified extensions `ℚ_p^{ur, f}` (`f ≥ 1`)**. -/
theorem isUnramifiedBaseCF_unramifiedSubgroup (f : ℕ+) :
    IsUnramifiedBaseCF (p := p) (unramifiedSubgroup p f) :=
  isUnramifiedBaseCF_of_localFieldOf_eq_unramifiedField (p := p) f
    (localFieldOf_unramifiedSubgroup (p := p) f)

end GeneralUnramifiedBase

end New.Congruences.FontaineLaffaille.O5ChartFree
