/-
Copyright (c) 2026 Park Junhu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Park Junhu
-/
import Lib.ClassField.LocalDuality.CrystallineDuality
import Lib.PadicHodge.Crystalline.Basic
import New.Congruences.FontaineLaffaille.YonedaVanishing
import New.Congruences.FontaineLaffaille.SemanticRepairs

/-!
# Arithmetic Crystalline Extensions, Pairing Factorization, and Coefficient Descent

Proves the following:

1. **Explicit Crystalline Extensions `V_y` and `V_x^∨(1)` from `crysCocycles`:**
   - `crysCocycles_isCocycle`: every `y ∈ crysCocycles Y.ρ` satisfies `y (g * h) = y g + Y.ρ g (y h)`.
   - `extLatticeOfCocycle Y y hy : GalLattice O Γ`: the extension `0 → Y → V_y → O → 0` with
     carrier `Y.Carrier × O` and action `g • (v, o) = (Y.ρ g v + o • y g, o)`, together with its
     short exact sequence, `extLatticeOfCocycle_isCrystalline`, and Hodge–Tate jump bound.
   - `tateDualExtOfCocycle L x hx := (extLatticeOfCocycle L x hx).tateDual`: the Tate dual
     extension `0 → O(1) → V_x^∨(1) → L^∨(1) → 0`, its short exact sequence, explicit splitting
     cocycle, and `tateDualExtOfCocycle_isCrystalline`.
   - `crysCocycles_modPairing_diag_continuous`: continuity of
     `g ↦ zmodPowToUnits P.exponent (P.modPairing (y g) (x g))` for crystalline cocycles.

2. **Pairing Factorization & Equivariance:**
   - `toTateDual P : Y.Carrier →ₗ[O] L.tateDual.Carrier`, `y ↦ (l ↦ P.integralForm (y ⊗ₜ l))`.
   - `toTateDual_coboundary` and `toTateDual_mod_equivariant`: exact `p^m`-divisible equivariance
     defect in `L.tateDual.Carrier` and `Γ`-equivariance modulo `p ^ P.exponent`.
   - `modPairing_eq_toZp_toTateDual`: exact factorization
     `P.modPairing y l = mkQ (P.toZp (toTateDual P y l))`.

3. **Coefficient Extension & Integral Retraction Descent (`O ↪ O'`):**
   - `exists_retraction_of_saturated_one`: for any PID `O` and nontrivial finite free `O`-algebra
     `O'` with `O' ⧸ LinearMap.range (Algebra.linearMap O O')` torsion-free, there exists an
     `O`-linear retraction `r : O' →ₗ[O] O` with `r 1 = 1` (no trace integrality assumed).
   - `CoeffRing.exists_retraction_of_le`: specialization to any inclusion `O ≤ O'` in `CoeffRing p`.
   - `baseChangeLattice`, `baseChangeCocycle`, `baseChangePairingOfRetraction`, and
     `isCupCoboundary_descent_of_retraction`: base-change of `(Y, L, P, y, x)` along `O →ₐ[ℤ_[p]] O'`
     with `P'.toZp := P.toZp.comp (r.restrictScalars ℤ_[p])` and descent
     `P'.IsCupCoboundary y' x' → P.IsCupCoboundary y x`.
-/

noncomputable section

namespace New.Congruences.FontaineLaffaille

open New New.Period New.Lift TensorProduct LinearMap Submodule

/-! ============================================================================================
## Section 1: Explicit Crystalline Extensions `V_y` and `V_x^∨(1)` from `crysCocycles`
============================================================================================ -/

section CrystallineExtensions

variable {p : ℕ} [ThePrime p] {O Γ : Type} [CommRing O] [Algebra ℤ_[p] O] [Module.Free ℤ_[p] O]
  [Group Γ] [OverGp Γ p]

/-- Every `y ∈ crysCocycles Y.ρ` is a 1-cocycle: `y (g * h) = y g + Y.ρ g (y h)`. -/
lemma crysCocycles_isCocycle {Y : GalLattice O Γ} {y : Γ → Y.Carrier}
    (hy : y ∈ crysCocycles Y.ρ) (g h : Γ) :
    y (g * h) = y g + Y.ρ g (y h) :=
  crysCocycles.apply_mul hy g h

/-- Every `y ∈ crysCocycles Y.ρ` vanishes at `1 : Γ`. -/
lemma crysCocycles_one {Y : GalLattice O Γ} {y : Γ → Y.Carrier}
    (hy : y ∈ crysCocycles Y.ρ) :
    y 1 = 0 := by
  have h := crysCocycles_isCocycle hy 1 1
  simp only [mul_one, map_one, Module.End.one_apply] at h
  have h' := congrArg (· - y 1) h
  simpa using h'.symm

/-- Relation between `y g⁻¹` and `y g` for `y ∈ crysCocycles Y.ρ`. -/
lemma crysCocycles_inv {Y : GalLattice O Γ} {y : Γ → Y.Carrier}
    (hy : y ∈ crysCocycles Y.ρ) (g : Γ) :
    y g⁻¹ = -Y.ρ g⁻¹ (y g) := by
  have h := crysCocycles_isCocycle hy g⁻¹ g
  rw [inv_mul_cancel, crysCocycles_one hy] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- The extension `GalLattice` `V_y` of `O` by `Y` determined by a crystalline cocycle
`y ∈ crysCocycles Y.ρ`: carrier `Y.Carrier × O`, action `g • (v, o) = (Y.ρ g v + o • y g, o)`. -/
abbrev extLatticeOfCocycle (Y : GalLattice O Γ) (y : Γ → Y.Carrier)
    (hy : y ∈ crysCocycles Y.ρ) : GalLattice O Γ :=
  GalLattice.mk (Y.Carrier × O)
    (extensionRep (LinearMap.toSpanSingleton O (crysCocycles Y.ρ) ⟨y, hy⟩))

/-- Explicit formula for the `Γ`-action on `extLatticeOfCocycle Y y hy`. -/
@[simp]
lemma extLatticeOfCocycle_rho_apply (Y : GalLattice O Γ) (y : Γ → Y.Carrier)
    (hy : y ∈ crysCocycles Y.ρ) (g : Γ) (v : Y.Carrier) (o : O) :
    (extLatticeOfCocycle Y y hy).ρ g (v, o) = (Y.ρ g v + o • y g, o) := rfl

/-- Inclusion `Y ↪ extLatticeOfCocycle Y y hy`, `v ↦ (v, 0)`. -/
def extLatticeOfCocycle_inl (Y : GalLattice O Γ) (y : Γ → Y.Carrier)
    (hy : y ∈ crysCocycles Y.ρ) :
    Y.Carrier →ₗ[O] (extLatticeOfCocycle Y y hy).Carrier :=
  LinearMap.inl O Y.Carrier O

/-- Projection `extLatticeOfCocycle Y y hy ↠ O`, `(v, o) ↦ o`. -/
def extLatticeOfCocycle_snd (Y : GalLattice O Γ) (y : Γ → Y.Carrier)
    (hy : y ∈ crysCocycles Y.ρ) :
    (extLatticeOfCocycle Y y hy).Carrier →ₗ[O] O :=
  LinearMap.snd O Y.Carrier O

lemma extLatticeOfCocycle_inl_injective (Y : GalLattice O Γ) (y : Γ → Y.Carrier)
    (hy : y ∈ crysCocycles Y.ρ) :
    Function.Injective (extLatticeOfCocycle_inl Y y hy) :=
  fun _ _ h => (Prod.mk.inj h).1

lemma extLatticeOfCocycle_snd_surjective (Y : GalLattice O Γ) (y : Γ → Y.Carrier)
    (hy : y ∈ crysCocycles Y.ρ) :
    Function.Surjective (extLatticeOfCocycle_snd Y y hy) :=
  fun o => ⟨(0, o), rfl⟩

lemma extLatticeOfCocycle_exact (Y : GalLattice O Γ) (y : Γ → Y.Carrier)
    (hy : y ∈ crysCocycles Y.ρ) :
    LinearMap.ker (extLatticeOfCocycle_snd Y y hy) =
      LinearMap.range (extLatticeOfCocycle_inl Y y hy) := by
  ext ⟨v, o⟩
  simp only [LinearMap.mem_ker, LinearMap.mem_range, extLatticeOfCocycle_snd,
    extLatticeOfCocycle_inl, LinearMap.snd_apply, LinearMap.inl_apply, Prod.mk.injEq]
  exact ⟨fun ho => ⟨v, rfl, ho.symm⟩, fun ⟨_, _, ho⟩ => ho.symm⟩

lemma extLatticeOfCocycle_inl_equivariant (Y : GalLattice O Γ) (y : Γ → Y.Carrier)
    (hy : y ∈ crysCocycles Y.ρ) (g : Γ) (v : Y.Carrier) :
    (extLatticeOfCocycle Y y hy).ρ g (extLatticeOfCocycle_inl Y y hy v) =
      extLatticeOfCocycle_inl Y y hy (Y.ρ g v) := by
  change (extLatticeOfCocycle Y y hy).ρ g (v, (0 : O)) = (Y.ρ g v, (0 : O))
  rw [extLatticeOfCocycle_rho_apply, zero_smul, add_zero]

lemma extLatticeOfCocycle_snd_equivariant (Y : GalLattice O Γ) (y : Γ → Y.Carrier)
    (hy : y ∈ crysCocycles Y.ρ) (g : Γ) (z : (extLatticeOfCocycle Y y hy).Carrier) :
    extLatticeOfCocycle_snd Y y hy ((extLatticeOfCocycle Y y hy).ρ g z) =
      extLatticeOfCocycle_snd Y y hy z := by
  rcases z with ⟨v, o⟩
  rfl

/-- **Crystallinity of `V_y`:** if `IsCrystalline Y.ρ` and `y ∈ crysCocycles Y.ρ`, then
`extLatticeOfCocycle Y y hy` is crystalline. -/
theorem extLatticeOfCocycle_isCrystalline {Y : GalLattice O Γ}
    (hY : IsCrystalline Y.ρ) {y : Γ → Y.Carrier} (hy : y ∈ crysCocycles Y.ρ) :
    IsCrystalline (extLatticeOfCocycle Y y hy).ρ :=
  isAdmissible_extensionRep (LinearMap.toSpanSingleton O (crysCocycles Y.ρ) ⟨y, hy⟩) hY

/-- Nonzero Hodge–Tate jumps of `V_y` are bounded by those of `Y`. -/
lemma extLatticeOfCocycle_jump_le (Y : GalLattice O Γ) {y : Γ → Y.Carrier}
    (hy : y ∈ crysCocycles Y.ρ) (γ : O →ₐ[ℤ_[p]] ℂ_[p]) {u : ℤ} (hu : u ≠ 0) :
    jump (extLatticeOfCocycle Y y hy).ρ γ u ≤ jump Y.ρ γ u :=
  jump_extensionRep_le (LinearMap.toSpanSingleton O (crysCocycles Y.ρ) ⟨y, hy⟩) hu

/-- If all Hodge–Tate jumps of `Y` at `γ` lie in `S`, then all Hodge–Tate jumps of
`extLatticeOfCocycle Y y hy` at `γ` lie in `insert 0 S`. -/
lemma extLatticeOfCocycle_jump_mem (Y : GalLattice O Γ) {y : Γ → Y.Carrier}
    (hy : y ∈ crysCocycles Y.ρ) (γ : O →ₐ[ℤ_[p]] ℂ_[p]) (S : Finset ℤ)
    (hS : ∀ u : ℤ, jump Y.ρ γ u ≠ 0 → u ∈ S) :
    ∀ u : ℤ, jump (extLatticeOfCocycle Y y hy).ρ γ u ≠ 0 → u ∈ insert 0 S := by
  intro u hu
  by_cases hu0 : u = 0
  · subst hu0
    exact Finset.mem_insert_self 0 S
  · refine Finset.mem_insert_of_mem (hS u ?_)
    intro hzero
    have hle := extLatticeOfCocycle_jump_le Y hy γ hu0
    omega

/-- The Tate dual extension `V_x^∨(1) := (extLatticeOfCocycle L x hx).tateDual`. -/
abbrev tateDualExtOfCocycle (L : GalLattice O Γ) (x : Γ → L.Carrier)
    (hx : x ∈ crysCocycles L.ρ) : GalLattice O Γ :=
  (extLatticeOfCocycle L x hx).tateDual

/-- Inclusion `O(1) ↪ V_x^∨(1)` dual to `extLatticeOfCocycle L x hx ↠ O`:
sends `o : O` to `(l, c) ↦ c * o`. -/
def tateDualExtOfCocycle_ι (L : GalLattice O Γ) (x : Γ → L.Carrier)
    (hx : x ∈ crysCocycles L.ρ) :
    O →ₗ[O] (tateDualExtOfCocycle L x hx).Carrier where
  toFun o := (LinearMap.snd O L.Carrier O).smulRight o
  map_add' o₁ o₂ := by
    apply LinearMap.ext
    rintro ⟨l, c⟩
    simp [mul_add]
  map_smul' a o := by
    apply LinearMap.ext
    rintro ⟨l, c⟩
    simp [mul_left_comm]

/-- Surjection `V_x^∨(1) ↠ L^∨(1)` dual to `L ↪ extLatticeOfCocycle L x hx`:
sends `f : (L × O) →ₗ[O] O` to `l ↦ f (l, 0)`. -/
def tateDualExtOfCocycle_π (L : GalLattice O Γ) (x : Γ → L.Carrier)
    (hx : x ∈ crysCocycles L.ρ) :
    (tateDualExtOfCocycle L x hx).Carrier →ₗ[O] L.tateDual.Carrier where
  toFun f := f.comp (LinearMap.inl O L.Carrier O)
  map_add' _ _ := by ext l; rfl
  map_smul' _ _ := by ext l; rfl

/-- `O`-linear section `L^∨(1) → V_x^∨(1)` of `tateDualExtOfCocycle_π`:
sends `φ : L →ₗ[O] O` to `(l, c) ↦ φ l`. -/
def tateDualExtOfCocycle_section (L : GalLattice O Γ) (x : Γ → L.Carrier)
    (hx : x ∈ crysCocycles L.ρ) :
    L.tateDual.Carrier →ₗ[O] (tateDualExtOfCocycle L x hx).Carrier where
  toFun φ := φ.comp (LinearMap.fst O L.Carrier O)
  map_add' _ _ := by apply LinearMap.ext; rintro ⟨l, c⟩; rfl
  map_smul' _ _ := by apply LinearMap.ext; rintro ⟨l, c⟩; rfl

lemma tateDualExtOfCocycle_ι_injective (L : GalLattice O Γ) (x : Γ → L.Carrier)
    (hx : x ∈ crysCocycles L.ρ) :
    Function.Injective (tateDualExtOfCocycle_ι L x hx) := by
  intro o₁ o₂ h
  have h01 := LinearMap.congr_fun h ((0 : L.Carrier), (1 : O))
  simpa [tateDualExtOfCocycle_ι] using h01

lemma tateDualExtOfCocycle_π_comp_section (L : GalLattice O Γ) (x : Γ → L.Carrier)
    (hx : x ∈ crysCocycles L.ρ) (φ : L.tateDual.Carrier) :
    tateDualExtOfCocycle_π L x hx (tateDualExtOfCocycle_section L x hx φ) = φ := by
  ext l
  rfl

lemma tateDualExtOfCocycle_π_surjective (L : GalLattice O Γ) (x : Γ → L.Carrier)
    (hx : x ∈ crysCocycles L.ρ) :
    Function.Surjective (tateDualExtOfCocycle_π L x hx) :=
  fun φ => ⟨tateDualExtOfCocycle_section L x hx φ, tateDualExtOfCocycle_π_comp_section L x hx φ⟩

/-- Exactness of `0 → O(1) → V_x^∨(1) → L^∨(1) → 0`. -/
lemma tateDualExtOfCocycle_exact (L : GalLattice O Γ) (x : Γ → L.Carrier)
    (hx : x ∈ crysCocycles L.ρ) :
    LinearMap.ker (tateDualExtOfCocycle_π L x hx) =
      LinearMap.range (tateDualExtOfCocycle_ι L x hx) := by
  ext f
  simp only [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro hf
    refine ⟨f (0, 1), ?_⟩
    apply LinearMap.ext
    rintro ⟨l, c⟩
    have hsplit : (l, c) = (l, (0 : O)) + c • ((0 : L.Carrier), (1 : O)) := by
      ext <;> simp
    have hfl : f (l, (0 : O)) = 0 := LinearMap.congr_fun hf l
    rw [hsplit, map_add, map_add, hfl, zero_add, map_smul, map_smul]
    simp [tateDualExtOfCocycle_ι, smul_eq_mul]
  · rintro ⟨o, rfl⟩
    ext l
    change (tateDualExtOfCocycle_ι L x hx o) (l, (0 : O)) = 0
    simp [tateDualExtOfCocycle_ι]

/-- `Γ`-equivariance of `O(1) ↪ V_x^∨(1)`. -/
lemma tateDualExtOfCocycle_ι_equivariant (L : GalLattice O Γ) (x : Γ → L.Carrier)
    (hx : x ∈ crysCocycles L.ρ) (g : Γ) (o : O) :
    (tateDualExtOfCocycle L x hx).ρ g (tateDualExtOfCocycle_ι L x hx o) =
      tateDualExtOfCocycle_ι L x hx ((actionRep O O χ) g o) := by
  apply LinearMap.ext
  rintro ⟨l, c⟩
  change (actionRep O O χ g)
      ((tateDualExtOfCocycle_ι L x hx o) ((extLatticeOfCocycle L x hx).ρ g⁻¹ (l, c))) =
    (tateDualExtOfCocycle_ι L x hx ((actionRep O O χ g) o)) (l, c)
  simp only [tateDualExtOfCocycle_ι, LinearMap.coe_mk,
    AddHom.coe_mk, LinearMap.smulRight_apply, LinearMap.snd_apply]
  change (χ g : ℤ_[p]) • (c * o) = c * ((χ g : ℤ_[p]) • o)
  simp only [Algebra.smul_def]
  ring

/-- `Γ`-equivariance of `V_x^∨(1) ↠ L^∨(1)`. -/
lemma tateDualExtOfCocycle_π_equivariant (L : GalLattice O Γ) (x : Γ → L.Carrier)
    (hx : x ∈ crysCocycles L.ρ) (g : Γ) (f : (tateDualExtOfCocycle L x hx).Carrier) :
    tateDualExtOfCocycle_π L x hx ((tateDualExtOfCocycle L x hx).ρ g f) =
      L.tateDual.ρ g (tateDualExtOfCocycle_π L x hx f) := by
  ext l
  change (actionRep O O χ g) (f ((extLatticeOfCocycle L x hx).ρ g⁻¹ (l, (0 : O)))) =
    (actionRep O O χ g) (f (L.ρ g⁻¹ l, (0 : O)))
  rw [extLatticeOfCocycle_rho_apply, zero_smul, add_zero]

/-- Explicit extension cocycle of `0 → O(1) → V_x^∨(1) → L^∨(1) → 0` on the section
`tateDualExtOfCocycle_section`:
`g • s(φ) - s(g • φ) = -ι((g • φ)(x g))`. -/
lemma tateDualExtOfCocycle_section_cocycle (L : GalLattice O Γ) (x : Γ → L.Carrier)
    (hx : x ∈ crysCocycles L.ρ) (g : Γ) (φ : L.tateDual.Carrier) :
    (tateDualExtOfCocycle L x hx).ρ g (tateDualExtOfCocycle_section L x hx φ) -
        tateDualExtOfCocycle_section L x hx (L.tateDual.ρ g φ) =
      tateDualExtOfCocycle_ι L x hx (-(L.tateDual.ρ g φ (x g))) := by
  apply LinearMap.ext
  rintro ⟨l, c⟩
  have hinv : x g⁻¹ = -L.ρ g⁻¹ (x g) := crysCocycles_inv hx g
  change (actionRep O O χ g) (φ (L.ρ g⁻¹ l + c • x g⁻¹)) -
      (actionRep O O χ g) (φ (L.ρ g⁻¹ l)) =
    c • -(actionRep O O χ g) (φ (L.ρ g⁻¹ (x g)))
  rw [map_add, map_smul, map_add, add_sub_cancel_left, hinv, map_neg, smul_neg, map_neg,
    map_smul, smul_neg]

/-- **Crystallinity of `V_x^∨(1)`:** if `IsCrystalline L.ρ` and `x ∈ crysCocycles L.ρ`, then
`tateDualExtOfCocycle L x hx` is crystalline. -/
theorem tateDualExtOfCocycle_isCrystalline [Module.Finite ℤ_[p] O] {L : GalLattice O Γ}
    (hL : IsCrystalline L.ρ) {x : Γ → L.Carrier} (hx : x ∈ crysCocycles L.ρ) :
    IsCrystalline (tateDualExtOfCocycle L x hx).ρ := by
  have hext : IsCrystalline (extLatticeOfCocycle L x hx).ρ :=
    extLatticeOfCocycle_isCrystalline hL hx
  exact (hext.of_pairing (σ := (tateDualExtOfCocycle L x hx).ρ) le_top 1 1
    (by simp [Units.smul_def])).1

/-- Continuity of the diagonal pairing `g ↦ zmodPowToUnits P.exponent (P.modPairing (y g) (x g))`
for crystalline cocycles `y ∈ crysCocycles Y.ρ` and `x ∈ crysCocycles L.ρ`. -/
lemma crysCocycles_modPairing_diag_continuous [Module.Finite ℤ_[p] O]
    [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (hj : Topology.IsOpenEmbedding (toGp : Γ → Gp p))
    {Y L : GalLattice O Γ} (hY : IsPotentiallyCrystalline Y.ρ) (hL : IsPotentiallyCrystalline L.ρ)
    (P : Pairing Y L) {y : Γ → Y.Carrier} {x : Γ → L.Carrier}
    (hy : y ∈ crysCocycles Y.ρ) (hx : x ∈ crysCocycles L.ρ) :
    Continuous (fun g : Γ => zmodPowToUnits P.exponent (P.modPairing (y g) (x g))) := by
  refine (isLocallyConstant_of_eventually_mul ?_).continuous
  rw [← nearOne_eq_nhds_one hj]
  filter_upwards [crysCocycles.eventually_eq_pow_smul hY hy P.exponent,
    crysCocycles.eventually_eq_pow_smul hL hx P.exponent] with u ⟨vy, hvy⟩ ⟨vx, hvx⟩ g
  have hy_gu : y (g * u) = y g + p ^ P.exponent • Y.ρ g vy := by
    rw [crysCocycles_isCocycle hy g u, hvy, map_nsmul]
  have hx_gu : x (g * u) = x g + p ^ P.exponent • L.ρ g vx := by
    rw [crysCocycles_isCocycle hx g u, hvx, map_nsmul]
  have hkill : ∀ a : QuotSpan ((p : ℤ_[p]) ^ P.exponent), p ^ P.exponent • a = 0 :=
    fun a => Selmer.nsmul_quot_eq_zero dvd_rfl a
  have hpair : P.modPairing (y (g * u)) (x (g * u)) = P.modPairing (y g) (x g) := by
    simp only [hy_gu, hx_gu, map_add, map_nsmul, LinearMap.add_apply, LinearMap.smul_apply,
      hkill, add_zero]
  rw [hpair]

end CrystallineExtensions

/-! ============================================================================================
## Section 2: Pairing Factorization & Equivariance
============================================================================================ -/

section PairingFactorization

variable {p : ℕ} [ThePrime p] {O Γ : Type} [CommRing O] [Algebra ℤ_[p] O] [Group Γ] [OverGp Γ p]

/-- The `O`-linear map `Y → L^∨(1)` induced by a pairing `P : Pairing Y L`:
`y ↦ (l ↦ P.integralForm (y ⊗ₜ[O] l))`. -/
def toTateDual {Y L : GalLattice O Γ} (P : Pairing Y L) :
    Y.Carrier →ₗ[O] L.tateDual.Carrier :=
  TensorProduct.curry P.integralForm

@[simp]
lemma toTateDual_apply {Y L : GalLattice O Γ} (P : Pairing Y L) (y : Y.Carrier) (l : L.Carrier) :
    toTateDual P y l = P.integralForm (y ⊗ₜ[O] l) := rfl

/-- Exact coboundary defect of `toTateDual P`:
`L.tateDual.ρ g (toTateDual P y) - toTateDual P (Y.ρ g y) = p^m • curry (P.cocycle g) (Y.ρ g y)`. -/
lemma toTateDual_coboundary {Y L : GalLattice O Γ} (P : Pairing Y L)
    (g : Γ) (y : Y.Carrier) :
    L.tateDual.ρ g (toTateDual P y) - toTateDual P (Y.ρ g y) =
      p ^ P.exponent • TensorProduct.curry (P.cocycle.val g) (Y.ρ g y) := by
  ext l
  have hcov := LinearMap.congr_fun (P.pow_smul_cocycle g) (Y.ρ g y ⊗ₜ[O] l)
  have hinv_tprod : (Y.tensor L).ρ g⁻¹ (Y.ρ g y ⊗ₜ[O] l) = y ⊗ₜ[O] L.ρ g⁻¹ l := by
    simp only [GalLattice.tensor, Representation.tprod_apply, TensorProduct.map_tmul]
    have hy : Y.ρ g⁻¹ (Y.ρ g y) = y := by
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
    rw [hy]
  have hact : (Y.tensor L).tateDual.ρ g P.integralForm (Y.ρ g y ⊗ₜ[O] l) =
      L.tateDual.ρ g (toTateDual P y) l := by
    change (actionRep O O χ g) (P.integralForm ((Y.tensor L).ρ g⁻¹ (Y.ρ g y ⊗ₜ[O] l))) =
      (actionRep O O χ g) (P.integralForm (y ⊗ₜ[O] L.ρ g⁻¹ l))
    rw [hinv_tprod]
  simpa [toTateDual, hact] using hcov.symm

/-- **Mod-`p^m` equivariance of `toTateDual P`:** the reduction of `toTateDual P : Y → L^∨(1)`
modulo `p ^ P.exponent • L^∨(1)` is `Γ`-equivariant. -/
lemma toTateDual_mod_equivariant {Y L : GalLattice O Γ} (P : Pairing Y L)
    (g : Γ) (y : Y.Carrier) :
    Submodule.Quotient.mk
        (p := LinearMap.range ((p ^ P.exponent : ℕ) •
          (LinearMap.id : L.tateDual.Carrier →ₗ[O] L.tateDual.Carrier)))
        (toTateDual P (Y.ρ g y)) =
      Submodule.Quotient.mk
        (p := LinearMap.range ((p ^ P.exponent : ℕ) •
          (LinearMap.id : L.tateDual.Carrier →ₗ[O] L.tateDual.Carrier)))
        (L.tateDual.ρ g (toTateDual P y)) := by
  symm
  rw [Submodule.Quotient.eq, toTateDual_coboundary P g y]
  exact ⟨TensorProduct.curry (P.cocycle.val g) (Y.ρ g y), rfl⟩

/-- **Exact pairing factorization:** `P.modPairing y l = mkQ (P.toZp (toTateDual P y l))`. -/
lemma modPairing_eq_toZp_toTateDual {Y L : GalLattice O Γ} (P : Pairing Y L)
    (y : Y.Carrier) (l : L.Carrier) :
    P.modPairing y l =
      Submodule.mkQ (Ideal.span {(p : ℤ_[p]) ^ P.exponent}) (P.toZp (toTateDual P y l)) := rfl

end PairingFactorization

/-! ============================================================================================
## Section 3: Coefficient Extension & Integral Retraction Descent (`O ↪ O'`)
============================================================================================ -/

section CoefficientDescent

/-- **Integral Retraction Lemma (DVR / PID Saturation, no trace integrality assumed):**
For any PID `O` and nontrivial finite free `O`-algebra `O'` such that
`O' ⧸ LinearMap.range (Algebra.linearMap O O')` is torsion-free (i.e., `1 ∈ O'` is primitive /
`O · 1` is saturated in `O'`), there exists an `O`-linear retraction `r : O' →ₗ[O] O` with
`r 1 = 1`. -/
theorem exists_retraction_of_saturated_one
    {O O' : Type*} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O]
    [CommRing O'] [Nontrivial O'] [Algebra O O'] [Module.Finite O O'] [Module.Free O O']
    (h_tf : Module.IsTorsionFree O (O' ⧸ LinearMap.range (Algebra.linearMap O O'))) :
    ∃ r : O' →ₗ[O] O, r 1 = 1 := by
  let f : O →ₗ[O] O' := Algebra.linearMap O O'
  let S : Submodule O O' := LinearMap.range f
  -- Step 1: `O' ⧸ S` is finitely generated and torsion-free over the PID `O`, hence free & projective.
  have : Module.Finite O (O' ⧸ S) := Module.Finite.of_surjective S.mkQ S.mkQ_surjective
  have : Module.IsTorsionFree O (O' ⧸ S) := h_tf
  have : Module.Free O (O' ⧸ S) := Module.free_of_finite_type_torsion_free'
  have : Module.Projective O (O' ⧸ S) := Module.Projective.of_free
  -- Step 2: Split the surjection `S.mkQ : O' →ₗ[O] O' ⧸ S`.
  obtain ⟨s, hs⟩ := Module.projective_lifting_property S.mkQ LinearMap.id S.mkQ_surjective
  -- Step 3: `proj := id - s ∘ mkQ` projects `O'` onto `S` and fixes `S` pointwise.
  let proj : O' →ₗ[O] O' := LinearMap.id - s.comp S.mkQ
  have hproj_mem : ∀ x : O', proj x ∈ S := by
    intro x
    rw [← S.ker_mkQ, LinearMap.mem_ker]
    change S.mkQ (x - s (S.mkQ x)) = 0
    rw [map_sub, ← LinearMap.comp_apply, hs, LinearMap.id_apply, sub_self]
  have hf1 : f 1 = 1 := by simp [f]
  have hproj_one : proj 1 = 1 := by
    have h1S : (1 : O') ∈ S := ⟨1, hf1⟩
    change (1 : O') - s (Submodule.Quotient.mk 1) = 1
    rw [(Submodule.Quotient.mk_eq_zero S).mpr h1S, map_zero, sub_zero]
  -- Step 4: `f : O →ₗ[O] O'` is injective since `O'` is free over `O` and nontrivial.
  have hf_inj : Function.Injective f := by
    intro a b hab
    have hsub : (a - b) • (1 : O') = 0 := by
      have : f (a - b) = 0 := by rw [map_sub, hab, sub_self]
      simpa [f, Algebra.linearMap_apply, Algebra.smul_def] using this
    have h1ne : (1 : O') ≠ 0 := one_ne_zero
    have ha_eq : a - b = 0 := (smul_eq_zero.mp hsub).resolve_right h1ne
    exact sub_eq_zero.mp ha_eq
  -- Step 5: Compose `proj` with the inverse of `O ≃ₗ[O] S`.
  let e : O ≃ₗ[O] S := LinearEquiv.ofInjective f hf_inj
  let r : O' →ₗ[O] O := e.symm.toLinearMap.comp (proj.codRestrict S hproj_mem)
  refine ⟨r, ?_⟩
  change e.symm ⟨proj 1, hproj_mem 1⟩ = 1
  apply e.injective
  rw [e.apply_symm_apply]
  apply Subtype.ext
  change proj 1 = f 1
  rw [hproj_one, hf1]

/-- Specialization of `exists_retraction_of_saturated_one` to any inclusion `O ≤ O'` of
coefficient rings `O O' : CoeffRing p`. -/
theorem CoeffRing.exists_retraction_of_le {p : ℕ} [ThePrime p] {O O' : CoeffRing p}
    (hO : O ≤ O') :
    letI : Algebra O O' := (Subalgebra.inclusion hO).toAlgebra
    ∃ r : O' →ₗ[O] O, r 1 = 1 := by
  let _ : Algebra O O' := (Subalgebra.inclusion hO).toAlgebra
  have : IsScalarTower ℤ_[p] O O' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Module.Finite O O' := Module.Finite.of_restrictScalars_finite ℤ_[p] O O'
  have : Module.IsTorsionFree O O' := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro a x hax
    have hval : (a.val : PadicAlgCl p) * x.val = 0 := congrArg Subtype.val hax
    rcases mul_eq_zero.mp hval with ha | hx
    · exact Or.inl (Subtype.ext ha)
    · exact Or.inr (Subtype.ext hx)
  have : Module.Free O O' := Module.free_of_finite_type_torsion_free'
  have h_tf : Module.IsTorsionFree O (O' ⧸ LinearMap.range (Algebra.linearMap O O')) := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro a q haq
    by_cases ha : a = 0
    · exact Or.inl ha
    · right
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      have haq' : Submodule.Quotient.mk (p := LinearMap.range (Algebra.linearMap O O')) (a • x) = 0 :=
        haq
      rw [Submodule.Quotient.mk_eq_zero] at haq'
      rcases haq' with ⟨b, hb⟩
      rw [Submodule.Quotient.mk_eq_zero]
      -- In `PadicAlgCl p`, `a.val * x.val = b.val`, so `x.val = b.val / a.val ∈ K` and `‖x.val‖ ≤ 1`.
      obtain ⟨K, hK⟩ := CoeffRing.exists_mem_iff O
      have ha_ne : (a.val : PadicAlgCl p) ≠ 0 := fun h0 => ha (Subtype.ext h0)
      have hmul : (a.val : PadicAlgCl p) * x.val = b.val := by
        have hval := congrArg Subtype.val hb
        exact hval.symm
      have hx_eq : x.val = b.val / a.val := eq_div_of_mul_eq ha_ne (by rw [mul_comm]; exact hmul)
      have hx_mem : x.val ∈ O.val := by
        rw [hK]
        refine ⟨CoeffRing.norm_le_one x, ?_⟩
        rw [hx_eq]
        exact div_mem ((hK b.val).mp b.prop).2 ((hK a.val).mp a.prop).2
      exact ⟨⟨x.val, hx_mem⟩, Subtype.ext rfl⟩
  exact exists_retraction_of_saturated_one h_tf

section BaseChangeDescent

variable {p : ℕ} [ThePrime p] {O O' Γ : Type}
  [CommRing O] [Algebra ℤ_[p] O]
  [CommRing O'] [Algebra ℤ_[p] O'] [Algebra O O'] [IsScalarTower ℤ_[p] O O']
  [Group Γ]

/-- Base-change of a `GalLattice O Γ` to an `O`-algebra `O'`: carrier `O' ⊗[O] Y.Carrier`,
with `Γ` acting on the right factor. -/
abbrev baseChangeLattice (O' : Type) [CommRing O'] [Algebra ℤ_[p] O'] [Algebra O O']
    [IsScalarTower ℤ_[p] O O'] (Y : GalLattice O Γ) : GalLattice O' Γ :=
  GalLattice.mk (O' ⊗[O] Y.Carrier)
    { toFun := fun g => LinearMap.baseChange O' (Y.ρ g)
      map_one' := by
        ext y
        simp
      map_mul' := fun g h => by
        ext y
        simp [map_mul] }

@[simp]
lemma baseChangeLattice_rho_tmul (Y : GalLattice O Γ) (g : Γ) (o' : O') (v : Y.Carrier) :
    (baseChangeLattice O' Y).ρ g (o' ⊗ₜ[O] v) = o' ⊗ₜ[O] (Y.ρ g v) := rfl

variable [OverGp Γ p]

/-- Base-change preserves crystallinity: if `IsCrystalline Y.ρ`, then
`IsCrystalline (baseChangeLattice O' Y).ρ`. -/
theorem baseChangeLattice_isCrystalline {Y : GalLattice O Γ} (hY : IsCrystalline Y.ρ) :
    IsCrystalline (baseChangeLattice O' Y).ρ := by
  refine isAdmissible_of_one_tmul_mem_span fun z => ?_
  induction z using TensorProduct.inductionOn with
  | tmul o' v =>
    let ι : Y.Carrier →ₗ[ℤ_[p]] (baseChangeLattice O' Y).Carrier :=
      { toFun := fun w => o' ⊗ₜ[O] w
        map_add' := fun w₁ w₂ => tmul_add o' w₁ w₂
        map_smul' := fun a w => by
          change o' ⊗ₜ[O] (a • w) = a • (o' ⊗ₜ[O] w)
          rw [← algebraMap_smul O a w, tmul_smul, algebraMap_smul] }
    have hι_eq : ∀ (g : Γ) (w : Y.Carrier),
        ι (Y.ρ g w) = (baseChangeLattice O' Y).ρ g (ι w) := fun _ _ => rfl
    have hmem := hY.periodTensorMap_mem_span_fixedPeriods (Filter.Eventually.of_forall hι_eq)
      ((1 : Bmax) ⊗ₜ[ℤ_[p]] v)
    simpa [periodTensorMap, ι] using hmem
  | add z₁ z₂ hz₁ hz₂ =>
    rw [tmul_add]
    exact Submodule.add_mem _ hz₁ hz₂

/-- Base-change of a function `y : Γ → Y.Carrier` to `Γ → (baseChangeLattice O' Y).Carrier`:
`g ↦ 1 ⊗ₜ[O] y g`. -/
def baseChangeCocycle (O' : Type) [CommRing O'] [Algebra ℤ_[p] O'] [Algebra O O']
    [IsScalarTower ℤ_[p] O O'] {Y : GalLattice O Γ} (y : Γ → Y.Carrier) :
    Γ → (baseChangeLattice O' Y).Carrier :=
  fun g => (1 : O') ⊗ₜ[O] y g

/-- Base-change sends crystalline cocycles to crystalline cocycles. -/
lemma baseChangeCocycle_mem_crysCocycles {Y : GalLattice O Γ} {y : Γ → Y.Carrier}
    (hy : y ∈ crysCocycles Y.ρ) :
    baseChangeCocycle O' y ∈ crysCocycles (baseChangeLattice O' Y).ρ := by
  let ι : Y.Carrier →ₗ[ℤ_[p]] (baseChangeLattice O' Y).Carrier :=
    { toFun := fun w => (1 : O') ⊗ₜ[O] w
      map_add' := fun w₁ w₂ => tmul_add (1 : O') w₁ w₂
      map_smul' := fun a w => by
        change (1 : O') ⊗ₜ[O] (a • w) = a • ((1 : O') ⊗ₜ[O] w)
        rw [← algebraMap_smul O a w, tmul_smul, algebraMap_smul] }
  exact crysCocycles.comp_mem hy ι (fun _ _ => rfl)

/-- Base-change of an `O`-bilinear form `f : Y ⊗[O] L →ₗ[O] O` to an `O'`-linear form
`((O' ⊗[O] Y) ⊗[O'] (O' ⊗[O] L)) →ₗ[O'] O'` sending `(o₁ ⊗ₜ y) ⊗ₜ (o₂ ⊗ₜ l)` to
`o₁ * o₂ * algebraMap O O' (f (y ⊗ₜ l))`. -/
def baseChangeForm {Y L : GalLattice O Γ} :
    (Y.tensor L).tateDual.Carrier →ₗ[ℤ_[p]]
      ((baseChangeLattice O' Y).tensor (baseChangeLattice O' L)).tateDual.Carrier where
  toFun f :=
    TensorProduct.lift
      (LinearMap.liftBaseChange O'
        { toFun := fun y =>
            LinearMap.liftBaseChange O'
              ((Algebra.linearMap O O').comp ((TensorProduct.curry f) y))
          map_add' := fun y₁ y₂ => by
            apply LinearMap.ext
            intro z
            induction z using TensorProduct.inductionOn with
            | tmul o₂ l => simp [map_add, mul_add]
            | add z₁ z₂ hz₁ hz₂ =>
              rw [map_add (liftBaseChange O' (Algebra.linearMap O O' ∘ₗ (curry f) (y₁ + y₂))),
                map_add (liftBaseChange O' (Algebra.linearMap O O' ∘ₗ (curry f) y₁) +
                  liftBaseChange O' (Algebra.linearMap O O' ∘ₗ (curry f) y₂)), hz₁, hz₂]
          map_smul' := fun a y => by
            apply LinearMap.ext
            intro z
            induction z using TensorProduct.inductionOn with
            | tmul o₂ l =>
              simp only [LinearMap.coe_comp, Function.comp_apply, Algebra.linearMap_apply,
                curry_apply, map_smul, RingHom.id_apply, LinearMap.smul_apply,
                LinearMap.liftBaseChange_tmul, smul_eq_mul, map_mul, Algebra.smul_def]
              ring
            | add z₁ z₂ hz₁ hz₂ =>
              simp only [map_add, LinearMap.smul_apply, hz₁, hz₂] })
  map_add' f₁ f₂ := by
    apply TensorProduct.ext'
    intro x z
    induction x using TensorProduct.inductionOn with
    | add x₁ x₂ hx₁ hx₂ => simp only [add_tmul, map_add, LinearMap.add_apply, hx₁, hx₂]
    | tmul o₁ y =>
      induction z using TensorProduct.inductionOn with
      | add z₁ z₂ hz₁ hz₂ => simp only [tmul_add, map_add, LinearMap.add_apply, hz₁, hz₂]
      | tmul o₂ l =>
        simp [LinearMap.liftBaseChange_tmul, mul_add]
  map_smul' a f := by
    apply TensorProduct.ext'
    intro x z
    induction x using TensorProduct.inductionOn with
    | add x₁ x₂ hx₁ hx₂ => simp only [add_tmul, map_add, LinearMap.smul_apply, hx₁, hx₂]
    | tmul o₁ y =>
      induction z using TensorProduct.inductionOn with
      | add z₁ z₂ hz₁ hz₂ => simp only [tmul_add, map_add, LinearMap.smul_apply, hz₁, hz₂]
      | tmul o₂ l =>
        simp only [RingHom.id_apply, lift.tmul, LinearMap.liftBaseChange_tmul, LinearMap.coe_mk,
          AddHom.coe_mk, LinearMap.coe_comp, Function.comp_apply, Algebra.linearMap_apply,
          curry_apply, LinearMap.smul_apply, smul_eq_mul]
        rw [← algebraMap_smul O a (f (y ⊗ₜ[O] l)), smul_eq_mul, map_mul,
          ← IsScalarTower.algebraMap_apply ℤ_[p] O O', Algebra.smul_def]
        ring

@[simp]
lemma baseChangeForm_tmul {Y L : GalLattice O Γ} (f : (Y.tensor L).tateDual.Carrier)
    (o₁ o₂ : O') (y : Y.Carrier) (l : L.Carrier) :
    baseChangeForm (O' := O') f ((o₁ ⊗ₜ[O] y) ⊗ₜ[O'] (o₂ ⊗ₜ[O] l)) =
      o₁ * (o₂ * algebraMap O O' (f (y ⊗ₜ[O] l))) := by
  simp [baseChangeForm, LinearMap.liftBaseChange_tmul]

/-- `baseChangeForm` is `Γ`-equivariant. -/
lemma baseChangeForm_equivariant {Y L : GalLattice O Γ} (g : Γ)
    (f : (Y.tensor L).tateDual.Carrier) :
    baseChangeForm (O' := O') ((Y.tensor L).tateDual.ρ g f) =
      ((baseChangeLattice O' Y).tensor (baseChangeLattice O' L)).tateDual.ρ g
        (baseChangeForm (O' := O') f) := by
  apply TensorProduct.ext'
  intro x z
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ hx₁ hx₂ => simp only [add_tmul, map_add, hx₁, hx₂]
  | tmul o₁ y =>
    induction z using TensorProduct.inductionOn with
    | add z₁ z₂ hz₁ hz₂ => simp only [tmul_add, map_add, hz₁, hz₂]
    | tmul o₂ l =>
      change baseChangeForm (O' := O') ((Y.tensor L).tateDual.ρ g f)
          ((o₁ ⊗ₜ[O] y) ⊗ₜ[O'] (o₂ ⊗ₜ[O] l)) =
        (actionRep O' O' χ g) (baseChangeForm (O' := O') f
          (((baseChangeLattice O' Y).tensor (baseChangeLattice O' L)).ρ g⁻¹
            ((o₁ ⊗ₜ[O] y) ⊗ₜ[O'] (o₂ ⊗ₜ[O] l))))
      simp only [GalLattice.tensor, Representation.tprod_apply, TensorProduct.map_tmul]
      rw [baseChangeLattice_rho_tmul, baseChangeLattice_rho_tmul, baseChangeForm_tmul,
        baseChangeForm_tmul]
      change o₁ * (o₂ * algebraMap O O' ((χ g : ℤ_[p]) • f (Y.ρ g⁻¹ y ⊗ₜ[O] L.ρ g⁻¹ l))) =
        (χ g : ℤ_[p]) • (o₁ * (o₂ * algebraMap O O' (f (Y.ρ g⁻¹ y ⊗ₜ[O] L.ρ g⁻¹ l))))
      simp only [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply ℤ_[p] O O']
      ring

/-- Base-change of a `Pairing Y L` along `O →ₐ[ℤ_[p]] O'` equipped with an `O`-linear retraction
`r : O' →ₗ[O] O` (with `P'.toZp := P.toZp.comp (r.restrictScalars ℤ_[p])`). -/
def baseChangePairingOfRetraction (O' : Type) [CommRing O'] [Algebra ℤ_[p] O'] [Algebra O O']
    [IsScalarTower ℤ_[p] O O'] (r : O' →ₗ[O] O) {Y L : GalLattice O Γ} (P : Pairing Y L) :
    Pairing (baseChangeLattice O' Y) (baseChangeLattice O' L) where
  exponent := P.exponent
  integralForm := baseChangeForm (O' := O') P.integralForm
  toZp := P.toZp.comp (r.restrictScalars ℤ_[p])
  cocycle :=
    ⟨baseChangeForm (O' := O') ∘ P.cocycle.val,
      crysCocycles.comp_mem P.cocycle.prop (baseChangeForm (O' := O'))
        (fun g f => baseChangeForm_equivariant g f)⟩
  pow_smul_cocycle g := by
    change p ^ P.exponent • baseChangeForm (O' := O') (P.cocycle.val g) =
      ((baseChangeLattice O' Y).tensor (baseChangeLattice O' L)).tateDual.ρ g
        (baseChangeForm (O' := O') P.integralForm) - baseChangeForm (O' := O') P.integralForm
    rw [← map_nsmul, P.pow_smul_cocycle g, map_sub, baseChangeForm_equivariant]

/-- On base-changed elements `1 ⊗ₜ y` and `1 ⊗ₜ l`, `baseChangePairingOfRetraction` agrees
identically with `P.modPairing` whenever `r 1 = 1`. -/
lemma baseChangePairingOfRetraction_modPairing (r : O' →ₗ[O] O) (hr : r 1 = 1)
    {Y L : GalLattice O Γ} (P : Pairing Y L) (y : Y.Carrier) (l : L.Carrier) :
    (baseChangePairingOfRetraction O' r P).modPairing ((1 : O') ⊗ₜ[O] y) ((1 : O') ⊗ₜ[O] l) =
      P.modPairing y l := by
  change Submodule.mkQ (Ideal.span {(p : ℤ_[p]) ^ P.exponent})
      (P.toZp (r (baseChangeForm (O' := O') P.integralForm
        (((1 : O') ⊗ₜ[O] y) ⊗ₜ[O'] ((1 : O') ⊗ₜ[O] l))))) =
    Submodule.mkQ (Ideal.span {(p : ℤ_[p]) ^ P.exponent}) (P.toZp (P.integralForm (y ⊗ₜ[O] l)))
  rw [baseChangeForm_tmul, one_mul, one_mul]
  have hr_alg : r (algebraMap O O' (P.integralForm (y ⊗ₜ[O] l))) = P.integralForm (y ⊗ₜ[O] l) := by
    have hsmul : algebraMap O O' (P.integralForm (y ⊗ₜ[O] l)) =
        P.integralForm (y ⊗ₜ[O] l) • (1 : O') := by
      rw [Algebra.smul_def, mul_one]
    rw [hsmul, map_smul, hr, smul_eq_mul, mul_one]
  rw [hr_alg]

/-- **Coefficient Descent for `IsCupCoboundary` (`galois_local_derivation.tex:185-189`):**
Given `O →ₐ[ℤ_[p]] O'` with an `O`-linear retraction `r : O' →ₗ[O] O` satisfying `r 1 = 1`,
if the base-changed cup product `(baseChangePairingOfRetraction O' r P).IsCupCoboundary y' x'`
is a coboundary, then `P.IsCupCoboundary y x` is a coboundary. -/
theorem isCupCoboundary_descent_of_retraction [TopologicalSpace Γ]
    (r : O' →ₗ[O] O) (hr : r 1 = 1)
    {Y L : GalLattice O Γ} (P : Pairing Y L)
    (y : Γ → Y.Carrier) (x : Γ → L.Carrier) :
    (baseChangePairingOfRetraction O' r P).IsCupCoboundary
        (baseChangeCocycle O' y) (baseChangeCocycle O' x) →
      P.IsCupCoboundary y x := by
  intro h
  have hfun :
      (fun q : Γ × Γ =>
        zmodPowToUnits (baseChangePairingOfRetraction O' r P).exponent
          ((baseChangePairingOfRetraction O' r P).modPairing
            (baseChangeCocycle O' y q.1)
            ((baseChangeLattice O' L).ρ q.1 (baseChangeCocycle O' x q.2)))) =
      (fun q : Γ × Γ =>
        zmodPowToUnits P.exponent (P.modPairing (y q.1) (L.ρ q.1 (x q.2)))) := by
    funext q
    change zmodPowToUnits P.exponent
        ((baseChangePairingOfRetraction O' r P).modPairing
          ((1 : O') ⊗ₜ[O] y q.1)
          ((baseChangeLattice O' L).ρ q.1 ((1 : O') ⊗ₜ[O] x q.2))) = _
    rw [baseChangeLattice_rho_tmul, baseChangePairingOfRetraction_modPairing r hr P]
  rwa [Pairing.IsCupCoboundary, hfun] at h

end BaseChangeDescent

end CoefficientDescent

end New.Congruences.FontaineLaffaille
