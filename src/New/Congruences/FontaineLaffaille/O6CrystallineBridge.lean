/-
Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
-/
import New.Congruences.FontaineLaffaille.O6UnconditionalAssembly
import New.Congruences.FontaineLaffaille.CrystallineCocycleDescent
import New.Congruences.FontaineLaffaille.ChartFreeDual
import New.Congruences.FontaineLaffaille.ChartRatio

/-!
# Crystalline-to-Fontaine–Laffaille Bridge (`crysCocycles` → `dualDefect = 0`)

The two endpoint theorems take `UnramFLIntegralComparisonData`. They construct twisted
extensions and prove zero defect when the comparison, base and twist hypotheses hold.
The jump convention for the contravariant realization is `[-(p - 2), 0]`. The field
`gr_projective` concerns the lifted coefficient action on the prescribed lattice.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

namespace New.Congruences.FontaineLaffaille

open New New.Period New.Lift New.Variety Ideal Submodule TensorProduct

/-! ============================================================================================
## Section 1: Crystalline Extension Lattices `extLatticeY`, `extLatticeXDual`, and Weight Spread
============================================================================================ -/

section CrystallineExtensionsAndWeights

variable {p : ℕ} [hp : ThePrime p] {O Γ : Type} [CommRing O] [Algebra ℤ_[p] O]
  [Module.Free ℤ_[p] O] [Group Γ] [OverGp Γ p]

/-- `InClass ⊤ ⊥ U Y` immediately gives `IsCrystalline Y.ρ` (since `nearOne Γ ⊔ ⊤ = ⊤`). -/
lemma inClass_isCrystalline_of_top {U : (O →ₐ[ℤ_[p]] ℂ_[p]) → Finset ℤ} {Y : GalLattice O Γ}
    (hY : InClass ⊤ ⊥ U Y) : IsCrystalline Y.ρ := by
  have hadm := hY.isAdmissible
  rwa [sup_top_eq] at hadm

/-- The crystalline extension lattice `V_y` (`0 → Y → V_y → O → 0`) associated to a crystalline
cocycle `y ∈ crysCocycles Y.ρ`. -/
abbrev extLatticeY (Y : GalLattice O Γ) (y : Γ → Y.Carrier) (hy : y ∈ crysCocycles Y.ρ) :
    GalLattice O Γ :=
  extLatticeOfCocycle Y y hy

/-- The crystalline Tate-dual extension lattice `V_x^∨(1)` (`0 → O(1) → V_x^∨(1) → L^∨(1) → 0`)
associated to a crystalline cocycle `x ∈ crysCocycles L.ρ`. -/
abbrev extLatticeXDual (L : GalLattice O Γ) (x : Γ → L.Carrier) (hx : x ∈ crysCocycles L.ρ) :
    GalLattice O Γ :=
  tateDualExtOfCocycle L x hx

/-- `extLatticeY Y y hy` is crystalline whenever `Y` lies in `InClass ⊤ ⊥ U`. -/
theorem extLatticeY_isCrystalline_of_inClass {U : (O →ₐ[ℤ_[p]] ℂ_[p]) → Finset ℤ}
    {Y : GalLattice O Γ} (hY : InClass ⊤ ⊥ U Y) {y : Γ → Y.Carrier} (hy : y ∈ crysCocycles Y.ρ) :
    IsCrystalline (extLatticeY Y y hy).ρ :=
  extLatticeOfCocycle_isCrystalline (inClass_isCrystalline_of_top hY) hy

/-- The Tate dual of `extLatticeY Y y hy` is crystalline whenever `Y` lies in `InClass ⊤ ⊥ U`. -/
theorem extLatticeY_tateDual_isCrystalline_of_inClass [Module.Finite ℤ_[p] O]
    {U : (O →ₐ[ℤ_[p]] ℂ_[p]) → Finset ℤ} {Y : GalLattice O Γ} (hY : InClass ⊤ ⊥ U Y)
    {y : Γ → Y.Carrier} (hy : y ∈ crysCocycles Y.ρ) :
    IsCrystalline (extLatticeY Y y hy).tateDual.ρ :=
  tateDualExtOfCocycle_isCrystalline (inClass_isCrystalline_of_top hY) hy

/-- `extLatticeXDual L x hx` is crystalline whenever `L` lies in `InClass ⊤ ⊥ U'`. -/
theorem extLatticeXDual_isCrystalline_of_inClass [Module.Finite ℤ_[p] O]
    {U' : (O →ₐ[ℤ_[p]] ℂ_[p]) → Finset ℤ} {L : GalLattice O Γ} (hL : InClass ⊤ ⊥ U' L)
    {x : Γ → L.Carrier} (hx : x ∈ crysCocycles L.ρ) :
    IsCrystalline (extLatticeXDual L x hx).ρ :=
  tateDualExtOfCocycle_isCrystalline (inClass_isCrystalline_of_top hL) hx

/-- The Tate dual of `extLatticeXDual L x hx` is crystalline whenever `L` lies in `InClass ⊤ ⊥ U'`. -/
theorem extLatticeXDual_tateDual_isCrystalline_of_inClass [Module.Finite ℤ_[p] O]
    {U' : (O →ₐ[ℤ_[p]] ℂ_[p]) → Finset ℤ} {L : GalLattice O Γ} (hL : InClass ⊤ ⊥ U' L)
    {x : Γ → L.Carrier} (hx : x ∈ crysCocycles L.ρ) :
    IsCrystalline (extLatticeXDual L x hx).tateDual.ρ :=
  ((extLatticeXDual_isCrystalline_of_inClass hL hx).of_pairing
    (σ := (extLatticeXDual L x hx).tateDual.ρ) le_top 1 1 (by
      intro g f φ
      change (χ g : ℤ_[p]) •
          f (((extLatticeXDual L x hx).ρ g⁻¹) ((extLatticeXDual L x hx).ρ g φ)) =
        ((χ g ^ (1 : ℤ) : ℤ_[p]ˣ) : ℤ_[p]) • f φ
      have hinv : (extLatticeXDual L x hx).ρ g⁻¹ ((extLatticeXDual L x hx).ρ g φ) = φ := by
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
      rw [hinv, zpow_one])).1

/-- Both `y ∈ crysCocycles Y.ρ` and `x ∈ crysCocycles L.ρ` descend to `B_cris`-coboundary
witnesses via `CrystallineCocycleDescent.crysCocycles_toBcris_witness`. -/
lemma crysCocycles_pair_toBcris_witness {Y L : GalLattice O Γ}
    {y : Γ → Y.Carrier} {x : Γ → L.Carrier}
    (hy : y ∈ crysCocycles Y.ρ) (hx : x ∈ crysCocycles L.ρ) :
    (∃ zy : Bcris (p := p) ⊗[ℤ_[p]] Y.Carrier,
      ∀ g : Γ, (1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] y g =
        tensorAction (Bcris (p := p)) (toGp g) (Y.ρ g) zy - zy) ∧
    (∃ zx : Bcris (p := p) ⊗[ℤ_[p]] L.Carrier,
      ∀ g : Γ, (1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] x g =
        tensorAction (Bcris (p := p)) (toGp g) (L.ρ g) zx - zx) :=
  ⟨crysCocycles_toBcris_witness hy, crysCocycles_toBcris_witness hx⟩

/-- Hodge–Tate jumps of `extLatticeY Y y hy` at `γ` lie in `insert 0 S` whenever those of `Y`
lie in `S`. -/
lemma extLatticeY_jump_mem (Y : GalLattice O Γ) {y : Γ → Y.Carrier} (hy : y ∈ crysCocycles Y.ρ)
    (γ : O →ₐ[ℤ_[p]] ℂ_[p]) (S : Finset ℤ)
    (hS : ∀ u : ℤ, jump Y.ρ γ u ≠ 0 → u ∈ S) :
    ∀ u : ℤ, jump (extLatticeY Y y hy).ρ γ u ≠ 0 → u ∈ insert 0 S :=
  extLatticeOfCocycle_jump_mem Y hy γ S hS

/-- Hodge–Tate jumps of `extLatticeXDual L x hx` at `γ` lie in
`insert (-1) (S'.image (fun v => -v - 1))` whenever `L` is crystalline with jumps in `S'`. -/
lemma extLatticeXDual_jump_mem [Module.Finite ℤ_[p] O] {L : GalLattice O Γ}
    (hL : IsCrystalline L.ρ) {x : Γ → L.Carrier} (hx : x ∈ crysCocycles L.ρ)
    (γ : O →ₐ[ℤ_[p]] ℂ_[p]) (S' : Finset ℤ)
    (hS' : ∀ u : ℤ, jump L.ρ γ u ≠ 0 → u ∈ S') :
    ∀ u : ℤ, jump (extLatticeXDual L x hx).ρ γ u ≠ 0 →
      u ∈ insert (-1 : ℤ) (S'.image (fun v : ℤ => -v - 1)) := by
  intro u hu
  have hpc : IsPotentiallyCrystalline (extLatticeY L x hx).ρ :=
    (extLatticeOfCocycle_isCrystalline hL hx).mono le_top
  rw [jump_tateDual hpc γ u] at hu
  have hmem := extLatticeOfCocycle_jump_mem L hx γ S' hS' (-u - 1) hu
  rcases Finset.mem_insert.mp hmem with h0 | hS'mem
  · have hu1 : u = -1 := by omega
    subst hu1
    exact Finset.mem_insert_self (-1 : ℤ) _
  · refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨-u - 1, hS'mem, ?_⟩)
    omega

/-- The canonical per-embedding Hodge–Tate weight shift placing the joint weight interval of
`V_y` (`U g ∪ {0}`) and `V_x^∨(1)` (`(-U' g - 1) ∪ {-1}`) into `[-(ℓ - 2), 0]` (the exact
Hodge–Tate weight convention of `T_cris^*`, where `T_cris^*(FLModule.rankOne r) = ℤ_[p](+r)` has
jump `-r ∈ [-(ℓ - 2), 0]`):
- if `ε_g = 1`, shift by `(b + δ + W + 1) - (ℓ - 2)`;
- if `ε_g = -1`, shift by `(η + 1) - (ℓ - 2)`. -/
def jointWeightShift (b δ η W ℓ : ℕ) (ε_g : ℤˣ) : ℤ :=
  (if (ε_g : ℤ) = 1 then (b + δ + W + 1 : ℤ) else (η + 1 : ℤ)) - ((ℓ - 2 : ℕ) : ℤ)

/-- **Joint Weight Spread (`ShadowCrystallineSizes` + `ShadowFitsWindows` + `2 * b < ℓ`):**
At any embedding `g` where `U_g` fits `ShadowFitsWindows η (-ε_g) a W` and `U'_g` fits
`ShadowFitsWindows η ε_g a W` with `a ≤ b + δ`, every weight `u` in:
- `{0}`, `{-1}`,
- `U_g`, `insert 0 U_g`,
- `U'_g.image (fun v => -v - 1)`, `insert (-1) (U'_g.image (fun v => -v - 1))`
satisfies `-(ℓ - 2) ≤ u + jointWeightShift b δ η W ℓ ε_g ≤ 0`. -/
theorem joint_weights_in_fl_range_of_shadow {Q m h G b δ η W ℓ : ℕ}
    (h_sizes : ShadowCrystallineSizes Q m h G b δ η W)
    (h_loss : 2 * b < ℓ)
    {ε_g : ℤˣ} {a : ℕ} (ha : a ≤ b + δ)
    {U_g U'_g : Finset ℤ}
    (hU : ShadowFitsWindows η (-ε_g) a W U_g)
    (hU' : ShadowFitsWindows η ε_g a W U'_g) :
    let s : ℤ := jointWeightShift b δ η W ℓ ε_g
    (∀ u ∈ insert (0 : ℤ) U_g, -((ℓ - 2 : ℕ) : ℤ) ≤ u + s ∧ u + s ≤ 0) ∧
    (∀ u ∈ insert (-1 : ℤ) (U'_g.image (fun v : ℤ => -v - 1)),
      -((ℓ - 2 : ℕ) : ℤ) ≤ u + s ∧ u + s ≤ 0) := by
  have hspread : b + δ + W + 2 * η + 1 ≤ ℓ - 2 :=
    shadow_weight_spread_le_sub_two h_sizes h_loss
  have h1 : 99 * (η + W) ≤ h ^ 3 := by nlinarith [h_sizes.bound_pos, h_sizes.low_le]
  have h2 : 99 * (η + W) ≤ G := by nlinarith [h_sizes.cube_le]
  have h3 : 99 * G ≤ b := by nlinarith [h_sizes.mul_cube_le]
  have hη_le_b : η ≤ b := by omega
  rcases Int.units_eq_one_or ε_g with rfl | rfl
  · -- Case `ε_g = 1`, `-ε_g = -1`, `s = (b + δ + W + 1) - (ℓ - 2)`.
    have hs : jointWeightShift b δ η W ℓ 1 = (b + δ + W + 1 : ℤ) - ((ℓ - 2 : ℕ) : ℤ) := by
      simp [jointWeightShift]
    refine ⟨?_, ?_⟩
    · intro u hu
      rw [hs]
      rcases Finset.mem_insert.mp hu with rfl | huU
      · omega
      · rcases hU u huU with ⟨hlo, hhi⟩ | ⟨hbad, _, _⟩ | ⟨_, hlo, hhi⟩
        · omega
        · simp at hbad
        · omega
    · intro u hu
      rw [hs]
      rcases Finset.mem_insert.mp hu with rfl | huImg
      · omega
      · rcases Finset.mem_image.mp huImg with ⟨v, hv, rfl⟩
        rcases hU' v hv with ⟨hlo, hhi⟩ | ⟨_, hlo, hhi⟩ | ⟨hbad, _, _⟩
        · omega
        · omega
        · simp at hbad
  · -- Case `ε_g = -1`, `-ε_g = 1`, `s = (η + 1) - (ℓ - 2)`.
    have hs : jointWeightShift b δ η W ℓ (-1) = (η + 1 : ℤ) - ((ℓ - 2 : ℕ) : ℤ) := by
      simp [jointWeightShift]
    refine ⟨?_, ?_⟩
    · intro u hu
      rw [hs]
      rcases Finset.mem_insert.mp hu with rfl | huU
      · omega
      · rcases hU u huU with ⟨hlo, hhi⟩ | ⟨_, hlo, hhi⟩ | ⟨hbad, _, _⟩
        · omega
        · omega
        · simp at hbad
    · intro u hu
      rw [hs]
      rcases Finset.mem_insert.mp hu with rfl | huImg
      · omega
      · rcases Finset.mem_image.mp huImg with ⟨v, hv, rfl⟩
        rcases hU' v hv with ⟨hlo, hhi⟩ | ⟨hbad, _, _⟩ | ⟨_, hlo, hhi⟩
        · omega
        · simp at hbad
        · omega

end CrystallineExtensionsAndWeights

/-! ============================================================================================
## Section 2: Lubin–Tate Crystalline Twist Character Selection & Twisted Weight Bounds
============================================================================================ -/

section LubinTateTwistBridge

open scoped Classical

variable {p : ℕ} [hp : ThePrime p] {Γ : Type} [Group Γ] [OverGp Γ p]

/-- Any 1-dimensional character `ψ : Γ →* Rˣ` satisfying `HasJumps (charRep ψ) γ {w}`
admits a nonzero Hodge–Tate period `y ∈ ℂ_[p]` witnessing weight `w` at `γ`. -/
lemma exists_htPeriod_of_hasJumps_singleton {R : Type} [CommRing R] [Algebra ℤ_[p] R]
    {ψ : Γ →* Rˣ} {γ : R →ₐ[ℤ_[p]] ℂ_[p]} {w : ℤ}
    (hJ : HasJumps (charRep ψ) γ {w}) :
    ∃ y : ℂ_[p], y ≠ 0 ∧
      ∀ᶠ g : Γ in nearOne Γ,
        γ (ψ g : R) * y = ((χ g ^ (-w) : ℤ_[p]ˣ) : ℤ_[p]) • (toGp g • y) := by
  have hj_ne : jump (charRep ψ) γ w ≠ 0 := by
    rw [hJ w]
    simp
  have hex : ∃ f ∈ hodgeTateMaps (charRep ψ) γ w, f ≠ 0 := by
    by_contra h
    push Not at h
    exact hj_ne ((jump_eq_zero_iff (ρ := charRep ψ) (γ := γ) (u := w)).mpr h)
  rcases hex with ⟨f, hf_mem, hf_ne⟩
  have hf1_ne : f 1 ≠ 0 := by
    intro h0
    apply hf_ne
    apply LinearMap.ext; intro r
    have hr := f.map_smul' r (1 : R)
    simp [smul_eq_mul, h0] at hr
    exact hr
  refine ⟨f 1, hf1_ne, ?_⟩
  filter_upwards [hf_mem 1] with g hg
  have hchar : charRep ψ g (1 : R) = (ψ g : R) • (1 : R) := by
    simp [charRep_apply]
  rw [hchar, map_smulₛₗ] at hg
  exact hg

/-- **Exact Jump Shift under `twistLattice`:**
If `charRep χ_tw` has Hodge–Tate jump `{w}` at `γ : O' →ₐ[ℤ_[p]] ℂ_[p]`, then twisting any
lattice `Y : GalLattice O' Γ` by `χ_tw` shifts its Hodge–Tate jumps at `γ` by `+w`:
`jump (twistLattice Y χ_tw).ρ γ (u + w) = jump Y.ρ γ u`. -/
lemma jump_twistLattice_of_hasJumps_singleton {O' : Type} [CommRing O'] [Algebra ℤ_[p] O']
    (Y : GalLattice O' Γ) {χ_tw : Γ →* O'ˣ} {γ : O' →ₐ[ℤ_[p]] ℂ_[p]} {w : ℤ}
    (hJ : HasJumps (charRep χ_tw) γ {w}) (u : ℤ) :
    jump (twistLattice Y χ_tw).ρ γ (u + w) = jump Y.ρ γ u := by
  obtain ⟨y, hy0, hper⟩ := exists_htPeriod_of_hasJumps_singleton hJ
  exact jump_twist_of_period (fun g => (χ_tw g : O')) hy0 hper (fun _ _ => rfl)

/-- Corollary: if every jump of `Y` at `γ` satisfies `u + w ∈ [-(p - 2), 0]` and `charRep χ_tw` has
jump `{w}` at `γ`, then every jump of `twistLattice Y χ_tw` at `γ` lies in `[-(p - 2), 0]`. -/
lemma twistLattice_jump_in_fl_range {O' : Type} [CommRing O'] [Algebra ℤ_[p] O']
    (Y : GalLattice O' Γ) {χ_tw : Γ →* O'ˣ} {γ : O' →ₐ[ℤ_[p]] ℂ_[p]} {w : ℤ}
    (hJ : HasJumps (charRep χ_tw) γ {w})
    (hY : ∀ u : ℤ, jump Y.ρ γ u ≠ 0 → -((p - 2 : ℕ) : ℤ) ≤ u + w ∧ u + w ≤ 0) :
    ∀ k : ℤ, jump (twistLattice Y χ_tw).ρ γ k ≠ 0 → -((p - 2 : ℕ) : ℤ) ≤ k ∧ k ≤ 0 := by
  intro k hk
  have hshift := jump_twistLattice_of_hasJumps_singleton Y hJ (k - w)
  rw [sub_add_cancel] at hshift
  rw [hshift] at hk
  have h := hY (k - w) hk
  rwa [sub_add_cancel] at h

/-- **Invariance of Labelled Hodge–Tate Jumps under `baseChangeLattice`:**
For any inclusion `O ≤ O'` of `CoeffRing p`, the jumps of `baseChangeLattice O' Y` at
`γ' : O' →ₐ[ℤ_[p]] ℂ_[p]` equal the jumps of `Y` at `γ'.comp (Subalgebra.inclusion hle)`. -/
lemma jump_baseChangeLattice {O O' : CoeffRing p} (hle : O ≤ O')
    (Y : GalLattice O Γ) (γ' : O' →ₐ[ℤ_[p]] ℂ_[p]) (u : ℤ) :
    letI : Algebra O O' := (Subalgebra.inclusion hle).toAlgebra
    letI : IsScalarTower ℤ_[p] O O' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    jump (baseChangeLattice (p := p) O' Y).ρ γ' u =
      jump Y.ρ (γ'.comp (Subalgebra.inclusion hle)) u := by
  let _ : Algebra O O' := (Subalgebra.inclusion hle).toAlgebra
  let _ : IsScalarTower ℤ_[p] O O' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let b : Module.Basis (Fin (Module.finrank O Y.Carrier)) O Y.Carrier := Module.finBasis O Y.Carrier
  let b' : Module.Basis (Fin (Module.finrank O Y.Carrier)) O' (baseChangeLattice (p := p) O' Y).Carrier :=
    b.baseChange O'
  let f : Y.Carrier →ₛₗ[RingHomClass.toRingHom (Subalgebra.inclusion hle)]
      (baseChangeLattice (p := p) O' Y).Carrier :=
    { toFun := fun v => (1 : (O' : Type)) ⊗ₜ[O] v
      map_add' := fun v₁ v₂ => tmul_add (1 : (O' : Type)) v₁ v₂
      map_smul' := fun r v => by
        change (1 : (O' : Type)) ⊗ₜ[O] (r • v) = (Subalgebra.inclusion hle r) • ((1 : (O' : Type)) ⊗ₜ[O] v)
        rw [TensorProduct.tmul_smul, ← algebraMap_smul O' r]
        rfl }
  have hb : ∀ i, f (b i) = b' i := fun i => (b.baseChange_apply O' i).symm
  have hf : ∀ᶠ g : Γ in nearOne Γ, ∀ v : Y.Carrier,
      f (Y.ρ g v) = (baseChangeLattice (p := p) O' Y).ρ g (f v) :=
    Filter.Eventually.of_forall fun _ _ => rfl
  exact jump_baseChange f b b' hb hf

/-- Pushforward of `HasJumps (charRep ψ) (γ'.comp φ) {w}` along an algebra map `φ : R →ₐ[ℤ_[p]] O'`
gives `HasJumps (charRep ((Units.map φ.toRingHom.toMonoidHom).comp ψ)) γ' {w}`. -/
lemma hasJumps_charRep_map {R O' : Type} [CommRing R] [Algebra ℤ_[p] R]
    [CommRing O'] [Algebra ℤ_[p] O'] [Algebra.IsAlgebraic ℤ_[p] O']
    (φ : R →ₐ[ℤ_[p]] O') (ψ : Γ →* Rˣ) (γ' : O' →ₐ[ℤ_[p]] ℂ_[p]) (w : ℤ)
    (hJ : HasJumps (charRep ψ) (γ'.comp φ) {w}) :
    HasJumps (charRep ((Units.map φ.toRingHom.toMonoidHom).comp ψ)) γ' {w} := by
  let bR : Module.Basis Unit R R := Module.Basis.singleton Unit R
  let bO' : Module.Basis Unit O' O' := Module.Basis.singleton Unit O'
  let f : R →ₛₗ[RingHomClass.toRingHom φ] O' :=
    { toFun := φ
      map_add' := map_add φ
      map_smul' := fun r x => by
        change φ (r * x) = φ r * φ x
        exact map_mul φ r x }
  have hb : ∀ i : Unit, f (bR i) = bO' i := fun _ => by
    simp [f, bR, bO']
  have hf : ∀ᶠ g : Γ in nearOne Γ, ∀ r : R,
      f (charRep ψ g r) = charRep ((Units.map φ.toRingHom.toMonoidHom).comp ψ) g (f r) :=
    Filter.Eventually.of_forall fun g r => by
      change φ ((ψ g : R) * r) = φ (ψ g : R) * φ r
      exact map_mul φ _ _
  intro u
  rw [jump_baseChange f bR bO' hb hf, hJ u]

/-- Helper: `O' = GalLattice.mk O' (Representation.trivial O' Γ O')` has jumps only at `0`. -/
lemma jump_trivial_lattice {O' : CoeffRing p}
    (γ : O' →ₐ[ℤ_[p]] ℂ_[p]) {u : ℤ} (hu : jump (Representation.trivial (O' : Type) Γ (O' : Type)) γ u ≠ 0) :
    u = 0 := by
  have h1 : HasJumps (Representation.trivial (O' : Type) Γ (O' : Type)) γ {0} := by
    have hact : ∀ (g : Γ) (x : (O' : Type)),
        Representation.trivial (O' : Type) Γ (O' : Type) g x = (χ g ^ (0 : ℤ)) • x := by
      intro g x; simp
    simpa using hasJumps_of_cyclotomicGp_zpow (p := p) (Γ := Γ)
      (ρ := Representation.trivial (O' : Type) Γ (O' : Type)) (γ := γ) 0 hact
  rw [h1 u, Multiset.count_ne_zero] at hu
  exact Multiset.mem_singleton.mp hu

/-- Helper: `O'(1) = GalLattice.mk O' (actionRep O' O' χ)` has jumps only at `-1`. -/
lemma jump_cyclotomic_lattice {O' : CoeffRing p}
    (γ : O' →ₐ[ℤ_[p]] ℂ_[p]) {u : ℤ} (hu : jump (actionRep (O' : Type) (O' : Type) (χ (Γ := Γ))) γ u ≠ 0) :
    u = -1 := by
  have h1 : HasJumps (actionRep (O' : Type) (O' : Type) (χ (Γ := Γ))) γ {-1} := by
    have hact : ∀ (g : Γ) (x : (O' : Type)),
        actionRep (O' : Type) (O' : Type) (χ (Γ := Γ)) g x = (χ g ^ (1 : ℤ)) • x := by
      intro g x; simp [actionRep]
    simpa using hasJumps_of_cyclotomicGp_zpow (p := p) (Γ := Γ)
      (ρ := actionRep (O' : Type) (O' : Type) (χ (Γ := Γ))) (γ := γ) 1 hact
  rw [h1 u, Multiset.count_ne_zero] at hu
  exact Multiset.mem_singleton.mp hu

/-- The lattice operation used by both twist constructions. -/
private abbrev TateDualStability (p : ℕ) [ThePrime p] (Γ : Type) [Group Γ] [OverGp Γ p] :=
  ∀ (C : CoeffRing p) (L : GalLattice C Γ), IsCrystalline L.ρ → IsCrystalline L.tateDual.ρ

private theorem tateDualStability_general : TateDualStability p Γ := by
  intro C L hL
  exact (hL.of_pairing (σ := L.tateDual.ρ) le_top 1 1 (by simp [Units.smul_def])).1

private theorem tateDualStability_unramified (hK : O5ChartFree.IsUnramifiedBaseCF (p := p) Γ) :
    TateDualStability p Γ :=
  fun _ L hL => O5ChartFree.tateDual_crystalline_unramified hK L hL

/-- **General `f ≥ 1` Lubin–Tate Crystalline Twist Character Bridge:**
Given `O ≤ O'` in `CoeffRing p`, an embedding `ιW : WittFq f →ₐ[ℤ_[p]] O'` with `Γ` fixing
`wittFqEmb f`, and a base sign function `ε_base : Fin f.val → ℤˣ` factoring `ε` through
`wittFqEmbAt f`, constructs a single crystalline character `χ_tw : Γ →* (O')ˣ` via
`LubinTateColemanPeriod.exists_prescribed_weight_crystalline_char_wittFq` such that for every
`Y ∈ InClass ⊤ ⊥ U`, `L ∈ InClass ⊤ ⊥ U'`, `y ∈ crysCocycles Y.ρ`, `x ∈ crysCocycles L.ρ`:
1. `χ_tw` is crystalline (`IsCrystalline (charRep χ_tw)`),
2. all six twisted base-changed lattices `O'(χ_tw)`, `O'(1)(χ_tw)`, `Y'(χ_tw)`, `L'^∨(1)(χ_tw)`,
   `V_y'(χ_tw)`, and `V_x'^∨(1)(χ_tw)` are crystalline, and
3. all labelled Hodge–Tate jumps of all six lattices at every embedding `γ' : O' →ₐ[ℤ_[p]] ℂ_[p]`
   lie inside `[-(p - 2), 0]`. -/
private theorem exists_crystalline_twistChar_wittFq_bridge_of_tateDual (hDual : TateDualStability p Γ)
    {O O' : CoeffRing p} (hle : O ≤ O')
    (f : ℕ+) (hfix_witt : ∀ (g : Γ) (r : WittFq f), toGp g • wittFqEmb f r = wittFqEmb f r)
    (ιW : WittFq f →ₐ[ℤ_[p]] O')
    {Q m h G b δ η W : ℕ}
    (h_sizes : ShadowCrystallineSizes Q m h G b δ η W)
    (h_loss : 2 * b < p)
    {th : (O →ₐ[ℤ_[p]] ℂ_[p]) → Prop} {ε : (O →ₐ[ℤ_[p]] ℂ_[p]) → ℤˣ}
    {U U' : (O →ₐ[ℤ_[p]] ℂ_[p]) → Finset ℤ}
    (hU : ∀ g : O →ₐ[ℤ_[p]] ℂ_[p], ShadowFitsWindows η (-ε g) ((if th g then b else G) + δ) W (U g))
    (hU' : ∀ g : O →ₐ[ℤ_[p]] ℂ_[p], ShadowFitsWindows η (ε g) ((if th g then b else G) + δ) W (U' g))
    (ε_base : Fin f.val → ℤˣ)
    (hε_factor : ∀ γ' : O' →ₐ[ℤ_[p]] ℂ_[p],
      ∃ j : Fin f.val, γ'.comp ιW = wittFqEmbAt f j ∧
        ε (γ'.comp (Subalgebra.inclusion hle)) = ε_base j) :
    letI : Algebra O O' := (Subalgebra.inclusion hle).toAlgebra
    letI : IsScalarTower ℤ_[p] O O' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ∃ χ_tw : Γ →* (O' : Type)ˣ,
      IsCrystalline (charRep χ_tw) ∧
      (∀ γ' : O' →ₐ[ℤ_[p]] ℂ_[p],
        HasJumps (charRep χ_tw) γ' {jointWeightShift b δ η W p (ε (γ'.comp (Subalgebra.inclusion hle)))}) ∧
      (∀ (Y L : GalLattice O Γ) (hY : InClass ⊤ ⊥ U Y) (hL : InClass ⊤ ⊥ U' L)
        (y : Γ → Y.Carrier) (hy : y ∈ crysCocycles Y.ρ)
        (x : Γ → L.Carrier) (hx : x ∈ crysCocycles L.ρ),
        let Y' := baseChangeLattice (p := p) O' Y
        let L' := baseChangeLattice (p := p) O' L
        let y' := baseChangeCocycle (p := p) O' y
        let x' := baseChangeCocycle (p := p) O' x
        let hy' := baseChangeCocycle_mem_crysCocycles (O' := O') hy
        let hx' := baseChangeCocycle_mem_crysCocycles (O' := O') hx
        (IsCrystalline (twistLattice Y' χ_tw).ρ ∧
         IsCrystalline (twistLattice (extLatticeY Y' y' hy') χ_tw).ρ ∧
         IsCrystalline (twistLattice L'.tateDual χ_tw).ρ ∧
         IsCrystalline (twistLattice (extLatticeXDual L' x' hx') χ_tw).ρ) ∧
        (∀ γ' : O' →ₐ[ℤ_[p]] ℂ_[p], ∀ k : ℤ,
          (jump (charRep χ_tw) γ' k ≠ 0 → -((p - 2 : ℕ) : ℤ) ≤ k ∧ k ≤ 0) ∧
          (jump (twistLattice (GalLattice.mk (O' : Type) (actionRep O' O' χ)) χ_tw).ρ γ' k ≠ 0 →
            -((p - 2 : ℕ) : ℤ) ≤ k ∧ k ≤ 0) ∧
          (jump (twistLattice Y' χ_tw).ρ γ' k ≠ 0 → -((p - 2 : ℕ) : ℤ) ≤ k ∧ k ≤ 0) ∧
          (jump (twistLattice (extLatticeY Y' y' hy') χ_tw).ρ γ' k ≠ 0 →
            -((p - 2 : ℕ) : ℤ) ≤ k ∧ k ≤ 0) ∧
          (jump (twistLattice L'.tateDual χ_tw).ρ γ' k ≠ 0 → -((p - 2 : ℕ) : ℤ) ≤ k ∧ k ≤ 0) ∧
          (jump (twistLattice (extLatticeXDual L' x' hx') χ_tw).ρ γ' k ≠ 0 →
            -((p - 2 : ℕ) : ℤ) ≤ k ∧ k ≤ 0))) := by
  let _ : Algebra O O' := (Subalgebra.inclusion hle).toAlgebra
  let _ : IsScalarTower ℤ_[p] O O' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let a : Fin f.val → ℤ := fun j => jointWeightShift b δ η W p (ε_base j)
  obtain ⟨χ_witt, _, hcris_tw, hjumps_witt⟩ :=
    exists_lubinTate_twist_char_into_coeffRing (p := p) (O' := O') f hfix_witt ιW a
  let χ_tw : Γ →* (O' : Type)ˣ := (Units.map ιW.toRingHom.toMonoidHom).comp χ_witt
  have hjumps_tw : ∀ γ' : O' →ₐ[ℤ_[p]] ℂ_[p],
      HasJumps (charRep χ_tw) γ' {jointWeightShift b δ η W p (ε (γ'.comp (Subalgebra.inclusion hle)))} := by
    intro γ'
    obtain ⟨j, hj_comp, hj_eps⟩ := hε_factor γ'
    have hJ : HasJumps (charRep χ_witt) (γ'.comp ιW) {a j} := by
      rw [hj_comp]; exact hjumps_witt j
    have hpush := hasJumps_charRep_map ιW χ_witt γ' (a j) hJ
    simpa [a, hj_eps, χ_tw] using hpush
  have hG_le_b : G ≤ b := by
    have h1 : 99 * G ≤ b :=
      le_trans (Nat.mul_le_mul_left 99 (Nat.le_add_left G (G * h ^ 3))) h_sizes.mul_cube_le
    omega
  refine ⟨χ_tw, hcris_tw, hjumps_tw, ?_⟩
  intro Y L hY hL y hy x hx
  let Y' := baseChangeLattice (p := p) O' Y
  let L' := baseChangeLattice (p := p) O' L
  let y' := baseChangeCocycle (p := p) O' y
  let x' := baseChangeCocycle (p := p) O' x
  let hy' := baseChangeCocycle_mem_crysCocycles (O' := O') hy
  let hx' := baseChangeCocycle_mem_crysCocycles (O' := O') hx
  have hY'_cris : IsCrystalline Y'.ρ := baseChangeLattice_isCrystalline (inClass_isCrystalline_of_top hY)
  have hL'_cris : IsCrystalline L'.ρ := baseChangeLattice_isCrystalline (inClass_isCrystalline_of_top hL)
  have hL'dual_cris : IsCrystalline L'.tateDual.ρ :=
    hDual _ L' hL'_cris
  refine ⟨⟨twistLattice_isCrystalline hY'_cris hcris_tw,
    twistLattice_isCrystalline (extLatticeOfCocycle_isCrystalline hY'_cris hy') hcris_tw,
    twistLattice_isCrystalline hL'dual_cris hcris_tw,
    twistLattice_isCrystalline (hDual _ (extLatticeOfCocycle L' x' hx')
      (extLatticeOfCocycle_isCrystalline hL'_cris hx')) hcris_tw⟩, ?_⟩
  intro γ' k
  let g : O →ₐ[ℤ_[p]] ℂ_[p] := γ'.comp (Subalgebra.inclusion hle)
  have ha_le : (if th g then b else G) + δ ≤ b + δ := by
    by_cases ht : th g <;> simp [ht, hG_le_b]
  obtain ⟨hwinY, hwinX⟩ := joint_weights_in_fl_range_of_shadow h_sizes h_loss ha_le (hU g) (hU' g)
  have hJ := hjumps_tw γ'
  have hY'_jumps : ∀ u : ℤ, jump Y'.ρ γ' u ≠ 0 → u ∈ U g := fun u hu => by
    rw [jump_baseChangeLattice hle Y γ' u] at hu
    exact hY.mem_of_jump_ne_zero hu
  have hL'_jumps : ∀ u : ℤ, jump L'.ρ γ' u ≠ 0 → u ∈ U' g := fun u hu => by
    rw [jump_baseChangeLattice hle L γ' u] at hu
    exact hL.mem_of_jump_ne_zero hu
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `O'(χ_tw)`
    intro hk
    rw [hJ k, Multiset.count_ne_zero] at hk
    have hk_eq := Multiset.mem_singleton.mp hk
    rw [hk_eq]
    simpa using hwinY 0 (Finset.mem_insert_self 0 (U g))
  · -- `O'(1)(χ_tw)`
    exact twistLattice_jump_in_fl_range (GalLattice.mk (O' : Type) (actionRep O' O' χ)) hJ
      (fun u hu => by
        rw [jump_cyclotomic_lattice (O' := O') γ' hu]
        exact hwinX (-1) (Finset.mem_insert_self (-1 : ℤ) _)) k
  · -- `Y'(χ_tw)`
    exact twistLattice_jump_in_fl_range Y' hJ
      (fun u hu => hwinY u (Finset.mem_insert_of_mem (hY'_jumps u hu))) k
  · -- `V_y'(χ_tw)`
    exact twistLattice_jump_in_fl_range (extLatticeY Y' y' hy') hJ
      (fun u hu => hwinY u (extLatticeY_jump_mem Y' hy' γ' (U g) hY'_jumps u hu)) k
  · -- `L'^∨(1)(χ_tw)`
    exact twistLattice_jump_in_fl_range L'.tateDual hJ
      (fun u hu => by
        rw [jump_tateDual (hL'_cris.mono le_top) γ' u] at hu
        have hmem := hL'_jumps (-u - 1) hu
        refine hwinX u (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨-u - 1, hmem, by omega⟩))) k
  · -- `V_x'^∨(1)(χ_tw)`
    exact twistLattice_jump_in_fl_range (extLatticeXDual L' x' hx') hJ
      (fun u hu => hwinX u (extLatticeXDual_jump_mem hL'_cris hx' γ' (U' g) hL'_jumps u hu)) k

/-- The crystalline twist bridge for an arbitrary open-image group. -/
theorem exists_crystalline_twistChar_wittFq_bridge : type_of% (@exists_crystalline_twistChar_wittFq_bridge_of_tateDual p _ Γ _ _
    (tateDualStability_general (p := p) (Γ := Γ))) :=
  @exists_crystalline_twistChar_wittFq_bridge_of_tateDual p _ Γ _ _
    (tateDualStability_general (p := p) (Γ := Γ))

/-- **Constant-`ε` (`f = 1` / `O' = O`) Crystalline Twist Character Bridge:**
When `ε` is constant (`∀ g, ε g = ε₀`), no coefficient extension is needed:
`exists_prescribed_weight_crystalline_char_Zp` yields `χ_tw : Γ →* Oˣ` with `O' = O`. -/
private theorem exists_crystalline_twistChar_constEps_bridge_of_tateDual (hDual : TateDualStability p Γ)
    {O : CoeffRing p}
    {Q m h G b δ η W : ℕ}
    (h_sizes : ShadowCrystallineSizes Q m h G b δ η W)
    (h_loss : 2 * b < p)
    {th : (O →ₐ[ℤ_[p]] ℂ_[p]) → Prop} {ε : (O →ₐ[ℤ_[p]] ℂ_[p]) → ℤˣ}
    {U U' : (O →ₐ[ℤ_[p]] ℂ_[p]) → Finset ℤ}
    (hU : ∀ g : O →ₐ[ℤ_[p]] ℂ_[p], ShadowFitsWindows η (-ε g) ((if th g then b else G) + δ) W (U g))
    (hU' : ∀ g : O →ₐ[ℤ_[p]] ℂ_[p], ShadowFitsWindows η (ε g) ((if th g then b else G) + δ) W (U' g))
    (ε₀ : ℤˣ) (hε_const : ∀ g : O →ₐ[ℤ_[p]] ℂ_[p], ε g = ε₀) :
    ∃ χ_tw : Γ →* (O : Type)ˣ,
      IsCrystalline (charRep χ_tw) ∧
      (∀ γ : O →ₐ[ℤ_[p]] ℂ_[p],
        HasJumps (charRep χ_tw) γ {jointWeightShift b δ η W p ε₀}) ∧
      (∀ (Y L : GalLattice O Γ) (hY : InClass ⊤ ⊥ U Y) (hL : InClass ⊤ ⊥ U' L)
        (y : Γ → Y.Carrier) (hy : y ∈ crysCocycles Y.ρ)
        (x : Γ → L.Carrier) (hx : x ∈ crysCocycles L.ρ),
        (IsCrystalline (twistLattice Y χ_tw).ρ ∧
         IsCrystalline (twistLattice (extLatticeY Y y hy) χ_tw).ρ ∧
         IsCrystalline (twistLattice L.tateDual χ_tw).ρ ∧
         IsCrystalline (twistLattice (extLatticeXDual L x hx) χ_tw).ρ) ∧
        (∀ γ : O →ₐ[ℤ_[p]] ℂ_[p], ∀ k : ℤ,
          (jump (charRep χ_tw) γ k ≠ 0 → -((p - 2 : ℕ) : ℤ) ≤ k ∧ k ≤ 0) ∧
          (jump (twistLattice (GalLattice.mk (O : Type) (actionRep O O χ)) χ_tw).ρ γ k ≠ 0 →
            -((p - 2 : ℕ) : ℤ) ≤ k ∧ k ≤ 0) ∧
          (jump (twistLattice Y χ_tw).ρ γ k ≠ 0 → -((p - 2 : ℕ) : ℤ) ≤ k ∧ k ≤ 0) ∧
          (jump (twistLattice (extLatticeY Y y hy) χ_tw).ρ γ k ≠ 0 →
            -((p - 2 : ℕ) : ℤ) ≤ k ∧ k ≤ 0) ∧
          (jump (twistLattice L.tateDual χ_tw).ρ γ k ≠ 0 → -((p - 2 : ℕ) : ℤ) ≤ k ∧ k ≤ 0) ∧
          (jump (twistLattice (extLatticeXDual L x hx) χ_tw).ρ γ k ≠ 0 →
            -((p - 2 : ℕ) : ℤ) ≤ k ∧ k ≤ 0))) := by
  let w₀ : ℤ := jointWeightShift b δ η W p ε₀
  obtain ⟨χ_zp, hcris_zp, hjumps_zp⟩ :=
    exists_prescribed_weight_crystalline_char_Zp (p := p) (Γ := Γ) w₀
  let ιZp : ℤ_[p] →ₐ[ℤ_[p]] O := Algebra.ofId ℤ_[p] O
  let χ_tw : Γ →* (O : Type)ˣ := (Units.map ιZp.toRingHom.toMonoidHom).comp χ_zp
  have hcris_tw : IsCrystalline (charRep χ_tw) := by
    refine isAdmissible_of_one_tmul_mem_span fun o => ?_
    let f : ℤ_[p] →ₗ[ℤ_[p]] (O : Type) :=
      { toFun := fun c => c • o
        map_add' := fun c₁ c₂ => add_smul c₁ c₂ o
        map_smul' := fun r c => by change (r * c) • o = r • (c • o); rw [mul_smul] }
    have hf_eq : ∀ (g : Γ) (c : ℤ_[p]), f (charRep χ_zp g c) = charRep χ_tw g (f c) := fun g c => by
      change ((χ_zp g : ℤ_[p]) * c) • o = (algebraMap ℤ_[p] (O : Type) (χ_zp g : ℤ_[p])) * (c • o)
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc]
    have hmem := hcris_zp.periodTensorMap_mem_span_fixedPeriods (Filter.Eventually.of_forall hf_eq)
      ((1 : Bmax (p := p)) ⊗ₜ[ℤ_[p]] (1 : ℤ_[p]))
    simpa [periodTensorMap, f] using hmem
  have hjumps_tw : ∀ γ : O →ₐ[ℤ_[p]] ℂ_[p], HasJumps (charRep χ_tw) γ {w₀} := by
    intro γ
    have hcomp : γ.comp ιZp = Algebra.ofId ℤ_[p] ℂ_[p] := Subsingleton.elim _ _
    exact hasJumps_charRep_map ιZp χ_zp γ w₀ (by rw [hcomp]; exact hjumps_zp)
  have hG_le_b : G ≤ b := by
    have h1 : 99 * G ≤ b :=
      le_trans (Nat.mul_le_mul_left 99 (Nat.le_add_left G (G * h ^ 3))) h_sizes.mul_cube_le
    omega
  refine ⟨χ_tw, hcris_tw, hjumps_tw, ?_⟩
  intro Y L hY hL y hy x hx
  have hY_cris : IsCrystalline Y.ρ := inClass_isCrystalline_of_top hY
  have hL_cris : IsCrystalline L.ρ := inClass_isCrystalline_of_top hL
  have hLdual_cris : IsCrystalline L.tateDual.ρ :=
    hDual _ L hL_cris
  refine ⟨⟨twistLattice_isCrystalline hY_cris hcris_tw,
    twistLattice_isCrystalline (extLatticeOfCocycle_isCrystalline hY_cris hy) hcris_tw,
    twistLattice_isCrystalline hLdual_cris hcris_tw,
    twistLattice_isCrystalline (hDual _ (extLatticeOfCocycle L x hx)
      (extLatticeOfCocycle_isCrystalline hL_cris hx)) hcris_tw⟩, ?_⟩
  intro γ k
  have ha_le : (if th γ then b else G) + δ ≤ b + δ := by
    by_cases ht : th γ <;> simp [ht, hG_le_b]
  have hU_γ := hU γ; rw [hε_const γ] at hU_γ
  have hU'_γ := hU' γ; rw [hε_const γ] at hU'_γ
  obtain ⟨hwinY, hwinX⟩ := joint_weights_in_fl_range_of_shadow h_sizes h_loss ha_le hU_γ hU'_γ
  have hJ := hjumps_tw γ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hk
    rw [hJ k, Multiset.count_ne_zero] at hk
    rw [Multiset.mem_singleton.mp hk]
    simpa [w₀] using hwinY 0 (Finset.mem_insert_self 0 (U γ))
  · exact twistLattice_jump_in_fl_range (GalLattice.mk (O : Type) (actionRep O O χ)) hJ
      (fun u hu => by
        rw [jump_cyclotomic_lattice (O' := O) γ hu]
        exact hwinX (-1) (Finset.mem_insert_self (-1 : ℤ) _)) k
  · exact twistLattice_jump_in_fl_range Y hJ
      (fun u hu => hwinY u (Finset.mem_insert_of_mem (hY.mem_of_jump_ne_zero hu))) k
  · exact twistLattice_jump_in_fl_range (extLatticeY Y y hy) hJ
      (fun u hu => hwinY u (extLatticeY_jump_mem Y hy γ (U γ) (fun v hv => hY.mem_of_jump_ne_zero hv) u hu)) k
  · exact twistLattice_jump_in_fl_range L.tateDual hJ
      (fun u hu => by
        rw [jump_tateDual (hL_cris.mono le_top) γ u] at hu
        exact hwinX u (Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨-u - 1, hL.mem_of_jump_ne_zero hu, by omega⟩))) k
  · exact twistLattice_jump_in_fl_range (extLatticeXDual L x hx) hJ
      (fun u hu => hwinX u (extLatticeXDual_jump_mem hL_cris hx γ (U' γ)
        (fun v hv => hL.mem_of_jump_ne_zero hv) u hu)) k

/-- The crystalline twist bridge for an arbitrary open-image group. -/
theorem exists_crystalline_twistChar_constEps_bridge : type_of% (@exists_crystalline_twistChar_constEps_bridge_of_tateDual p _ Γ _ _
    (tateDualStability_general (p := p) (Γ := Γ))) :=
  @exists_crystalline_twistChar_constEps_bridge_of_tateDual p _ Γ _ _
    (tateDualStability_general (p := p) (Γ := Γ))

end LubinTateTwistBridge

/-! ============================================================================================
## Section 3: `O'`-Saturation & `Gr`-Projectivity over `UnramCoeffRing`
============================================================================================ -/

section AutomaticSaturationAndProjectivity

variable {p : ℕ} [hp : ThePrime p]

/-- **DVR `p`-Saturation Implies Full `O'`-Saturation:**
For any `O' : CoeffRing p`, every nonzero `r : O'` divides a power of `p` in `O'`. Consequently,
any `p`-saturated `FilteredModule` over `O'` is fully `O'`-saturated
(`IsSaturated`). -/
theorem coeffRing_exists_dvd_p_pow (O' : CoeffRing p) {r : (O' : Type)} (hr : r ≠ 0) :
    ∃ k : ℕ, r ∣ (p : (O' : Type)) ^ k := by
  have hr_ne : (r.val : PadicAlgCl p) ≠ 0 := fun h0 => hr (Subtype.ext h0)
  have hp_lt : ‖(p : PadicAlgCl p)‖ < 1 := by
    have hq : ‖(p : ℚ_[p])‖ < 1 := by
      have : Fact p.Prime := ⟨hp.out⟩
      rw [Padic.norm_p]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
    have hiso := norm_algebraMap' (PadicAlgCl p) (p : ℚ_[p])
    rw [map_natCast] at hiso
    exact hiso.trans_lt hq
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr hr_ne) hp_lt
  refine ⟨k, (O'.dvd_iff_norm_le r ((p : (O' : Type)) ^ k)).mpr ?_⟩
  change ‖(p : PadicAlgCl p) ^ k‖ ≤ ‖r.val‖
  rw [norm_pow]
  exact hk.le

/-- Over any `O' : CoeffRing p`, `p`-saturation of a `FilteredModule` implies full `O'`-saturation. -/
theorem coeffRing_isSaturated_of_p_saturated (O' : CoeffRing p) {N : ℕ}
    (M : FilteredModule (O' : Type) N)
    (hsat_p : ∀ (i : ℕ) (x : M.Carrier), (p : (O' : Type)) • x ∈ M.fil i → x ∈ M.fil i) :
    M.IsSaturated := by
  have hsat_pow : ∀ (k i : ℕ) (x : M.Carrier),
      ((p : (O' : Type)) ^ k) • x ∈ M.fil i → x ∈ M.fil i := by
    intro k
    induction k with
    | zero => intro i x hx; simpa using hx
    | succ k ih =>
      intro i x hx
      rw [pow_succ', mul_smul] at hx
      exact ih i x (hsat_p i _ hx)
  intro i r x hr hrx
  obtain ⟨k, s, hs⟩ := coeffRing_exists_dvd_p_pow O' hr
  apply hsat_pow k i x
  rw [hs, mul_comm, mul_smul]
  exact Submodule.smul_mem _ s hrx

/-- **`Gr`-Projectivity over `UnramCoeffRing p k m (O'/p^m)` from `p`-Saturated Splittings:**
Combines `coeffRing_isSaturated_of_p_saturated` with
`O6GeneralCoeffCupVanishing.FLModule.gr_projective_of_unram_saturated_splitting`:
whenever `UnramCoeffRing p k m (O'/p^m) ≃+* (ι_emb → O'/p^m)` and `M.gr i` splits compatibly into
the mod-`p^m` graded pieces of finite `p`-saturated `O'`-FL modules `M_sat j`, then
`Module.Projective (UnramCoeffRing p k m (O'/p^m)) (M.gr i)` holds. -/
theorem FLModule.gr_projective_unram_of_p_saturated_splitting
    {k : Type*} [CommRing k] [CharP k p]
    (O' : CoeffRing p) (m : ℕ)
    [Algebra (ZMod (p ^ m)) ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m})]
    {ι_emb : Type*} [Fintype ι_emb] [DecidableEq ι_emb]
    (eR : @UnramCoeffRing p ⟨hp.out⟩ k _ m ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m}) _ _ ≃+*
      (ι_emb → ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m})))
    (M : FLModule (@UnramCoeffRing p ⟨hp.out⟩ k _ m ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m}) _ _)
      (@UnramCoeffRing.frob p ⟨hp.out⟩ k _ _ m ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m}) _ _) p)
    (i : ℕ)
    (M_sat : ι_emb → FLModule (O' : Type) (RingHom.id (O' : Type)) p)
    [∀ j, Module.Finite (O' : Type) (M_sat j).Carrier]
    (hsat_p : ∀ (j : ι_emb) (r : ℕ) (x : (M_sat j).Carrier),
      (p : (O' : Type)) • x ∈ (M_sat j).fil r → x ∈ (M_sat j).fil r)
    (eGr : M.gr i ≃+ ((j : ι_emb) → ((M_sat j).modPow (hsat_p j) m).gr i))
    (heGr : ∀ (r : @UnramCoeffRing p ⟨hp.out⟩ k _ m ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m}) _ _)
      (x : M.gr i) (j : ι_emb), eGr (r • x) j = eR r j • eGr x j) :
    Module.Projective (@UnramCoeffRing p ⟨hp.out⟩ k _ m ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m}) _ _)
      (M.gr i) := by
  have hp_ne : (p : (O' : Type)) ≠ 0 := by
    intro h0
    have hval : (p : PadicAlgCl p) = 0 := congrArg Subtype.val h0
    exact Nat.cast_ne_zero.mpr hp.out.ne_zero hval
  have hsat : ∀ j : ι_emb, (M_sat j).toFilteredModule.IsSaturated :=
    fun j => coeffRing_isSaturated_of_p_saturated O' (M_sat j).toFilteredModule (hsat_p j)
  exact FLModule.gr_projective_of_unram_saturated_splitting hp_ne m eR M i M_sat hsat eGr heGr

end AutomaticSaturationAndProjectivity

/-! ============================================================================================
## Section 4: `UnramFLIntegralComparisonData`, `O'/p^m`-Lifting, and
   Construction of `RealizedTwistedExtensionY` & `RealizedTwistedExtensionXDual`
============================================================================================ -/

section UnramFLComparisonBridge

variable {p : ℕ} [hp : ThePrime p]

attribute [local instance] coeffQuotAlgebraZMod

/-- If all labelled Hodge–Tate jumps of `T : GalLattice O' Γ` at every `γ' : O' →ₐ[ℤ_[p]] ℂ_[p]`
lie in `[-(p - 2), 0]`, then all `ℤ_[p]`-Hodge–Tate jumps of `overZp T.ρ` also lie in `[-(p - 2), 0]`
(via `IsPotentiallyCrystalline.sum_jump_eq_jump_overZp`). -/
lemma overZp_jump_in_fl_range {Γ : Type} [Group Γ] [OverGp Γ p] {O' : CoeffRing p}
    {T : GalLattice O' Γ} (hT : IsCrystalline T.ρ)
    (hwt : ∀ (γ' : O' →ₐ[ℤ_[p]] ℂ_[p]) (u : ℤ), jump T.ρ γ' u ≠ 0 → -((p - 2 : ℕ) : ℤ) ≤ u ∧ u ≤ 0) :
    ∀ u : ℤ, jump (overZp T.ρ) (Algebra.ofId ℤ_[p] ℂ_[p]) u ≠ 0 →
      -((p - 2 : ℕ) : ℤ) ≤ u ∧ u ≤ 0 := by
  intro u hu
  have hsum := (IsPotentiallyCrystalline.sum_jump_eq_jump_overZp (hT.mono le_top)).1 u
  rw [← hsum] at hu
  obtain ⟨γ', _, hγ'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
  exact hwt γ' u hγ'

/-- Canonical additive equivalence between `T / p^m • T` (as an `O'`-module quotient) and
`T / p^m • T` (as a `ℤ_[p]`-module quotient) for any `T : GalLattice O' Γ`. -/
def quotModPowCoeffEquivZp {Γ : Type} [Group Γ] {O' : CoeffRing p} (T : GalLattice O' Γ) (m : ℕ) :
    (T.Carrier ⧸ (Ideal.span {(p : (O' : Type)) ^ m} • (⊤ : Submodule O' T.Carrier))) ≃+
    (T.Carrier ⧸ (Ideal.span {(p : ℤ_[p]) ^ m} • (⊤ : Submodule ℤ_[p] T.Carrier))) := by
  have hset : ((Ideal.span {(p : (O' : Type)) ^ m} • (⊤ : Submodule O' T.Carrier) : Submodule O' T.Carrier) : Set T.Carrier) =
      ((Ideal.span {(p : ℤ_[p]) ^ m} • (⊤ : Submodule ℤ_[p] T.Carrier) : Submodule ℤ_[p] T.Carrier) : Set T.Carrier) := by
    ext x
    constructor
    · intro hx
      refine Submodule.smul_induction_on hx ?_ ?_
      · intro r hr t _
        rcases Ideal.mem_span_singleton.mp hr with ⟨a, rfl⟩
        have hsm : ((p : (O' : Type)) ^ m * a) • t = ((p : ℤ_[p]) ^ m) • (a • t) := by
          rw [mul_smul, ← map_natCast (algebraMap ℤ_[p] (O' : Type)), ← map_pow, algebraMap_smul]
        rw [hsm]
        exact Submodule.smul_mem_smul (Ideal.subset_span rfl) trivial
      · intro x₁ x₂ h₁ h₂
        exact Submodule.add_mem _ h₁ h₂
    · intro hx
      refine Submodule.smul_induction_on hx ?_ ?_
      · intro c hc t _
        rcases Ideal.mem_span_singleton.mp hc with ⟨a, rfl⟩
        have hsm : ((p : ℤ_[p]) ^ m * a) • t = ((p : (O' : Type)) ^ m) • (a • t) := by
          rw [mul_smul, ← map_natCast (algebraMap ℤ_[p] (O' : Type)), ← map_pow, algebraMap_smul]
        rw [hsm]
        exact Submodule.smul_mem_smul (Ideal.subset_span rfl) trivial
      · intro x₁ x₂ h₁ h₂
        exact Submodule.add_mem _ h₁ h₂
  have hsub : (Ideal.span {(p : (O' : Type)) ^ m} • (⊤ : Submodule O' T.Carrier)).toAddSubgroup =
      (Ideal.span {(p : ℤ_[p]) ^ m} • (⊤ : Submodule ℤ_[p] T.Carrier)).toAddSubgroup :=
    AddSubgroup.ext fun x => Set.ext_iff.mp hset x
  exact QuotientAddGroup.quotientAddEquivOfEq hsub

@[simp]
lemma quotModPowCoeffEquivZp_mk {Γ : Type} [Group Γ] {O' : CoeffRing p}
    (T : GalLattice O' Γ) (m : ℕ) (t : T.Carrier) :
    quotModPowCoeffEquivZp T m
        (Submodule.mkQ (Ideal.span {(p : (O' : Type)) ^ m} • (⊤ : Submodule O' T.Carrier)) t) =
      Submodule.mkQ (Ideal.span {(p : ℤ_[p]) ^ m} • (⊤ : Submodule ℤ_[p] T.Carrier)) t :=
  rfl

/-- Bundled result of lifting the `O'/p^m`-action onto a `WittMod p k m`-FL realization of a
crystalline `GalLattice O' Γ` via fullness + faithfulness, parameterized by an abstract
ring `O'` and abstract period target `P` (to avoid unfolding `CoeffRing`/`AcrisModUnramTarget`
during `isDefEq`). -/
structure LiftedUnramFLModule
    {Γ : Type} [Group Γ]
    {k : Type} [CommRing k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    {m : ℕ}
    (P : FLPeriodTarget (@WittMod p ⟨hp.out⟩ k _ m) (@WittMod.frob p ⟨hp.out⟩ k _ _ m) p Γ)
    {O' : Type} [CommRing O'] [Algebra ℤ_[p] O']
    [Algebra (ZMod (p ^ m)) (O' ⧸ Ideal.span {(p : O') ^ m})]
    (T : GalLattice O' Γ)
    (M_witt : FLModule.{0, 0} (@WittMod p ⟨hp.out⟩ k _ m) (@WittMod.frob p ⟨hp.out⟩ k _ _ m) p) where
  M_unram : FLModule.{0, 0}
    (@UnramCoeffRing p ⟨hp.out⟩ k _ m (O' ⧸ Ideal.span {(p : O') ^ m}) _ _)
    (@UnramCoeffRing.frob p ⟨hp.out⟩ k _ _ m (O' ⧸ Ideal.span {(p : O') ^ m}) _ _) p
  isoWitt : FLModule.Iso
    (@FLModule.toWittFL p ⟨hp.out⟩ k _ _ m (O' ⧸ Ideal.span {(p : O') ^ m}) _ _ hperf M_unram)
    M_witt
  evalO : letI : Module (O' ⧸ Ideal.span {(p : O') ^ m})
            (TcrisHom (@FLModule.toWittFL p ⟨hp.out⟩ k _ _ m (O' ⧸ Ideal.span {(p : O') ^ m}) _ _ hperf M_unram) P) :=
            @TcrisHom.moduleCoeffWitt p ⟨hp.out⟩ k _ _ m (O' ⧸ Ideal.span {(p : O') ^ m}) _ _ Γ _ hperf M_unram P
          (T.Carrier ⧸ (Ideal.span {(p : O') ^ m} • (⊤ : Submodule O' T.Carrier)))
            ≃ₗ[O' ⧸ Ideal.span {(p : O') ^ m}]
          TcrisHom (@FLModule.toWittFL p ⟨hp.out⟩ k _ _ m (O' ⧸ Ideal.span {(p : O') ^ m}) _ _ hperf M_unram) P
  evalO_equivariant : ∀ (g : Γ) (t : T.Carrier),
    TcrisHom.galAction _ P g (evalO (Submodule.mkQ _ t)) =
      evalO (Submodule.mkQ _ (T.ρ g t))

/-- Finite-level comparison properties used in the crystalline cocycle construction.
The action on a coefficient lift is identified on its realization by the linear equivalence
and the equivariance in `LiftedUnramFLModule`. -/
structure UnramFLIntegralComparisonData
    (p : ℕ) [hp : ThePrime p] (hp5 : 5 ≤ p)
    (Γ : Type) [Group Γ] [OverGp Γ p]
    (k : Type) [Field k] [Fintype k] [CharP k p]
    (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p))
    (hfix : ∀ (g : Γ) (a : k), toGp g • ι a = ι a)
    (hψ_K0 : ∀ g : Gp p, (∀ a : k, g • ι a = ι a) → g ∈ Set.range (toGp : Γ → Gp p)) where
  /-- Prescribed-lattice `WittMod p k m`-FL module realizing a crystalline finite free
  `ℤ_[p]`-lattice `(T, ρ)` with Hodge–Tate weights in `[-(p - 2), 0]`. -/
  M : ∀ (T : Type) [AddCommGroup T] [Module ℤ_[p] T] [Module.Finite ℤ_[p] T] [Module.Free ℤ_[p] T]
    (ρ : Representation ℤ_[p] Γ T),
    IsCrystalline ρ →
    (∀ u : ℤ, jump ρ (Algebra.ofId ℤ_[p] ℂ_[p]) u ≠ 0 → -((p - 2 : ℕ) : ℤ) ≤ u ∧ u ≤ 0) →
    (m : ℕ) →
    FLModule.{0, 0} (@WittMod p ⟨hp.out⟩ k _ m) (@WittMod.frob p ⟨hp.out⟩ k _ _ m) p
  /-- Finiteness of `M T ρ hcris hwt m` over `WittMod p k m`. -/
  hfin : ∀ (T : Type) [AddCommGroup T] [Module ℤ_[p] T] [Module.Finite ℤ_[p] T] [Module.Free ℤ_[p] T]
    (ρ : Representation ℤ_[p] Γ T) (hcris : IsCrystalline ρ)
    (hwt : ∀ u : ℤ, jump ρ (Algebra.ofId ℤ_[p] ℂ_[p]) u ≠ 0 → -((p - 2 : ℕ) : ℤ) ≤ u ∧ u ≤ 0)
    (m : ℕ),
    Module.Finite (@WittMod p ⟨hp.out⟩ k _ m) (M T ρ hcris hwt m).Carrier
  /-- Mod-`p^m` comparison isomorphism `T / p^m ≃+ T_cris^*(M, AcrisModUnramTarget)`. -/
  evalMod : ∀ (T : Type) [AddCommGroup T] [Module ℤ_[p] T] [Module.Finite ℤ_[p] T] [Module.Free ℤ_[p] T]
    (ρ : Representation ℤ_[p] Γ T) (hcris : IsCrystalline ρ)
    (hwt : ∀ u : ℤ, jump ρ (Algebra.ofId ℤ_[p] ℂ_[p]) u ≠ 0 → -((p - 2 : ℕ) : ℤ) ≤ u ∧ u ≤ 0)
    (m : ℕ),
    (T ⧸ (Ideal.span {(p : ℤ_[p]) ^ m} • (⊤ : Submodule ℤ_[p] T))) ≃+
      TcrisHom (M T ρ hcris hwt m) (AcrisModUnramTarget (p := p) ι m toGp hfix)
  /-- `Γ`-equivariance of `evalMod`. -/
  evalMod_equivariant : ∀ (T : Type) [AddCommGroup T] [Module ℤ_[p] T] [Module.Finite ℤ_[p] T]
    [Module.Free ℤ_[p] T] (ρ : Representation ℤ_[p] Γ T) (hcris : IsCrystalline ρ)
    (hwt : ∀ u : ℤ, jump ρ (Algebra.ofId ℤ_[p] ℂ_[p]) u ≠ 0 → -((p - 2 : ℕ) : ℤ) ≤ u ∧ u ≤ 0)
    (m : ℕ) (g : Γ) (t : T),
    TcrisHom.galAction _ (AcrisModUnramTarget (p := p) ι m toGp hfix) g
        (evalMod T ρ hcris hwt m (Submodule.mkQ _ t)) =
      evalMod T ρ hcris hwt m (Submodule.mkQ _ (ρ g t))
  /-- Faithfulness of `T_cris^*(-, AcrisModUnramTarget)` on realized modules. -/
  faithful : ∀ {T₁ T₂ : Type} [AddCommGroup T₁] [Module ℤ_[p] T₁] [Module.Finite ℤ_[p] T₁]
    [Module.Free ℤ_[p] T₁] [AddCommGroup T₂] [Module ℤ_[p] T₂] [Module.Finite ℤ_[p] T₂]
    [Module.Free ℤ_[p] T₂]
    {ρ₁ : Representation ℤ_[p] Γ T₁} {ρ₂ : Representation ℤ_[p] Γ T₂}
    {h₁ : IsCrystalline ρ₁} {h₂ : IsCrystalline ρ₂}
    {hw₁ : ∀ u : ℤ, jump ρ₁ (Algebra.ofId ℤ_[p] ℂ_[p]) u ≠ 0 → -((p - 2 : ℕ) : ℤ) ≤ u ∧ u ≤ 0}
    {hw₂ : ∀ u : ℤ, jump ρ₂ (Algebra.ofId ℤ_[p] ℂ_[p]) u ≠ 0 → -((p - 2 : ℕ) : ℤ) ≤ u ∧ u ≤ 0}
    (m : ℕ),
    Function.Injective (TcrisHom.map (AcrisModUnramTarget (p := p) ι m toGp hfix)
      (M := M T₁ ρ₁ h₁ hw₁ m) (N := M T₂ ρ₂ h₂ hw₂ m))
  /-- Fullness of `T_cris^*(-, AcrisModUnramTarget)` on realized modules. -/
  full : ∀ {T₁ T₂ : Type} [AddCommGroup T₁] [Module ℤ_[p] T₁] [Module.Finite ℤ_[p] T₁]
    [Module.Free ℤ_[p] T₁] [AddCommGroup T₂] [Module ℤ_[p] T₂] [Module.Finite ℤ_[p] T₂]
    [Module.Free ℤ_[p] T₂]
    {ρ₁ : Representation ℤ_[p] Γ T₁} {ρ₂ : Representation ℤ_[p] Γ T₂}
    {h₁ : IsCrystalline ρ₁} {h₂ : IsCrystalline ρ₂}
    {hw₁ : ∀ u : ℤ, jump ρ₁ (Algebra.ofId ℤ_[p] ℂ_[p]) u ≠ 0 → -((p - 2 : ℕ) : ℤ) ≤ u ∧ u ≤ 0}
    {hw₂ : ∀ u : ℤ, jump ρ₂ (Algebra.ofId ℤ_[p] ℂ_[p]) u ≠ 0 → -((p - 2 : ℕ) : ℤ) ≤ u ∧ u ≤ 0}
    (m : ℕ)
    (α : TcrisHom (M T₂ ρ₂ h₂ hw₂ m) (AcrisModUnramTarget (p := p) ι m toGp hfix) →+
      TcrisHom (M T₁ ρ₁ h₁ hw₁ m) (AcrisModUnramTarget (p := p) ι m toGp hfix)),
    (∀ (g : Γ) (t), α (TcrisHom.galAction _ _ g t) = TcrisHom.galAction _ _ g (α t)) →
    ∃ u : FLModule.Hom (M T₁ ρ₁ h₁ hw₁ m) (M T₂ ρ₂ h₂ hw₂ m),
      TcrisHom.map (AcrisModUnramTarget (p := p) ι m toGp hfix) u = α
  /-- Exactness reflection: if `T_cris^*` sends `M₃ --u--> M₂ --v--> M₁` to a short exact sequence
  `0 → T(M₁) → T(M₂) → T(M₃) → 0`, then `0 → M₃ → M₂ → M₁ → 0` is `FLModule.StrictShortExact`. -/
  exact_reflect : ∀ {T₁ T₂ T₃ : Type} [AddCommGroup T₁] [Module ℤ_[p] T₁] [Module.Finite ℤ_[p] T₁]
    [Module.Free ℤ_[p] T₁] [AddCommGroup T₂] [Module ℤ_[p] T₂] [Module.Finite ℤ_[p] T₂]
    [Module.Free ℤ_[p] T₂] [AddCommGroup T₃] [Module ℤ_[p] T₃] [Module.Finite ℤ_[p] T₃]
    [Module.Free ℤ_[p] T₃]
    {ρ₁ : Representation ℤ_[p] Γ T₁} {ρ₂ : Representation ℤ_[p] Γ T₂} {ρ₃ : Representation ℤ_[p] Γ T₃}
    {h₁ : IsCrystalline ρ₁} {h₂ : IsCrystalline ρ₂} {h₃ : IsCrystalline ρ₃}
    {hw₁ : ∀ u : ℤ, jump ρ₁ (Algebra.ofId ℤ_[p] ℂ_[p]) u ≠ 0 → -((p - 2 : ℕ) : ℤ) ≤ u ∧ u ≤ 0}
    {hw₂ : ∀ u : ℤ, jump ρ₂ (Algebra.ofId ℤ_[p] ℂ_[p]) u ≠ 0 → -((p - 2 : ℕ) : ℤ) ≤ u ∧ u ≤ 0}
    {hw₃ : ∀ u : ℤ, jump ρ₃ (Algebra.ofId ℤ_[p] ℂ_[p]) u ≠ 0 → -((p - 2 : ℕ) : ℤ) ≤ u ∧ u ≤ 0}
    (m : ℕ)
    (u : FLModule.Hom (M T₃ ρ₃ h₃ hw₃ m) (M T₂ ρ₂ h₂ hw₂ m))
    (v : FLModule.Hom (M T₂ ρ₂ h₂ hw₂ m) (M T₁ ρ₁ h₁ hw₁ m)),
    Function.Injective (TcrisHom.map (AcrisModUnramTarget (p := p) ι m toGp hfix) v) →
    Function.Surjective (TcrisHom.map (AcrisModUnramTarget (p := p) ι m toGp hfix) u) →
    (∀ x, TcrisHom.map (AcrisModUnramTarget (p := p) ι m toGp hfix) u x = 0 ↔
      ∃ y, TcrisHom.map (AcrisModUnramTarget (p := p) ι m toGp hfix) v y = x) →
    Function.Injective u.toLinearMap ∧ Function.Surjective v.toLinearMap ∧
      LinearMap.range u.toLinearMap = LinearMap.ker v.toLinearMap ∧
      (∀ i, Submodule.map u.toLinearMap ((M T₃ ρ₃ h₃ hw₃ m).fil i) =
        (M T₂ ρ₂ h₂ hw₂ m).fil i ⊓ LinearMap.range u.toLinearMap) ∧
      (∀ i, Submodule.map v.toLinearMap ((M T₂ ρ₂ h₂ hw₂ m).fil i) = (M T₁ ρ₁ h₁ hw₁ m).fil i)
  /-- Projectivity for the coefficient action that realizes the given coefficient lattice. -/
  gr_projective : ∀ {O' : CoeffRing p} (_ιW_k : WittVector p k →+* (O' : Type))
    (T : GalLattice O' Γ) (hcris : IsCrystalline (overZp T.ρ))
    (hwt : ∀ u : ℤ, jump (overZp T.ρ) (Algebra.ofId ℤ_[p] ℂ_[p]) u ≠ 0 →
      -((p - 2 : ℕ) : ℤ) ≤ u ∧ u ≤ 0)
    (m : ℕ)
    (lift : LiftedUnramFLModule (p := p) hperf (AcrisModUnramTarget (p := p) ι m toGp hfix)
      T (M T.Carrier (overZp T.ρ) hcris hwt m)),
    ∀ i : ℕ, i < p - 1 →
      Module.Projective
        (@UnramCoeffRing p ⟨hp.out⟩ k _ m ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m}) _ _)
        (lift.M_unram.gr i)
  /-- Exactness (surjectivity of `T_cris^*(S.ι)`) on any `WittMod p k m`-strict short exact
  sequence with finite kernel and quotient. The middle term is then finite. -/
  map_surjective_strictShortExact : ∀ (m : ℕ)
    {A E B : FLModule.{0, 0} (@WittMod p ⟨hp.out⟩ k _ m) (@WittMod.frob p ⟨hp.out⟩ k _ _ m) p}
    [Module.Finite (@WittMod p ⟨hp.out⟩ k _ m) A.Carrier]
    [Module.Finite (@WittMod p ⟨hp.out⟩ k _ m) B.Carrier]
    (S : FLModule.StrictShortExact A E B),
    Function.Surjective (TcrisHom.map (AcrisModUnramTarget (p := p) ι m toGp hfix) S.ι)

/-! ### Helper Lemmas on `FLModule.Iso` -/

private def FLModule.Iso.toLinearEquiv' {R : Type*} [CommRing R] {σ : R →+* R} {q : ℕ}
    {M N : FLModule R σ q} (e : FLModule.Iso M N) : M.Carrier ≃ₗ[R] N.Carrier :=
  LinearEquiv.ofBijective e.hom.toLinearMap e.hom_bijective

/-! ### Lifting of the `O'/p^m`-Action onto `M(T, m)` via Faithfulness -/

/-- Lifting of the `O'/p^m`-action over an abstract target (independent of the internal
definition of `O'` and `P`, which keeps kernel `isDefEq` checks fast). -/
private def liftCoeffActionToUnramFL_of_target
    {Γ : Type} [Group Γ]
    {k : Type} [CommRing k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    {m : ℕ}
    (P_unram : FLPeriodTarget (@WittMod p ⟨hp.out⟩ k _ m) (@WittMod.frob p ⟨hp.out⟩ k _ _ m) p Γ)
    {O' : Type} [CommRing O'] [Algebra ℤ_[p] O']
    [Algebra (ZMod (p ^ m)) (O' ⧸ Ideal.span {(p : O') ^ m})]
    (T : GalLattice O' Γ)
    (M_w : FLModule.{0, 0} (@WittMod p ⟨hp.out⟩ k _ m) (@WittMod.frob p ⟨hp.out⟩ k _ _ m) p)
    (e_add : (T.Carrier ⧸ (Ideal.span {(p : O') ^ m} • (⊤ : Submodule O' T.Carrier))) ≃+
      TcrisHom M_w P_unram)
    (he_gal : ∀ (g : Γ) (t : T.Carrier),
      TcrisHom.galAction M_w P_unram g (e_add (Submodule.mkQ _ t)) =
        e_add (Submodule.mkQ _ (T.ρ g t)))
    (hfaith : Function.Injective (TcrisHom.map P_unram (M := M_w) (N := M_w)))
    (hfull : ∀ α : TcrisHom M_w P_unram →+ TcrisHom M_w P_unram,
      (∀ (g : Γ) (f), α (TcrisHom.galAction M_w P_unram g f) = TcrisHom.galAction M_w P_unram g (α f)) →
      ∃ u : FLModule.Hom M_w M_w, TcrisHom.map P_unram u = α) :
    LiftedUnramFLModule (p := p) hperf P_unram T M_w := by
  haveI : Fact p.Prime := ⟨hp.out⟩
  let O'_m := O' ⧸ Ideal.span {(p : O') ^ m}
  letI : AddCommGroup M_w.Carrier := M_w.addCommGroup
  letI : Module (WittMod p k m) M_w.Carrier := M_w.module
  -- Step 1: For each `a : O'_m`, transport scalar multiplication by `a` on `T/p^m` to `TcrisHom M_w P_unram`.
  let smulT (a : O'_m) : TcrisHom M_w P_unram →+ TcrisHom M_w P_unram :=
    { toFun := fun f => e_add (a • e_add.symm f)
      map_zero' := by simp
      map_add' := fun f₁ f₂ => by rw [map_add, smul_add, map_add] }
  have hsmulT_gal : ∀ (a : O'_m) (g : Γ) (f : TcrisHom M_w P_unram),
      smulT a (TcrisHom.galAction M_w P_unram g f) = TcrisHom.galAction M_w P_unram g (smulT a f) := by
    intro a g f
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨q, rfl⟩ := e_add.surjective f
    obtain ⟨t, rfl⟩ := Submodule.mkQ_surjective _ q
    have h1 := he_gal g t
    have h2 : e_add.symm (e_add (Submodule.mkQ _ (T.ρ g t))) = Submodule.mkQ _ (T.ρ g t) :=
      e_add.symm_apply_apply _
    have h3 : e_add.symm (e_add (Submodule.mkQ _ t)) = Submodule.mkQ _ t :=
      e_add.symm_apply_apply _
    have hsm1 : Ideal.Quotient.mk (Ideal.span {(p : O') ^ m}) r •
        Submodule.mkQ (Ideal.span {(p : O') ^ m} • (⊤ : Submodule O' T.Carrier)) (T.ρ g t) =
        Submodule.mkQ _ (T.ρ g (r • t)) := by
      rw [map_smul]; rfl
    have hsm2 : Ideal.Quotient.mk (Ideal.span {(p : O') ^ m}) r •
        Submodule.mkQ (Ideal.span {(p : O') ^ m} • (⊤ : Submodule O' T.Carrier)) t =
        Submodule.mkQ _ (r • t) := rfl
    calc smulT (Ideal.Quotient.mk _ r) (TcrisHom.galAction M_w P_unram g (e_add (Submodule.mkQ _ t)))
        = e_add (Ideal.Quotient.mk _ r • e_add.symm (e_add (Submodule.mkQ _ (T.ρ g t)))) :=
            congrArg (fun z => e_add (Ideal.Quotient.mk _ r • e_add.symm z)) h1
      _ = e_add (Submodule.mkQ _ (T.ρ g (r • t))) := by rw [h2, hsm1]
      _ = TcrisHom.galAction M_w P_unram g (e_add (Submodule.mkQ _ (r • t))) := (he_gal g (r • t)).symm
      _ = TcrisHom.galAction M_w P_unram g (smulT (Ideal.Quotient.mk _ r) (e_add (Submodule.mkQ _ t))) :=
            congrArg (TcrisHom.galAction M_w P_unram g)
              (congrArg e_add (hsm2.symm.trans (congrArg (Ideal.Quotient.mk _ r • ·) h3.symm)))
  -- Step 2: Lift each `smulT a` to the unique `WittMod p k m`-FL endomorphism `u a : FLModule.Hom M_w M_w`.
  have hlift : ∀ a : O'_m, ∃ u : FLModule.Hom M_w M_w, TcrisHom.map P_unram u = smulT a :=
    fun a => hfull (smulT a) (hsmulT_gal a)
  let u : O'_m → FLModule.Hom M_w M_w := fun a => (hlift a).choose
  have hu_spec : ∀ a : O'_m, TcrisHom.map P_unram (u a) = smulT a := fun a => (hlift a).choose_spec
  -- Algebraic laws for `u` via faithfulness.
  have hu_one : u 1 = FLModule.Hom.id M_w := by
    apply hfaith
    rw [hu_spec 1]
    ext f x
    change (e_add ((1 : O'_m) • e_add.symm f)).toLinearMap x = f.toLinearMap x
    rw [one_smul, e_add.apply_symm_apply]
  have hu_zero : u 0 = FLModule.Hom.zero M_w M_w := by
    apply hfaith
    rw [hu_spec 0]
    ext f x
    change (e_add ((0 : O'_m) • e_add.symm f)).toLinearMap x = f.toLinearMap 0
    rw [zero_smul, map_zero, map_zero]; rfl
  have hu_add : ∀ a b : O'_m, (u (a + b)).toLinearMap = (u a).toLinearMap + (u b).toLinearMap := by
    intro a b
    let uab : FLModule.Hom M_w M_w :=
      { toLinearMap := (u a).toLinearMap + (u b).toLinearMap
        map_fil := fun i => by
          rintro _ ⟨x, hx, rfl⟩
          exact Submodule.add_mem _ ((u a).map_fil i ⟨x, hx, rfl⟩) ((u b).map_fil i ⟨x, hx, rfl⟩)
        comm_divFrob := fun i x => by
          change (u a).toLinearMap (M_w.divFrob i x) + (u b).toLinearMap (M_w.divFrob i x) =
            M_w.divFrob i (⟨(u a).toLinearMap x.1, (u a).map_fil i ⟨x.1, x.2, rfl⟩⟩ +
              ⟨(u b).toLinearMap x.1, (u b).map_fil i ⟨x.1, x.2, rfl⟩⟩)
          rw [map_add, (u a).comm_divFrob i x, (u b).comm_divFrob i x] }
    have heq : u (a + b) = uab := by
      apply hfaith
      rw [hu_spec (a + b)]
      ext f x
      have h1 : (smulT (a + b) f).toLinearMap x = (smulT a f).toLinearMap x + (smulT b f).toLinearMap x := by
        change (e_add ((a + b) • e_add.symm f)).toLinearMap x = _
        rw [add_smul, map_add]; rfl
      have ha := congrArg (fun F : _ →+ _ => (F f).toLinearMap x) (hu_spec a)
      have hb := congrArg (fun F : _ →+ _ => (F f).toLinearMap x) (hu_spec b)
      exact h1.trans (by rw [← ha, ← hb]; exact (map_add f.toLinearMap _ _).symm)
    exact congrArg (fun w : FLModule.Hom M_w M_w => w.toLinearMap) heq
  have hu_mul : ∀ a b : O'_m, u (a * b) = FLModule.Hom.comp (u a) (u b) := by
    intro a b
    apply hfaith
    rw [hu_spec (a * b)]
    ext f x
    have hcomp := TcrisHom.map_comp P_unram (u a) (u b) f
    have h1 := congrArg (fun g : TcrisHom M_w P_unram => g.toLinearMap x) hcomp
    rw [hu_spec a, hu_spec b] at h1
    rw [h1]
    change (e_add ((a * b) • e_add.symm f)).toLinearMap x =
      (e_add (b • e_add.symm (e_add (a • e_add.symm f)))).toLinearMap x
    rw [e_add.symm_apply_apply, mul_comm, mul_smul]
  have hu_zmod : ∀ (c : ZMod (p ^ m)) (x : M_w.Carrier),
      (u (algebraMap (ZMod (p ^ m)) O'_m c)).toLinearMap x =
        (WittMod.fromZMod p k m c) • x := by
    intro c
    let u_c : FLModule.Hom M_w M_w :=
      { toLinearMap := (WittMod.fromZMod p k m c) • LinearMap.id
        map_fil := fun i => by
          rintro _ ⟨x, hx, rfl⟩
          exact Submodule.smul_mem _ _ hx
        comm_divFrob := fun i x => by
          change (WittMod.fromZMod p k m c) • M_w.divFrob i x =
            M_w.divFrob i ((WittMod.fromZMod p k m c) • x)
          rw [map_smulₛₗ, WittMod.frob_fromZMod] }
    have heq : u (algebraMap (ZMod (p ^ m)) O'_m c) = u_c := by
      apply hfaith
      rw [hu_spec]
      ext f x
      have hLHS : (smulT (algebraMap (ZMod (p ^ m)) O'_m c) f).toLinearMap x = c.val • f.toLinearMap x := by
        have halg : algebraMap (ZMod (p ^ m)) O'_m c = (c.val : O'_m) := by
          rw [← map_natCast (algebraMap (ZMod (p ^ m)) O'_m) c.val, ZMod.natCast_zmod_val]
        change (e_add (algebraMap (ZMod (p ^ m)) O'_m c • e_add.symm f)).toLinearMap x = _
        rw [halg, Nat.cast_smul_eq_nsmul, map_nsmul, e_add.apply_symm_apply]
        induction c.val with
        | zero => simp; rfl
        | succ n ih => rw [succ_nsmul, succ_nsmul, ← ih]; rfl
      have hRHS : (TcrisHom.map P_unram u_c f).toLinearMap x = c.val • f.toLinearMap x := by
        change f.toLinearMap ((WittMod.fromZMod p k m c) • x) = c.val • f.toLinearMap x
        rw [WittMod.fromZMod_apply, Nat.cast_smul_eq_nsmul, map_nsmul]
      exact hLHS.trans hRHS.symm
    intro x
    exact congrArg (fun v : FLModule.Hom M_w M_w => v.toLinearMap x) heq
  -- Step 3: Build the `UnramCoeffRing p k m O'_m`-module structure on `M_w.Carrier` via `Algebra.TensorProduct.lift`.
  letI : Algebra (ZMod (p ^ m)) (WittMod p k m) := WittMod.algebraZMod p k m
  letI : Module (ZMod (p ^ m)) M_w.Carrier := Module.compHom M_w.Carrier (WittMod.fromZMod p k m)
  letI : IsScalarTower (ZMod (p ^ m)) (WittMod p k m) M_w.Carrier :=
    ⟨fun c w x => by
      change (WittMod.fromZMod p k m c * w) • x = WittMod.fromZMod p k m c • (w • x)
      rw [mul_smul]⟩
  let fL : WittMod p k m →ₐ[ZMod (p ^ m)] Module.End (ZMod (p ^ m)) M_w.Carrier :=
    { toFun := fun w =>
        { toFun := fun x => w • x
          map_add' := smul_add w
          map_smul' := fun c x => by
            change w • (WittMod.fromZMod p k m c • x) = WittMod.fromZMod p k m c • (w • x)
            rw [smul_comm] }
      map_one' := LinearMap.ext (one_smul _)
      map_mul' := fun w₁ w₂ => LinearMap.ext (mul_smul w₁ w₂)
      map_zero' := LinearMap.ext (zero_smul _)
      map_add' := fun w₁ w₂ => LinearMap.ext (add_smul w₁ w₂)
      commutes' := fun c => LinearMap.ext fun x => rfl }
  let fR : O'_m →ₐ[ZMod (p ^ m)] Module.End (ZMod (p ^ m)) M_w.Carrier :=
    { toFun := fun a =>
        { toFun := fun x => (u a).toLinearMap x
          map_add' := (u a).toLinearMap.map_add'
          map_smul' := fun c x => (u a).toLinearMap.map_smul' (WittMod.fromZMod p k m c) x }
      map_one' := LinearMap.ext fun x => by
        change (u 1).toLinearMap x = x; rw [hu_one]; rfl
      map_mul' := fun a b => LinearMap.ext fun x => by
        change (u (a * b)).toLinearMap x = (u a).toLinearMap ((u b).toLinearMap x)
        rw [hu_mul a b]; rfl
      map_zero' := LinearMap.ext fun x => by
        change (u 0).toLinearMap x = 0; rw [hu_zero]; rfl
      map_add' := fun a b => LinearMap.ext fun x => by
        change (u (a + b)).toLinearMap x = (u a).toLinearMap x + (u b).toLinearMap x
        rw [hu_add a b]; rfl
      commutes' := fun c => LinearMap.ext fun x => hu_zmod c x }
  have hcomm : ∀ (w : WittMod p k m) (a : O'_m), Commute (fL w) (fR a) := fun w a =>
    LinearMap.ext fun x => ((u a).toLinearMap.map_smul' w x).symm
  let actHom : UnramCoeffRing p k m O'_m →ₐ[ZMod (p ^ m)] Module.End (ZMod (p ^ m)) M_w.Carrier :=
    Algebra.TensorProduct.lift fL fR hcomm
  let toAddEnd : Module.End (ZMod (p ^ m)) M_w.Carrier →+* AddMonoid.End M_w.Carrier :=
    { toFun := LinearMap.toAddMonoidHom
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  letI modUnram : Module (UnramCoeffRing p k m O'_m) M_w.Carrier :=
    Module.compHom M_w.Carrier (toAddEnd.comp actHom.toRingHom)
  have hact_tmul : ∀ (w : WittMod p k m) (a : O'_m) (x : M_w.Carrier),
      (w ⊗ₜ[ZMod (p ^ m)] a : UnramCoeffRing p k m O'_m) • x = w • (u a).toLinearMap x :=
    fun _ _ _ => rfl
  have hact_left : ∀ (w : WittMod p k m) (x : M_w.Carrier),
      UnramCoeffRing.includeLeft p k m O'_m w • x = w • x := fun w x => by
    change w • (u 1).toLinearMap x = w • x
    rw [hu_one]; rfl
  have hact_right : ∀ (a : O'_m) (x : M_w.Carrier),
      UnramCoeffRing.includeRight p k m O'_m a • x = (u a).toLinearMap x := fun a x => by
    change (1 : WittMod p k m) • (u a).toLinearMap x = (u a).toLinearMap x
    exact one_smul _ _
  -- Step 4: Construct `M_unram : FLModule (UnramCoeffRing p k m O'_m) (UnramCoeffRing.frob p k m O'_m) p`.
  let filUnram : ℕ → Submodule (UnramCoeffRing p k m O'_m) M_w.Carrier := fun i =>
    { carrier := (M_w.fil i : Set M_w.Carrier)
      add_mem' := fun ha hb => Submodule.add_mem _ ha hb
      zero_mem' := Submodule.zero_mem _
      smul_mem' := fun r x hx => by
        induction r using TensorProduct.inductionOn with
        | tmul w a =>
          rw [hact_tmul]
          exact Submodule.smul_mem _ w ((u a).map_fil i ⟨x, hx, rfl⟩)
        | add r₁ r₂ hr₁ hr₂ =>
          rw [add_smul]
          exact Submodule.add_mem _ hr₁ hr₂ }
  let divFrobUnram : ∀ i : ℕ, filUnram i →ₛₗ[UnramCoeffRing.frob p k m O'_m] M_w.Carrier := fun i =>
    { toFun := fun x => M_w.divFrob i ⟨x.1, x.2⟩
      map_add' := fun x y => (M_w.divFrob i).map_add' ⟨x.1, x.2⟩ ⟨y.1, y.2⟩
      map_smul' := fun r x => by
        induction r using TensorProduct.inductionOn with
        | tmul w a =>
          have hsub : (⟨((w ⊗ₜ[ZMod (p ^ m)] a : UnramCoeffRing p k m O'_m) • x).1,
              ((w ⊗ₜ[ZMod (p ^ m)] a : UnramCoeffRing p k m O'_m) • x).2⟩ : M_w.fil i) =
              w • (⟨(u a).toLinearMap x.1, (u a).map_fil i ⟨x.1, x.2, rfl⟩⟩ : M_w.fil i) :=
            Subtype.ext (hact_tmul w a x.1)
          change M_w.divFrob i ⟨((w ⊗ₜ[ZMod (p ^ m)] a : UnramCoeffRing p k m O'_m) • x).1, _⟩ =
            UnramCoeffRing.frob p k m O'_m (w ⊗ₜ[ZMod (p ^ m)] a) • M_w.divFrob i ⟨x.1, x.2⟩
          rw [hsub, map_smulₛₗ, ← (u a).comm_divFrob i ⟨x.1, x.2⟩, UnramCoeffRing.frob_tmul,
            hact_tmul]
        | add r₁ r₂ hr₁ hr₂ =>
          have hsub : (⟨(((r₁ + r₂) • x : filUnram i)).1, (((r₁ + r₂) • x : filUnram i)).2⟩ : M_w.fil i) =
              (⟨((r₁ • x : filUnram i)).1, ((r₁ • x : filUnram i)).2⟩ : M_w.fil i) +
              (⟨((r₂ • x : filUnram i)).1, ((r₂ • x : filUnram i)).2⟩ : M_w.fil i) :=
            Subtype.ext (add_smul r₁ r₂ x.1)
          change M_w.divFrob i ⟨(((r₁ + r₂) • x : filUnram i)).1, _⟩ = _
          rw [hsub, map_add, hr₁, hr₂, map_add, add_smul] }
  let M_unram : FLModule.{0, 0} (UnramCoeffRing p k m O'_m) (UnramCoeffRing.frob p k m O'_m) p :=
    { Carrier := M_w.Carrier
      addCommGroup := M_w.addCommGroup
      module := modUnram
      fil := filUnram
      fil_antitone := fun i j hij x hx => M_w.fil_antitone hij hx
      fil_zero := Submodule.ext fun x => ⟨fun _ => trivial, fun _ => show x ∈ M_w.fil 0 by rw [M_w.fil_zero]; trivial⟩
      fil_top := Submodule.ext fun x =>
        ⟨fun hx => by
          have h1 : x ∈ M_w.fil (p - 1) := hx
          rw [M_w.fil_top, Submodule.mem_bot] at h1
          rw [h1]; exact Submodule.zero_mem _,
        fun hx => by rw [Submodule.mem_bot] at hx; subst hx; exact Submodule.zero_mem _⟩
      divFrob := divFrobUnram
      divFrob_succ := fun i x => M_w.divFrob_succ i ⟨x.1, x.2⟩
      span_range_divFrob := by
        rw [eq_top_iff]
        intro x _
        have hx_w : x ∈ Submodule.span (WittMod p k m)
            (⋃ i : Fin (p - 1), Set.range (M_w.divFrob i.1)) := M_w.span_range_divFrob ▸ trivial
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hx_w
        · intro y hy
          exact Submodule.subset_span hy
        · exact Submodule.zero_mem _
        · intro y₁ y₂ _ _ h₁ h₂; exact Submodule.add_mem _ h₁ h₂
        · intro w y _ hy
          rw [← hact_left w y]
          exact Submodule.smul_mem _ (UnramCoeffRing.includeLeft p k m O'_m w) hy }
  -- Step 5: Identity-carrier isomorphism `isoWitt : M_unram.toWittFL ≃ M_w`.
  let M_uW := M_unram.toWittFL p k m O'_m hperf
  let isoWitt : FLModule.Iso M_uW M_w :=
    { hom :=
        { toLinearMap :=
            { toFun := fun x => x
              map_add' := fun _ _ => rfl
              map_smul' := fun w x => hact_left w x }
          map_fil := fun _ _ h => by rcases h with ⟨x, hx, rfl⟩; exact hx
          comm_divFrob := fun _ _ => rfl }
      inv :=
        { toLinearMap :=
            { toFun := fun x => x
              map_add' := fun _ _ => rfl
              map_smul' := fun w x => (hact_left w x).symm }
          map_fil := fun _ _ h => by rcases h with ⟨x, hx, rfl⟩; exact hx
          comm_divFrob := fun _ _ => rfl }
      hom_inv := FLModule.Hom.ext fun _ => rfl
      inv_hom := FLModule.Hom.ext fun _ => rfl }
  -- Step 6: Upgrade `e_add` to an `O'_m`-linear `Γ`-equivariant equivalence `evalO`.
  letI modU : Module O'_m (TcrisHom M_uW P_unram) := TcrisHom.moduleCoeffWitt p k m O'_m hperf M_unram P_unram
  let evalO_fun : (T.Carrier ⧸ (Ideal.span {(p : O') ^ m} • (⊤ : Submodule O' T.Carrier))) →
      TcrisHom M_uW P_unram :=
    fun q => TcrisHom.map P_unram isoWitt.hom (e_add q)
  let evalO_inv : TcrisHom M_uW P_unram →
      (T.Carrier ⧸ (Ideal.span {(p : O') ^ m} • (⊤ : Submodule O' T.Carrier))) :=
    fun f => e_add.symm (TcrisHom.map P_unram isoWitt.inv f)
  let evalO : (T.Carrier ⧸ (Ideal.span {(p : O') ^ m} • (⊤ : Submodule O' T.Carrier))) ≃ₗ[O'_m]
      TcrisHom M_uW P_unram :=
    { toFun := evalO_fun
      invFun := evalO_inv
      map_add' := fun q₁ q₂ => by
        dsimp only [evalO_fun]; rw [map_add, map_add]
      map_smul' := fun a q => by
        dsimp only [evalO_fun]
        ext x
        let xw : M_w.Carrier := x
        have hu_a := congrArg (fun F : _ →+ _ => (F (e_add q)).toLinearMap xw) (hu_spec a)
        change (e_add (a • q)).toLinearMap xw = (e_add q).toLinearMap (UnramCoeffRing.includeRight p k m O'_m a • xw)
        rw [hact_right a xw]
        have h1 : (smulT a (e_add q)).toLinearMap xw = (e_add (a • q)).toLinearMap xw := by
          change (e_add (a • e_add.symm (e_add q))).toLinearMap xw = (e_add (a • q)).toLinearMap xw
          rw [e_add.symm_apply_apply]
        exact h1.symm.trans hu_a.symm
      left_inv := fun q => by
        dsimp only [evalO_fun, evalO_inv]
        have h1 : TcrisHom.map P_unram isoWitt.inv (TcrisHom.map P_unram isoWitt.hom (e_add q)) = e_add q := by
          ext x; rfl
        rw [h1, e_add.symm_apply_apply]
      right_inv := fun f => by
        dsimp only [evalO_fun, evalO_inv]
        rw [e_add.apply_symm_apply]
        ext x; rfl }
  exact
    { M_unram := M_unram
      isoWitt := isoWitt
      evalO := evalO
      evalO_equivariant := fun g t => by
        ext x
        exact congrArg (fun f : TcrisHom M_w P_unram => f.toLinearMap x) (he_gal g t) }

/-- **Lifting of the `O'/p^m`-Action onto `M(T, m)` via Fullness & Faithfulness:**
For any crystalline `T : GalLattice O' Γ` whose underlying `ℤ_[p]`-lattice has weights in
`[-(p - 2), 0]`, uses `data.full` and `data.faithful` to canonically upgrade `M(T, m)` from
`WittMod p k m` to `UnramCoeffRing p k m (O'/p^m)` and upgrade `evalMod` to an `O'/p^m`-linear
`Γ`-equivariant equivalence. -/
def liftCoeffActionToUnramFL
    {hp5 : 5 ≤ p}
    {Γ : Type} [Group Γ] [OverGp Γ p]
    {k : Type} [Field k] [Fintype k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p))
    (hfix : ∀ (g : Γ) (a : k), toGp g • ι a = ι a)
    (hψ_K0 : ∀ g : Gp p, (∀ a : k, g • ι a = ι a) → g ∈ Set.range (toGp : Γ → Gp p))
    (data : UnramFLIntegralComparisonData p hp5 Γ k hperf ι hfix hψ_K0)
    {O' : CoeffRing p} (T : GalLattice O' Γ)
    (hcris : IsCrystalline (overZp T.ρ))
    (hwt : ∀ u : ℤ, jump (overZp T.ρ) (Algebra.ofId ℤ_[p] ℂ_[p]) u ≠ 0 →
      -((p - 2 : ℕ) : ℤ) ≤ u ∧ u ≤ 0)
    (m : ℕ) :
    LiftedUnramFLModule (p := p) hperf (AcrisModUnramTarget (p := p) ι m toGp hfix) T
      (data.M T.Carrier (overZp T.ρ) hcris hwt m) :=
  liftCoeffActionToUnramFL_of_target hperf (AcrisModUnramTarget (p := p) ι m toGp hfix) T
    (data.M T.Carrier (overZp T.ρ) hcris hwt m)
    ((quotModPowCoeffEquivZp T m).trans (data.evalMod T.Carrier (overZp T.ρ) hcris hwt m))
    (fun g t => data.evalMod_equivariant T.Carrier (overZp T.ρ) hcris hwt m g t)
    (data.faithful m)
    (fun α hα => data.full m α hα)

/-- Core abstract-target morphism lifting along two `LiftedUnramFLModule`s. -/
private lemma liftUnramFLHom_of_liftedModules_of_target
    {Γ : Type} [Group Γ]
    {k : Type} [CommRing k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    {m : ℕ}
    (P_unram : FLPeriodTarget (@WittMod p ⟨hp.out⟩ k _ m) (@WittMod.frob p ⟨hp.out⟩ k _ _ m) p Γ)
    {O' : Type} [CommRing O'] [Algebra ℤ_[p] O']
    [Algebra (ZMod (p ^ m)) (O' ⧸ Ideal.span {(p : O') ^ m})]
    {T₁ T₂ : GalLattice O' Γ}
    {M₁ M₂ : FLModule.{0, 0} (@WittMod p ⟨hp.out⟩ k _ m) (@WittMod.frob p ⟨hp.out⟩ k _ _ m) p}
    (L₁ : LiftedUnramFLModule (p := p) hperf P_unram T₁ M₁)
    (L₂ : LiftedUnramFLModule (p := p) hperf P_unram T₂ M₂)
    (hfaith_w : Function.Injective (TcrisHom.map P_unram (M := M₂) (N := M₁)))
    (hfull_w : ∀ β : TcrisHom M₁ P_unram →+ TcrisHom M₂ P_unram,
      (∀ (g : Γ) (f), β (TcrisHom.galAction M₁ P_unram g f) = TcrisHom.galAction M₂ P_unram g (β f)) →
      ∃ u : FLModule.Hom M₂ M₁, TcrisHom.map P_unram u = β)
    (φ : T₁.Carrier →ₗ[O'] T₂.Carrier)
    (hφ_gal : ∀ (g : Γ) (t : T₁.Carrier), φ (T₁.ρ g t) = T₂.ρ g (φ t)) :
    letI : Fact p.Prime := ⟨hp.out⟩
    ∃ U : FLModule.Hom L₂.M_unram L₁.M_unram,
      ∀ t : T₁.Carrier,
        TcrisHom.map P_unram
          (U.restrictScalars
            (UnramCoeffRing.includeLeft p k m (O' ⧸ Ideal.span {(p : O') ^ m}))
            (UnramCoeffRing.frob_includeLeft p k m (O' ⧸ Ideal.span {(p : O') ^ m}))
            (UnramCoeffRing.frob_surjective p k m (O' ⧸ Ideal.span {(p : O') ^ m}) hperf))
          (L₁.evalO (Submodule.mkQ _ t)) =
        L₂.evalO (Submodule.mkQ _ (φ t)) := by
  have : Fact p.Prime := ⟨hp.out⟩
  let O'_m := O' ⧸ Ideal.span {(p : O') ^ m}
  let fInc := UnramCoeffRing.includeLeft p k m O'_m
  let hfInc := UnramCoeffRing.frob_includeLeft p k m O'_m
  let hσSurj := UnramCoeffRing.frob_surjective p k m O'_m hperf
  letI mod1 : Module O'_m (TcrisHom (L₁.M_unram.toWittFL p k m O'_m hperf) P_unram) :=
    TcrisHom.moduleCoeffWitt p k m O'_m hperf L₁.M_unram P_unram
  letI mod2 : Module O'_m (TcrisHom (L₂.M_unram.toWittFL p k m O'_m hperf) P_unram) :=
    TcrisHom.moduleCoeffWitt p k m O'_m hperf L₂.M_unram P_unram
  let I : Ideal O' := Ideal.span {(p : O') ^ m}
  let φ_raw : (T₁.Carrier ⧸ (I • (⊤ : Submodule O' T₁.Carrier))) →ₗ[O']
      (T₂.Carrier ⧸ (I • (⊤ : Submodule O' T₂.Carrier))) :=
    Submodule.liftQ (I • (⊤ : Submodule O' T₁.Carrier))
      ((Submodule.mkQ (I • (⊤ : Submodule O' T₂.Carrier))).comp φ)
      (by
        rw [Submodule.smul_le]
        intro r hr t _
        rw [LinearMap.mem_ker, LinearMap.comp_apply, map_smul, map_smul]
        exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.smul_mem_smul hr trivial))
  let φ_m : (T₁.Carrier ⧸ (I • (⊤ : Submodule O' T₁.Carrier))) →ₗ[O'_m]
      (T₂.Carrier ⧸ (I • (⊤ : Submodule O' T₂.Carrier))) :=
    { toFun := φ_raw
      map_add' := φ_raw.map_add'
      map_smul' := fun c q => by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
        exact φ_raw.map_smul' r q }
  let α : TcrisHom (L₁.M_unram.toWittFL p k m O'_m hperf) P_unram →ₗ[O'_m]
      TcrisHom (L₂.M_unram.toWittFL p k m O'_m hperf) P_unram :=
    L₂.evalO.toLinearMap.comp (φ_m.comp L₁.evalO.symm.toLinearMap)
  have hα_gal : ∀ (g : Γ) (f), α (TcrisHom.galAction _ P_unram g f) = TcrisHom.galAction _ P_unram g (α f) := by
    intro g f
    obtain ⟨q, rfl⟩ := L₁.evalO.surjective f
    obtain ⟨t, rfl⟩ := Submodule.mkQ_surjective _ q
    have h1 := L₁.evalO_equivariant g t
    have h2 : L₁.evalO.symm (L₁.evalO (Submodule.mkQ _ (T₁.ρ g t))) = Submodule.mkQ _ (T₁.ρ g t) :=
      L₁.evalO.symm_apply_apply _
    have h3 : L₁.evalO.symm (L₁.evalO (Submodule.mkQ _ t)) = Submodule.mkQ _ t :=
      L₁.evalO.symm_apply_apply _
    calc α (TcrisHom.galAction _ P_unram g (L₁.evalO (Submodule.mkQ _ t)))
        = L₂.evalO (φ_m (L₁.evalO.symm (L₁.evalO (Submodule.mkQ _ (T₁.ρ g t))))) := by
            dsimp only [α]; rw [h1]; rfl
      _ = L₂.evalO (Submodule.mkQ _ (φ (T₁.ρ g t))) := by rw [h2]; rfl
      _ = L₂.evalO (Submodule.mkQ _ (T₂.ρ g (φ t))) := by rw [hφ_gal g t]
      _ = TcrisHom.galAction _ P_unram g (L₂.evalO (Submodule.mkQ _ (φ t))) := (L₂.evalO_equivariant g (φ t)).symm
      _ = TcrisHom.galAction _ P_unram g (α (L₁.evalO (Submodule.mkQ _ t))) := by
            dsimp only [α]; change _ = TcrisHom.galAction _ P_unram g (L₂.evalO (φ_m (L₁.evalO.symm (L₁.evalO (Submodule.mkQ _ t))))); rw [h3]; rfl
  -- Transport `hfaith_w` and `hfull_w` across `L₁.isoWitt`, `L₂.isoWitt`.
  have hfaith : Function.Injective (TcrisHom.map P_unram
      (M := L₂.M_unram.toWittFL p k m O'_m hperf) (N := L₁.M_unram.toWittFL p k m O'_m hperf)) := by
    intro u₁ u₂ hu
    have hconj := hfaith_w
      (a₁ := FLModule.Hom.comp L₁.isoWitt.hom (FLModule.Hom.comp u₁ L₂.isoWitt.inv))
      (a₂ := FLModule.Hom.comp L₁.isoWitt.hom (FLModule.Hom.comp u₂ L₂.isoWitt.inv))
      (by
        ext f x
        exact congrArg (fun F : _ →+ _ => (F (TcrisHom.map P_unram L₁.isoWitt.hom f)).toLinearMap
          (L₂.isoWitt.inv.toLinearMap x)) hu)
    apply FLModule.Hom.ext; intro y
    have h2 := congrArg (fun w : FLModule.Hom _ _ => L₁.isoWitt.inv.toLinearMap
      (w.toLinearMap (L₂.isoWitt.hom.toLinearMap y))) hconj
    have hl1 : ∀ z, L₁.isoWitt.inv.toLinearMap (L₁.isoWitt.hom.toLinearMap z) = z := fun z =>
      congrArg (fun w : FLModule.Hom _ _ => w.toLinearMap z) L₁.isoWitt.inv_hom
    have hl2 : L₂.isoWitt.inv.toLinearMap (L₂.isoWitt.hom.toLinearMap y) = y :=
      congrArg (fun w : FLModule.Hom _ _ => w.toLinearMap y) L₂.isoWitt.inv_hom
    change L₁.isoWitt.inv.toLinearMap (L₁.isoWitt.hom.toLinearMap (u₁.toLinearMap (L₂.isoWitt.inv.toLinearMap (L₂.isoWitt.hom.toLinearMap y)))) =
      L₁.isoWitt.inv.toLinearMap (L₁.isoWitt.hom.toLinearMap (u₂.toLinearMap (L₂.isoWitt.inv.toLinearMap (L₂.isoWitt.hom.toLinearMap y)))) at h2
    rw [hl1, hl1, hl2] at h2
    exact h2
  have hfull : ∀ β : TcrisHom (L₁.M_unram.toWittFL p k m O'_m hperf) P_unram →+
      TcrisHom (L₂.M_unram.toWittFL p k m O'_m hperf) P_unram,
      (∀ g f, β (TcrisHom.galAction _ P_unram g f) = TcrisHom.galAction _ P_unram g (β f)) →
      ∃ u : FLModule.Hom (L₂.M_unram.toWittFL p k m O'_m hperf) (L₁.M_unram.toWittFL p k m O'_m hperf),
        TcrisHom.map P_unram u = β := by
    intro β hβG
    let β' : TcrisHom M₁ P_unram →+ TcrisHom M₂ P_unram :=
      (TcrisHom.map P_unram L₂.isoWitt.inv).comp (β.comp (TcrisHom.map P_unram L₁.isoWitt.hom))
    have hβ'G : ∀ g f, β' (TcrisHom.galAction _ P_unram g f) = TcrisHom.galAction _ P_unram g (β' f) := by
      intro g f
      dsimp only [β', AddMonoidHom.comp_apply]
      rw [TcrisHom.map_galAction, hβG, ← TcrisHom.map_galAction]
    obtain ⟨u', hu'⟩ := hfull_w β' hβ'G
    refine ⟨FLModule.Hom.comp L₁.isoWitt.inv (FLModule.Hom.comp u' L₂.isoWitt.hom), ?_⟩
    ext f x
    have h1 := congrArg (fun F : _ →+ _ => (F (TcrisHom.map P_unram L₁.isoWitt.inv f)).toLinearMap
      (L₂.isoWitt.hom.toLinearMap x)) hu'
    have hcomp1 : TcrisHom.map P_unram L₁.isoWitt.hom (TcrisHom.map P_unram L₁.isoWitt.inv f) = f := by
      ext z
      exact congrArg f.toLinearMap (congrArg (fun w : FLModule.Hom _ _ => w.toLinearMap z) L₁.isoWitt.inv_hom)
    have hcomp2 : L₂.isoWitt.inv.toLinearMap (L₂.isoWitt.hom.toLinearMap x) = x :=
      congrArg (fun w : FLModule.Hom _ _ => w.toLinearMap x) L₂.isoWitt.inv_hom
    dsimp only [β', AddMonoidHom.comp_apply] at h1
    rw [hcomp1] at h1
    exact h1.trans (congrArg (β f).toLinearMap hcomp2)
  obtain ⟨U, hU, _⟩ := TcrisHom.full_faithful_unramCoeff_of_wittFullFaithful p k m O'_m hperf P_unram
    hfaith hfull α.toAddMonoidHom hα_gal (fun a t => α.map_smul a t)
  refine ⟨U, fun t => ?_⟩
  have h1 := congrArg (fun F : _ →+ _ => F (L₁.evalO (Submodule.mkQ _ t))) hU
  exact h1.trans (by
    change L₂.evalO (φ_m (L₁.evalO.symm (L₁.evalO (Submodule.mkQ _ t)))) = L₂.evalO (Submodule.mkQ _ (φ t))
    rw [L₁.evalO.symm_apply_apply]; rfl)

/-- Helper: lift a `Γ`-equivariant `O'_m`-linear map `T₁/p^m → T₂/p^m` along two
`LiftedUnramFLModule`s to a unique `UnramCoeffRing`-FL morphism `M₂_unram → M₁_unram`. -/
private lemma liftUnramFLHom_of_liftedModules
    {hp5 : 5 ≤ p}
    {Γ : Type} [Group Γ] [OverGp Γ p]
    {k : Type} [Field k] [Fintype k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p))
    (hfix : ∀ (g : Γ) (a : k), toGp g • ι a = ι a)
    (hψ_K0 : ∀ g : Gp p, (∀ a : k, g • ι a = ι a) → g ∈ Set.range (toGp : Γ → Gp p))
    (data : UnramFLIntegralComparisonData p hp5 Γ k hperf ι hfix hψ_K0)
    {O' : CoeffRing p} {T₁ T₂ : GalLattice O' Γ}
    {h₁ : IsCrystalline (overZp T₁.ρ)}
    {h₂ : IsCrystalline (overZp T₂.ρ)}
    {hw₁ : ∀ u : ℤ, jump (overZp T₁.ρ) (Algebra.ofId ℤ_[p] ℂ_[p]) u ≠ 0 →
      -((p - 2 : ℕ) : ℤ) ≤ u ∧ u ≤ 0}
    {hw₂ : ∀ u : ℤ, jump (overZp T₂.ρ) (Algebra.ofId ℤ_[p] ℂ_[p]) u ≠ 0 →
      -((p - 2 : ℕ) : ℤ) ≤ u ∧ u ≤ 0}
    (m : ℕ)
    (L₁ : LiftedUnramFLModule (p := p) hperf (AcrisModUnramTarget (p := p) ι m toGp hfix) T₁
      (data.M T₁.Carrier (overZp T₁.ρ) h₁ hw₁ m))
    (L₂ : LiftedUnramFLModule (p := p) hperf (AcrisModUnramTarget (p := p) ι m toGp hfix) T₂
      (data.M T₂.Carrier (overZp T₂.ρ) h₂ hw₂ m))
    (φ : T₁.Carrier →ₗ[O'] T₂.Carrier)
    (hφ_gal : ∀ (g : Γ) (t : T₁.Carrier), φ (T₁.ρ g t) = T₂.ρ g (φ t)) :
    letI : Fact p.Prime := ⟨hp.out⟩
    ∃ U : FLModule.Hom L₂.M_unram L₁.M_unram,
      ∀ t : T₁.Carrier,
        TcrisHom.map (AcrisModUnramTarget (p := p) ι m toGp hfix)
          (U.restrictScalars
            (UnramCoeffRing.includeLeft p k m ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m}))
            (UnramCoeffRing.frob_includeLeft p k m ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m}))
            (UnramCoeffRing.frob_surjective p k m ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m}) hperf))
          (L₁.evalO (Submodule.mkQ _ t)) =
        L₂.evalO (Submodule.mkQ _ (φ t)) :=
  liftUnramFLHom_of_liftedModules_of_target hperf (AcrisModUnramTarget (p := p) ι m toGp hfix)
    L₁ L₂ (data.faithful m) (fun β hβ => data.full m β hβ) φ hφ_gal

/-- Core abstract-target strict short exact sequence builder on three `LiftedUnramFLModule`s. -/
private def buildStrictShortExactUnram_of_target
    {Γ : Type} [Group Γ]
    {k : Type} [CommRing k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    {m : ℕ}
    (P_unram : FLPeriodTarget (@WittMod p ⟨hp.out⟩ k _ m) (@WittMod.frob p ⟨hp.out⟩ k _ _ m) p Γ)
    {O' : Type} [CommRing O'] [Algebra ℤ_[p] O']
    [Algebra (ZMod (p ^ m)) (O' ⧸ Ideal.span {(p : O') ^ m})]
    {T₁ T₂ T₃ : GalLattice O' Γ}
    {M₁ M₂ M₃ : FLModule.{0, 0} (@WittMod p ⟨hp.out⟩ k _ m) (@WittMod.frob p ⟨hp.out⟩ k _ _ m) p}
    (L₁ : LiftedUnramFLModule (p := p) hperf P_unram T₁ M₁)
    (L₂ : LiftedUnramFLModule (p := p) hperf P_unram T₂ M₂)
    (L₃ : LiftedUnramFLModule (p := p) hperf P_unram T₃ M₃)
    (hexact_reflect : ∀ (u : FLModule.Hom M₃ M₂) (v : FLModule.Hom M₂ M₁),
      Function.Injective (TcrisHom.map P_unram v) →
      Function.Surjective (TcrisHom.map P_unram u) →
      (∀ x, TcrisHom.map P_unram u x = 0 ↔ ∃ y, TcrisHom.map P_unram v y = x) →
      Function.Injective u.toLinearMap ∧ Function.Surjective v.toLinearMap ∧
        LinearMap.range u.toLinearMap = LinearMap.ker v.toLinearMap ∧
        (∀ i, Submodule.map u.toLinearMap (M₃.fil i) = M₂.fil i ⊓ LinearMap.range u.toLinearMap) ∧
        (∀ i, Submodule.map v.toLinearMap (M₂.fil i) = M₁.fil i))
    (ι_T : T₁.Carrier →ₗ[O'] T₂.Carrier) (π_T : T₂.Carrier →ₗ[O'] T₃.Carrier)
    (sec_T : T₃.Carrier →ₗ[O'] T₂.Carrier)
    (hι_inj : Function.Injective ι_T)
    (hπ_sec : ∀ t₃, π_T (sec_T t₃) = t₃)
    (hexact_T : LinearMap.ker π_T = LinearMap.range ι_T)
    (U_ι : FLModule.Hom L₃.M_unram L₂.M_unram)
    (U_π : FLModule.Hom L₂.M_unram L₁.M_unram)
    (hU_ι : ∀ t₂ : T₂.Carrier,
      TcrisHom.map P_unram
        (U_ι.restrictScalars
          (@UnramCoeffRing.includeLeft p ⟨hp.out⟩ k _ m (O' ⧸ Ideal.span {(p : O') ^ m}) _ _)
          (@UnramCoeffRing.frob_includeLeft p ⟨hp.out⟩ k _ _ m (O' ⧸ Ideal.span {(p : O') ^ m}) _ _)
          (@UnramCoeffRing.frob_surjective p ⟨hp.out⟩ k _ _ m (O' ⧸ Ideal.span {(p : O') ^ m}) _ _ hperf))
        (L₂.evalO (Submodule.mkQ _ t₂)) = L₃.evalO (Submodule.mkQ _ (π_T t₂)))
    (hU_π : ∀ t₁ : T₁.Carrier,
      TcrisHom.map P_unram
        (U_π.restrictScalars
          (@UnramCoeffRing.includeLeft p ⟨hp.out⟩ k _ m (O' ⧸ Ideal.span {(p : O') ^ m}) _ _)
          (@UnramCoeffRing.frob_includeLeft p ⟨hp.out⟩ k _ _ m (O' ⧸ Ideal.span {(p : O') ^ m}) _ _)
          (@UnramCoeffRing.frob_surjective p ⟨hp.out⟩ k _ _ m (O' ⧸ Ideal.span {(p : O') ^ m}) _ _ hperf))
        (L₁.evalO (Submodule.mkQ _ t₁)) = L₂.evalO (Submodule.mkQ _ (ι_T t₁))) :
    FLModule.StrictShortExact L₃.M_unram L₂.M_unram L₁.M_unram := by
  have : Fact p.Prime := ⟨hp.out⟩
  let O'_m := O' ⧸ Ideal.span {(p : O') ^ m}
  let fInc := UnramCoeffRing.includeLeft p k m O'_m
  let hfInc := UnramCoeffRing.frob_includeLeft p k m O'_m
  let hσSurj := UnramCoeffRing.frob_surjective p k m O'_m hperf
  let u_w : FLModule.Hom M₃ M₂ :=
    FLModule.Hom.comp L₂.isoWitt.hom
      (FLModule.Hom.comp (U_ι.restrictScalars fInc hfInc hσSurj) L₃.isoWitt.inv)
  let v_w : FLModule.Hom M₂ M₁ :=
    FLModule.Hom.comp L₁.isoWitt.hom
      (FLModule.Hom.comp (U_π.restrictScalars fInc hfInc hσSurj) L₂.isoWitt.inv)
  -- Retraction `retr_T : T₂ →ₗ[O'] T₁` induced by `sec_T` (`retr_T (ι_T w) = w`).
  let proj_T : T₂.Carrier →ₗ[O'] LinearMap.range ι_T :=
    (LinearMap.id - sec_T.comp π_T).codRestrict (LinearMap.range ι_T) fun z => by
      rw [← hexact_T, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
        LinearMap.comp_apply, map_sub, hπ_sec, sub_self]
  let retr_T : T₂.Carrier →ₗ[O'] T₁.Carrier :=
    (LinearEquiv.ofInjective ι_T hι_inj).symm.toLinearMap.comp proj_T
  have hretr_ι : ∀ w : T₁.Carrier, retr_T (ι_T w) = w := fun w => by
    apply hι_inj
    have h1 : ι_T (retr_T (ι_T w)) = (proj_T (ι_T w)).1 :=
      congrArg Subtype.val ((LinearEquiv.ofInjective ι_T hι_inj).apply_symm_apply (proj_T (ι_T w)))
    have hπ0 : π_T (ι_T w) = 0 := LinearMap.mem_ker.mp (hexact_T.symm ▸ ⟨w, rfl⟩)
    rw [h1]
    change ι_T w - sec_T (π_T (ι_T w)) = ι_T w
    rw [hπ0, map_zero, sub_zero]
  have hT_v_inj : Function.Injective (TcrisHom.map P_unram v_w) := by
    intro f₁ f₂ h12
    obtain ⟨q₁, hq₁⟩ := L₁.evalO.surjective (TcrisHom.map P_unram L₁.isoWitt.hom f₁)
    obtain ⟨q₂, hq₂⟩ := L₁.evalO.surjective (TcrisHom.map P_unram L₁.isoWitt.hom f₂)
    obtain ⟨t₁, rfl⟩ := Submodule.mkQ_surjective _ q₁
    obtain ⟨t₂, rfl⟩ := Submodule.mkQ_surjective _ q₂
    have heq2 : L₂.evalO (Submodule.mkQ _ (ι_T t₁)) = L₂.evalO (Submodule.mkQ _ (ι_T t₂)) := by
      rw [← hU_π t₁, ← hU_π t₂, hq₁, hq₂]
      ext x
      have hx := congrArg (fun F : TcrisHom _ P_unram => F.toLinearMap (L₂.isoWitt.hom.toLinearMap x)) h12
      have hl2 : L₂.isoWitt.inv.toLinearMap (L₂.isoWitt.hom.toLinearMap x) = x :=
        congrArg (fun w : FLModule.Hom _ _ => w.toLinearMap x) L₂.isoWitt.inv_hom
      have hLHS : f₁.toLinearMap (L₁.isoWitt.hom.toLinearMap (U_π.toLinearMap (L₂.isoWitt.inv.toLinearMap (L₂.isoWitt.hom.toLinearMap x)))) =
          f₁.toLinearMap (L₁.isoWitt.hom.toLinearMap (U_π.toLinearMap x)) :=
        congrArg (fun z => f₁.toLinearMap (L₁.isoWitt.hom.toLinearMap (U_π.toLinearMap z))) hl2
      have hRHS : f₂.toLinearMap (L₁.isoWitt.hom.toLinearMap (U_π.toLinearMap (L₂.isoWitt.inv.toLinearMap (L₂.isoWitt.hom.toLinearMap x)))) =
          f₂.toLinearMap (L₁.isoWitt.hom.toLinearMap (U_π.toLinearMap x)) :=
        congrArg (fun z => f₂.toLinearMap (L₁.isoWitt.hom.toLinearMap (U_π.toLinearMap z))) hl2
      exact hLHS.symm.trans (hx.trans hRHS)
    have hq_eq := L₂.evalO.injective heq2
    have hmem : ι_T (t₁ - t₂) ∈ Ideal.span {(p : O') ^ m} • (⊤ : Submodule O' T₂.Carrier) := by
      rw [map_sub]; exact (Submodule.Quotient.eq _).mp hq_eq
    have hmem1 : t₁ - t₂ ∈ Ideal.span {(p : O') ^ m} • (⊤ : Submodule O' T₁.Carrier) := by
      rw [← hretr_ι (t₁ - t₂)]
      refine Submodule.smul_induction_on hmem ?_ ?_
      · intro r hr t _
        rw [map_smul]; exact Submodule.smul_mem_smul hr trivial
      · intro z₁ z₂ h₁ h₂
        rw [map_add]; exact Submodule.add_mem _ h₁ h₂
    have hq12 : Submodule.mkQ (Ideal.span {(p : O') ^ m} • (⊤ : Submodule O' T₁.Carrier)) t₁ =
        Submodule.mkQ (Ideal.span {(p : O') ^ m} • (⊤ : Submodule O' T₁.Carrier)) t₂ :=
      (Submodule.Quotient.eq _).mpr hmem1
    have hf12 : TcrisHom.map P_unram L₁.isoWitt.hom f₁ = TcrisHom.map P_unram L₁.isoWitt.hom f₂ := by
      rw [← hq₁, ← hq₂, hq12]
    ext x
    have hx := congrArg (fun F : TcrisHom _ P_unram => F.toLinearMap (L₁.isoWitt.inv.toLinearMap x)) hf12
    have hl1 : L₁.isoWitt.hom.toLinearMap (L₁.isoWitt.inv.toLinearMap x) = x :=
      congrArg (fun w : FLModule.Hom _ _ => w.toLinearMap x) L₁.isoWitt.hom_inv
    simpa [TcrisHom.map, hl1] using hx
  have hT_u_surj : Function.Surjective (TcrisHom.map P_unram u_w) := by
    intro g
    obtain ⟨q₃, hq₃⟩ := L₃.evalO.surjective (TcrisHom.map P_unram L₃.isoWitt.hom g)
    obtain ⟨t₃, rfl⟩ := Submodule.mkQ_surjective _ q₃
    refine ⟨TcrisHom.map P_unram L₂.isoWitt.inv (L₂.evalO (Submodule.mkQ _ (sec_T t₃))), ?_⟩
    have h1' : TcrisHom.map P_unram (U_ι.restrictScalars fInc hfInc hσSurj)
        (L₂.evalO (Submodule.mkQ _ (sec_T t₃))) = TcrisHom.map P_unram L₃.isoWitt.hom g :=
      (hU_ι (sec_T t₃)).trans ((congrArg (fun z => L₃.evalO (Submodule.mkQ _ z)) (hπ_sec t₃)).trans hq₃)
    ext x
    have hx := congrArg (fun F : TcrisHom _ P_unram => F.toLinearMap (L₃.isoWitt.inv.toLinearMap x)) h1'
    have hl2 : ∀ y, L₂.isoWitt.inv.toLinearMap (L₂.isoWitt.hom.toLinearMap y) = y := fun y =>
      congrArg (fun w : FLModule.Hom _ _ => w.toLinearMap y) L₂.isoWitt.inv_hom
    have hl3 : L₃.isoWitt.hom.toLinearMap (L₃.isoWitt.inv.toLinearMap x) = x :=
      congrArg (fun w : FLModule.Hom _ _ => w.toLinearMap x) L₃.isoWitt.hom_inv
    have hLHS : (L₂.evalO (Submodule.mkQ _ (sec_T t₃))).toLinearMap
        (L₂.isoWitt.inv.toLinearMap (L₂.isoWitt.hom.toLinearMap (U_ι.toLinearMap (L₃.isoWitt.inv.toLinearMap x)))) =
        (L₂.evalO (Submodule.mkQ _ (sec_T t₃))).toLinearMap (U_ι.toLinearMap (L₃.isoWitt.inv.toLinearMap x)) :=
      congrArg (L₂.evalO (Submodule.mkQ _ (sec_T t₃))).toLinearMap (hl2 _)
    have hRHS : g.toLinearMap (L₃.isoWitt.hom.toLinearMap (L₃.isoWitt.inv.toLinearMap x)) = g.toLinearMap x :=
      congrArg g.toLinearMap hl3
    exact hLHS.trans (hx.trans hRHS)
  have hT_exact : ∀ f, TcrisHom.map P_unram u_w f = 0 ↔ ∃ y, TcrisHom.map P_unram v_w y = f := by
    intro f
    obtain ⟨q₂, hq₂⟩ := L₂.evalO.surjective (TcrisHom.map P_unram L₂.isoWitt.hom f)
    obtain ⟨t₂, rfl⟩ := Submodule.mkQ_surjective _ q₂
    constructor
    · intro hf0
      have h30 : L₃.evalO (Submodule.mkQ _ (π_T t₂)) = 0 := by
        rw [← hU_ι t₂, hq₂]
        ext x
        have hx := congrArg (fun F : TcrisHom _ P_unram => F.toLinearMap (L₃.isoWitt.hom.toLinearMap x)) hf0
        have hl3 : L₃.isoWitt.inv.toLinearMap (L₃.isoWitt.hom.toLinearMap x) = x :=
          congrArg (fun w : FLModule.Hom _ _ => w.toLinearMap x) L₃.isoWitt.inv_hom
        have hLHS : f.toLinearMap (L₂.isoWitt.hom.toLinearMap (U_ι.toLinearMap (L₃.isoWitt.inv.toLinearMap (L₃.isoWitt.hom.toLinearMap x)))) =
            f.toLinearMap (L₂.isoWitt.hom.toLinearMap (U_ι.toLinearMap x)) :=
          congrArg (fun z => f.toLinearMap (L₂.isoWitt.hom.toLinearMap (U_ι.toLinearMap z))) hl3
        exact hLHS.symm.trans hx
      have hπ_mem : π_T t₂ ∈ Ideal.span {(p : O') ^ m} • (⊤ : Submodule O' T₃.Carrier) :=
        (Submodule.Quotient.mk_eq_zero _).mp (L₃.evalO.injective (h30.trans (map_zero L₃.evalO).symm))
      have hsec_mem : sec_T (π_T t₂) ∈ Ideal.span {(p : O') ^ m} • (⊤ : Submodule O' T₂.Carrier) :=
        Submodule.smul_induction_on hπ_mem
          (fun r hr t _ => by rw [map_smul]; exact Submodule.smul_mem_smul hr trivial)
          (fun _ _ h₁ h₂ => by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
      have hker : t₂ - sec_T (π_T t₂) ∈ LinearMap.range ι_T := by
        rw [← hexact_T, LinearMap.mem_ker, map_sub, hπ_sec, sub_self]
      rcases hker with ⟨t₁, ht₁⟩
      have hq_eq : Submodule.mkQ (Ideal.span {(p : O') ^ m} • (⊤ : Submodule O' T₂.Carrier)) (ι_T t₁) =
          Submodule.mkQ _ t₂ := by
        simp only [ht₁, map_sub, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hsec_mem, sub_zero]
      refine ⟨TcrisHom.map P_unram L₁.isoWitt.inv (L₁.evalO (Submodule.mkQ _ t₁)), ?_⟩
      have h1' : TcrisHom.map P_unram (U_π.restrictScalars fInc hfInc hσSurj)
          (L₁.evalO (Submodule.mkQ _ t₁)) = TcrisHom.map P_unram L₂.isoWitt.hom f :=
        (hU_π t₁).trans ((congrArg L₂.evalO hq_eq).trans hq₂)
      ext x
      have hx := congrArg (fun F : TcrisHom _ P_unram => F.toLinearMap (L₂.isoWitt.inv.toLinearMap x)) h1'
      have hl1 : ∀ y, L₁.isoWitt.inv.toLinearMap (L₁.isoWitt.hom.toLinearMap y) = y := fun y =>
        congrArg (fun w : FLModule.Hom _ _ => w.toLinearMap y) L₁.isoWitt.inv_hom
      have hl2 : L₂.isoWitt.hom.toLinearMap (L₂.isoWitt.inv.toLinearMap x) = x :=
        congrArg (fun w : FLModule.Hom _ _ => w.toLinearMap x) L₂.isoWitt.hom_inv
      have hLHS : (L₁.evalO (Submodule.mkQ _ t₁)).toLinearMap
          (L₁.isoWitt.inv.toLinearMap (L₁.isoWitt.hom.toLinearMap (U_π.toLinearMap (L₂.isoWitt.inv.toLinearMap x)))) =
          (L₁.evalO (Submodule.mkQ _ t₁)).toLinearMap (U_π.toLinearMap (L₂.isoWitt.inv.toLinearMap x)) :=
        congrArg (L₁.evalO (Submodule.mkQ _ t₁)).toLinearMap (hl1 _)
      have hRHS : f.toLinearMap (L₂.isoWitt.hom.toLinearMap (L₂.isoWitt.inv.toLinearMap x)) = f.toLinearMap x :=
        congrArg f.toLinearMap hl2
      exact hLHS.trans (hx.trans hRHS)
    · rintro ⟨y, rfl⟩
      obtain ⟨q₁, hq₁⟩ := L₁.evalO.surjective (TcrisHom.map P_unram L₁.isoWitt.hom y)
      obtain ⟨t₁, rfl⟩ := Submodule.mkQ_surjective _ q₁
      have hπ0 : π_T (ι_T t₁) = 0 := LinearMap.mem_ker.mp (hexact_T.symm ▸ ⟨t₁, rfl⟩)
      have hcomp : TcrisHom.map P_unram (U_ι.restrictScalars fInc hfInc hσSurj)
          (TcrisHom.map P_unram (U_π.restrictScalars fInc hfInc hσSurj) (TcrisHom.map P_unram L₁.isoWitt.hom y)) = 0 := by
        rw [← hq₁, hU_π t₁, hU_ι (ι_T t₁), hπ0, map_zero, map_zero]
      ext x
      have hx := congrArg (fun F : TcrisHom _ P_unram => F.toLinearMap (L₃.isoWitt.inv.toLinearMap x)) hcomp
      have hl2 : ∀ z, L₂.isoWitt.inv.toLinearMap (L₂.isoWitt.hom.toLinearMap z) = z := fun z =>
        congrArg (fun w : FLModule.Hom _ _ => w.toLinearMap z) L₂.isoWitt.inv_hom
      have hLHS : y.toLinearMap (L₁.isoWitt.hom.toLinearMap (U_π.toLinearMap
          (L₂.isoWitt.inv.toLinearMap (L₂.isoWitt.hom.toLinearMap (U_ι.toLinearMap (L₃.isoWitt.inv.toLinearMap x)))))) =
          y.toLinearMap (L₁.isoWitt.hom.toLinearMap (U_π.toLinearMap (U_ι.toLinearMap (L₃.isoWitt.inv.toLinearMap x)))) :=
        congrArg (fun z => y.toLinearMap (L₁.isoWitt.hom.toLinearMap (U_π.toLinearMap z))) (hl2 _)
      exact hLHS.trans hx
  obtain ⟨hu_inj, hv_surj, hex_w, hstrict_ι, hstrict_π⟩ :=
    hexact_reflect u_w v_w hT_v_inj hT_u_surj hT_exact
  -- Transport `inj, surj, exact, strict_ι, strict_π` from `(u_w, v_w)` back to `(U_ι, U_π)` via `isoWitt`.
  have hL1_inv_hom : ∀ x : (L₁.M_unram.toWittFL p k m O'_m hperf).Carrier,
      L₁.isoWitt.inv.toLinearMap (L₁.isoWitt.hom.toLinearMap x) = x :=
    fun x => congrArg (fun w : FLModule.Hom (L₁.M_unram.toWittFL p k m O'_m hperf) _ => w.toLinearMap x) L₁.isoWitt.inv_hom
  have hL2_inv_hom : ∀ x : (L₂.M_unram.toWittFL p k m O'_m hperf).Carrier,
      L₂.isoWitt.inv.toLinearMap (L₂.isoWitt.hom.toLinearMap x) = x :=
    fun x => congrArg (fun w : FLModule.Hom (L₂.M_unram.toWittFL p k m O'_m hperf) _ => w.toLinearMap x) L₂.isoWitt.inv_hom
  have hL3_inv_hom : ∀ x : (L₃.M_unram.toWittFL p k m O'_m hperf).Carrier,
      L₃.isoWitt.inv.toLinearMap (L₃.isoWitt.hom.toLinearMap x) = x :=
    fun x => congrArg (fun w : FLModule.Hom (L₃.M_unram.toWittFL p k m O'_m hperf) _ => w.toLinearMap x) L₃.isoWitt.inv_hom
  have hL2_hom_inv : ∀ x : M₂.Carrier, L₂.isoWitt.hom.toLinearMap (L₂.isoWitt.inv.toLinearMap x) = x :=
    fun x => congrArg (fun w : FLModule.Hom M₂ M₂ => w.toLinearMap x) L₂.isoWitt.hom_inv
  have hL3_hom_inv : ∀ x : M₃.Carrier, L₃.isoWitt.hom.toLinearMap (L₃.isoWitt.inv.toLinearMap x) = x :=
    fun x => congrArg (fun w : FLModule.Hom M₃ M₃ => w.toLinearMap x) L₃.isoWitt.hom_inv
  have hU_ι_eq : ∀ x : L₃.M_unram.Carrier,
      L₂.isoWitt.hom.toLinearMap (U_ι.toLinearMap x) = u_w.toLinearMap (L₃.isoWitt.hom.toLinearMap x) := fun x =>
    congrArg (fun z => L₂.isoWitt.hom.toLinearMap (U_ι.toLinearMap z)) (hL3_inv_hom x).symm
  have hU_π_eq : ∀ x : L₂.M_unram.Carrier,
      L₁.isoWitt.hom.toLinearMap (U_π.toLinearMap x) = v_w.toLinearMap (L₂.isoWitt.hom.toLinearMap x) := fun x =>
    congrArg (fun z => L₁.isoWitt.hom.toLinearMap (U_π.toLinearMap z)) (hL2_inv_hom x).symm
  exact
    { ι := U_ι
      π := U_π
      inj := fun x₁ x₂ h => L₃.isoWitt.hom_bijective.1 (hu_inj (by
        rw [← hU_ι_eq x₁, ← hU_ι_eq x₂, h]))
      surj := fun y => by
        obtain ⟨z, hz⟩ := hv_surj (L₁.isoWitt.hom.toLinearMap y)
        refine ⟨L₂.isoWitt.inv.toLinearMap z, L₁.isoWitt.hom_bijective.1 ?_⟩
        exact (hU_π_eq _).trans ((congrArg v_w.toLinearMap (hL2_hom_inv z)).trans hz)
      exact := by
        ext x
        simp only [LinearMap.mem_range, LinearMap.mem_ker]
        constructor
        · rintro ⟨a, rfl⟩
          apply L₁.isoWitt.hom_bijective.1
          have h0 : L₁.isoWitt.hom.toLinearMap (0 : L₁.M_unram.Carrier) = 0 := map_zero L₁.isoWitt.hom.toLinearMap
          rw [h0, hU_π_eq, hU_ι_eq]
          exact LinearMap.mem_ker.mp (hex_w ▸ ⟨L₃.isoWitt.hom.toLinearMap a, rfl⟩)
        · intro hx
          have hx' : L₂.isoWitt.hom.toLinearMap x ∈ LinearMap.range u_w.toLinearMap := by
            rw [hex_w, LinearMap.mem_ker, ← hU_π_eq x, hx]
            exact map_zero L₁.isoWitt.hom.toLinearMap
          rcases hx' with ⟨a, ha⟩
          refine ⟨L₃.isoWitt.inv.toLinearMap a, L₂.isoWitt.hom_bijective.1 ?_⟩
          exact (hU_ι_eq _).trans ((congrArg u_w.toLinearMap (hL3_hom_inv a)).trans ha)
      strict_ι := fun i => by
        ext x
        simp only [Submodule.mem_map, Submodule.mem_inf, LinearMap.mem_range]
        constructor
        · rintro ⟨a, ha, rfl⟩
          exact ⟨U_ι.map_fil i ⟨a, ha, rfl⟩, ⟨a, rfl⟩⟩
        · rintro ⟨hx2, ⟨a, rfl⟩⟩
          have h2 : u_w.toLinearMap (L₃.isoWitt.hom.toLinearMap a) ∈
              M₂.fil i ⊓ LinearMap.range u_w.toLinearMap := by
            refine ⟨?_, ⟨L₃.isoWitt.hom.toLinearMap a, rfl⟩⟩
            rw [← hU_ι_eq a]
            exact L₂.isoWitt.hom.map_fil i ⟨U_ι.toLinearMap a, hx2, rfl⟩
          rw [← hstrict_ι i] at h2
          rcases h2 with ⟨b, hb, hbeq⟩
          have ha_eq : L₃.isoWitt.hom.toLinearMap a = b := hu_inj hbeq.symm
          have ha_fil : a ∈ L₃.M_unram.fil i := by
            have hinv : L₃.isoWitt.inv.toLinearMap b ∈ L₃.M_unram.fil i := L₃.isoWitt.inv.map_fil i ⟨b, hb, rfl⟩
            rwa [← ha_eq, hL3_inv_hom a] at hinv
          exact ⟨a, ha_fil, rfl⟩
      strict_π := fun i => by
        ext y
        simp only [Submodule.mem_map]
        have h1 : y ∈ L₁.M_unram.fil i ↔ L₁.isoWitt.hom.toLinearMap y ∈ M₁.fil i :=
          ⟨fun hy => L₁.isoWitt.hom.map_fil i ⟨y, hy, rfl⟩,
           fun hy => by
             have h' : L₁.isoWitt.inv.toLinearMap (L₁.isoWitt.hom.toLinearMap y) ∈ L₁.M_unram.fil i :=
               L₁.isoWitt.inv.map_fil i ⟨L₁.isoWitt.hom.toLinearMap y, hy, rfl⟩
             rwa [hL1_inv_hom y] at h'⟩
        rw [h1, ← hstrict_π i]
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨L₂.isoWitt.hom.toLinearMap x, L₂.isoWitt.hom.map_fil i ⟨x, hx, rfl⟩, (hU_π_eq x).symm⟩
        · rintro ⟨z, hz, hzy⟩
          refine ⟨L₂.isoWitt.inv.toLinearMap z, L₂.isoWitt.inv.map_fil i ⟨z, hz, rfl⟩,
            L₁.isoWitt.hom_bijective.1 ?_⟩
          exact (hU_π_eq _).trans ((congrArg v_w.toLinearMap (hL2_hom_inv z)).trans hzy) }

/-- Helper: build `FLModule.StrictShortExact` on three `LiftedUnramFLModule`s from `data.exact_reflect`
and a split exact sequence `0 → T₁ --ι--> T₂ --π--> T₃ → 0` of `GalLattice O' Γ`s. -/
private def buildStrictShortExactUnram
    {hp5 : 5 ≤ p}
    {Γ : Type} [Group Γ] [OverGp Γ p]
    {k : Type} [Field k] [Fintype k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    (ι_k : k →+* OFlat (p := p))
    (hfix : ∀ (g : Γ) (a : k), toGp g • ι_k a = ι_k a)
    (hψ_K0 : ∀ g : Gp p, (∀ a : k, g • ι_k a = ι_k a) → g ∈ Set.range (toGp : Γ → Gp p))
    (data : UnramFLIntegralComparisonData p hp5 Γ k hperf ι_k hfix hψ_K0)
    {O' : CoeffRing p} {T₁ T₂ T₃ : GalLattice O' Γ}
    {h₁ : IsCrystalline (overZp T₁.ρ)}
    {h₂ : IsCrystalline (overZp T₂.ρ)}
    {h₃ : IsCrystalline (overZp T₃.ρ)}
    {hw₁ : ∀ u : ℤ, jump (overZp T₁.ρ) (Algebra.ofId ℤ_[p] ℂ_[p]) u ≠ 0 →
      -((p - 2 : ℕ) : ℤ) ≤ u ∧ u ≤ 0}
    {hw₂ : ∀ u : ℤ, jump (overZp T₂.ρ) (Algebra.ofId ℤ_[p] ℂ_[p]) u ≠ 0 →
      -((p - 2 : ℕ) : ℤ) ≤ u ∧ u ≤ 0}
    {hw₃ : ∀ u : ℤ, jump (overZp T₃.ρ) (Algebra.ofId ℤ_[p] ℂ_[p]) u ≠ 0 →
      -((p - 2 : ℕ) : ℤ) ≤ u ∧ u ≤ 0}
    (m : ℕ)
    (L₁ : LiftedUnramFLModule (p := p) hperf (AcrisModUnramTarget (p := p) ι_k m toGp hfix) T₁
      (data.M T₁.Carrier (overZp T₁.ρ) h₁ hw₁ m))
    (L₂ : LiftedUnramFLModule (p := p) hperf (AcrisModUnramTarget (p := p) ι_k m toGp hfix) T₂
      (data.M T₂.Carrier (overZp T₂.ρ) h₂ hw₂ m))
    (L₃ : LiftedUnramFLModule (p := p) hperf (AcrisModUnramTarget (p := p) ι_k m toGp hfix) T₃
      (data.M T₃.Carrier (overZp T₃.ρ) h₃ hw₃ m))
    (ι_T : T₁.Carrier →ₗ[O'] T₂.Carrier) (π_T : T₂.Carrier →ₗ[O'] T₃.Carrier)
    (sec_T : T₃.Carrier →ₗ[O'] T₂.Carrier)
    (hι_inj : Function.Injective ι_T)
    (hπ_sec : ∀ t₃, π_T (sec_T t₃) = t₃)
    (hexact_T : LinearMap.ker π_T = LinearMap.range ι_T)
    (U_ι : FLModule.Hom L₃.M_unram L₂.M_unram)
    (U_π : FLModule.Hom L₂.M_unram L₁.M_unram)
    (hU_ι : ∀ t₂ : T₂.Carrier,
      TcrisHom.map (AcrisModUnramTarget (p := p) ι_k m toGp hfix)
        (U_ι.restrictScalars
          (@UnramCoeffRing.includeLeft p ⟨hp.out⟩ k _ m ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m}) _ _)
          (@UnramCoeffRing.frob_includeLeft p ⟨hp.out⟩ k _ _ m ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m}) _ _)
          (@UnramCoeffRing.frob_surjective p ⟨hp.out⟩ k _ _ m ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m}) _ _ hperf))
        (L₂.evalO (Submodule.mkQ _ t₂)) = L₃.evalO (Submodule.mkQ _ (π_T t₂)))
    (hU_π : ∀ t₁ : T₁.Carrier,
      TcrisHom.map (AcrisModUnramTarget (p := p) ι_k m toGp hfix)
        (U_π.restrictScalars
          (@UnramCoeffRing.includeLeft p ⟨hp.out⟩ k _ m ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m}) _ _)
          (@UnramCoeffRing.frob_includeLeft p ⟨hp.out⟩ k _ _ m ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m}) _ _)
          (@UnramCoeffRing.frob_surjective p ⟨hp.out⟩ k _ _ m ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m}) _ _ hperf))
        (L₁.evalO (Submodule.mkQ _ t₁)) = L₂.evalO (Submodule.mkQ _ (ι_T t₁))) :
    FLModule.StrictShortExact L₃.M_unram L₂.M_unram L₁.M_unram :=
  buildStrictShortExactUnram_of_target hperf (AcrisModUnramTarget (p := p) ι_k m toGp hfix)
    L₁ L₂ L₃ (fun u v h1 h2 h3 => data.exact_reflect m u v h1 h2 h3)
    ι_T π_T sec_T hι_inj hπ_sec hexact_T U_ι U_π hU_ι hU_π

/-- Fast abstract-ring unit cancellation mod `I` (avoids unfolding `CoeffRing`). -/
private lemma twist_evalO_unsmul {R : Type*} [CommRing R] (I : Ideal R)
    {M : Type*} [AddCommGroup M] [Module R M]
    {N : Type*} [AddCommGroup N] [Module (R ⧸ I) N]
    (e : (M ⧸ (I • (⊤ : Submodule R M))) ≃ₗ[R ⧸ I] N)
    (u : Rˣ) (a : N) (x : M)
    (heq : a = e (Submodule.mkQ (I • (⊤ : Submodule R M)) ((u : R) • x))) :
    Ideal.Quotient.mk I ((u⁻¹ : Rˣ) : R) • a = e (Submodule.mkQ (I • (⊤ : Submodule R M)) x) := by
  have hmk : Submodule.mkQ (I • (⊤ : Submodule R M)) ((u : R) • x) =
      Ideal.Quotient.mk I (u : R) • Submodule.mkQ (I • (⊤ : Submodule R M)) x := rfl
  rw [heq, hmk, map_smul, smul_smul, ← map_mul, Units.inv_mul, map_one, one_smul]

/-- Fast abstract-ring `evalO` scalar equivariance (avoids unfolding `CoeffRing`). -/
private lemma twist_evalO_smul {R : Type*} [CommRing R] (I : Ideal R)
    {M : Type*} [AddCommGroup M] [Module R M]
    {N : Type*} [AddCommGroup N] [Module (R ⧸ I) N]
    (e : (M ⧸ (I • (⊤ : Submodule R M))) ≃ₗ[R ⧸ I] N)
    (r : R) (a : N) (x : M)
    (heq : a = e (Submodule.mkQ (I • (⊤ : Submodule R M)) (r • x))) :
    a = Ideal.Quotient.mk I r • e (Submodule.mkQ (I • (⊤ : Submodule R M)) x) := by
  have hmk : Submodule.mkQ (I • (⊤ : Submodule R M)) (r • x) =
      Ideal.Quotient.mk I r • Submodule.mkQ (I • (⊤ : Submodule R M)) x := rfl
  rw [heq, hmk, map_smul]

/-- Fast abstract-ring transport of faithfulness and fullness along `FLModule.Iso`. -/
private lemma tcrisHom_faithful_full_of_iso
    {R : Type} [CommRing R] {σ : R →+* R} {p : ℕ} {Γ : Type} [Group Γ]
    (P : FLPeriodTarget R σ p Γ)
    {M₁ M₂ N₁ N₂ : FLModule.{0, 0} R σ p}
    (iso₁ : FLModule.Iso M₁ N₁) (iso₂ : FLModule.Iso M₂ N₂)
    (hfaith : Function.Injective (TcrisHom.map P (M := N₁) (N := N₂)))
    (hfull : ∀ α : TcrisHom N₂ P →+ TcrisHom N₁ P,
      (∀ (g : Γ) (t), α (TcrisHom.galAction N₂ P g t) = TcrisHom.galAction N₁ P g (α t)) →
      ∃ u : FLModule.Hom N₁ N₂, TcrisHom.map P u = α) :
    Function.Injective (TcrisHom.map P (M := M₁) (N := M₂)) ∧
    (∀ α : TcrisHom M₂ P →+ TcrisHom M₁ P,
      (∀ (g : Γ) (t), α (TcrisHom.galAction M₂ P g t) = TcrisHom.galAction M₁ P g (α t)) →
      ∃ u : FLModule.Hom M₁ M₂, TcrisHom.map P u = α) := by
  have hl₁ : ∀ y : M₁.Carrier, iso₁.inv.toLinearMap (iso₁.hom.toLinearMap y) = y := fun y =>
    congrArg (fun w : FLModule.Hom M₁ M₁ => w.toLinearMap y) iso₁.inv_hom
  have hl₂ : ∀ z : M₂.Carrier, iso₂.inv.toLinearMap (iso₂.hom.toLinearMap z) = z := fun z =>
    congrArg (fun w : FLModule.Hom M₂ M₂ => w.toLinearMap z) iso₂.inv_hom
  refine ⟨?_, ?_⟩
  · intro u₁ u₂ hu
    have hconj := hfaith
      (a₁ := FLModule.Hom.comp iso₂.hom (FLModule.Hom.comp u₁ iso₁.inv))
      (a₂ := FLModule.Hom.comp iso₂.hom (FLModule.Hom.comp u₂ iso₁.inv))
      (by
        ext f x
        exact congrArg (fun F : _ →+ _ => (F (TcrisHom.map P iso₂.hom f)).toLinearMap
          (iso₁.inv.toLinearMap x)) hu)
    apply FLModule.Hom.ext; intro y
    have h2 := congrArg (fun w : FLModule.Hom N₁ N₂ => iso₂.inv.toLinearMap
      (w.toLinearMap (iso₁.hom.toLinearMap y))) hconj
    change iso₂.inv.toLinearMap (iso₂.hom.toLinearMap (u₁.toLinearMap (iso₁.inv.toLinearMap (iso₁.hom.toLinearMap y)))) =
      iso₂.inv.toLinearMap (iso₂.hom.toLinearMap (u₂.toLinearMap (iso₁.inv.toLinearMap (iso₁.hom.toLinearMap y)))) at h2
    rw [hl₂, hl₂, hl₁] at h2
    exact h2
  · intro α hαG
    let α' : TcrisHom N₂ P →+ TcrisHom N₁ P :=
      (TcrisHom.map P iso₁.inv).comp (α.comp (TcrisHom.map P iso₂.hom))
    have hα'G : ∀ g f, α' (TcrisHom.galAction N₂ P g f) = TcrisHom.galAction N₁ P g (α' f) := by
      intro g f
      dsimp only [α', AddMonoidHom.comp_apply]
      rw [TcrisHom.map_galAction, hαG, ← TcrisHom.map_galAction]
    obtain ⟨u', hu'⟩ := hfull α' hα'G
    refine ⟨FLModule.Hom.comp iso₂.inv (FLModule.Hom.comp u' iso₁.hom), ?_⟩
    ext f x
    have h1 := congrArg (fun F : _ →+ _ => (F (TcrisHom.map P iso₂.inv f)).toLinearMap
      (iso₁.hom.toLinearMap x)) hu'
    have hcomp1 : TcrisHom.map P iso₂.hom (TcrisHom.map P iso₂.inv f) = f := by
      ext z
      exact congrArg f.toLinearMap (hl₂ z)
    dsimp only [α', AddMonoidHom.comp_apply] at h1
    rw [hcomp1] at h1
    exact h1.trans (congrArg (α f).toLinearMap (hl₁ x))

/-! ### Construction of `RealizedTwistedExtensionY` & `RealizedTwistedExtensionXDualGeneral` -/

/-- **Construction of `RealizedTwistedExtensionY` from `UnramFLIntegralComparisonData`:**
Given `data : UnramFLIntegralComparisonData`, `Y : GalLattice O' Γ`, `y ∈ crysCocycles Y.ρ`, and
a crystalline twist character `χ_tw : Γ →* (O')ˣ` placing `O'(χ_tw)`, `Y(χ_tw)`, and `V_y(χ_tw)`
in `[-(p - 2), 0]`, constructs every field of `RealizedTwistedExtensionY` (including
`w₁_orig_coboundary`) with no further hypotheses. -/
def buildRealizedTwistedExtensionY
    {hp5 : 5 ≤ p}
    {Γ : Type} [Group Γ] [OverGp Γ p]
    {k : Type} [Field k] [Fintype k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p))
    (hfix : ∀ (g : Γ) (a : k), toGp g • ι a = ι a)
    (hψ_K0 : ∀ g : Gp p, (∀ a : k, g • ι a = ι a) → g ∈ Set.range (toGp : Γ → Gp p))
    (data : UnramFLIntegralComparisonData p hp5 Γ k hperf ι hfix hψ_K0)
    {O' : CoeffRing p} (Y : GalLattice O' Γ) (m : ℕ)
    {y : Γ → Y.Carrier} (hy : y ∈ crysCocycles Y.ρ)
    (χ_tw : Γ →* (O' : Type)ˣ)
    (hA_cris : IsCrystalline (overZp (charRep χ_tw)))
    (hB_cris : IsCrystalline (overZp (twistLattice Y χ_tw).ρ))
    (hE₁_cris : IsCrystalline (overZp (twistLattice (extLatticeY Y y hy) χ_tw).ρ))
    (hA_wt : ∀ u : ℤ, jump (overZp (charRep χ_tw)) (Algebra.ofId ℤ_[p] ℂ_[p]) u ≠ 0 →
      -((p - 2 : ℕ) : ℤ) ≤ u ∧ u ≤ 0)
    (hB_wt : ∀ u : ℤ, jump (overZp (twistLattice Y χ_tw).ρ) (Algebra.ofId ℤ_[p] ℂ_[p]) u ≠ 0 →
      -((p - 2 : ℕ) : ℤ) ≤ u ∧ u ≤ 0)
    (hE₁_wt : ∀ u : ℤ, jump (overZp (twistLattice (extLatticeY Y y hy) χ_tw).ρ)
      (Algebra.ofId ℤ_[p] ℂ_[p]) u ≠ 0 → -((p - 2 : ℕ) : ℤ) ≤ u ∧ u ≤ 0) :
    RealizedTwistedExtensionY.{0} (p := p) Y m y k hperf ι hfix χ_tw := by
  have : Fact p.Prime := ⟨hp.out⟩
  let O'_m := (O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m}
  let mkO : (O' : Type) →+* O'_m := Ideal.Quotient.mk (Ideal.span {(p : (O' : Type)) ^ m})
  let P_unram := AcrisModUnramTarget (p := p) ι m toGp hfix
  let T_A : GalLattice O' Γ := GalLattice.mk (O' : Type) (charRep χ_tw)
  let T_B : GalLattice O' Γ := twistLattice Y χ_tw
  let T_E₁ : GalLattice O' Γ := twistLattice (extLatticeY Y y hy) χ_tw
  let LA := liftCoeffActionToUnramFL hperf ι hfix hψ_K0 data T_A hA_cris hA_wt m
  let LB := liftCoeffActionToUnramFL hperf ι hfix hψ_K0 data T_B hB_cris hB_wt m
  let LE₁ := liftCoeffActionToUnramFL hperf ι hfix hψ_K0 data T_E₁ hE₁_cris hE₁_wt m
  -- Lift `snd : V_y(χ_tw) → O'(χ_tw)` to `U_ι : A → E₁` and `inl : Y(χ_tw) → V_y(χ_tw)` to `U_π : E₁ → B`.
  have hinl_gal : ∀ (g : Γ) (v : T_B.Carrier),
      extLatticeOfCocycle_inl Y y hy (T_B.ρ g v) = T_E₁.ρ g (extLatticeOfCocycle_inl Y y hy v) := by
    intro g v
    change ((χ_tw g : (O' : Type)) • Y.ρ g v, (0 : (O' : Type))) =
      (χ_tw g : (O' : Type)) • (Y.ρ g v + (0 : (O' : Type)) • y g, (0 : (O' : Type)))
    simp
  have hsnd_gal : ∀ (g : Γ) (z : T_E₁.Carrier),
      extLatticeOfCocycle_snd Y y hy (T_E₁.ρ g z) = T_A.ρ g (extLatticeOfCocycle_snd Y y hy z) := by
    rintro g ⟨v, o⟩
    change (χ_tw g : (O' : Type)) * o = (χ_tw g : (O' : Type)) * o
    rfl
  have hU_ι_ex := liftUnramFLHom_of_liftedModules hperf ι hfix hψ_K0 data m LE₁ LA
    (extLatticeOfCocycle_snd Y y hy) hsnd_gal
  have hU_π_ex := liftUnramFLHom_of_liftedModules hperf ι hfix hψ_K0 data m LB LE₁
    (extLatticeOfCocycle_inl Y y hy) hinl_gal
  let U_ι := hU_ι_ex.choose
  let U_π := hU_π_ex.choose
  have hU_ι := hU_ι_ex.choose_spec
  have hU_π := hU_π_ex.choose_spec
  let sec_Y : T_A.Carrier →ₗ[O'] T_E₁.Carrier := LinearMap.inr O' Y.Carrier (O' : Type)
  let S₁ : FLModule.StrictShortExact LA.M_unram LE₁.M_unram LB.M_unram :=
    buildStrictShortExactUnram hperf ι hfix hψ_K0 data m LB LE₁ LA
      (extLatticeOfCocycle_inl Y y hy) (extLatticeOfCocycle_snd Y y hy) sec_Y
      (extLatticeOfCocycle_inl_injective Y y hy) (fun _ => rfl) (extLatticeOfCocycle_exact Y y hy)
      U_ι U_π hU_ι hU_π
  have hfinA : Module.Finite (WittMod p k m) (LA.M_unram.toWittFL p k m O'_m hperf).Carrier := by
    haveI := data.hfin T_A.Carrier (overZp T_A.ρ) hA_cris hA_wt m
    exact Module.Finite.equiv LA.isoWitt.toLinearEquiv'.symm
  have hfinB : Module.Finite (WittMod p k m) (LB.M_unram.toWittFL p k m O'_m hperf).Carrier := by
    haveI := data.hfin T_B.Carrier (overZp T_B.ρ) hB_cris hB_wt m
    exact Module.Finite.equiv LB.isoWitt.toLinearEquiv'.symm
  letI modB : Module O'_m (TcrisHom (LB.M_unram.toWittFL p k m O'_m hperf) P_unram) :=
    TcrisHom.moduleCoeffWitt p k m O'_m hperf LB.M_unram P_unram
  letI modE₁ : Module O'_m (TcrisHom (LE₁.M_unram.toWittFL p k m O'_m hperf) P_unram) :=
    TcrisHom.moduleCoeffWitt p k m O'_m hperf LE₁.M_unram P_unram
  let w₁_orig : TcrisHom (LE₁.M_unram.toWittFL p k m O'_m hperf) P_unram :=
    LE₁.evalO (Submodule.mkQ _ ((0 : Y.Carrier), (1 : (O' : Type))))
  exact
    { A := LA.M_unram
      E₁ := LE₁.M_unram
      B := LB.M_unram
      S₁ := S₁
      hfinA := hfinA
      hfinB := hfinB
      eB := LB.evalO
      eB_equivariant := fun g b =>
        twist_evalO_smul (Ideal.span {(p : (O' : Type)) ^ m}) LB.evalO (χ_tw g : (O' : Type)) _ (Y.ρ g b)
          (LB.evalO_equivariant g b)
      w₁_orig := w₁_orig
      w₁_orig_coboundary := fun g => by
        dsimp only [w₁_orig]
        have hact : T_E₁.ρ g ((0 : Y.Carrier), (1 : (O' : Type))) =
            (χ_tw g : (O' : Type)) • (y g, (1 : (O' : Type))) := by
          change (χ_tw g : (O' : Type)) • (Y.ρ g 0 + (1 : (O' : Type)) • y g, (1 : (O' : Type))) = _
          simp
        have h1 := twist_evalO_unsmul (Ideal.span {(p : (O' : Type)) ^ m}) LE₁.evalO (χ_tw g)
          (TcrisHom.galAction _ P_unram g (LE₁.evalO (Submodule.mkQ _ ((0 : Y.Carrier), (1 : (O' : Type))))))
          (y g, (1 : (O' : Type)))
          ((LE₁.evalO_equivariant g ((0 : Y.Carrier), (1 : (O' : Type)))).trans
            (congrArg (fun z => LE₁.evalO (Submodule.mkQ _ z)) hact))
        have hsub : ((y g, (1 : (O' : Type))) : T_E₁.Carrier) - ((0 : Y.Carrier), (1 : (O' : Type))) =
            extLatticeOfCocycle_inl Y y hy (y g) := by
          ext <;> simp [extLatticeOfCocycle_inl]
        have h2 : mkO (χ_tw⁻¹ g : (O' : Type)) •
              TcrisHom.galAction _ P_unram g (LE₁.evalO (Submodule.mkQ _ ((0 : Y.Carrier), (1 : (O' : Type))))) -
              LE₁.evalO (Submodule.mkQ _ ((0 : Y.Carrier), (1 : (O' : Type)))) =
            LE₁.evalO (Submodule.mkQ _ (extLatticeOfCocycle_inl Y y hy (y g))) :=
          (congrArg (· - _) h1).trans (by rw [← map_sub, ← map_sub, hsub])
        exact h2.trans (hU_π (y g)).symm }

/-- General (rank-1-dévissage-free) FL realization of the twisted dual extension
`0 → O'(1)(χ_tw) → V_x^∨(1)(χ_tw) → L^∨(1)(χ_tw) → 0`. Identical to `RealizedTwistedExtensionXDual`
except `hC_dev : HasRankOneUnitDevissage` (which fails for `f ≥ 2`, non-constant `ε`) is replaced by
general surjectivity `hC_surj` of `T_cris^*(S.ι)` on strict short exact sequences with quotient
`C.toWittFL`. -/
structure RealizedTwistedExtensionXDualGeneral
    {Γ : Type} [Group Γ] [OverGp Γ p]
    {O' : Type} [CommRing O'] [Algebra ℤ_[p] O']
    (L : GalLattice O' Γ) (m : ℕ)
    [Algebra (ZMod (p ^ m)) (O' ⧸ Ideal.span {(p : O') ^ m})]
    (x : Γ → L.Carrier)
    (k : Type) [CommRing k] [CharP k p]
    (hperf : Function.Surjective (frobenius k p))
    (P : FLPeriodTarget (@WittMod p ⟨hp.out⟩ k _ m) (@WittMod.frob p ⟨hp.out⟩ k _ _ m) p Γ)
    (χ_tw : Γ →* O'ˣ) where
  L_fl : FLModule.{0, 0}
    (@UnramCoeffRing p ⟨hp.out⟩ k _ m (O' ⧸ Ideal.span {(p : O') ^ m}) _ _)
    (@UnramCoeffRing.frob p ⟨hp.out⟩ k _ _ m (O' ⧸ Ideal.span {(p : O') ^ m}) _ _) p
  E₂ : FLModule.{0, 0}
    (@UnramCoeffRing p ⟨hp.out⟩ k _ m (O' ⧸ Ideal.span {(p : O') ^ m}) _ _)
    (@UnramCoeffRing.frob p ⟨hp.out⟩ k _ _ m (O' ⧸ Ideal.span {(p : O') ^ m}) _ _) p
  C : FLModule.{0, 0}
    (@UnramCoeffRing p ⟨hp.out⟩ k _ m (O' ⧸ Ideal.span {(p : O') ^ m}) _ _)
    (@UnramCoeffRing.frob p ⟨hp.out⟩ k _ _ m (O' ⧸ Ideal.span {(p : O') ^ m}) _ _) p
  S₂ : FLModule.StrictShortExact L_fl E₂ C
  hprojL : ∀ i : ℕ, i < p - 1 →
    Module.Projective
      (@UnramCoeffRing p ⟨hp.out⟩ k _ m (O' ⧸ Ideal.span {(p : O') ^ m}) _ _)
      (L_fl.gr i)
  hprojC : ∀ i : ℕ, i < p - 1 →
    Module.Projective
      (@UnramCoeffRing p ⟨hp.out⟩ k _ m (O' ⧸ Ideal.span {(p : O') ^ m}) _ _)
      (C.gr i)
  hfinL : Module.Finite (@WittMod p ⟨hp.out⟩ k _ m)
    (@FLModule.toWittFL p ⟨hp.out⟩ k _ _ m (O' ⧸ Ideal.span {(p : O') ^ m}) _ _ hperf L_fl).Carrier
  hfinC : Module.Finite (@WittMod p ⟨hp.out⟩ k _ m)
    (@FLModule.toWittFL p ⟨hp.out⟩ k _ _ m (O' ⧸ Ideal.span {(p : O') ^ m}) _ _ hperf C).Carrier
  hC_surj : ∀ {A E : FLModule.{0, 0} (@WittMod p ⟨hp.out⟩ k _ m) (@WittMod.frob p ⟨hp.out⟩ k _ _ m) p}
    [Module.Finite (@WittMod p ⟨hp.out⟩ k _ m) A.Carrier]
    (S : FLModule.StrictShortExact A E
      (@FLModule.toWittFL p ⟨hp.out⟩ k _ _ m (O' ⧸ Ideal.span {(p : O') ^ m}) _ _ hperf C)),
    Function.Surjective (TcrisHom.map P S.ι)
  eL :
    letI : Module (O' ⧸ Ideal.span {(p : O') ^ m})
      (TcrisHom (@FLModule.toWittFL p ⟨hp.out⟩ k _ _ m (O' ⧸ Ideal.span {(p : O') ^ m}) _ _ hperf L_fl) P) :=
      @TcrisHom.moduleCoeffWitt p ⟨hp.out⟩ k _ _ m (O' ⧸ Ideal.span {(p : O') ^ m}) _ _ Γ _ hperf L_fl P
    (L.tateDual.Carrier ⧸ (Ideal.span {(p : O') ^ m} • (⊤ : Submodule O' L.tateDual.Carrier)))
      ≃ₗ[O' ⧸ Ideal.span {(p : O') ^ m}]
    TcrisHom (@FLModule.toWittFL p ⟨hp.out⟩ k _ _ m (O' ⧸ Ideal.span {(p : O') ^ m}) _ _ hperf L_fl) P
  eL_equivariant : ∀ (g : Γ) (φ : L.tateDual.Carrier),
    letI : Module (O' ⧸ Ideal.span {(p : O') ^ m})
      (TcrisHom (@FLModule.toWittFL p ⟨hp.out⟩ k _ _ m (O' ⧸ Ideal.span {(p : O') ^ m}) _ _ hperf L_fl) P) :=
      @TcrisHom.moduleCoeffWitt p ⟨hp.out⟩ k _ _ m (O' ⧸ Ideal.span {(p : O') ^ m}) _ _ Γ _ hperf L_fl P
    TcrisHom.galAction _ P g (eL (Submodule.mkQ _ φ)) =
      Ideal.Quotient.mk (Ideal.span {(p : O') ^ m}) (χ_tw g : O') •
        eL (Submodule.mkQ _ (L.tateDual.ρ g φ))
  eC :
    letI : Module (O' ⧸ Ideal.span {(p : O') ^ m})
      (TcrisHom (@FLModule.toWittFL p ⟨hp.out⟩ k _ _ m (O' ⧸ Ideal.span {(p : O') ^ m}) _ _ hperf C) P) :=
      @TcrisHom.moduleCoeffWitt p ⟨hp.out⟩ k _ _ m (O' ⧸ Ideal.span {(p : O') ^ m}) _ _ Γ _ hperf C P
    (O' ⧸ Ideal.span {(p : O') ^ m})
      ≃ₗ[O' ⧸ Ideal.span {(p : O') ^ m}]
    TcrisHom (@FLModule.toWittFL p ⟨hp.out⟩ k _ _ m (O' ⧸ Ideal.span {(p : O') ^ m}) _ _ hperf C) P
  eC_equivariant : ∀ (g : Γ) (a : O' ⧸ Ideal.span {(p : O') ^ m}),
    TcrisHom.galAction _ P g (eC a) =
      eC ((cyclotomicGp (toGp g)).val •
        (Ideal.Quotient.mk (Ideal.span {(p : O') ^ m}) (χ_tw g : O') * a))
  sE₂_dual : (L.tateDual.Carrier ⧸ (Ideal.span {(p : O') ^ m} • (⊤ : Submodule O' L.tateDual.Carrier))) →+
    TcrisHom (@FLModule.toWittFL p ⟨hp.out⟩ k _ _ m (O' ⧸ Ideal.span {(p : O') ^ m}) _ _ hperf E₂) P
  sE₂_dual_proj : ∀ q : L.tateDual.Carrier ⧸ (Ideal.span {(p : O') ^ m} • (⊤ : Submodule O' L.tateDual.Carrier)),
    TcrisHom.map P
      (S₂.ι.restrictScalars
        (@UnramCoeffRing.includeLeft p ⟨hp.out⟩ k _ m (O' ⧸ Ideal.span {(p : O') ^ m}) _ _)
        (@UnramCoeffRing.frob_includeLeft p ⟨hp.out⟩ k _ _ m (O' ⧸ Ideal.span {(p : O') ^ m}) _ _)
        (@UnramCoeffRing.frob_surjective p ⟨hp.out⟩ k _ _ m (O' ⧸ Ideal.span {(p : O') ^ m}) _ _ hperf))
      (sE₂_dual q) = eL q
  sE₂_dual_cocycle : ∀ (g : Γ) (φ : L.tateDual.Carrier),
    letI : Module (O' ⧸ Ideal.span {(p : O') ^ m})
      (TcrisHom (@FLModule.toWittFL p ⟨hp.out⟩ k _ _ m (O' ⧸ Ideal.span {(p : O') ^ m}) _ _ hperf E₂) P) :=
      @TcrisHom.moduleCoeffWitt p ⟨hp.out⟩ k _ _ m (O' ⧸ Ideal.span {(p : O') ^ m}) _ _ Γ _ hperf E₂ P
    Ideal.Quotient.mk (Ideal.span {(p : O') ^ m}) (χ_tw⁻¹ g : O') •
        TcrisHom.galAction _ P g (sE₂_dual (Submodule.mkQ _ φ)) -
      sE₂_dual (Submodule.mkQ _ (L.tateDual.ρ g φ)) =
        TcrisHom.map P
          (S₂.π.restrictScalars
            (@UnramCoeffRing.includeLeft p ⟨hp.out⟩ k _ m (O' ⧸ Ideal.span {(p : O') ^ m}) _ _)
            (@UnramCoeffRing.frob_includeLeft p ⟨hp.out⟩ k _ _ m (O' ⧸ Ideal.span {(p : O') ^ m}) _ _)
            (@UnramCoeffRing.frob_surjective p ⟨hp.out⟩ k _ _ m (O' ⧸ Ideal.span {(p : O') ^ m}) _ _ hperf))
          (eC (Ideal.Quotient.mk (Ideal.span {(p : O') ^ m}) ((L.tateDual.ρ g φ) (x g))))

/-- Abstract-ring equivalence `R ⧸ I ≃ₗ[R ⧸ I] R ⧸ (I • ⊤)` composed with negation
(kept over an abstract `R` to avoid unfolding `CoeffRing p` during `whnf`). -/
private def negQuotEquivTop {R : Type} [CommRing R] (I : Ideal R) :
    (R ⧸ I) ≃ₗ[R ⧸ I] (R ⧸ (I • (⊤ : Submodule R R))) :=
  have hI_top : I • (⊤ : Submodule R R) = I := by rw [smul_eq_mul, Ideal.mul_top]
  let eQuot : (R ⧸ I) ≃ₗ[R ⧸ I] (R ⧸ (I • (⊤ : Submodule R R))) :=
    { toFun := fun a => Submodule.Quotient.equiv _ _ (LinearEquiv.refl R R)
        (by rw [hI_top]; exact Submodule.map_id I) a
      invFun := fun b => (Submodule.Quotient.equiv _ _ (LinearEquiv.refl R R)
        (by rw [hI_top]; exact Submodule.map_id I)).symm b
      map_add' := fun a₁ a₂ => map_add _ a₁ a₂
      map_smul' := fun c a => by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
        exact map_smul _ r a
      left_inv := fun a => LinearEquiv.symm_apply_apply _ a
      right_inv := fun b => LinearEquiv.apply_symm_apply _ b }
  let negR : (R ⧸ I) ≃ₗ[R ⧸ I] (R ⧸ I) :=
    { toFun := fun a => -a
      invFun := fun a => -a
      map_add' := neg_add
      map_smul' := fun c a => (smul_neg c a).symm
      left_inv := neg_neg
      right_inv := neg_neg }
  negR.trans eQuot

/-- Abstract-ring lift of a linear map `f : M →ₗ[R] N` to `M ⧸ (I • ⊤) →ₗ[R] N ⧸ (I • ⊤)`. -/
private def liftModIdealTop {R : Type} [CommRing R] (I : Ideal R)
    {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) :
    (M ⧸ (I • (⊤ : Submodule R M))) →ₗ[R] (N ⧸ (I • (⊤ : Submodule R N))) :=
  Submodule.liftQ (I • (⊤ : Submodule R M))
    ((Submodule.mkQ (I • (⊤ : Submodule R N))).comp f)
    (by
      rw [Submodule.smul_le]
      intro r hr x _
      rw [LinearMap.mem_ker, LinearMap.comp_apply, map_smul, map_smul]
      exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.smul_mem_smul hr trivial))

set_option maxHeartbeats 1600000 in
/-- **Construction of `RealizedTwistedExtensionXDualGeneral` from `UnramFLIntegralComparisonData`:**
Given `data : UnramFLIntegralComparisonData`, `L : GalLattice O' Γ`, `x ∈ crysCocycles L.ρ`,
`ιW_k : WittVector p k →+* O'`, and a crystalline twist character `χ_tw : Γ →* (O')ˣ` placing
`O'(1)(χ_tw)`, `L^∨(1)(χ_tw)`, and `V_x^∨(1)(χ_tw)` in `[-(p - 2), 0]`, constructs every field of
`RealizedTwistedExtensionXDualGeneral` (including `hprojL`, `hprojC`, `hC_surj`, `sE₂_dual_proj`,
and `sE₂_dual_cocycle`) with no rank-1 dévissage hypotheses. -/
def buildRealizedTwistedExtensionXDual
    {hp5 : 5 ≤ p}
    {Γ : Type} [Group Γ] [OverGp Γ p]
    {k : Type} [Field k] [Fintype k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p))
    (hfix : ∀ (g : Γ) (a : k), toGp g • ι a = ι a)
    (hψ_K0 : ∀ g : Gp p, (∀ a : k, g • ι a = ι a) → g ∈ Set.range (toGp : Γ → Gp p))
    (data : UnramFLIntegralComparisonData p hp5 Γ k hperf ι hfix hψ_K0)
    {O' : CoeffRing p} (ιW_k : WittVector p k →+* (O' : Type))
    (L : GalLattice O' Γ) (m : ℕ)
    {x : Γ → L.Carrier} (hx : x ∈ crysCocycles L.ρ)
    (χ_tw : Γ →* (O' : Type)ˣ)
    (hC_cris : IsCrystalline (overZp (twistLattice (GalLattice.mk (O' : Type) (actionRep O' O' χ)) χ_tw).ρ))
    (hL_cris : IsCrystalline (overZp (twistLattice L.tateDual χ_tw).ρ))
    (hE₂_cris : IsCrystalline (overZp (twistLattice (extLatticeXDual L x hx) χ_tw).ρ))
    (hC_wt : ∀ u : ℤ, jump (overZp (twistLattice (GalLattice.mk (O' : Type) (actionRep O' O' χ)) χ_tw).ρ)
      (Algebra.ofId ℤ_[p] ℂ_[p]) u ≠ 0 → -((p - 2 : ℕ) : ℤ) ≤ u ∧ u ≤ 0)
    (hL_wt : ∀ u : ℤ, jump (overZp (twistLattice L.tateDual χ_tw).ρ)
      (Algebra.ofId ℤ_[p] ℂ_[p]) u ≠ 0 → -((p - 2 : ℕ) : ℤ) ≤ u ∧ u ≤ 0)
    (hE₂_wt : ∀ u : ℤ, jump (overZp (twistLattice (extLatticeXDual L x hx) χ_tw).ρ)
      (Algebra.ofId ℤ_[p] ℂ_[p]) u ≠ 0 → -((p - 2 : ℕ) : ℤ) ≤ u ∧ u ≤ 0) :
    RealizedTwistedExtensionXDualGeneral (p := p) L m x k hperf
      (AcrisModUnramTarget (p := p) ι m toGp hfix) χ_tw := by
  have : Fact p.Prime := ⟨hp.out⟩
  let O'_m := (O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m}
  let mkO : (O' : Type) →+* O'_m := Ideal.Quotient.mk (Ideal.span {(p : (O' : Type)) ^ m})
  let P_unram := AcrisModUnramTarget (p := p) ι m toGp hfix
  let ψ_C : Γ →* (O' : Type)ˣ :=
    (Units.map (algebraMap ℤ_[p] (O' : Type)).toMonoidHom).comp (χ (Γ := Γ)) * χ_tw
  have hρC_eq : (twistLattice (GalLattice.mk (O' : Type) (actionRep O' O' χ)) χ_tw).ρ = charRep ψ_C := by
    apply MonoidHom.ext; intro g
    apply LinearMap.ext; intro a
    change (χ_tw g : (O' : Type)) * ((χ g : ℤ_[p]) • a) =
      (algebraMap ℤ_[p] (O' : Type) (χ g : ℤ_[p]) * (χ_tw g : (O' : Type))) * a
    rw [Algebra.smul_def]; ring
  let T_C : GalLattice O' Γ := GalLattice.mk (O' : Type) (charRep ψ_C)
  let T_L : GalLattice O' Γ := twistLattice L.tateDual χ_tw
  let T_E₂ : GalLattice O' Γ := twistLattice (extLatticeXDual L x hx) χ_tw
  have hC_cris' : IsCrystalline (overZp T_C.ρ) := by
    change IsCrystalline (overZp (charRep ψ_C)); rw [← hρC_eq]; exact hC_cris
  have hC_wt' : ∀ u : ℤ, jump (overZp T_C.ρ) (Algebra.ofId ℤ_[p] ℂ_[p]) u ≠ 0 →
      -((p - 2 : ℕ) : ℤ) ≤ u ∧ u ≤ 0 := by
    intro u hu
    change jump (overZp (charRep ψ_C)) _ u ≠ 0 at hu
    rw [← hρC_eq] at hu
    exact hC_wt u hu
  let LC := liftCoeffActionToUnramFL hperf ι hfix hψ_K0 data T_C hC_cris' hC_wt' m
  let LL := liftCoeffActionToUnramFL hperf ι hfix hψ_K0 data T_L hL_cris hL_wt m
  let LE₂ := liftCoeffActionToUnramFL hperf ι hfix hψ_K0 data T_E₂ hE₂_cris hE₂_wt m
  -- Equivariance of `ι : O'(1)(χ_tw) ↪ V_x^∨(1)(χ_tw)` and `π : V_x^∨(1)(χ_tw) ↠ L^∨(1)(χ_tw)`.
  have hι_gal : ∀ (g : Γ) (o : T_C.Carrier),
      tateDualExtOfCocycle_ι L x hx (T_C.ρ g o) = T_E₂.ρ g (tateDualExtOfCocycle_ι L x hx o) := by
    intro g o
    have h1 : T_C.ρ g o = (χ_tw g : (O' : Type)) • (actionRep O' O' χ g o) := by
      change (algebraMap ℤ_[p] (O' : Type) (χ g : ℤ_[p]) * (χ_tw g : (O' : Type))) * o =
        (χ_tw g : (O' : Type)) * ((χ g : ℤ_[p]) • o)
      rw [Algebra.smul_def]; ring
    rw [h1, map_smul, ← tateDualExtOfCocycle_ι_equivariant L x hx g o]; rfl
  have hπ_gal : ∀ (g : Γ) (f : T_E₂.Carrier),
      tateDualExtOfCocycle_π L x hx (T_E₂.ρ g f) = T_L.ρ g (tateDualExtOfCocycle_π L x hx f) := by
    intro g f
    change tateDualExtOfCocycle_π L x hx ((χ_tw g : (O' : Type)) • (extLatticeXDual L x hx).ρ g f) =
      (χ_tw g : (O' : Type)) • L.tateDual.ρ g (tateDualExtOfCocycle_π L x hx f)
    rw [map_smul, tateDualExtOfCocycle_π_equivariant L x hx g f]
  have hV_ι_ex := liftUnramFLHom_of_liftedModules hperf ι hfix hψ_K0 data m LE₂ LL
    (tateDualExtOfCocycle_π L x hx) hπ_gal
  have hV_π_ex := liftUnramFLHom_of_liftedModules hperf ι hfix hψ_K0 data m LC LE₂
    (tateDualExtOfCocycle_ι L x hx) hι_gal
  let V_ι := hV_ι_ex.choose
  let V_π := hV_π_ex.choose
  have hV_ι := hV_ι_ex.choose_spec
  have hV_π := hV_π_ex.choose_spec
  let S₂ : FLModule.StrictShortExact LL.M_unram LE₂.M_unram LC.M_unram :=
    buildStrictShortExactUnram hperf ι hfix hψ_K0 data m LC LE₂ LL
      (tateDualExtOfCocycle_ι L x hx) (tateDualExtOfCocycle_π L x hx)
      (tateDualExtOfCocycle_section L x hx)
      (tateDualExtOfCocycle_ι_injective L x hx)
      (tateDualExtOfCocycle_π_comp_section L x hx)
      (tateDualExtOfCocycle_exact L x hx)
      V_ι V_π hV_ι hV_π
  have hfinL : Module.Finite (WittMod p k m) (LL.M_unram.toWittFL p k m O'_m hperf).Carrier := by
    haveI := data.hfin T_L.Carrier (overZp T_L.ρ) hL_cris hL_wt m
    exact Module.Finite.equiv LL.isoWitt.toLinearEquiv'.symm
  have hfinC : Module.Finite (WittMod p k m) (LC.M_unram.toWittFL p k m O'_m hperf).Carrier := by
    haveI := data.hfin T_C.Carrier (overZp T_C.ρ) hC_cris' hC_wt' m
    exact Module.Finite.equiv LC.isoWitt.toLinearEquiv'.symm
  have hprojL : ∀ i : ℕ, i < p - 1 →
      Module.Projective (UnramCoeffRing p k m O'_m) (LL.M_unram.gr i) :=
    data.gr_projective ιW_k T_L hL_cris hL_wt m LL
  have hprojC : ∀ i : ℕ, i < p - 1 →
      Module.Projective (UnramCoeffRing p k m O'_m) (LC.M_unram.gr i) :=
    data.gr_projective ιW_k T_C hC_cris' hC_wt' m LC
  have hC_surj : ∀ {A E : FLModule.{0, 0} (WittMod p k m) (WittMod.frob p k m) p}
      [Module.Finite (WittMod p k m) A.Carrier]
      (S : FLModule.StrictShortExact A E (LC.M_unram.toWittFL p k m O'_m hperf)),
      Function.Surjective (TcrisHom.map P_unram S.ι) := by
    intro A E _ S
    haveI := hfinC
    exact data.map_surjective_strictShortExact m S
  letI modL : Module O'_m (TcrisHom (LL.M_unram.toWittFL p k m O'_m hperf) P_unram) :=
    TcrisHom.moduleCoeffWitt p k m O'_m hperf LL.M_unram P_unram
  letI modE₂ : Module O'_m (TcrisHom (LE₂.M_unram.toWittFL p k m O'_m hperf) P_unram) :=
    TcrisHom.moduleCoeffWitt p k m O'_m hperf LE₂.M_unram P_unram
  letI modC : Module O'_m (TcrisHom (LC.M_unram.toWittFL p k m O'_m hperf) P_unram) :=
    TcrisHom.moduleCoeffWitt p k m O'_m hperf LC.M_unram P_unram
  -- Identify `O'_m ≃ₗ[O'_m] O' ⧸ (I • ⊤)` and negate to match the sign in `tateDualExtOfCocycle_section_cocycle`.
  let I : Ideal (O' : Type) := Ideal.span {(p : (O' : Type)) ^ m}
  let eC : O'_m ≃ₗ[O'_m] TcrisHom (LC.M_unram.toWittFL p k m O'_m hperf) P_unram :=
    (negQuotEquivTop I).trans LC.evalO
  have heC_mk : ∀ o : (O' : Type), eC (mkO o) = LC.evalO (Submodule.mkQ _ (-o)) := fun o => rfl
  -- Section `sE₂_dual : L^∨(1)/p^m →+ T(E₂)` lifted from `tateDualExtOfCocycle_section L x hx`.
  let secMod : (L.tateDual.Carrier ⧸ (I • (⊤ : Submodule O' L.tateDual.Carrier))) →ₗ[O']
      (T_E₂.Carrier ⧸ (I • (⊤ : Submodule O' T_E₂.Carrier))) :=
    liftModIdealTop I (tateDualExtOfCocycle_section L x hx)
  let sE₂_dual : (L.tateDual.Carrier ⧸ (I • (⊤ : Submodule O' L.tateDual.Carrier))) →+
      TcrisHom (LE₂.M_unram.toWittFL p k m O'_m hperf) P_unram :=
    LE₂.evalO.toAddMonoidHom.comp secMod.toAddMonoidHom
  exact
    { L_fl := LL.M_unram
      E₂ := LE₂.M_unram
      C := LC.M_unram
      S₂ := S₂
      hprojL := hprojL
      hprojC := hprojC
      hfinL := hfinL
      hfinC := hfinC
      hC_surj := hC_surj
      eL := LL.evalO
      eL_equivariant := fun g φ =>
        twist_evalO_smul I LL.evalO (χ_tw g : (O' : Type)) _ (L.tateDual.ρ g φ)
          (LL.evalO_equivariant g φ)
      eC := eC
      eC_equivariant := fun g a => by
        obtain ⟨o, rfl⟩ := Ideal.Quotient.mk_surjective a
        rw [heC_mk o, LC.evalO_equivariant g (-o)]
        have hact : T_C.ρ g (-o) = -((χ g : ℤ_[p]) • ((χ_tw g : (O' : Type)) * o)) := by
          rw [Algebra.smul_def]
          change (algebraMap ℤ_[p] (O' : Type) (χ g : ℤ_[p]) * (χ_tw g : (O' : Type))) * (-o) =
            -(algebraMap ℤ_[p] (O' : Type) (χ g : ℤ_[p]) * ((χ_tw g : (O' : Type)) * o))
          ring
        rw [hact, ← heC_mk]
        congr 1
      sE₂_dual := sE₂_dual
      sE₂_dual_proj := fun q =>
        Submodule.Quotient.induction_on _ q fun φ =>
          (hV_ι (tateDualExtOfCocycle_section L x hx φ)).trans
            (congrArg (fun z => LL.evalO (Submodule.mkQ _ z)) (tateDualExtOfCocycle_π_comp_section L x hx φ))
      sE₂_dual_cocycle := fun g φ => by
        have h1 := twist_evalO_unsmul I LE₂.evalO (χ_tw g)
          (TcrisHom.galAction _ P_unram g (LE₂.evalO (Submodule.mkQ _ (tateDualExtOfCocycle_section L x hx φ))))
          ((extLatticeXDual L x hx).ρ g (tateDualExtOfCocycle_section L x hx φ))
          (LE₂.evalO_equivariant g (tateDualExtOfCocycle_section L x hx φ))
        have h2 : mkO (χ_tw⁻¹ g : (O' : Type)) •
              TcrisHom.galAction _ P_unram g (LE₂.evalO (Submodule.mkQ _ (tateDualExtOfCocycle_section L x hx φ))) -
              LE₂.evalO (Submodule.mkQ _ (tateDualExtOfCocycle_section L x hx (L.tateDual.ρ g φ))) =
            LE₂.evalO (Submodule.mkQ _ (tateDualExtOfCocycle_ι L x hx (-(L.tateDual.ρ g φ (x g))))) :=
          (congrArg (· - _) h1).trans (by rw [← map_sub, ← map_sub, tateDualExtOfCocycle_section_cocycle L x hx g φ])
        exact h2.trans (hV_π (-(L.tateDual.ρ g φ (x g)))).symm }

end UnramFLComparisonBridge

/-! ============================================================================================
## Section 5: Conditional Bridge to `dualDefect (InClass ⊤ ⊥ U) L = 0`
============================================================================================ -/

section EndToEndDualDefectZero

variable {p : ℕ} [hp : ThePrime p]

attribute [local instance] coeffQuotAlgebraZMod

/-- Helper: `IsOpenEmbedding toGp` implies `IsTopologicalGroup Γ`. -/
private lemma isTopologicalGroup_of_openEmb_bridge {ℓ : ℕ} [ThePrime ℓ]
    {Γ : Type} [Group Γ] [OverGp Γ ℓ] [TopologicalSpace Γ]
    (h_open : Topology.IsOpenEmbedding (toGp : Γ → Gp ℓ)) :
    IsTopologicalGroup Γ where
  continuous_mul := by
    rw [h_open.isInducing.continuous_iff]
    have hcomp : (⇑(toGp : Γ →* Gp ℓ) ∘ fun q : Γ × Γ => q.1 * q.2) =
        (fun q : Gp ℓ × Gp ℓ => q.1 * q.2) ∘ Prod.map toGp toGp := by
      funext q; simp [map_mul]
    rw [hcomp]
    exact continuous_mul.comp (h_open.continuous.prodMap h_open.continuous)
  continuous_inv := by
    rw [h_open.isInducing.continuous_iff]
    have hcomp : (⇑(toGp : Γ →* Gp ℓ) ∘ fun g : Γ => g⁻¹) = (fun x : Gp ℓ => x⁻¹) ∘ toGp := by
      funext g; simp [map_inv]
    rw [hcomp]
    exact continuous_inv.comp h_open.continuous

/-- Local constancy of `g ↦ mkO (χ_tw⁻¹ g)` from `eC` + `hfinC` (no `HasRankOneUnitDevissage`). -/
private lemma isLocallyConstant_twistChar_of_eC_bridge
    {Γ : Type} [Group Γ] [OverGp Γ p] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (hcont_toGp : Continuous (toGp : Γ → Gp p))
    {O' : CoeffRing p} (m : ℕ)
    {k : Type} [CommRing k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p))
    (hfix : ∀ (g : Γ) (a : k), toGp g • ι a = ι a)
    (χ_tw : Γ →* (O' : Type)ˣ)
    (C : FLModule.{0, 0}
      (@UnramCoeffRing p ⟨hp.out⟩ k _ m ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m}) _ _)
      (@UnramCoeffRing.frob p ⟨hp.out⟩ k _ _ m ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m}) _ _) p)
    (hfinC : Module.Finite (@WittMod p ⟨hp.out⟩ k _ m)
      (@FLModule.toWittFL p ⟨hp.out⟩ k _ _ m ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m}) _ _ hperf C).Carrier)
    (eC : letI : Module ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m})
            (TcrisHom (@FLModule.toWittFL p ⟨hp.out⟩ k _ _ m ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m}) _ _ hperf C)
              (AcrisModUnramTarget (p := p) ι m toGp hfix)) :=
            @TcrisHom.moduleCoeffWitt p ⟨hp.out⟩ k _ _ m ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m}) _ _ Γ _ hperf C
              (AcrisModUnramTarget (p := p) ι m toGp hfix)
          ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m})
            ≃ₗ[(O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m}]
          TcrisHom (@FLModule.toWittFL p ⟨hp.out⟩ k _ _ m ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m}) _ _ hperf C)
            (AcrisModUnramTarget (p := p) ι m toGp hfix))
    (eC_equivariant : ∀ (g : Γ) (a : (O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m}),
      TcrisHom.galAction _ (AcrisModUnramTarget (p := p) ι m toGp hfix) g (eC a) =
        eC ((cyclotomicGp (toGp g)).val •
          (Ideal.Quotient.mk (Ideal.span {(p : (O' : Type)) ^ m}) (χ_tw g : (O' : Type)) * a))) :
    IsLocallyConstant (fun g : Γ =>
      Ideal.Quotient.mk (Ideal.span {(p : (O' : Type)) ^ m}) (χ_tw⁻¹ g : (O' : Type))) := by
  have : Fact p.Prime := ⟨hp.out⟩
  let O'_m := (O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m}
  let mkO : (O' : Type) →+* O'_m := Ideal.Quotient.mk (Ideal.span {(p : (O' : Type)) ^ m})
  let P_unram := AcrisModUnramTarget (p := p) ι m toGp hfix
  have : Module.Finite (WittMod p k m) (C.toWittFL p k m O'_m hperf).Carrier := hfinC
  have hchi_loc : IsLocallyConstant (fun g : Γ => mkO (χ_tw g : (O' : Type))) := by
    have heC1_loc : IsLocallyConstant (fun g : Γ =>
        TcrisHom.galAction (C.toWittFL p k m O'_m hperf) P_unram g (eC 1)) :=
      TcrisHom.isLocallyConstant_acrisModUnram ι m toGp hcont_toGp hfix
        (C.toWittFL p k m O'_m hperf) (eC 1)
    have hcont_cyc : Continuous (fun g : Γ => (cyclotomicGp (toGp g) : ℤ_[p])) :=
      Units.continuous_val.comp ((continuous_cyclotomicChar p).comp hcont_toGp)
    rw [IsLocallyConstant.iff_eventually_eq] at heC1_loc ⊢
    intro g
    have hpos : (0 : ℝ) < (p : ℝ) ^ (-(m : ℤ)) := by
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
      positivity
    have hnhds : ∀ᶠ g' : Γ in nhds g,
        ‖(cyclotomicGp (toGp g') : ℤ_[p]) - (cyclotomicGp (toGp g) : ℤ_[p])‖ < (p : ℝ) ^ (-(m : ℤ)) := by
      have hball : Metric.ball (cyclotomicGp (toGp g) : ℤ_[p]) ((p : ℝ) ^ (-(m : ℤ))) ∈
          nhds (cyclotomicGp (toGp g) : ℤ_[p]) := Metric.ball_mem_nhds _ hpos
      filter_upwards [(hcont_cyc.tendsto g).eventually hball] with g' hg'
      simpa [Metric.mem_ball, dist_eq_norm] using hg'
    filter_upwards [heC1_loc g, hnhds] with g' hg' hcy'
    have hact_eq : (cyclotomicGp (toGp g')).val • mkO (χ_tw g' : (O' : Type)) =
        (cyclotomicGp (toGp g)).val • mkO (χ_tw g : (O' : Type)) := by
      apply eC.injective
      have h1 := eC_equivariant g' 1
      have h2 := eC_equivariant g 1
      rw [mul_one] at h1 h2
      rw [← h1, ← h2, hg']
    have hmem_p := (PadicInt.norm_le_pow_iff_mem_span_pow
      ((cyclotomicGp (toGp g') : ℤ_[p]) - (cyclotomicGp (toGp g) : ℤ_[p])) m).mp hcy'.le
    rw [Ideal.mem_span_singleton] at hmem_p
    rcases hmem_p with ⟨d, hd⟩
    have hcyc_act_eq : (cyclotomicGp (toGp g')).val • mkO (χ_tw g' : (O' : Type)) =
        (cyclotomicGp (toGp g)).val • mkO (χ_tw g' : (O' : Type)) := by
      apply sub_eq_zero.mp
      rw [← sub_smul, hd]
      change ((p : ℤ_[p]) ^ m * d) • mkO (χ_tw g' : (O' : Type)) = 0
      rw [mul_comm, mul_smul]
      have hkill : ∀ a : O'_m, ((p : ℤ_[p]) ^ m) • a = 0 := fun a => by
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
        have hsm : ((p : ℤ_[p]) ^ m) • Ideal.Quotient.mk (Ideal.span {(p : (O' : Type)) ^ m}) b =
            Ideal.Quotient.mk (Ideal.span {(p : (O' : Type)) ^ m}) ((p : (O' : Type)) ^ m * b) := by
          rw [← map_natCast (algebraMap ℤ_[p] (O' : Type)), ← map_pow, ← Algebra.smul_def]; rfl
        rw [hsm]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right b _ (Ideal.subset_span rfl))
      rw [hkill, smul_zero]
    rw [hcyc_act_eq] at hact_eq
    have hinv := congrArg (((cyclotomicGp (toGp g))⁻¹ : ℤ_[p]ˣ).val • ·) hact_eq
    simpa [smul_smul, ← Units.val_mul, inv_mul_cancel] using hinv
  have hfun : (fun g : Γ => mkO (χ_tw⁻¹ g : (O' : Type))) =
      (fun g : Γ => mkO (χ_tw g⁻¹ : (O' : Type))) := by
    funext g; congr 1
    change (((χ_tw g)⁻¹ : (O' : Type)ˣ) : (O' : Type)) = (χ_tw g⁻¹ : (O' : Type))
    rw [map_inv]
  rw [hfun]
  exact hchi_loc.comp_continuous continuous_inv

/-- Local constancy of `g ↦ mkQ (y g)` from `RY` + `hchiInv_loc`. -/
private lemma isLocallyConstant_mkQ_cocycle_of_realizedY_bridge
    {Γ : Type} [Group Γ] [OverGp Γ p] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (hcont_toGp : Continuous (toGp : Γ → Gp p))
    {O' : CoeffRing p} {Y : GalLattice O' Γ}
    (m : ℕ) {y : Γ → Y.Carrier}
    {k : Type} [CommRing k] [CharP k p]
    (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p))
    (hfix : ∀ (g : Γ) (a : k), toGp g • ι a = ι a)
    (χ_tw : Γ →* (O' : Type)ˣ)
    (RY : RealizedTwistedExtensionY.{0} (p := p) Y m y k hperf ι hfix χ_tw)
    (hchiInv_loc : IsLocallyConstant (fun g : Γ =>
      Ideal.Quotient.mk (Ideal.span {(p : (O' : Type)) ^ m}) (χ_tw⁻¹ g : (O' : Type)))) :
    IsLocallyConstant (fun g : Γ =>
      Submodule.mkQ (Ideal.span {(p : (O' : Type)) ^ m} • (⊤ : Submodule O' Y.Carrier)) (y g)) := by
  have : Fact p.Prime := ⟨hp.out⟩
  let O'_m := (O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m}
  let P_unram := AcrisModUnramTarget (p := p) ι m toGp hfix
  let fInc := UnramCoeffRing.includeLeft p k m O'_m
  let hfInc := UnramCoeffRing.frob_includeLeft p k m O'_m
  let hσSurj := UnramCoeffRing.frob_surjective p k m O'_m hperf
  let modE₁ : Module O'_m (TcrisHom (RY.E₁.toWittFL p k m O'_m hperf) P_unram) :=
    TcrisHom.moduleCoeffWitt p k m O'_m hperf RY.E₁ P_unram
  have : Module.Finite (WittMod p k m) (RY.A.toWittFL p k m O'_m hperf).Carrier := RY.hfinA
  have : Module.Finite (WittMod p k m) (RY.B.toWittFL p k m O'_m hperf).Carrier := RY.hfinB
  have : Module.Finite (WittMod p k m) (RY.E₁.toWittFL p k m O'_m hperf).Carrier :=
    moduleFinite_of_shortExact
      (RY.S₁.ι.restrictScalars fInc hfInc hσSurj).toLinearMap
      (RY.S₁.π.restrictScalars fInc hfInc hσSurj).toLinearMap
      RY.S₁.surj (RY.S₁.restrictScalars fInc hfInc hσSurj).exact
  have hw₁_loc : IsLocallyConstant (fun g : Γ =>
      TcrisHom.galAction (RY.E₁.toWittFL p k m O'_m hperf) P_unram g RY.w₁_orig) :=
    TcrisHom.isLocallyConstant_acrisModUnram ι m toGp hcont_toGp hfix
      (RY.E₁.toWittFL p k m O'_m hperf) RY.w₁_orig
  have hc_loc : IsLocallyConstant (fun g : Γ =>
      Ideal.Quotient.mk (Ideal.span {(p : (O' : Type)) ^ m}) (χ_tw⁻¹ g : (O' : Type)) •
        TcrisHom.galAction (RY.E₁.toWittFL p k m O'_m hperf) P_unram g RY.w₁_orig - RY.w₁_orig) :=
    (IsLocallyConstant.comp₂ hchiInv_loc hw₁_loc (fun a w => a • w)).sub (IsLocallyConstant.const RY.w₁_orig)
  rw [IsLocallyConstant.iff_eventually_eq] at hc_loc ⊢
  intro g
  filter_upwards [hc_loc g] with g' hg'
  have hπ_inj := TcrisHom.map_injective_of_strictShortExact P_unram (RY.S₁.restrictScalars fInc hfInc hσSurj)
  exact RY.eB.injective (hπ_inj ((RY.w₁_orig_coboundary g').symm.trans (hg'.trans (RY.w₁_orig_coboundary g))))

/-- Yoneda 1-cochain extraction to `P_pair.IsCupCoboundary y x` (the argument of
`O6GeneralCoeffCupVanishing`, inlined here so that `HasRankOneUnitDevissage` is not used). -/
private lemma isCupCoboundary_of_yoneda_O_cochain_bridge
    {Γ : Type} [Group Γ] [OverGp Γ p] [TopologicalSpace Γ]
    {O' : CoeffRing p} {Y L : GalLattice O' Γ}
    (P_pair : Pairing Y L) {y : Γ → Y.Carrier} {x : Γ → L.Carrier}
    (hy_cocycle : ∀ g h : Γ, y (g * h) = y g + Y.ρ g (y h))
    (hx_cocycle : ∀ g h : Γ, x (g * h) = x g + L.ρ g (x h))
    (hdiag_cont : Continuous (fun g : Γ => zmodPowToUnits P_pair.exponent (P_pair.modPairing (y g) (x g))))
    (c_O : Γ → (O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ P_pair.exponent})
    (hc_O_loc : IsLocallyConstant c_O)
    (hyoneda_O : ∀ g h : Γ,
      Ideal.Quotient.mk (Ideal.span {(p : (O' : Type)) ^ P_pair.exponent})
          (P_pair.integralForm (Y.ρ g (y h) ⊗ₜ[O'] x g)) =
        c_O (g * h) - c_O g - (cyclotomicGp (toGp g)).val • c_O h) :
    P_pair.IsCupCoboundary y x := by
  let c : Γ → QuotSpan ((p : ℤ_[p]) ^ P_pair.exponent) := fun g => pairingToZpMod P_pair (c_O g)
  have hc_mul : ∀ g h : Γ,
      c (g * h) = c g + (cyclotomicGp (toGp g)).val • c h + P_pair.modPairing (Y.ρ g (y h)) (x g) := by
    intro g h
    have hproj := congrArg (pairingToZpMod P_pair) (hyoneda_O g h)
    rw [pairingToZpMod_mk, map_sub, map_sub, map_smul] at hproj
    have hmp : Submodule.mkQ (Ideal.span {(p : ℤ_[p]) ^ P_pair.exponent})
        (P_pair.toZp (P_pair.integralForm (Y.ρ g (y h) ⊗ₜ[O'] x g))) =
        P_pair.modPairing (Y.ρ g (y h)) (x g) := rfl
    rw [hmp] at hproj
    change P_pair.modPairing (Y.ρ g (y h)) (x g) = c (g * h) - c g - (cyclotomicGp (toGp g)).val • c h at hproj
    rw [hproj]
    abel
  let aBlk : Γ → (Y.Carrier →ₗ[ℤ_[p]] QuotSpan ((p : ℤ_[p]) ^ P_pair.exponent)) :=
    fun g => P_pair.modPairing.flip (x g)
  let bBlk : Γ → (ℤ_[p] →ₗ[ℤ_[p]] Y.Carrier) := fun g => LinearMap.smulRight LinearMap.id (y g)
  let wBlk : Γ → (ℤ_[p] →ₗ[ℤ_[p]] QuotSpan ((p : ℤ_[p]) ^ P_pair.exponent)) :=
    fun g => LinearMap.smulRight LinearMap.id (c g)
  let rep : UpperTriangular3StepRep (cyclotomicQuotRep (p := p) (Γ := Γ) P_pair.exponent)
      (galLatticeZpRep Y) (Representation.trivial ℤ_[p] Γ ℤ_[p]) :=
    UpperTriangular3StepRep.ofNormalizedBlocks aBlk bBlk wBlk
      (fun g h => LinearMap.ext fun v => by
        change P_pair.modPairing v (x (g * h)) =
          P_pair.modPairing v (x g) + (cyclotomicGp (toGp g)).val • P_pair.modPairing (Y.ρ g⁻¹ v) (x h)
        rw [hx_cocycle g h, (P_pair.modPairing v).map_add, ← modPairing_equivariant P_pair g (Y.ρ g⁻¹ v) (x h)]
        have hinv : Y.ρ g (Y.ρ g⁻¹ v) = v := by
          rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
        rw [hinv])
      (fun g h => LinearMap.ext fun r => by
        change r • y (g * h) = r • y g + (galLatticeZpRep Y g) (r • y h)
        rw [hy_cocycle g h, smul_add, (galLatticeZpRep Y g).map_smul r (y h)]
        rfl)
      (fun g h => LinearMap.ext fun r => by
        change r • c (g * h) =
          r • c g + (cyclotomicGp (toGp g)).val • (r • c h) +
            P_pair.modPairing ((galLatticeZpRep Y g) (r • y h)) (x g)
        rw [hc_mul g h, smul_add, smul_add, smul_comm r (cyclotomicGp (toGp g)).val (c h),
          (galLatticeZpRep Y g).map_smul r (y h), P_pair.modPairing.map_smul r (galLatticeZpRep Y g (y h)),
          LinearMap.smul_apply]
        rfl)
  let μ : (ℤ_[p] →ₗ[ℤ_[p]] QuotSpan ((p : ℤ_[p]) ^ P_pair.exponent)) →ₗ[ℤ_[p]]
      QuotSpan ((p : ℤ_[p]) ^ P_pair.exponent) :=
    LinearMap.applyₗ (1 : ℤ_[p])
  refine rep.isCupCoboundary_of_equivariant_factoring_swap P_pair hy_cocycle hx_cocycle hdiag_cont
    μ (fun g f => rfl) (fun g h => ?_) ?_
  · change (rep.aBlock g) ((galLatticeZpRep Y g) ((rep.bBlock h) 1)) = P_pair.modPairing (Y.ρ g (y h)) (x g)
    rw [UpperTriangular3StepRep.ofNormalizedBlocks_aBlock, UpperTriangular3StepRep.ofNormalizedBlocks_bBlock]
    simp [aBlk, bBlk, galLatticeZpRep]
  · have hfun : (fun g : Γ => zmodPowToUnits P_pair.exponent (μ (rep.wBlock g))) =
        fun g : Γ => zmodPowToUnits P_pair.exponent (c g) := by
      funext g
      rw [UpperTriangular3StepRep.ofNormalizedBlocks_wBlock]
      simp [μ, wBlk]
    rw [hfun]
    exact (hc_O_loc.comp (fun a => zmodPowToUnits P_pair.exponent (pairingToZpMod P_pair a))).continuous

/-- `galAction` commutes with `TcrisHom.moduleCoeffWitt` scalar multiplication. -/
private lemma galAction_smulCoeffWitt_bridge
    {k A : Type} [CommRing k] [CharP k p] [CommRing A]
    (m : ℕ) [Algebra (ZMod (p ^ m)) A] (hperf : Function.Surjective (frobenius k p))
    {Γ : Type} [Group Γ]
    (M : FLModule.{0, 0} (@UnramCoeffRing p ⟨hp.out⟩ k _ m A _ _)
      (@UnramCoeffRing.frob p ⟨hp.out⟩ k _ _ m A _ _) p)
    (P : FLPeriodTarget (@WittMod p ⟨hp.out⟩ k _ m) (@WittMod.frob p ⟨hp.out⟩ k _ _ m) p Γ)
    (g : Γ) (a : A)
    (f : TcrisHom (@FLModule.toWittFL p ⟨hp.out⟩ k _ _ m A _ _ hperf M) P) :
    letI : Module A (TcrisHom (@FLModule.toWittFL p ⟨hp.out⟩ k _ _ m A _ _ hperf M) P) :=
      @TcrisHom.moduleCoeffWitt p ⟨hp.out⟩ k _ _ m A _ _ Γ _ hperf M P
    TcrisHom.galAction _ P g (a • f) = a • TcrisHom.galAction _ P g f := by
  ext x; rfl

/-- `TcrisHom.map (u.restrictScalars ...)` is `A`-linear for `TcrisHom.moduleCoeffWitt`. -/
private lemma map_restrictScalars_smulCoeffWitt_bridge
    {k A : Type} [CommRing k] [CharP k p] [CommRing A]
    (m : ℕ) [Algebra (ZMod (p ^ m)) A] (hperf : Function.Surjective (frobenius k p))
    {Γ : Type} [Group Γ]
    (P : FLPeriodTarget (@WittMod p ⟨hp.out⟩ k _ m) (@WittMod.frob p ⟨hp.out⟩ k _ _ m) p Γ)
    {M N : FLModule.{0, 0} (@UnramCoeffRing p ⟨hp.out⟩ k _ m A _ _)
      (@UnramCoeffRing.frob p ⟨hp.out⟩ k _ _ m A _ _) p}
    (u : FLModule.Hom M N) (a : A)
    (f : TcrisHom (@FLModule.toWittFL p ⟨hp.out⟩ k _ _ m A _ _ hperf N) P) :
    letI : Module A (TcrisHom (@FLModule.toWittFL p ⟨hp.out⟩ k _ _ m A _ _ hperf M) P) :=
      @TcrisHom.moduleCoeffWitt p ⟨hp.out⟩ k _ _ m A _ _ Γ _ hperf M P
    letI : Module A (TcrisHom (@FLModule.toWittFL p ⟨hp.out⟩ k _ _ m A _ _ hperf N) P) :=
      @TcrisHom.moduleCoeffWitt p ⟨hp.out⟩ k _ _ m A _ _ Γ _ hperf N P
    TcrisHom.map P (u.restrictScalars
      (@UnramCoeffRing.includeLeft p ⟨hp.out⟩ k _ m A _ _)
      (@UnramCoeffRing.frob_includeLeft p ⟨hp.out⟩ k _ _ m A _ _)
      (@UnramCoeffRing.frob_surjective p ⟨hp.out⟩ k _ _ m A _ _ hperf)) (a • f) =
      a • TcrisHom.map P (u.restrictScalars
        (@UnramCoeffRing.includeLeft p ⟨hp.out⟩ k _ m A _ _)
        (@UnramCoeffRing.frob_includeLeft p ⟨hp.out⟩ k _ _ m A _ _)
        (@UnramCoeffRing.frob_surjective p ⟨hp.out⟩ k _ _ m A _ _ hperf)) f := by
  ext x
  exact congrArg f.toLinearMap
    (u.toLinearMap.map_smul (@UnramCoeffRing.includeRight p ⟨hp.out⟩ k _ m A _ _ a) x).symm

/-- Abstract Yoneda 1-cochain identity (kept over an abstract `AddCommGroup W` to avoid
unfolding `TcrisHom`/`CoeffRing` during `abel`). -/
private lemma yoneda_O_identity_of_cocycle_data_bridge
    {Γ : Type} [Group Γ] [OverGp Γ p]
    {O' : CoeffRing p} {Y L : GalLattice O' Γ}
    (P_pair : Pairing Y L) {y : Γ → Y.Carrier} {x : Γ → L.Carrier}
    (hy_cocycle : ∀ g h : Γ, y (g * h) = y g + Y.ρ g (y h))
    {W : Type*} [AddCommGroup W]
    (ρW_fn : Γ → W → W)
    (hρW_add : ∀ g w₁ w₂, ρW_fn g (w₁ + w₂) = ρW_fn g w₁ + ρW_fn g w₂)
    (hρW_sub : ∀ g w₁ w₂, ρW_fn g (w₁ - w₂) = ρW_fn g w₁ - ρW_fn g w₂)
    (hρW_mul : ∀ g h w, ρW_fn (g * h) w = ρW_fn g (ρW_fn h w))
    (ιC : ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ P_pair.exponent}) →+ W)
    (hιC_inj : Function.Injective ιC)
    (hιC_equiv : ∀ (g : Γ) (a : (O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ P_pair.exponent}),
      ρW_fn g (ιC a) = ιC ((cyclotomicGp (toGp g)).val • a))
    (sB : Y.Carrier →+ W)
    (hsB_cocycle : ∀ (g : Γ) (b : Y.Carrier),
      ρW_fn g (sB b) - sB (Y.ρ g b) =
        ιC (Ideal.Quotient.mk (Ideal.span {(p : (O' : Type)) ^ P_pair.exponent})
          (P_pair.integralForm (Y.ρ g b ⊗ₜ[O'] x g))))
    (w₀ : W)
    (c_O : Γ → (O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ P_pair.exponent})
    (hw₀_cob : ∀ g : Γ, ρW_fn g w₀ - w₀ = sB (y g) + ιC (c_O g)) :
    ∀ g h : Γ,
      Ideal.Quotient.mk (Ideal.span {(p : (O' : Type)) ^ P_pair.exponent})
          (P_pair.integralForm (Y.ρ g (y h) ⊗ₜ[O'] x g)) =
        c_O (g * h) - c_O g - (cyclotomicGp (toGp g)).val • c_O h := by
  intro g h
  apply hιC_inj
  have h1 : ρW_fn (g * h) w₀ - w₀ = sB (y g) + sB (Y.ρ g (y h)) + ιC (c_O (g * h)) := by
    rw [hw₀_cob (g * h), hy_cocycle g h, map_add sB]
  have h2 : ρW_fn (g * h) w₀ - w₀ =
      sB (y g) + ρW_fn g (sB (y h)) + ιC (c_O g) + ιC ((cyclotomicGp (toGp g)).val • c_O h) := by
    have hstep := congrArg (ρW_fn g) (hw₀_cob h)
    rw [hρW_sub, hρW_add, ← hρW_mul, hιC_equiv] at hstep
    calc ρW_fn (g * h) w₀ - w₀
        = (ρW_fn (g * h) w₀ - ρW_fn g w₀) + (ρW_fn g w₀ - w₀) := by abel
      _ = (ρW_fn g (sB (y h)) + ιC ((cyclotomicGp (toGp g)).val • c_O h)) +
          (sB (y g) + ιC (c_O g)) := by rw [hstep, hw₀_cob g]
      _ = sB (y g) + ρW_fn g (sB (y h)) + ιC (c_O g) + ιC ((cyclotomicGp (toGp g)).val • c_O h) := by abel
  have hdiff : ρW_fn g (sB (y h)) - sB (Y.ρ g (y h)) =
      ιC (c_O (g * h)) - ιC (c_O g) - ιC ((cyclotomicGp (toGp g)).val • c_O h) := by
    have heq := h1.symm.trans h2
    calc ρW_fn g (sB (y h)) - sB (Y.ρ g (y h))
        = (sB (y g) + ρW_fn g (sB (y h)) + ιC (c_O g) + ιC ((cyclotomicGp (toGp g)).val • c_O h)) -
          sB (y g) - sB (Y.ρ g (y h)) - ιC (c_O g) - ιC ((cyclotomicGp (toGp g)).val • c_O h) := by abel
      _ = (sB (y g) + sB (Y.ρ g (y h)) + ιC (c_O (g * h))) -
          sB (y g) - sB (Y.ρ g (y h)) - ιC (c_O g) - ιC ((cyclotomicGp (toGp g)).val • c_O h) := by rw [← heq]
      _ = ιC (c_O (g * h)) - ιC (c_O g) - ιC ((cyclotomicGp (toGp g)).val • c_O h) := by abel
  rw [hsB_cocycle g (y h)] at hdiff
  rw [map_sub ιC, map_sub ιC]
  exact hdiff

set_option maxHeartbeats 6400000 in
/-- **General Cup-Coboundary from Realized Extensions (no `HasRankOneUnitDevissage`):**
The analogue of `O6UnconditionalAssembly.isCupCoboundary_unconditional_of_flRealizedExtensions` that uses
`TcrisHom.map_injective_of_strictShortExact`, `TcrisHom.range_eq_ker_of_strictShortExact`, and
`RX.hC_surj` (general exactness of `T_cris^*`), valid for all `f ≥ 1` and arbitrary `ε`. -/
theorem isCupCoboundary_of_flRealizedExtensions_general
    {Γ : Type} [Group Γ] [OverGp Γ p] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (hcont_toGp : Continuous (toGp : Γ → Gp p))
    {O' : CoeffRing p} {Y L : GalLattice O' Γ}
    (P_pair : Pairing Y L) {y : Γ → Y.Carrier} {x : Γ → L.Carrier}
    (hy_cocycle : ∀ g h : Γ, y (g * h) = y g + Y.ρ g (y h))
    (hx_cocycle : ∀ g h : Γ, x (g * h) = x g + L.ρ g (x h))
    (hdiag_cont : Continuous (fun g : Γ => zmodPowToUnits P_pair.exponent (P_pair.modPairing (y g) (x g))))
    {k : Type} [CommRing k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p))
    (hfix : ∀ (g : Γ) (a : k), toGp g • ι a = ι a)
    (χ_tw : Γ →* (O' : Type)ˣ)
    (RY : RealizedTwistedExtensionY.{0} (p := p) Y P_pair.exponent y k hperf ι hfix χ_tw)
    (RX : RealizedTwistedExtensionXDualGeneral (p := p) L P_pair.exponent x k hperf
      (AcrisModUnramTarget (p := p) ι P_pair.exponent toGp hfix) χ_tw)
    (hfaith : Function.Injective (TcrisHom.map (AcrisModUnramTarget (p := p) ι P_pair.exponent toGp hfix)
      (M := @FLModule.toWittFL p ⟨hp.out⟩ k _ _ P_pair.exponent
        ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ P_pair.exponent}) _ _ hperf RX.L_fl)
      (N := @FLModule.toWittFL p ⟨hp.out⟩ k _ _ P_pair.exponent
        ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ P_pair.exponent}) _ _ hperf RY.B)))
    (hfull : ∀ α : TcrisHom (@FLModule.toWittFL p ⟨hp.out⟩ k _ _ P_pair.exponent
        ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ P_pair.exponent}) _ _ hperf RY.B)
        (AcrisModUnramTarget (p := p) ι P_pair.exponent toGp hfix) →+
      TcrisHom (@FLModule.toWittFL p ⟨hp.out⟩ k _ _ P_pair.exponent
        ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ P_pair.exponent}) _ _ hperf RX.L_fl)
        (AcrisModUnramTarget (p := p) ι P_pair.exponent toGp hfix),
      (∀ (g : Γ) (t), α (TcrisHom.galAction _ _ g t) = TcrisHom.galAction _ _ g (α t)) →
      ∃ u : FLModule.Hom
        (@FLModule.toWittFL p ⟨hp.out⟩ k _ _ P_pair.exponent
          ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ P_pair.exponent}) _ _ hperf RX.L_fl)
        (@FLModule.toWittFL p ⟨hp.out⟩ k _ _ P_pair.exponent
          ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ P_pair.exponent}) _ _ hperf RY.B),
        TcrisHom.map (AcrisModUnramTarget (p := p) ι P_pair.exponent toGp hfix) u = α) :
    P_pair.IsCupCoboundary y x := by
  have : Fact p.Prime := ⟨hp.out⟩
  let m := P_pair.exponent
  let O'_m := (O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m}
  let mkO : (O' : Type) →+* O'_m := Ideal.Quotient.mk (Ideal.span {(p : (O' : Type)) ^ m})
  let P_unram := AcrisModUnramTarget (p := p) ι m toGp hfix
  let fInc := UnramCoeffRing.includeLeft p k m O'_m
  let hfInc := UnramCoeffRing.frob_includeLeft p k m O'_m
  let hσSurj := UnramCoeffRing.frob_surjective p k m O'_m hperf
  let _ : Module O'_m (TcrisHom (RY.B.toWittFL p k m O'_m hperf) P_unram) :=
    TcrisHom.moduleCoeffWitt p k m O'_m hperf RY.B P_unram
  let _ : Module O'_m (TcrisHom (RX.L_fl.toWittFL p k m O'_m hperf) P_unram) :=
    TcrisHom.moduleCoeffWitt p k m O'_m hperf RX.L_fl P_unram
  let _ : Module O'_m (TcrisHom (RY.E₁.toWittFL p k m O'_m hperf) P_unram) :=
    TcrisHom.moduleCoeffWitt p k m O'_m hperf RY.E₁ P_unram
  let _ : Module O'_m (TcrisHom (RX.E₂.toWittFL p k m O'_m hperf) P_unram) :=
    TcrisHom.moduleCoeffWitt p k m O'_m hperf RX.E₂ P_unram
  let _ : Module O'_m (TcrisHom (RX.C.toWittFL p k m O'_m hperf) P_unram) :=
    TcrisHom.moduleCoeffWitt p k m O'_m hperf RX.C P_unram
  -- Step 1: Lift `pairingToTateDualMod P_pair` to `ψ : FLModule.Hom RX.L_fl RY.B`.
  let αLin : TcrisHom (RY.B.toWittFL p k m O'_m hperf) P_unram →ₗ[O'_m]
      TcrisHom (RX.L_fl.toWittFL p k m O'_m hperf) P_unram :=
    RX.eL.toLinearMap.comp ((pairingToTateDualMod (p := p) P_pair).comp RY.eB.symm.toLinearMap)
  have hα_gal : ∀ (g : Γ) (t : TcrisHom (RY.B.toWittFL p k m O'_m hperf) P_unram),
      αLin (TcrisHom.galAction _ P_unram g t) = TcrisHom.galAction _ P_unram g (αLin t) := by
    intro g t
    obtain ⟨q, rfl⟩ := RY.eB.surjective t
    obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ q
    have h1 := RY.eB_equivariant g b
    rw [h1, map_smul]
    change mkO (χ_tw g : (O' : Type)) • RX.eL (pairingToTateDualMod P_pair (RY.eB.symm (RY.eB (Submodule.mkQ _ (Y.ρ g b))))) =
      TcrisHom.galAction _ P_unram g (RX.eL (pairingToTateDualMod P_pair (RY.eB.symm (RY.eB (Submodule.mkQ _ b)))))
    rw [RY.eB.symm_apply_apply, RY.eB.symm_apply_apply]
    change mkO (χ_tw g : (O' : Type)) • RX.eL (Submodule.mkQ _ (pairingToTateDual P_pair (Y.ρ g b))) =
      TcrisHom.galAction _ P_unram g (RX.eL (Submodule.mkQ _ (pairingToTateDual P_pair b)))
    exact (congrArg (fun q => mkO (χ_tw g : (O' : Type)) • RX.eL q)
      (pairingToTateDual_equivariant_modPow P_pair g b).symm).trans
      (RX.eL_equivariant g (pairingToTateDual P_pair b)).symm
  have hα_O : ∀ (a : O'_m) (t : TcrisHom (RY.B.toWittFL p k m O'_m hperf) P_unram),
      αLin (TcrisHom.map P_unram (FLModule.Hom.smulCoeffWitt p k m O'_m hperf RY.B a) t) =
        TcrisHom.map P_unram (FLModule.Hom.smulCoeffWitt p k m O'_m hperf RX.L_fl a) (αLin t) :=
    fun a t => αLin.map_smul a t
  have hLift := TcrisHom.full_faithful_unramCoeff_of_wittFullFaithful p k m O'_m hperf P_unram
    hfaith hfull αLin.toAddMonoidHom hα_gal hα_O
  let ψ : FLModule.Hom RX.L_fl RY.B := hLift.choose
  have hψ_map : TcrisHom.map P_unram (ψ.restrictScalars fInc hfInc hσSurj) = αLin.toAddMonoidHom :=
    hLift.choose_spec.1
  let _ : Module O'_m (TcrisHom ((FLModule.pullback RY.S₁ ψ).toWittFL p k m O'_m hperf) P_unram) :=
    TcrisHom.moduleCoeffWitt p k m O'_m hperf (FLModule.pullback RY.S₁ ψ) P_unram
  -- Step 2: Build the 3-step pullback tower `T` over `UnramCoeffRing p k m O'_m` and lift `w₁` to `w₀`
  -- using `RX.hC_surj` (no `HasRankOneUnitDevissage`).
  obtain ⟨T⟩ := exists_threeStepFLPullbackTower RY.S₁ ψ RX.S₂ RX.hprojL RX.hprojC
  let _ : Module O'_m (TcrisHom (T.W.toWittFL p k m O'_m hperf) P_unram) :=
    TcrisHom.moduleCoeffWitt p k m O'_m hperf T.W P_unram
  let seqLeftW := T.seqLeft.restrictScalars fInc hfInc hσSurj
  have hL_inj := TcrisHom.map_injective_of_strictShortExact P_unram seqLeftW
  have hL_exact := TcrisHom.range_eq_ker_of_strictShortExact P_unram seqLeftW
  have : Module.Finite (WittMod p k m) (RY.A.toWittFL p k m O'_m hperf).Carrier := RY.hfinA
  have : Module.Finite (WittMod p k m) (RX.L_fl.toWittFL p k m O'_m hperf).Carrier := RX.hfinL
  let seqPullW := (FLModule.pullback_strictShortExact RY.S₁ ψ).restrictScalars fInc hfInc hσSurj
  have : Module.Finite (WittMod p k m)
      ((FLModule.pullback RY.S₁ ψ).toWittFL p k m O'_m hperf).Carrier :=
    moduleFinite_of_shortExact seqPullW.ι.toLinearMap seqPullW.π.toLinearMap seqPullW.surj seqPullW.exact
  have hL_surj := RX.hC_surj seqLeftW
  let qY : Y.Carrier →+ TcrisHom (RX.L_fl.toWittFL p k m O'_m hperf) P_unram :=
    (RX.eL.toLinearMap.comp (pairingToTateDualMod (p := p) P_pair)).toAddMonoidHom.comp
      (Submodule.mkQ _).toAddMonoidHom
  let sE₂ : Y.Carrier →+ TcrisHom (RX.E₂.toWittFL p k m O'_m hperf) P_unram :=
    RX.sE₂_dual.comp ((pairingToTateDualMod (p := p) P_pair).toAddMonoidHom.comp
      (Submodule.mkQ _).toAddMonoidHom)
  let w₁ : TcrisHom ((FLModule.pullback RY.S₁ ψ).toWittFL p k m O'_m hperf) P_unram :=
    TcrisHom.map P_unram ((FLModule.pullbackFst RY.S₁ ψ).restrictScalars fInc hfInc hσSurj) RY.w₁_orig
  obtain ⟨w₀, hw₀⟩ := hL_surj w₁
  -- Step 3: Local constancy of `w₀`, `χ_tw⁻¹`, and `sE₂ (y g)`.
  have : Module.Finite (WittMod p k m) (RX.C.toWittFL p k m O'_m hperf).Carrier := RX.hfinC
  have : Module.Finite (WittMod p k m) (RX.E₂.toWittFL p k m O'_m hperf).Carrier :=
    moduleFinite_of_shortExact
      (RX.S₂.ι.restrictScalars fInc hfInc hσSurj).toLinearMap
      (RX.S₂.π.restrictScalars fInc hfInc hσSurj).toLinearMap
      RX.S₂.surj (RX.S₂.restrictScalars fInc hfInc hσSurj).exact
  have : Module.Finite (WittMod p k m) (T.W.toWittFL p k m O'_m hperf).Carrier :=
    moduleFinite_of_shortExact
      (T.seqRight.ι.restrictScalars fInc hfInc hσSurj).toLinearMap
      (T.seqRight.π.restrictScalars fInc hfInc hσSurj).toLinearMap
      T.seqRight.surj (T.seqRight.restrictScalars fInc hfInc hσSurj).exact
  have hw₀_loc : IsLocallyConstant (fun g : Γ =>
      TcrisHom.galAction (T.W.toWittFL p k m O'_m hperf) P_unram g w₀) :=
    TcrisHom.isLocallyConstant_acrisModUnram ι m toGp hcont_toGp hfix
      (T.W.toWittFL p k m O'_m hperf) w₀
  have hchiInv_loc : IsLocallyConstant (fun g : Γ => mkO (χ_tw⁻¹ g : (O' : Type))) :=
    isLocallyConstant_twistChar_of_eC_bridge hcont_toGp m hperf ι hfix χ_tw RX.C RX.hfinC RX.eC RX.eC_equivariant
  have hsE₂_loc : IsLocallyConstant (fun g : Γ => sE₂ (y g)) :=
    (isLocallyConstant_mkQ_cocycle_of_realizedY_bridge hcont_toGp m hperf ι hfix χ_tw RY hchiInv_loc).comp
      (fun q => RX.sE₂_dual (pairingToTateDualMod P_pair q))
  -- Step 4: Untwisted `Γ`-action on `T(W)` and Yoneda 1-cochain extraction.
  let ρW_fn : Γ → TcrisHom (T.W.toWittFL p k m O'_m hperf) P_unram →
      TcrisHom (T.W.toWittFL p k m O'_m hperf) P_unram :=
    fun g w => mkO (χ_tw⁻¹ g : (O' : Type)) •
      TcrisHom.galAction (T.W.toWittFL p k m O'_m hperf) P_unram g w
  have hρW_add : ∀ g w₁ w₂, ρW_fn g (w₁ + w₂) = ρW_fn g w₁ + ρW_fn g w₂ := fun g w₁ w₂ => by
    dsimp only [ρW_fn]; rw [TcrisHom.galAction_add, smul_add]
  have hρW_sub : ∀ g w₁ w₂, ρW_fn g (w₁ - w₂) = ρW_fn g w₁ - ρW_fn g w₂ := fun g w₁ w₂ => by
    dsimp only [ρW_fn]; rw [TcrisHom.galAction_sub, smul_sub]
  have hρW_mul : ∀ g h w, ρW_fn (g * h) w = ρW_fn g (ρW_fn h w) := fun g h w => by
    dsimp only [ρW_fn]
    rw [galAction_smulCoeffWitt_bridge m hperf T.W P_unram, smul_smul, ← map_mul, ← Units.val_mul, ← map_mul,
      TcrisHom.galAction_mul]
  let ιC : O'_m →+ TcrisHom (T.W.toWittFL p k m O'_m hperf) P_unram :=
    (TcrisHom.map P_unram (T.seqLeft.π.restrictScalars fInc hfInc hσSurj)).comp RX.eC.toAddMonoidHom
  have hιC_inj : Function.Injective ιC := hL_inj.comp RX.eC.injective
  have hιC_equiv : ∀ (g : Γ) (a : O'_m),
      ρW_fn g (ιC a) = ιC ((cyclotomicGp (toGp g)).val • a) := by
    intro g a
    have h1 := (TcrisHom.map_galAction P_unram (T.seqLeft.π.restrictScalars fInc hfInc hσSurj) g (RX.eC a)).symm
    have h2 := (map_restrictScalars_smulCoeffWitt_bridge m hperf P_unram T.seqLeft.π
      (mkO (χ_tw⁻¹ g : (O' : Type)))
      (RX.eC ((cyclotomicGp (toGp g)).val • (mkO (χ_tw g : (O' : Type)) * a)))).symm
    have hmul_smul : mkO (χ_tw⁻¹ g : (O' : Type)) •
        ((cyclotomicGp (toGp g)).val • (mkO (χ_tw g : (O' : Type)) * a)) =
        (cyclotomicGp (toGp g)).val • a := by
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
      change mkO ((χ_tw⁻¹ g : (O' : Type)) * ((cyclotomicGp (toGp g)).val • ((χ_tw g : (O' : Type)) * b))) =
        mkO ((cyclotomicGp (toGp g)).val • b)
      congr 1
      have hmul1 : (χ_tw⁻¹ g : (O' : Type)) * (χ_tw g : (O' : Type)) = 1 := Units.inv_mul (χ_tw g)
      rw [mul_smul_comm, ← mul_assoc, hmul1, one_mul]
    calc ρW_fn g (ιC a)
        = mkO (χ_tw⁻¹ g : (O' : Type)) •
            TcrisHom.map P_unram (T.seqLeft.π.restrictScalars fInc hfInc hσSurj)
              (TcrisHom.galAction (RX.C.toWittFL p k m O'_m hperf) P_unram g (RX.eC a)) :=
            congrArg (mkO (χ_tw⁻¹ g : (O' : Type)) • ·) h1
      _ = TcrisHom.map P_unram (T.seqLeft.π.restrictScalars fInc hfInc hσSurj)
            (mkO (χ_tw⁻¹ g : (O' : Type)) •
              RX.eC ((cyclotomicGp (toGp g)).val • (mkO (χ_tw g : (O' : Type)) * a))) :=
            (congrArg (fun z => mkO (χ_tw⁻¹ g : (O' : Type)) •
              TcrisHom.map P_unram (T.seqLeft.π.restrictScalars fInc hfInc hσSurj) z)
              (RX.eC_equivariant g a)).trans h2
      _ = ιC ((cyclotomicGp (toGp g)).val • a) :=
            congrArg (TcrisHom.map P_unram (T.seqLeft.π.restrictScalars fInc hfInc hσSurj))
              ((RX.eC.map_smul _ _).symm.trans (congrArg RX.eC hmul_smul))
  let sB : Y.Carrier →+ TcrisHom (T.W.toWittFL p k m O'_m hperf) P_unram :=
    (TcrisHom.map P_unram (T.seqRight.π.restrictScalars fInc hfInc hσSurj)).comp sE₂
  have hsE₂_cocycle : ∀ (g : Γ) (b : Y.Carrier),
      mkO (χ_tw⁻¹ g : (O' : Type)) • TcrisHom.galAction _ P_unram g (sE₂ b) - sE₂ (Y.ρ g b) =
        TcrisHom.map P_unram (RX.S₂.π.restrictScalars fInc hfInc hσSurj)
          (RX.eC (mkO (P_pair.integralForm (Y.ρ g b ⊗ₜ[O'] x g)))) := by
    intro g b
    have hc := RX.sE₂_dual_cocycle g (pairingToTateDual P_pair b)
    have hEq_mod := pairingToTateDual_equivariant_modPow P_pair g b
    have hRHS_eq : mkO ((L.tateDual.ρ g (pairingToTateDual P_pair b)) (x g)) =
        mkO (P_pair.integralForm (Y.ρ g b ⊗ₜ[O'] x g)) := by
      rw [Ideal.Quotient.eq]
      have hmem : L.tateDual.ρ g (pairingToTateDual P_pair b) - pairingToTateDual P_pair (Y.ρ g b) ∈
          Ideal.span {(p : (O' : Type)) ^ m} • (⊤ : Submodule O' L.tateDual.Carrier) :=
        (Submodule.Quotient.eq _).mp hEq_mod
      refine Submodule.smul_induction_on
        (p := fun φ : L.tateDual.Carrier => φ (x g) ∈ Ideal.span {(p : (O' : Type)) ^ m})
        hmem ?_ ?_
      · intro r hr φ _
        change r * φ (x g) ∈ Ideal.span {(p : (O' : Type)) ^ m}
        exact Ideal.mul_mem_right (φ (x g)) _ hr
      · intro φ₁ φ₂ h₁ h₂
        exact Ideal.add_mem _ h₁ h₂
    have hstep1 : mkO (χ_tw⁻¹ g : (O' : Type)) •
          TcrisHom.galAction _ P_unram g (RX.sE₂_dual (Submodule.mkQ _ (pairingToTateDual P_pair b))) -
        RX.sE₂_dual (Submodule.mkQ _ (pairingToTateDual P_pair (Y.ρ g b))) =
        mkO (χ_tw⁻¹ g : (O' : Type)) •
          TcrisHom.galAction _ P_unram g (RX.sE₂_dual (Submodule.mkQ _ (pairingToTateDual P_pair b))) -
        RX.sE₂_dual (Submodule.mkQ _ (L.tateDual.ρ g (pairingToTateDual P_pair b))) :=
      congrArg (_ - ·) (congrArg RX.sE₂_dual hEq_mod.symm)
    exact hstep1.trans (hc.trans (congrArg (TcrisHom.map P_unram (RX.S₂.π.restrictScalars fInc hfInc hσSurj))
      (congrArg RX.eC hRHS_eq)))
  have hsB_cocycle : ∀ (g : Γ) (b : Y.Carrier),
      ρW_fn g (sB b) - sB (Y.ρ g b) =
        ιC (mkO (P_pair.integralForm (Y.ρ g b ⊗ₜ[O'] x g))) := by
    intro g b
    have h1 := (TcrisHom.map_galAction P_unram (T.seqRight.π.restrictScalars fInc hfInc hσSurj) g (sE₂ b)).symm
    have h2 := (map_restrictScalars_smulCoeffWitt_bridge m hperf P_unram T.seqRight.π
      (mkO (χ_tw⁻¹ g : (O' : Type))) (TcrisHom.galAction _ P_unram g (sE₂ b))).symm
    calc ρW_fn g (sB b) - sB (Y.ρ g b)
        = TcrisHom.map P_unram (T.seqRight.π.restrictScalars fInc hfInc hσSurj)
            (mkO (χ_tw⁻¹ g : (O' : Type)) • TcrisHom.galAction _ P_unram g (sE₂ b) - sE₂ (Y.ρ g b)) :=
            (congrArg (· - TcrisHom.map P_unram (T.seqRight.π.restrictScalars fInc hfInc hσSurj) (sE₂ (Y.ρ g b)))
              ((congrArg (mkO (χ_tw⁻¹ g : (O' : Type)) • ·) h1).trans h2)).trans
              (map_sub (TcrisHom.map P_unram (T.seqRight.π.restrictScalars fInc hfInc hσSurj)) _ _).symm
      _ = TcrisHom.map P_unram (T.seqRight.π.restrictScalars fInc hfInc hσSurj)
            (TcrisHom.map P_unram (RX.S₂.π.restrictScalars fInc hfInc hσSurj)
              (RX.eC (mkO (P_pair.integralForm (Y.ρ g b ⊗ₜ[O'] x g))))) :=
            congrArg (TcrisHom.map P_unram (T.seqRight.π.restrictScalars fInc hfInc hσSurj)) (hsE₂_cocycle g b)
      _ = ιC (mkO (P_pair.integralForm (Y.ρ g b ⊗ₜ[O'] x g))) :=
            TcrisHom.ext fun v =>
              congrArg (RX.eC (mkO (P_pair.integralForm (Y.ρ g b ⊗ₜ[O'] x g)))).toLinearMap
                (congrArg (fun u : FLModule.Hom T.W RX.C => u.toLinearMap v) T.comm_π)
  have hw₁_coboundary : ∀ g : Γ,
      mkO (χ_tw⁻¹ g : (O' : Type)) • TcrisHom.galAction _ P_unram g w₁ - w₁ =
        TcrisHom.map P_unram ((FLModule.pullback_strictShortExact RY.S₁ ψ).π.restrictScalars fInc hfInc hσSurj)
          (qY (y g)) := by
    intro g
    have h1 : mkO (χ_tw⁻¹ g : (O' : Type)) • TcrisHom.galAction _ P_unram g w₁ - w₁ =
        TcrisHom.map P_unram ((FLModule.pullbackFst RY.S₁ ψ).restrictScalars fInc hfInc hσSurj)
          (mkO (χ_tw⁻¹ g : (O' : Type)) • TcrisHom.galAction _ P_unram g RY.w₁_orig - RY.w₁_orig) := by
      ext v; rfl
    have hcomm := FLModule.pullback_comm RY.S₁ ψ
    have h2 : TcrisHom.map P_unram ((FLModule.pullbackFst RY.S₁ ψ).restrictScalars fInc hfInc hσSurj)
          (TcrisHom.map P_unram (RY.S₁.π.restrictScalars fInc hfInc hσSurj) (RY.eB (Submodule.mkQ _ (y g)))) =
        TcrisHom.map P_unram ((FLModule.pullback_strictShortExact RY.S₁ ψ).π.restrictScalars fInc hfInc hσSurj)
          (TcrisHom.map P_unram (ψ.restrictScalars fInc hfInc hσSurj) (RY.eB (Submodule.mkQ _ (y g)))) := by
      ext v
      exact congrArg (RY.eB (Submodule.mkQ _ (y g))).toLinearMap
        (congrArg (fun u : FLModule.Hom (FLModule.pullback RY.S₁ ψ) RY.B => u.toLinearMap v) hcomm)
    have h3 : TcrisHom.map P_unram (ψ.restrictScalars fInc hfInc hσSurj) (RY.eB (Submodule.mkQ _ (y g))) =
        qY (y g) :=
      (congrArg (fun F : _ →+ _ => F (RY.eB (Submodule.mkQ _ (y g)))) hψ_map).trans
        (congrArg (fun q => RX.eL (pairingToTateDualMod P_pair q))
          (RY.eB.symm_apply_apply (Submodule.mkQ _ (y g))))
    exact h1.trans ((congrArg (TcrisHom.map P_unram ((FLModule.pullbackFst RY.S₁ ψ).restrictScalars fInc hfInc hσSurj))
      (RY.w₁_orig_coboundary g)).trans (h2.trans
        (congrArg (TcrisHom.map P_unram ((FLModule.pullback_strictShortExact RY.S₁ ψ).π.restrictScalars fInc hfInc hσSurj)) h3)))
  have hmem_range : ∀ g : Γ,
      ρW_fn g w₀ - w₀ - sB (y g) ∈ Set.range (TcrisHom.map P_unram seqLeftW.π) := by
    intro g
    refine (Set.ext_iff.mp hL_exact (ρW_fn g w₀ - w₀ - sB (y g))).mpr ?_
    change TcrisHom.map P_unram seqLeftW.ι (ρW_fn g w₀ - w₀ - sB (y g)) = 0
    have h1 : TcrisHom.map P_unram seqLeftW.ι (ρW_fn g w₀) =
        mkO (χ_tw⁻¹ g : (O' : Type)) •
          TcrisHom.galAction ((FLModule.pullback RY.S₁ ψ).toWittFL p k m O'_m hperf) P_unram g w₁ :=
      (map_restrictScalars_smulCoeffWitt_bridge m hperf P_unram T.seqLeft.ι
        (mkO (χ_tw⁻¹ g : (O' : Type))) (TcrisHom.galAction (T.W.toWittFL p k m O'_m hperf) P_unram g w₀)).trans
        (congrArg (mkO (χ_tw⁻¹ g : (O' : Type)) • ·)
          ((TcrisHom.map_galAction P_unram seqLeftW.ι g w₀).trans (congrArg _ hw₀)))
    have h2 : TcrisHom.map P_unram seqLeftW.ι (sB (y g)) =
        TcrisHom.map P_unram ((FLModule.pullback_strictShortExact RY.S₁ ψ).π.restrictScalars fInc hfInc hσSurj)
          (qY (y g)) := by
      refine TcrisHom.ext fun v => ?_
      have hv := congrArg (fun u : FLModule.Hom (FLModule.pullback RY.S₁ ψ) RX.E₂ => u.toLinearMap v) T.comm_mid
      have hsE2 := congrArg (fun φ : TcrisHom (RX.L_fl.toWittFL p k m O'_m hperf) P_unram =>
        φ.toLinearMap ((FLModule.pullback_strictShortExact RY.S₁ ψ).π.toLinearMap v))
        (RX.sE₂_dual_proj (pairingToTateDualMod P_pair (Submodule.mkQ _ (y g))))
      exact (congrArg (sE₂ (y g)).toLinearMap hv).trans hsE2
    exact (map_sub (TcrisHom.map P_unram seqLeftW.ι) (ρW_fn g w₀ - w₀) (sB (y g))).trans
      ((congrArg (· - TcrisHom.map P_unram seqLeftW.ι (sB (y g)))
        (map_sub (TcrisHom.map P_unram seqLeftW.ι) (ρW_fn g w₀) w₀)).trans
        ((congrArg₂ (· - ·) ((congrArg₂ (· - ·) h1 hw₀).trans (hw₁_coboundary g)) h2).trans (sub_self _)))
  choose u hu using hmem_range
  let c_O : Γ → O'_m := fun g => RX.eC.symm (u g)
  have hc_O_eq : ∀ g : Γ, ιC (c_O g) = ρW_fn g w₀ - w₀ - sB (y g) := fun g =>
    (congrArg (TcrisHom.map P_unram seqLeftW.π) (RX.eC.apply_symm_apply (u g))).trans (hu g)
  have hw₀_cob : ∀ g : Γ, ρW_fn g w₀ - w₀ = sB (y g) + ιC (c_O g) := fun g => by
    rw [hc_O_eq g]; abel
  have hc_O_loc : IsLocallyConstant c_O := by
    have hρw₀_loc : IsLocallyConstant (fun g : Γ => ρW_fn g w₀) :=
      IsLocallyConstant.comp₂ hchiInv_loc hw₀_loc (fun a w => a • w)
    have hsBy_loc : IsLocallyConstant (fun g : Γ => sB (y g)) := by
      rw [IsLocallyConstant.iff_eventually_eq] at hsE₂_loc ⊢
      intro g
      filter_upwards [hsE₂_loc g] with g' hg'
      exact congrArg (TcrisHom.map P_unram (T.seqRight.π.restrictScalars fInc hfInc hσSurj)) hg'
    have hδ_loc : IsLocallyConstant (fun g : Γ => ρW_fn g w₀ - w₀ - sB (y g)) :=
      (hρw₀_loc.sub (IsLocallyConstant.const w₀)).sub hsBy_loc
    rw [IsLocallyConstant.iff_eventually_eq] at hδ_loc ⊢
    intro g
    filter_upwards [hδ_loc g] with g' hg'
    exact hιC_inj ((hc_O_eq g').trans (hg'.trans (hc_O_eq g).symm))
  -- Step 5: Yoneda connecting identity in `O'_m` and projection to `QuotSpan (p ^ m)`.
  have hyoneda_O := yoneda_O_identity_of_cocycle_data_bridge P_pair hy_cocycle ρW_fn
    hρW_add hρW_sub hρW_mul ιC hιC_inj hιC_equiv sB hsB_cocycle w₀ c_O hw₀_cob
  exact isCupCoboundary_of_yoneda_O_cochain_bridge P_pair hy_cocycle hx_cocycle hdiag_cont
    c_O hc_O_loc hyoneda_O

/-- **Cup-Coboundary from `UnramFLIntegralComparisonData` + Crystalline Twist:**
Combines `buildRealizedTwistedExtensionY`, `buildRealizedTwistedExtensionXDual`, and
`isCupCoboundary_of_flRealizedExtensions_general` to prove `P_pair.IsCupCoboundary y x`
without the hypotheses `RY`, `RX`, `h_fl`, `hloc_W` and without rank-1 dévissage hypotheses. -/
theorem isCupCoboundary_of_unramFLComparisonData_and_twist
    {hp5 : 5 ≤ p}
    {Γ : Type} [Group Γ] [OverGp Γ p] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (hcont_toGp : Continuous (toGp : Γ → Gp p))
    {k : Type} [Field k] [Fintype k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p))
    (hfix : ∀ (g : Γ) (a : k), toGp g • ι a = ι a)
    (hψ_K0 : ∀ g : Gp p, (∀ a : k, g • ι a = ι a) → g ∈ Set.range (toGp : Γ → Gp p))
    (data : UnramFLIntegralComparisonData p hp5 Γ k hperf ι hfix hψ_K0)
    {O' : CoeffRing p} (ιW_k : WittVector p k →+* (O' : Type))
    {Y L : GalLattice O' Γ}
    (P_pair : Pairing Y L) {y : Γ → Y.Carrier} {x : Γ → L.Carrier}
    (hy : y ∈ crysCocycles Y.ρ) (hx : x ∈ crysCocycles L.ρ)
    (hdiag_cont : Continuous (fun g : Γ => zmodPowToUnits P_pair.exponent (P_pair.modPairing (y g) (x g))))
    (χ_tw : Γ →* (O' : Type)ˣ)
    (hA_cris : IsCrystalline (overZp (charRep χ_tw)))
    (hC_cris : IsCrystalline (overZp (twistLattice (GalLattice.mk (O' : Type) (actionRep O' O' χ)) χ_tw).ρ))
    (hB_cris : IsCrystalline (overZp (twistLattice Y χ_tw).ρ))
    (hE₁_cris : IsCrystalline (overZp (twistLattice (extLatticeY Y y hy) χ_tw).ρ))
    (hL_cris : IsCrystalline (overZp (twistLattice L.tateDual χ_tw).ρ))
    (hE₂_cris : IsCrystalline (overZp (twistLattice (extLatticeXDual L x hx) χ_tw).ρ))
    (hA_wt : ∀ u : ℤ, jump (overZp (charRep χ_tw)) (Algebra.ofId ℤ_[p] ℂ_[p]) u ≠ 0 →
      -((p - 2 : ℕ) : ℤ) ≤ u ∧ u ≤ 0)
    (hC_wt : ∀ u : ℤ, jump (overZp (twistLattice (GalLattice.mk (O' : Type) (actionRep O' O' χ)) χ_tw).ρ)
      (Algebra.ofId ℤ_[p] ℂ_[p]) u ≠ 0 → -((p - 2 : ℕ) : ℤ) ≤ u ∧ u ≤ 0)
    (hB_wt : ∀ u : ℤ, jump (overZp (twistLattice Y χ_tw).ρ) (Algebra.ofId ℤ_[p] ℂ_[p]) u ≠ 0 →
      -((p - 2 : ℕ) : ℤ) ≤ u ∧ u ≤ 0)
    (hE₁_wt : ∀ u : ℤ, jump (overZp (twistLattice (extLatticeY Y y hy) χ_tw).ρ)
      (Algebra.ofId ℤ_[p] ℂ_[p]) u ≠ 0 → -((p - 2 : ℕ) : ℤ) ≤ u ∧ u ≤ 0)
    (hL_wt : ∀ u : ℤ, jump (overZp (twistLattice L.tateDual χ_tw).ρ) (Algebra.ofId ℤ_[p] ℂ_[p]) u ≠ 0 →
      -((p - 2 : ℕ) : ℤ) ≤ u ∧ u ≤ 0)
    (hE₂_wt : ∀ u : ℤ, jump (overZp (twistLattice (extLatticeXDual L x hx) χ_tw).ρ)
      (Algebra.ofId ℤ_[p] ℂ_[p]) u ≠ 0 → -((p - 2 : ℕ) : ℤ) ≤ u ∧ u ≤ 0) :
    P_pair.IsCupCoboundary y x := by
  have : Fact p.Prime := ⟨hp.out⟩
  let m := P_pair.exponent
  let P_unram := AcrisModUnramTarget (p := p) ι m toGp hfix
  let RY := buildRealizedTwistedExtensionY hperf ι hfix hψ_K0 data Y m hy χ_tw
    hA_cris hB_cris hE₁_cris hA_wt hB_wt hE₁_wt
  let RX := buildRealizedTwistedExtensionXDual hperf ι hfix hψ_K0 data ιW_k L m hx χ_tw
    hC_cris hL_cris hE₂_cris hC_wt hL_wt hE₂_wt
  let T_B : GalLattice O' Γ := twistLattice Y χ_tw
  let T_L : GalLattice O' Γ := twistLattice L.tateDual χ_tw
  let LB := liftCoeffActionToUnramFL hperf ι hfix hψ_K0 data T_B hB_cris hB_wt m
  let LL := liftCoeffActionToUnramFL hperf ι hfix hψ_K0 data T_L hL_cris hL_wt m
  obtain ⟨hfaith, hfull⟩ := tcrisHom_faithful_full_of_iso P_unram LL.isoWitt LB.isoWitt
    (data.faithful (T₁ := T_L.Carrier) (T₂ := T_B.Carrier)
      (ρ₁ := overZp T_L.ρ) (ρ₂ := overZp T_B.ρ) (h₁ := hL_cris) (h₂ := hB_cris)
      (hw₁ := hL_wt) (hw₂ := hB_wt) m)
    (data.full (T₁ := T_L.Carrier) (T₂ := T_B.Carrier)
      (ρ₁ := overZp T_L.ρ) (ρ₂ := overZp T_B.ρ) (h₁ := hL_cris) (h₂ := hB_cris)
      (hw₁ := hL_wt) (hw₂ := hB_wt) m)
  exact isCupCoboundary_of_flRealizedExtensions_general hcont_toGp P_pair
    (crysCocycles_isCocycle hy) (crysCocycles_isCocycle hx) hdiag_cont
    hperf ι hfix χ_tw RY RX hfaith hfull

open scoped Classical in
/-- **Main Bridge Theorem (`local:fl-zero`, General Unramified `f ≥ 1`):**
Under the exact `v = 0`, `2 * b < ℓ` hypotheses of `CrystallineCocycles.lean`, a
coefficient extension `O ≤ O'` containing `WittFq f` factoring `ε` and a copy `ιW_k : W(k) →+* O'`,
and `UnramFLIntegralComparisonData`, proves:
  **`dualDefect (InClass ⊤ ⊥ U) L = 0`**
without the hypotheses `RY`, `RX`, `h_fl`, `hloc_W` and without rank-1 dévissage hypotheses. -/
theorem dualDefect_eq_zero_of_unramFLComparisonData_wittFq
    {ℓ : ℕ} [ThePrime ℓ] [Γ : GroupOverGp ℓ] [TopologicalSpace Γ]
    {O : CoeffRing ℓ} {L : GalLattice O Γ}
    {Q m h μ G b δ η W : ℕ}
    {th : (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → Prop} {ε : (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → ℤˣ}
    {U U' : (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → Finset ℤ}
    (h_sizes : ShadowCrystallineSizes Q m h G b δ η W)
    (h_seven : 7 ≤ ℓ)
    (h_open : Topology.IsOpenEmbedding Γ.overGp.toGp)
    (hL : InClass ⊤ ⊥ U' L)
    (hU : ∀ g : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ], ShadowFitsWindows η (-ε g) ((if th g then b else G) + δ) W (U g))
    (hU' : ∀ g : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ], ShadowFitsWindows η (ε g) ((if th g then b else G) + δ) W (U' g))
    (_h_jumps : ShadowHasFewLowJumps L h μ η U U' ∨ ∀ g : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ], U' g ⊆ Finset.Icc (-η : ℤ) 0)
    (h_loss : 2 * b < ℓ)
    -- Unramified base `(k, ι, hfix, hψ_K0)` and Lubin–Tate embedding `WittFq f ↪ O' ≥ O`:
    {k : Type} [Field k] [Fintype k] [CharP k ℓ] (hperf : Function.Surjective (frobenius k ℓ))
    (ι : k →+* OFlat (p := ℓ))
    (hfix : ∀ (g : Γ) (a : k), toGp g • ι a = ι a)
    (hψ_K0 : ∀ g : Gp ℓ, (∀ a : k, g • ι a = ι a) → g ∈ Set.range (toGp : Γ → Gp ℓ))
    (data : UnramFLIntegralComparisonData ℓ (by omega : 5 ≤ ℓ) Γ k hperf ι hfix hψ_K0)
    {O' : CoeffRing ℓ} (hle : O ≤ O')
    (ιW_k : WittVector ℓ k →+* (O' : Type))
    (f : ℕ+) (hfix_witt : ∀ (g : Γ) (r : WittFq f), toGp g • wittFqEmb f r = wittFqEmb f r)
    (ιW : WittFq f →ₐ[ℤ_[ℓ]] O')
    (ε_base : Fin f.val → ℤˣ)
    (hε_factor : ∀ γ' : O' →ₐ[ℤ_[ℓ]] ℂ_[ℓ],
      ∃ j : Fin f.val, γ'.comp ιW = wittFqEmbAt f j ∧
        ε (γ'.comp (Subalgebra.inclusion hle)) = ε_base j) :
    dualDefect (InClass ⊤ ⊥ U) L = 0 := by
  let _ : IsTopologicalGroup Γ := isTopologicalGroup_of_openEmb_bridge h_open
  let _ : Algebra O O' := (Subalgebra.inclusion hle).toAlgebra
  let _ : IsScalarTower ℤ_[ℓ] O O' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨r, hr1⟩ := CoeffRing.exists_retraction_of_le (p := ℓ) hle
  obtain ⟨χ_tw, hcris_tw, _, hbridge⟩ :=
    exists_crystalline_twistChar_wittFq_bridge_of_tateDual (p := ℓ)
      (tateDualStability_unramified (isUnramifiedBaseCF_of_residue_stabilizer ι hψ_K0)) hle f hfix_witt ιW h_sizes h_loss hU hU' ε_base hε_factor
  have hcyc_cris : IsCrystalline (GalLattice.mk (O' : Type) (actionRep O' O' χ)).ρ :=
    isAdmissible_of_cyclotomicGp_zpow (Γ := Γ) 1 (fun g x => by simp [actionRep, Units.smul_def])
  have hC_cris : IsCrystalline (twistLattice (GalLattice.mk (O' : Type) (actionRep O' O' χ)) χ_tw).ρ :=
    twistLattice_isCrystalline hcyc_cris hcris_tw
  rw [dualDefect_eq_zero_iff]
  intro x hx Y P hY y hy
  obtain ⟨⟨hB_cris, hE₁_cris, hL_cris, hE₂_cris⟩, hweights⟩ := hbridge Y L hY hL y hy x hx
  let Y' := baseChangeLattice (p := ℓ) O' Y
  let L' := baseChangeLattice (p := ℓ) O' L
  let y' := baseChangeCocycle (p := ℓ) O' y
  let x' := baseChangeCocycle (p := ℓ) O' x
  let hy' := baseChangeCocycle_mem_crysCocycles (O' := O') hy
  let hx' := baseChangeCocycle_mem_crysCocycles (O' := O') hx
  let P' := baseChangePairingOfRetraction (p := ℓ) O' r P
  have hdiag_cont : Continuous (fun g : Γ => zmodPowToUnits P'.exponent (P'.modPairing (y' g) (x' g))) := by
    have hfun : (fun g : Γ => zmodPowToUnits P'.exponent (P'.modPairing (y' g) (x' g))) =
        (fun g : Γ => zmodPowToUnits P.exponent (P.modPairing (y g) (x g))) := by
      funext g
      change zmodPowToUnits P.exponent (P'.modPairing ((1 : (O' : Type)) ⊗ₜ[O] y g) ((1 : (O' : Type)) ⊗ₜ[O] x g)) = _
      rw [baseChangePairingOfRetraction_modPairing (p := ℓ) r hr1 P]
    rw [hfun]
    exact crysCocycles_modPairing_diag_continuous (p := ℓ) h_open hY.isPotentiallyCrystalline
      hL.isPotentiallyCrystalline P hy hx
  have hcup' : P'.IsCupCoboundary y' x' :=
    isCupCoboundary_of_unramFLComparisonData_and_twist h_open.continuous hperf ι hfix hψ_K0 data ιW_k P' hy' hx'
      hdiag_cont χ_tw hcris_tw hC_cris hB_cris hE₁_cris hL_cris hE₂_cris
      (overZp_jump_in_fl_range (T := GalLattice.mk (O' : Type) (charRep χ_tw)) hcris_tw
        (fun γ' k hk => (hweights γ' k).1 hk))
      (overZp_jump_in_fl_range (T := twistLattice (GalLattice.mk (O' : Type) (actionRep O' O' χ)) χ_tw)
        hC_cris (fun γ' k hk => (hweights γ' k).2.1 hk))
      (overZp_jump_in_fl_range (T := twistLattice Y' χ_tw) hB_cris (fun γ' k hk => (hweights γ' k).2.2.1 hk))
      (overZp_jump_in_fl_range (T := twistLattice (extLatticeY Y' y' hy') χ_tw) hE₁_cris
        (fun γ' k hk => (hweights γ' k).2.2.2.1 hk))
      (overZp_jump_in_fl_range (T := twistLattice L'.tateDual χ_tw) hL_cris
        (fun γ' k hk => (hweights γ' k).2.2.2.2.1 hk))
      (overZp_jump_in_fl_range (T := twistLattice (extLatticeXDual L' x' hx') χ_tw) hE₂_cris
        (fun γ' k hk => (hweights γ' k).2.2.2.2.2 hk))
  exact isCupCoboundary_descent_of_retraction (p := ℓ) r hr1 P y x hcup'

open scoped Classical in
/-- **Main Bridge Theorem (`local:fl-zero`, Constant-`ε` / `O' = O` Specialization):**
When `ε` is constant (`∀ g, ε g = ε₀`), requires no coefficient extension (`O' = O`) and no
`WittFq f` embedding: proves `dualDefect (InClass ⊤ ⊥ U) L = 0` from
`UnramFLIntegralComparisonData` + `ιW_k : W(k) →+* O` + the exact `v = 0`, `2 * b < ℓ` hypotheses. -/
theorem dualDefect_eq_zero_of_unramFLComparisonData_constEps
    {ℓ : ℕ} [ThePrime ℓ] [Γ : GroupOverGp ℓ] [TopologicalSpace Γ]
    {O : CoeffRing ℓ} {L : GalLattice O Γ}
    {Q m h μ G b δ η W : ℕ}
    {th : (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → Prop} {ε : (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → ℤˣ}
    {U U' : (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → Finset ℤ}
    (h_sizes : ShadowCrystallineSizes Q m h G b δ η W)
    (h_seven : 7 ≤ ℓ)
    (h_open : Topology.IsOpenEmbedding Γ.overGp.toGp)
    (hL : InClass ⊤ ⊥ U' L)
    (hU : ∀ g : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ], ShadowFitsWindows η (-ε g) ((if th g then b else G) + δ) W (U g))
    (hU' : ∀ g : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ], ShadowFitsWindows η (ε g) ((if th g then b else G) + δ) W (U' g))
    (_h_jumps : ShadowHasFewLowJumps L h μ η U U' ∨ ∀ g : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ], U' g ⊆ Finset.Icc (-η : ℤ) 0)
    (h_loss : 2 * b < ℓ)
    (ε₀ : ℤˣ) (hε_const : ∀ g : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ], ε g = ε₀)
    {k : Type} [Field k] [Fintype k] [CharP k ℓ] (hperf : Function.Surjective (frobenius k ℓ))
    (ι : k →+* OFlat (p := ℓ))
    (hfix : ∀ (g : Γ) (a : k), toGp g • ι a = ι a)
    (hψ_K0 : ∀ g : Gp ℓ, (∀ a : k, g • ι a = ι a) → g ∈ Set.range (toGp : Γ → Gp ℓ))
    (data : UnramFLIntegralComparisonData ℓ (by omega : 5 ≤ ℓ) Γ k hperf ι hfix hψ_K0)
    (ιW_k : WittVector ℓ k →+* (O : Type)) :
    dualDefect (InClass ⊤ ⊥ U) L = 0 := by
  let _ : IsTopologicalGroup Γ := isTopologicalGroup_of_openEmb_bridge h_open
  obtain ⟨χ_tw, hcris_tw, _, hbridge⟩ :=
    exists_crystalline_twistChar_constEps_bridge_of_tateDual (p := ℓ) (Γ := Γ)
      (tateDualStability_unramified (isUnramifiedBaseCF_of_residue_stabilizer ι hψ_K0)) h_sizes h_loss hU hU' ε₀ hε_const
  have hcyc_cris : IsCrystalline (GalLattice.mk (O : Type) (actionRep O O χ)).ρ :=
    isAdmissible_of_cyclotomicGp_zpow (Γ := Γ) 1 (fun g x => by simp [actionRep, Units.smul_def])
  have hC_cris : IsCrystalline (twistLattice (GalLattice.mk (O : Type) (actionRep O O χ)) χ_tw).ρ :=
    twistLattice_isCrystalline hcyc_cris hcris_tw
  rw [dualDefect_eq_zero_iff]
  intro x hx Y P hY y hy
  obtain ⟨⟨hB_cris, hE₁_cris, hL_cris, hE₂_cris⟩, hweights⟩ := hbridge Y L hY hL y hy x hx
  have hdiag_cont : Continuous (fun g : Γ => zmodPowToUnits P.exponent (P.modPairing (y g) (x g))) :=
    crysCocycles_modPairing_diag_continuous (p := ℓ) h_open hY.isPotentiallyCrystalline
      hL.isPotentiallyCrystalline P hy hx
  exact isCupCoboundary_of_unramFLComparisonData_and_twist h_open.continuous hperf ι hfix hψ_K0 data ιW_k P hy hx
    hdiag_cont χ_tw hcris_tw hC_cris hB_cris hE₁_cris hL_cris hE₂_cris
    (overZp_jump_in_fl_range (T := GalLattice.mk (O : Type) (charRep χ_tw)) hcris_tw
      (fun γ k hk => (hweights γ k).1 hk))
    (overZp_jump_in_fl_range (T := twistLattice (GalLattice.mk (O : Type) (actionRep O O χ)) χ_tw)
      hC_cris (fun γ k hk => (hweights γ k).2.1 hk))
    (overZp_jump_in_fl_range (T := twistLattice Y χ_tw) hB_cris (fun γ k hk => (hweights γ k).2.2.1 hk))
    (overZp_jump_in_fl_range (T := twistLattice (extLatticeY Y y hy) χ_tw) hE₁_cris
      (fun γ k hk => (hweights γ k).2.2.2.1 hk))
    (overZp_jump_in_fl_range (T := twistLattice L.tateDual χ_tw) hL_cris
      (fun γ k hk => (hweights γ k).2.2.2.2.1 hk))
    (overZp_jump_in_fl_range (T := twistLattice (extLatticeXDual L x hx) χ_tw) hE₂_cris
      (fun γ k hk => (hweights γ k).2.2.2.2.2 hk))

end EndToEndDualDefectZero

end New.Congruences.FontaineLaffaille
