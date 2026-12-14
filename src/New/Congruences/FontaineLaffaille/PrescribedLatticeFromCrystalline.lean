/-
Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
-/
import New.Congruences.FontaineLaffaille.UnramifiedCarrierBridge
import New.Congruences.FontaineLaffaille.HodgeFiltrationFromJumps
import New.Congruences.FontaineLaffaille.PulledBackLattice
import New.Congruences.FontaineLaffaille.ChartRatio

/-!
# The Fontaine–Laffaille module of a crystalline lattice

Let `p ≥ 5`, `k` a finite field embedded in the tilt whose stabilizer in the local Galois group is
the image of `Γ`, and `(T, ρ)` a finite free `ℤ_p`-lattice with a crystalline action of `Γ` whose
Hodge–Tate weights lie in `[-(p - 2), 0]`.

* `exists_unramFL_realization_of_isCrystalline`: there are a finite free `p`-saturated
  Fontaine–Laffaille module `M` over `W(k)` and a `Γ`-equivariant `ℤ_p`-linear isomorphism
  `T ≃ T_cris^*(M)`.

The proof follows the integral comparison step by step. The dual of `ρ` is crystalline with Hodge
filtration in `[0, p - 2]`; its `D_cris` contains a strongly divisible lattice, whose realization
is a `Γ`-stable lattice `L₀` of full rank in `ℚ_p ⊗ T`. A rescaling of `L₀` contains `T` with finite
index, and a stable sublattice of finite index in a realization is again a realization.

* `unramFLLattice`, `unramFLLatticeEval`: the module and the comparison, chosen once for every
  lattice.
* `unramFLLatticeMod`, `unramFLLatticeEvalMod`: their reductions modulo `p^m`, with finiteness
  (`moduleFinite_unramFLLatticeMod`) and equivariance (`unramFLLatticeEvalMod_equivariant`).
  These are the fields `M`, `hfin`, `evalMod` and `evalMod_equivariant` of
  `UnramFLPrescribedLatticeData`.
* `UnramFLPrescribedLatticeData.ofGrProjective`: the prescribed-lattice data, given projectivity
  of the graded pieces of the coefficient lifts of these modules.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1600000

namespace New.Congruences.FontaineLaffaille

open New New.Period New.Lift New.Variety TensorProduct

attribute [local instance] coeffQuotAlgebraZMod

variable {p : ℕ} [hp : ThePrime p]

/-- **A lattice commensurable with a realization is a realization.** Let `L₀` be a `Γ`-stable
lattice of full rank in `ℚ_p ⊗ T` with an equivariant isomorphism onto the realization of a
finite free saturated Fontaine–Laffaille module over `𝒪_{K₀}`. Then `T` is equivariantly
isomorphic to the realization of a finite free `p`-saturated Fontaine–Laffaille module over
`W(k)`. -/
theorem exists_unramFL_realization_of_initialLattice
    (hp5 : 5 ≤ p)
    {Γ : Type} [Group Γ] [OverGp Γ p]
    {k : Type} [Field k] [Fintype k] [CharP k p]
    (ι : k →+* OFlat (p := p))
    (hfix : ∀ (g : Γ) (a : k), toGp g • ι a = ι a)
    (hψ_K0 : ∀ g : Gp p, (∀ a : k, g • ι a = ι a) →
      g ∈ Set.range (OverGp.toGp (Γ := Γ) (p := p)))
    {T : Type} [AddCommGroup T] [Module ℤ_[p] T]
    {d : ℕ} (b : Module.Basis (Fin d) ℤ_[p] T) (ρ : Representation ℤ_[p] Γ T)
    (MO : FLModule.{0, 0} (BmaxFixedInt (p := p) Γ) (BmaxFixedInt.frobHom (p := p) Γ) p)
    [Module.Finite (WittVector p k) (MO.restrictO4ToO3 ι hfix hψ_K0).Carrier]
    [Module.Free (WittVector p k) (MO.restrictO4ToO3 ι hfix hψ_K0).Carrier]
    (hsatW : ∀ (i : ℕ) (x : (MO.restrictO4ToO3 ι hfix hψ_K0).Carrier),
      (p : WittVector p k) • x ∈ (MO.restrictO4ToO3 ι hfix hψ_K0).fil i →
        x ∈ (MO.restrictO4ToO3 ι hfix hψ_K0).fil i)
    (L₀ : Submodule ℤ_[p] (ℚ_[p] ⊗[ℤ_[p]] T))
    (hL₀_gal : ∀ (g : Γ) (v : ℚ_[p] ⊗[ℤ_[p]] T), v ∈ L₀ → rationalRep (p := p) ρ g v ∈ L₀)
    (evalL₀ : L₀ ≃ₗ[ℤ_[p]] TcrisHom MO (AcrisPeriodTargetUnram (p := p) Γ))
    (hequiv₀ : ∀ (g : Γ) (ℓ₀ : L₀),
      evalL₀ (sublatticeRep (rationalRep (p := p) ρ) L₀ hL₀_gal g ℓ₀) =
        TcrisHom.galAction MO (AcrisPeriodTargetUnram (p := p) Γ) g (evalL₀ ℓ₀))
    (b₀ : Module.Basis (Fin d) ℤ_[p] L₀) :
    ∃ (M : FLModule.{0, 0} (WittVector p k) (wittFrob p k) p)
      (_ : Module.Finite (WittVector p k) M.Carrier)
      (_ : Module.Free (WittVector p k) M.Carrier)
      (_ : ∀ (i : ℕ) (x : M.Carrier), (p : WittVector p k) • x ∈ M.fil i → x ∈ M.fil i)
      (evalL : T ≃ₗ[ℤ_[p]] TcrisHom M (AcrisUnramTarget (p := p) ι (toGp (Γ := Γ)) hfix)),
      ∀ (g : Γ) (t : T), evalL (ρ g t) =
        TcrisHom.galAction M (AcrisUnramTarget (p := p) ι (toGp (Γ := Γ)) hfix) g (evalL t) := by
  classical
  have : Fact p.Prime := ⟨hp.out⟩
  let MW := MO.restrictO4ToO3 ι hfix hψ_K0
  let PW := AcrisUnramTarget (p := p) ι (toGp (Γ := Γ)) hfix
  have hd : d = Fintype.card (Fin d) := (Fintype.card_fin d).symm
  obtain ⟨bscale, n, L₀', hL₀', Lsub, hLsub, e, hpn, he⟩ :=
    prescribedLattice_rescaled_initialComparison (p := p) b L₀ hd b₀
  subst hL₀'
  subst hLsub
  let L₀' : Submodule ℤ_[p] (ℚ_[p] ⊗[ℤ_[p]] T) :=
    L₀.map ((LinearMap.lsmul ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] T)
      (((p : ℚ_[p]) ^ bscale)⁻¹)).restrictScalars ℤ_[p])
  let Lsub : Submodule ℤ_[p] L₀' :=
    (LinearMap.range (latticeEmbedV (p := p) (L := T))).comap L₀'.subtype
  let r : L₀ ≃ₗ[ℤ_[p]] L₀' := rescaleInitialSubmoduleEquiv (p := p) L₀ bscale
  let evalW : L₀' ≃ₗ[ℤ_[p]] TcrisHom MW PW :=
    (r.symm.trans evalL₀).trans (TcrisHom.acrisUnramOfWittEquiv ι hfix hψ_K0 MO)
  -- the rescaled lattice is stable
  have hstab' : ∀ (g : Γ) (v : ℚ_[p] ⊗[ℤ_[p]] T), v ∈ L₀' →
      rationalRep (p := p) ρ g v ∈ L₀' := by
    rintro g _ ⟨x, hx, rfl⟩
    exact ⟨rationalRep (p := p) ρ g x, hL₀_gal g x hx,
      (rationalRep_smul_Qp ρ g (((p : ℚ_[p]) ^ bscale)⁻¹) x).symm⟩
  let ρ' : Γ → L₀' → L₀' := fun g x => ⟨rationalRep (p := p) ρ g x.1, hstab' g x.1 x.2⟩
  have hequivW : ∀ (g : Γ) (x : L₀'), evalW (ρ' g x) = TcrisHom.galAction MW PW g (evalW x) := by
    intro g x
    have h1 : r.symm (ρ' g x) =
        sublatticeRep (rationalRep (p := p) ρ) L₀ hL₀_gal g (r.symm x) := by
      apply Subtype.ext
      change ((p : ℚ_[p]) ^ bscale) • rationalRep (p := p) ρ g x.1 =
        rationalRep (p := p) ρ g (((p : ℚ_[p]) ^ bscale) • x.1)
      exact (rationalRep_smul_Qp ρ g ((p : ℚ_[p]) ^ bscale) x.1).symm
    change TcrisHom.acrisUnramOfWittEquiv ι hfix hψ_K0 MO (evalL₀ (r.symm (ρ' g x))) =
      TcrisHom.galAction MW PW g
        (TcrisHom.acrisUnramOfWittEquiv ι hfix hψ_K0 MO (evalL₀ (r.symm x)))
    rw [h1, hequiv₀, TcrisHom.acrisUnramOfWittEquiv_galAction]
  -- the image of `T` is stable
  have hLsub_stab : ∀ (g : Γ) (x : L₀'), x ∈ Lsub → ρ' g x ∈ Lsub := by
    rintro g x ⟨ℓ, hℓ⟩
    refine ⟨ρ g ℓ, ?_⟩
    change latticeEmbedV (p := p) (ρ g ℓ) = rationalRep (p := p) ρ g x.1
    have hℓ' : latticeEmbedV (p := p) ℓ = x.1 := hℓ
    rw [← hℓ']
    rfl
  have hpn' : ∀ x : L₀', ((p : ℤ_[p]) ^ (n + 1)) • x ∈ Lsub := by
    intro x
    rw [pow_succ', mul_smul]
    exact Lsub.smul_mem _ (hpn x)
  obtain ⟨M', hfin', hfree', hsat', evalL', hequiv'⟩ :=
    TcrisHom.exists_pullback_realization_of_stable_sublattice hp5 ι (toGp (Γ := Γ)) hfix hψ_K0
      MW hsatW evalW ρ' hequivW Lsub hLsub_stab (Nat.le_add_left 1 n) hpn'
  refine ⟨M', hfin', hfree', hsat', e.trans evalL', ?_⟩
  intro g t
  have h3 : rationalRep (p := p) ρ g (e t).1.1 = latticeEmbedV (p := p) (ρ g t) := by
    rw [he t]
    rfl
  have h2 : e (ρ g t) = ⟨ρ' g (e t).1, hLsub_stab g (e t).1 (e t).2⟩ := by
    apply Subtype.ext
    apply Subtype.ext
    exact (he (ρ g t)).trans h3.symm
  change evalL' (e (ρ g t)) = TcrisHom.galAction M' PW g (evalL' (e t))
  rw [h2, hequiv']

/-- **The Fontaine–Laffaille module of a crystalline lattice.** For `p ≥ 5`, a finite residue
field whose stabilizer is the image of `Γ`, and a crystalline finite free `ℤ_p`-lattice `(T, ρ)`
with Hodge–Tate weights in `[-(p - 2), 0]`, there are a finite free `p`-saturated
Fontaine–Laffaille module `M` over `W(k)` and a `Γ`-equivariant isomorphism `T ≃ T_cris^*(M)`. -/
theorem exists_unramFL_realization_of_isCrystalline
    (hp5 : 5 ≤ p)
    {Γ : Type} [Group Γ] [OverGp Γ p]
    {k : Type} [Field k] [Fintype k] [CharP k p]
    (ι : k →+* OFlat (p := p))
    (hfix : ∀ (g : Γ) (a : k), toGp g • ι a = ι a)
    (hψ_K0 : ∀ g : Gp p, (∀ a : k, g • ι a = ι a) →
      g ∈ Set.range (OverGp.toGp (Γ := Γ) (p := p)))
    (T : Type) [AddCommGroup T] [Module ℤ_[p] T] [Module.Finite ℤ_[p] T] [Module.Free ℤ_[p] T]
    (ρ : Representation ℤ_[p] Γ T) (hcris : IsCrystalline ρ)
    (hwt : ∀ u : ℤ, jump ρ (Algebra.ofId ℤ_[p] ℂ_[p]) u ≠ 0 →
      -((p - 2 : ℕ) : ℤ) ≤ u ∧ u ≤ 0) :
    ∃ (M : FLModule.{0, 0} (WittVector p k) (wittFrob p k) p)
      (_ : Module.Finite (WittVector p k) M.Carrier)
      (_ : Module.Free (WittVector p k) M.Carrier)
      (_ : ∀ (i : ℕ) (x : M.Carrier), (p : WittVector p k) • x ∈ M.fil i → x ∈ M.fil i)
      (evalL : T ≃ₗ[ℤ_[p]] TcrisHom M (AcrisUnramTarget (p := p) ι (toGp (Γ := Γ)) hfix)),
      ∀ (g : Γ) (t : T), evalL (ρ g t) =
        TcrisHom.galAction M (AcrisUnramTarget (p := p) ι (toGp (Γ := Γ)) hfix) g (evalL t) := by
  classical
  have : Fact p.Prime := ⟨hp.out⟩
  have : PerfectRing k p := inferInstance
  -- the base is unramified, the dual is crystalline with Hodge filtration in `[0, p - 2]`
  have hunramCF : O5ChartFree.IsUnramifiedBaseCF (p := p) Γ :=
    isUnramifiedBaseCF_of_residue_stabilizer ι hψ_K0
  have hunram : IsUnramifiedBase (p := p) Γ :=
    (isUnramifiedBase_iff_isUnramifiedBaseCF (p := p) Γ).mpr hunramCF
  have hcrisD : IsCrystalline (dualRep ρ) := isCrystalline_dualRep_unramified hunramCF ρ hcris
  obtain ⟨hfil0, hfiltop⟩ := Dcris.hodgeFil_dualRep_of_jump_bounds (p := p) ρ hwt
  -- a strongly divisible lattice
  let d := Module.finrank ℤ_[p] T
  let b : Module.Basis (Fin d) ℤ_[p] T := Module.finBasis ℤ_[p] T
  have hd : d = Fintype.card (Fin d) := (Fintype.card_fin d).symm
  obtain ⟨M₀, hM₀, hM₀_fg, hM₀_full, hM₀_fin, hM₀_free, hM₀_rank⟩ :=
    Dcris.exists_isStronglyDivisibleO_of_isCrystalline (p := p) b.dualBasis hcrisD hfil0 hfiltop
      hunram
  let MO : FLModule.{0, 0} (BmaxFixedInt (p := p) Γ) (BmaxFixedInt.frobHom (p := p) Γ) p :=
    hM₀.toFLModuleO
  let MW := MO.restrictO4ToO3 ι hfix hψ_K0
  -- it is finite free of rank `d` over `W(k)`
  let bO : Module.Basis (Fin d) (BmaxFixedInt (p := p) Γ) MO.Carrier :=
    Module.finBasisOfFinrankEq (BmaxFixedInt (p := p) Γ) M₀ (hM₀_rank.trans hd.symm)
  let bW : Module.Basis (Fin d) (WittVector p k) MW.Carrier :=
    FLModule.restrictO4ToO3Basis ι hfix hψ_K0 MO bO
  have hMWfin : Module.Finite (WittVector p k) MW.Carrier := Module.Finite.of_basis bW
  have hMWfree : Module.Free (WittVector p k) MW.Carrier := Module.Free.of_basis bW
  have hrankW : Module.finrank (WittVector p k) MW.Carrier = d := by
    rw [Module.finrank_eq_card_basis bW, Fintype.card_fin]
  have hsatW := FLModule.restrictO4ToO3_sat_p_of_isSaturated ι hfix hψ_K0 MO hM₀.isSaturatedO
  -- a basis of its realization
  obtain ⟨hTfin, hTfree, hTrank⟩ :=
    TcrisHom.finite_free_unram_unconditional (p := p) ι (toGp (Γ := Γ)) hfix MW hsatW d hrankW
  let bT3 : Module.Basis (Fin d) ℤ_[p]
      (TcrisHom MW (AcrisUnramTarget (p := p) ι (toGp (Γ := Γ)) hfix)) :=
    Module.finBasisOfFinrankEq ℤ_[p] _ hTrank
  let bT : Module.Basis (Fin d) ℤ_[p] (TcrisHom MO (AcrisPeriodTargetUnram (p := p) Γ)) :=
    bT3.map (TcrisHom.acrisUnramOfWittEquiv ι hfix hψ_K0 MO).symm
  -- the initial lattice
  obtain ⟨evalL₀, hequiv₀, -, -⟩ :=
    initialLattice_unramified_realization_of_isCrystalline (p := p) b hcrisD hunram hM₀ hM₀_fg
      hM₀_full hd bT
  exact exists_unramFL_realization_of_initialLattice hp5 ι hfix hψ_K0 b ρ MO hsatW _ _ evalL₀
    hequiv₀ (bT.map evalL₀.symm)

/-! ## The chosen module and its reductions -/

section Chosen

variable (hp5 : 5 ≤ p)
  {Γ : Type} [Group Γ] [OverGp Γ p]
  {k : Type} [Field k] [Fintype k] [CharP k p]
  (ι : k →+* OFlat (p := p))
  (hfix : ∀ (g : Γ) (a : k), toGp g • ι a = ι a)
  (hψ_K0 : ∀ g : Gp p, (∀ a : k, g • ι a = ι a) →
    g ∈ Set.range (OverGp.toGp (Γ := Γ) (p := p)))
  (T : Type) [AddCommGroup T] [Module ℤ_[p] T] [Module.Finite ℤ_[p] T] [Module.Free ℤ_[p] T]
  (ρ : Representation ℤ_[p] Γ T) (hcris : IsCrystalline ρ)
  (hwt : ∀ u : ℤ, jump ρ (Algebra.ofId ℤ_[p] ℂ_[p]) u ≠ 0 →
    -((p - 2 : ℕ) : ℤ) ≤ u ∧ u ≤ 0)

/-- The Fontaine–Laffaille module over `W(k)` of a crystalline lattice. -/
def unramFLLattice : FLModule.{0, 0} (WittVector p k) (wittFrob p k) p :=
  (exists_unramFL_realization_of_isCrystalline hp5 ι hfix hψ_K0 T ρ hcris hwt).choose

instance moduleFinite_unramFLLattice :
    Module.Finite (WittVector p k) (unramFLLattice hp5 ι hfix hψ_K0 T ρ hcris hwt).Carrier :=
  (exists_unramFL_realization_of_isCrystalline hp5 ι hfix hψ_K0 T ρ hcris hwt).choose_spec.choose

instance moduleFree_unramFLLattice :
    Module.Free (WittVector p k) (unramFLLattice hp5 ι hfix hψ_K0 T ρ hcris hwt).Carrier :=
  (exists_unramFL_realization_of_isCrystalline hp5 ι hfix hψ_K0 T ρ hcris
    hwt).choose_spec.choose_spec.choose

/-- The module of a crystalline lattice is `p`-saturated. -/
theorem unramFLLattice_sat :
    ∀ (i : ℕ) (x : (unramFLLattice hp5 ι hfix hψ_K0 T ρ hcris hwt).Carrier),
      (p : WittVector p k) • x ∈ (unramFLLattice hp5 ι hfix hψ_K0 T ρ hcris hwt).fil i →
        x ∈ (unramFLLattice hp5 ι hfix hψ_K0 T ρ hcris hwt).fil i :=
  (exists_unramFL_realization_of_isCrystalline hp5 ι hfix hψ_K0 T ρ hcris
    hwt).choose_spec.choose_spec.choose_spec.choose

/-- The integral comparison `T ≃ T_cris^*(M)` of a crystalline lattice. -/
def unramFLLatticeEval :
    T ≃ₗ[ℤ_[p]] TcrisHom (unramFLLattice hp5 ι hfix hψ_K0 T ρ hcris hwt)
      (AcrisUnramTarget (p := p) ι (toGp (Γ := Γ)) hfix) :=
  (exists_unramFL_realization_of_isCrystalline hp5 ι hfix hψ_K0 T ρ hcris
    hwt).choose_spec.choose_spec.choose_spec.choose_spec.choose

/-- The integral comparison is `Γ`-equivariant. -/
theorem unramFLLatticeEval_equivariant (g : Γ) (t : T) :
    unramFLLatticeEval hp5 ι hfix hψ_K0 T ρ hcris hwt (ρ g t) =
      TcrisHom.galAction (unramFLLattice hp5 ι hfix hψ_K0 T ρ hcris hwt)
        (AcrisUnramTarget (p := p) ι (toGp (Γ := Γ)) hfix) g
        (unramFLLatticeEval hp5 ι hfix hψ_K0 T ρ hcris hwt t) :=
  (exists_unramFL_realization_of_isCrystalline hp5 ι hfix hψ_K0 T ρ hcris
    hwt).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec g t

/-- The reduction modulo `p^m` of the module of a crystalline lattice. -/
def unramFLLatticeMod (m : ℕ) :
    FLModule.{0, 0} (@WittMod p ⟨hp.out⟩ k _ m) (@WittMod.frob p ⟨hp.out⟩ k _ _ m) p :=
  (unramFLLattice hp5 ι hfix hψ_K0 T ρ hcris hwt).modPowWitt
    (unramFLLattice_sat hp5 ι hfix hψ_K0 T ρ hcris hwt) m

/-- The reductions are finite over the truncated Witt vectors. -/
theorem moduleFinite_unramFLLatticeMod (m : ℕ) :
    Module.Finite (@WittMod p ⟨hp.out⟩ k _ m)
      (unramFLLatticeMod hp5 ι hfix hψ_K0 T ρ hcris hwt m).Carrier :=
  FLModule.moduleFinite_modPowWitt_carrier _ _ m

/-- **The comparison modulo `p^m`**: `T / p^m T ≃ T_cris^*(M / p^m)`. -/
def unramFLLatticeEvalMod (m : ℕ) :
    (T ⧸ (Ideal.span {(p : ℤ_[p]) ^ m} • (⊤ : Submodule ℤ_[p] T))) ≃+
      TcrisHom (unramFLLatticeMod hp5 ι hfix hψ_K0 T ρ hcris hwt m)
        (AcrisModUnramTarget (p := p) ι m (toGp (Γ := Γ)) hfix) :=
  haveI : Fact p.Prime := ⟨hp.out⟩
  haveI : PerfectRing k p := inferInstance
  (LinearEquiv.ofBijective
    (TcrisHom.evalLModUnram (p := p) ι (toGp (Γ := Γ)) hfix
      (unramFLLattice hp5 ι hfix hψ_K0 T ρ hcris hwt)
      (unramFLLattice_sat hp5 ι hfix hψ_K0 T ρ hcris hwt)
      (unramFLLatticeEval hp5 ι hfix hψ_K0 T ρ hcris hwt).toLinearMap m)
    (TcrisHom.evalLModUnram_bijective_of_evalL_bijective_unconditional (p := p) ι
      (toGp (Γ := Γ)) hfix (unramFLLattice hp5 ι hfix hψ_K0 T ρ hcris hwt)
      (unramFLLattice_sat hp5 ι hfix hψ_K0 T ρ hcris hwt)
      (unramFLLatticeEval hp5 ι hfix hψ_K0 T ρ hcris hwt).toLinearMap
      (unramFLLatticeEval hp5 ι hfix hψ_K0 T ρ hcris hwt).bijective m)).toAddEquiv

/-- **The comparison modulo `p^m` is `Γ`-equivariant.** -/
theorem unramFLLatticeEvalMod_equivariant (m : ℕ) (g : Γ) (t : T) :
    TcrisHom.galAction _ (AcrisModUnramTarget (p := p) ι m (toGp (Γ := Γ)) hfix) g
        (unramFLLatticeEvalMod hp5 ι hfix hψ_K0 T ρ hcris hwt m (Submodule.mkQ _ t)) =
      unramFLLatticeEvalMod hp5 ι hfix hψ_K0 T ρ hcris hwt m (Submodule.mkQ _ (ρ g t)) :=
  TcrisHom.galAction_evalLModUnram (p := p) ι (toGp (Γ := Γ)) hfix
    (unramFLLattice hp5 ι hfix hψ_K0 T ρ hcris hwt)
    (unramFLLattice_sat hp5 ι hfix hψ_K0 T ρ hcris hwt)
    (unramFLLatticeEval hp5 ι hfix hψ_K0 T ρ hcris hwt).toLinearMap (fun g t => ρ g t)
    (unramFLLatticeEval_equivariant hp5 ι hfix hψ_K0 T ρ hcris hwt) m g t

end Chosen

/-- **The prescribed-lattice data from projectivity of the graded pieces.** The modules, their
finiteness, the comparison isomorphisms at every level and their equivariance are those of
`unramFLLatticeMod`. The one remaining field is taken as the argument. -/
def UnramFLPrescribedLatticeData.ofGrProjective
    (hp5 : 5 ≤ p)
    {Γ : Type} [Group Γ] [OverGp Γ p]
    {k : Type} [Field k] [Fintype k] [CharP k p]
    (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p))
    (hfix : ∀ (g : Γ) (a : k), toGp g • ι a = ι a)
    (hψ_K0 : ∀ g : Gp p, (∀ a : k, g • ι a = ι a) →
      g ∈ Set.range (OverGp.toGp (Γ := Γ) (p := p)))
    (hgr : ∀ {O' : CoeffRing p} (_ιW_k : WittVector p k →+* (O' : Type))
      (T : GalLattice O' Γ) (hcris : IsCrystalline (overZp T.ρ))
      (hwt : ∀ u : ℤ, jump (overZp T.ρ) (Algebra.ofId ℤ_[p] ℂ_[p]) u ≠ 0 →
        -((p - 2 : ℕ) : ℤ) ≤ u ∧ u ≤ 0)
      (m : ℕ)
      (lift : LiftedUnramFLModule (p := p) hperf
        (AcrisModUnramTarget (p := p) ι m toGp hfix) T
        (unramFLLatticeMod hp5 ι hfix hψ_K0 T.Carrier (overZp T.ρ) hcris hwt m)),
      ∀ i : ℕ, i < p - 1 →
        Module.Projective
          (@UnramCoeffRing p ⟨hp.out⟩ k _ m ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m}) _ _)
          (lift.M_unram.gr i)) :
    UnramFLPrescribedLatticeData p Γ k hperf ι hfix where
  M := fun T _ _ _ _ ρ hcris hwt m => unramFLLatticeMod hp5 ι hfix hψ_K0 T ρ hcris hwt m
  hfin := fun T _ _ _ _ ρ hcris hwt m =>
    moduleFinite_unramFLLatticeMod hp5 ι hfix hψ_K0 T ρ hcris hwt m
  evalMod := fun T _ _ _ _ ρ hcris hwt m =>
    unramFLLatticeEvalMod hp5 ι hfix hψ_K0 T ρ hcris hwt m
  evalMod_equivariant := fun T _ _ _ _ ρ hcris hwt m g t =>
    unramFLLatticeEvalMod_equivariant hp5 ι hfix hψ_K0 T ρ hcris hwt m g t
  gr_projective := hgr

end New.Congruences.FontaineLaffaille
