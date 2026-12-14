/-
Copyright (c) 2026 Park Junhu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Park Junhu
-/
import New.Congruences.FontaineLaffaille.InitialIntegralRealization
import New.Congruences.FontaineLaffaille.FontaineWeakAdmissibility

/-!
# `B_cris`-Comparison Isomorphism from `New.Period.IsCrystalline`

Derives the `B_cris`-comparison isomorphism `eComp` and all four compatibility hypotheses
(`heComp_gal`, `heComp_frob`, `heComp_toBmax`, `hfil0`) of
`InitialIntegralRealization.initialLattice_acrisIntegralLift_and_evalL_bijective`
from `New.Period.IsCrystalline`:

1. **Frobenius Descent `B_max → B_cris` (`Bcris.frob_frobToBcris`)**:
   - `Bcris.frob (Bmax.frobToBcris b) = Bmax.frobToBcris (frobEnd b)` and
     `Bmax.frobToBcris (Bcris.toBmax c) = Bcris.frob c`.
   - `BmaxFixed.eq_Qp_of_surjective_toGp`: whenever `toGp : Γ →* Gp p` is surjective
     (in particular `Γ = Gp p`), `BmaxFixed Γ = ℚ_[p]`.

2. **`B_cris`-Comparison Isomorphism `eComp`**:
   - From `Dcris.compEquiv_of_isCrystalline` (`Bmax ⊗ D_cris ≃ Bmax ⊗ T`) and
     `Dcris.det_frobQp_ne_zero_of_isCrystalline` (`φ` is bijective on `D_cris`),
     define `eComp (1 ⊗ₜ m) := (Bmax.frobToBcris ⊗ id) ((φ⁻¹ m).1)`.
   - Its matrix over `B_cris` is `(P * A⁻¹).map Bmax.frobToBcris`, whose inverse is
     `(A * P⁻¹).map Bmax.frobToBcris`, proving bijectivity over `B_cris` directly.
   - Proves `heComp_toBmax`, `heComp_gal`, and `heComp_frob`.

3. **Filteredness of `eComp.symm` & `hfil0`**:
   - Uses an adapted `K₀`-basis `B` of `D_cris(ρ)` (`exists_fieldAdaptedBasis`),
     `Dcris.exists_rational_basis_of_isCrystalline`, and `Dcris.tN_eq_tH_of_isCrystalline`
     to prove `IsUnit Ptilde.det` in `B_dR⁺`, invert `Ptilde` over `B_dR⁺`, and deduce
     `eComp.symm (1 ⊗ₜ t) ∈ Fil^0(B_dR ⊗ M₀) = ∑ t^{-w_j} B_dR⁺ ⊗ Fil^{w_j} M₀`.
   - Applies `IsStronglyDivisible.compToBcrisDual_mem_BdRPlus_of_filtered` to derive `hfil0`.

4. **Application to `initialLattice_acrisIntegralLift_and_evalL_bijective`**:
   - Derives its 5 hypotheses (`eComp`, `heComp_gal`, `heComp_frob`, `heComp_toBmax`, `hfil0`)
     directly from `IsCrystalline (dualRep ρ)`.

5. **Nonzero Rank-2 Example**:
   - The derivation applied to a rank-2 crystalline representation over `Gp p`.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 400000

namespace New.Congruences.FontaineLaffaille

open New New.Period New.Lift New.Variety Submodule TensorProduct

/-! ============================================================================================
## Section 1: `B_max`–`B_cris` Frobenius Commutation & `BmaxFixed Γ = ℚ_[p]`
============================================================================================ -/

section PeriodRingCommutation

variable {p : ℕ} [hp : ThePrime p]

/-- `Bcris.frob ∘ Bmax.frobToBcris = Bmax.frobToBcris ∘ frobEnd` on `B_max`. -/
lemma Bcris.frob_frobToBcris (x : Bmax (p := p)) :
    Bcris.frob (p := p) (Bmax.frobToBcris (p := p) x) =
      Bmax.frobToBcris (p := p) (frobEnd x) := by
  have heq : (Bcris.frob (p := p)).toRingHom.comp (Bmax.frobToBcris (p := p)).toRingHom =
      (Bmax.frobToBcris (p := p)).toRingHom.comp (frobEnd : Bmax (p := p) →+* Bmax (p := p)) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (algebraMap Ainf (BPlus (p := p)) (mu (p := p))))
    apply IsLocalization.ringHom_ext (Submonoid.powers (p : Amax (p := p)))
    refine RingHom.ext fun a => ?_
    change Bcris.frob (Bmax.frobToBcris (algebraMap BPlus Bmax (algebraMap Amax BPlus a))) =
      Bmax.frobToBcris (frobEnd (algebraMap BPlus Bmax (algebraMap Amax BPlus a)))
    rw [Bmax.frobToBcris_algebraMap_bplus, BPlus.frobToBcris_algebraMap_amax,
      Bcris.frob_algebraMap, frobEnd_algebraMap, frobEnd_algebraMap,
      Bmax.frobToBcris_algebraMap_bplus, BPlus.frobToBcris_algebraMap_amax]
    congr 1
    rw [← Amax.frobToAcris_toAmax, Acris.toAmax_frobToAcris]
  exact DFunLike.congr_fun heq x

/-- `Bmax.frobToBcris ∘ Bcris.toBmax = Bcris.frob` on `B_cris`. -/
lemma Bmax.frobToBcris_toBmax (x : Bcris (p := p)) :
    Bmax.frobToBcris (p := p) (Bcris.toBmax (p := p) x) =
      Bcris.frob (p := p) x := by
  have heq : (Bmax.frobToBcris (p := p)).toRingHom.comp (Bcris.toBmax (p := p)).toRingHom =
      (Bcris.frob (p := p)).toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (Acris.tPeriod (p := p)))
    refine RingHom.ext fun a => ?_
    change Bmax.frobToBcris (Bcris.toBmax (algebraMap (Acris (p := p)) (Bcris (p := p)) a)) =
      Bcris.frob (algebraMap (Acris (p := p)) (Bcris (p := p)) a)
    rw [Bcris.toBmax_algebraMap, Bcris.frob_algebraMap]
    change Bmax.frobToBcris (algebraMap BPlus Bmax (algebraMap Amax BPlus (Acris.toAmax a))) = _
    rw [Bmax.frobToBcris_algebraMap_bplus, BPlus.frobToBcris_algebraMap_amax,
      Amax.frobToAcris_toAmax]
  exact DFunLike.congr_fun heq x

/-- Whenever `toGp : Γ →* Gp p` is surjective (in particular `Γ = Gp p`), every element of
`BmaxFixed Γ` lies in `ℚ_[p]`. -/
theorem BmaxFixed.eq_Qp_of_surjective_toGp
    {Γ : Type*} [Group Γ] [OverGp Γ p]
    (hsurj : Function.Surjective (OverGp.toGp (Γ := Γ) (p := p)))
    (c : BmaxFixed (p := p) Γ) :
    ∃ q : ℚ_[p], algebraMap ℚ_[p] (Bmax (p := p)) q = c.1 := by
  have hfixed_gp : ∀ g : Gp p, g • c.1 = c.1 := by
    intro g
    obtain ⟨γ, rfl⟩ := hsurj g
    exact c.2 γ
  rcases BmaxFixed.mem_BdRPlus (p := p) c with ⟨y, hy⟩
  have htheta_fix : ∀ g : Gp p, g • thetaBdR (p := p) y = thetaBdR (p := p) y := fun g => by
    rw [← thetaBdR_smul]
    congr 1
    apply IsFractionRing.injective (BdRPlus (p := p)) (BdR (p := p))
    rw [show algebraMap (BdRPlus (p := p)) (BdR (p := p)) (g • y) =
          g • algebraMap (BdRPlus (p := p)) (BdR (p := p)) y from
        (smul_algebraMap_eq_algebraMap_smul g y).symm,
      hy, smul_algebraMap_eq_algebraMap_smul, hfixed_gp g]
  have htheta_fix_Γ : ∀ γ : Γ, toGp γ • thetaBdR (p := p) y = thetaBdR (p := p) y := fun γ =>
    htheta_fix (toGp γ)
  obtain ⟨a, ha_loc, hya⟩ := (forall_smul_eq_iff_mem_localFieldOf Γ).mp htheta_fix_Γ
  obtain ⟨q, rfl⟩ : ∃ q : ℚ_[p], algebraMap ℚ_[p] (PadicAlgCl p) q = a := by
    have hmem_bot : a ∈ (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p)) :=
      (fixedFieldOf_fixingSubgroup (Γ := Gp p) (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p))).le
        fun ⟨g, _⟩ => by
          obtain ⟨γ, rfl⟩ := hsurj g
          exact (mem_localFieldOf (Γ := Γ)).mp ha_loc γ
    exact IntermediateField.mem_bot.mp hmem_bot
  refine ⟨q, ?_⟩
  by_contra hne
  have hdiff_ne : (c - algebraMap ℚ_[p] (BmaxFixed (p := p) Γ) q) ≠ 0 := by
    intro h0
    apply hne
    have := congrArg Subtype.val h0
    exact (sub_eq_zero.mp this).symm
  have hdiff_unit : IsUnit (y - algebraMap ℚ_[p] (BdRPlus (p := p)) q) := by
    rcases BmaxFixed.mem_BdRPlus (p := p)
      (c - algebraMap ℚ_[p] (BmaxFixed (p := p) Γ) q)⁻¹ with ⟨z, hz⟩
    refine isUnit_iff_exists_inv.mpr ⟨z, ?_⟩
    apply IsFractionRing.injective (BdRPlus (p := p)) (BdR (p := p))
    rw [map_mul, map_sub, map_one, hy, hz,
      ← IsScalarTower.algebraMap_apply ℚ_[p] (BdRPlus (p := p)) (BdR (p := p)),
      IsScalarTower.algebraMap_apply ℚ_[p] (Bmax (p := p)) (BdR (p := p)),
      ← map_sub, ← map_mul]
    change algebraMap (Bmax (p := p)) (BdR (p := p))
      ((c - algebraMap ℚ_[p] (BmaxFixed (p := p) Γ) q) *
        (c - algebraMap ℚ_[p] (BmaxFixed (p := p) Γ) q)⁻¹).1 = 1
    rw [mul_inv_cancel₀ hdiff_ne]; exact map_one _
  have htheta_ne : thetaBdR (p := p) (y - algebraMap ℚ_[p] (BdRPlus (p := p)) q) ≠ 0 :=
    BdRPlus.isUnit_iff.mp hdiff_unit
  apply htheta_ne
  rw [map_sub, hya, AlgHom.commutes (thetaBdR (p := p)) q]
  change algebraMap (PadicAlgCl p) ℂ_[p] (algebraMap ℚ_[p] (PadicAlgCl p) q) -
    algebraMap ℚ_[p] ℂ_[p] q = 0
  rw [← IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) ℂ_[p], sub_self]

/-- `ℚ_[p] ≃ₐ[ℚ_[p]] BmaxFixed Γ` whenever every element of `BmaxFixed Γ` lies in `ℚ_[p]`. -/
def BmaxFixed.algEquivQp
    {Γ : Type*} [Group Γ] [OverGp Γ p]
    (hK0 : ∀ c : BmaxFixed (p := p) Γ, ∃ q : ℚ_[p], algebraMap ℚ_[p] (Bmax (p := p)) q = c.1) :
    ℚ_[p] ≃ₐ[ℚ_[p]] BmaxFixed (p := p) Γ :=
  AlgEquiv.ofBijective (Algebra.ofId ℚ_[p] (BmaxFixed (p := p) Γ))
    ⟨(algebraMap ℚ_[p] (BmaxFixed (p := p) Γ)).injective, fun c => by
      obtain ⟨q, hq⟩ := hK0 c
      exact ⟨q, Subtype.ext hq⟩⟩

/-- Helper: every `q : ℚ_[p]` can be cleared of denominators by a power of `p`. -/
private lemma exists_pow_p_mul_mem_zp (q : ℚ_[p]) :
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

end PeriodRingCommutation

/-! ============================================================================================
## Section 2: `B_cris`-Comparison Isomorphism `eComp` from `IsCrystalline`
============================================================================================ -/

section BcrisComparison

variable {p : ℕ} [hp : ThePrime p] {Γ : Type*} [Group Γ] [OverGp Γ p]
variable {T : Type*} [AddCommGroup T] [Module ℤ_[p] T]

/-- `D_cris(ρ)` is finite-dimensional over `ℚ_[p]` (of dimension `Fintype.card ι`) whenever
`ρ` is crystalline on a finite free `ℤ_[p]`-module `T` and `BmaxFixed Γ = ℚ_[p]`. -/
theorem Dcris.finiteDimensional_and_finrank_of_isCrystalline
    {ι : Type*} [Fintype ι] (bT : Module.Basis ι ℤ_[p] T)
    {ρ : Representation ℤ_[p] Γ T} (hcris : IsCrystalline (p := p) ρ)
    (hK0 : ∀ c : BmaxFixed (p := p) Γ, ∃ q : ℚ_[p], algebraMap ℚ_[p] (Bmax (p := p)) q = c.1)
    (hunram : IsUnramifiedBase (p := p) Γ) :
    FiniteDimensional ℚ_[p] (Dcris (p := p) ρ) ∧
      Module.finrank ℚ_[p] (Dcris (p := p) ρ) = Fintype.card ι := by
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
  have hfd_base : FiniteDimensional ℚ_[p] (BmaxFixed (p := p) Γ) :=
    Module.Finite.equiv (BmaxFixed.algEquivQp (p := p) hK0).toLinearEquiv
  have _ : Module.Free ℚ_[p] (BmaxFixed (p := p) Γ) :=
    Module.Free.of_equiv (BmaxFixed.algEquivQp (p := p) hK0).toLinearEquiv
  have hfd_Qp : FiniteDimensional ℚ_[p] (Dcris (p := p) ρ) :=
    Module.Finite.trans (BmaxFixed (p := p) Γ) (Dcris (p := p) ρ)
  have hrank_K0 : Module.finrank (BmaxFixed (p := p) Γ) (Dcris (p := p) ρ) = Fintype.card ι := by
    simpa using Module.finrank_eq_card_basis wι
  have hrank_base : Module.finrank ℚ_[p] (BmaxFixed (p := p) Γ) = 1 := by
    rw [← (BmaxFixed.algEquivQp (p := p) hK0).toLinearEquiv.finrank_eq, Module.finrank_self]
  refine ⟨hfd_Qp, ?_⟩
  rw [← Module.finrank_mul_finrank ℚ_[p] (BmaxFixed (p := p) Γ) (Dcris (p := p) ρ),
    hrank_base, one_mul, hrank_K0]

/-- `Dcris.frobQp ρ` is a `ℚ_[p]`-linear automorphism of `D_cris(ρ)` for any crystalline `ρ`. -/
def Dcris.frobQpEquiv_of_isCrystalline
    (ρ : Representation ℤ_[p] Γ T) (hcris : IsCrystalline (p := p) ρ)
    (hunram : IsUnramifiedBase (p := p) Γ)
    [FiniteDimensional ℚ_[p] (Dcris (p := p) ρ)] :
    Dcris (p := p) ρ ≃ₗ[ℚ_[p]] Dcris (p := p) ρ :=
  LinearEquiv.ofBijective (Dcris.frobQp (p := p) ρ)
    (by
      have hdet : LinearMap.det (M := Dcris (p := p) ρ) (Dcris.frobQp (p := p) ρ) ≠ 0 :=
        Dcris.det_frobQp_ne_zero_of_isCrystalline ρ hcris hunram
      have _ : Module.Free ℚ_[p] (Dcris (p := p) ρ) :=
        Module.Free.of_divisionRing ℚ_[p] (Dcris (p := p) ρ)
      have hunit : IsUnit (Dcris.frobQp (p := p) ρ) :=
        (@LinearMap.isUnit_iff_isUnit_det ℚ_[p] _ (Dcris (p := p) ρ) _ _ _ _
          (Dcris.frobQp (p := p) ρ)).mpr (isUnit_iff_ne_zero.mpr hdet)
      rcases hunit with ⟨u, hu⟩
      have hleft : Function.LeftInverse (u⁻¹ : (Module.End ℚ_[p] (Dcris (p := p) ρ))ˣ).val
          (Dcris.frobQp (p := p) ρ) := fun x => by
        rw [← hu]
        change (u⁻¹.val * u.val) x = x
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
        rfl
      have hright : Function.RightInverse (u⁻¹ : (Module.End ℚ_[p] (Dcris (p := p) ρ))ˣ).val
          (Dcris.frobQp (p := p) ρ) := fun x => by
        rw [← hu]
        change (u.val * u⁻¹.val) x = x
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
        rfl
      exact ⟨hleft.injective, hright.surjective⟩)

@[simp]
lemma Dcris.frobQpEquiv_of_isCrystalline_apply
    (ρ : Representation ℤ_[p] Γ T) (hcris : IsCrystalline (p := p) ρ)
    (hunram : IsUnramifiedBase (p := p) Γ)
    [FiniteDimensional ℚ_[p] (Dcris (p := p) ρ)] (x : Dcris (p := p) ρ) :
    Dcris.frobQpEquiv_of_isCrystalline (p := p) ρ hcris hunram x = Dcris.frobQp (p := p) ρ x := rfl

/-- Helper: given a `ℤ_[p]`-basis `bM` of a full `ℤ_[p]`-submodule `M₀ ⊂ D_cris(ρ)`,
the underlying vectors `(bM j).1` form a `ℚ_[p]`-basis of `D_cris(ρ)`. -/
def Dcris.basisQpOfLatticeBasis
    {ρ : Representation ℤ_[p] Γ T}
    {M₀ : @Submodule ℤ_[p] (Dcris (p := p) ρ) _ _ (Dcris.moduleCoeff (p := p) ρ)}
    (hM₀ : IsStronglyDivisible (p := p) ρ M₀)
    (hM₀_full : ∀ x : Dcris (p := p) ρ, ∃ k : ℕ, ((p : ℚ_[p]) ^ k) • x ∈ M₀)
    {κ : Type*} [Fintype κ]
    (bM : Module.Basis κ ℤ_[p] (hM₀.toFLModule).Carrier) :
    Module.Basis κ ℚ_[p] (Dcris (p := p) ρ) := by
  have hindep : LinearIndependent ℚ_[p] (fun j : κ => (bM j).1) := by
    intro l₁ l₂ h12
    have hl : Finsupp.linearCombination ℚ_[p] (fun j : κ => (bM j).1) (l₁ - l₂) = 0 := by
      rw [map_sub, h12, sub_self]
    set l : κ →₀ ℚ_[p] := l₁ - l₂
    have hg : ∑ i : κ, l i • (bM i).1 = 0 := by
      rw [← Finsupp.sum_fintype l (fun i c => c • (bM i).1) (fun _ => zero_smul _ _)]
      exact hl
    choose k z hkz using fun i : κ => exists_pow_p_mul_mem_zp (p := p) (l i)
    let K : ℕ := Finset.univ.sup k
    have hsum_M : ∑ i : κ, (((p : ℤ_[p]) ^ (K - k i) * z i) • bM i) = 0 := by
      apply Subtype.ext
      have hcoe : (∑ i : κ, (((p : ℤ_[p]) ^ (K - k i) * z i) • bM i)).1 =
          ∑ i : κ, (((p : ℤ_[p]) ^ (K - k i) * z i) • (bM i).1) := by
        induction (Finset.univ : Finset κ) using Finset.cons_induction with
        | empty => rfl
        | cons a t ha ih =>
          rw [Finset.sum_cons, Finset.sum_cons]
          change (((p : ℤ_[p]) ^ (K - k a) * z a) • bM a).1 +
              (∑ i ∈ t, (((p : ℤ_[p]) ^ (K - k i) * z i) • bM i)).1 = _
          rw [ih]
          congr 1
          exact Dcris.coeffAction_zp_eq_smul (p := p) ρ _ (bM a).1
      rw [hcoe]
      have hscale : ∑ i : κ, (((p : ℤ_[p]) ^ (K - k i) * z i) • (bM i).1) =
          ((p : ℚ_[p]) ^ K) • ∑ i : κ, l i • (bM i).1 := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hle : k i ≤ K := Finset.le_sup (f := k) (Finset.mem_univ i)
        rw [← algebraMap_smul ℚ_[p], smul_smul]
        congr 1
        calc algebraMap ℤ_[p] ℚ_[p] ((p : ℤ_[p]) ^ (K - k i) * z i)
            = (p : ℚ_[p]) ^ (K - k i) * (z i : ℚ_[p]) := by simp
          _ = (p : ℚ_[p]) ^ (K - k i) * ((p : ℚ_[p]) ^ (k i) * l i) := by rw [← hkz i]
          _ = (p : ℚ_[p]) ^ K * l i := by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
      rw [hscale, hg, smul_zero]; rfl
    have hz0 : ∀ j : κ, (p : ℤ_[p]) ^ (K - k j) * z j = 0 := by
      have hlc : Finsupp.linearCombination ℤ_[p] bM
          (Finsupp.equivFunOnFinite.symm (fun i => (p : ℤ_[p]) ^ (K - k i) * z i)) = 0 := by
        rw [Finsupp.linearCombination_apply,
          Finsupp.sum_fintype _ (fun i a => a • bM i) (fun _ => zero_smul _ _)]
        simpa using hsum_M
      have h0 : Finsupp.equivFunOnFinite.symm (fun i => (p : ℤ_[p]) ^ (K - k i) * z i) = 0 :=
        bM.linearIndependent (hlc.trans (map_zero _).symm)
      intro j
      simpa using DFunLike.congr_fun h0 j
    apply sub_eq_zero.mp
    ext j
    have hmul0 : (p : ℚ_[p]) ^ K * l j = 0 := by
      have hle : k j ≤ K := Finset.le_sup (f := k) (Finset.mem_univ j)
      calc (p : ℚ_[p]) ^ K * l j
          = (p : ℚ_[p]) ^ (K - k j) * ((p : ℚ_[p]) ^ (k j) * l j) := by
            rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
        _ = (p : ℚ_[p]) ^ (K - k j) * (z j : ℚ_[p]) := by rw [hkz j]
        _ = algebraMap ℤ_[p] ℚ_[p] ((p : ℤ_[p]) ^ (K - k j) * z j) := by simp
        _ = 0 := by rw [hz0 j, map_zero]
    exact (mul_eq_zero.mp hmul0).resolve_left
      (pow_ne_zero K (Nat.cast_ne_zero.mpr hp.out.ne_zero))
  have hspan : ⊤ ≤ Submodule.span ℚ_[p] (Set.range (fun j : κ => (bM j).1)) := by
    intro x _
    obtain ⟨k, hk⟩ := hM₀_full x
    let m : (hM₀.toFLModule).Carrier := ⟨((p : ℚ_[p]) ^ k) • x, hk⟩
    have hm_eq : m = ∑ j : κ, (bM.repr m j) • bM j := (bM.sum_repr m).symm
    have hcoe : m.1 = ∑ j : κ, (algebraMap ℤ_[p] ℚ_[p] (bM.repr m j)) • (bM j).1 := by
      have h1 := congrArg Subtype.val hm_eq
      rw [h1]
      induction (Finset.univ : Finset κ) using Finset.cons_induction with
      | empty => rfl
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        change ((bM.repr m a) • bM a).1 +
            (∑ j ∈ s, (bM.repr m j) • bM j).1 = _
        rw [ih]
        congr 1
        rw [algebraMap_smul]
        exact Dcris.coeffAction_zp_eq_smul (p := p) ρ _ (bM a).1
    have hx_eq : x = ((p : ℚ_[p]) ^ k)⁻¹ • m.1 := by
      change x = ((p : ℚ_[p]) ^ k)⁻¹ • (((p : ℚ_[p]) ^ k) • x)
      rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero k (Nat.cast_ne_zero.mpr hp.out.ne_zero)), one_smul]
    rw [hx_eq, hcoe, Finset.smul_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  exact Module.Basis.mk hindep hspan

@[simp]
lemma Dcris.basisQpOfLatticeBasis_apply
    {ρ : Representation ℤ_[p] Γ T}
    {M₀ : @Submodule ℤ_[p] (Dcris (p := p) ρ) _ _ (Dcris.moduleCoeff (p := p) ρ)}
    (hM₀ : IsStronglyDivisible (p := p) ρ M₀)
    (hM₀_full : ∀ x : Dcris (p := p) ρ, ∃ k : ℕ, ((p : ℚ_[p]) ^ k) • x ∈ M₀)
    {κ : Type*} [Fintype κ]
    (bM : Module.Basis κ ℤ_[p] (hM₀.toFLModule).Carrier) (j : κ) :
    Dcris.basisQpOfLatticeBasis (p := p) hM₀ hM₀_full bM j = (bM j).1 := by
  dsimp only [Dcris.basisQpOfLatticeBasis]
  exact Module.Basis.mk_apply _ _ j

/-- Canonical lift `D_cris(ρ) →ₗ[ℤ_[p]] B_cris ⊗_{ℤ_[p]} T` via Frobenius descent:
`x ↦ (Bmax.frobToBcris ⊗ id) ((φ⁻¹ x).1)`. -/
def Dcris.liftToBcris
    (ρ : Representation ℤ_[p] Γ T) (hcris : IsCrystalline (p := p) ρ)
    (hunram : IsUnramifiedBase (p := p) Γ)
    [FiniteDimensional ℚ_[p] (Dcris (p := p) ρ)] :
    Dcris (p := p) ρ →ₗ[ℤ_[p]] (Bcris (p := p) ⊗[ℤ_[p]] T) :=
  (TensorProduct.map (Bmax.frobToBcris (p := p)).toLinearMap
      (LinearMap.id : T →ₗ[ℤ_[p]] T)).comp
    (((Dcris (p := p) ρ).subtype.restrictScalars ℤ_[p]).comp
      ((Dcris.frobQpEquiv_of_isCrystalline (p := p) ρ hcris hunram).symm.toLinearMap.restrictScalars ℤ_[p]))

lemma Dcris.liftToBcris_apply
    (ρ : Representation ℤ_[p] Γ T) (hcris : IsCrystalline (p := p) ρ)
    (hunram : IsUnramifiedBase (p := p) Γ)
    [FiniteDimensional ℚ_[p] (Dcris (p := p) ρ)] (x : Dcris (p := p) ρ) :
    Dcris.liftToBcris (p := p) ρ hcris hunram x =
      TensorProduct.map (Bmax.frobToBcris (p := p)).toLinearMap LinearMap.id
        ((Dcris.frobQpEquiv_of_isCrystalline (p := p) ρ hcris hunram).symm x).1 := rfl

/-- `Bcris.toBmax ⊗ id` sends `Dcris.liftToBcris x` back to `x.1` in `B_max ⊗ T`. -/
lemma Dcris.toBmax_liftToBcris
    (ρ : Representation ℤ_[p] Γ T) (hcris : IsCrystalline (p := p) ρ)
    (hunram : IsUnramifiedBase (p := p) Γ)
    [FiniteDimensional ℚ_[p] (Dcris (p := p) ρ)] (x : Dcris (p := p) ρ) :
    TensorProduct.map (Bcris.toBmax (p := p)).toLinearMap (LinearMap.id : T →ₗ[ℤ_[p]] T)
        (Dcris.liftToBcris (p := p) ρ hcris hunram x) = x.1 := by
  rw [Dcris.liftToBcris_apply]
  have hcomp : ∀ y : Bmax (p := p) ⊗[ℤ_[p]] T,
      TensorProduct.map (Bcris.toBmax (p := p)).toLinearMap (LinearMap.id : T →ₗ[ℤ_[p]] T)
          (TensorProduct.map (Bmax.frobToBcris (p := p)).toLinearMap LinearMap.id y) =
        tensorAction (R := ℤ_[p]) (Bmax (p := p)) ((Multiplicative.ofAdd 1, 1) : FrobGal (p := p)) 1 y := by
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul b t =>
      simp only [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, LinearMap.id_coe, id_eq,
        Bcris.toBmax_frobToBcris, tensorAction, DistribSMul.toLinearMap_apply]
      rfl
    | add y₁ y₂ hy₁ hy₂ => simp only [map_add, hy₁, hy₂]
  rw [hcomp]
  have h1 : tensorAction (R := ℤ_[p]) (Bmax (p := p)) ((Multiplicative.ofAdd 1, 1) : FrobGal (p := p)) 1
      ((Dcris.frobQpEquiv_of_isCrystalline (p := p) ρ hcris hunram).symm x).1 =
      (Dcris.frobQpEquiv_of_isCrystalline (p := p) ρ hcris hunram
        ((Dcris.frobQpEquiv_of_isCrystalline (p := p) ρ hcris hunram).symm x)).1 := rfl
  rw [h1, LinearEquiv.apply_symm_apply]

/-- `Dcris.liftToBcris x` is `Γ`-invariant in `B_cris ⊗_{ℤ_[p]} T`. -/
lemma Dcris.galAct_liftToBcris
    (ρ : Representation ℤ_[p] Γ T) (hcris : IsCrystalline (p := p) ρ)
    (hunram : IsUnramifiedBase (p := p) Γ)
    [FiniteDimensional ℚ_[p] (Dcris (p := p) ρ)] (g : Γ) (x : Dcris (p := p) ρ) :
    TensorProduct.map (Bcris.galActHom (p := p) (toGp g)).toLinearMap (ρ g)
        (Dcris.liftToBcris (p := p) ρ hcris hunram x) =
      Dcris.liftToBcris (p := p) ρ hcris hunram x := by
  rw [Dcris.liftToBcris_apply]
  have hcomm : ∀ y : Bmax (p := p) ⊗[ℤ_[p]] T,
      TensorProduct.map (Bcris.galActHom (p := p) (toGp g)).toLinearMap (ρ g)
          (TensorProduct.map (Bmax.frobToBcris (p := p)).toLinearMap LinearMap.id y) =
        TensorProduct.map (Bmax.frobToBcris (p := p)).toLinearMap LinearMap.id
          (tensorAction (Bmax (p := p)) (toGp g) (ρ g) y) := by
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul b t =>
      simp only [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, LinearMap.id_coe, id_eq,
        tensorAction, DistribSMul.toLinearMap_apply]
      rw [show Bcris.galActHom (p := p) (toGp g) (Bmax.frobToBcris (p := p) b) =
            toGp g • Bmax.frobToBcris (p := p) b from rfl,
        ← Bmax.frobToBcris_galAct]
      rfl
    | add y₁ y₂ hy₁ hy₂ => simp only [map_add, hy₁, hy₂]
  rw [hcomm, (Dcris.mem_iff ρ).mp ((Dcris.frobQpEquiv_of_isCrystalline (p := p) ρ hcris hunram).symm x).2 g]

/-- `Dcris.liftToBcris` intertwines `Dcris.frobQp ρ` with `Bcris.frob ⊗ id`. -/
lemma Dcris.frob_liftToBcris
    (ρ : Representation ℤ_[p] Γ T) (hcris : IsCrystalline (p := p) ρ)
    (hunram : IsUnramifiedBase (p := p) Γ)
    [FiniteDimensional ℚ_[p] (Dcris (p := p) ρ)] (x : Dcris (p := p) ρ) :
    Dcris.liftToBcris (p := p) ρ hcris hunram (Dcris.frobQp (p := p) ρ x) =
      TensorProduct.map (Bcris.frob (p := p)).toLinearMap (LinearMap.id : T →ₗ[ℤ_[p]] T)
        (Dcris.liftToBcris (p := p) ρ hcris hunram x) := by
  rw [Dcris.liftToBcris_apply, Dcris.liftToBcris_apply]
  have hinv : (Dcris.frobQpEquiv_of_isCrystalline (p := p) ρ hcris hunram).symm
      (Dcris.frobQp (p := p) ρ x) = x :=
    (Dcris.frobQpEquiv_of_isCrystalline (p := p) ρ hcris hunram).symm_apply_apply x
  rw [hinv]
  have hcomm : ∀ y : Bmax (p := p) ⊗[ℤ_[p]] T,
      TensorProduct.map (Bcris.frob (p := p)).toLinearMap (LinearMap.id : T →ₗ[ℤ_[p]] T)
          (TensorProduct.map (Bmax.frobToBcris (p := p)).toLinearMap LinearMap.id y) =
        TensorProduct.map (Bmax.frobToBcris (p := p)).toLinearMap LinearMap.id
          (tensorAction (R := ℤ_[p]) (Bmax (p := p)) ((Multiplicative.ofAdd 1, 1) : FrobGal (p := p)) 1 y) := by
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul b t =>
      simp only [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, LinearMap.id_coe, id_eq,
        Bcris.frob_frobToBcris, tensorAction, DistribSMul.toLinearMap_apply]
      rfl
    | add y₁ y₂ hy₁ hy₂ => simp only [map_add, hy₁, hy₂]
  rw [hcomm]
  have h1 : tensorAction (R := ℤ_[p]) (Bmax (p := p)) ((Multiplicative.ofAdd 1, 1) : FrobGal (p := p)) 1
      ((Dcris.frobQpEquiv_of_isCrystalline (p := p) ρ hcris hunram).symm x).1 =
      (Dcris.frobQpEquiv_of_isCrystalline (p := p) ρ hcris hunram
        ((Dcris.frobQpEquiv_of_isCrystalline (p := p) ρ hcris hunram).symm x)).1 := rfl
  rw [h1, LinearEquiv.apply_symm_apply]

/-- The `B_cris`-linear comparison map `B_cris ⊗_{ℤ_[p]} M₀ →ₗ[B_cris] B_cris ⊗_{ℤ_[p]} T`
sending `c ⊗ₜ m ↦ c • Dcris.liftToBcris ρ hcris hunram m.1`. -/
def IsStronglyDivisible.bcrisCompMap_of_isCrystalline
    {ρ : Representation ℤ_[p] Γ T} (hcris : IsCrystalline (p := p) ρ)
    (hunram : IsUnramifiedBase (p := p) Γ)
    [FiniteDimensional ℚ_[p] (Dcris (p := p) ρ)]
    {M₀ : @Submodule ℤ_[p] (Dcris (p := p) ρ) _ _ (Dcris.moduleCoeff (p := p) ρ)}
    (hM₀ : IsStronglyDivisible (p := p) ρ M₀) :
    (Bcris (p := p) ⊗[ℤ_[p]] (hM₀.toFLModule).Carrier) →ₗ[Bcris (p := p)]
      (Bcris (p := p) ⊗[ℤ_[p]] T) :=
  let inc : (hM₀.toFLModule).Carrier →ₗ[ℤ_[p]] Dcris (p := p) ρ :=
    { toFun := fun m => m.1
      map_add' := fun _ _ => rfl
      map_smul' := fun r m => Dcris.coeffAction_zp_eq_smul (p := p) ρ r m.1 }
  let f : (hM₀.toFLModule).Carrier →ₗ[ℤ_[p]] (Bcris (p := p) ⊗[ℤ_[p]] T) :=
    (Dcris.liftToBcris (p := p) ρ hcris hunram).comp inc
  AlgebraTensorModule.lift
    { toFun := fun c => c • f
      map_add' := fun c₁ c₂ => by ext m; exact add_smul c₁ c₂ (f m)
      map_smul' := fun r c => by
        ext m
        change (r * c) • f m = r • (c • f m)
        exact mul_smul r c (f m) }

@[simp]
lemma IsStronglyDivisible.bcrisCompMap_of_isCrystalline_tmul
    {ρ : Representation ℤ_[p] Γ T} (hcris : IsCrystalline (p := p) ρ)
    (hunram : IsUnramifiedBase (p := p) Γ)
    [FiniteDimensional ℚ_[p] (Dcris (p := p) ρ)]
    {M₀ : @Submodule ℤ_[p] (Dcris (p := p) ρ) _ _ (Dcris.moduleCoeff (p := p) ρ)}
    (hM₀ : IsStronglyDivisible (p := p) ρ M₀)
    (c : Bcris (p := p)) (m : (hM₀.toFLModule).Carrier) :
    hM₀.bcrisCompMap_of_isCrystalline hcris hunram (c ⊗ₜ[ℤ_[p]] m) =
      c • Dcris.liftToBcris (p := p) ρ hcris hunram m.1 := rfl

set_option maxHeartbeats 800000 in
/-- **`B_cris`-Comparison Isomorphism `eComp` from `New.Period.IsCrystalline`**:
For any crystalline representation `ρ` on a finite free `ℤ_[p]`-module `T` over `Γ` with
`BmaxFixed Γ = ℚ_[p]` (in particular any `Γ` with surjective `toGp`, e.g. `Γ = Gp p`),
and any finitely generated full strongly divisible lattice `M₀ ⊂ D_cris(ρ)`,
`bcrisCompMap_of_isCrystalline` is a `B_cris`-linear isomorphism. -/
def IsStronglyDivisible.bcrisCompEquiv_of_isCrystalline
    {ι : Type*} [Fintype ι] [DecidableEq ι] (bT : Module.Basis ι ℤ_[p] T)
    {ρ : Representation ℤ_[p] Γ T} (hcris : IsCrystalline (p := p) ρ)
    (hK0 : ∀ c : BmaxFixed (p := p) Γ, ∃ q : ℚ_[p], algebraMap ℚ_[p] (Bmax (p := p)) q = c.1)
    (hunram : IsUnramifiedBase (p := p) Γ)
    {M₀ : @Submodule ℤ_[p] (Dcris (p := p) ρ) _ _ (Dcris.moduleCoeff (p := p) ρ)}
    (hM₀ : IsStronglyDivisible (p := p) ρ M₀)
    (hM₀_full : ∀ x : Dcris (p := p) ρ, ∃ k : ℕ, ((p : ℚ_[p]) ^ k) • x ∈ M₀)
    [hM₀_fin : Module.Finite ℤ_[p] (hM₀.toFLModule).Carrier] :
    (Bcris (p := p) ⊗[ℤ_[p]] (hM₀.toFLModule).Carrier) ≃ₗ[Bcris (p := p)]
      (Bcris (p := p) ⊗[ℤ_[p]] T) := by
  have ⟨hfd_Qp, hrank_Qp⟩ :=
    Dcris.finiteDimensional_and_finrank_of_isCrystalline (p := p) bT hcris hK0 hunram
  haveI : FiniteDimensional ℚ_[p] (Dcris (p := p) ρ) := hfd_Qp
  -- `M₀` is finitely generated and torsion-free over the PID `ℤ_[p]`, hence finite free.
  let M_std : Submodule ℤ_[p] (Dcris (p := p) ρ) :=
    { carrier := M₀.carrier
      add_mem' := M₀.add_mem'
      zero_mem' := M₀.zero_mem'
      smul_mem' := fun c {d} hd => by
        rw [← Dcris.coeffAction_zp_eq_smul (p := p) ρ c d]
        exact M₀.smul_mem c hd }
  let eM : M_std ≃ₗ[ℤ_[p]] (hM₀.toFLModule).Carrier :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => Subtype.ext (Dcris.coeffAction_zp_eq_smul (p := p) ρ r x.1).symm }
  letI : AddCommGroup (Dcris (p := p) ρ) := Submodule.addCommGroup (Dcris (p := p) ρ)
  letI : AddCommGroup M_std := Submodule.addCommGroup M_std
  have hfin_std : Module.Finite ℤ_[p] M_std := Module.Finite.equiv eM.symm
  have htf_std : Module.IsTorsionFree ℤ_[p] M_std := by
    refine (Module.isTorsionFree_iff_smul_eq_zero (R := ℤ_[p]) (M := M_std)).mpr fun r m hrm => ?_
    have h1 : (algebraMap ℤ_[p] ℚ_[p] r) • m.1 = 0 := by
      rw [algebraMap_smul]
      exact congrArg Subtype.val hrm
    rcases smul_eq_zero.mp h1 with hr | hm
    · exact Or.inl (FaithfulSMul.algebraMap_injective ℤ_[p] ℚ_[p] (hr.trans (map_zero _).symm))
    · exact Or.inr (Subtype.ext hm)
  haveI : Module.Free ℤ_[p] M_std := Module.free_of_finite_type_torsion_free'
  let dM : ℕ := Module.finrank ℤ_[p] M_std
  let bM : Module.Basis (Fin dM) ℤ_[p] (hM₀.toFLModule).Carrier :=
    (Module.finBasis ℤ_[p] M_std).map eM
  let bM_Q : Module.Basis (Fin dM) ℚ_[p] (Dcris (p := p) ρ) :=
    Dcris.basisQpOfLatticeBasis (p := p) hM₀ hM₀_full bM
  have hd_eq : dM = Fintype.card ι := by
    have h1 : Module.finrank ℚ_[p] (Dcris (p := p) ρ) = dM := by
      simpa using Module.finrank_eq_card_basis bM_Q
    omega
  let eIdx : ι ≃ Fin dM := (Fintype.equivFin ι).trans (finCongr hd_eq.symm)
  let bT_fin : Module.Basis (Fin dM) ℤ_[p] T := bT.reindex eIdx
  -- Upgrade `bM_Q` to a `BmaxFixed Γ`-basis of `Dcris ρ`, then via `compEquiv_of_isCrystalline`
  -- to a `Bmax`-basis `bM_Bmax` of `Bmax ⊗[ℤ_[p]] T`.
  let eK0 : ℚ_[p] ≃ₐ[ℚ_[p]] BmaxFixed (p := p) Γ := BmaxFixed.algEquivQp (p := p) hK0
  let bM_K0 : Module.Basis (Fin dM) (BmaxFixed (p := p) Γ) (Dcris (p := p) ρ) :=
    Module.Basis.mk
      (v := fun j => bM_Q j)
      (by
        intro l₁ l₂ h12
        have hlc : Finsupp.linearCombination ℚ_[p] bM_Q (l₁.mapRange eK0.symm (map_zero _)) =
            Finsupp.linearCombination ℚ_[p] bM_Q (l₂.mapRange eK0.symm (map_zero _)) := by
          have hconv : ∀ l : Fin dM →₀ BmaxFixed (p := p) Γ,
              Finsupp.linearCombination ℚ_[p] bM_Q (l.mapRange eK0.symm (map_zero _)) =
                Finsupp.linearCombination (BmaxFixed (p := p) Γ) bM_Q l := fun l => by
            rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
              Finsupp.sum_fintype _ (fun i a => a • bM_Q i) (fun _ => zero_smul _ _),
              Finsupp.sum_fintype _ (fun i a => a • bM_Q i) (fun _ => zero_smul _ _)]
            refine Finset.sum_congr rfl fun k _ => ?_
            simp only [Finsupp.mapRange_apply]
            rw [← algebraMap_smul (BmaxFixed (p := p) Γ),
              show algebraMap ℚ_[p] (BmaxFixed (p := p) Γ) (eK0.symm (l k)) = eK0 (eK0.symm (l k)) from rfl,
              AlgEquiv.apply_symm_apply]
          rw [hconv l₁, hconv l₂, h12]
        have h0 := bM_Q.linearIndependent hlc
        ext k
        have hk := DFunLike.congr_fun h0 k
        simp only [Finsupp.mapRange_apply] at hk
        exact congrArg Subtype.val (eK0.symm.injective hk))
      (by
        intro x _
        have hx : x ∈ Submodule.span ℚ_[p] (Set.range bM_Q) := bM_Q.span_eq.symm ▸ Submodule.mem_top
        exact Submodule.span_le_restrictScalars ℚ_[p] (BmaxFixed (p := p) Γ) _ hx)
  have hbM_Q_apply : ∀ j : Fin dM, bM_Q j = (bM j).1 := fun j =>
    Dcris.basisQpOfLatticeBasis_apply (p := p) hM₀ hM₀_full bM j
  have hbM_K0_apply : ∀ j : Fin dM, bM_K0 j = (bM j).1 := fun j => by
    simp only [bM_K0, Module.Basis.coe_mk, hbM_Q_apply]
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
  -- Frobenius matrix `A ∈ GL_{dM}(ℚ_[p])` with inverse `A_inv`.
  let φEquiv := Dcris.frobQpEquiv_of_isCrystalline (p := p) ρ hcris hunram
  let A : Matrix (Fin dM) (Fin dM) ℚ_[p] := LinearMap.toMatrix bM_Q bM_Q φEquiv.toLinearMap
  let A_inv : Matrix (Fin dM) (Fin dM) ℚ_[p] := LinearMap.toMatrix bM_Q bM_Q φEquiv.symm.toLinearMap
  have hAAinv : A * A_inv = 1 := by
    rw [← LinearMap.toMatrix_comp]
    have hcomp : φEquiv.toLinearMap.comp φEquiv.symm.toLinearMap = LinearMap.id := by
      ext x; simp
    rw [hcomp, LinearMap.toMatrix_id]
  have hAinvA : A_inv * A = 1 := by
    rw [← LinearMap.toMatrix_comp]
    have hcomp : φEquiv.symm.toLinearMap.comp φEquiv.toLinearMap = LinearMap.id := by
      ext x; simp
    rw [hcomp, LinearMap.toMatrix_id]
  let A_Bmax : Matrix (Fin dM) (Fin dM) (Bmax (p := p)) := A.map (algebraMap ℚ_[p] (Bmax (p := p)))
  let Ainv_Bmax : Matrix (Fin dM) (Fin dM) (Bmax (p := p)) := A_inv.map (algebraMap ℚ_[p] (Bmax (p := p)))
  have hA_mul : A_Bmax * Ainv_Bmax = 1 := by
    rw [← Matrix.map_mul, hAAinv, Matrix.map_one _ (map_zero _) (map_one _)]
  have hAinv_mul : Ainv_Bmax * A_Bmax = 1 := by
    rw [← Matrix.map_mul, hAinvA, Matrix.map_one _ (map_zero _) (map_one _)]
  -- Matrix of `bcrisCompMap_of_isCrystalline` in `(bM_Bcris, bT_Bcris)` is `(P * Ainv_Bmax).map frobToBcris`.
  let bM_Bcris : Module.Basis (Fin dM) (Bcris (p := p)) (Bcris (p := p) ⊗[ℤ_[p]] (hM₀.toFLModule).Carrier) :=
    bM.baseChange (Bcris (p := p))
  let bT_Bcris : Module.Basis (Fin dM) (Bcris (p := p)) (Bcris (p := p) ⊗[ℤ_[p]] T) :=
    bT_fin.baseChange (Bcris (p := p))
  let P_cris : Matrix (Fin dM) (Fin dM) (Bcris (p := p)) :=
    (P * Ainv_Bmax).map (Bmax.frobToBcris (p := p))
  let Q_cris : Matrix (Fin dM) (Fin dM) (Bcris (p := p)) :=
    (A_Bmax * Q).map (Bmax.frobToBcris (p := p))
  have hPcris_Qcris : P_cris * Q_cris = 1 := by
    dsimp only [P_cris, Q_cris]
    rw [← Matrix.map_mul]
    have h1 : P * Ainv_Bmax * (A_Bmax * Q) = 1 := by
      rw [mul_assoc, ← mul_assoc Ainv_Bmax A_Bmax Q, hAinv_mul, one_mul, hPQ]
    rw [h1, Matrix.map_one _ (map_zero _) (map_one _)]
  have hQcris_Pcris : Q_cris * P_cris = 1 := by
    dsimp only [P_cris, Q_cris]
    rw [← Matrix.map_mul]
    have h1 : A_Bmax * Q * (P * Ainv_Bmax) = 1 := by
      rw [mul_assoc, ← mul_assoc Q P Ainv_Bmax, hQP, one_mul, hA_mul]
    rw [h1, Matrix.map_one _ (map_zero _) (map_one _)]
  -- Check `toMatrix bM_Bcris bT_Bcris (bcrisCompMap_of_isCrystalline hcris) = P_cris`.
  have hmat_eq : LinearMap.toMatrix bM_Bcris bT_Bcris
      (hM₀.bcrisCompMap_of_isCrystalline hcris hunram) = P_cris := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    have hphi_inv : (φEquiv.symm (bM j).1).1 =
        ∑ k : Fin dM, (algebraMap ℚ_[p] (Bmax (p := p)) (A_inv k j)) • (bM k).1.1 := by
      have h1 : φEquiv.symm (bM_Q j) = ∑ k : Fin dM, A_inv k j • bM_Q k := by
        conv_lhs => rw [← bM_Q.sum_repr (φEquiv.symm (bM_Q j))]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [A_inv, LinearMap.toMatrix_apply]
      have h2 := congrArg Subtype.val h1
      change (φEquiv.symm (bM j).1).1 = _
      rw [← hbM_Q_apply j, h2]
      rw [AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsm : (A_inv k j • bM_Q k).1 = (algebraMap ℚ_[p] (Bmax (p := p)) (A_inv k j)) • (bM_Q k).1 := by
        rw [algebraMap_smul]; rfl
      rw [hsm, hbM_Q_apply k]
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
      rw [show bM_Bcris j = (1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] bM j from Module.Basis.baseChange_apply _ _ _,
        IsStronglyDivisible.bcrisCompMap_of_isCrystalline_tmul, one_smul, Dcris.liftToBcris_apply]
      change TensorProduct.map (Bmax.frobToBcris (p := p)).toLinearMap LinearMap.id
          (φEquiv.symm (bM j).1).1 = _
      rw [hphi_expand, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [smul_tmul', smul_eq_mul, mul_one, TensorProduct.map_tmul]
      simp only [AlgHom.toLinearMap_apply, LinearMap.id_coe, id_eq, bT_Bcris,
        Module.Basis.baseChange_apply, smul_tmul', smul_eq_mul, mul_one, P_cris, Matrix.map_apply]
    rw [hΦ_apply, map_sum]
    simp [Module.Basis.repr_self, Finsupp.single_apply]
  -- Since `P_cris` has two-sided inverse `Q_cris`, `bcrisCompMap_of_isCrystalline` is bijective.
  refine LinearEquiv.ofBijective (hM₀.bcrisCompMap_of_isCrystalline hcris hunram) ?_
  let invMap : (Bcris (p := p) ⊗[ℤ_[p]] T) →ₗ[Bcris (p := p)]
      (Bcris (p := p) ⊗[ℤ_[p]] (hM₀.toFLModule).Carrier) :=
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
lemma IsStronglyDivisible.bcrisCompEquiv_of_isCrystalline_apply
    {ι : Type*} [Fintype ι] [DecidableEq ι] (bT : Module.Basis ι ℤ_[p] T)
    {ρ : Representation ℤ_[p] Γ T} (hcris : IsCrystalline (p := p) ρ)
    (hK0 : ∀ c : BmaxFixed (p := p) Γ, ∃ q : ℚ_[p], algebraMap ℚ_[p] (Bmax (p := p)) q = c.1)
    (hunram : IsUnramifiedBase (p := p) Γ)
    {M₀ : @Submodule ℤ_[p] (Dcris (p := p) ρ) _ _ (Dcris.moduleCoeff (p := p) ρ)}
    (hM₀ : IsStronglyDivisible (p := p) ρ M₀)
    (hM₀_full : ∀ x : Dcris (p := p) ρ, ∃ k : ℕ, ((p : ℚ_[p]) ^ k) • x ∈ M₀)
    [Module.Finite ℤ_[p] (hM₀.toFLModule).Carrier]
    (z : Bcris (p := p) ⊗[ℤ_[p]] (hM₀.toFLModule).Carrier) :
    hM₀.bcrisCompEquiv_of_isCrystalline bT hcris hK0 hunram hM₀_full z =
      @IsStronglyDivisible.bcrisCompMap_of_isCrystalline p hp Γ _ _ T _ _ ρ hcris hunram
        (Dcris.finiteDimensional_and_finrank_of_isCrystalline (p := p) bT hcris hK0 hunram).1 M₀ hM₀ z := by
  dsimp [IsStronglyDivisible.bcrisCompEquiv_of_isCrystalline]; rfl

/-- Compatibility `heComp_toBmax`: `(Bcris.toBmax ⊗ id) (eComp (1 ⊗ₜ m)) = m.1.1`. -/
theorem IsStronglyDivisible.bcrisCompEquiv_toBmax
    {ι : Type*} [Fintype ι] [DecidableEq ι] (bT : Module.Basis ι ℤ_[p] T)
    {ρ : Representation ℤ_[p] Γ T} (hcris : IsCrystalline (p := p) ρ)
    (hK0 : ∀ c : BmaxFixed (p := p) Γ, ∃ q : ℚ_[p], algebraMap ℚ_[p] (Bmax (p := p)) q = c.1)
    (hunram : IsUnramifiedBase (p := p) Γ)
    {M₀ : @Submodule ℤ_[p] (Dcris (p := p) ρ) _ _ (Dcris.moduleCoeff (p := p) ρ)}
    (hM₀ : IsStronglyDivisible (p := p) ρ M₀)
    (hM₀_full : ∀ x : Dcris (p := p) ρ, ∃ k : ℕ, ((p : ℚ_[p]) ^ k) • x ∈ M₀)
    [Module.Finite ℤ_[p] (hM₀.toFLModule).Carrier]
    (m : (hM₀.toFLModule).Carrier) :
    TensorProduct.map (Bcris.toBmax (p := p)).toLinearMap (LinearMap.id : T →ₗ[ℤ_[p]] T)
        (hM₀.bcrisCompEquiv_of_isCrystalline bT hcris hK0 hunram hM₀_full
          ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] m)) = m.1.1 := by
  have _ : FiniteDimensional ℚ_[p] (Dcris (p := p) ρ) :=
    (Dcris.finiteDimensional_and_finrank_of_isCrystalline (p := p) bT hcris hK0 hunram).1
  rw [IsStronglyDivisible.bcrisCompEquiv_of_isCrystalline_apply,
    IsStronglyDivisible.bcrisCompMap_of_isCrystalline_tmul, one_smul]
  exact Dcris.toBmax_liftToBcris (p := p) ρ hcris hunram m.1

/-- Compatibility `heComp_gal` (on `1 ⊗ₜ m`): `eComp (1 ⊗ₜ m)` is `Γ`-invariant. -/
theorem IsStronglyDivisible.bcrisCompEquiv_gal_one_tmul
    {ι : Type*} [Fintype ι] [DecidableEq ι] (bT : Module.Basis ι ℤ_[p] T)
    {ρ : Representation ℤ_[p] Γ T} (hcris : IsCrystalline (p := p) ρ)
    (hK0 : ∀ c : BmaxFixed (p := p) Γ, ∃ q : ℚ_[p], algebraMap ℚ_[p] (Bmax (p := p)) q = c.1)
    (hunram : IsUnramifiedBase (p := p) Γ)
    {M₀ : @Submodule ℤ_[p] (Dcris (p := p) ρ) _ _ (Dcris.moduleCoeff (p := p) ρ)}
    (hM₀ : IsStronglyDivisible (p := p) ρ M₀)
    (hM₀_full : ∀ x : Dcris (p := p) ρ, ∃ k : ℕ, ((p : ℚ_[p]) ^ k) • x ∈ M₀)
    [Module.Finite ℤ_[p] (hM₀.toFLModule).Carrier]
    (g : Γ) (m : (hM₀.toFLModule).Carrier) :
    TensorProduct.map (Bcris.galActHom (p := p) (toGp g)).toLinearMap (ρ g)
        (hM₀.bcrisCompEquiv_of_isCrystalline bT hcris hK0 hunram hM₀_full
          ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] m)) =
      hM₀.bcrisCompEquiv_of_isCrystalline bT hcris hK0 hunram hM₀_full
        ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] m) := by
  have _ : FiniteDimensional ℚ_[p] (Dcris (p := p) ρ) :=
    (Dcris.finiteDimensional_and_finrank_of_isCrystalline (p := p) bT hcris hK0 hunram).1
  rw [IsStronglyDivisible.bcrisCompEquiv_of_isCrystalline_apply,
    IsStronglyDivisible.bcrisCompMap_of_isCrystalline_tmul, one_smul]
  exact Dcris.galAct_liftToBcris (p := p) ρ hcris hunram g m.1

/-- Full `Γ`-equivariance of `eComp` on all `z : B_cris ⊗_{ℤ_[p]} M₀`. -/
theorem IsStronglyDivisible.bcrisCompEquiv_gal
    {ι : Type*} [Fintype ι] [DecidableEq ι] (bT : Module.Basis ι ℤ_[p] T)
    {ρ : Representation ℤ_[p] Γ T} (hcris : IsCrystalline (p := p) ρ)
    (hK0 : ∀ c : BmaxFixed (p := p) Γ, ∃ q : ℚ_[p], algebraMap ℚ_[p] (Bmax (p := p)) q = c.1)
    (hunram : IsUnramifiedBase (p := p) Γ)
    {M₀ : @Submodule ℤ_[p] (Dcris (p := p) ρ) _ _ (Dcris.moduleCoeff (p := p) ρ)}
    (hM₀ : IsStronglyDivisible (p := p) ρ M₀)
    (hM₀_full : ∀ x : Dcris (p := p) ρ, ∃ k : ℕ, ((p : ℚ_[p]) ^ k) • x ∈ M₀)
    [Module.Finite ℤ_[p] (hM₀.toFLModule).Carrier]
    (g : Γ) (z : Bcris (p := p) ⊗[ℤ_[p]] (hM₀.toFLModule).Carrier) :
    hM₀.bcrisCompEquiv_of_isCrystalline bT hcris hK0 hunram hM₀_full
        (TensorProduct.map (Bcris.galActHom (p := p) (toGp g)).toLinearMap LinearMap.id z) =
      TensorProduct.map (Bcris.galActHom (p := p) (toGp g)).toLinearMap (ρ g)
        (hM₀.bcrisCompEquiv_of_isCrystalline bT hcris hK0 hunram hM₀_full z) := by
  have hact_smul : ∀ (a : Bcris (p := p)) (w : Bcris (p := p) ⊗[ℤ_[p]] T),
      TensorProduct.map (Bcris.galActHom (p := p) (toGp g)).toLinearMap (ρ g) (a • w) =
        (Bcris.galActHom (p := p) (toGp g) a) •
          TensorProduct.map (Bcris.galActHom (p := p) (toGp g)).toLinearMap (ρ g) w := by
    intro a w
    induction w using TensorProduct.inductionOn with
    | tmul c t =>
      simp only [smul_tmul', TensorProduct.map_tmul, AlgHom.toLinearMap_apply, smul_eq_mul, map_mul]
    | add w₁ w₂ hw₁ hw₂ => simp only [smul_add, map_add, hw₁, hw₂]
  induction z using TensorProduct.inductionOn with
  | tmul c m =>
    have hcm : c ⊗ₜ[ℤ_[p]] m = c • ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] m) := by
      rw [smul_tmul', smul_eq_mul, mul_one]
    have hgm : TensorProduct.map (Bcris.galActHom (p := p) (toGp g)).toLinearMap LinearMap.id
        (c ⊗ₜ[ℤ_[p]] m) =
        (Bcris.galActHom (p := p) (toGp g) c) • ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] m) := by
      simp [smul_tmul']
    rw [hgm, map_smul, hcm, map_smul, hact_smul,
      hM₀.bcrisCompEquiv_gal_one_tmul bT hcris hK0 hunram hM₀_full g m]
  | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]

/-- Compatibility `heComp_frob` (on `1 ⊗ₜ m`): `eComp (1 ⊗ₜ Φ^0(m)) = (Bcris.frob ⊗ id) (eComp (1 ⊗ₜ m))`. -/
theorem IsStronglyDivisible.bcrisCompEquiv_frob_one_tmul
    {ι : Type*} [Fintype ι] [DecidableEq ι] (bT : Module.Basis ι ℤ_[p] T)
    {ρ : Representation ℤ_[p] Γ T} (hcris : IsCrystalline (p := p) ρ)
    (hK0 : ∀ c : BmaxFixed (p := p) Γ, ∃ q : ℚ_[p], algebraMap ℚ_[p] (Bmax (p := p)) q = c.1)
    (hunram : IsUnramifiedBase (p := p) Γ)
    {M₀ : @Submodule ℤ_[p] (Dcris (p := p) ρ) _ _ (Dcris.moduleCoeff (p := p) ρ)}
    (hM₀ : IsStronglyDivisible (p := p) ρ M₀)
    (hM₀_full : ∀ x : Dcris (p := p) ρ, ∃ k : ℕ, ((p : ℚ_[p]) ^ k) • x ∈ M₀)
    [Module.Finite ℤ_[p] (hM₀.toFLModule).Carrier]
    (m : (hM₀.toFLModule).Carrier) :
    hM₀.bcrisCompEquiv_of_isCrystalline bT hcris hK0 hunram hM₀_full
        ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]]
          ((hM₀.toFLModule).divFrob 0 ⟨m, hM₀.fil_zero m.1 m.2⟩)) =
      TensorProduct.map (Bcris.frob (p := p)).toLinearMap (LinearMap.id : T →ₗ[ℤ_[p]] T)
        (hM₀.bcrisCompEquiv_of_isCrystalline bT hcris hK0 hunram hM₀_full
          ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] m)) := by
  have _ : FiniteDimensional ℚ_[p] (Dcris (p := p) ρ) :=
    (Dcris.finiteDimensional_and_finrank_of_isCrystalline (p := p) bT hcris hK0 hunram).1
  rw [IsStronglyDivisible.bcrisCompEquiv_of_isCrystalline_apply,
    IsStronglyDivisible.bcrisCompEquiv_of_isCrystalline_apply,
    IsStronglyDivisible.bcrisCompMap_of_isCrystalline_tmul,
    IsStronglyDivisible.bcrisCompMap_of_isCrystalline_tmul, one_smul, one_smul]
  have hdiv0 : ((hM₀.toFLModule).divFrob 0 ⟨m, hM₀.fil_zero m.1 m.2⟩).1 =
      Dcris.frobQp (p := p) ρ m.1 := by
    change ((p : ℚ_[p]) ^ 0)⁻¹ • Dcris.frobQp (p := p) ρ m.1 = Dcris.frobQp (p := p) ρ m.1
    simp
  rw [hdiv0]
  exact Dcris.frob_liftToBcris (p := p) ρ hcris hunram m.1

/-- Full Frobenius compatibility of `eComp` on all `z : B_cris ⊗_{ℤ_[p]} M₀`. -/
theorem IsStronglyDivisible.bcrisCompEquiv_frob
    {ι : Type*} [Fintype ι] [DecidableEq ι] (bT : Module.Basis ι ℤ_[p] T)
    {ρ : Representation ℤ_[p] Γ T} (hcris : IsCrystalline (p := p) ρ)
    (hK0 : ∀ c : BmaxFixed (p := p) Γ, ∃ q : ℚ_[p], algebraMap ℚ_[p] (Bmax (p := p)) q = c.1)
    (hunram : IsUnramifiedBase (p := p) Γ)
    {M₀ : @Submodule ℤ_[p] (Dcris (p := p) ρ) _ _ (Dcris.moduleCoeff (p := p) ρ)}
    (hM₀ : IsStronglyDivisible (p := p) ρ M₀)
    (hM₀_full : ∀ x : Dcris (p := p) ρ, ∃ k : ℕ, ((p : ℚ_[p]) ^ k) • x ∈ M₀)
    [Module.Finite ℤ_[p] (hM₀.toFLModule).Carrier]
    (phiM : (hM₀.toFLModule).Carrier →ₗ[ℤ_[p]] (hM₀.toFLModule).Carrier)
    (hphiM : ∀ m : (hM₀.toFLModule).Carrier,
      phiM m = (hM₀.toFLModule).divFrob 0 ⟨m, hM₀.fil_zero m.1 m.2⟩)
    (z : Bcris (p := p) ⊗[ℤ_[p]] (hM₀.toFLModule).Carrier) :
    hM₀.bcrisCompEquiv_of_isCrystalline bT hcris hK0 hunram hM₀_full
        (TensorProduct.map (Bcris.frob (p := p)).toLinearMap phiM z) =
      TensorProduct.map (Bcris.frob (p := p)).toLinearMap (LinearMap.id : T →ₗ[ℤ_[p]] T)
        (hM₀.bcrisCompEquiv_of_isCrystalline bT hcris hK0 hunram hM₀_full z) := by
  have hf_smul : ∀ (a : Bcris (p := p)) (w : Bcris (p := p) ⊗[ℤ_[p]] T),
      TensorProduct.map (Bcris.frob (p := p)).toLinearMap (LinearMap.id : T →ₗ[ℤ_[p]] T) (a • w) =
        (Bcris.frob (p := p) a) •
          TensorProduct.map (Bcris.frob (p := p)).toLinearMap LinearMap.id w := by
    intro a w
    induction w using TensorProduct.inductionOn with
    | tmul c t =>
      simp only [smul_tmul', TensorProduct.map_tmul, AlgHom.toLinearMap_apply, LinearMap.id_coe,
        id_eq, smul_eq_mul, map_mul]
    | add w₁ w₂ hw₁ hw₂ => simp only [smul_add, map_add, hw₁, hw₂]
  induction z using TensorProduct.inductionOn with
  | tmul c m =>
    have hcm : c ⊗ₜ[ℤ_[p]] m = c • ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] m) := by
      rw [smul_tmul', smul_eq_mul, mul_one]
    have hfm : TensorProduct.map (Bcris.frob (p := p)).toLinearMap phiM (c ⊗ₜ[ℤ_[p]] m) =
        (Bcris.frob (p := p) c) • ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] phiM m) := by
      rw [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, smul_tmul', smul_eq_mul, mul_one]
    rw [hfm, hphiM m, map_smul, hcm, map_smul, hf_smul]
    exact congrArg (Bcris.frob (p := p) c • ·)
      (hM₀.bcrisCompEquiv_frob_one_tmul bT hcris hK0 hunram hM₀_full m)
  | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]

end BcrisComparison

/-! ============================================================================================
## Section 3: Filteredness of `eComp.symm` & `hfil0` (`B_dR⁺`-Integrality)
============================================================================================ -/

section FilteredComparison

variable {p : ℕ} [hp : ThePrime p] {Γ : Type*} [Group Γ] [OverGp Γ p]
variable {T : Type*} [AddCommGroup T] [Module ℤ_[p] T]

/-- Helper: `Dcris.hodgeFil ρ 0 = ⊤` and `Dcris.hodgeFil ρ (p - 1) = ⊥` follow
from any full strongly divisible lattice `M₀ ⊂ D_cris(ρ)`. -/
lemma Dcris.hodgeFil_zero_and_top_of_full_stronglyDivisible
    {ρ : Representation ℤ_[p] Γ T}
    {M₀ : @Submodule ℤ_[p] (Dcris (p := p) ρ) _ _ (Dcris.moduleCoeff (p := p) ρ)}
    (hM₀ : IsStronglyDivisible (p := p) ρ M₀)
    (hM₀_full : ∀ x : Dcris (p := p) ρ, ∃ k : ℕ, ((p : ℚ_[p]) ^ k) • x ∈ M₀) :
    Dcris.hodgeFil (p := p) ρ 0 = ⊤ ∧ Dcris.hodgeFil (p := p) ρ ((p - 1 : ℕ) : ℤ) = ⊥ := by
  constructor
  · rw [eq_top_iff]
    intro x _
    obtain ⟨k, hk⟩ := hM₀_full x
    have h0 : ((p : ℚ_[p]) ^ k) • x ∈ Dcris.hodgeFil (p := p) ρ 0 := hM₀.fil_zero _ hk
    have hpk : ((p : ℚ_[p]) ^ k) ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    have h1 := (Dcris.hodgeFil (p := p) ρ 0).smul_mem (algebraMap ℚ_[p] (BmaxFixed (p := p) Γ) (((p : ℚ_[p]) ^ k)⁻¹)) h0
    rw [algebraMap_smul, smul_smul, inv_mul_cancel₀ hpk, one_smul] at h1
    exact h1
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

set_option maxHeartbeats 1200000 in
/-- **Filteredness of `eComp.symm` over `B_dR`**:
For every `t : T`, the base change of `eComp.symm (1 ⊗ₜ t)` to `B_dR ⊗_{ℤ_[p]} M₀` lies in
`Fil^0(B_dR ⊗ M₀) = ∑_{j} t^{-w_j} B_dR⁺ ⊗ Fil^{w_j} M₀` with `w_j ≤ p - 1`.
Proved directly from `IsCrystalline`, `Dcris.exists_rational_basis_of_isCrystalline`, and
`Dcris.tN_eq_tH_of_isCrystalline` (no integral comparison theorem assumed). -/
theorem IsStronglyDivisible.bcrisCompEquiv_symm_filtered
    {ι : Type*} [Fintype ι] [DecidableEq ι] (bT : Module.Basis ι ℤ_[p] T)
    {ρ : Representation ℤ_[p] Γ T} (hcris : IsCrystalline (p := p) ρ)
    (hK0 : ∀ c : BmaxFixed (p := p) Γ, ∃ q : ℚ_[p], algebraMap ℚ_[p] (Bmax (p := p)) q = c.1)
    (hunram : IsUnramifiedBase (p := p) Γ)
    {M₀ : @Submodule ℤ_[p] (Dcris (p := p) ρ) _ _ (Dcris.moduleCoeff (p := p) ρ)}
    (hM₀ : IsStronglyDivisible (p := p) ρ M₀)
    (hM₀_full : ∀ x : Dcris (p := p) ρ, ∃ k : ℕ, ((p : ℚ_[p]) ^ k) • x ∈ M₀)
    [hM₀_fin : Module.Finite ℤ_[p] (hM₀.toFLModule).Carrier]
    (t : T) :
    ∃ (k : ℕ) (idx : Fin k → ℕ) (_ : ∀ j, idx j ≤ p - 1)
      (b : Fin k → BdRPlus (p := p)) (m : ∀ j, (hM₀.toFLModule).fil (idx j)),
      TensorProduct.map
          ((IsScalarTower.toAlgHom ℤ_[p] (Bmax (p := p)) (BdR (p := p))).comp
            (Bcris.toBmax (p := p))).toLinearMap
          (LinearMap.id : (hM₀.toFLModule).Carrier →ₗ[ℤ_[p]] (hM₀.toFLModule).Carrier)
          ((hM₀.bcrisCompEquiv_of_isCrystalline bT hcris hK0 hunram hM₀_full).symm
            ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] t)) =
        ∑ j : Fin k,
          ((((tUnit (p := p) ^ (-(idx j : ℤ)) : (BdR (p := p))ˣ) : BdR (p := p)) *
            algebraMap (BdRPlus (p := p)) (BdR (p := p)) (b j)) ⊗ₜ[ℤ_[p]] (m j).1) := by
  have ⟨hfd_Qp, hrank_Qp⟩ :=
    Dcris.finiteDimensional_and_finrank_of_isCrystalline (p := p) bT hcris hK0 hunram
  have _ : FiniteDimensional ℚ_[p] (Dcris (p := p) ρ) := hfd_Qp
  have _ : FiniteDimensional ℚ_[p] (BmaxFixed (p := p) Γ) :=
    Module.Finite.equiv (BmaxFixed.algEquivQp (p := p) hK0).toLinearEquiv
  have _ : FiniteDimensional (BmaxFixed (p := p) Γ) (Dcris (p := p) ρ) :=
    Module.Finite.of_restrictScalars_finite ℚ_[p] (BmaxFixed (p := p) Γ) (Dcris (p := p) ρ)
  have hrank_K0_base : Module.finrank ℚ_[p] (BmaxFixed (p := p) Γ) = 1 := by
    rw [← (BmaxFixed.algEquivQp (p := p) hK0).toLinearEquiv.finrank_eq, Module.finrank_self]
  let d : ℕ := Module.finrank (BmaxFixed (p := p) Γ) (Dcris (p := p) ρ)
  have hd_eq_Qp : d = Module.finrank ℚ_[p] (Dcris (p := p) ρ) := by
    have _ : Module.Free ℚ_[p] (BmaxFixed (p := p) Γ) :=
      Module.Free.of_divisionRing ℚ_[p] (BmaxFixed (p := p) Γ)
    have _ : Module.Free (BmaxFixed (p := p) Γ) (Dcris (p := p) ρ) :=
      Module.Free.of_divisionRing (BmaxFixed (p := p) Γ) (Dcris (p := p) ρ)
    have hmul := Module.finrank_mul_finrank ℚ_[p] (BmaxFixed (p := p) Γ) (Dcris (p := p) ρ)
    rw [hrank_K0_base, one_mul] at hmul
    exact hmul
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
    Dcris.hodgeFil_zero_and_top_of_full_stronglyDivisible (p := p) hM₀ hM₀_full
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
  have htH_eq : D.tH = ∑ j : Fin d, w j := by
    have hsum := B.sum_weight_eq
      (fun _ _ hij => Dcris.hodgeFil_antitone (p := p) ρ (Int.ofNat_le.mpr hij)) hfil_top
    have hsum_reidx : ∑ j : Fin d, w j = ∑ j : Fin B.rank, B.weight j :=
      Fintype.sum_equiv (finCongr hBrank).symm _ _ fun _ => rfl
    rw [hsum_reidx, hsum, FilteredPhiModule.tH]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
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
    rw [hrank_K0_base, one_mul] at hmul
    exact hmul.symm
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
  -- `frobEnd(P) = P * A`, so `frobEnd(δ) = a.1 * δ`.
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
  -- Step 4: Deduce `IsUnit Ptilde.det` in `BdRPlus` directly from `t_N = t_H`.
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
      rw [hrank_K0_base, Nat.cast_one, one_mul, ← htN_eq, htN_eq_tH, htH_eq]
      omega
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
  -- Expand `(1 : BdR) ⊗ₜ t` in `eBdR` with coefficients `q_l ∈ ℚ_[p] ⊂ BdRPlus`.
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
      (⟨((p : ℚ_[p]) ^ kj j) • bD j, hkj j⟩ : (hM₀.toFLModule).Carrier) ∈
        (hM₀.toFLModule).fil (w j) := by
    intro j
    show ((p : ℚ_[p]) ^ kj j) • bD j ∈ Dcris.hodgeFil (p := p) ρ (w j : ℤ)
    have h1 := (Dcris.hodgeFil (p := p) ρ (w j : ℤ)).smul_mem
      (algebraMap ℚ_[p] (BmaxFixed (p := p) Γ) ((p : ℚ_[p]) ^ kj j)) (hbD_fil j)
    rwa [algebraMap_smul] at h1
  let mVec : ∀ j : Fin d, (hM₀.toFLModule).fil (w j) :=
    fun j => ⟨⟨((p : ℚ_[p]) ^ kj j) • bD j, hkj j⟩, hm_fil j⟩
  -- `p` is a unit in `BdRPlus`, so `p^{-kj j} ∈ BdRPlus`.
  have hp_unit_plus : IsUnit (p : BdRPlus (p := p)) := by
    simpa using (BPlus.isUnit_p (p := p)).map (algebraMap (BPlus (p := p)) (BdRPlus (p := p)))
  rcases hp_unit_plus.exists_left_inv with ⟨pinv, hpinv⟩
  let bCoeff : Fin d → BdRPlus (p := p) :=
    fun j => pinv ^ kj j * ∑ l : Fin d, Qtilde j l * qCoeff l
  refine ⟨d, w, fun j => Nat.le_of_lt (hw_lt j), bCoeff, mVec, ?_⟩
  -- Step 7: Show `eCompBdR` is injective and maps both sides to `(1 : BdR) ⊗ₜ t`.
  let incM : (hM₀.toFLModule).Carrier →ₗ[ℤ_[p]] (BdR (p := p) ⊗[ℤ_[p]] T) :=
    { toFun := fun m => periodTensorMap (Bmax (p := p)) (BdR (p := p)) LinearMap.id m.1.1
      map_add' := fun m₁ m₂ => map_add _ m₁.1.1 m₂.1.1
      map_smul' := fun r m => by
        change periodTensorMap (Bmax (p := p)) (BdR (p := p)) LinearMap.id ((r • m).1.1) =
          r • periodTensorMap (Bmax (p := p)) (BdR (p := p)) LinearMap.id m.1.1
        have hsm : (r • m).1 = r • m.1 := Dcris.coeffAction_zp_eq_smul (p := p) ρ r m.1
        rw [hsm]
        change periodTensorMap (Bmax (p := p)) (BdR (p := p)) LinearMap.id (r • m.1.1) = _
        rw [← algebraMap_smul (Bmax (p := p)), map_smul, algebraMap_smul] }
  let eCompBdR : (BdR (p := p) ⊗[ℤ_[p]] (hM₀.toFLModule).Carrier) →ₗ[BdR (p := p)]
      (BdR (p := p) ⊗[ℤ_[p]] T) :=
    AlgebraTensorModule.lift
      { toFun := fun c => c • incM
        map_add' := fun c₁ c₂ => by ext m; exact add_smul c₁ c₂ (incM m)
        map_smul' := fun r c => by
          ext m
          change (r * c) • incM m = r • (c • incM m)
          exact mul_smul r c (incM m) }
  have heCompBdR_tmul : ∀ (c : BdR (p := p)) (m : (hM₀.toFLModule).Carrier),
      eCompBdR (c ⊗ₜ[ℤ_[p]] m) =
        c • periodTensorMap (Bmax (p := p)) (BdR (p := p)) LinearMap.id m.1.1 :=
    fun _ _ => rfl
  -- Prove `eCompBdR` is injective by base-changing the `Bmax`-isomorphism along `Bmax → BdR`.
  have heCompBdR_inj : Function.Injective eCompBdR := by
    let eComp := hM₀.bcrisCompEquiv_of_isCrystalline bT hcris hK0 hunram hM₀_full
    let toBdR_M : (Bcris (p := p) ⊗[ℤ_[p]] (hM₀.toFLModule).Carrier) →ₗ[ℤ_[p]]
        (BdR (p := p) ⊗[ℤ_[p]] (hM₀.toFLModule).Carrier) :=
      TensorProduct.map
        ((IsScalarTower.toAlgHom ℤ_[p] (Bmax (p := p)) (BdR (p := p))).comp
          (Bcris.toBmax (p := p))).toLinearMap
        LinearMap.id
    let toBdR_T : (Bcris (p := p) ⊗[ℤ_[p]] T) →ₗ[ℤ_[p]] (BdR (p := p) ⊗[ℤ_[p]] T) :=
      TensorProduct.map
        ((IsScalarTower.toAlgHom ℤ_[p] (Bmax (p := p)) (BdR (p := p))).comp
          (Bcris.toBmax (p := p))).toLinearMap
        LinearMap.id
    -- Construct a left inverse `invBdR : BdR ⊗ T →ₗ[BdR] BdR ⊗ M₀` from `eComp.symm`.
    let invM : T →ₗ[ℤ_[p]] (BdR (p := p) ⊗[ℤ_[p]] (hM₀.toFLModule).Carrier) :=
      toBdR_M.comp ((eComp.symm.toLinearMap.restrictScalars ℤ_[p]).comp
        (TensorProduct.mk ℤ_[p] (Bcris (p := p)) T (1 : Bcris (p := p))))
    let invBdR : (BdR (p := p) ⊗[ℤ_[p]] T) →ₗ[BdR (p := p)]
        (BdR (p := p) ⊗[ℤ_[p]] (hM₀.toFLModule).Carrier) :=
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
            AlgHom.toLinearMap_apply, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom',
            LinearMap.id_coe, id_eq, map_mul]
        | add u₁ u₂ hu₁ hu₂ => simp only [smul_add, map_add, hu₁, hu₂]
      | add w₁ w₂ hw₁ hw₂ => simp only [map_add, hw₁, hw₂]
    have hleft : ∀ z : BdR (p := p) ⊗[ℤ_[p]] (hM₀.toFLModule).Carrier,
        invBdR (eCompBdR z) = z := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul c m =>
        rw [heCompBdR_tmul, map_smul]
        have hto : periodTensorMap (Bmax (p := p)) (BdR (p := p)) LinearMap.id m.1.1 =
            toBdR_T (eComp ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] m)) := by
          rw [← hM₀.bcrisCompEquiv_toBmax bT hcris hK0 hunram hM₀_full m]
          generalize eComp ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] m) = w
          induction w using TensorProduct.inductionOn with
          | tmul c' s => rfl
          | add w₁ w₂ hw₁ hw₂ => simp only [map_add, hw₁, hw₂]
        rw [hto, hinv_toBdR_T, LinearEquiv.symm_apply_apply]
        simp only [toBdR_M, TensorProduct.map_tmul, AlgHom.toLinearMap_apply, map_one,
          LinearMap.id_coe, id_eq, smul_tmul', smul_eq_mul, mul_one]
      | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]
    exact Function.LeftInverse.injective hleft
  -- Apply `heCompBdR_inj`.
  apply heCompBdR_inj
  -- LHS under `eCompBdR` equals `(1 : BdR) ⊗ₜ t`.
  have hLHS : eCompBdR (TensorProduct.map
        ((IsScalarTower.toAlgHom ℤ_[p] (Bmax (p := p)) (BdR (p := p))).comp
          (Bcris.toBmax (p := p))).toLinearMap
        (LinearMap.id : (hM₀.toFLModule).Carrier →ₗ[ℤ_[p]] (hM₀.toFLModule).Carrier)
        ((hM₀.bcrisCompEquiv_of_isCrystalline bT hcris hK0 hunram hM₀_full).symm
          ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] t))) =
      (1 : BdR (p := p)) ⊗ₜ[ℤ_[p]] t := by
    have hcomm : ∀ z : Bcris (p := p) ⊗[ℤ_[p]] (hM₀.toFLModule).Carrier,
        eCompBdR (TensorProduct.map
            ((IsScalarTower.toAlgHom ℤ_[p] (Bmax (p := p)) (BdR (p := p))).comp
              (Bcris.toBmax (p := p))).toLinearMap
            LinearMap.id z) =
          TensorProduct.map
            ((IsScalarTower.toAlgHom ℤ_[p] (Bmax (p := p)) (BdR (p := p))).comp
              (Bcris.toBmax (p := p))).toLinearMap
            LinearMap.id (hM₀.bcrisCompEquiv_of_isCrystalline bT hcris hK0 hunram hM₀_full z) := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul c m =>
        rw [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
          IsScalarTower.coe_toAlgHom', LinearMap.id_coe, id_eq, heCompBdR_tmul,
          ← hM₀.bcrisCompEquiv_toBmax bT hcris hK0 hunram hM₀_full m,
          show c ⊗ₜ[ℤ_[p]] m = c • ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] m) by
            rw [smul_tmul', smul_eq_mul, mul_one],
          map_smul]
        generalize hM₀.bcrisCompEquiv_of_isCrystalline bT hcris hK0 hunram hM₀_full
            ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] m) = w
        induction w using TensorProduct.inductionOn with
        | tmul c' s =>
          simp only [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
            IsScalarTower.coe_toAlgHom', LinearMap.id_coe, id_eq, periodTensorMap,
            AlgebraTensorModule.map_tmul, Algebra.linearMap_apply, smul_tmul', smul_eq_mul, map_mul]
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

/-- **`hfil0` (`B_dR⁺`-Integrality of `compToBcrisDual`) from `IsCrystalline`**:
Directly combines `bcrisCompEquiv_symm_filtered` with
`InitialIntegralRealization.IsStronglyDivisible.compToBcrisDual_mem_BdRPlus_of_filtered`. -/
theorem IsStronglyDivisible.bcrisCompEquiv_compToBcrisDual_mem_BdRPlus
    {ι : Type*} [Fintype ι] [DecidableEq ι] (bT : Module.Basis ι ℤ_[p] T)
    {ρ : Representation ℤ_[p] Γ T} (hcris : IsCrystalline (p := p) ρ)
    (hK0 : ∀ c : BmaxFixed (p := p) Γ, ∃ q : ℚ_[p], algebraMap ℚ_[p] (Bmax (p := p)) q = c.1)
    (hunram : IsUnramifiedBase (p := p) Γ)
    {M₀ : @Submodule ℤ_[p] (Dcris (p := p) ρ) _ _ (Dcris.moduleCoeff (p := p) ρ)}
    (hM₀ : IsStronglyDivisible (p := p) ρ M₀)
    (hM₀_full : ∀ x : Dcris (p := p) ρ, ∃ k : ℕ, ((p : ℚ_[p]) ^ k) • x ∈ M₀)
    [Module.Finite ℤ_[p] (hM₀.toFLModule).Carrier]
    (f : TcrisHom hM₀.toFLModule ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))))
    (t : T) :
    ∃ x : BdRPlus (p := p),
      algebraMap (BdRPlus (p := p)) (BdR (p := p)) x =
        algebraMap (Bmax (p := p)) (BdR (p := p))
          (Bcris.toBmax (p := p)
            (hM₀.compToBcrisDual (hM₀.bcrisCompEquiv_of_isCrystalline bT hcris hK0 hunram hM₀_full) f t)) :=
  hM₀.compToBcrisDual_mem_BdRPlus_of_filtered
    (hM₀.bcrisCompEquiv_of_isCrystalline bT hcris hK0 hunram hM₀_full) f t
    (hM₀.bcrisCompEquiv_symm_filtered bT hcris hK0 hunram hM₀_full t)

end FilteredComparison

/-! ============================================================================================
## Section 4: Application to `initialLattice_acrisIntegralLift_and_evalL_bijective`
============================================================================================ -/

section UnconditionalIntegration

variable {p : ℕ} [hp : ThePrime p] {Γ : Type*} [Group Γ] [OverGp Γ p]

/-- **Initial Integral Lattice Realization from `New.Period.IsCrystalline`**:
This is `InitialIntegralRealization.initialLattice_acrisIntegralLift_and_evalL_bijective` with
its five hypotheses (`eComp`, `heComp_gal`, `heComp_frob`, `heComp_toBmax`, `hfil0`) derived from
`hcris : IsCrystalline (dualRep ρ)` and surjective `toGp` (e.g. `Γ = Gp p`). -/
theorem initialLattice_acrisIntegralLift_and_evalL_bijective_of_isCrystalline
    {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ_[p] L)
    {ρ : Representation ℤ_[p] Γ L}
    (hcris : IsCrystalline (p := p) (dualRep ρ))
    (hsurj : Function.Surjective (OverGp.toGp (Γ := Γ) (p := p)))
    {M₀ : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ))}
    (hM₀ : IsStronglyDivisible (p := p) (dualRep ρ) M₀)
    (hM₀_full : ∀ x : Dcris (p := p) (dualRep ρ), ∃ k : ℕ, ((p : ℚ_[p]) ^ k) • x ∈ M₀)
    [Module.Finite ℤ_[p] (hM₀.toFLModule).Carrier]
    {d : ℕ} (hd : d = Fintype.card ι)
    (bT : Module.Basis (Fin d) ℤ_[p]
      (TcrisHom hM₀.toFLModule ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))))) :
    let hK0 := BmaxFixed.eq_Qp_of_surjective_toGp (p := p) hsurj
    let hunram := isUnramifiedBase_of_surjective_toGp (p := p) hsurj
    let eComp := hM₀.bcrisCompEquiv_of_isCrystalline b.dualBasis hcris hK0 hunram hM₀_full
    let heComp_gal := hM₀.bcrisCompEquiv_gal_one_tmul b.dualBasis hcris hK0 hunram hM₀_full
    let heComp_frob := hM₀.bcrisCompEquiv_frob_one_tmul b.dualBasis hcris hK0 hunram hM₀_full
    let hfil0 := fun f i =>
      hM₀.bcrisCompEquiv_compToBcrisDual_mem_BdRPlus b.dualBasis hcris hK0 hunram hM₀_full f
        (b.dualBasis i)
    let L₀ := hM₀.initialLattice b eComp heComp_frob hfil0
    let ρ₀ := sublatticeRep (rationalRep (p := p) ρ) L₀
      (hM₀.initialLattice_gal_stable b eComp heComp_gal heComp_frob hfil0)
    ∃ (M₀_L₀ : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ₀)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ₀)))
      (hM₀_L₀ : IsStronglyDivisible (p := p) (dualRep ρ₀) M₀_L₀)
      (lift₀ : AcrisIntegralLift (p := p) ρ₀ hM₀_L₀),
      Function.Bijective lift₀.evalL ∧
      (∀ (g : Γ) (ℓ₀ : L₀), lift₀.evalL (ρ₀ g ℓ₀) =
        TcrisHom.galAction hM₀_L₀.toFLModule
          ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))) g (lift₀.evalL ℓ₀)) ∧
      (∀ (v : ℚ_[p] ⊗[ℤ_[p]] L), ∃ k : ℕ, ((p : ℚ_[p]) ^ k) • v ∈ L₀) ∧
      (hM₀_L₀.toFLModule).toFilteredModule.IsSaturated :=
  initialLattice_acrisIntegralLift_and_evalL_bijective (p := p) b hM₀
    (hM₀.bcrisCompEquiv_of_isCrystalline b.dualBasis hcris
      (BmaxFixed.eq_Qp_of_surjective_toGp (p := p) hsurj)
      (isUnramifiedBase_of_surjective_toGp (p := p) hsurj) hM₀_full)
    (hM₀.bcrisCompEquiv_gal_one_tmul b.dualBasis hcris
      (BmaxFixed.eq_Qp_of_surjective_toGp (p := p) hsurj)
      (isUnramifiedBase_of_surjective_toGp (p := p) hsurj) hM₀_full)
    (hM₀.bcrisCompEquiv_frob_one_tmul b.dualBasis hcris
      (BmaxFixed.eq_Qp_of_surjective_toGp (p := p) hsurj)
      (isUnramifiedBase_of_surjective_toGp (p := p) hsurj) hM₀_full)
    (hM₀.bcrisCompEquiv_toBmax b.dualBasis hcris
      (BmaxFixed.eq_Qp_of_surjective_toGp (p := p) hsurj)
      (isUnramifiedBase_of_surjective_toGp (p := p) hsurj) hM₀_full)
    (fun f i =>
      hM₀.bcrisCompEquiv_compToBcrisDual_mem_BdRPlus b.dualBasis hcris
        (BmaxFixed.eq_Qp_of_surjective_toGp (p := p) hsurj)
        (isUnramifiedBase_of_surjective_toGp (p := p) hsurj) hM₀_full f (b.dualBasis i))
    hd bT

/-- **Strongly Divisible Lattice and `B_cris`-Comparison**:
Given only `IsCrystalline (dualRep ρ)` with Hodge–Tate weights in `[0, p - 2]` and surjective
`toGp` (e.g. `Γ = Gp p`), produces:
- a full finitely generated strongly divisible lattice `M₀ ⊂ D_cris(dualRep ρ)`,
- the `B_cris`-comparison isomorphism `eComp`, and
- all four compatibility properties (`heComp_gal`, `heComp_frob`, `heComp_toBmax`, `hfil0`). -/
theorem exists_stronglyDivisible_and_bcrisComp_of_isCrystalline
    {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ_[p] L)
    {ρ : Representation ℤ_[p] Γ L}
    (hcris : IsCrystalline (p := p) (dualRep ρ))
    (hfil_zero : Dcris.hodgeFil (p := p) (dualRep ρ) 0 = ⊤)
    (hfil_top : Dcris.hodgeFil (p := p) (dualRep ρ) ((p - 1 : ℕ) : ℤ) = ⊥)
    (hsurj : Function.Surjective (OverGp.toGp (Γ := Γ) (p := p))) :
    ∃ (M₀ : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ)))
      (hM₀ : IsStronglyDivisible (p := p) (dualRep ρ) M₀)
      (eComp : (Bcris (p := p) ⊗[ℤ_[p]] (hM₀.toFLModule).Carrier) ≃ₗ[Bcris (p := p)]
        (Bcris (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] L)),
      (∀ (g : Γ) (m : M₀),
        TensorProduct.map (Bcris.galActHom (p := p) (toGp g)).toLinearMap (dualRep ρ g)
            (eComp ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] m)) =
          eComp ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] m)) ∧
      (∀ m : M₀,
        eComp ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]]
            ((hM₀.toFLModule).divFrob 0 ⟨m, hM₀.fil_zero m.1 m.2⟩)) =
          TensorProduct.map (Bcris.frob (p := p)).toLinearMap LinearMap.id
            (eComp ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] m))) ∧
      (∀ m : M₀,
        TensorProduct.map (Bcris.toBmax (p := p)).toLinearMap
            (LinearMap.id : Module.Dual ℤ_[p] L →ₗ[ℤ_[p]] Module.Dual ℤ_[p] L)
            (eComp ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] m)) = m.1.1) ∧
      (∀ (f : TcrisHom hM₀.toFLModule ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))))
        (i : ι), ∃ x : BdRPlus (p := p),
          algebraMap (BdRPlus (p := p)) (BdR (p := p)) x =
            algebraMap (Bmax (p := p)) (BdR (p := p))
              (Bcris.toBmax (p := p) (hM₀.compToBcrisDual eComp f (b.dualBasis i)))) := by
  have hK0 := BmaxFixed.eq_Qp_of_surjective_toGp (p := p) hsurj
  have hunram := isUnramifiedBase_of_surjective_toGp (p := p) hsurj
  have _ : FiniteDimensional ℚ_[p] (Dcris (p := p) (dualRep ρ)) :=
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
      obtain ⟨m, z, hmz⟩ := exists_pow_p_mul_mem_zp (p := p) q
      refine ⟨m + k, ?_⟩
      have h1 : ((p : ℚ_[p]) ^ (m + k)) • (q • y) = z • (((p : ℚ_[p]) ^ k) • y) := by
        rw [smul_smul, ← algebraMap_smul ℚ_[p] z, smul_smul, pow_add, mul_assoc,
          mul_comm ((p : ℚ_[p]) ^ k), ← mul_assoc, hmz]
        rfl
      rw [h1]; exact M.smul_mem z hk
  have _ : Module.Finite ℤ_[p] (hM₀.toFLModule).Carrier := by
    let eM : M ≃ₗ[ℤ_[p]] (hM₀.toFLModule).Carrier :=
      { toFun := fun x => ⟨x.1, x.2⟩
        invFun := fun x => ⟨x.1, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun r x => Subtype.ext (Dcris.coeffAction_zp_eq_smul (p := p) (dualRep ρ) r x.1).symm }
    have _ : Module.Finite ℤ_[p] M := Module.Finite.iff_fg.mpr hM_full.1
    exact Module.Finite.equiv eM
  refine ⟨M₀, hM₀, hM₀.bcrisCompEquiv_of_isCrystalline b.dualBasis hcris hK0 hunram hM₀_full,
    hM₀.bcrisCompEquiv_gal_one_tmul b.dualBasis hcris hK0 hunram hM₀_full,
    hM₀.bcrisCompEquiv_frob_one_tmul b.dualBasis hcris hK0 hunram hM₀_full,
    hM₀.bcrisCompEquiv_toBmax b.dualBasis hcris hK0 hunram hM₀_full,
    fun f i => hM₀.bcrisCompEquiv_compToBcrisDual_mem_BdRPlus b.dualBasis hcris hK0 hunram
      hM₀_full f (b.dualBasis i)⟩

end UnconditionalIntegration

/-! ============================================================================================
## Section 5: Nonzero Rank-2 Crystalline Example
============================================================================================ -/

section ConcreteRegression

variable {p : ℕ} [hp : ThePrime p]

/-- Canonical `OverGp (Gp p) p` instance via `MonoidHom.id (Gp p)` for the examples. -/
local instance instOverGpSelfO4 : OverGp (Gp p) p where
  toGp := MonoidHom.id (Gp p)
  isOpen_range := ⟨by simp⟩

/-- **Nonzero Rank-2 Example (`L = Fin 2 → ℤ_[p]`, `Γ = Gp p`)**:
`eComp`, `heComp_gal`, `heComp_frob`, `heComp_toBmax`, and `hfil0` are
derived from `IsCrystalline (dualRep ρ)` on a nontrivial rank-2 crystalline
representation (with `Module.finrank ℚ_[p] (Dcris (dualRep ρ)) = 2`). -/
theorem regression_rank2_o4_crystalline_comparison :
    let L := Fin 2 → ℤ_[p]
    let b : Module.Basis (Fin 2) ℤ_[p] L := Pi.basisFun ℤ_[p] (Fin 2)
    let ρ : Representation ℤ_[p] (Gp p) L := Representation.trivial ℤ_[p] (Gp p) L
    ∃ (_ : IsCrystalline (p := p) (dualRep ρ))
      (M₀ : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ)))
      (hM₀ : IsStronglyDivisible (p := p) (dualRep ρ) M₀)
      (eComp : (Bcris (p := p) ⊗[ℤ_[p]] (hM₀.toFLModule).Carrier) ≃ₗ[Bcris (p := p)]
        (Bcris (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] L)),
      Module.finrank ℚ_[p] (Dcris (p := p) (dualRep ρ)) = 2 ∧
      (∀ (g : Gp p) (m : M₀),
        TensorProduct.map (Bcris.galActHom (p := p) (toGp g)).toLinearMap (dualRep ρ g)
            (eComp ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] m)) =
          eComp ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] m)) ∧
      (∀ m : M₀,
        eComp ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]]
            ((hM₀.toFLModule).divFrob 0 ⟨m, hM₀.fil_zero m.1 m.2⟩)) =
          TensorProduct.map (Bcris.frob (p := p)).toLinearMap LinearMap.id
            (eComp ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] m))) ∧
      (∀ m : M₀,
        TensorProduct.map (Bcris.toBmax (p := p)).toLinearMap
            (LinearMap.id : Module.Dual ℤ_[p] L →ₗ[ℤ_[p]] Module.Dual ℤ_[p] L)
            (eComp ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] m)) = m.1.1) ∧
      (∀ (f : TcrisHom hM₀.toFLModule ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Gp p))))
        (i : Fin 2), ∃ x : BdRPlus (p := p),
          algebraMap (BdRPlus (p := p)) (BdR (p := p)) x =
            algebraMap (Bmax (p := p)) (BdR (p := p))
              (Bcris.toBmax (p := p) (hM₀.compToBcrisDual eComp f (b.dualBasis i)))) := by
  intro L b ρ
  -- Transport `regression_rank2_trivial_weaklyAdmissible` across `b.dualBasis.equivFun : Dual L ≃ₗ[ℤ_[p]] L`.
  let eDual : Module.Dual ℤ_[p] L ≃ₗ[ℤ_[p]] L := b.dualBasis.equivFun
  have heDual_equiv : ∀ (g : Gp p) (φ : Module.Dual ℤ_[p] L),
      eDual (dualRep ρ g φ) = ρ g (eDual φ) := by
    intro g φ
    have hdual_triv : dualRep ρ g φ = φ := by
      apply LinearMap.ext
      intro v
      rfl
    rw [hdual_triv]
    rfl
  obtain ⟨hcris_L, hfil0_L, hfiltop_L, _, _, _, _, _, _⟩ :=
    regression_rank2_trivial_weaklyAdmissible (p := p)
  -- `dualRep ρ` is trivial, so `1 ⊗ₜ b.dualBasis i` are `Gp p`-fixed and span `Bmax ⊗ Dual L`.
  have hcris_dual : IsCrystalline (p := p) (dualRep ρ) := by
    rw [IsCrystalline, IsAdmissible, eq_top_iff]
    intro x _
    let eB := b.dualBasis.baseChange (Bmax (p := p))
    rw [← eB.sum_repr x]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    refine Submodule.subset_span ?_
    refine Filter.eventually_top.mpr fun g => ?_
    simp only [eB, Module.Basis.baseChange_apply, tensorAction, TensorProduct.map_tmul,
      DistribSMul.toLinearMap_apply, smul_one]
    rfl
  -- Transport `hfil_zero` and `hfil_top` via `Dcris.map` along `eDual` and `eDual.symm`.
  have heDual_symm_equiv : ∀ (g : Gp p) (v : L),
      eDual.symm.toLinearMap (ρ g v) = dualRep ρ g (eDual.symm.toLinearMap v) := by
    intro g v
    apply eDual.injective
    change eDual (eDual.symm (ρ g v)) = eDual (dualRep ρ g (eDual.symm v))
    rw [heDual_equiv, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  have hfil_zero : Dcris.hodgeFil (p := p) (dualRep ρ) 0 = ⊤ := by
    rw [eq_top_iff]
    intro x _
    let y : Dcris (p := p) ρ :=
      Dcris.map (p := p) (ρ₁ := dualRep ρ) (ρ₂ := ρ) eDual.toLinearMap heDual_equiv x
    have hy : y ∈ Dcris.hodgeFil (p := p) ρ 0 := by rw [hfil0_L]; trivial
    have hback := Dcris.map_mem_hodgeFil (p := p) (ρ₁ := ρ) (ρ₂ := dualRep ρ)
      eDual.symm.toLinearMap heDual_symm_equiv 0 hy
    have hxeq : Dcris.map (p := p) (ρ₁ := ρ) (ρ₂ := dualRep ρ) eDual.symm.toLinearMap
        heDual_symm_equiv y = x := by
      apply Subtype.ext
      change TensorProduct.map LinearMap.id eDual.symm.toLinearMap
          (TensorProduct.map LinearMap.id eDual.toLinearMap x.1) = x.1
      induction x.1 using TensorProduct.inductionOn with
      | tmul c φ => simp
      | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]
    rwa [hxeq] at hback
  have hfil_top : Dcris.hodgeFil (p := p) (dualRep ρ) ((p - 1 : ℕ) : ℤ) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have hy := Dcris.map_mem_hodgeFil (p := p) (ρ₁ := dualRep ρ) (ρ₂ := ρ)
      eDual.toLinearMap heDual_equiv ((p - 1 : ℕ) : ℤ) hx
    rw [hfiltop_L] at hy
    have hy0 : Dcris.map (p := p) (ρ₁ := dualRep ρ) (ρ₂ := ρ) eDual.toLinearMap heDual_equiv x = 0 := hy
    apply Subtype.ext
    have h1 : TensorProduct.map (LinearMap.id : Bmax (p := p) →ₗ[ℤ_[p]] Bmax (p := p))
        eDual.symm.toLinearMap
        (TensorProduct.map LinearMap.id eDual.toLinearMap x.1) = 0 := by
      have h0 : TensorProduct.map (LinearMap.id : Bmax (p := p) →ₗ[ℤ_[p]] Bmax (p := p))
          eDual.toLinearMap x.1 = 0 := congrArg Subtype.val hy0
      rw [h0, map_zero]
    have h2 : TensorProduct.map (LinearMap.id : Bmax (p := p) →ₗ[ℤ_[p]] Bmax (p := p))
        eDual.symm.toLinearMap
        (TensorProduct.map LinearMap.id eDual.toLinearMap x.1) = x.1 := by
      induction x.1 using TensorProduct.inductionOn with
      | tmul c φ => simp
      | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]
    exact h2.symm.trans h1
  have hrank : Module.finrank ℚ_[p] (Dcris (p := p) (dualRep ρ)) = 2 := by
    have h := (Dcris.finiteDimensional_and_finrank_of_isCrystalline (p := p) b.dualBasis hcris_dual
      (BmaxFixed.eq_Qp_of_surjective_toGp (p := p) Function.surjective_id)
      (isUnramifiedBase_of_surjective_toGp (p := p) Function.surjective_id)).2
    simpa using h
  obtain ⟨M₀, hM₀, eComp, hgal, hfrob, htoBmax, hfil⟩ :=
    exists_stronglyDivisible_and_bcrisComp_of_isCrystalline (p := p) b hcris_dual
      hfil_zero hfil_top Function.surjective_id
  exact ⟨hcris_dual, M₀, hM₀, eComp, hrank, hgal, hfrob, htoBmax, hfil⟩

end ConcreteRegression

end New.Congruences.FontaineLaffaille
