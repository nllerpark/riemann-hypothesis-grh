/-
Copyright (c) 2026 Park Junhu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Park Junhu
-/
import New.Congruences.FontaineLaffaille.O6GeneralCoeffCupVanishing
import New.Congruences.FontaineLaffaille.O4CrystallineComparison
import New.Congruences.FontaineLaffaille.O3FiniteLevelRealization
import New.Congruences.FontaineLaffaille.O1UnconditionalExt1

/-!
# Prescribed-Lattice & Cup-Vanishing Assembly

Assembles results of the preceding modules into the following theorems:

1. **Section 1 — Finiteness/Freeness & Prescribed-Lattice Realization:**
   - `IsStronglyDivisible.moduleFinite_and_free_of_acrisIntegralLift`: every strongly divisible
     lattice `M ⊂ D_cris(dualRep ρ)` carrying an `AcrisIntegralLift` (for crystalline `ρ` on a
     finite free `ℤ_[p]`-lattice `L` with surjective `toGp`) is `Module.Finite`
     and `Module.Free` over `ℤ_[p]`.
   - `AcrisIntegralLift.evalLMod_injective_of_evalL_bijective`: mod-`p^n` injectivity
     of `eval_{L, n}` from bijectivity of `eval_L` alone.
   - `unconditional_prescribedLattice_realization_of_isCrystalline_split`: combines `O4CrystallineComparison` + `O3FiniteLevelRealization` +
     `exists_rescaled_lattice_sandwich` + `rescaled_initialLattice_realization` +
     `subquotient_closure_of_torsionDevissage` +
     `exists_pulledBackAcrisIntegralLift_evalL_bijective_of_subquotientClosure` to realize any
     prescribed crystalline `ℤ_[p]`-lattice `L` of arbitrary rank `d ≥ 1` (weights in `[0, p - 2]`,
     surjective `toGp`, `HasTorsionRankOneDevissage` on finite strongly divisible lattices in
     `D_cris(L^∨)`) with bijective `eval_L` and bijective `eval_{L, m}` for all `m : ℕ`,
     `Module.Finite`, `Module.Free`, `IsSaturated`, and projective graded pieces; `eComp`, `hsurj`,
     `|T_1| = p^d`, `bT` and `K` are not assumed.

2. **Section 2 — Canonical `f = 1` (`k = ZMod p`) Witt / `UnramCoeffRing` Equivalence:**
   - Proves `wittModZModEquivZMod : WittMod p (ZMod p) m ≃+* ZMod (p ^ m)` and
     `unramCoeffRingZModEquiv : UnramCoeffRing p (ZMod p) m A ≃+* A`, intertwining Frobenius with
     `RingHom.id A` and transporting `IsStronglyDivisible.modPow_gr_projective` and
     `Module.Finite` to `UnramCoeffRing p (ZMod p) m (O' / p^m)`.

3. **Section 3 — `GeneralUnramTwistedFLRealization` Assembly &
   Cup-Vanishing (`isCupCoboundary_unconditional_of_flRealizedExtensions`):**
   - Constructs every field of `GeneralUnramTwistedFLRealization` (`A, E₁, B, Y_fl, E₂, C,
     S₁, ψ, S₂, hprojY, hprojC, hfinA/Y/C, hC_dev, eC, qY, sE₂, w₁, sE₂_y_locallyConstant`) from
     realized twisted crystalline extensions `V_y(χ_tw)` and `V_x^∨(1)(χ_tw)`:
     - lifting `ψ` (with `O'/p^m`-linearity) via `TcrisHom.full_faithful_unramCoeff_of_wittFullFaithful`
       (instantiated by `TcrisHom.full_faithful_of_torsionDevissage` for `f = 1`, arbitrary `m ≥ 1`,
       and by `O1UnconditionalExt1.TcrisHom.full_faithful_unram_of_rankOneUnitDevissage_unconditional`
       for arbitrary finite field `k = 𝔽_{p^f}`, `m = 1`, `5 ≤ p`),
     - obtaining `hprojY, hprojC` from `IsStronglyDivisible.modPow_gr_projective`,
     - obtaining `sE₂_y_locallyConstant` from `TcrisHom.isLocallyConstant_acrisModUnram`,
     and proving `P_pair.IsCupCoboundary y x`.

4. **Section 4 — Scope of the theorems of this module (`f = 1`, `BmaxFixed Γ = ℚ_[p]`;
   `HasTorsionRankOneDevissage`; realized twisted extensions as hypotheses), pointers to the
   modules treating `f > 1`, mixed weights, general `O` and crystalline extensions, and a
   concrete nonzero example.**
-/

noncomputable section

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

namespace New.Congruences.FontaineLaffaille

open New New.Period New.Lift New.Variety Ideal Submodule TensorProduct

/-! ============================================================================================
## Section 1: Finiteness/Freeness & Prescribed-Lattice Realization
============================================================================================ -/

section PrescribedLatticeAssembly

variable {p : ℕ} [hp : ThePrime p]

/-- Helper: every `q : ℚ_[p]` can be cleared of denominators by a power of `p`. -/
private lemma exists_pow_p_mul_mem_zp_o6 (q : ℚ_[p]) :
    ∃ (k : ℕ) (z : ℤ_[p]), ((p : ℚ_[p]) ^ k) * q = (z : ℚ_[p]) := by
  by_cases hq : q = 0
  · exact ⟨0, 0, by simp [hq]⟩
  · let k : ℕ := (-q.valuation).toNat
    have hnorm : ‖((p : ℚ_[p]) ^ k) * q‖ ≤ 1 := by
      rw [norm_mul, norm_pow, Padic.norm_p, Padic.norm_eq_zpow_neg_valuation hq,
        inv_pow, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero)]
      exact zpow_le_one_of_nonpos₀ (by exact_mod_cast hp.out.one_le) (by omega)
    exact ⟨k, ⟨((p : ℚ_[p]) ^ k) * q, hnorm⟩, rfl⟩

/-- Helper: clear denominators of an element of `Bmax = Amax[1/p, 1/μ]`. -/
private lemma exists_p_pow_mul_mu_pow_mul_mem_amax (x : Bmax (p := p)) :
    ∃ (n k : ℕ) (r : Amax (p := p)),
      ((p : Bmax (p := p)) ^ n * (algebraMap (Ainf (p := p)) (Bmax (p := p)) (mu (p := p))) ^ k) * x =
        algebraMap (Amax (p := p)) (Bmax (p := p)) r := by
  obtain ⟨⟨q, ⟨s, ⟨k, hk⟩⟩⟩, hxq⟩ :=
    IsLocalization.surj (Submonoid.powers (algebraMap (Ainf (p := p)) (BPlus (p := p)) (mu (p := p)))) x
  obtain ⟨⟨r, ⟨t, ⟨n, hn⟩⟩⟩, hqr⟩ :=
    IsLocalization.surj (Submonoid.powers (p : Amax (p := p))) q
  refine ⟨n, k, r, ?_⟩
  have hxq' : x * (algebraMap (Ainf (p := p)) (Bmax (p := p)) (mu (p := p))) ^ k =
      algebraMap (BPlus (p := p)) (Bmax (p := p)) q := by
    have h1 := hxq
    change x * algebraMap (BPlus (p := p)) (Bmax (p := p)) s =
      algebraMap (BPlus (p := p)) (Bmax (p := p)) q at h1
    rw [← hk] at h1
    simpa [map_pow, IsScalarTower.algebraMap_apply (Ainf (p := p)) (BPlus (p := p)) (Bmax (p := p))] using h1
  have hqr' : algebraMap (BPlus (p := p)) (Bmax (p := p)) q * (p : Bmax (p := p)) ^ n =
      algebraMap (Amax (p := p)) (Bmax (p := p)) r := by
    have h1 := congrArg (algebraMap (BPlus (p := p)) (Bmax (p := p))) hqr
    change algebraMap (BPlus (p := p)) (Bmax (p := p)) (q * algebraMap (Amax (p := p)) (BPlus (p := p)) t) =
      algebraMap (BPlus (p := p)) (Bmax (p := p)) (algebraMap (Amax (p := p)) (BPlus (p := p)) r) at h1
    rw [← hn] at h1
    simpa [map_mul, map_pow, map_natCast,
      IsScalarTower.algebraMap_apply (Amax (p := p)) (BPlus (p := p)) (Bmax (p := p))] using h1
  calc ((p : Bmax (p := p)) ^ n * (algebraMap (Ainf (p := p)) (Bmax (p := p)) (mu (p := p))) ^ k) * x
      = (x * (algebraMap (Ainf (p := p)) (Bmax (p := p)) (mu (p := p))) ^ k) * (p : Bmax (p := p)) ^ n := by ring
    _ = algebraMap (BPlus (p := p)) (Bmax (p := p)) q * (p : Bmax (p := p)) ^ n := by rw [hxq']
    _ = algebraMap (Amax (p := p)) (Bmax (p := p)) r := hqr'

/-- Helper: `algebraMap (Amax (p := p)) (Bmax (p := p))` is injective. -/
private lemma injective_Amax_Bmax :
    Function.Injective (algebraMap (Amax (p := p)) (Bmax (p := p))) := by
  have h1 : Function.Injective (algebraMap (Amax (p := p)) (BPlus (p := p))) :=
    injective_Amax_BPlus (p := p)
  have h2 : Function.Injective (algebraMap (BPlus (p := p)) (Bmax (p := p))) :=
    injective_BPlus_Bmax (p := p)
  have hcomp : algebraMap (Amax (p := p)) (Bmax (p := p)) =
      (algebraMap (BPlus (p := p)) (Bmax (p := p))).comp (algebraMap (Amax (p := p)) (BPlus (p := p))) :=
    IsScalarTower.algebraMap_eq _ _ _
  rw [hcomp]
  exact h2.comp h1

/-- Helper: for any `N K : ℕ`, `Amax.frobToAcris ((p : Amax)^N * (algebraMap Ainf Amax mu)^K) ≠ 0` in `Acris`. -/
private lemma frobToAcris_p_pow_mul_mu_pow_ne_zero (N K : ℕ) :
    Amax.frobToAcris (p := p)
      ((p : Amax (p := p)) ^ N * (algebraMap (Ainf (p := p)) (Amax (p := p)) (mu (p := p))) ^ K) ≠ 0 := by
  intro h0
  have hBcris : Bmax.frobToBcris (p := p)
      (algebraMap (Amax (p := p)) (Bmax (p := p))
        ((p : Amax (p := p)) ^ N * (algebraMap (Ainf (p := p)) (Amax (p := p)) (mu (p := p))) ^ K)) = 0 := by
    rw [IsScalarTower.algebraMap_apply (Amax (p := p)) (BPlus (p := p)) (Bmax (p := p)),
      Bmax.frobToBcris_algebraMap_bplus, BPlus.frobToBcris_algebraMap_amax, h0, map_zero]
  have hBmax : frobEnd (p := p)
      (algebraMap (Amax (p := p)) (Bmax (p := p))
        ((p : Amax (p := p)) ^ N * (algebraMap (Ainf (p := p)) (Amax (p := p)) (mu (p := p))) ^ K)) = 0 := by
    have h1 := congrArg (Bcris.toBmax (p := p)) hBcris
    rw [map_zero, Bcris.toBmax_frobToBcris] at h1
    exact h1
  rw [map_mul, map_pow, map_natCast, map_pow,
    ← IsScalarTower.algebraMap_apply (Ainf (p := p)) (Amax (p := p)) (Bmax (p := p)),
    map_mul, map_pow, map_natCast, map_pow] at hBmax
  have hp_ne : (p : Bmax (p := p)) ≠ 0 := by
    intro hp0
    have hq0 : (p : ℚ_[p]) = 0 :=
      (algebraMap ℚ_[p] (Bmax (p := p))).injective (by simpa [map_natCast] using hp0)
    exact Nat.cast_ne_zero.mpr hp.out.ne_zero hq0
  have hmu_unit : IsUnit (algebraMap (Ainf (p := p)) (Bmax (p := p)) (mu (p := p))) := by
    rw [IsScalarTower.algebraMap_apply (Ainf (p := p)) (BPlus (p := p)) (Bmax (p := p))]
    exact IsLocalization.Away.algebraMap_isUnit _
  have hfrob_mu_ne : frobEnd (p := p) (algebraMap (Ainf (p := p)) (Bmax (p := p)) (mu (p := p))) ≠ 0 :=
    (hmu_unit.map (frobEnd (p := p))).ne_zero
  exact mul_ne_zero (pow_ne_zero N hp_ne) (pow_ne_zero K hfrob_mu_ne) hBmax

set_option maxHeartbeats 1200000 in
/-- **Finiteness & Freeness of Any Strongly Divisible Lattice Carrying an `AcrisIntegralLift`:**
For any crystalline `ρ : Representation ℤ_[p] Γ L` on a finite free `ℤ_[p]`-lattice `L` with
surjective `toGp : Γ → Gp p`, every strongly divisible lattice `M ⊂ D_cris(dualRep ρ)` equipped
with an `AcrisIntegralLift ρ hM` is `Module.Finite ℤ_[p]` and `Module.Free ℤ_[p]`. -/
theorem IsStronglyDivisible.moduleFinite_and_free_of_acrisIntegralLift
    {Γ : Type*} [Group Γ] [OverGp Γ p]
    {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ_[p] L)
    {ρ : Representation ℤ_[p] Γ L}
    (hcris : IsCrystalline (p := p) (dualRep ρ))
    (hsurj : Function.Surjective (OverGp.toGp (Γ := Γ) (p := p)))
    {M : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ))}
    (hM : IsStronglyDivisible (p := p) (dualRep ρ) M)
    (lift : AcrisIntegralLift (p := p) ρ hM) :
    Module.Finite ℤ_[p] (hM.toFLModule).Carrier ∧ Module.Free ℤ_[p] (hM.toFLModule).Carrier := by
  have hK0 := BmaxFixed.eq_Qp_of_surjective_toGp (p := p) hsurj
  have hunram := isUnramifiedBase_of_surjective_toGp (p := p) hsurj
  have ⟨hfd_Qp, _⟩ :=
    Dcris.finiteDimensional_and_finrank_of_isCrystalline (p := p) b.dualBasis hcris hK0 hunram
  have : FiniteDimensional ℚ_[p] (Dcris (p := p) (dualRep ρ)) := hfd_Qp
  have : Module.Free ℚ_[p] (Dcris (p := p) (dualRep ρ)) :=
    Module.Free.of_divisionRing ℚ_[p] (Dcris (p := p) (dualRep ρ))
  let d := Module.finrank ℚ_[p] (Dcris (p := p) (dualRep ρ))
  let eD : Module.Basis (Fin d) ℚ_[p] (Dcris (p := p) (dualRep ρ)) :=
    Module.finBasis ℚ_[p] (Dcris (p := p) (dualRep ρ))
  -- Upgrade `eD` to a `BmaxFixed Γ`-basis of `D_cris(dualRep ρ)`, then a `Bmax`-basis of `Bmax ⊗ L^∨`.
  let eK0 : ℚ_[p] ≃ₐ[ℚ_[p]] BmaxFixed (p := p) Γ := BmaxFixed.algEquivQp (p := p) hK0
  let eD_K0 : Module.Basis (Fin d) (BmaxFixed (p := p) Γ) (Dcris (p := p) (dualRep ρ)) :=
    Module.Basis.mk (v := fun j => eD j)
      (by
        intro l₁ l₂ h12
        have hconv : ∀ l : Fin d →₀ BmaxFixed (p := p) Γ,
            Finsupp.linearCombination ℚ_[p] eD (l.mapRange eK0.symm (map_zero _)) =
              Finsupp.linearCombination (BmaxFixed (p := p) Γ) eD l := fun l => by
          rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
            Finsupp.sum_fintype _ (fun i a => a • eD i) (fun _ => zero_smul _ _),
            Finsupp.sum_fintype _ (fun i a => a • eD i) (fun _ => zero_smul _ _)]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [Finsupp.mapRange_apply]
          rw [← algebraMap_smul (BmaxFixed (p := p) Γ),
            show algebraMap ℚ_[p] (BmaxFixed (p := p) Γ) (eK0.symm (l k)) = eK0 (eK0.symm (l k)) from rfl,
            AlgEquiv.apply_symm_apply]
        have h0 := eD.linearIndependent ((hconv l₁).trans (h12.trans (hconv l₂).symm))
        ext k
        have hk := DFunLike.congr_fun h0 k
        simp only [Finsupp.mapRange_apply] at hk
        exact congrArg Subtype.val (eK0.symm.injective hk))
      (by
        intro x _
        exact Submodule.span_le_restrictScalars ℚ_[p] (BmaxFixed (p := p) Γ) _
          (eD.span_eq.symm ▸ Submodule.mem_top))
  let eCompBmax := Dcris.compEquiv_of_isCrystalline (p := p) (dualRep ρ) hcris hunram
  let bD_Bmax : Module.Basis (Fin d) (Bmax (p := p)) (Bmax (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] L) :=
    (eD_K0.baseChange (Bmax (p := p))).map eCompBmax
  let bT_Bmax : Module.Basis ι (Bmax (p := p)) (Bmax (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] L) :=
    b.dualBasis.baseChange (Bmax (p := p))
  have heD_K0 : ∀ j : Fin d, eD_K0 j = eD j := fun j => Module.Basis.mk_apply _ _ j
  have hbD_apply : ∀ j : Fin d, bD_Bmax j = (eD j).1 := fun j => by
    simp [bD_Bmax, eCompBmax, Dcris.compEquiv_of_isCrystalline, Module.Basis.baseChange_apply, heD_K0]
  -- Change-of-basis matrix `Q : Fin d × ι → Bmax` expressing `bT_Bmax` in `bD_Bmax`.
  let Q : Matrix (Fin d) ι (Bmax (p := p)) := LinearMap.toMatrix bT_Bmax bD_Bmax LinearMap.id
  -- Clear denominators of all entries `Q j i` uniformly with `p^N * μ^K`.
  choose nMat kMat rMat hrMat using fun (p_idx : Fin d × ι) =>
    exists_p_pow_mul_mu_pow_mul_mem_amax (p := p) (Q p_idx.1 p_idx.2)
  let N : ℕ := Finset.univ.sup nMat
  let K : ℕ := Finset.univ.sup kMat
  let RMat : Fin d → ι → Amax (p := p) := fun j i =>
    (p : Amax (p := p)) ^ (N - nMat (j, i)) *
      (algebraMap (Ainf (p := p)) (Amax (p := p)) (mu (p := p))) ^ (K - kMat (j, i)) * rMat (j, i)
  have hRMat : ∀ (j : Fin d) (i : ι),
      ((p : Bmax (p := p)) ^ N * (algebraMap (Ainf (p := p)) (Bmax (p := p)) (mu (p := p))) ^ K) * Q j i =
        algebraMap (Amax (p := p)) (Bmax (p := p)) (RMat j i) := by
    intro j i
    have hn : nMat (j, i) ≤ N := Finset.le_sup (f := nMat) (Finset.mem_univ (j, i))
    have hk : kMat (j, i) ≤ K := Finset.le_sup (f := kMat) (Finset.mem_univ (j, i))
    have hmul : (p : Bmax (p := p)) ^ N * (algebraMap (Ainf (p := p)) (Bmax (p := p)) (mu (p := p))) ^ K =
        ((p : Bmax (p := p)) ^ (N - nMat (j, i)) *
          (algebraMap (Ainf (p := p)) (Bmax (p := p)) (mu (p := p))) ^ (K - kMat (j, i))) *
        ((p : Bmax (p := p)) ^ nMat (j, i) *
          (algebraMap (Ainf (p := p)) (Bmax (p := p)) (mu (p := p))) ^ kMat (j, i)) := by
      have hp_add : (p : Bmax (p := p)) ^ N =
          (p : Bmax (p := p)) ^ (N - nMat (j, i)) * (p : Bmax (p := p)) ^ nMat (j, i) := by
        rw [← pow_add, Nat.sub_add_cancel hn]
      have hmu_add : (algebraMap (Ainf (p := p)) (Bmax (p := p)) (mu (p := p))) ^ K =
          (algebraMap (Ainf (p := p)) (Bmax (p := p)) (mu (p := p))) ^ (K - kMat (j, i)) *
          (algebraMap (Ainf (p := p)) (Bmax (p := p)) (mu (p := p))) ^ kMat (j, i) := by
        rw [← pow_add, Nat.sub_add_cancel hk]
      rw [hp_add, hmu_add]; ring
    rw [hmul, mul_assoc, hrMat (j, i)]
    simp only [RMat, map_mul, map_pow, map_natCast,
      ← IsScalarTower.algebraMap_apply (Ainf (p := p)) (Amax (p := p)) (Bmax (p := p))]
  -- Since `Amax.frobToAcris (p^N * μ^K) ≠ 0` in `Acris`, there exists `R : ℕ` such that `p^R` does not divide it.
  let w0 : Acris (p := p) := Amax.frobToAcris (p := p)
    ((p : Amax (p := p)) ^ N * (algebraMap (Ainf (p := p)) (Amax (p := p)) (mu (p := p))) ^ K)
  have hw0_ne : w0 ≠ 0 := frobToAcris_p_pow_mul_mu_pow_ne_zero (p := p) N K
  have hexR : ∃ R : ℕ, ¬ ((p : Acris (p := p)) ^ R ∣ w0) := by
    by_contra hall
    push Not at hall
    apply hw0_ne
    apply Acris.eq_of_mk_eq_forall
    intro n
    rw [map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (hall n))
  obtain ⟨R, hR⟩ := hexR
  -- Show that for every `m : M` and every `j : Fin d`, `((p : ℚ_[p]) ^ R) * eD.repr m.1 j` lies in `ℤ_[p]`.
  have hbound : ∀ (m : (hM.toFLModule).Carrier) (j : Fin d),
      ‖((p : ℚ_[p]) ^ R) * eD.repr m.1 j‖ ≤ 1 := by
    intro m j
    by_cases hc : eD.repr m.1 j = 0
    · simp [hc]
    · -- Express `eD.repr m.1 j` via `lift.toAcrisTensor m` and `Q`:
      have hcoord_eq : algebraMap ℚ_[p] (Bmax (p := p)) (eD.repr m.1 j) =
          ∑ i : ι, Q j i * Acris.toBmax (p := p) (evalAt (p := p) (Acris (p := p)) (b i) (lift.toAcrisTensor m)) := by
        have hm1 : m.1.1 = ∑ k : Fin d, algebraMap ℚ_[p] (Bmax (p := p)) (eD.repr m.1 k) • bD_Bmax k := by
          have h1 := congrArg Subtype.val (eD.sum_repr m.1).symm
          rw [AddSubmonoidClass.coe_finsetSum] at h1
          rw [h1]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hbD_apply k, algebraMap_smul]; rfl
        have hm2 : m.1.1 =
            ∑ i : ι, Acris.toBmax (p := p) (evalAt (p := p) (Acris (p := p)) (b i) (lift.toAcrisTensor m)) • bT_Bmax i := by
          rw [← lift.toBmax_eq m]
          conv_lhs => rw [eq_sum_evalAt_tmul_dualBasis (p := p) (Acris (p := p)) b (lift.toAcrisTensor m)]
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, LinearMap.id_coe, id_eq,
            bT_Bmax, Module.Basis.baseChange_apply, smul_tmul', smul_eq_mul, mul_one]
        have hrepr := congrArg (fun z => bD_Bmax.repr z j) (hm1.symm.trans hm2)
        rw [map_sum, map_sum, Finsupp.finsetSum_apply, Finsupp.finsetSum_apply] at hrepr
        have hL : ∑ k : Fin d, bD_Bmax.repr (algebraMap ℚ_[p] (Bmax (p := p)) (eD.repr m.1 k) • bD_Bmax k) j =
            algebraMap ℚ_[p] (Bmax (p := p)) (eD.repr m.1 j) := by
          rw [Finset.sum_eq_single j]
          · rw [map_smul, Finsupp.smul_apply, smul_eq_mul, bD_Bmax.repr_self, Finsupp.single_eq_same, mul_one]
          · intro k _ hkj
            rw [map_smul, Finsupp.smul_apply, smul_eq_mul, bD_Bmax.repr_self,
              Finsupp.single_eq_of_ne hkj.symm, mul_zero]
          · intro h; exact absurd (Finset.mem_univ j) h
        rw [hL] at hrepr
        rw [hrepr]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm,
          show Q j i = bD_Bmax.repr (bT_Bmax i) j from LinearMap.toMatrix_apply bT_Bmax bD_Bmax LinearMap.id j i]
      -- Multiply by `p^N * μ^K`:
      let xA : Amax (p := p) :=
        ∑ i : ι, RMat j i * Acris.toAmax (p := p) (evalAt (p := p) (Acris (p := p)) (b i) (lift.toAcrisTensor m))
      have hmul_eq : algebraMap ℚ_[p] (Bmax (p := p)) (eD.repr m.1 j) *
          ((p : Bmax (p := p)) ^ N * (algebraMap (Ainf (p := p)) (Bmax (p := p)) (mu (p := p))) ^ K) =
          algebraMap (Amax (p := p)) (Bmax (p := p)) xA := by
        rw [mul_comm, hcoord_eq, Finset.mul_sum]
        simp only [xA, map_sum, map_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_assoc, hRMat j i]
        rfl
      -- Bound `- (eD.repr m.1 j).valuation < R`.
      by_cases hval : 0 ≤ (eD.repr m.1 j).valuation
      · rw [norm_mul, norm_pow, Padic.norm_p, Padic.norm_eq_zpow_neg_valuation hc,
          inv_pow, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero)]
        exact zpow_le_one_of_nonpos₀ (by exact_mod_cast hp.out.one_le) (by omega)
      · let r : ℕ := (-(eD.repr m.1 j).valuation).toNat
        have hr_eq : (r : ℤ) = -(eD.repr m.1 j).valuation := Int.toNat_of_nonneg (by omega)
        have hu_norm : ‖((p : ℚ_[p]) ^ r) * eD.repr m.1 j‖ = 1 := by
          rw [norm_mul, norm_pow, Padic.norm_p, Padic.norm_eq_zpow_neg_valuation hc,
            inv_pow, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero),
            hr_eq, neg_add_cancel, zpow_zero]
        let uZp : ℤ_[p] := ⟨((p : ℚ_[p]) ^ r) * eD.repr m.1 j, hu_norm.le⟩
        have huZp_unit : IsUnit uZp := PadicInt.isUnit_iff.mpr hu_norm
        have hBmax_eq : algebraMap (Amax (p := p)) (Bmax (p := p)) ((p : Amax (p := p)) ^ r * xA) =
            algebraMap (Amax (p := p)) (Bmax (p := p))
              (algebraMap ℤ_[p] (Amax (p := p)) uZp *
                ((p : Amax (p := p)) ^ N * (algebraMap (Ainf (p := p)) (Amax (p := p)) (mu (p := p))) ^ K)) := by
          rw [map_mul, map_pow, map_natCast, ← hmul_eq, ← mul_assoc, map_mul]
          congr 1
          · rw [← IsScalarTower.algebraMap_apply ℤ_[p] (Amax (p := p)) (Bmax (p := p)),
              IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Bmax (p := p))]
            change (p : Bmax (p := p)) ^ r * algebraMap ℚ_[p] (Bmax (p := p)) (eD.repr m.1 j) =
              algebraMap ℚ_[p] (Bmax (p := p)) ((p : ℚ_[p]) ^ r * eD.repr m.1 j)
            rw [map_mul, map_pow, map_natCast]
          · rw [map_mul, map_pow, map_natCast, map_pow,
              ← IsScalarTower.algebraMap_apply (Ainf (p := p)) (Amax (p := p)) (Bmax (p := p))]
        have hAmax_eq := injective_Amax_Bmax (p := p) hBmax_eq
        have hAcris_eq := congrArg (Amax.frobToAcris (p := p)) hAmax_eq
        rw [map_mul, map_pow, map_natCast, map_mul, AlgHom.commutes] at hAcris_eq
        have hdvd_w0 : (p : Acris (p := p)) ^ r ∣ w0 := by
          obtain ⟨uinv, huinv⟩ := (huZp_unit.map (algebraMap ℤ_[p] (Acris (p := p)))).exists_left_inv
          refine ⟨uinv * Amax.frobToAcris (p := p) xA, ?_⟩
          calc w0 = (uinv * algebraMap ℤ_[p] (Acris (p := p)) uZp) * w0 := by rw [huinv, one_mul]
            _ = uinv * (algebraMap ℤ_[p] (Acris (p := p)) uZp * w0) := by ring
            _ = uinv * ((p : Acris (p := p)) ^ r * Amax.frobToAcris (p := p) xA) := by rw [← hAcris_eq]
            _ = (p : Acris (p := p)) ^ r * (uinv * Amax.frobToAcris (p := p) xA) := by ring
        have hr_le : r ≤ R := by
          by_contra hgt
          exact hR ((pow_dvd_pow (p : Acris (p := p)) (by omega : R ≤ r)).trans hdvd_w0)
        rw [norm_mul, norm_pow, Padic.norm_p, Padic.norm_eq_zpow_neg_valuation hc,
          inv_pow, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero)]
        exact zpow_le_one_of_nonpos₀ (by exact_mod_cast hp.out.one_le) (by omega)
  -- Build the injective `ℤ_[p]`-linear map `M →ₗ[ℤ_[p]] (Fin d → ℤ_[p])`.
  let emb : (hM.toFLModule).Carrier →ₗ[ℤ_[p]] (Fin d → ℤ_[p]) :=
    { toFun := fun m j => ⟨((p : ℚ_[p]) ^ R) * eD.repr m.1 j, hbound m j⟩
      map_add' := fun m₁ m₂ => funext fun j => Subtype.ext (by
        change ((p : ℚ_[p]) ^ R) * eD.repr (m₁.1 + m₂.1) j =
          ((p : ℚ_[p]) ^ R) * eD.repr m₁.1 j + ((p : ℚ_[p]) ^ R) * eD.repr m₂.1 j
        rw [map_add, Finsupp.add_apply, mul_add])
      map_smul' := fun c m => funext fun j => Subtype.ext (by
        change ((p : ℚ_[p]) ^ R) * eD.repr (Dcris.coeffAction (p := p) (dualRep ρ) c m.1) j =
          (c : ℚ_[p]) * (((p : ℚ_[p]) ^ R) * eD.repr m.1 j)
        rw [Dcris.coeffAction_zp_eq_smul, ← algebraMap_smul ℚ_[p] c m.1, map_smul,
          Finsupp.smul_apply, smul_eq_mul]
        change ((p : ℚ_[p]) ^ R) * ((c : ℚ_[p]) * eD.repr m.1 j) = _
        ring) }
  have hemb_inj : Function.Injective emb := by
    intro m₁ m₂ h
    apply Subtype.ext
    apply eD.ext_elem
    intro j
    have hj := congrArg (fun f : Fin d → ℤ_[p] => (f j : ℚ_[p])) h
    change ((p : ℚ_[p]) ^ R) * eD.repr m₁.1 j = ((p : ℚ_[p]) ^ R) * eD.repr m₂.1 j at hj
    exact mul_left_cancel₀ (pow_ne_zero R (Nat.cast_ne_zero.mpr hp.out.ne_zero)) hj
  let : AddCommGroup (hM.toFLModule).Carrier := (hM.toFLModule).addCommGroup
  have hfin : Module.Finite ℤ_[p] (hM.toFLModule).Carrier :=
    Module.Finite.of_injective emb hemb_inj
  have htf : Module.IsTorsionFree ℤ_[p] (hM.toFLModule).Carrier := by
    refine (Module.isTorsionFree_iff_smul_eq_zero (R := ℤ_[p]) (M := (hM.toFLModule).Carrier)).mpr
      fun c m hcm => ?_
    have h1 := congrArg emb hcm
    rw [map_smul, map_zero] at h1
    by_cases hc0 : c = 0
    · exact Or.inl hc0
    · right
      apply hemb_inj
      rw [map_zero]
      funext j
      have hj := congrFun h1 j
      exact (mul_eq_zero.mp hj).resolve_left hc0
  exact ⟨hfin, Module.free_of_finite_type_torsion_free'⟩

/-- **Mod-`p^n` Injectivity of `eval_{L, n}` from Bijectivity of `eval_L` Alone**
(requires no `Module.Finite`, no `Module.Free`, no transition surjectivity `hsurj`). -/
theorem AcrisIntegralLift.evalLMod_injective_of_evalL_bijective
    {Γ : Type*} [Group Γ] [OverGp Γ p]
    {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    {ρ : Representation ℤ_[p] Γ L}
    {M : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ))}
    {hM : IsStronglyDivisible (p := p) (dualRep ρ) M}
    (lift : AcrisIntegralLift (p := p) ρ hM)
    (hbij : Function.Bijective lift.evalL)
    (n : ℕ) :
    Function.Injective (lift.evalLMod n) := by
  have hker_n := TcrisHom.ker_reduceAcrisToMod (p := p) (Γ := Γ) hM.toFLModule n
  rw [injective_iff_map_eq_zero]
  intro q hq
  obtain ⟨ℓ, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  have h0 : TcrisHom.reduceAcrisToMod (p := p) (Γ := Γ) hM.toFLModule n (lift.evalL ℓ) = 0 := by
    have h1 := congrArg (TcrisHom.modPowEquiv (p := p) (Γ := Γ) hM.toFLModule hM.sat_p_zp n) hq
    rw [map_zero] at h1
    simpa [AcrisIntegralLift.evalLMod_comm_reduce, TcrisHom.reduceModPow] using h1
  have hmem : lift.evalL ℓ ∈ Ideal.span {(p : ℤ_[p]) ^ n} • (⊤ : Submodule ℤ_[p] _) :=
    hker_n ▸ LinearMap.mem_ker.mpr h0
  have hex : ∃ g, ((p : ℤ_[p]) ^ n) • g = lift.evalL ℓ := by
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

/-- Helper: restrict `(hM.toFLModule.modPow hM.sat_p_zp n)` from `ZpMod p n` to `(ℤ_[p], id, p)`. -/
abbrev IsStronglyDivisible.modPowToZp
    {Γ : Type} [Group Γ] [OverGp Γ p]
    {L : Type} [AddCommGroup L] [Module ℤ_[p] L]
    {ρ : Representation ℤ_[p] Γ L}
    {M : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ))}
    (hM : IsStronglyDivisible (p := p) (dualRep ρ) M) (n : ℕ) :
    FLModule.{0, 0} ℤ_[p] (RingHom.id ℤ_[p]) p :=
  (hM.toFLModule.modPow hM.sat_p_zp n).restrictScalars
    (Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ n})) (fun _ => rfl) Function.surjective_id

/-- Helper: `IsCrystalline` transfers across a `Γ`-equivariant `ℤ_[p]`-linear quasi-isomorphism
`u₁ : L₀ → L`, `u₂ : L → L₀` with `u₁ ∘ u₂ = p^k • id` and `u₂ ∘ u₁ = p^k • id`. -/
private lemma isCrystalline_of_quasiIso
    {Γ : Type*} [Group Γ] [OverGp Γ p]
    {L₁ L₂ : Type*} [AddCommGroup L₁] [Module ℤ_[p] L₁] [AddCommGroup L₂] [Module ℤ_[p] L₂]
    {ρ₁ : Representation ℤ_[p] Γ L₁} {ρ₂ : Representation ℤ_[p] Γ L₂}
    (k : ℕ)
    (u₁ : L₁ →ₗ[ℤ_[p]] L₂) (hu₁ : ∀ (g : Γ) (x : L₁), u₁ (ρ₁ g x) = ρ₂ g (u₁ x))
    (u₂ : L₂ →ₗ[ℤ_[p]] L₁) (_hu₂ : ∀ (g : Γ) (x : L₂), u₂ (ρ₂ g x) = ρ₁ g (u₂ x))
    (h12 : ∀ x : L₂, u₁ (u₂ x) = ((p : ℤ_[p]) ^ k) • x)
    (hcris₁ : IsCrystalline (p := p) ρ₁) :
    IsCrystalline (p := p) ρ₂ := by
  rw [IsCrystalline, IsAdmissible, eq_top_iff] at hcris₁ ⊢
  intro z _
  let f₁ : (Bmax (p := p) ⊗[ℤ_[p]] L₁) →ₗ[Bmax (p := p)] (Bmax (p := p) ⊗[ℤ_[p]] L₂) :=
    AlgebraTensorModule.map LinearMap.id u₁
  let f₂ : (Bmax (p := p) ⊗[ℤ_[p]] L₂) →ₗ[Bmax (p := p)] (Bmax (p := p) ⊗[ℤ_[p]] L₁) :=
    AlgebraTensorModule.map LinearMap.id u₂
  have hf12 : ∀ w : Bmax (p := p) ⊗[ℤ_[p]] L₂, f₁ (f₂ w) = ((p : Bmax (p := p)) ^ k) • w := by
    intro w
    induction w using TensorProduct.inductionOn with
    | tmul b x =>
      change b ⊗ₜ[ℤ_[p]] u₁ (u₂ x) = ((p : Bmax (p := p)) ^ k) • (b ⊗ₜ[ℤ_[p]] x)
      rw [h12 x, TensorProduct.tmul_smul, ← algebraMap_smul (Bmax (p := p)) ((p : ℤ_[p]) ^ k),
        map_pow, map_natCast]
    | add w₁ w₂ hw₁ hw₂ => rw [map_add, map_add, smul_add, hw₁, hw₂]
  have hf1_gal : ∀ (g : Γ) (w : Bmax (p := p) ⊗[ℤ_[p]] L₁),
      f₁ (tensorAction (Bmax (p := p)) (toGp g) (ρ₁ g) w) =
        tensorAction (Bmax (p := p)) (toGp g) (ρ₂ g) (f₁ w) := by
    intro g w
    induction w using TensorProduct.inductionOn with
    | tmul b x =>
      simp only [f₁, tensorAction, AlgebraTensorModule.map_tmul, TensorProduct.map_tmul,
        LinearMap.id_coe, id_eq, DistribSMul.toLinearMap_apply, LinearMap.restrictScalars_apply, hu₁ g x]
    | add w₁ w₂ hw₁ hw₂ => simp only [map_add, hw₁, hw₂]
  have hmem₁ : f₂ z ∈ Submodule.span (Bmax (p := p))
      {x : Bmax (p := p) ⊗[ℤ_[p]] L₁ | ∀ᶠ g : Γ in ⊤, tensorAction (Bmax (p := p)) (toGp g) (ρ₁ g) x = x} :=
    hcris₁ trivial
  have hmap : f₁ (f₂ z) ∈ Submodule.span (Bmax (p := p))
      {x : Bmax (p := p) ⊗[ℤ_[p]] L₂ | ∀ᶠ g : Γ in ⊤, tensorAction (Bmax (p := p)) (toGp g) (ρ₂ g) x = x} := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem₁
    · intro x hx
      refine Submodule.subset_span ?_
      change ∀ᶠ g : Γ in ⊤, tensorAction (Bmax (p := p)) (toGp g) (ρ₁ g) x = x at hx
      change ∀ᶠ g : Γ in ⊤, tensorAction (Bmax (p := p)) (toGp g) (ρ₂ g) (f₁ x) = f₁ x
      rw [Filter.eventually_top] at hx ⊢
      intro g
      rw [← hf1_gal g x, hx g]
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem _ c hx
  rw [hf12 z] at hmap
  have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hinv : algebraMap ℚ_[p] (Bmax (p := p)) (((p : ℚ_[p]) ^ k)⁻¹) * (p : Bmax (p := p)) ^ k = 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] (Bmax (p := p))) p, ← map_pow, ← map_mul,
      inv_mul_cancel₀ (pow_ne_zero k hp_ne), map_one]
  have hz_eq : z = algebraMap ℚ_[p] (Bmax (p := p)) (((p : ℚ_[p]) ^ k)⁻¹) • (((p : Bmax (p := p)) ^ k) • z) := by
    rw [smul_smul, hinv, one_smul]
  rw [hz_eq]
  exact Submodule.smul_mem _ _ hmap

/-- Helper: transport a strongly divisible lattice + `AcrisIntegralLift` with bijective `evalL`
along a `Γ`-equivariant `ℤ_[p]`-linear isomorphism `e : L ≃ₗ[ℤ_[p]] L'`. -/
private theorem transport_acrisIntegralLift_of_linearEquiv
    {Γ : Type*} [Group Γ] [OverGp Γ p]
    {L L' : Type*} [AddCommGroup L] [Module ℤ_[p] L] [AddCommGroup L'] [Module ℤ_[p] L']
    {ρ : Representation ℤ_[p] Γ L} {ρ' : Representation ℤ_[p] Γ L'}
    (e : L ≃ₗ[ℤ_[p]] L')
    (he_gal : ∀ (g : Γ) (x : L), e (ρ g x) = ρ' g (e x))
    {M' : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ')) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ'))}
    (hM' : IsStronglyDivisible (p := p) (dualRep ρ') M')
    (lift' : AcrisIntegralLift (p := p) ρ' hM')
    (hbij' : Function.Bijective lift'.evalL) :
    ∃ (M : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ)))
      (hM : IsStronglyDivisible (p := p) (dualRep ρ) M)
      (lift : AcrisIntegralLift (p := p) ρ hM),
      Function.Bijective lift.evalL := by
  have he_symm_gal : ∀ (g : Γ) (y : L'), e.symm (ρ' g y) = ρ g (e.symm y) := fun g y => by
    apply e.injective; rw [e.apply_symm_apply, he_gal, e.apply_symm_apply]
  let eD := Dcris.latticeDualEquiv (p := p) 0 0
    e.toLinearMap he_gal e.symm.toLinearMap he_symm_gal
    (fun y => by simp) (fun x => by simp)
  let M := transportStronglyDivisibleSubmodule (p := p) eD M'
  have hM : IsStronglyDivisible (p := p) (dualRep ρ) M :=
    transportStronglyDivisible (p := p) eD
      (Dcris.latticeDualEquiv_comm_frobQp 0 0 _ he_gal _ he_symm_gal _ _)
      (Dcris.latticeDualEquiv_mem_hodgeFil_iff 0 0 _ he_gal _ he_symm_gal _ _)
      hM'
  let preM : (hM.toFLModule).Carrier →ₗ[ℤ_[p]] (hM'.toFLModule).Carrier :=
    { toFun := fun m => ⟨eD.symm m.1, by
        rcases m.2 with ⟨d, hd, hdeq⟩; rw [← hdeq, LinearEquiv.symm_apply_apply]; exact hd⟩
      map_add' := fun m₁ m₂ => Subtype.ext (map_add eD.symm m₁.1 m₂.1)
      map_smul' := fun c m => Subtype.ext (by
        change eD.symm (Dcris.coeffAction (p := p) _ c m.1) =
          Dcris.coeffAction (p := p) _ c (eD.symm m.1)
        rw [Dcris.coeffAction_zp_eq_smul, Dcris.coeffAction_zp_eq_smul,
          ← algebraMap_smul ℚ_[p] c m.1, map_smul, algebraMap_smul]) }
  let lift : AcrisIntegralLift (p := p) ρ hM :=
    { toAcrisTensor :=
        (TensorProduct.map (LinearMap.id : Acris (p := p) →ₗ[ℤ_[p]] Acris (p := p))
          e.toLinearMap.dualMap).comp (lift'.toAcrisTensor.comp preM)
      toBmax_eq := fun m => by
        change TensorProduct.map (Acris.toBmax (p := p)).toLinearMap LinearMap.id
          (TensorProduct.map LinearMap.id e.toLinearMap.dualMap
            (lift'.toAcrisTensor (preM m))) = m.1.1
        have hcomm : ∀ z : Acris (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] L',
            TensorProduct.map (Acris.toBmax (p := p)).toLinearMap LinearMap.id
              (TensorProduct.map LinearMap.id e.toLinearMap.dualMap z) =
            TensorProduct.map LinearMap.id e.toLinearMap.dualMap
              (TensorProduct.map (Acris.toBmax (p := p)).toLinearMap LinearMap.id z) := by
          intro z
          induction z using TensorProduct.inductionOn with
          | tmul a φ => simp
          | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]
        rw [hcomm, lift'.toBmax_eq]
        have hm := eD.apply_symm_apply m.1
        conv_rhs => rw [← hm]
        change TensorProduct.map LinearMap.id e.toLinearMap.dualMap (preM m).1.1 =
          ((((p : ℚ_[p]) ^ 0)⁻¹) • Dcris.map (p := p) e.toLinearMap.dualMap _ (preM m).1).1
        simp [Dcris.map]
      gal_inv := fun g m => by
        change tensorActionAcris (p := p) (toGp g) (dualRep ρ g)
          (TensorProduct.map LinearMap.id e.toLinearMap.dualMap
            (lift'.toAcrisTensor (preM m))) = _
        have hinter : ∀ z : Acris (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] L',
            tensorActionAcris (p := p) (toGp g) (dualRep ρ g)
              (TensorProduct.map LinearMap.id e.toLinearMap.dualMap z) =
            TensorProduct.map LinearMap.id e.toLinearMap.dualMap
              (tensorActionAcris (p := p) (toGp g) (dualRep ρ' g) z) := by
          intro z
          induction z using TensorProduct.inductionOn with
          | tmul a φ =>
            simp only [tensorActionAcris, TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
              LinearMap.id_coe, id_eq]
            congr 1
            exact (dualRep_dualMap_equivariant e.toLinearMap he_gal g φ).symm
          | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]
        rw [hinter, lift'.gal_inv]; rfl
      frob_compat := fun i m => by
        change frobTensorAcris (p := p)
          (TensorProduct.map LinearMap.id e.toLinearMap.dualMap
            (lift'.toAcrisTensor (preM m.1))) =
          ((p : ℤ_[p]) ^ i) •
            TensorProduct.map LinearMap.id e.toLinearMap.dualMap
              (lift'.toAcrisTensor (preM ((hM.toFLModule).divFrob i m)))
        have hcomm : ∀ z : Acris (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] L',
            frobTensorAcris (p := p) (TensorProduct.map LinearMap.id e.toLinearMap.dualMap z) =
            TensorProduct.map LinearMap.id e.toLinearMap.dualMap (frobTensorAcris (p := p) z) := by
          intro z
          induction z using TensorProduct.inductionOn with
          | tmul a φ => simp [frobTensorAcris]
          | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]
        have hpre_fil : preM m.1 ∈ (hM'.toFLModule).fil i := by
          have hm_eq : m.1.1 = eD (preM m.1).1 := (eD.apply_symm_apply m.1.1).symm
          have hfil : m.1.1 ∈ Dcris.hodgeFil (p := p) (dualRep ρ) (i : ℤ) := m.2
          rw [hm_eq] at hfil
          exact (Dcris.latticeDualEquiv_mem_hodgeFil_iff 0 0 _ he_gal _ he_symm_gal _ _
            (i : ℤ) (preM m.1).1).mp hfil
        have hpre_div : preM ((hM.toFLModule).divFrob i m) =
            (hM'.toFLModule).divFrob i ⟨preM m.1, hpre_fil⟩ := by
          apply Subtype.ext; apply eD.injective
          change eD (eD.symm _) = eD (((p : ℚ_[p]) ^ i)⁻¹ • Dcris.frobQp _ (preM m.1).1)
          rw [LinearEquiv.apply_symm_apply, map_smul, Dcris.latticeDualEquiv_comm_frobQp]
          change ((p : ℚ_[p]) ^ i)⁻¹ • Dcris.frobQp _ m.1.1 =
            ((p : ℚ_[p]) ^ i)⁻¹ • Dcris.frobQp _ (eD (eD.symm m.1.1))
          rw [LinearEquiv.apply_symm_apply]
        rw [hcomm, lift'.frob_compat i ⟨preM m.1, hpre_fil⟩, map_smul, hpre_div] }
  let preM_hom : FLModule.Hom hM.toFLModule hM'.toFLModule :=
    { toLinearMap := preM
      map_fil := fun i => by
        rintro _ ⟨m, hm, rfl⟩
        have hm_eq : m.1 = eD (preM m).1 := (eD.apply_symm_apply m.1).symm
        have hfil : m.1 ∈ Dcris.hodgeFil (p := p) (dualRep ρ) (i : ℤ) := hm
        rw [hm_eq] at hfil
        exact (Dcris.latticeDualEquiv_mem_hodgeFil_iff 0 0 _ he_gal _ he_symm_gal _ _
          (i : ℤ) (preM m).1).mp hfil
      comm_divFrob := fun i m => by
        apply Subtype.ext; apply eD.injective
        change eD (eD.symm _) = eD (((p : ℚ_[p]) ^ i)⁻¹ • Dcris.frobQp _ (preM m.1).1)
        rw [LinearEquiv.apply_symm_apply, map_smul, Dcris.latticeDualEquiv_comm_frobQp]
        change ((p : ℚ_[p]) ^ i)⁻¹ • Dcris.frobQp _ m.1.1 =
          ((p : ℚ_[p]) ^ i)⁻¹ • Dcris.frobQp _ (eD (eD.symm m.1.1))
        rw [LinearEquiv.apply_symm_apply] }
  let fwdM_hom : FLModule.Hom hM'.toFLModule hM.toFLModule :=
    { toLinearMap :=
        { toFun := fun m' => ⟨eD m'.1, ⟨m'.1, m'.2, rfl⟩⟩
          map_add' := fun m₁ m₂ => Subtype.ext (map_add eD m₁.1 m₂.1)
          map_smul' := fun c m' => Subtype.ext (by
            change eD (Dcris.coeffAction (p := p) _ c m'.1) = Dcris.coeffAction (p := p) _ c (eD m'.1)
            rw [Dcris.coeffAction_zp_eq_smul, Dcris.coeffAction_zp_eq_smul,
              ← algebraMap_smul ℚ_[p] c m'.1, map_smul, algebraMap_smul]) }
      map_fil := fun i => by
        rintro _ ⟨m', hm', rfl⟩
        exact (Dcris.latticeDualEquiv_mem_hodgeFil_iff 0 0 _ he_gal _ he_symm_gal _ _
          (i : ℤ) m'.1).mpr hm'
      comm_divFrob := fun i m' => Subtype.ext (by
        change eD (((p : ℚ_[p]) ^ i)⁻¹ • Dcris.frobQp _ m'.1.1) =
          ((p : ℚ_[p]) ^ i)⁻¹ • Dcris.frobQp _ (eD m'.1.1)
        rw [map_smul, Dcris.latticeDualEquiv_comm_frobQp]) }
  have heval_eq : ∀ x : L,
      lift.evalL x =
        TcrisHom.map ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ)))
          preM_hom (lift'.evalL (e x)) := fun x => TcrisHom.ext fun m => by
    change evalAt (p := p) (Acris (p := p)) x
        (TensorProduct.map LinearMap.id e.toLinearMap.dualMap (lift'.toAcrisTensor (preM m))) =
      evalAt (p := p) (Acris (p := p)) (e x) (lift'.toAcrisTensor (preM m))
    exact evalAt_map_dual (Acris (p := p)) e.toLinearMap x _
  refine ⟨M, hM, lift, ?_⟩
  constructor
  · intro x₁ x₂ h
    apply e.injective
    apply hbij'.1
    ext m'
    have h1 := congrArg (fun f => f.toLinearMap (fwdM_hom.toLinearMap m'))
      ((heval_eq x₁).symm.trans (h.trans (heval_eq x₂)))
    have hpf : preM_hom.toLinearMap (fwdM_hom.toLinearMap m') = m' :=
      Subtype.ext (eD.symm_apply_apply m'.1)
    simpa [TcrisHom.map, hpf] using h1
  · intro g
    obtain ⟨y, hy⟩ := hbij'.2
      (TcrisHom.map ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))) fwdM_hom g)
    refine ⟨e.symm y, ?_⟩
    rw [heval_eq, e.apply_symm_apply, hy]
    ext m
    have hfp : fwdM_hom.toLinearMap (preM_hom.toLinearMap m) = m :=
      Subtype.ext (eD.apply_symm_apply m.1)
    exact congrArg g.toLinearMap hfp

/-- Helper for Steps 6–7 of `unconditional_prescribedLattice_realization_of_isCrystalline_split`:
given a strongly divisible lattice `M₀'` with bijective `AcrisIntegralLift` `lift₀'` on `L₀'`,
a `Γ`-stable sublattice `L_sub ≤ L₀'` with `p^n • L₀' ≤ L_sub`, and `HasTorsionRankOneDevissage n`
on `hM₀'.modPowToZp n`, produces the pulled-back strongly divisible lattice `M_sub` and bijective
`AcrisIntegralLift` on `L_sub`. Separated out to keep kernel `whnf` fast and modular. -/
private theorem prescribedLattice_pullback_of_torsionDevissage
    {Γ : Type} [Group Γ] [OverGp Γ p]
    {L₀' : Type} [AddCommGroup L₀'] [Module ℤ_[p] L₀']
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (ρ₀' : Representation ℤ_[p] Γ L₀')
    (L_sub : Submodule ℤ_[p] L₀')
    (hL_sub_gal : ∀ (g : Γ) (x : L₀'), x ∈ L_sub → ρ₀' g x ∈ L_sub)
    (bL_sub : Module.Basis ι ℤ_[p] L_sub)
    {M₀'}
    (hM₀' : IsStronglyDivisible (dualRep ρ₀') M₀')
    (lift₀' : AcrisIntegralLift (p := p) ρ₀' hM₀')
    {n : ℕ} (hpn : ∀ x : L₀', (p : ℤ_[p]) ^ n • x ∈ L_sub)
    (hbij₀' : Function.Bijective lift₀'.evalL)
    (hsurj : Function.Surjective (toGp : Γ → Gp p))
    (hdev₀' : FLModule.HasTorsionRankOneDevissage (p := p) n (hM₀'.modPowToZp n)) :
    ∃ (M_sub : _)
      (hM_sub : IsStronglyDivisible (dualRep (sublatticeRep ρ₀' L_sub hL_sub_gal)) M_sub)
      (lift_sub : AcrisIntegralLift (p := p) (sublatticeRep ρ₀' L_sub hL_sub_gal) hM_sub),
      Function.Bijective lift_sub.evalL := by
  let : AddCommGroup hM₀'.toFLModule.Carrier := hM₀'.toFLModule.addCommGroup
  let : Module ℤ_[p] hM₀'.toFLModule.Carrier := hM₀'.toFLModule.module
  have hM₀'_tors : ∀ x : (hM₀'.modPowToZp n).Carrier, p ^ n • x = 0 := fun x => by
    obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ x
    change (p ^ n : ℕ) • Submodule.mkQ (Ideal.span {(p : ℤ_[p]) ^ n} • (⊤ : Submodule ℤ_[p] hM₀'.toFLModule.Carrier)) m = 0
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℤ_[p]]
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      (Submodule.smul_mem_smul (by rw [Nat.cast_pow]; exact Ideal.subset_span rfl) trivial)
  have hacrisMod_quot_smul_eq : ∀ (c : ℤ_[p]) (x : AcrisMod (p := p) n),
      (Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ n}) c) • x = c • x := by
    intro c x
    let k : ℕ := (PadicInt.toZModPow (p := p) n c).val
    have hker : c - (k : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p]) ^ n} := by
      rw [← PadicInt.ker_toZModPow (p := p) n, RingHom.mem_ker, map_sub, map_natCast,
        ZMod.natCast_zmod_val, sub_self]
    have hmk : Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ n}) c =
        (k : ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ n}) := by
      rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ n})) k]
      exact Ideal.Quotient.eq.mpr hker
    rw [hmk, Nat.cast_smul_eq_nsmul]
    rcases Ideal.mem_span_singleton.mp hker with ⟨q, hq⟩
    have hc : c = (k : ℤ_[p]) + (p : ℤ_[p]) ^ n * q := by linear_combination hq
    have h0 : ((p : ℤ_[p]) ^ n) • (q • x) = 0 := by
      rw [show ((p : ℤ_[p]) ^ n) = ((p ^ n : ℕ) : ℤ_[p]) from (Nat.cast_pow p n).symm,
        Nat.cast_smul_eq_nsmul, nsmul_eq_mul, AcrisMod.natCast_p_pow_eq_zero' (p := p) n, zero_mul]
    rw [hc, add_smul, Nat.cast_smul_eq_nsmul, mul_smul, h0, add_zero]
  let P_quot := (AcrisModPeriodTargetQuot (p := p) n).compGroupHom (toGp (Γ := Γ))
  let P_zp := AcrisModPeriodTarget (p := p) n
  let eT : TcrisHom (hM₀'.toFLModule.modPow hM₀'.sat_p_zp n) P_quot ≃+
      TcrisHom (hM₀'.modPowToZp n) P_zp :=
    { toFun := fun f =>
        { toLinearMap :=
            { toFun := fun x => f.toLinearMap x
              map_add' := f.toLinearMap.map_add'
              map_smul' := fun c x =>
                (f.toLinearMap.map_smul' (Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ n}) c) x).trans
                  (hacrisMod_quot_smul_eq c (f.toLinearMap x)) }
          map_fil := f.map_fil
          comm_divFrob := f.comm_divFrob }
      invFun := fun f =>
        { toLinearMap :=
            { toFun := fun x => f.toLinearMap x
              map_add' := f.toLinearMap.map_add'
              map_smul' := fun c x => by
                obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
                exact (f.toLinearMap.map_smul' a x).trans
                  (hacrisMod_quot_smul_eq a (f.toLinearMap x)).symm }
          map_fil := f.map_fil
          comm_divFrob := f.comm_divFrob }
      left_inv := fun _ => by ext _; rfl
      right_inv := fun _ => by ext _; rfl
      map_add' := fun _ _ => by ext _; rfl }
  let J_sub : Submodule ℤ_[p] L₀' := Ideal.span {(p : ℤ_[p]) ^ n} • (⊤ : Submodule ℤ_[p] L₀')
  let W_quot : AddSubgroup (TcrisHom (hM₀'.toFLModule.modPow hM₀'.sat_p_zp n) P_quot) :=
    (L_sub.map (Submodule.mkQ J_sub)).toAddSubgroup.map (lift₀'.evalLMod n).toAddMonoidHom
  let W_zp : AddSubgroup (TcrisHom (hM₀'.modPowToZp n) P_zp) := W_quot.map eT.toAddMonoidHom
  have hW_gal : ∀ (g : Gp p) (t : TcrisHom (hM₀'.modPowToZp n) P_zp),
      t ∈ W_zp → TcrisHom.galAction (hM₀'.modPowToZp n) P_zp g t ∈ W_zp := by
    rintro g _ ⟨_, ⟨_, ⟨x, hxL, rfl⟩, rfl⟩, rfl⟩
    obtain ⟨γ, rfl⟩ := hsurj g
    refine ⟨lift₀'.evalLMod n (Submodule.mkQ J_sub (ρ₀' γ x)),
      ⟨Submodule.mkQ J_sub (ρ₀' γ x), ⟨ρ₀' γ x, hL_sub_gal γ x hxL, rfl⟩, rfl⟩, ?_⟩
    have hact := lift₀'.evalLMod_galAct n γ (Submodule.mkQ J_sub x)
    ext q
    exact congrArg (fun f : TcrisHom _ P_quot => f.toLinearMap q) hact
  obtain ⟨K_zp, hK_zp_range, _, _, _, _⟩ :=
    TcrisHom.subquotient_closure_of_torsionDevissage (p := p) n hdev₀' hM₀'_tors W_zp hW_gal
  let K : FLModule.StrictSubmodule (hM₀'.toFLModule.modPow hM₀'.sat_p_zp n) :=
    { carrier :=
        { carrier := K_zp.carrier.carrier
          add_mem' := K_zp.carrier.add_mem'
          zero_mem' := K_zp.carrier.zero_mem'
          smul_mem' := fun a _ hx => by
            obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective a
            exact K_zp.carrier.smul_mem c hx }
      divFrob_mem := K_zp.divFrob_mem
      span_divFrob := by
        apply le_antisymm
        · rw [Submodule.span_le]
          rintro _ ⟨_, ⟨i, rfl⟩, ⟨x, hx, rfl⟩⟩
          exact K_zp.divFrob_mem i.1 x hx
        · intro y hy
          have hy' : y ∈ Submodule.span ℤ_[p]
              (⋃ i : Fin (p - 1),
                { z : (hM₀'.modPowToZp n).Carrier |
                  ∃ x : (hM₀'.modPowToZp n).fil i.1, x.1 ∈ K_zp.carrier ∧
                    z = (hM₀'.modPowToZp n).divFrob i.1 x }) := by
            rw [K_zp.span_divFrob]; exact hy
          let S_quot : Submodule (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ n})
              (hM₀'.toFLModule.modPow hM₀'.sat_p_zp n).Carrier :=
            Submodule.span (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ n})
              (⋃ i : Fin (p - 1),
                { z : (hM₀'.toFLModule.modPow hM₀'.sat_p_zp n).Carrier |
                  ∃ x : (hM₀'.toFLModule.modPow hM₀'.sat_p_zp n).fil i.1, x.1 ∈ K_zp.carrier.carrier ∧
                    z = (hM₀'.toFLModule.modPow hM₀'.sat_p_zp n).divFrob i.1 x })
          change y ∈ S_quot
          refine Submodule.span_induction (p := fun (z : (hM₀'.modPowToZp n).Carrier) _ => (z : (hM₀'.toFLModule.modPow hM₀'.sat_p_zp n).Carrier) ∈ S_quot)
            ?_ ?_ ?_ ?_ hy'
          · intro z hz; exact Submodule.subset_span hz
          · exact S_quot.zero_mem
          · intro a b _ _ ha hb; exact S_quot.add_mem ha hb
          · intro c z _ hz
            exact S_quot.smul_mem (Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ n}) c) hz }
  have hK_realizes : (TcrisHom.map P_quot K.mkQHom).range = W_quot := by
    ext t
    constructor
    · rintro ⟨f, rfl⟩
      have hmem : eT (TcrisHom.map P_quot K.mkQHom f) ∈ W_zp := by
        rw [← hK_zp_range]
        refine ⟨{
          toLinearMap :=
            { toFun := fun q => f.toLinearMap q
              map_add' := f.toLinearMap.map_add'
              map_smul' := fun c q =>
                (f.toLinearMap.map_smul' (Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ n}) c) q).trans
                  (hacrisMod_quot_smul_eq c (f.toLinearMap q)) }
          map_fil := f.map_fil
          comm_divFrob := f.comm_divFrob }, ?_⟩
        ext x; rfl
      rcases hmem with ⟨t', ht', ht'eq⟩
      exact (eT.injective ht'eq) ▸ ht'
    · intro ht
      have ht_zp : eT t ∈ (TcrisHom.map P_zp K_zp.mkQHom).range := by
        rw [hK_zp_range]; exact ⟨t, ht, rfl⟩
      rcases ht_zp with ⟨f, hf⟩
      refine ⟨{
        toLinearMap :=
          { toFun := fun q => f.toLinearMap q
            map_add' := f.toLinearMap.map_add'
            map_smul' := fun a q => by
              obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective a
              exact (f.toLinearMap.map_smul' c q).trans
                (hacrisMod_quot_smul_eq c (f.toLinearMap q)).symm }
        map_fil := f.map_fil
        comm_divFrob := f.comm_divFrob }, ?_⟩
      ext x
      exact congrArg (fun g : TcrisHom (hM₀'.modPowToZp n) P_zp => g.toLinearMap x) hf
  have hmod_inj : Function.Injective (lift₀'.evalLMod n) :=
    AcrisIntegralLift.evalLMod_injective_of_evalL_bijective lift₀' hbij₀' n
  obtain ⟨K', hK_dvd, hbij_sub⟩ :=
    exists_pulledBackAcrisIntegralLift_evalL_bijective_of_subquotientClosure (p := p)
      ρ₀' L_sub hL_sub_gal bL_sub lift₀' hpn hbij₀' hmod_inj K hK_realizes
  exact ⟨_, pulledBackLattice_isStronglyDivisible (p := p) ρ₀' L_sub hL_sub_gal hpn K',
    pulledBackAcrisIntegralLift (p := p) ρ₀' L_sub hL_sub_gal bL_sub lift₀' hpn K' hK_dvd, hbij_sub⟩

set_option maxHeartbeats 6400000 in
/-- **Prescribed-Lattice Realization Theorem (Arbitrary Rank `d ≥ 1`, over `ℤ_[p]`):**
For any finite free `ℤ_[p]`-lattice `L` of arbitrary rank `d ≥ 1` with `IsCrystalline (dualRep ρ)`
(Hodge–Tate weights in `[0, p - 2]`, surjective `toGp : Γ → Gp p`) such that finite strongly
divisible lattices in `D_cris(dualRep ρ)` admit `HasTorsionRankOneDevissage n` modulo `p^n`,
there exists a strongly divisible lattice `M(L) ⊂ D_cris(L^∨)` with explicit
`AcrisIntegralLift` `liftL` satisfying:
1. `Module.Finite ℤ_[p] hML.toFLModule.Carrier` and `Module.Free ℤ_[p] hML.toFLModule.Carrier`,
2. Bijective `liftL.evalL : L ≃ T_cris^*(M(L), A_cris)`,
3. Bijective `liftL.evalLMod m : L / p^m L ≃ T_cris^*(M(L) / p^m, A_cris / p^m)` for all `m : ℕ`,
4. Saturation `(hML.toFLModule).toFilteredModule.IsSaturated`, and
5. Projective graded pieces `Module.Projective (ZpMod p m) ((hML.toFLModule.modPow ... m).gr i)`
   for all `m, i : ℕ`.

The hypotheses do not include `eComp`, `hsurj` (transition surjectivity), `|T_1| = p^d`,
`bT`, or `K`. -/
theorem unconditional_prescribedLattice_realization_of_isCrystalline_split
    {Γ : Type} [Group Γ] [OverGp Γ p]
    {L : Type} [AddCommGroup L] [Module ℤ_[p] L]
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ_[p] L)
    {ρ : Representation ℤ_[p] Γ L}
    (hcris : IsCrystalline (p := p) (dualRep ρ))
    (hfil_zero : Dcris.hodgeFil (p := p) (dualRep ρ) 0 = ⊤)
    (hfil_top : Dcris.hodgeFil (p := p) (dualRep ρ) ((p - 1 : ℕ) : ℤ) = ⊥)
    (hsurj : Function.Surjective (OverGp.toGp (Γ := Γ) (p := p)))
    (hdev : ∀ (n : ℕ)
      (M : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ)))
      (hM : IsStronglyDivisible (p := p) (dualRep ρ) M)
      [Module.Finite ℤ_[p] (hM.toFLModule).Carrier],
      FLModule.HasTorsionRankOneDevissage (p := p) n (hM.modPowToZp n)) :
    ∃ (M : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ)))
      (hM : IsStronglyDivisible (p := p) (dualRep ρ) M)
      (lift : AcrisIntegralLift (p := p) ρ hM),
      Module.Finite ℤ_[p] (hM.toFLModule).Carrier ∧
      Module.Free ℤ_[p] (hM.toFLModule).Carrier ∧
      Function.Bijective lift.evalL ∧
      (∀ m : ℕ, Function.Bijective (lift.evalLMod m)) ∧
      (hM.toFLModule).toFilteredModule.IsSaturated ∧
      (∀ m i : ℕ, Module.Projective (ZpMod p m) ((hM.toFLModule.modPow hM.sat_p_zp m).gr i)) := by
  -- Step 1: Obtain a finite free strongly divisible lattice `M₀ ⊂ D_cris(dualRep ρ)` + `eComp`.
  have hK0 := BmaxFixed.eq_Qp_of_surjective_toGp (p := p) hsurj
  have hunram := isUnramifiedBase_of_surjective_toGp (p := p) hsurj
  have : FiniteDimensional ℚ_[p] (Dcris (p := p) (dualRep ρ)) :=
    (Dcris.finiteDimensional_and_finrank_of_isCrystalline (p := p) b.dualBasis hcris hK0 hunram).1
  have hwa := Dcris.isWeaklyAdmissible_of_isCrystalline_of_surjective_toGp
    (p := p) (dualRep ρ) hcris hfil_zero hfil_top hsurj
  let D := Dcris.toFilteredPhiModule (p := p) (dualRep ρ) hfil_zero hfil_top
  obtain ⟨M_raw, hM_full, -, hM_eq⟩ := D.exists_stronglyDivisible_of_isWeaklyAdmissible hwa.1 hwa
  let M₀ := Dcris.toCoeffSubmodule (p := p) (dualRep ρ) M_raw
  let hM₀ := Dcris.isStronglyDivisible_of_laffailleOp_eq (p := p) (dualRep ρ) hfil_zero hfil_top M_raw hM_eq
  have hM₀_full : ∀ x : Dcris (p := p) (dualRep ρ), ∃ k : ℕ, ((p : ℚ_[p]) ^ k) • x ∈ M₀ := by
    intro x
    have hx : x ∈ Submodule.span ℚ_[p] (M_raw : Set (Dcris (p := p) (dualRep ρ))) := by
      rw [hM_full.2]; trivial
    refine Submodule.span_induction (p := fun y _ => ∃ k : ℕ, ((p : ℚ_[p]) ^ k) • y ∈ M_raw) ?_ ?_ ?_ ?_ hx
    · intro y hy; exact ⟨0, by simpa using hy⟩
    · exact ⟨0, by simp⟩
    · rintro y₁ y₂ _ _ ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
      refine ⟨max k₁ k₂, ?_⟩
      rw [smul_add]
      refine M_raw.add_mem ?_ ?_
      · have h1 : ((p : ℚ_[p]) ^ max k₁ k₂) • y₁ =
            ((p : ℤ_[p]) ^ (max k₁ k₂ - k₁)) • (((p : ℚ_[p]) ^ k₁) • y₁) := by
          rw [← algebraMap_smul ℚ_[p] ((p : ℤ_[p]) ^ (max k₁ k₂ - k₁)), smul_smul, map_pow,
            map_natCast, ← pow_add, Nat.sub_add_cancel (le_max_left k₁ k₂)]
        rw [h1]; exact M_raw.smul_mem _ hk₁
      · have h2 : ((p : ℚ_[p]) ^ max k₁ k₂) • y₂ =
            ((p : ℤ_[p]) ^ (max k₁ k₂ - k₂)) • (((p : ℚ_[p]) ^ k₂) • y₂) := by
          rw [← algebraMap_smul ℚ_[p] ((p : ℤ_[p]) ^ (max k₁ k₂ - k₂)), smul_smul, map_pow,
            map_natCast, ← pow_add, Nat.sub_add_cancel (le_max_right k₁ k₂)]
        rw [h2]; exact M_raw.smul_mem _ hk₂
    · rintro q y _ ⟨k, hk⟩
      obtain ⟨m, z, hmz⟩ := exists_pow_p_mul_mem_zp_o6 (p := p) q
      refine ⟨m + k, ?_⟩
      have h1 : ((p : ℚ_[p]) ^ (m + k)) • (q • y) = z • (((p : ℚ_[p]) ^ k) • y) := by
        rw [smul_smul, ← algebraMap_smul ℚ_[p] z, smul_smul, pow_add, mul_assoc,
          mul_comm ((p : ℚ_[p]) ^ k), ← mul_assoc, hmz]; rfl
      rw [h1]; exact M_raw.smul_mem z hk
  let eM_raw : M_raw ≃ₗ[ℤ_[p]] (hM₀.toFLModule).Carrier :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => Subtype.ext (Dcris.coeffAction_zp_eq_smul (p := p) (dualRep ρ) r x.1).symm }
  have : Module.Finite ℤ_[p] M_raw := Module.Finite.iff_fg.mpr hM_full.1
  have : Module.Finite ℤ_[p] (hM₀.toFLModule).Carrier := Module.Finite.equiv eM_raw
  have htf_raw : Module.IsTorsionFree ℤ_[p] M_raw := by
    refine (Module.isTorsionFree_iff_smul_eq_zero (R := ℤ_[p]) (M := M_raw)).mpr fun r m hrm => ?_
    have h1 : (algebraMap ℤ_[p] ℚ_[p] r) • m.1 = 0 := by rw [algebraMap_smul]; exact congrArg Subtype.val hrm
    rcases smul_eq_zero.mp h1 with hr | hm
    · exact Or.inl (FaithfulSMul.algebraMap_injective ℤ_[p] ℚ_[p] (hr.trans (map_zero _).symm))
    · exact Or.inr (Subtype.ext hm)
  have : Module.Free ℤ_[p] M_raw := Module.free_of_finite_type_torsion_free'
  have : Module.Free ℤ_[p] (hM₀.toFLModule).Carrier := Module.Free.of_equiv eM_raw
  let eComp := hM₀.bcrisCompEquiv_of_isCrystalline b.dualBasis hcris hK0 hunram hM₀_full
  let heComp_gal := hM₀.bcrisCompEquiv_gal_one_tmul b.dualBasis hcris hK0 hunram hM₀_full
  let heComp_frob := hM₀.bcrisCompEquiv_frob_one_tmul b.dualBasis hcris hK0 hunram hM₀_full
  let heComp_toBmax := hM₀.bcrisCompEquiv_toBmax b.dualBasis hcris hK0 hunram hM₀_full
  let hfil0 := fun f i =>
    hM₀.bcrisCompEquiv_compToBcrisDual_mem_BdRPlus b.dualBasis hcris hK0 hunram hM₀_full f (b.dualBasis i)
  -- Step 2: Initial lattice `L₀ ⊂ ℚ_[p] ⊗ L` with `lift₀` and bijective `lift₀.evalL`.
  obtain ⟨M₀_L₀, hM₀_L₀, lift₀, hbij₀, _, hfull₀, _⟩ :=
    initialLattice_acrisIntegralLift_and_evalL_bijective_unconditional (p := p) (Γ := Γ)
      b hM₀ eComp heComp_gal heComp_frob heComp_toBmax hfil0
  let L₀ := hM₀.initialLattice b eComp heComp_frob hfil0
  have hL₀_gal := hM₀.initialLattice_gal_stable b eComp heComp_gal heComp_frob hfil0
  -- Step 3: Compare `L₀` with `L_in_V = range (latticeEmbedV : L → ℚ_[p] ⊗ L)` via `exists_rescaled_lattice_sandwich`.
  let L_in_V : Submodule ℤ_[p] (ℚ_[p] ⊗[ℤ_[p]] L) := LinearMap.range (latticeEmbedV (p := p) (L := L))
  have hL_in_V_gal : ∀ (g : Γ) (v : ℚ_[p] ⊗[ℤ_[p]] L), v ∈ L_in_V → rationalRep (p := p) ρ g v ∈ L_in_V := by
    rintro g _ ⟨ℓ, rfl⟩
    exact ⟨ρ g ℓ, by simp [latticeEmbedV, rationalRep]⟩
  have hfg_L : L_in_V.FG := by
    rw [show L_in_V = Submodule.map (latticeEmbedV (p := p) (L := L)) ⊤ from LinearMap.range_eq_map _]
    exact (Module.Finite.of_basis b).fg_top.map (latticeEmbedV (p := p) (L := L))
  have hfg₀ : L₀.FG := by
    let eL₀ := hM₀.initialLatticeEquiv b eComp heComp_frob hfil0
    have hfinT := (TcrisHom.finite_free_unconditional (p := p) (Γ := Γ) hM₀.toFLModule hM₀.sat_p_zp
      (Module.finrank ℤ_[p] hM₀.toFLModule.Carrier) rfl).1
    have : Module.Finite ℤ_[p] L₀ := Module.Finite.equiv eL₀
    simpa using (Module.Finite.fg_top (R := ℤ_[p]) (M := L₀)).map L₀.subtype
  have hspan_L : ∀ v : ℚ_[p] ⊗[ℤ_[p]] L, ∃ k : ℕ, ((p : ℚ_[p]) ^ k) • v ∈ L_in_V := by
    let bQ := b.baseChange ℚ_[p]
    intro v
    choose k z hkz using fun i : ι => exists_pow_p_mul_mem_zp_o6 (p := p) (bQ.repr v i)
    let K : ℕ := Finset.univ.sup k
    refine ⟨K, ∑ i : ι, ((p : ℤ_[p]) ^ (K - k i) * z i) • b i, ?_⟩
    change (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] (∑ i : ι, ((p : ℤ_[p]) ^ (K - k i) * z i) • b i) = ((p : ℚ_[p]) ^ K) • v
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
  obtain ⟨b_scale, n, hpn_le, hL_le⟩ :=
    exists_rescaled_lattice_sandwich (p := p) L₀ L_in_V hfg₀ hfg_L hfull₀ hspan_L
  -- Step 4: Rescale `L₀` to `L₀' = p^{-b_scale} • L₀` via `rescaled_initialLattice_realization`.
  let L₀' : Submodule ℤ_[p] (ℚ_[p] ⊗[ℤ_[p]] L) :=
    L₀.map ((LinearMap.lsmul ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] L) (((p : ℚ_[p]) ^ b_scale)⁻¹)).restrictScalars ℤ_[p])
  have hρV_Qp : ∀ (g : Γ) (q : ℚ_[p]) (v : ℚ_[p] ⊗[ℤ_[p]] L),
      rationalRep (p := p) ρ g (q • v) = q • rationalRep (p := p) ρ g v := fun g q v => by
    induction v using TensorProduct.inductionOn with
    | tmul a ℓ => simp [rationalRep, smul_tmul']
    | add v₁ v₂ hv₁ hv₂ => simp only [smul_add, map_add, hv₁, hv₂]
  have hL₀'_gal : ∀ (g : Γ) (x : ℚ_[p] ⊗[ℤ_[p]] L), x ∈ L₀' → rationalRep (p := p) ρ g x ∈ L₀' := by
    rintro g _ ⟨x, hx, rfl⟩
    exact ⟨rationalRep (p := p) ρ g x, hL₀_gal g x hx, (hρV_Qp g _ x).symm⟩
  obtain ⟨M₀', hM₀', lift₀', hbij₀'⟩ :=
    rescaled_initialLattice_realization (p := p) (rationalRep (p := p) ρ) hρV_Qp
      L₀ hL₀_gal lift₀ hbij₀ b_scale
  let ρ₀' := sublatticeRep (rationalRep (p := p) ρ) L₀' hL₀'_gal
  -- Embed `L_in_V` as a `Γ`-stable sublattice `L_sub ≤ L₀'` with `p^n • L₀' ≤ L_sub`.
  let L_sub : Submodule ℤ_[p] L₀' := L_in_V.comap L₀'.subtype
  have hL_sub_gal : ∀ (g : Γ) (x : L₀'), x ∈ L_sub → ρ₀' g x ∈ L_sub :=
    fun g x hx => hL_in_V_gal g x.1 hx
  have hpn : ∀ x : L₀', ((p : ℤ_[p]) ^ n) • x ∈ L_sub := fun x =>
    hpn_le (Submodule.smul_mem_smul (Ideal.subset_span rfl) x.2)
  -- `L ≃ₗ[ℤ_[p]] L_sub` via `ℓ ↦ ⟨1 ⊗ₜ ℓ, hL_le ⟨ℓ, rfl⟩⟩`.
  let eL_sub : L ≃ₗ[ℤ_[p]] L_sub :=
    LinearEquiv.ofBijective
      ({ toFun := fun ℓ => ⟨⟨(1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] ℓ, hL_le ⟨ℓ, rfl⟩⟩, ⟨ℓ, rfl⟩⟩
         map_add' := fun ℓ₁ ℓ₂ => Subtype.ext (Subtype.ext (tmul_add _ ℓ₁ ℓ₂))
         map_smul' := fun c ℓ => Subtype.ext (Subtype.ext (TensorProduct.tmul_smul c (1 : ℚ_[p]) ℓ)) } :
        L →ₗ[ℤ_[p]] L_sub)
      ⟨fun ℓ₁ ℓ₂ h => latticeEmbedV_inj (p := p) b (congrArg (fun z : L_sub => z.1.1) h),
       fun ⟨⟨_, _⟩, ⟨ℓ, hℓ⟩⟩ => ⟨ℓ, Subtype.ext (Subtype.ext hℓ)⟩⟩
  have heL_sub_gal : ∀ (g : Γ) (ℓ : L), eL_sub (ρ g ℓ) = sublatticeRep ρ₀' L_sub hL_sub_gal g (eL_sub ℓ) :=
    fun g ℓ => Subtype.ext (Subtype.ext (by
      change (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] ρ g ℓ = TensorProduct.map LinearMap.id (ρ g) ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] ℓ)
      simp))
  let bL_sub : Module.Basis ι ℤ_[p] L_sub := b.map eL_sub
  -- Step 5: Verify `M₀'` is `Module.Finite` and `hM₀'.modPowToZp n` has `HasTorsionRankOneDevissage n`.
  -- Quasi-isomorphism between `L₀'` and `L` gives `eD_to_L : Dcris (dualRep ρ₀') ≃ₗ[ℚ_[p]] Dcris (dualRep ρ)`.
  let u₁ : L →ₗ[ℤ_[p]] L₀' := L_sub.subtype.comp eL_sub.toLinearMap
  have hu₁_gal : ∀ (g : Γ) (ℓ : L), u₁ (ρ g ℓ) = ρ₀' g (u₁ ℓ) := fun g ℓ =>
    congrArg Subtype.val (heL_sub_gal g ℓ)
  let u₂ : L₀' →ₗ[ℤ_[p]] L :=
    { toFun := fun x => eL_sub.symm ⟨((p : ℤ_[p]) ^ n) • x, hpn x⟩
      map_add' := fun x₁ x₂ => by
        rw [← map_add eL_sub.symm]; congr 1; exact Subtype.ext (smul_add _ x₁ x₂)
      map_smul' := fun c x => by
        rw [← map_smul eL_sub.symm]; congr 1; exact Subtype.ext (smul_comm _ c x) }
  have hu₂_gal : ∀ (g : Γ) (x : L₀'), u₂ (ρ₀' g x) = ρ g (u₂ x) := fun g x => by
    apply eL_sub.injective
    rw [heL_sub_gal g]
    change eL_sub (eL_sub.symm ⟨((p : ℤ_[p]) ^ n) • ρ₀' g x, hpn (ρ₀' g x)⟩) =
      sublatticeRep ρ₀' L_sub hL_sub_gal g (eL_sub (eL_sub.symm ⟨((p : ℤ_[p]) ^ n) • x, hpn x⟩))
    rw [eL_sub.apply_symm_apply, eL_sub.apply_symm_apply]
    exact Subtype.ext (map_smul (ρ₀' g) ((p : ℤ_[p]) ^ n) x).symm
  have h12 : ∀ x : L₀', u₁ (u₂ x) = ((p : ℤ_[p]) ^ (0 + n)) • x := fun x => by
    change L_sub.subtype (eL_sub (eL_sub.symm ⟨((p : ℤ_[p]) ^ n) • x, hpn x⟩)) = ((p : ℤ_[p]) ^ (0 + n)) • x
    rw [eL_sub.apply_symm_apply, zero_add]; rfl
  have h21 : ∀ ℓ : L, u₂ (u₁ ℓ) = ((p : ℤ_[p]) ^ (0 + n)) • ℓ := fun ℓ => by
    apply eL_sub.injective
    simp only [u₁, u₂, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, zero_add, map_smul]
    rw [eL_sub.apply_symm_apply]; rfl
  have hcris_L₀' : IsCrystalline (p := p) (dualRep ρ₀') :=
    isCrystalline_of_quasiIso (p := p) n u₂.dualMap (dualRep_dualMap_equivariant u₂ hu₂_gal)
      u₁.dualMap (dualRep_dualMap_equivariant u₁ hu₁_gal)
      (fun φ => LinearMap.ext fun x => by
        change φ (u₁ (u₂ x)) = ((p : ℤ_[p]) ^ n) • φ x
        rw [h12 x, zero_add, map_smul]) hcris
  -- `L₀'` is finite free (since `L₀' ≃ L₀` is finitely generated and torsion-free over `ℤ_[p]`).
  have hfin_L₀ : Module.Finite ℤ_[p] L₀ := Module.Finite.iff_fg.mpr hfg₀
  let scaleMap : L₀ →ₗ[ℤ_[p]] L₀' :=
    { toFun := fun x => ⟨(((p : ℚ_[p]) ^ b_scale)⁻¹) • x.1, ⟨x.1, x.2, rfl⟩⟩
      map_add' := fun x y => Subtype.ext (smul_add _ x.1 y.1)
      map_smul' := fun c x => Subtype.ext (by
        change (((p : ℚ_[p]) ^ b_scale)⁻¹) • (c • x.1) = c • ((((p : ℚ_[p]) ^ b_scale)⁻¹) • x.1)
        rw [← algebraMap_smul ℚ_[p] c, smul_comm, algebraMap_smul]) }
  have hfin_L₀' : Module.Finite ℤ_[p] L₀' :=
    Module.Finite.of_surjective scaleMap (fun ⟨_, x, hx, hxy⟩ => ⟨⟨x, hx⟩, Subtype.ext hxy⟩)
  have htf_L₀' : Module.IsTorsionFree ℤ_[p] L₀' := by
    refine (Module.isTorsionFree_iff_smul_eq_zero (R := ℤ_[p]) (M := L₀')).mpr fun c x hcx => ?_
    have h1 : (algebraMap ℤ_[p] ℚ_[p] c) • x.1 = 0 := by rw [algebraMap_smul]; exact congrArg Subtype.val hcx
    rcases smul_eq_zero.mp h1 with hc | hx
    · exact Or.inl (FaithfulSMul.algebraMap_injective ℤ_[p] ℚ_[p] (hc.trans (map_zero _).symm))
    · exact Or.inr (Subtype.ext hx)
  have hL₀'_free : Module.Free ℤ_[p] L₀' := Module.free_of_finite_type_torsion_free'
  let bL₀' : Module.Basis (Fin (Module.finrank ℤ_[p] L₀')) ℤ_[p] L₀' := Module.finBasis ℤ_[p] L₀'
  obtain ⟨hM₀'_fin, _⟩ :=
    IsStronglyDivisible.moduleFinite_and_free_of_acrisIntegralLift bL₀' hcris_L₀' hsurj hM₀' lift₀'
  -- Transport `M₀'` to `M_tilde ⊂ D_cris(dualRep ρ)` via `eD_to_L` to apply `hdev n`.
  let eD_to_L := Dcris.latticeDualEquiv (p := p) 0 n u₁ hu₁_gal u₂ hu₂_gal h12 h21
  let M_tilde := transportStronglyDivisibleSubmodule (p := p) eD_to_L M₀'
  have hM_tilde : IsStronglyDivisible (p := p) (dualRep ρ) M_tilde :=
    transportStronglyDivisible (p := p) eD_to_L
      (Dcris.latticeDualEquiv_comm_frobQp 0 n u₁ hu₁_gal u₂ hu₂_gal h12 h21)
      (Dcris.latticeDualEquiv_mem_hodgeFil_iff 0 n u₁ hu₁_gal u₂ hu₂_gal h12 h21)
      hM₀'
  let eM_iso : FLModule.Iso hM₀'.toFLModule hM_tilde.toFLModule :=
    { hom :=
        { toLinearMap :=
            { toFun := fun m => ⟨eD_to_L m.1, ⟨m.1, m.2, rfl⟩⟩
              map_add' := fun m₁ m₂ => Subtype.ext (map_add eD_to_L m₁.1 m₂.1)
              map_smul' := fun c m => Subtype.ext (by
                change eD_to_L (Dcris.coeffAction (p := p) _ c m.1) = Dcris.coeffAction (p := p) _ c (eD_to_L m.1)
                rw [Dcris.coeffAction_zp_eq_smul, Dcris.coeffAction_zp_eq_smul,
                  ← algebraMap_smul ℚ_[p] c m.1, map_smul, algebraMap_smul]) }
          map_fil := fun i => by
            rintro _ ⟨m, hm, rfl⟩
            exact (Dcris.latticeDualEquiv_mem_hodgeFil_iff 0 n u₁ hu₁_gal u₂ hu₂_gal h12 h21 (i : ℤ) m.1).mpr hm
          comm_divFrob := fun i m => Subtype.ext (by
            change eD_to_L (((p : ℚ_[p]) ^ i)⁻¹ • Dcris.frobQp _ m.1.1) =
              ((p : ℚ_[p]) ^ i)⁻¹ • Dcris.frobQp _ (eD_to_L m.1.1)
            rw [map_smul, Dcris.latticeDualEquiv_comm_frobQp]) }
      inv :=
        { toLinearMap :=
            { toFun := fun m => ⟨eD_to_L.symm m.1, by
                rcases m.2 with ⟨d, hd, hdeq⟩; rw [← hdeq, eD_to_L.symm_apply_apply]; exact hd⟩
              map_add' := fun m₁ m₂ => Subtype.ext (map_add eD_to_L.symm m₁.1 m₂.1)
              map_smul' := fun c m => Subtype.ext (by
                change eD_to_L.symm (Dcris.coeffAction (p := p) _ c m.1) =
                  Dcris.coeffAction (p := p) _ c (eD_to_L.symm m.1)
                rw [Dcris.coeffAction_zp_eq_smul, Dcris.coeffAction_zp_eq_smul,
                  ← algebraMap_smul ℚ_[p] c m.1, map_smul, algebraMap_smul]) }
          map_fil := fun i => by
            rintro _ ⟨m, hm, rfl⟩
            have h1 : m.1 = eD_to_L (eD_to_L.symm m.1) := (eD_to_L.apply_symm_apply m.1).symm
            have hfil : m.1 ∈ Dcris.hodgeFil (p := p) (dualRep ρ) (i : ℤ) := hm
            rw [h1] at hfil
            exact (Dcris.latticeDualEquiv_mem_hodgeFil_iff 0 n u₁ hu₁_gal u₂ hu₂_gal h12 h21
              (i : ℤ) (eD_to_L.symm m.1)).mp hfil
          comm_divFrob := fun i m => by
            apply Subtype.ext; apply eD_to_L.injective
            change eD_to_L (eD_to_L.symm _) = eD_to_L (((p : ℚ_[p]) ^ i)⁻¹ • Dcris.frobQp _ (eD_to_L.symm m.1.1))
            rw [eD_to_L.apply_symm_apply, map_smul, Dcris.latticeDualEquiv_comm_frobQp]
            change ((p : ℚ_[p]) ^ i)⁻¹ • Dcris.frobQp _ m.1.1 =
              ((p : ℚ_[p]) ^ i)⁻¹ • Dcris.frobQp _ (eD_to_L (eD_to_L.symm m.1.1))
            rw [eD_to_L.apply_symm_apply] }
      hom_inv := FLModule.Hom.ext fun m => Subtype.ext (eD_to_L.apply_symm_apply m.1)
      inv_hom := FLModule.Hom.ext fun m => Subtype.ext (eD_to_L.symm_apply_apply m.1) }
  have : Module.Finite ℤ_[p] (hM_tilde.toFLModule).Carrier :=
    Module.Finite.equiv (LinearEquiv.ofBijective eM_iso.hom.toLinearMap eM_iso.hom_bijective)
  have hdev_tilde : FLModule.HasTorsionRankOneDevissage (p := p) n (hM_tilde.modPowToZp n) :=
    hdev n M_tilde hM_tilde
  -- Transport `HasTorsionRankOneDevissage n` back to `hM₀'.modPowToZp n`.
  let eMod_hom : FLModule.Hom (hM₀'.modPowToZp n) (hM_tilde.modPowToZp n) :=
    (eM_iso.hom.modPow hM₀'.sat_p_zp hM_tilde.sat_p_zp n).restrictScalars
      (Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ n})) (fun _ => rfl) Function.surjective_id
  let eMod_inv : FLModule.Hom (hM_tilde.modPowToZp n) (hM₀'.modPowToZp n) :=
    (eM_iso.inv.modPow hM_tilde.sat_p_zp hM₀'.sat_p_zp n).restrictScalars
      (Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ n})) (fun _ => rfl) Function.surjective_id
  let : AddCommGroup hM_tilde.toFLModule.Carrier := hM_tilde.toFLModule.addCommGroup
  let : Module ℤ_[p] hM_tilde.toFLModule.Carrier := hM_tilde.toFLModule.module
  let : AddCommGroup hM₀'.toFLModule.Carrier := hM₀'.toFLModule.addCommGroup
  let : Module ℤ_[p] hM₀'.toFLModule.Carrier := hM₀'.toFLModule.module
  let eMod_iso : FLModule.Iso (hM₀'.modPowToZp n) (hM_tilde.modPowToZp n) :=
    { hom := eMod_hom
      inv := eMod_inv
      hom_inv := FLModule.Hom.ext fun q => by
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
        change Submodule.mkQ _ (eM_iso.hom.toLinearMap (eM_iso.inv.toLinearMap x)) = Submodule.mkQ _ x
        exact congrArg (Submodule.mkQ _) (congrArg (fun u : FLModule.Hom _ _ => u.toLinearMap x) eM_iso.hom_inv)
      inv_hom := FLModule.Hom.ext fun q => by
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
        change Submodule.mkQ _ (eM_iso.inv.toLinearMap (eM_iso.hom.toLinearMap x)) = Submodule.mkQ _ x
        exact congrArg (Submodule.mkQ _) (congrArg (fun u : FLModule.Hom _ _ => u.toLinearMap x) eM_iso.inv_hom) }
  have hdev₀' : FLModule.HasTorsionRankOneDevissage (p := p) n (hM₀'.modPowToZp n) :=
    FLModule.HasTorsionRankOneDevissage.of_iso eMod_iso hdev_tilde
  -- Steps 6–7: Apply `prescribedLattice_pullback_of_torsionDevissage`.
  obtain ⟨_, hML_sub, lift_sub, hbij_sub⟩ :=
    prescribedLattice_pullback_of_torsionDevissage (p := p)
      ρ₀' L_sub hL_sub_gal bL_sub hM₀' lift₀' hpn hbij₀' hsurj hdev₀'
  -- Step 8: Transport back from `L_sub` to `L` along `eL_sub`, and deduce `Module.Finite`, `Module.Free`,
  -- `evalLMod` bijectivity for all `m : ℕ`, `IsSaturated`, and `gr_projective`.
  obtain ⟨M, hM, lift, hbij_L⟩ :=
    transport_acrisIntegralLift_of_linearEquiv (p := p) eL_sub heL_sub_gal hML_sub lift_sub hbij_sub
  obtain ⟨hM_fin, hM_free⟩ :=
    IsStronglyDivisible.moduleFinite_and_free_of_acrisIntegralLift b hcris hsurj hM lift
  have : Module.Finite ℤ_[p] (hM.toFLModule).Carrier := hM_fin
  have : Module.Free ℤ_[p] (hM.toFLModule).Carrier := hM_free
  refine ⟨M, hM, lift, hM_fin, hM_free, hbij_L,
    fun m => AcrisIntegralLift.evalLMod_bijective_of_evalL_bijective_unconditional lift hbij_L m,
    hM.isSaturated_of_isIntegral, fun m i => ?_⟩
  have hp_ne : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  exact hM.modPow_gr_projective hp_ne m i

end PrescribedLatticeAssembly

/-! ============================================================================================
## Section 2: Canonical `f = 1` (`k = ZMod p`) Witt & `UnramCoeffRing` Equivalence
============================================================================================ -/

section WittModZModEquiv

variable {p : ℕ} [hp : ThePrime p]

/-- Canonical ring homomorphism `ZMod p →+* OFlat (p := p)`. -/
def zmodToOFlat : ZMod p →+* OFlat (p := p) :=
  ZMod.castHom dvd_rfl (OFlat (p := p))

lemma zmodToOFlat_galFix (g : Gp p) (a : ZMod p) :
    g • zmodToOFlat (p := p) a = zmodToOFlat (p := p) a := by
  have : Fact p.Prime := ⟨hp.out⟩
  have ha : zmodToOFlat (p := p) a = (a.val : OFlat (p := p)) := by
    change ZMod.castHom dvd_rfl (OFlat (p := p)) a = (a.val : OFlat (p := p))
    rw [← map_natCast (ZMod.castHom dvd_rfl (OFlat (p := p))), ZMod.natCast_zmod_val]
  rw [ha]
  exact map_natCast (MulSemiringAction.toRingHom (Gp p) (OFlat (p := p)) g) a.val

/-- For `k = ZMod p`, `WittMod.fromZMod p (ZMod p) m : ZMod (p ^ m) →+* WittMod p (ZMod p) m`
is a ring isomorphism `ZMod (p ^ m) ≃+* WittMod p (ZMod p) m` for every `m : ℕ`. -/
def wittModZModEquivZMod (m : ℕ) :
    letI : Fact p.Prime := ⟨hp.out⟩
    ZMod (p ^ m) ≃+* WittMod p (ZMod p) m := by
  haveI : Fact p.Prime := ⟨hp.out⟩
  haveI : NeZero (p ^ m) := ⟨pow_ne_zero m hp.out.ne_zero⟩
  have hsurj : Function.Surjective (WittMod.fromZMod p (ZMod p) m) := by
    have hall : ∀ n : ℕ, ∀ w : WittVector p (ZMod p),
        ∃ c : ℕ, w - (c : WittVector p (ZMod p)) ∈ Ideal.span {(p : WittVector p (ZMod p)) ^ n} := by
      intro n
      induction n with
      | zero =>
        intro w
        exact ⟨0, by rw [pow_zero, Ideal.span_singleton_one]; trivial⟩
      | succ n ih =>
        intro w
        let a : ℕ := (w.coeff 0).val
        let diff : WittVector p (ZMod p) := w - (a : WittVector p (ZMod p))
        have hcc0 : diff.coeff 0 = 0 := by
          change WittVector.constantCoeff (p := p) diff = 0
          simp only [diff, map_sub, map_natCast]
          change w.coeff 0 - (a : ZMod p) = 0
          rw [ZMod.natCast_zmod_val, sub_self]
        let u : WittVector p (ZMod p) := WittVector.mk p (fun k => diff.coeff (k + 1))
        have huV : WittVector.verschiebung u = diff := by
          ext k; cases k with
          | zero => rw [WittVector.verschiebung_coeff_zero]; exact hcc0.symm
          | succ k => rw [WittVector.verschiebung_coeff_succ, WittVector.coeff_mk]
        have hperf : Function.Surjective (frobenius (ZMod p) p) :=
          Finite.surjective_of_injective (frobenius_inj (ZMod p) p)
        obtain ⟨w', hw'⟩ := WittVector.frobenius_surjective_of_perfect p hperf u
        have hdiff_p : diff = (p : WittVector p (ZMod p)) * w' := by
          rw [← huV, ← hw', WittVector.verschiebung_frobenius, mul_comm]
        obtain ⟨c', hc'⟩ := ih w'
        rcases Ideal.mem_span_singleton.mp hc' with ⟨q, hq⟩
        refine ⟨a + p * c', Ideal.mem_span_singleton.mpr ⟨q, ?_⟩⟩
        rw [Nat.cast_add, Nat.cast_mul, pow_succ']
        have hw_eq : w = (a : WittVector p (ZMod p)) + (p : WittVector p (ZMod p)) * w' := by
          linear_combination hdiff_p
        have hw'_eq : w' = (c' : WittVector p (ZMod p)) + (p : WittVector p (ZMod p)) ^ n * q := by
          linear_combination hq
        rw [hw_eq, hw'_eq]; ring
    intro q
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {(p : WittVector p (ZMod p)) ^ m}) q
    obtain ⟨c, hc⟩ := hall m w
    refine ⟨(c : ZMod (p ^ m)), ?_⟩
    rw [WittMod.fromZMod_apply]
    have hmod : ((c : ZMod (p ^ m)).val : WittMod p (ZMod p) m) = (c : WittMod p (ZMod p) m) := by
      have hdiv := (Nat.div_add_mod c (p ^ m)).symm
      have hcast := congrArg (Nat.cast : ℕ → WittMod p (ZMod p) m) hdiv
      rw [Nat.cast_add, Nat.cast_mul, WittMod.natCast_p_pow_eq_zero p (ZMod p) m, zero_mul, zero_add] at hcast
      simpa [ZMod.val_natCast] using hcast.symm
    rw [hmod]
    change Ideal.Quotient.mk (Ideal.span {(p : WittVector p (ZMod p)) ^ m}) (c : WittVector p (ZMod p)) =
      Ideal.Quotient.mk (Ideal.span {(p : WittVector p (ZMod p)) ^ m}) w
    rw [Ideal.Quotient.eq]
    simpa [neg_sub] using Submodule.neg_mem _ hc
  have hinj : Function.Injective (WittMod.fromZMod p (ZMod p) m) := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have h0 := congrArg (AcrisMod.ofWittMod (p := p) (zmodToOFlat (p := p)) m) hc
    rw [WittMod.fromZMod_apply, map_natCast, map_zero] at h0
    have hr0 : 0 < p - 1 := by have := hp.out.two_le; omega
    have hsm : (c.val : ℤ_[p]) • AcrisMod.mk (p := p) m (Acris.tPrim (p := p) ^ 0) = 0 := by
      rw [pow_zero, map_one, Algebra.smul_def, map_natCast, mul_one]
      exact h0
    have hdvd : (p : ℤ_[p]) ^ m ∣ (c.val : ℤ_[p]) :=
      (AcrisMod.smul_tPrim_pow_eq_zero_iff (p := p) m hr0 (c.val : ℤ_[p])).mp hsm
    rcases hdvd with ⟨q, hq⟩
    have hmod := congrArg (PadicInt.toZModPow (p := p) m) hq
    rw [map_natCast, map_mul, map_pow, map_natCast, ZMod.natCast_zmod_val,
      ← Nat.cast_pow, ZMod.natCast_self, zero_mul] at hmod
    exact hmod
  exact RingEquiv.ofBijective (WittMod.fromZMod p (ZMod p) m) ⟨hinj, hsurj⟩

/-- `wittModZModEquivZMod` upgraded to a `ZMod (p ^ m)`-algebra isomorphism. -/
def wittModZModAlgEquivZMod (m : ℕ) :
    letI : Fact p.Prime := ⟨hp.out⟩
    letI : Algebra (ZMod (p ^ m)) (WittMod p (ZMod p) m) := WittMod.algebraZMod p (ZMod p) m
    ZMod (p ^ m) ≃ₐ[ZMod (p ^ m)] WittMod p (ZMod p) m :=
  letI : Fact p.Prime := ⟨hp.out⟩
  letI : Algebra (ZMod (p ^ m)) (WittMod p (ZMod p) m) := WittMod.algebraZMod p (ZMod p) m
  { wittModZModEquivZMod (p := p) m with
    commutes' := fun _ => rfl }

/-- For `k = ZMod p` (`f = 1`), `WittMod.frob p (ZMod p) m` is the identity. -/
lemma wittMod_frob_zmod_eq_id (m : ℕ) (w : @WittMod p ⟨hp.out⟩ (ZMod p) _ m) :
    @WittMod.frob p ⟨hp.out⟩ (ZMod p) _ _ m w = w := by
  have : Fact p.Prime := ⟨hp.out⟩
  obtain ⟨c, rfl⟩ := (wittModZModEquivZMod (p := p) m).surjective w
  exact WittMod.frob_fromZMod p (ZMod p) m c

/-- **Canonical `f = 1` Ring Isomorphism `UnramCoeffRing p (ZMod p) m A ≃+* A`**:
for any `ZMod (p ^ m)`-algebra `A` (in particular `A = O' / p^m`), `W_m(𝔽_p) ⊗_{ℤ/p^m} A ≃+* A`,
intertwining `UnramCoeffRing.frob` with `RingHom.id A`. -/
def unramCoeffRingZModEquiv (m : ℕ) (A : Type*) [CommRing A] [Algebra (ZMod (p ^ m)) A] :
    letI : Fact p.Prime := ⟨hp.out⟩
    UnramCoeffRing p (ZMod p) m A ≃+* A :=
  letI : Fact p.Prime := ⟨hp.out⟩
  letI : Algebra (ZMod (p ^ m)) (WittMod p (ZMod p) m) := WittMod.algebraZMod p (ZMod p) m
  ((Algebra.TensorProduct.congr (wittModZModAlgEquivZMod (p := p) m).symm
      (AlgEquiv.refl : A ≃ₐ[ZMod (p ^ m)] A)).trans
    (Algebra.TensorProduct.lid (ZMod (p ^ m)) A)).toRingEquiv

lemma unramCoeffRingZModEquiv_frob (m : ℕ) (A : Type*) [CommRing A] [Algebra (ZMod (p ^ m)) A]
    (r : @UnramCoeffRing p ⟨hp.out⟩ (ZMod p) _ m A _ _) :
    unramCoeffRingZModEquiv (p := p) m A (@UnramCoeffRing.frob p ⟨hp.out⟩ (ZMod p) _ _ m A _ _ r) =
      unramCoeffRingZModEquiv (p := p) m A r := by
  have : Fact p.Prime := ⟨hp.out⟩
  let : Algebra (ZMod (p ^ m)) (WittMod p (ZMod p) m) := WittMod.algebraZMod p (ZMod p) m
  induction r using TensorProduct.inductionOn with
  | tmul w a =>
    rw [UnramCoeffRing.frob_tmul, wittMod_frob_zmod_eq_id (p := p) m w]
  | add r₁ r₂ h₁ h₂ => simp only [map_add, h₁, h₂]

lemma unramCoeffRingZModEquiv_includeRight (m : ℕ) (A : Type*) [CommRing A] [Algebra (ZMod (p ^ m)) A]
    (a : A) :
    unramCoeffRingZModEquiv (p := p) m A (@UnramCoeffRing.includeRight p ⟨hp.out⟩ (ZMod p) _ m A _ _ a) = a := by
  have : Fact p.Prime := ⟨hp.out⟩
  let : Algebra (ZMod (p ^ m)) (WittMod p (ZMod p) m) := WittMod.algebraZMod p (ZMod p) m
  change Algebra.TensorProduct.lid (ZMod (p ^ m)) A
    ((wittModZModAlgEquivZMod (p := p) m).symm 1 ⊗ₜ[ZMod (p ^ m)] a) = a
  rw [map_one]
  exact one_smul (ZMod (p ^ m)) a

/-- Transport any `FLModule A (RingHom.id A) p` (for a `ZMod (p ^ m)`-algebra `A`) to an
`FLModule (UnramCoeffRing p (ZMod p) m A) (UnramCoeffRing.frob p (ZMod p) m A) p`. -/
def FLModule.ofCoeffRingMod (m : ℕ) {A : Type*} [CommRing A] [Algebra (ZMod (p ^ m)) A]
    (M : FLModule A (RingHom.id A) p) :
    FLModule (@UnramCoeffRing p ⟨hp.out⟩ (ZMod p) _ m A _ _)
      (@UnramCoeffRing.frob p ⟨hp.out⟩ (ZMod p) _ _ m A _ _) p :=
  haveI : Fact p.Prime := ⟨hp.out⟩
  FLModule.restrictScalars (σ := RingHom.id A)
    (σ₀ := UnramCoeffRing.frob p (ZMod p) m A)
    (unramCoeffRingZModEquiv (p := p) m A).toRingHom
    (fun r => unramCoeffRingZModEquiv_frob (p := p) m A r)
    Function.surjective_id M

/-- **Projectivity of Graded Pieces over `UnramCoeffRing p (ZMod p) m A`:**
transports `Module.Projective A (M.gr i)` (e.g. from `IsStronglyDivisible.modPow_gr_projective`)
directly across `unramCoeffRingZModEquiv m A`. -/
theorem FLModule.ofCoeffRingMod_gr_projective (m : ℕ) {A : Type*} [CommRing A] [Algebra (ZMod (p ^ m)) A]
    (M : FLModule A (RingHom.id A) p) (i : ℕ)
    (hproj : Module.Projective A (M.gr i)) :
    Module.Projective (@UnramCoeffRing p ⟨hp.out⟩ (ZMod p) _ m A _ _)
      ((FLModule.ofCoeffRingMod (p := p) m M).gr i) := by
  have : Fact p.Prime := ⟨hp.out⟩
  let R := UnramCoeffRing p (ZMod p) m A
  let e : R ≃+* A := unramCoeffRingZModEquiv (p := p) m A
  let M_R := FLModule.ofCoeffRingMod (p := p) m M
  -- Canonical additive equivalence `eGr : M_R.gr i ≃+ M.gr i` intertwining `r • x` with `e r • eGr x`.
  let f_to : M_R.fil i →+ M.gr i :=
    (Submodule.mkQ ((M.fil (i + 1)).comap (M.fil i).subtype)).toAddMonoidHom.comp
      { toFun := fun x : M_R.fil i => (⟨x.1, x.2⟩ : M.fil i)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
  let f_inv : M.fil i →+ M_R.gr i :=
    (Submodule.mkQ ((M_R.fil (i + 1)).comap (M_R.fil i).subtype)).toAddMonoidHom.comp
      { toFun := fun x : M.fil i => (⟨x.1, x.2⟩ : M_R.fil i)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
  let eGr : M_R.gr i ≃+ M.gr i :=
    { toFun := QuotientAddGroup.lift ((M_R.fil (i + 1)).comap (M_R.fil i).subtype).toAddSubgroup f_to
        (fun x hx => (Submodule.Quotient.mk_eq_zero _).mpr hx)
      invFun := QuotientAddGroup.lift ((M.fil (i + 1)).comap (M.fil i).subtype).toAddSubgroup f_inv
        (fun x hx => (Submodule.Quotient.mk_eq_zero _).mpr hx)
      map_add' := fun x y => map_add _ x y
      left_inv := fun q => by
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q; rfl
      right_inv := fun q => by
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q; rfl }
  have heGr_smul : ∀ (r : R) (x : M_R.gr i), eGr (r • x) = e r • eGr x := by
    intro r q
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
    rfl
  let F_A := (M.gr i →₀ A)
  let π_A : F_A →ₗ[A] M.gr i := Finsupp.linearCombination A id
  have hπ_A : Function.Surjective π_A := fun x =>
    ⟨Finsupp.single x 1, by
      rw [show π_A (Finsupp.single x 1) = (1 : A) • id x from Finsupp.linearCombination_single A (1 : A) x]
      exact one_smul A x⟩
  obtain ⟨s_A, hs_A⟩ := Module.projective_lifting_property π_A LinearMap.id hπ_A
  let F_R := (M.gr i →₀ R)
  let π_R : F_R →ₗ[R] M_R.gr i :=
    { toFun := fun f => eGr.symm (π_A (f.mapRange e (map_zero e)))
      map_add' := fun f g => by
        rw [Finsupp.mapRange_add (map_add e), map_add, map_add]
      map_smul' := fun r f => by
        have hmap : (r • f).mapRange e (map_zero e) = e r • f.mapRange e (map_zero e) := by
          ext x
          change e (r * f x) = e r * e (f x)
          exact map_mul e r (f x)
        apply eGr.injective
        rw [eGr.apply_symm_apply, heGr_smul, eGr.apply_symm_apply, hmap, map_smul]; rfl }
  let s_R : M_R.gr i →ₗ[R] F_R :=
    { toFun := fun x => (s_A (eGr x)).mapRange e.symm (map_zero e.symm)
      map_add' := fun x y => by
        rw [map_add, map_add, Finsupp.mapRange_add (map_add e.symm)]
      map_smul' := fun r x => by
        rw [heGr_smul, map_smul]
        ext y
        change e.symm (e r * s_A (eGr x) y) = r * e.symm (s_A (eGr x) y)
        rw [map_mul, e.symm_apply_apply] }
  refine Module.Projective.of_split s_R π_R (LinearMap.ext fun x => ?_)
  apply eGr.injective
  change eGr (eGr.symm (π_A (((s_A (eGr x)).mapRange e.symm (map_zero e.symm)).mapRange e (map_zero e)))) = eGr x
  rw [eGr.apply_symm_apply]
  have hcomp : ((s_A (eGr x)).mapRange e.symm (map_zero e.symm)).mapRange e (map_zero e) = s_A (eGr x) := by
    ext y; simp
  rw [hcomp]
  exact congrArg (fun u : M.gr i →ₗ[A] M.gr i => u (eGr x)) hs_A

end WittModZModEquiv

/-! ============================================================================================
## Section 3: `GeneralUnramTwistedFLRealization` Assembly & Cup-Vanishing
============================================================================================ -/

section UnconditionalCupVanishingAssembly

variable {p : ℕ} [hp : ThePrime p]

attribute [local instance] coeffQuotAlgebraZMod

/-- **FL Realization Data for the Twisted Extension `V_y(χ_tw)` (`0 → Y(χ_tw)/p^m → E_y → O'/p^m(χ_tw) → 0`):**
Contains only the strict short exact sequence `S₁ : 0 → A → E₁ → B → 0` over
`R_m = UnramCoeffRing p k m (O'/p^m)`, the realization `eB : Y/p^m(χ_tw) ≃ T(B)`, and the
cocycle lift `w₁_orig ∈ T(E₁)` — no `ψ`, no `qY`, no `w₁` on the pullback, no local constancy. -/
structure RealizedTwistedExtensionY.{v}
    {Γ : Type} [Group Γ] [OverGp Γ p]
    {O' : CoeffRing p} (Y : GalLattice O' Γ) (m : ℕ) (y : Γ → Y.Carrier)
    (k : Type) [CommRing k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p))
    (hfix : ∀ (g : Γ) (a : k), toGp g • ι a = ι a)
    (χ_tw : Γ →* (O' : Type)ˣ) where
  A : FLModule.{0, v}
        (@UnramCoeffRing p ⟨hp.out⟩ k _ m ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m}) _ _)
        (@UnramCoeffRing.frob p ⟨hp.out⟩ k _ _ m ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m}) _ _) p
  E₁ : FLModule.{0, v}
         (@UnramCoeffRing p ⟨hp.out⟩ k _ m ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m}) _ _)
         (@UnramCoeffRing.frob p ⟨hp.out⟩ k _ _ m ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m}) _ _) p
  B : FLModule.{0, v}
        (@UnramCoeffRing p ⟨hp.out⟩ k _ m ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m}) _ _)
        (@UnramCoeffRing.frob p ⟨hp.out⟩ k _ _ m ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m}) _ _) p
  S₁ : FLModule.StrictShortExact A E₁ B
  hfinA : Module.Finite (@WittMod p ⟨hp.out⟩ k _ m)
    (@FLModule.toWittFL p ⟨hp.out⟩ k _ _ m ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m}) _ _ hperf A).Carrier
  hfinB : Module.Finite (@WittMod p ⟨hp.out⟩ k _ m)
    (@FLModule.toWittFL p ⟨hp.out⟩ k _ _ m ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m}) _ _ hperf B).Carrier
  eB : letI : Module ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m})
         (TcrisHom (@FLModule.toWittFL p ⟨hp.out⟩ k _ _ m ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m}) _ _ hperf B)
           (AcrisModUnramTarget (p := p) ι m toGp hfix)) :=
         @TcrisHom.moduleCoeffWitt p ⟨hp.out⟩ k _ _ m ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m}) _ _ Γ _ hperf B
           (AcrisModUnramTarget (p := p) ι m toGp hfix)
       (Y.Carrier ⧸ (Ideal.span {(p : (O' : Type)) ^ m} • (⊤ : Submodule O' Y.Carrier)))
         ≃ₗ[(O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m}]
       TcrisHom (@FLModule.toWittFL p ⟨hp.out⟩ k _ _ m ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m}) _ _ hperf B)
         (AcrisModUnramTarget (p := p) ι m toGp hfix)
  eB_equivariant :
    letI : Module ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m})
        (TcrisHom (@FLModule.toWittFL p ⟨hp.out⟩ k _ _ m ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m}) _ _ hperf B)
          (AcrisModUnramTarget (p := p) ι m toGp hfix)) :=
      @TcrisHom.moduleCoeffWitt p ⟨hp.out⟩ k _ _ m ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m}) _ _ Γ _ hperf B
        (AcrisModUnramTarget (p := p) ι m toGp hfix)
    ∀ (g : Γ) (b : Y.Carrier),
      TcrisHom.galAction _ (AcrisModUnramTarget (p := p) ι m toGp hfix) g
        (eB (Submodule.mkQ _ b)) =
      Ideal.Quotient.mk (Ideal.span {(p : (O' : Type)) ^ m}) (χ_tw g : (O' : Type)) •
        eB (Submodule.mkQ _ (Y.ρ g b))
  w₁_orig : TcrisHom (@FLModule.toWittFL p ⟨hp.out⟩ k _ _ m ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m}) _ _ hperf E₁)
    (AcrisModUnramTarget (p := p) ι m toGp hfix)
  w₁_orig_coboundary :
    letI : Module ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m})
        (TcrisHom (@FLModule.toWittFL p ⟨hp.out⟩ k _ _ m ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m}) _ _ hperf E₁)
          (AcrisModUnramTarget (p := p) ι m toGp hfix)) :=
      @TcrisHom.moduleCoeffWitt p ⟨hp.out⟩ k _ _ m ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m}) _ _ Γ _ hperf E₁
        (AcrisModUnramTarget (p := p) ι m toGp hfix)
    ∀ g : Γ,
      Ideal.Quotient.mk (Ideal.span {(p : (O' : Type)) ^ m}) (χ_tw⁻¹ g : (O' : Type)) •
          TcrisHom.galAction _ (AcrisModUnramTarget (p := p) ι m toGp hfix) g w₁_orig - w₁_orig =
        TcrisHom.map (AcrisModUnramTarget (p := p) ι m toGp hfix)
          (S₁.π.restrictScalars
            (@UnramCoeffRing.includeLeft p ⟨hp.out⟩ k _ m _ _ _)
            (@UnramCoeffRing.frob_includeLeft p ⟨hp.out⟩ k _ _ m _ _ _)
            (@UnramCoeffRing.frob_surjective p ⟨hp.out⟩ k _ _ m _ _ _ hperf))
          (eB (Submodule.mkQ _ (y g)))

set_option maxHeartbeats 2400000 in
/-- **FL Realization Data for the Twisted Dual Extension `V_x^∨(1)(χ_tw)`
(`0 → O'/p^m(1)(χ_tw) → E_x^∨(1)(χ_tw) → L^∨(1)/p^m(χ_tw) → 0`):**
Contains only the strict short exact sequence `S₂ : 0 → L_fl → E₂ → C → 0`, the realizations
`eL : L^∨(1)/p^m(χ_tw) ≃ T(L_fl)` and `eC : O'/p^m(1)(χ_tw) ≃ T(C)`, and the section
`sE₂_dual : L^∨(1)/p^m →+ T(E₂)` — no `ψ`, no `qY`, no `sE₂`, no `sE₂_y_locallyConstant`. -/
structure RealizedTwistedExtensionXDual.{v}
    {Γ : Type} [Group Γ] [OverGp Γ p]
    {O' : CoeffRing p} (L : GalLattice O' Γ) (m : ℕ) (x : Γ → L.Carrier)
    (k : Type) [CommRing k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p))
    (hfix : ∀ (g : Γ) (a : k), toGp g • ι a = ι a)
    (χ_tw : Γ →* (O' : Type)ˣ) where
  L_fl : FLModule.{0, v}
           (@UnramCoeffRing p ⟨hp.out⟩ k _ m ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m}) _ _)
           (@UnramCoeffRing.frob p ⟨hp.out⟩ k _ _ m ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m}) _ _) p
  E₂ : FLModule.{0, v}
         (@UnramCoeffRing p ⟨hp.out⟩ k _ m ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m}) _ _)
         (@UnramCoeffRing.frob p ⟨hp.out⟩ k _ _ m ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m}) _ _) p
  C : FLModule.{0, v}
        (@UnramCoeffRing p ⟨hp.out⟩ k _ m ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m}) _ _)
        (@UnramCoeffRing.frob p ⟨hp.out⟩ k _ _ m ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m}) _ _) p
  S₂ : FLModule.StrictShortExact L_fl E₂ C
  hprojL : ∀ i : ℕ, i < p - 1 →
    Module.Projective
      (@UnramCoeffRing p ⟨hp.out⟩ k _ m ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m}) _ _)
      (L_fl.gr i)
  hprojC : ∀ i : ℕ, i < p - 1 →
    Module.Projective
      (@UnramCoeffRing p ⟨hp.out⟩ k _ m ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m}) _ _)
      (C.gr i)
  hfinL : Module.Finite (@WittMod p ⟨hp.out⟩ k _ m)
    (@FLModule.toWittFL p ⟨hp.out⟩ k _ _ m ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m}) _ _ hperf L_fl).Carrier
  hfinC : Module.Finite (@WittMod p ⟨hp.out⟩ k _ m)
    (@FLModule.toWittFL p ⟨hp.out⟩ k _ _ m ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m}) _ _ hperf C).Carrier
  hC_dev : FLModule.HasRankOneUnitDevissage
    (@FLModule.toWittFL p ⟨hp.out⟩ k _ _ m ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m}) _ _ hperf C)
  eL : letI : Module ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m})
         (TcrisHom (@FLModule.toWittFL p ⟨hp.out⟩ k _ _ m ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m}) _ _ hperf L_fl)
           (AcrisModUnramTarget (p := p) ι m toGp hfix)) :=
         @TcrisHom.moduleCoeffWitt p ⟨hp.out⟩ k _ _ m ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m}) _ _ Γ _ hperf L_fl
           (AcrisModUnramTarget (p := p) ι m toGp hfix)
       (L.tateDual.Carrier ⧸ (Ideal.span {(p : (O' : Type)) ^ m} • (⊤ : Submodule O' L.tateDual.Carrier)))
         ≃ₗ[(O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m}]
       TcrisHom (@FLModule.toWittFL p ⟨hp.out⟩ k _ _ m ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m}) _ _ hperf L_fl)
         (AcrisModUnramTarget (p := p) ι m toGp hfix)
  eL_equivariant :
    letI : Module ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m})
        (TcrisHom (@FLModule.toWittFL p ⟨hp.out⟩ k _ _ m ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m}) _ _ hperf L_fl)
          (AcrisModUnramTarget (p := p) ι m toGp hfix)) :=
      @TcrisHom.moduleCoeffWitt p ⟨hp.out⟩ k _ _ m ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m}) _ _ Γ _ hperf L_fl
        (AcrisModUnramTarget (p := p) ι m toGp hfix)
    ∀ (g : Γ) (φ : L.tateDual.Carrier),
      TcrisHom.galAction _ (AcrisModUnramTarget (p := p) ι m toGp hfix) g
        (eL (Submodule.mkQ _ φ)) =
      Ideal.Quotient.mk (Ideal.span {(p : (O' : Type)) ^ m}) (χ_tw g : (O' : Type)) •
        eL (Submodule.mkQ _ (L.tateDual.ρ g φ))
  eC : letI : Module ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m})
         (TcrisHom (@FLModule.toWittFL p ⟨hp.out⟩ k _ _ m ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m}) _ _ hperf C)
           (AcrisModUnramTarget (p := p) ι m toGp hfix)) :=
         @TcrisHom.moduleCoeffWitt p ⟨hp.out⟩ k _ _ m ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m}) _ _ Γ _ hperf C
           (AcrisModUnramTarget (p := p) ι m toGp hfix)
       ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m})
         ≃ₗ[(O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m}]
       TcrisHom (@FLModule.toWittFL p ⟨hp.out⟩ k _ _ m ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m}) _ _ hperf C)
         (AcrisModUnramTarget (p := p) ι m toGp hfix)
  eC_equivariant : ∀ (g : Γ) (a : (O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m}),
    TcrisHom.galAction _ (AcrisModUnramTarget (p := p) ι m toGp hfix) g (eC a) =
      eC ((cyclotomicGp (toGp g)).val •
        (Ideal.Quotient.mk (Ideal.span {(p : (O' : Type)) ^ m}) (χ_tw g : (O' : Type)) * a))
  sE₂_dual : (L.tateDual.Carrier ⧸ (Ideal.span {(p : (O' : Type)) ^ m} • (⊤ : Submodule O' L.tateDual.Carrier))) →+
    TcrisHom (@FLModule.toWittFL p ⟨hp.out⟩ k _ _ m ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m}) _ _ hperf E₂)
      (AcrisModUnramTarget (p := p) ι m toGp hfix)
  sE₂_dual_proj : ∀ q,
    TcrisHom.map (AcrisModUnramTarget (p := p) ι m toGp hfix)
      (S₂.ι.restrictScalars
        (@UnramCoeffRing.includeLeft p ⟨hp.out⟩ k _ m _ _ _)
        (@UnramCoeffRing.frob_includeLeft p ⟨hp.out⟩ k _ _ m _ _ _)
        (@UnramCoeffRing.frob_surjective p ⟨hp.out⟩ k _ _ m _ _ _ hperf))
      (sE₂_dual q) = eL q
  sE₂_dual_cocycle :
    letI : Module ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m})
        (TcrisHom (@FLModule.toWittFL p ⟨hp.out⟩ k _ _ m ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m}) _ _ hperf E₂)
          (AcrisModUnramTarget (p := p) ι m toGp hfix)) :=
      @TcrisHom.moduleCoeffWitt p ⟨hp.out⟩ k _ _ m ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m}) _ _ Γ _ hperf E₂
        (AcrisModUnramTarget (p := p) ι m toGp hfix)
    ∀ (g : Γ) (φ : L.tateDual.Carrier),
      Ideal.Quotient.mk (Ideal.span {(p : (O' : Type)) ^ m}) (χ_tw⁻¹ g : (O' : Type)) •
          TcrisHom.galAction _ (AcrisModUnramTarget (p := p) ι m toGp hfix) g
            (sE₂_dual (Submodule.mkQ _ φ)) -
        sE₂_dual (Submodule.mkQ _ (L.tateDual.ρ g φ)) =
      TcrisHom.map (AcrisModUnramTarget (p := p) ι m toGp hfix)
        (S₂.π.restrictScalars
          (@UnramCoeffRing.includeLeft p ⟨hp.out⟩ k _ m _ _ _)
          (@UnramCoeffRing.frob_includeLeft p ⟨hp.out⟩ k _ _ m _ _ _)
          (@UnramCoeffRing.frob_surjective p ⟨hp.out⟩ k _ _ m _ _ _ hperf))
        (eC (Ideal.Quotient.mk (Ideal.span {(p : (O' : Type)) ^ m}) ((L.tateDual.ρ g φ) (x g))))

/-- Curried pairing map `Y.Carrier →ₗ[O'] L.tateDual.Carrier` sending `b ↦ (l ↦ P_pair.integralForm (b ⊗ₜ l))`. -/
def pairingToTateDual {Γ : Type} [Group Γ] [OverGp Γ p]
    {O' : CoeffRing p} {Y L : GalLattice O' Γ} (P_pair : Pairing Y L) :
    Y.Carrier →ₗ[O'] L.tateDual.Carrier where
  toFun b :=
    { toFun := fun l => P_pair.integralForm (b ⊗ₜ[O'] l)
      map_add' := fun l₁ l₂ => by rw [TensorProduct.tmul_add, map_add]
      map_smul' := fun r l => by rw [TensorProduct.tmul_smul, map_smul]; rfl }
  map_add' b₁ b₂ := LinearMap.ext fun l => by
    change P_pair.integralForm ((b₁ + b₂) ⊗ₜ[O'] l) = _
    rw [TensorProduct.add_tmul, map_add]; rfl
  map_smul' r b := LinearMap.ext fun l =>
    (congrArg P_pair.integralForm (TensorProduct.smul_tmul' r b l)).trans
      (map_smul P_pair.integralForm r (b ⊗ₜ[O'] l))

/-- Modulo `p ^ P_pair.exponent`, `pairingToTateDual P_pair` is `Γ`-equivariant. -/
lemma pairingToTateDual_equivariant_modPow
    {Γ : Type} [Group Γ] [OverGp Γ p]
    {O' : CoeffRing p} {Y L : GalLattice O' Γ} (P_pair : Pairing Y L)
    (g : Γ) (b : Y.Carrier) :
    Submodule.mkQ (Ideal.span {(p : (O' : Type)) ^ P_pair.exponent} •
        (⊤ : Submodule O' L.tateDual.Carrier))
      (L.tateDual.ρ g (pairingToTateDual (p := p) P_pair b)) =
    Submodule.mkQ (Ideal.span {(p : (O' : Type)) ^ P_pair.exponent} •
        (⊤ : Submodule O' L.tateDual.Carrier))
      (pairingToTateDual (p := p) P_pair (Y.ρ g b)) := by
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  -- By `P_pair.pow_smul_cocycle g`, `(Y.tensor L).tateDual.ρ g P.integralForm - P.integralForm = p^m • cocycle g`.
  let c : (Y.tensor L).tateDual.Carrier := P_pair.cocycle.1 g
  let φ_diff : L.tateDual.Carrier :=
    { toFun := fun l => c (Y.ρ g b ⊗ₜ[O'] l)
      map_add' := fun l₁ l₂ => by rw [TensorProduct.tmul_add, map_add]
      map_smul' := fun r l => by rw [TensorProduct.tmul_smul, map_smul]; rfl }
  have hdiff : L.tateDual.ρ g (pairingToTateDual (p := p) P_pair b) -
      pairingToTateDual (p := p) P_pair (Y.ρ g b) =
      ((p : (O' : Type)) ^ P_pair.exponent) • φ_diff := by
    apply LinearMap.ext; intro l
    have hcoc := congrArg (fun f : (Y.tensor L).tateDual.Carrier => f (Y.ρ g b ⊗ₜ[O'] l))
      (P_pair.pow_smul_cocycle g)
    have hinv : Y.ρ g⁻¹ (Y.ρ g b) = b := by
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
    change (cyclotomicGp (toGp g)).val • P_pair.integralForm (b ⊗ₜ[O'] L.ρ g⁻¹ l) -
        P_pair.integralForm (Y.ρ g b ⊗ₜ[O'] l) =
      ((p : (O' : Type)) ^ P_pair.exponent) * c (Y.ρ g b ⊗ₜ[O'] l)
    have hL : ((Y.tensor L).tateDual.ρ g P_pair.integralForm) (Y.ρ g b ⊗ₜ[O'] l) =
        (cyclotomicGp (toGp g)).val • P_pair.integralForm (b ⊗ₜ[O'] L.ρ g⁻¹ l) := by
      change (actionRep O' O' χ g) (P_pair.integralForm ((Y.tensor L).ρ g⁻¹ (Y.ρ g b ⊗ₜ[O'] l))) = _
      change (cyclotomicGp (toGp g)).val • P_pair.integralForm (Y.ρ g⁻¹ (Y.ρ g b) ⊗ₜ[O'] L.ρ g⁻¹ l) = _
      rw [hinv]
    rw [← hL]
    simpa [c, Algebra.smul_def, map_pow, map_natCast] using hcoc.symm
  rw [hdiff]
  exact Submodule.smul_mem_smul (Ideal.subset_span rfl) trivial

/-- Induced `O'/p^m`-linear map `Y/p^m →ₗ[O'/p^m] L^∨(1)/p^m` from `pairingToTateDual P_pair`. -/
def pairingToTateDualMod {Γ : Type} [Group Γ] [OverGp Γ p]
    {O' : CoeffRing p} {Y L : GalLattice O' Γ} (P_pair : Pairing Y L) :
    (Y.Carrier ⧸ (Ideal.span {(p : (O' : Type)) ^ P_pair.exponent} • (⊤ : Submodule O' Y.Carrier)))
      →ₗ[(O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ P_pair.exponent}]
    (L.tateDual.Carrier ⧸ (Ideal.span {(p : (O' : Type)) ^ P_pair.exponent} •
      (⊤ : Submodule O' L.tateDual.Carrier))) :=
  let m := P_pair.exponent
  let I : Ideal (O' : Type) := Ideal.span {(p : (O' : Type)) ^ m}
  let qY := Submodule.mkQ (I • (⊤ : Submodule O' Y.Carrier))
  let qL := Submodule.mkQ (I • (⊤ : Submodule O' L.tateDual.Carrier))
  let rawO : (Y.Carrier ⧸ (I • (⊤ : Submodule O' Y.Carrier))) →ₗ[O']
      (L.tateDual.Carrier ⧸ (I • (⊤ : Submodule O' L.tateDual.Carrier))) :=
    Submodule.liftQ (I • (⊤ : Submodule O' Y.Carrier))
      (qL.comp (pairingToTateDual (p := p) P_pair))
      (by
        rw [Submodule.smul_le]
        intro r hr b _
        rw [LinearMap.mem_ker, LinearMap.comp_apply, map_smul, map_smul]
        exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.smul_mem_smul hr trivial))
  { toFun := rawO
    map_add' := rawO.map_add'
    map_smul' := fun c q => by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
      exact rawO.map_smul' r q }

private lemma pairingToTateDualMod_mk {Γ : Type} [Group Γ] [OverGp Γ p]
    {O' : CoeffRing p} {Y L : GalLattice O' Γ} (P_pair : Pairing Y L) (b : Y.Carrier) :
    pairingToTateDualMod (p := p) P_pair (Submodule.mkQ _ b) =
      Submodule.mkQ _ (pairingToTateDual (p := p) P_pair b) := rfl

private lemma isLocallyConstant_twistChar_of_eC.{v}
    {Γ : Type} [Group Γ] [OverGp Γ p] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (hcont_toGp : Continuous (toGp : Γ → Gp p))
    {O' : CoeffRing p} (m : ℕ)
    {k : Type} [CommRing k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p))
    (hfix : ∀ (g : Γ) (a : k), toGp g • ι a = ι a)
    (χ_tw : Γ →* (O' : Type)ˣ)
    (C : FLModule.{0, v}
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

/-- Helper lemma: local constancy of `g ↦ y g mod p^m` from `RY : RealizedTwistedExtensionY`
and local constancy of `χ_tw⁻¹ mod p^m`. Separated out with explicit `m : ℕ` to avoid `isDefEq` unfolding. -/
private lemma isLocallyConstant_mkQ_cocycle_of_realizedY.{v}
    {Γ : Type} [Group Γ] [OverGp Γ p] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (hcont_toGp : Continuous (toGp : Γ → Gp p))
    {O' : CoeffRing p} {Y : GalLattice O' Γ}
    (m : ℕ) {y : Γ → Y.Carrier}
    {k : Type} [CommRing k] [CharP k p]
    (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p))
    (hfix : ∀ (g : Γ) (a : k), toGp g • ι a = ι a)
    (χ_tw : Γ →* (O' : Type)ˣ)
    (RY : RealizedTwistedExtensionY.{v} (p := p) Y m y k hperf ι hfix χ_tw)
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
  have hπ_inj := TcrisHom.map_π_injective P_unram (RY.S₁.restrictScalars fInc hfInc hσSurj)
  have h1 := RY.w₁_orig_coboundary g'
  have h2 := RY.w₁_orig_coboundary g
  have heq : TcrisHom.map P_unram (RY.S₁.π.restrictScalars fInc hfInc hσSurj) (RY.eB (Submodule.mkQ _ (y g'))) =
      TcrisHom.map P_unram (RY.S₁.π.restrictScalars fInc hfInc hσSurj) (RY.eB (Submodule.mkQ _ (y g))) :=
    h1.symm.trans (hg'.trans h2)
  exact RY.eB.injective (hπ_inj heq)

set_option maxHeartbeats 2400000 in
/-- **Explicit Assembly of `GeneralUnramTwistedFLRealization`:**
Given only the FL realizations `RY` of `V_y(χ_tw)` and `RX` of `V_x^∨(1)(χ_tw)` plus Witt-level
full faithfulness on `(RX.L_fl.toWittFL, RY.B.toWittFL)`, explicitly constructs every field of
`GeneralUnramTwistedFLRealization`:
- `ψ : FLModule.Hom RX.L_fl RY.B` (with `O'/p^m`-linearity) via
  `TcrisHom.full_faithful_unramCoeff_of_wittFullFaithful`,
- `qY`, `sE₂`, `w₁` functorially from `RY.w₁_orig`, `RX.sE₂_dual`, and `pairingToTateDualMod`,
- `sE₂_y_locallyConstant` via `TcrisHom.isLocallyConstant_acrisModUnram`. -/
def assembleGeneralUnramTwistedFLRealization.{v}
    {Γ : Type} [Group Γ] [OverGp Γ p] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (hcont_toGp : Continuous (toGp : Γ → Gp p))
    {O' : CoeffRing p} {Y L : GalLattice O' Γ}
    (P_pair : Pairing Y L) {y : Γ → Y.Carrier} {x : Γ → L.Carrier}
    {k : Type} [CommRing k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p))
    (hfix : ∀ (g : Γ) (a : k), toGp g • ι a = ι a)
    (χ_tw : Γ →* (O' : Type)ˣ)
    (RY : RealizedTwistedExtensionY.{v} (p := p) Y P_pair.exponent y k hperf ι hfix χ_tw)
    (RX : RealizedTwistedExtensionXDual.{v} (p := p) L P_pair.exponent x k hperf ι hfix χ_tw)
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
    GeneralUnramTwistedFLRealization.{v} (p := p) P_pair y x k hperf ι hfix χ_tw := by
  haveI : Fact p.Prime := ⟨hp.out⟩
  let m := P_pair.exponent
  let O'_m := (O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m}
  let mkO : (O' : Type) →+* O'_m := Ideal.Quotient.mk (Ideal.span {(p : (O' : Type)) ^ m})
  let P_unram := AcrisModUnramTarget (p := p) ι m toGp hfix
  let fInc := UnramCoeffRing.includeLeft p k m O'_m
  let hfInc := UnramCoeffRing.frob_includeLeft p k m O'_m
  let hσSurj := UnramCoeffRing.frob_surjective p k m O'_m hperf
  letI modB : Module O'_m (TcrisHom (RY.B.toWittFL p k m O'_m hperf) P_unram) :=
    TcrisHom.moduleCoeffWitt p k m O'_m hperf RY.B P_unram
  letI modL : Module O'_m (TcrisHom (RX.L_fl.toWittFL p k m O'_m hperf) P_unram) :=
    TcrisHom.moduleCoeffWitt p k m O'_m hperf RX.L_fl P_unram
  letI modE₁ : Module O'_m (TcrisHom (RY.E₁.toWittFL p k m O'_m hperf) P_unram) :=
    TcrisHom.moduleCoeffWitt p k m O'_m hperf RY.E₁ P_unram
  letI modE₂ : Module O'_m (TcrisHom (RX.E₂.toWittFL p k m O'_m hperf) P_unram) :=
    TcrisHom.moduleCoeffWitt p k m O'_m hperf RX.E₂ P_unram
  -- Step 1: Build the `Γ`-equivariant `O'_m`-linear map `α : T(B) → T(L_fl)` from `pairingToTateDualMod P_pair`.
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
    rw [RY.eB.symm_apply_apply, RY.eB.symm_apply_apply, pairingToTateDualMod_mk, pairingToTateDualMod_mk,
      RX.eL_equivariant g (pairingToTateDual P_pair b), pairingToTateDual_equivariant_modPow P_pair g b]
  have hα_O : ∀ (a : O'_m) (t : TcrisHom (RY.B.toWittFL p k m O'_m hperf) P_unram),
      αLin (TcrisHom.map P_unram (FLModule.Hom.smulCoeffWitt p k m O'_m hperf RY.B a) t) =
        TcrisHom.map P_unram (FLModule.Hom.smulCoeffWitt p k m O'_m hperf RX.L_fl a) (αLin t) :=
    fun a t => αLin.map_smul a t
  -- Step 2: Lift `αLin` to the unique `R_m`-linear FL morphism `ψ : FLModule.Hom RX.L_fl RY.B`.
  have hLift := TcrisHom.full_faithful_unramCoeff_of_wittFullFaithful p k m O'_m hperf P_unram
    hfaith hfull αLin.toAddMonoidHom hα_gal hα_O
  let ψ : FLModule.Hom RX.L_fl RY.B := hLift.choose
  letI modPB : Module O'_m (TcrisHom ((FLModule.pullback RY.S₁ ψ).toWittFL p k m O'_m hperf) P_unram) :=
    TcrisHom.moduleCoeffWitt p k m O'_m hperf (FLModule.pullback RY.S₁ ψ) P_unram
  have hψ_map : TcrisHom.map P_unram (ψ.restrictScalars fInc hfInc hσSurj) = αLin.toAddMonoidHom :=
    hLift.choose_spec.1
  -- Step 3: Define `qY`, `sE₂`, `w₁` functorially.
  let qY : Y.Carrier →+ TcrisHom (RX.L_fl.toWittFL p k m O'_m hperf) P_unram :=
    (RX.eL.toLinearMap.comp (pairingToTateDualMod (p := p) P_pair)).toAddMonoidHom.comp
      (Submodule.mkQ _).toAddMonoidHom
  let sE₂ : Y.Carrier →+ TcrisHom (RX.E₂.toWittFL p k m O'_m hperf) P_unram :=
    RX.sE₂_dual.comp ((pairingToTateDualMod (p := p) P_pair).toAddMonoidHom.comp
      (Submodule.mkQ _).toAddMonoidHom)
  let w₁ : TcrisHom ((FLModule.pullback RY.S₁ ψ).toWittFL p k m O'_m hperf) P_unram :=
    TcrisHom.map P_unram ((FLModule.pullbackFst RY.S₁ ψ).restrictScalars fInc hfInc hσSurj) RY.w₁_orig
  -- Step 4: Local constancy of `g ↦ sE₂ (y g)` via `isLocallyConstant_mkQ_cocycle_of_realizedY`.
  have hsE₂_loc : IsLocallyConstant (fun g : Γ => sE₂ (y g)) := by
    have hchiInv_loc : IsLocallyConstant (fun g : Γ => mkO (χ_tw⁻¹ g : (O' : Type))) :=
      isLocallyConstant_twistChar_of_eC hcont_toGp m hperf ι hfix χ_tw RX.C RX.hfinC RX.eC RX.eC_equivariant
    have hmkQ_y_loc := isLocallyConstant_mkQ_cocycle_of_realizedY hcont_toGp m hperf ι hfix χ_tw RY hchiInv_loc
    exact hmkQ_y_loc.comp (fun q => RX.sE₂_dual (pairingToTateDualMod P_pair q))
  -- Step 5: Assemble `GeneralUnramTwistedFLRealization`.
  exact
    { A := RY.A
      E₁ := RY.E₁
      B := RY.B
      Y_fl := RX.L_fl
      E₂ := RX.E₂
      C := RX.C
      S₁ := RY.S₁
      ψ := ψ
      S₂ := RX.S₂
      hprojY := RX.hprojL
      hprojC := RX.hprojC
      hfinA := RY.hfinA
      hfinY := RX.hfinL
      hfinC := RX.hfinC
      hC_dev := RX.hC_dev
      eC := RX.eC
      eC_equivariant := RX.eC_equivariant
      qY := qY
      sE₂ := sE₂
      sE₂_proj := fun b => RX.sE₂_dual_proj (pairingToTateDualMod P_pair (Submodule.mkQ _ b))
      sE₂_cocycle := fun g b => by
        have hc := RX.sE₂_dual_cocycle g (pairingToTateDual P_pair b)
        have hEq_mod := pairingToTateDual_equivariant_modPow P_pair g b
        -- Evaluate `P_pair.pow_smul_cocycle g` at `Y.ρ g b ⊗ₜ x g` to match the RHS mod `p^m`.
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
        change mkO (χ_tw⁻¹ g : (O' : Type)) •
            TcrisHom.galAction _ P_unram g (RX.sE₂_dual (Submodule.mkQ _ (pairingToTateDual P_pair b))) -
          RX.sE₂_dual (Submodule.mkQ _ (pairingToTateDual P_pair (Y.ρ g b))) =
            TcrisHom.map P_unram (RX.S₂.π.restrictScalars fInc hfInc hσSurj)
              (RX.eC (mkO (P_pair.integralForm (Y.ρ g b ⊗ₜ[O'] x g))))
        have hstep1 : mkO (χ_tw⁻¹ g : (O' : Type)) •
              TcrisHom.galAction _ P_unram g (RX.sE₂_dual (Submodule.mkQ _ (pairingToTateDual P_pair b))) -
            RX.sE₂_dual (Submodule.mkQ _ (pairingToTateDual P_pair (Y.ρ g b))) =
            mkO (χ_tw⁻¹ g : (O' : Type)) •
              TcrisHom.galAction _ P_unram g (RX.sE₂_dual (Submodule.mkQ _ (pairingToTateDual P_pair b))) -
            RX.sE₂_dual (Submodule.mkQ _ (L.tateDual.ρ g (pairingToTateDual P_pair b))) :=
          congrArg (_ - ·) (congrArg RX.sE₂_dual hEq_mod.symm)
        exact hstep1.trans (hc.trans (congrArg (TcrisHom.map P_unram (RX.S₂.π.restrictScalars fInc hfInc hσSurj))
          (congrArg RX.eC hRHS_eq)))
      w₁ := w₁
      w₁_coboundary := fun g => by
        have h1 : mkO (χ_tw⁻¹ g : (O' : Type)) • TcrisHom.galAction _ P_unram g w₁ - w₁ =
            TcrisHom.map P_unram ((FLModule.pullbackFst RY.S₁ ψ).restrictScalars fInc hfInc hσSurj)
              (mkO (χ_tw⁻¹ g : (O' : Type)) • TcrisHom.galAction _ P_unram g RY.w₁_orig - RY.w₁_orig) := by
          ext v; rfl
        have hcomm : FLModule.Hom.comp RY.S₁.π (FLModule.pullbackFst RY.S₁ ψ) =
            FLModule.Hom.comp ψ (FLModule.pullback_strictShortExact RY.S₁ ψ).π :=
          FLModule.pullback_comm RY.S₁ ψ
        have h2 : TcrisHom.map P_unram ((FLModule.pullbackFst RY.S₁ ψ).restrictScalars fInc hfInc hσSurj)
              (TcrisHom.map P_unram (RY.S₁.π.restrictScalars fInc hfInc hσSurj) (RY.eB (Submodule.mkQ _ (y g)))) =
            TcrisHom.map P_unram ((FLModule.pullback_strictShortExact RY.S₁ ψ).π.restrictScalars fInc hfInc hσSurj)
              (TcrisHom.map P_unram (ψ.restrictScalars fInc hfInc hσSurj) (RY.eB (Submodule.mkQ _ (y g)))) := by
          ext v
          exact congrArg (RY.eB (Submodule.mkQ _ (y g))).toLinearMap
            (congrArg (fun u : FLModule.Hom (FLModule.pullback RY.S₁ ψ) RY.B => u.toLinearMap v) hcomm)
        have h3 : TcrisHom.map P_unram (ψ.restrictScalars fInc hfInc hσSurj) (RY.eB (Submodule.mkQ _ (y g))) =
            qY (y g) := by
          have hψ_app := congrArg (fun F : _ →+ _ => F (RY.eB (Submodule.mkQ _ (y g)))) hψ_map
          exact hψ_app.trans (congrArg (fun q => RX.eL (pairingToTateDualMod P_pair q))
            (RY.eB.symm_apply_apply (Submodule.mkQ _ (y g))))
        exact h1.trans ((congrArg (TcrisHom.map P_unram ((FLModule.pullbackFst RY.S₁ ψ).restrictScalars fInc hfInc hσSurj))
          (RY.w₁_orig_coboundary g)).trans (h2.trans
            (congrArg (TcrisHom.map P_unram ((FLModule.pullback_strictShortExact RY.S₁ ψ).π.restrictScalars fInc hfInc hσSurj)) h3)))
      sE₂_y_locallyConstant := hsE₂_loc }

/-- **Cup-Coboundary Theorem from Realized Extensions:**
Proves `P_pair.IsCupCoboundary y x` directly from FL realizations of `V_y(χ_tw)` and
`V_x^∨(1)(χ_tw)` + Witt-level full faithfulness on `(RX.L_fl.toWittFL, RY.B.toWittFL)`;
`ψ, qY, sE₂, w₁, sE₂_y_locallyConstant` are constructed, not assumed. -/
theorem isCupCoboundary_unconditional_of_flRealizedExtensions.{v}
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
    (RY : RealizedTwistedExtensionY.{v} (p := p) Y P_pair.exponent y k hperf ι hfix χ_tw)
    (RX : RealizedTwistedExtensionXDual.{v} (p := p) L P_pair.exponent x k hperf ι hfix χ_tw)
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
    P_pair.IsCupCoboundary y x :=
  isCupCoboundary_of_generalUnramTwistedFLRealization hcont_toGp P_pair
    hy_cocycle hx_cocycle hdiag_cont hperf ι hfix χ_tw
    (assembleGeneralUnramTwistedFLRealization hcont_toGp P_pair hperf ι hfix χ_tw RY RX hfaith hfull)

/-- Helper transporting `full_faithful_unram_of_rankOneUnitDevissage_unconditional` across `hm1 : m = 1`. -/
private theorem full_faithful_unram_of_eq_one
    {Γ : Type} [Group Γ] [OverGp Γ p]
    (hp5 : 5 ≤ p)
    {k : Type} [Field k] [CharP k p] [Fintype k]
    (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p))
    (hfix : ∀ (g : Γ) (a : k), toGp g • ι a = ι a)
    (hψ_K0 : ∀ g : Gp p, (∀ a : k, g • ι a = ι a) → g ∈ Set.range (toGp : Γ → Gp p))
    {m : ℕ} (hm1 : m = 1)
    {M N : FLModule.{0, 0} (@WittMod p ⟨hp.out⟩ k _ m) (@WittMod.frob p ⟨hp.out⟩ k _ _ m) p}
    (hM_dev : FLModule.HasRankOneUnitDevissageWitt (p := p) hperf (hm1 ▸ M))
    (hN_dev : FLModule.HasRankOneUnitDevissageWitt (p := p) hperf (hm1 ▸ N))
    (hM_fl : IsFiniteLength (@WittMod p ⟨hp.out⟩ k _ 1) (hm1 ▸ M).Carrier)
    (hN_fl : IsFiniteLength (@WittMod p ⟨hp.out⟩ k _ 1) (hm1 ▸ N).Carrier) :
    Function.Injective (TcrisHom.map (AcrisModUnramTarget (p := p) ι m toGp hfix) (M := M) (N := N)) ∧
    (∀ α : TcrisHom N (AcrisModUnramTarget (p := p) ι m toGp hfix) →+
        TcrisHom M (AcrisModUnramTarget (p := p) ι m toGp hfix),
      (∀ (g : Γ) (t), α (TcrisHom.galAction _ _ g t) = TcrisHom.galAction _ _ g (α t)) →
      ∃ u : FLModule.Hom M N, TcrisHom.map (AcrisModUnramTarget (p := p) ι m toGp hfix) u = α) := by
  subst hm1
  have hFE := TcrisHom.full_faithful_unram_of_rankOneUnitDevissage_unconditional (p := p)
    hp5 hperf ι (toGp : Γ →* Gp p) hfix hψ_K0 hM_dev hN_dev hM_fl hN_fl
  exact ⟨hFE.1, hFE.2.1⟩

/-- **`m = 1` Unramified Cup-Coboundary Theorem over any Finite Field `k = 𝔽_{p^f}` (`5 ≤ p`):**
The hypotheses `hfaith` and `hfull` are supplied by
`O1UnconditionalExt1.TcrisHom.full_faithful_unram_of_rankOneUnitDevissage_unconditional`. -/
theorem isCupCoboundary_unconditional_of_rankOneUnitDevissage_unram
    (hp5 : 5 ≤ p)
    {Γ : Type} [Group Γ] [OverGp Γ p] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (hcont_toGp : Continuous (toGp : Γ → Gp p))
    {O' : CoeffRing p} {Y L : GalLattice O' Γ}
    (P_pair : Pairing Y L) (hm1 : P_pair.exponent = 1)
    {y : Γ → Y.Carrier} {x : Γ → L.Carrier}
    (hy_cocycle : ∀ g h : Γ, y (g * h) = y g + Y.ρ g (y h))
    (hx_cocycle : ∀ g h : Γ, x (g * h) = x g + L.ρ g (x h))
    (hdiag_cont : Continuous (fun g : Γ => zmodPowToUnits P_pair.exponent (P_pair.modPairing (y g) (x g))))
    {k : Type} [Field k] [CharP k p] [Fintype k] (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p))
    (hfix : ∀ (g : Γ) (a : k), toGp g • ι a = ι a)
    (hψ_K0 : ∀ g : Gp p, (∀ a : k, g • ι a = ι a) → g ∈ Set.range (toGp : Γ → Gp p))
    (χ_tw : Γ →* (O' : Type)ˣ)
    (RY : RealizedTwistedExtensionY.{0} (p := p) Y P_pair.exponent y k hperf ι hfix χ_tw)
    (RX : RealizedTwistedExtensionXDual.{0} (p := p) L P_pair.exponent x k hperf ι hfix χ_tw)
    (hL_dev : FLModule.HasRankOneUnitDevissageWitt (p := p) hperf
      (hm1 ▸ @FLModule.toWittFL p ⟨hp.out⟩ k _ _ P_pair.exponent
        ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ P_pair.exponent}) _ _ hperf RX.L_fl))
    (hB_dev : FLModule.HasRankOneUnitDevissageWitt (p := p) hperf
      (hm1 ▸ @FLModule.toWittFL p ⟨hp.out⟩ k _ _ P_pair.exponent
        ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ P_pair.exponent}) _ _ hperf RY.B))
    (hL_fl : IsFiniteLength (@WittMod p ⟨hp.out⟩ k _ 1)
      (hm1 ▸ @FLModule.toWittFL p ⟨hp.out⟩ k _ _ P_pair.exponent
        ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ P_pair.exponent}) _ _ hperf RX.L_fl).Carrier)
    (hB_fl : IsFiniteLength (@WittMod p ⟨hp.out⟩ k _ 1)
      (hm1 ▸ @FLModule.toWittFL p ⟨hp.out⟩ k _ _ P_pair.exponent
        ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ P_pair.exponent}) _ _ hperf RY.B).Carrier) :
    P_pair.IsCupCoboundary y x := by
  have : Fact p.Prime := ⟨hp.out⟩
  have hFF := full_faithful_unram_of_eq_one (p := p) hp5 hperf ι hfix hψ_K0 hm1 hL_dev hB_dev hL_fl hB_fl
  exact isCupCoboundary_unconditional_of_flRealizedExtensions hcont_toGp P_pair
    hy_cocycle hx_cocycle hdiag_cont hperf ι hfix χ_tw RY RX hFF.1 hFF.2

set_option maxHeartbeats 1600000 in
/-- **`f = 1` (`k = ZMod p`, Arbitrary `m = P_pair.exponent`, Arbitrary `O' : CoeffRing p`)
Cup-Coboundary Theorem:**
The hypotheses `hfaith` and `hfull` are supplied by `TcrisHom.full_faithful_of_torsionDevissage`
(for arbitrary exponent `m ≥ 1` and arbitrary `O' : CoeffRing p`, lifting `O'/p^m`-linearity). -/
theorem isCupCoboundary_unconditional_of_torsionDevissage_f1
    {Γ : Type} [Group Γ] [OverGp Γ p] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (hcont_toGp : Continuous (toGp : Γ → Gp p))
    (hsurj_toGp : Function.Surjective (toGp : Γ → Gp p))
    {O' : CoeffRing p} {Y L : GalLattice O' Γ}
    (P_pair : Pairing Y L) {y : Γ → Y.Carrier} {x : Γ → L.Carrier}
    (hy_cocycle : ∀ g h : Γ, y (g * h) = y g + Y.ρ g (y h))
    (hx_cocycle : ∀ g h : Γ, x (g * h) = x g + L.ρ g (x h))
    (hdiag_cont : Continuous (fun g : Γ => zmodPowToUnits P_pair.exponent (P_pair.modPairing (y g) (x g))))
    (χ_tw : Γ →* (O' : Type)ˣ)
    (RY : RealizedTwistedExtensionY.{0} (p := p) Y P_pair.exponent y (ZMod p)
      (Finite.surjective_of_injective (frobenius_inj (ZMod p) p))
      (zmodToOFlat (p := p)) (fun g a => zmodToOFlat_galFix (toGp g) a) χ_tw)
    (RX : RealizedTwistedExtensionXDual.{0} (p := p) L P_pair.exponent x (ZMod p)
      (Finite.surjective_of_injective (frobenius_inj (ZMod p) p))
      (zmodToOFlat (p := p)) (fun g a => zmodToOFlat_galFix (toGp g) a) χ_tw)
    (hL_dev : FLModule.HasTorsionRankOneDevissage (p := p) P_pair.exponent
      (RX.L_fl.toZpOfUnramCoeff (p := p) P_pair.exponent
        (Finite.surjective_of_injective (frobenius_inj (ZMod p) p))))
    (hB_dev : FLModule.HasTorsionRankOneDevissage (p := p) P_pair.exponent
      (RY.B.toZpOfUnramCoeff (p := p) P_pair.exponent
        (Finite.surjective_of_injective (frobenius_inj (ZMod p) p)))) :
    P_pair.IsCupCoboundary y x := by
  have : Fact p.Prime := ⟨hp.out⟩
  let m := P_pair.exponent
  let O'_m := (O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m}
  let hperf : Function.Surjective (frobenius (ZMod p) p) :=
    Finite.surjective_of_injective (frobenius_inj (ZMod p) p)
  let ι := zmodToOFlat (p := p)
  let hfix : ∀ (g : Γ) (a : ZMod p), toGp g • ι a = ι a := fun g a => zmodToOFlat_galFix (toGp g) a
  let P_unram := AcrisModUnramTarget (p := p) ι m toGp hfix
  let P_zp := AcrisModPeriodTarget (p := p) m
  -- Equivalence between `TcrisHom (M.toWittFL ...) P_unram` and `TcrisHom (M.toZpOfUnramCoeff ...) P_zp`.
  have hofWitt_fromZp : ∀ c : ℤ_[p],
      AcrisMod.ofWittMod (p := p) ι m (WittMod.fromZp (p := p) (ZMod p) m c) =
        AcrisMod.mk (p := p) m (algebraMap ℤ_[p] (Acris (p := p)) c) := by
    intro c
    change AcrisMod.ofWittMod (p := p) ι m (WittMod.fromZMod p (ZMod p) m (PadicInt.toZModPow m c)) = _
    rw [WittMod.fromZMod_apply, map_natCast]
    have hker : c - ((PadicInt.toZModPow (p := p) m c).val : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p]) ^ m} := by
      rw [← PadicInt.ker_toZModPow (p := p) m, RingHom.mem_ker, map_sub, map_natCast,
        ZMod.natCast_zmod_val, sub_self]
    rcases Ideal.mem_span_singleton.mp hker with ⟨q, hq⟩
    have hc : c = ((PadicInt.toZModPow (p := p) m c).val : ℤ_[p]) + (p : ℤ_[p]) ^ m * q := by
      linear_combination hq
    conv_rhs => rw [hc, map_add, map_mul, map_pow, map_natCast, map_natCast]
    rw [map_add, map_mul]
    have hp0 : AcrisMod.mk (p := p) m ((p : Acris (p := p)) ^ m) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [hp0, zero_mul, add_zero]
    exact (map_natCast (AcrisMod.mk (p := p) m).toRingHom _).symm
  let eT (M : FLModule.{0, 0} (UnramCoeffRing p (ZMod p) m O'_m) (UnramCoeffRing.frob p (ZMod p) m O'_m) p) :
      TcrisHom (M.toWittFL p (ZMod p) m O'_m hperf) P_unram ≃+
      TcrisHom (M.toZpOfUnramCoeff (p := p) m hperf) P_zp :=
    { toFun := fun f =>
        { toLinearMap :=
            { toFun := fun x => f.toLinearMap x
              map_add' := f.toLinearMap.map_add'
              map_smul' := fun c x => by
                let fx : AcrisMod (p := p) m := f.toLinearMap x
                have hsm := f.toLinearMap.map_smul' (WittMod.fromZp (p := p) (ZMod p) m c) x
                change f.toLinearMap _ =
                  AcrisMod.ofWittMod (p := p) ι m (WittMod.fromZp (p := p) (ZMod p) m c) * fx at hsm
                rw [hofWitt_fromZp c] at hsm
                exact hsm.trans (by
                  change AcrisMod.mk (p := p) m (algebraMap ℤ_[p] (Acris (p := p)) c) * fx = c • fx
                  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {(p : Acris (p := p)) ^ m}) fx
                  rw [← ha]
                  exact (map_mul (Ideal.Quotient.mk (Ideal.span {(p : Acris (p := p)) ^ m}))
                    (algebraMap ℤ_[p] (Acris (p := p)) c) a).symm.trans (by rw [← Algebra.smul_def]; rfl)) }
          map_fil := f.map_fil
          comm_divFrob := f.comm_divFrob }
      invFun := fun f =>
        { toLinearMap :=
            { toFun := fun x => f.toLinearMap x
              map_add' := f.toLinearMap.map_add'
              map_smul' := fun w x => by
                obtain ⟨c, rfl⟩ := (wittModZModEquivZMod (p := p) m).surjective w
                have hc : WittMod.fromZMod p (ZMod p) m c = WittMod.fromZp (p := p) (ZMod p) m (c.val : ℤ_[p]) := by
                  change WittMod.fromZMod p (ZMod p) m c =
                    WittMod.fromZMod p (ZMod p) m (PadicInt.toZModPow m (c.val : ℤ_[p]))
                  rw [map_natCast, ZMod.natCast_zmod_val]
                let x' : M.Carrier := x
                let fx : AcrisMod (p := p) m := f.toLinearMap x'
                have hsm := f.toLinearMap.map_smul' (c.val : ℤ_[p]) x'
                change f.toLinearMap _ = (c.val : ℤ_[p]) • fx at hsm
                change f.toLinearMap (UnramCoeffRing.includeLeft p (ZMod p) m O'_m (WittMod.fromZMod p (ZMod p) m c) • x') =
                  AcrisMod.ofWittMod (p := p) ι m (WittMod.fromZMod p (ZMod p) m c) * fx
                rw [hc]
                refine hsm.trans ?_
                rw [hofWitt_fromZp (c.val : ℤ_[p])]
                obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {(p : Acris (p := p)) ^ m}) fx
                rw [← ha]
                exact ((map_mul (Ideal.Quotient.mk (Ideal.span {(p : Acris (p := p)) ^ m}))
                  (algebraMap ℤ_[p] (Acris (p := p)) (c.val : ℤ_[p])) a).symm.trans
                    (by rw [← Algebra.smul_def]; rfl)).symm }
          map_fil := f.map_fil
          comm_divFrob := f.comm_divFrob }
      left_inv := fun _ => by ext _; rfl
      right_inv := fun _ => by ext _; rfl
      map_add' := fun _ _ => by ext _; rfl }
  have hL_tors := FLModule.toZpOfUnramCoeff_pn_torsion (p := p) m hperf RX.L_fl
  have hB_tors := FLModule.toZpOfUnramCoeff_pn_torsion (p := p) m hperf RY.B
  refine isCupCoboundary_unconditional_of_flRealizedExtensions hcont_toGp P_pair
    hy_cocycle hx_cocycle hdiag_cont hperf ι hfix χ_tw RY RX ?_ ?_
  · -- Faithfulness via `TcrisHom.map_injective_of_torsionDevissage`.
    intro u₁ u₂ hu
    let u₁_zp : FLModule.Hom (RX.L_fl.toZpOfUnramCoeff (p := p) m hperf)
        (RY.B.toZpOfUnramCoeff (p := p) m hperf) :=
      u₁.restrictScalars (WittMod.fromZp (p := p) (ZMod p) m)
        (fun c => (WittMod.frob_fromZp (p := p) (ZMod p) m c).symm)
        (WittMod.frobEquiv p hperf m).surjective
    let u₂_zp : FLModule.Hom (RX.L_fl.toZpOfUnramCoeff (p := p) m hperf)
        (RY.B.toZpOfUnramCoeff (p := p) m hperf) :=
      u₂.restrictScalars (WittMod.fromZp (p := p) (ZMod p) m)
        (fun c => (WittMod.frob_fromZp (p := p) (ZMod p) m c).symm)
        (WittMod.frobEquiv p hperf m).surjective
    have hzp := TcrisHom.map_injective_of_torsionDevissage (p := p) m hL_dev hB_dev hL_tors hB_tors
      (a₁ := u₁_zp) (a₂ := u₂_zp) (by
        ext t x
        exact congrArg (fun f : TcrisHom _ P_unram => f.toLinearMap x)
          (congrArg (fun F => F ((eT RY.B).symm t)) hu))
    exact FLModule.Hom.ext fun x =>
      congrArg (fun u : FLModule.Hom (RX.L_fl.toZpOfUnramCoeff (p := p) m hperf)
        (RY.B.toZpOfUnramCoeff (p := p) m hperf) => u.toLinearMap x) hzp
  · -- Fullness via `TcrisHom.full_faithful_of_torsionDevissage`.
    intro α hαG
    let α_zp_add : TcrisHom (RY.B.toZpOfUnramCoeff (p := p) m hperf) P_zp →+
        TcrisHom (RX.L_fl.toZpOfUnramCoeff (p := p) m hperf) P_zp :=
      (eT RX.L_fl).toAddMonoidHom.comp (α.comp (eT RY.B).symm.toAddMonoidHom)
    -- Every `AddMonoidHom` between `p^m`-torsion `ℤ_[p]`-modules is automatically `ℤ_[p]`-linear.
    let α_zp : TcrisHom (RY.B.toZpOfUnramCoeff (p := p) m hperf) P_zp →ₗ[ℤ_[p]]
        TcrisHom (RX.L_fl.toZpOfUnramCoeff (p := p) m hperf) P_zp :=
      { toFun := α_zp_add
        map_add' := map_add α_zp_add
        map_smul' := fun c t => by
          let k_nat : ℕ := (PadicInt.toZModPow (p := p) m c).val
          have hcm : ∀ {Z : FLModule.{0, 0} ℤ_[p] (RingHom.id ℤ_[p]) p} (f : TcrisHom Z P_zp),
              c • f = k_nat • f := fun f => by
            ext z
            change c • (f.toLinearMap z : AcrisMod (p := p) m) = ((k_nat • f).toLinearMap z : AcrisMod (p := p) m)
            have hns : ((k_nat • f).toLinearMap z : AcrisMod (p := p) m) = k_nat • (f.toLinearMap z : AcrisMod (p := p) m) := by
              induction k_nat with
              | zero => simp; rfl
              | succ k ih => rw [succ_nsmul, succ_nsmul, ← ih]; rfl
            rw [hns, ← Nat.cast_smul_eq_nsmul ℤ_[p], ← sub_eq_zero, ← sub_smul]
            have hker : c - (k_nat : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p]) ^ m} := by
              rw [← PadicInt.ker_toZModPow (p := p) m, RingHom.mem_ker, map_sub, map_natCast,
                ZMod.natCast_zmod_val, sub_self]
            rcases Ideal.mem_span_singleton.mp hker with ⟨q, hq⟩
            rw [hq, mul_smul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
            let y' : AcrisMod (p := p) m := q • (f.toLinearMap z : AcrisMod (p := p) m)
            have hy' : (p ^ m : ℕ) • y' = ((p ^ m : ℕ) : AcrisMod (p := p) m) * y' := nsmul_eq_mul (p ^ m) y'
            exact hy'.trans (by rw [AcrisMod.natCast_p_pow_eq_zero' (p := p) m, zero_mul]; rfl)
          change α_zp_add (c • t) = c • α_zp_add t
          rw [hcm t, hcm (α_zp_add t), map_nsmul] }
    have hα_zpG : TcrisHom.IsGaloisEquiv P_zp α_zp := fun g t => by
      obtain ⟨γ, rfl⟩ := hsurj_toGp g
      ext x
      exact congrArg (fun f : TcrisHom _ P_unram => f.toLinearMap x) (hαG γ ((eT RY.B).symm t))
    obtain ⟨u_zp, hu_zp, _⟩ :=
      TcrisHom.full_faithful_of_torsionDevissage (p := p) m hL_dev hB_dev hL_tors hB_tors α_zp hα_zpG
    refine ⟨{
      toLinearMap :=
        { toFun := u_zp.toLinearMap
          map_add' := u_zp.toLinearMap.map_add'
          map_smul' := fun w x => by
            obtain ⟨c, rfl⟩ := (wittModZModEquivZMod (p := p) m).surjective w
            have hc : WittMod.fromZMod p (ZMod p) m c = WittMod.fromZp (p := p) (ZMod p) m (c.val : ℤ_[p]) := by
              change WittMod.fromZMod p (ZMod p) m c =
                WittMod.fromZMod p (ZMod p) m (PadicInt.toZModPow m (c.val : ℤ_[p]))
              rw [map_natCast, ZMod.natCast_zmod_val]
            let x' : RX.L_fl.Carrier := x
            let y' : RY.B.Carrier := u_zp.toLinearMap x'
            change u_zp.toLinearMap (UnramCoeffRing.includeLeft p (ZMod p) m O'_m (WittMod.fromZMod p (ZMod p) m c) • x') =
              UnramCoeffRing.includeLeft p (ZMod p) m O'_m (WittMod.fromZMod p (ZMod p) m c) • y'
            rw [hc]
            exact u_zp.toLinearMap.map_smul' (c.val : ℤ_[p]) x' }
      map_fil := u_zp.map_fil
      comm_divFrob := u_zp.comm_divFrob }, ?_⟩
    ext t x
    have h1 := LinearMap.congr_fun hu_zp (eT RY.B t)
    exact congrArg (fun f : TcrisHom (RX.L_fl.toZpOfUnramCoeff (p := p) m hperf) P_zp => f.toLinearMap x) h1

end UnconditionalCupVanishingAssembly

/-! ============================================================================================
## Section 4: Scope of the Module (`f = 1`, `HasTorsionRankOneDevissage`) & Concrete Nonzero Example
============================================================================================ -/

/-! ### Scope of the theorems of this module

1. **Prescribed-Lattice Realization (`unconditional_prescribedLattice_realization_of_isCrystalline_split`)**:
   For `f = 1` (`BmaxFixed Γ = ℚ_[p]`, e.g. surjective `toGp : Γ → Gp p`) and arbitrary rank `d ≥ 1`
   finite free `ℤ_[p]`-lattices `L` with `IsCrystalline (dualRep ρ)` (weights in `[0, p - 2]`) whose
   finite strongly divisible lattices in `D_cris(L^∨)` admit `HasTorsionRankOneDevissage n` mod `p^n`,
   it produces `M(L) ⊂ D_cris(L^∨)` with `AcrisIntegralLift`, `Module.Finite`, `Module.Free`, bijective
   `eval_L`, bijective `eval_{L, m}` for all `m : ℕ`, `IsSaturated`, and projective `gr^i`.
2. **`GeneralUnramTwistedFLRealization` Assembly & Cup-Vanishing
   (`assembleGeneralUnramTwistedFLRealization`, `isCupCoboundary_unconditional_of_flRealizedExtensions`,
   `isCupCoboundary_unconditional_of_torsionDevissage_f1`,
   `isCupCoboundary_unconditional_of_rankOneUnitDevissage_unram`)**:
   From FL realizations of the twisted extensions, these construct `ψ`, `qY`, `sE₂`, `w₁`, and
   `sE₂_y_locallyConstant` (and `hloc_W`) of `GeneralUnramTwistedFLRealization` instead of assuming
   them, lifting `ψ` with `O'/p^m`-linearity via `full_faithful_unramCoeff_of_wittFullFaithful`,
   obtaining `hprojY/C` from `IsStronglyDivisible.modPow_gr_projective` + `ofCoeffRingMod_gr_projective`,
   and proving `P.IsCupCoboundary y x`.

The prescribed-lattice realization theorem of this module assumes `f = 1` (`BmaxFixed Γ = ℚ_[p]`)
and `HasTorsionRankOneDevissage`; the cup-vanishing theorems take FL realizations of the twisted
extensions `V_y(χ_tw)` and `V_x^∨(1)(χ_tw)` as hypotheses.

Related results in other modules:
1. The unramified case `f > 1` (`K₀ = W(𝔽_{p^f})[1/p]`) is treated in `O3UnramifiedRealization`
   (`|T_1| = p^d` and transition surjectivity over `W(k)`), `O4UnramifiedComparison`
   (`B_cris`-comparison for `IsUnramifiedBase Γ`), `O5ChartFreeClosure` and `O5ChartFreeFixedRatios`.
2. Mixed-weight cyclic base cases of degree `d ≥ 2` are treated in `O1MixedWeightExt1`,
   `CyclicCyclicFinite` and `PrimitiveCyclicFinite`.
3. Arbitrary coefficient rings `O : CoeffRing ℓ` are treated in `O6GeneralCoeffCupVanishing`
   (`dualDefect_eq_zero_of_flRealization_generalO`).
4. The passage from `y ∈ crysCocycles Y.ρ` and `x ∈ crysCocycles L.ρ` to realized twisted extensions,
   with `χ_tw` chosen via `LubinTateColemanPeriod` to shift the Hodge–Tate weights into `[0, ℓ - 2]`,
   is treated in `O6CrystallineBridge`.

This section contains a concrete nonzero example for Section 2 (`regression_o6_unramCoeffRing_zmod_equiv_and_projective`). -/

section ConcreteRegression

variable {p : ℕ} [hp : ThePrime p]

omit hp in
/-- Helper: `gr 0` of `FLModule.rankOne A id p 0 hr0` is projective over any `CommRing A`. -/
private theorem rankOne_gr_zero_projective {A : Type*} [CommRing A] (hr0 : 0 < p - 1) :
    Module.Projective A ((FLModule.rankOne A (RingHom.id A) p 0 hr0).gr 0) := by
  let M : FLModule A (RingHom.id A) p := FLModule.rankOne A (RingHom.id A) p 0 hr0
  have hfil0 : M.fil 0 = ⊤ := M.fil_zero
  have hfil1 : M.fil 1 = ⊥ := by simp [M, FLModule.rankOne]
  let eGr : A ≃ₗ[A] M.gr 0 :=
    { toFun := fun a => Submodule.mkQ ((M.fil 1).comap (M.fil 0).subtype)
        (⟨a, by rw [hfil0]; trivial⟩ : M.fil 0)
      invFun := Submodule.liftQ ((M.fil 1).comap (M.fil 0).subtype) (M.fil 0).subtype (by
        intro x hx
        change x.1 ∈ M.fil 1 at hx
        rw [hfil1] at hx
        exact hx)
      map_add' := fun a b => by
        have hsub : (⟨a + b, by rw [hfil0]; trivial⟩ : M.fil 0) =
            ⟨a, by rw [hfil0]; trivial⟩ + ⟨b, by rw [hfil0]; trivial⟩ := rfl
        rw [hsub, map_add]; rfl
      map_smul' := fun r a => by
        have hsub : (⟨r * a, by rw [hfil0]; trivial⟩ : M.fil 0) =
            r • (⟨a, by rw [hfil0]; trivial⟩ : M.fil 0) := rfl
        change Submodule.mkQ _ (⟨r * a, _⟩ : M.fil 0) = _
        rw [hsub, map_smul]; rfl
      left_inv := fun _ => rfl
      right_inv := fun q => by
        obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.mkQ_surjective _ q
        rfl }
  exact Module.Projective.of_equiv eGr

/-- **Concrete Nonzero Example for Section 2 (`f = 1` `UnramCoeffRing` Equivalence & Projectivity):**
For any prime `p`, any `m ≥ 1`, and any `O' : CoeffRing p`:
1. `wittModZModEquivZMod m : ZMod (p ^ m) ≃+* WittMod p (ZMod p) m` is a nontrivial ring isomorphism,
2. `unramCoeffRingZModEquiv m (O' / p^m) : UnramCoeffRing p (ZMod p) m (O' / p^m) ≃+* O' / p^m`
   intertwines `UnramCoeffRing.frob` with `RingHom.id`, and
3. For the concrete nontrivial rank-1 module `FLModule.rankOne (O' / p^m) id p 0 _`,
   `FLModule.ofCoeffRingMod m` has projective `gr^0` over `UnramCoeffRing p (ZMod p) m (O' / p^m)`. -/
theorem regression_o6_unramCoeffRing_zmod_equiv_and_projective
    (m : ℕ) (hm : 1 ≤ m) (O' : CoeffRing p) :
    letI : Fact p.Prime := ⟨hp.out⟩
    letI : Algebra (ZMod (p ^ m)) ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m}) :=
      coeffQuotAlgebraZMod (p := p) (O' : Type) m
    let A := (O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m}
    let hr0 : 0 < p - 1 := by have := hp.out.two_le; omega
    let M : FLModule A (RingHom.id A) p := FLModule.rankOne A (RingHom.id A) p 0 hr0
    Nontrivial (WittMod p (ZMod p) m) ∧
    (∀ r : UnramCoeffRing p (ZMod p) m A,
      unramCoeffRingZModEquiv (p := p) m A (UnramCoeffRing.frob p (ZMod p) m A r) =
        unramCoeffRingZModEquiv (p := p) m A r) ∧
    Module.Projective (UnramCoeffRing p (ZMod p) m A)
      ((FLModule.ofCoeffRingMod (p := p) m M).gr 0) := by
  have : Fact p.Prime := ⟨hp.out⟩
  let : Algebra (ZMod (p ^ m)) ((O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m}) :=
    coeffQuotAlgebraZMod (p := p) (O' : Type) m
  let A := (O' : Type) ⧸ Ideal.span {(p : (O' : Type)) ^ m}
  have hr0 : 0 < p - 1 := by have := hp.out.two_le; omega
  let M : FLModule A (RingHom.id A) p := FLModule.rankOne A (RingHom.id A) p 0 hr0
  have h1lt : 1 < p ^ m := one_lt_pow₀ hp.out.one_lt (by omega)
  have : NeZero (p ^ m) := ⟨by omega⟩
  have hntZ : Nontrivial (ZMod (p ^ m)) := by
    have : Fact (1 < p ^ m) := ⟨h1lt⟩
    exact ⟨⟨0, 1, zero_ne_one⟩⟩
  have hntW : Nontrivial (WittMod p (ZMod p) m) :=
    (wittModZModEquivZMod (p := p) m).symm.toEquiv.nontrivial
  have hproj_A : Module.Projective A (M.gr 0) := rankOne_gr_zero_projective (p := p) hr0
  exact ⟨hntW, unramCoeffRingZModEquiv_frob (p := p) m A,
    FLModule.ofCoeffRingMod_gr_projective (p := p) m M 0 hproj_A⟩

end ConcreteRegression

end New.Congruences.FontaineLaffaille
