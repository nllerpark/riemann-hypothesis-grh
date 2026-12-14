/-
Copyright (c) 2026 Park Junhu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Park Junhu
-/
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Quotient.Basic
import New.Congruences.FontaineLaffaille.FilteredModules

/-!
# Strictness of Morphisms of Fontaine–Laffaille Modules

Formalizes Fontaine–Laffaille (1982), Proposition 1.8 for finite-dimensional `p`-torsion
Fontaine–Laffaille modules over a field `k` equipped with a Frobenius automorphism
`σ : k ≃+* k`:

1. `FLModule.grDivFrob`: when `p • x = 0` on `M`, the divided Frobenius `Φ^i : Fil^i M →ₛₗ[σ] M`
   vanishes on `Fil^{i+1} M` and descends to `gr^i M →ₛₗ[σ] M`.
2. `FLModule.grSumDivFrob`: the combined `σ`-semilinear map
   `Ψ_M : (∀ i : Fin (p - 1), M.gr i) →ₛₗ[σ] M`, which is surjective by `span_range_divFrob`.
3. `FilteredModule.sum_finrank_gr`: `∑ i : Fin N, finrank k (M.gr i) = finrank k M.Carrier`.
4. `FLModule.grSumDivFrob_bijective`: `Ψ_M` is a `σ`-semilinear bijection.
5. `FLModule.Hom.isStrict_of_p_torsion`: **Fontaine–Laffaille Proposition 1.8** — every morphism
   `f : FLModule.Hom M N` of finite-dimensional `p`-torsion FL modules is strict:
   `Submodule.map f.toLinearMap (M.fil i) = N.fil i ⊓ LinearMap.range f.toLinearMap` for all `i`.
-/

noncomputable section

namespace New.Congruences.FontaineLaffaille

open Submodule Module

section FieldStrictness

variable {k : Type*} [Field k] {σ : k ≃+* k} {p : ℕ}

/-- Telescoping dimension identity for a finite decreasing filtration:
`∑ i : Fin N, finrank k (M.gr i) = finrank k M.Carrier`. -/
lemma FilteredModule.sum_finrank_gr {N : ℕ} (M : FilteredModule k N)
    [Module.Finite k M.Carrier] :
    ∑ i : Fin N, finrank k (M.gr i.1) = finrank k M.Carrier := by
  have hstep : ∀ n : ℕ, n ≤ N →
      finrank k (M.fil 0) = (∑ i ∈ Finset.range n, finrank k (M.gr i)) + finrank k (M.fil n) := by
    intro n _
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, add_assoc]
      have hquot : finrank k (M.gr n) + finrank k ((M.fil (n + 1)).submoduleOf (M.fil n)) =
          finrank k (M.fil n) :=
        Submodule.finrank_quotient_add_finrank ((M.fil (n + 1)).submoduleOf (M.fil n))
      have heq : finrank k ((M.fil (n + 1)).submoduleOf (M.fil n)) = finrank k (M.fil (n + 1)) := by
        have hle : M.fil (n + 1) ≤ M.fil n := M.fil_antitone (Nat.le_succ n)
        exact LinearEquiv.finrank_eq (Submodule.submoduleOfEquivOfLe hle)
      rw [heq] at hquot
      omega
  have hN := hstep N le_rfl
  rw [M.fil_zero, M.fil_top, finrank_top, finrank_bot, add_zero] at hN
  rw [Fin.sum_univ_eq_sum_range (fun i => finrank k (M.gr i)) N]
  exact hN.symm

/-- For a `p`-torsion FL module `M`, `divFrob i` vanishes on `Fil^{i+1} M` and descends to `gr^i M`. -/
def FLModule.grDivFrob (M : FLModule k σ.toRingHom p) (hpM : ∀ x : M.Carrier, p • x = 0) (i : ℕ) :
    M.gr i →ₛₗ[σ.toRingHom] M.Carrier :=
  Submodule.liftQ ((M.fil (i + 1)).submoduleOf (M.fil i)) (M.divFrob i) (by
    intro x hx
    rw [LinearMap.mem_ker]
    have hx' : x.1 ∈ M.fil (i + 1) := hx
    have h := M.divFrob_succ i ⟨x.1, hx'⟩
    have hsub : (⟨x.1, M.fil_antitone (Nat.le_succ i) hx'⟩ : M.fil i) = x := Subtype.ext rfl
    rw [hsub] at h
    rw [h, hpM])

lemma FLModule.grDivFrob_mk (M : FLModule k σ.toRingHom p) (hpM : ∀ x : M.Carrier, p • x = 0)
    (i : ℕ) (x : M.fil i) :
    M.grDivFrob hpM i (Submodule.Quotient.mk x) = M.divFrob i x := rfl

/-- The combined `σ`-semilinear map `Ψ_M : (∀ i : Fin (p - 1), M.gr i) →ₛₗ[σ] M`. -/
def FLModule.grSumDivFrob (M : FLModule k σ.toRingHom p) (hpM : ∀ x : M.Carrier, p • x = 0) :
    (∀ i : Fin (p - 1), M.gr i.1) →ₛₗ[σ.toRingHom] M.Carrier where
  toFun v := ∑ i : Fin (p - 1), M.grDivFrob hpM i.1 (v i)
  map_add' u v := by
    simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, map_smulₛₗ, Finset.smul_sum]

lemma FLModule.grSumDivFrob_surjective (M : FLModule k σ.toRingHom p)
    (hpM : ∀ x : M.Carrier, p • x = 0) :
    Function.Surjective (M.grSumDivFrob hpM) := by
  classical
  have : RingHomSurjective σ.toRingHom := ⟨σ.surjective⟩
  intro y
  have hy : y ∈ Submodule.span k (⋃ i : Fin (p - 1), Set.range (M.divFrob i.1)) := by
    rw [M.span_range_divFrob]; trivial
  have hle : Submodule.span k (⋃ i : Fin (p - 1), Set.range (M.divFrob i.1)) ≤
      LinearMap.range (M.grSumDivFrob hpM) := by
    rw [Submodule.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, ⟨x, rfl⟩⟩
    refine ⟨Pi.single i (Submodule.Quotient.mk x), ?_⟩
    simp only [FLModule.grSumDivFrob, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single i]
    · rw [Pi.single_eq_same]; rfl
    · intro j _ hji
      rw [Pi.single_eq_of_ne hji, map_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  exact hle hy

/-- Rank-nullity for `σ`-semilinear maps where `σ : k ≃+* k` is a field automorphism. -/
lemma finrank_range_add_finrank_ker_semilinear {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [Module.Finite k V]
    (f : V →ₛₗ[σ.toRingHom] W) :
    haveI : RingHomSurjective σ.toRingHom := ⟨σ.surjective⟩
    finrank k (LinearMap.range f) + finrank k (LinearMap.ker f) = finrank k V := by
  have : RingHomSurjective σ.toRingHom := ⟨σ.surjective⟩
  have h1 := (LinearMap.ker f).finrank_quotient_add_finrank
  -- A bijective `σ`-semilinear map `g : V ⧸ ker f →ₛₗ[σ] range f` preserves `finrank`
  -- by sending a `k`-basis of `V ⧸ ker f` to a `k`-basis of `range f`.
  let g : (V ⧸ LinearMap.ker f) →ₛₗ[σ.toRingHom] LinearMap.range f :=
    Submodule.liftQ (LinearMap.ker f) f.rangeRestrict (fun x hx => Subtype.ext hx)
  have hg_inj : Function.Injective g := by
    intro q₁ q₂ h
    refine Quotient.inductionOn₂' q₁ q₂ (fun x y hxy => ?_) h
    change Submodule.Quotient.mk x = Submodule.Quotient.mk y
    rw [Submodule.Quotient.eq]
    exact LinearMap.mem_ker.mpr (by
      rw [map_sub, sub_eq_zero]
      exact congrArg Subtype.val hxy)
  have hg_surj : Function.Surjective g := by
    rintro ⟨y, ⟨x, rfl⟩⟩
    exact ⟨Submodule.Quotient.mk x, rfl⟩
  let b := Module.finBasis k (V ⧸ LinearMap.ker f)
  have hli : LinearIndependent k (fun i => g (b i)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hpre : g (∑ i, σ.symm (c i) • b i) = 0 := by
      rw [map_sum]
      refine (Finset.sum_congr rfl fun i _ => ?_).trans hc
      rw [map_smulₛₗ]
      change σ (σ.symm (c i)) • g (b i) = c i • g (b i)
      rw [σ.apply_symm_apply]
    have h0 : ∑ i, σ.symm (c i) • b i = 0 := hg_inj (hpre.trans (map_zero g).symm)
    intro i
    have hci : σ.symm (c i) = 0 := (Fintype.linearIndependent_iff.mp b.linearIndependent) _ h0 i
    simpa [RingEquiv.apply_symm_apply] using congrArg σ hci
  have hsp : ⊤ ≤ Submodule.span k (Set.range (fun i => g (b i))) := by
    intro y _
    rcases hg_surj y with ⟨q, rfl⟩
    rw [← b.sum_repr q, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smulₛₗ]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let b' : Module.Basis (Fin (finrank k (V ⧸ LinearMap.ker f))) k (LinearMap.range f) :=
    Module.Basis.mk hli hsp
  have h2 : finrank k (LinearMap.range f) = finrank k (V ⧸ LinearMap.ker f) := by
    rw [Module.finrank_eq_card_basis b', Fintype.card_fin]
  omega

private lemma eq_bot_of_finrank_eq_zero {V : Type*} [AddCommGroup V] [Module k V]
    [Module.Finite k V] {S : Submodule k V} (h : finrank k S = 0) : S = ⊥ :=
  Submodule.rank_eq_zero.mp (by rw [← Submodule.finrank_eq_rank, h]; rfl)

/-- A surjective `σ`-semilinear map (where `σ : k ≃+* k` is a field automorphism) between
finite-dimensional `k`-vector spaces of equal `finrank` is bijective. -/
lemma bijective_of_surjective_semilinear {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [Module.Finite k V] [Module.Finite k W]
    (f : V →ₛₗ[σ.toRingHom] W) (hsurj : Function.Surjective f)
    (hdim : finrank k V = finrank k W) : Function.Bijective f := by
  have : RingHomSurjective σ.toRingHom := ⟨σ.surjective⟩
  have h1 := finrank_range_add_finrank_ker_semilinear f
  have hrange : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr hsurj
  rw [hrange, finrank_top] at h1
  have hker0 : finrank k (LinearMap.ker f) = 0 := by omega
  have hker : LinearMap.ker f = ⊥ := eq_bot_of_finrank_eq_zero hker0
  exact ⟨LinearMap.ker_eq_bot.mp hker, hsurj⟩

lemma FLModule.grSumDivFrob_bijective (M : FLModule k σ.toRingHom p)
    (hpM : ∀ x : M.Carrier, p • x = 0) [Module.Finite k M.Carrier] :
    Function.Bijective (M.grSumDivFrob hpM) := by
  apply bijective_of_surjective_semilinear (M.grSumDivFrob hpM) (M.grSumDivFrob_surjective hpM)
  rw [Module.finrank_pi_fintype]
  exact M.toFilteredModule.sum_finrank_gr

/-- The induced map `gr^i(f) : M.gr i →ₗ[k] N.gr i` on the `i`-th graded piece. -/
def FLModule.Hom.grMap {M N : FLModule k σ.toRingHom p} (f : FLModule.Hom M N) (i : ℕ) :
    M.gr i →ₗ[k] N.gr i :=
  Submodule.mapQ ((M.fil (i + 1)).submoduleOf (M.fil i))
    ((N.fil (i + 1)).submoduleOf (N.fil i))
    (f.toLinearMap.restrict fun x hx => f.map_fil i ⟨x, hx, rfl⟩)
    (fun x hx => f.map_fil (i + 1) ⟨x.1, hx, rfl⟩)

lemma FLModule.Hom.grSumDivFrob_comp {M N : FLModule k σ.toRingHom p}
    (hpM : ∀ x : M.Carrier, p • x = 0) (hpN : ∀ y : N.Carrier, p • y = 0)
    (f : FLModule.Hom M N) (v : ∀ i : Fin (p - 1), M.gr i.1) :
    f.toLinearMap (M.grSumDivFrob hpM v) =
      N.grSumDivFrob hpN (fun i => f.grMap i.1 (v i)) := by
  simp only [FLModule.grSumDivFrob, LinearMap.coe_mk, AddHom.coe_mk, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Quotient.inductionOn' (v i) fun x => ?_
  exact f.comm_divFrob i.1 x

/-- **Fontaine–Laffaille (1982), Proposition 1.8 (Strictness for `p`-torsion FL modules):**
Every morphism `f : FLModule.Hom M N` of finite-dimensional `p`-torsion Fontaine–Laffaille modules
over `(k, σ)` is strict: `f(Fil^i M) = Fil^i N ∩ im(f)` for all `i : ℕ`. -/
theorem FLModule.Hom.isStrict_of_p_torsion {M N : FLModule k σ.toRingHom p}
    (hpM : ∀ x : M.Carrier, p • x = 0) (hpN : ∀ y : N.Carrier, p • y = 0)
    [Module.Finite k M.Carrier] [Module.Finite k N.Carrier]
    (f : FLModule.Hom M N) (i : ℕ) :
    Submodule.map f.toLinearMap (M.fil i) = N.fil i ⊓ LinearMap.range f.toLinearMap := by
  have : RingHomSurjective σ.toRingHom := ⟨σ.surjective⟩
  -- Step 1: `finrank (range f) = ∑ j : Fin (p - 1), finrank (range (grMap f j))`.
  have h_sum_gr : finrank k (LinearMap.range f.toLinearMap) =
      ∑ j : Fin (p - 1), finrank k (LinearMap.range (f.grMap j.1)) := by
    let Φ : (∀ j : Fin (p - 1), M.gr j.1) →ₗ[k] (∀ j : Fin (p - 1), N.gr j.1) :=
      LinearMap.pi fun j => (f.grMap j.1).comp (LinearMap.proj j)
    have hΨM := M.grSumDivFrob_bijective hpM
    have hΨN := N.grSumDivFrob_bijective hpN
    -- `Ψ_N` restricts to a `σ`-semilinear bijection `range Φ → range f`.
    let eRangeMap : LinearMap.range Φ →ₛₗ[σ.toRingHom] LinearMap.range f.toLinearMap :=
      { toFun := fun w => ⟨N.grSumDivFrob hpN w.1, by
          rcases w.2 with ⟨v, hv⟩
          rw [← hv]
          exact ⟨M.grSumDivFrob hpM v, f.grSumDivFrob_comp hpM hpN v⟩⟩
        map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
        map_smul' := fun _ _ => Subtype.ext (map_smulₛₗ _ _ _) }
    have heRange_bij : Function.Bijective eRangeMap :=
      ⟨fun w₁ w₂ h => Subtype.ext (hΨN.1 (congrArg Subtype.val h)),
       fun y => by
         rcases y.2 with ⟨x, hx⟩
         rcases hΨM.2 x with ⟨v, rfl⟩
         refine ⟨⟨Φ v, ⟨v, rfl⟩⟩, Subtype.ext ?_⟩
         change N.grSumDivFrob hpN (Φ v) = y.1
         rw [← hx]
         exact (f.grSumDivFrob_comp hpM hpN v).symm⟩
    have hdim_eq : finrank k (LinearMap.range Φ) = finrank k (LinearMap.range f.toLinearMap) := by
      have h1 := finrank_range_add_finrank_ker_semilinear eRangeMap
      have hker : LinearMap.ker eRangeMap = ⊥ :=
        LinearMap.ker_eq_bot.mpr heRange_bij.1
      have hrange : LinearMap.range eRangeMap = ⊤ :=
        LinearMap.range_eq_top.mpr heRange_bij.2
      rw [hker, hrange, finrank_top, finrank_bot, add_zero] at h1
      exact h1.symm
    -- Identify `range Φ` with `∀ j, range (grMap f j)`.
    let ePiMap : (∀ j : Fin (p - 1), LinearMap.range (f.grMap j.1)) →ₗ[k] LinearMap.range Φ :=
      { toFun := fun u => ⟨fun j => (u j).1, by
          choose v hv using fun j => (u j).2
          exact ⟨v, funext hv⟩⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let ePi : (∀ j : Fin (p - 1), LinearMap.range (f.grMap j.1)) ≃ₗ[k] LinearMap.range Φ :=
      LinearEquiv.ofBijective ePiMap
        ⟨fun u₁ u₂ h => funext fun j => Subtype.ext (congrFun (congrArg Subtype.val h) j),
         fun ⟨w, hw⟩ => by
           rcases hw with ⟨v, rfl⟩
           exact ⟨fun j => ⟨f.grMap j.1 (v j), ⟨v j, rfl⟩⟩, rfl⟩⟩
    rw [← hdim_eq, ← LinearEquiv.finrank_eq ePi, Module.finrank_pi_fintype]
  -- Step 2: For each `j`, `finrank (range (grMap f j)) ≤ finrank (f(Fil^j M) / f(Fil^{j+1} M))`,
  -- with equality iff `f(Fil^j M) ∩ Fil^{j+1} N = f(Fil^{j+1} M)`.
  let I : ℕ → Submodule k N.Carrier := fun j => Submodule.map f.toLinearMap (M.fil j)
  have hI_anti : Antitone I := fun a b hab => Submodule.map_mono (M.fil_antitone hab)
  have hI_le_fil : ∀ j, I j ≤ N.fil j := fun j => f.map_fil j
  -- Map `I j / I (j + 1) →ₗ[k] range (grMap f j)` is surjective.
  have h_le_step : ∀ j : ℕ,
      finrank k (LinearMap.range (f.grMap j)) ≤
        finrank k (I j ⧸ (I (j + 1)).submoduleOf (I j)) ∧
      (finrank k (LinearMap.range (f.grMap j)) =
          finrank k (I j ⧸ (I (j + 1)).submoduleOf (I j)) →
        I j ⊓ N.fil (j + 1) ≤ I (j + 1)) := by
    intro j
    let q : I j →ₗ[k] LinearMap.range (f.grMap j) :=
      { toFun := fun y => ⟨Submodule.Quotient.mk ⟨y.1, hI_le_fil j y.2⟩, by
          rcases y.2 with ⟨x, hx, hfx⟩
          refine ⟨Submodule.Quotient.mk ⟨x, hx⟩, ?_⟩
          apply congrArg Submodule.Quotient.mk
          exact Subtype.ext hfx⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hq_surj : Function.Surjective q := by
      rintro ⟨z, ⟨w, rfl⟩⟩
      refine Quotient.inductionOn' w fun x => ?_
      exact ⟨⟨f.toLinearMap x.1, ⟨x.1, x.2, rfl⟩⟩, rfl⟩
    have hker_q : LinearMap.ker q = (I j ⊓ N.fil (j + 1)).submoduleOf (I j) := by
      ext y
      rw [LinearMap.mem_ker, Subtype.ext_iff]
      change Submodule.Quotient.mk (⟨y.1, hI_le_fil j y.2⟩ : N.fil j) = 0 ↔
        y.1 ∈ I j ∧ y.1 ∈ N.fil (j + 1)
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨fun h => ⟨y.2, h⟩, fun h => h.2⟩
    have hle_ker : (I (j + 1)).submoduleOf (I j) ≤ LinearMap.ker q := by
      rw [hker_q]
      intro y hy
      exact ⟨y.2, hI_le_fil (j + 1) hy⟩
    let qBar : (I j ⧸ (I (j + 1)).submoduleOf (I j)) →ₗ[k] LinearMap.range (f.grMap j) :=
      Submodule.liftQ _ q hle_ker
    have hqBar_surj : Function.Surjective qBar := by
      intro z
      rcases hq_surj z with ⟨y, rfl⟩
      exact ⟨Submodule.Quotient.mk y, rfl⟩
    have hdim_qBar : finrank k (LinearMap.range qBar) + finrank k (LinearMap.ker qBar) =
        finrank k (I j ⧸ (I (j + 1)).submoduleOf (I j)) := by
      have h1 := (LinearMap.ker qBar).finrank_quotient_add_finrank
      have h2 := LinearEquiv.finrank_eq (LinearMap.quotKerEquivRange qBar)
      omega
    rw [LinearMap.range_eq_top.mpr hqBar_surj, finrank_top] at hdim_qBar
    refine ⟨by omega, fun heq => ?_⟩
    have hker0 : LinearMap.ker qBar = ⊥ :=
      eq_bot_of_finrank_eq_zero (by omega)
    intro y ⟨hyI, hyN⟩
    have hmem : (⟨y, hyI⟩ : I j) ∈ LinearMap.ker q := by
      rw [hker_q]; exact ⟨hyI, hyN⟩
    have hmemBar : Submodule.Quotient.mk (⟨y, hyI⟩ : I j) ∈ LinearMap.ker qBar := hmem
    rw [hker0, Submodule.mem_bot, Submodule.Quotient.mk_eq_zero] at hmemBar
    exact hmemBar
  -- Step 3: Telescoping sum of `finrank (I j / I (j + 1))` equals `finrank (range f)`.
  let IFil : FilteredModule k (p - 1) :=
    { Carrier := LinearMap.range f.toLinearMap
      fil := fun j => (I j).submoduleOf (LinearMap.range f.toLinearMap)
      fil_zero := by
        ext y
        change y.1 ∈ I 0 ↔ True
        simp only [iff_true, I, M.fil_zero]
        rcases y.2 with ⟨x, hx⟩
        exact ⟨x, trivial, hx⟩
      fil_top := by
        ext y
        change y.1 ∈ I (p - 1) ↔ y = 0
        simp only [I, M.fil_top, Submodule.map_bot, Submodule.mem_bot]
        exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
      fil_antitone := fun a b hab y hy => hI_anti hab hy }
  have h_sum_I : ∑ j : Fin (p - 1), finrank k (I j ⧸ (I (j + 1)).submoduleOf (I j)) =
      finrank k (LinearMap.range f.toLinearMap) := by
    have h1 := IFil.sum_finrank_gr
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    -- Identify `I j / I (j + 1)` with `IFil.gr j`.
    have hle_j : I j.1 ≤ LinearMap.range f.toLinearMap := by
      rintro _ ⟨x, _, rfl⟩; exact ⟨x, rfl⟩
    let e_j : IFil.fil j.1 ≃ₗ[k] I j.1 :=
      { toFun := fun y => ⟨y.1.1, y.2⟩
        invFun := fun y => ⟨⟨y.1, hle_j y.2⟩, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact (LinearEquiv.finrank_eq
      (Submodule.Quotient.equiv ((IFil.fil (j.1 + 1)).submoduleOf (IFil.fil j.1))
        ((I (j.1 + 1)).submoduleOf (I j.1)) e_j
        (by
          ext y
          exact ⟨fun ⟨z, hz, hzy⟩ => by subst hzy; exact hz,
                 fun hy => ⟨e_j.symm y, hy, rfl⟩⟩))).symm
  -- Step 4: Since `∑ finrank (range (grMap f j)) = ∑ finrank (I j / I (j + 1))` and each term `≤`,
  -- every term is equal, so `I j ⊓ N.fil (j + 1) ≤ I (j + 1)` for all `j < p - 1`.
  have h_eq_all : ∀ j : Fin (p - 1),
      finrank k (LinearMap.range (f.grMap j.1)) =
        finrank k (I j.1 ⧸ (I (j.1 + 1)).submoduleOf (I j.1)) := by
    have hsum_eq : ∑ j : Fin (p - 1), finrank k (LinearMap.range (f.grMap j.1)) =
        ∑ j : Fin (p - 1), finrank k (I j.1 ⧸ (I (j.1 + 1)).submoduleOf (I j.1)) := by
      rw [← h_sum_gr, h_sum_I]
    intro j
    exact (Finset.sum_eq_sum_iff_of_le (fun l _ => (h_le_step l.1).1)).mp hsum_eq j (Finset.mem_univ j)
  -- Step 5: Induction on `i` gives `I i = N.fil i ⊓ range f` for all `i`.
  induction i with
  | zero =>
    rw [M.fil_zero, N.fil_zero, top_inf_eq]
    ext y
    simp only [Submodule.mem_map, Submodule.mem_top, true_and, LinearMap.mem_range]
  | succ i ih =>
    apply le_antisymm
    · exact le_inf (f.map_fil (i + 1)) (by rintro _ ⟨x, _, rfl⟩; exact ⟨x, rfl⟩)
    · by_cases hi : i < p - 1
      · have hstep := (h_le_step i).2 (h_eq_all ⟨i, hi⟩)
        calc N.fil (i + 1) ⊓ LinearMap.range f.toLinearMap
            ≤ (N.fil i ⊓ LinearMap.range f.toLinearMap) ⊓ N.fil (i + 1) := by
                refine le_inf (le_inf ?_ inf_le_right) inf_le_left
                exact inf_le_left.trans (N.fil_antitone (Nat.le_succ i))
          _ = I i ⊓ N.fil (i + 1) := by rw [← ih]
          _ ≤ I (i + 1) := hstep
      · have hbot : N.fil (i + 1) = ⊥ :=
          N.toFilteredModule.fil_eq_bot_of_ge (by omega)
        rw [hbot, bot_inf_eq]
        exact bot_le

end FieldStrictness

end New.Congruences.FontaineLaffaille
