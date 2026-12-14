/-
Copyright (c) 2026 Park Junhu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Park Junhu
-/
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.Ideal.Quotient.Operations
import New.Congruences.FontaineLaffaille.FilteredModules
import New.Congruences.FontaineLaffaille.StrictnessFL

/-!
# General `p^n`-Torsion Strictness of Fontaine–Laffaille Morphisms

Formalizes Fontaine–Laffaille (1982), Proposition 1.8 for arbitrary finite-length
`p^n`-torsion Fontaine–Laffaille modules over `(R, σ, p)`, where `σ : R ≃+* R` is a
ring automorphism and `Ideal.span {(p : R)}` is maximal (so `k = R ⧸ (p)` is a field,
e.g. `W(k)` or `W(k) / p^n`):

1. **Fontaine–Laffaille presentation `FLModule.pres M`**: Constructs the quotient
   `(∀ i : Fin (p - 1), Fil^i M) ⧸ ⟨ι_i(x) - p • ι_{i+1}(x)⟩` and proves that for every
   finite-length FL module `M`, the evaluation map `Ψ_M : pres M →ₛₗ[σ] M` is bijective
   (`FLModule.presEval_bijective`) and `gr^r M ≃ presFil M r / presFil M (r + 1)`.
2. **Strictness of `p`-multiplication and `p`-reduction `M / pM`**: Proves
   `M.fil i ⊓ pM = p • M.fil i` (`FLModule.fil_inf_pMul`), constructs the `p`-reduction
   `FLModule.modP M` (a `p`-torsion FL module) and `FLModule.pMul M` (`pM`).
3. **Kernels of strict morphisms**: For any strict morphism `u : FLModule.Hom M L` of
   finite-length FL modules, proves `ker u` is an FL submodule (`FLModule.kerOfStrict`),
   in particular `N[p]` (`FLModule.pTors N`) is a `p`-torsion FL submodule of `N`.
4. **Fontaine–Laffaille Proposition 1.8 (`FLModule.Hom.isStrict_of_pn_torsion`)**: By
   induction on `n`, reducing the `n = 1` base case to `StrictnessFL.lean` via `M.modP`,
   proves that every morphism `f : FLModule.Hom M N` of finite-length FL modules with
   `p^n • N = 0` is strict: `f(Fil^i M) = Fil^i N ∩ im(f)` for all `i`.
-/

noncomputable section

namespace New.Congruences.FontaineLaffaille

open Submodule Module

section LengthHelpers

/-- If two modules have order-isomorphic submodule lattices, they have equal `Module.length`. -/
lemma length_eq_of_orderIso {R S : Type*} [Ring R] [Ring S]
    {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    (e : Submodule R M ≃o Submodule S N) :
    Module.length R M = Module.length S N := by
  unfold Module.length
  congr 1
  exact Order.krullDim_eq_of_orderIso e

lemma length_quotient_add_length {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (N : Submodule R M) :
    Module.length R (M ⧸ N) + Module.length R N = Module.length R M := by
  have h := Module.length_eq_add_of_exact N.subtype N.mkQ
    N.injective_subtype (Submodule.mkQ_surjective N) (LinearMap.exact_subtype_mkQ N)
  rw [add_comm] at h
  exact h.symm

lemma isFiniteLength_of_length_le {R M N : Type*} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (hM : IsFiniteLength R M) (hle : Module.length R N ≤ Module.length R M) :
    IsFiniteLength R N :=
  Module.length_ne_top_iff.mp (ne_top_of_le_ne_top (Module.length_ne_top_iff.mpr hM) hle)

lemma isFiniteLength_submodule {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (hM : IsFiniteLength R M) (N : Submodule R M) : IsFiniteLength R N :=
  isFiniteLength_of_length_le hM (Module.length_le_of_injective N.subtype N.injective_subtype)

lemma isFiniteLength_quotient {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (hM : IsFiniteLength R M) (N : Submodule R M) : IsFiniteLength R (M ⧸ N) :=
  isFiniteLength_of_length_le hM (Module.length_le_of_surjective N.mkQ (Submodule.mkQ_surjective N))

/-- Telescoping length identity for a finite decreasing filtration:
`∑ i : Fin N, Module.length R (M.gr i.1) = Module.length R M.Carrier`. -/
lemma FilteredModule.sum_length_gr {R : Type*} [CommRing R] {N : ℕ}
    (M : FilteredModule R N) :
    ∑ i : Fin N, Module.length R (M.gr i.1) = Module.length R M.Carrier := by
  have hstep : ∀ n : ℕ, n ≤ N →
      Module.length R (M.fil 0) =
        (∑ i ∈ Finset.range n, Module.length R (M.gr i)) + Module.length R (M.fil n) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      rw [Finset.sum_range_succ, add_assoc]
      have hquot : Module.length R (M.gr n) +
          Module.length R ((M.fil (n + 1)).submoduleOf (M.fil n)) =
          Module.length R (M.fil n) :=
        length_quotient_add_length ((M.fil (n + 1)).submoduleOf (M.fil n))
      have heq : Module.length R ((M.fil (n + 1)).submoduleOf (M.fil n)) =
          Module.length R (M.fil (n + 1)) :=
        LinearEquiv.length_eq (Submodule.submoduleOfEquivOfLe (M.fil_antitone (Nat.le_succ n)))
      rw [heq] at hquot
      rw [hquot]
      exact ih (Nat.le_of_succ_le hn)
  have hN := hstep N le_rfl
  have htop : Module.length R (M.fil 0) = Module.length R M.Carrier := by
    rw [M.fil_zero]
    exact LinearEquiv.length_eq Submodule.topEquiv
  have hbot : Module.length R (M.fil N) = 0 := by
    rw [M.fil_top, Module.length_eq_zero_iff]
    infer_instance
  rw [htop, hbot, add_zero] at hN
  rw [Fin.sum_univ_eq_sum_range (fun i => Module.length R (M.gr i)) N]
  exact hN.symm

lemma length_pi_fin {R : Type*} [CommRing R] :
    ∀ {n : ℕ} (F : Fin n → Type*) [∀ i, AddCommGroup (F i)] [∀ i, Module R (F i)],
      Module.length R (∀ i : Fin n, F i) = ∑ i : Fin n, Module.length R (F i)
  | 0, F, _, _ => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact Module.length_eq_zero_iff.mpr inferInstance
  | n + 1, F, _, _ => by
    let e : (∀ i : Fin (n + 1), F i) ≃ₗ[R] F 0 × (∀ i : Fin n, F i.succ) :=
      { toFun := fun v => (v 0, fun i => v i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun v => funext fun i => by cases i using Fin.cases <;> rfl
        right_inv := fun ⟨a, b⟩ => Prod.ext rfl (funext fun _ => rfl)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hprod : Module.length R (F 0 × (∀ i : Fin n, F i.succ)) =
        Module.length R (F 0) + Module.length R (∀ i : Fin n, F i.succ) := by
      exact Module.length_eq_add_of_exact
        (LinearMap.inl R (F 0) (∀ i : Fin n, F i.succ))
        (LinearMap.snd R (F 0) (∀ i : Fin n, F i.succ))
        (fun x y h => congrArg Prod.fst h)
        (fun b => ⟨(0, b), rfl⟩)
        (fun ⟨a, b⟩ => by
          change b = 0 ↔ ∃ a' : F 0, (a', (0 : ∀ i : Fin n, F i.succ)) = (a, b)
          constructor
          · intro hb; exact ⟨a, Prod.ext rfl hb.symm⟩
          · rintro ⟨a', ha'⟩; exact (congrArg Prod.snd ha').symm)
    rw [LinearEquiv.length_eq e, hprod, length_pi_fin (fun i : Fin n => F i.succ),
      Fin.sum_univ_succ]

/-- Wrapper structure equipping an `R`-module `W` with the `σ`-twisted scalar action
`r •_σ w := σ r • w`. -/
structure TwistMod {R : Type*} [Ring R] (σ : R ≃+* R) (W : Type*) where
  val : W

instance {R : Type*} [Ring R] {σ : R ≃+* R} {W : Type*} [AddCommGroup W] :
    AddCommGroup (TwistMod σ W) :=
  let e : TwistMod σ W ≃ W := ⟨TwistMod.val, TwistMod.mk, fun _ => rfl, fun _ => rfl⟩
  e.addCommGroup

instance {R : Type*} [Ring R] {σ : R ≃+* R} {W : Type*} [AddCommGroup W] [Module R W] :
    Module R (TwistMod σ W) where
  smul r w := ⟨σ r • w.val⟩
  one_smul w := congrArg TwistMod.mk (by rw [map_one, one_smul])
  mul_smul r s w := congrArg TwistMod.mk (by rw [map_mul, mul_smul] : σ (r * s) • w.val = σ r • (σ s • w.val))
  smul_zero r := congrArg TwistMod.mk (smul_zero (σ r))
  smul_add r x y := congrArg TwistMod.mk (smul_add (σ r) x.val y.val)
  add_smul r s w := congrArg TwistMod.mk (by rw [map_add, add_smul] : σ (r + s) • w.val = σ r • w.val + σ s • w.val)
  zero_smul w := congrArg TwistMod.mk (by rw [map_zero, zero_smul])

lemma length_twistMod {R : Type*} [Ring R] (σ : R ≃+* R) (W : Type*)
    [AddCommGroup W] [Module R W] :
    Module.length R (TwistMod σ W) = Module.length R W := by
  apply length_eq_of_orderIso
  refine
    { toFun := fun S =>
        { carrier := {w : W | (⟨w⟩ : TwistMod σ W) ∈ S}
          add_mem' := fun hx hy => S.add_mem hx hy
          zero_mem' := S.zero_mem
          smul_mem' := fun r x hx => by
            have h := S.smul_mem (σ.symm r) hx
            change (⟨σ (σ.symm r) • x⟩ : TwistMod σ W) ∈ S at h
            rwa [σ.apply_symm_apply] at h }
      invFun := fun S =>
        { carrier := {w : TwistMod σ W | w.val ∈ S}
          add_mem' := fun hx hy => S.add_mem hx hy
          zero_mem' := S.zero_mem
          smul_mem' := fun r x hx => S.smul_mem (σ r) hx }
      left_inv := fun S => by ext ⟨x⟩; rfl
      right_inv := fun S => by ext x; rfl
      map_rel_iff' := fun {S T} =>
        ⟨fun h ⟨x⟩ hx => h hx, fun h x hx => h hx⟩ }

/-- View a `σ`-semilinear map `V →ₛₗ[σ] W` as an `R`-linear map `V →ₗ[R] TwistMod σ W`. -/
def toTwistLinearMap {R : Type*} [Ring R] {σ : R ≃+* R} {V W : Type*}
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (f : V →ₛₗ[σ.toRingHom] W) : V →ₗ[R] TwistMod σ W where
  toFun v := ⟨f v⟩
  map_add' x y := by congr 1; exact f.map_add' x y
  map_smul' r x := by congr 1; exact f.map_smul' r x

lemma length_le_of_semilinear_surjective {R : Type*} [Ring R] {σ : R ≃+* R} {V W : Type*}
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (f : V →ₛₗ[σ.toRingHom] W) (hsurj : Function.Surjective f) :
    Module.length R W ≤ Module.length R V := by
  rw [← length_twistMod σ W]
  exact Module.length_le_of_surjective (toTwistLinearMap f)
    (fun ⟨w⟩ => by rcases hsurj w with ⟨v, rfl⟩; exact ⟨v, rfl⟩)

lemma length_eq_of_semilinear_bijective {R : Type*} [Ring R] {σ : R ≃+* R} {V W : Type*}
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (f : V →ₛₗ[σ.toRingHom] W) (hbij : Function.Bijective f) :
    Module.length R V = Module.length R W := by
  rw [← length_twistMod σ W]
  exact LinearEquiv.length_eq (LinearEquiv.ofBijective (toTwistLinearMap f)
    ⟨fun x y h => hbij.1 (congrArg TwistMod.val h),
     fun ⟨w⟩ => by rcases hbij.2 w with ⟨v, rfl⟩; exact ⟨v, rfl⟩⟩)

lemma enat_add_right_cancel {a b c : ℕ∞} (hc : c ≠ ⊤) (h : a + c = b + c) : a = b := by
  cases c with
  | top => exact absurd rfl hc
  | coe c =>
    cases a with
    | top =>
      cases b with
      | top => rfl
      | coe b =>
        rw [top_add, ← Nat.cast_add] at h
        exact absurd h WithTop.top_ne_coe
    | coe a =>
      cases b with
      | top =>
        rw [top_add, ← Nat.cast_add] at h
        exact absurd h.symm WithTop.top_ne_coe
      | coe b =>
        rw [← Nat.cast_add, ← Nat.cast_add, Nat.cast_inj] at h
        exact congrArg Nat.cast (Nat.add_right_cancel h)

lemma bijective_of_surjective_semilinear_length {R : Type*} [Ring R] {σ : R ≃+* R} {V W : Type*}
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (hV : IsFiniteLength R V)
    (f : V →ₛₗ[σ.toRingHom] W) (hsurj : Function.Surjective f)
    (hlen : Module.length R V = Module.length R W) :
    Function.Bijective f := by
  refine ⟨?_, hsurj⟩
  let g := toTwistLinearMap f
  have hg_surj : Function.Surjective g :=
    fun ⟨w⟩ => by rcases hsurj w with ⟨v, rfl⟩; exact ⟨v, rfl⟩
  have hadd : Module.length R V = Module.length R (LinearMap.ker g) + Module.length R (TwistMod σ W) :=
    Module.length_eq_add_of_exact (LinearMap.ker g).subtype g
      (LinearMap.ker g).injective_subtype hg_surj
      (fun x => by simp [LinearMap.mem_ker])
  rw [length_twistMod σ W, ← hlen] at hadd
  have hne : Module.length R V ≠ ⊤ := Module.length_ne_top_iff.mpr hV
  have hker0 : Module.length R (LinearMap.ker g) = 0 :=
    enat_add_right_cancel hne (by rw [zero_add, ← hadd])
  have hsub : Subsingleton (LinearMap.ker g) := Module.length_eq_zero_iff.mp hker0
  intro x y hxy
  have hmem : x - y ∈ LinearMap.ker g := by
    change (⟨f (x - y)⟩ : TwistMod σ W) = ⟨0⟩
    congr 1
    rw [map_sub, hxy, sub_self]
  have h0 : (⟨x - y, hmem⟩ : LinearMap.ker g) = 0 := Subsingleton.elim _ _
  exact sub_eq_zero.mp (congrArg Subtype.val h0)

lemma bijective_of_surjective_length {R : Type*} [Ring R] {V W : Type*}
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (hV : IsFiniteLength R V)
    (f : V →ₗ[R] W) (hsurj : Function.Surjective f)
    (hlen : Module.length R V = Module.length R W) :
    Function.Bijective f :=
  bijective_of_surjective_semilinear_length (σ := RingEquiv.refl R) hV f hsurj hlen

lemma bijective_of_injective_length {R : Type*} [Ring R] {V W : Type*}
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (hW : IsFiniteLength R W)
    (f : V →ₗ[R] W) (hinj : Function.Injective f)
    (hlen : Module.length R V = Module.length R W) :
    Function.Bijective f := by
  refine ⟨hinj, ?_⟩
  have hadd := length_quotient_add_length (LinearMap.range f)
  have hrange : Module.length R (LinearMap.range f) = Module.length R V :=
    (LinearEquiv.length_eq (LinearEquiv.ofInjective f hinj)).symm
  rw [hrange, hlen] at hadd
  have hne : Module.length R W ≠ ⊤ := Module.length_ne_top_iff.mpr hW
  have hq0 : Module.length R (W ⧸ LinearMap.range f) = 0 :=
    enat_add_right_cancel hne (by rw [zero_add, hadd])
  have hsub : Subsingleton (W ⧸ LinearMap.range f) := Module.length_eq_zero_iff.mp hq0
  intro w
  have h0 : (Submodule.Quotient.mk w : W ⧸ LinearMap.range f) = 0 := Subsingleton.elim _ _
  exact (Submodule.Quotient.mk_eq_zero _).mp h0

lemma finset_sum_eq_of_le_enat {ι : Type*} (s : Finset ι) (f g : ι → ℕ∞)
    (hle : ∀ i ∈ s, f i ≤ g i) (hsum : ∑ i ∈ s, f i = ∑ i ∈ s, g i)
    (hne : ∑ i ∈ s, g i ≠ ⊤) :
    ∀ i ∈ s, f i = g i := by
  classical
  intro i hi
  by_contra hne_i
  have hlt : f i < g i := lt_of_le_of_ne (hle i hi) hne_i
  have hrest_le : ∑ j ∈ s.erase i, f j ≤ ∑ j ∈ s.erase i, g j :=
    Finset.sum_le_sum fun j hj => hle j (Finset.mem_of_mem_erase hj)
  have hrest_ne : ∑ j ∈ s.erase i, g j ≠ ⊤ := by
    intro htop
    apply hne
    rw [← Finset.add_sum_erase s g hi, htop, add_top]
  have hrest_f_ne : ∑ j ∈ s.erase i, f j ≠ ⊤ :=
    ne_top_of_le_ne_top hrest_ne hrest_le
  have hstrict : f i + ∑ j ∈ s.erase i, f j < g i + ∑ j ∈ s.erase i, g j :=
    lt_of_lt_of_le (WithTop.add_lt_add_right hrest_f_ne hlt)
      (add_le_add_right hrest_le (g i))
  rw [Finset.add_sum_erase s f hi, Finset.add_sum_erase s g hi] at hstrict
  exact (ne_of_lt hstrict) hsum

end LengthHelpers

section Presentation

variable {R : Type*} [CommRing R] {σ : R ≃+* R} {p : ℕ}

/-- The raw direct sum `⨁_{i < p - 1} Fil^i M`. -/
abbrev FLModule.presRaw (M : FLModule R σ.toRingHom p) : Type _ :=
  ∀ i : Fin (p - 1), M.fil i.1

/-- The relation submodule of `presRaw M` generated by `ι_i(x) - p • ι_{i+1}(x)` for
`i + 1 < p - 1` and `x ∈ Fil^{i+1} M`. -/
def FLModule.presRel (M : FLModule R σ.toRingHom p) : Submodule R (M.presRaw) :=
  Submodule.span R
    {v : M.presRaw |
      ∃ (i : Fin (p - 1)) (hi : i.1 + 1 < p - 1) (x : M.fil (i.1 + 1)),
        v = Pi.single i ⟨x.1, M.fil_antitone (Nat.le_succ i.1) x.2⟩ -
            p • Pi.single (⟨i.1 + 1, hi⟩ : Fin (p - 1)) x}

/-- The Fontaine–Laffaille presentation module `N(M) = (⨁_{i < p - 1} Fil^i M) / presRel M`. -/
abbrev FLModule.pres (M : FLModule R σ.toRingHom p) : Type _ :=
  M.presRaw ⧸ M.presRel

/-- The canonical evaluation map `Ψ_M : pres M →ₛₗ[σ] M` induced by `v ↦ ∑_i Φ^i(v i)`. -/
def FLModule.presEval (M : FLModule R σ.toRingHom p) :
    M.pres →ₛₗ[σ.toRingHom] M.Carrier :=
  Submodule.liftQ M.presRel
    { toFun := fun v => ∑ i : Fin (p - 1), M.divFrob i.1 (v i)
      map_add' := fun u v => by
        simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        simp only [Pi.smul_apply, map_smulₛₗ, Finset.smul_sum] }
    (by
      unfold FLModule.presRel
      rw [Submodule.span_le]
      rintro v ⟨i, hi, x, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      change ∑ j : Fin (p - 1), M.divFrob j.1
          ((Pi.single i (⟨x.1, M.fil_antitone (Nat.le_succ i.1) x.2⟩ : M.fil i.1) : M.presRaw) j -
            p • (Pi.single (⟨i.1 + 1, hi⟩ : Fin (p - 1)) x : M.presRaw) j) = 0
      simp only [map_sub, map_nsmul, Finset.sum_sub_distrib, ← Finset.smul_sum]
      have h1 : ∑ j : Fin (p - 1), M.divFrob j.1
          ((Pi.single i (⟨x.1, M.fil_antitone (Nat.le_succ i.1) x.2⟩ : M.fil i.1) : M.presRaw) j) =
          M.divFrob i.1 ⟨x.1, M.fil_antitone (Nat.le_succ i.1) x.2⟩ := by
        rw [Finset.sum_eq_single i]
        · rw [Pi.single_eq_same]
        · intro j _ hji; rw [Pi.single_eq_of_ne hji, map_zero]
        · intro h; exact absurd (Finset.mem_univ i) h
      have h2 : ∑ j : Fin (p - 1), M.divFrob j.1
          ((Pi.single (⟨i.1 + 1, hi⟩ : Fin (p - 1)) x : M.presRaw) j) = M.divFrob (i.1 + 1) x := by
        rw [Finset.sum_eq_single ⟨i.1 + 1, hi⟩]
        · rw [Pi.single_eq_same]
        · intro j _ hji; rw [Pi.single_eq_of_ne hji, map_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h1, h2, M.divFrob_succ i.1 x, sub_self])

lemma FLModule.presEval_mk (M : FLModule R σ.toRingHom p) (v : M.presRaw) :
    M.presEval (Submodule.Quotient.mk v) = ∑ i : Fin (p - 1), M.divFrob i.1 (v i) := rfl

lemma FLModule.presEval_surjective (M : FLModule R σ.toRingHom p) :
    Function.Surjective M.presEval := by
  classical
  have : RingHomSurjective σ.toRingHom := ⟨σ.surjective⟩
  intro y
  have hy : y ∈ Submodule.span R (⋃ i : Fin (p - 1), Set.range (M.divFrob i.1)) := by
    rw [M.span_range_divFrob]; trivial
  have hle : Submodule.span R (⋃ i : Fin (p - 1), Set.range (M.divFrob i.1)) ≤
      LinearMap.range M.presEval := by
    rw [Submodule.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, ⟨x, rfl⟩⟩
    refine ⟨Submodule.Quotient.mk (Pi.single i x), ?_⟩
    rw [FLModule.presEval_mk, Finset.sum_eq_single i]
    · rw [Pi.single_eq_same]
    · intro j _ hji; rw [Pi.single_eq_of_ne hji, map_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  exact hle hy

/-- Decreasing filtration on `pres M`: `presFil M r` is the image of `{v | ∀ j < r, v j = 0}`. -/
def FLModule.presFil (M : FLModule R σ.toRingHom p) (r : ℕ) : Submodule R M.pres :=
  Submodule.map M.presRel.mkQ
    { carrier := {v : M.presRaw | ∀ j : Fin (p - 1), j.1 < r → v j = 0}
      add_mem' := fun {u v} hu hv j hj => by simp [hu j hj, hv j hj]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun c v hv j hj => by simp [hv j hj] }

lemma FLModule.presFil_zero (M : FLModule R σ.toRingHom p) : M.presFil 0 = ⊤ := by
  rw [eq_top_iff]
  intro q _
  refine Quotient.inductionOn' q fun v => ?_
  exact ⟨v, fun _ h => absurd h (Nat.not_lt_zero _), rfl⟩

lemma FLModule.presFil_top (M : FLModule R σ.toRingHom p) : M.presFil (p - 1) = ⊥ := by
  rw [eq_bot_iff]
  rintro _ ⟨v, hv, rfl⟩
  have hv0 : v = 0 := funext fun j => hv j j.2
  subst hv0
  exact Submodule.zero_mem _

lemma FLModule.presFil_antitone (M : FLModule R σ.toRingHom p) : Antitone M.presFil := by
  intro a b hab
  apply Submodule.map_mono
  intro v hv j hj
  exact hv j (lt_of_lt_of_le hj hab)

/-- `pres M` as a `FilteredModule R (p - 1)` with filtration `presFil M`. -/
def FLModule.presFiltered (M : FLModule R σ.toRingHom p) : FilteredModule R (p - 1) where
  Carrier := M.pres
  fil := M.presFil
  fil_zero := M.presFil_zero
  fil_top := M.presFil_top
  fil_antitone := M.presFil_antitone

/-- For each `r : Fin (p - 1)`, the canonical surjection `M.gr r → presFiltered.gr r`. -/
def FLModule.presGrSurj (M : FLModule R σ.toRingHom p) (r : Fin (p - 1)) :
    M.gr r.1 →ₗ[R] M.presFiltered.gr r.1 :=
  Submodule.liftQ ((M.fil (r.1 + 1)).submoduleOf (M.fil r.1))
    { toFun := fun x =>
        Submodule.Quotient.mk (⟨(M.presRel.mkQ (Pi.single r x : M.presRaw) : M.presFiltered.Carrier),
          ⟨(Pi.single r x : M.presRaw),
            fun j hj => Pi.single_eq_of_ne (ne_of_lt (Fin.lt_def.mpr hj)) _, rfl⟩⟩ :
            M.presFiltered.fil r.1)
      map_add' := fun x y => by
        rw [← Submodule.Quotient.mk_add]
        apply congrArg Submodule.Quotient.mk
        apply Subtype.ext
        change M.presRel.mkQ (Pi.single r (x + y) : M.presRaw) =
          M.presRel.mkQ (Pi.single r x : M.presRaw) + M.presRel.mkQ (Pi.single r y : M.presRaw)
        rw [← map_add, Pi.single_add]
      map_smul' := fun c x => by
        rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul]
        apply congrArg Submodule.Quotient.mk
        apply Subtype.ext
        change M.presRel.mkQ (Pi.single r (c • x) : M.presRaw) =
          c • M.presRel.mkQ (Pi.single r x : M.presRaw)
        rw [← map_smul, Pi.single_smul] }
    (by
      intro x hx
      rw [LinearMap.mem_ker]
      change Submodule.Quotient.mk (⟨M.presRel.mkQ (Pi.single r x : M.presRaw), _⟩ :
        M.presFiltered.fil r.1) = (0 : M.presFiltered.gr r.1)
      rw [Submodule.Quotient.mk_eq_zero]
      change M.presRel.mkQ (Pi.single r x : M.presRaw) ∈ M.presFil (r.1 + 1)
      by_cases hlt : r.1 + 1 < p - 1
      · let x' : M.fil (r.1 + 1) := ⟨x.1, hx⟩
        have hrel : (Pi.single r x : M.presRaw) -
            p • (Pi.single (⟨r.1 + 1, hlt⟩ : Fin (p - 1)) x' : M.presRaw) ∈ M.presRel :=
          Submodule.subset_span ⟨r, hlt, x', rfl⟩
        have heq : M.presRel.mkQ (Pi.single r x : M.presRaw) =
            M.presRel.mkQ (p • (Pi.single (⟨r.1 + 1, hlt⟩ : Fin (p - 1)) x' : M.presRaw)) := by
          change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
          rw [Submodule.Quotient.eq]; exact hrel
        rw [heq]
        refine ⟨p • (Pi.single (⟨r.1 + 1, hlt⟩ : Fin (p - 1)) x' : M.presRaw), fun j hj => ?_, rfl⟩
        have hne : j ≠ ⟨r.1 + 1, hlt⟩ := fun h => by
          have := congrArg Fin.val h; exact Nat.ne_of_lt hj this
        simp [Pi.single_eq_of_ne hne]
      · have htop : M.fil (r.1 + 1) = ⊥ := M.toFilteredModule.fil_eq_bot_of_ge (by omega)
        have hx1 : x.1 ∈ M.fil (r.1 + 1) := hx
        rw [htop, Submodule.mem_bot] at hx1
        have hx0 : x = 0 := Subtype.ext hx1
        subst hx0
        simp only [Pi.single_zero, map_zero]
        exact Submodule.zero_mem _)

lemma FLModule.presGrSurj_surjective (M : FLModule R σ.toRingHom p) (r : Fin (p - 1)) :
    Function.Surjective (M.presGrSurj r) := by
  classical
  intro q
  refine Quotient.inductionOn' q fun y => ?_
  rcases y.2 with ⟨v, hv, hvy⟩
  refine ⟨Submodule.Quotient.mk (v r), ?_⟩
  change Submodule.Quotient.mk (⟨M.presRel.mkQ (Pi.single r (v r) : M.presRaw), _⟩ :
    M.presFiltered.fil r.1) = Submodule.Quotient.mk y
  rw [Submodule.Quotient.eq]
  have hsub : M.presRel.mkQ (Pi.single r (v r) : M.presRaw) - M.presRel.mkQ v ∈ M.presFil (r.1 + 1) := by
    rw [← map_sub]
    refine ⟨(Pi.single r (v r) : M.presRaw) - v, fun j hj => ?_, rfl⟩
    by_cases hjr : j = r
    · subst hjr; simp only [Pi.sub_apply, Pi.single_eq_same, sub_self]
    · have hlt : j.1 < r.1 := by omega
      simp only [Pi.sub_apply, Pi.single_eq_of_ne hjr, hv j hlt, sub_self]
  have hy : y = ⟨M.presRel.mkQ v, ⟨v, hv, rfl⟩⟩ := Subtype.ext hvy.symm
  subst hy
  exact hsub

/-- **Fontaine–Laffaille Presentation Theorem (`pres M ≃_σ M`):**
For any finite-length FL module `M`, the evaluation map `Ψ_M : pres M →ₛₗ[σ] M` is bijective,
`pres M` has the same length as `M`, and `presGrSurj M r : M.gr r → presFiltered.gr r` is
bijective for every `r : Fin (p - 1)`. -/
theorem FLModule.presEval_bijective (M : FLModule R σ.toRingHom p)
    (hM : IsFiniteLength R M.Carrier) :
    Function.Bijective M.presEval ∧
    Module.length R M.pres = Module.length R M.Carrier ∧
    ∀ r : Fin (p - 1), Function.Bijective (M.presGrSurj r) := by
  have hle_gr : ∀ r : Fin (p - 1),
      Module.length R (M.presFiltered.gr r.1) ≤ Module.length R (M.gr r.1) :=
    fun r => Module.length_le_of_surjective (M.presGrSurj r) (M.presGrSurj_surjective r)
  have hsum_le : Module.length R M.pres ≤ Module.length R M.Carrier := by
    calc Module.length R M.pres
        = ∑ r : Fin (p - 1), Module.length R (M.presFiltered.gr r.1) :=
            M.presFiltered.sum_length_gr.symm
      _ ≤ ∑ r : Fin (p - 1), Module.length R (M.gr r.1) :=
            Finset.sum_le_sum fun r _ => hle_gr r
      _ = Module.length R M.Carrier := M.toFilteredModule.sum_length_gr
  have hge : Module.length R M.Carrier ≤ Module.length R M.pres :=
    length_le_of_semilinear_surjective M.presEval M.presEval_surjective
  have hlen : Module.length R M.pres = Module.length R M.Carrier := le_antisymm hsum_le hge
  have hPresFin : IsFiniteLength R M.pres := isFiniteLength_of_length_le hM hsum_le
  have hbij : Function.Bijective M.presEval :=
    bijective_of_surjective_semilinear_length hPresFin M.presEval M.presEval_surjective hlen
  have hsum_eq : ∑ r : Fin (p - 1), Module.length R (M.presFiltered.gr r.1) =
      ∑ r : Fin (p - 1), Module.length R (M.gr r.1) := by
    rw [M.presFiltered.sum_length_gr, M.toFilteredModule.sum_length_gr]
    exact hlen
  have hne : ∑ r : Fin (p - 1), Module.length R (M.gr r.1) ≠ ⊤ := by
    rw [M.toFilteredModule.sum_length_gr]
    exact Module.length_ne_top_iff.mpr hM
  refine ⟨hbij, hlen, fun r => ?_⟩
  have hlen_r : Module.length R (M.presFiltered.gr r.1) = Module.length R (M.gr r.1) :=
    finset_sum_eq_of_le_enat Finset.univ _ _ (fun j _ => hle_gr j) hsum_eq hne r (Finset.mem_univ r)
  have hgrFin : IsFiniteLength R (M.gr r.1) :=
    isFiniteLength_quotient (isFiniteLength_submodule hM (M.fil r.1)) _
  exact bijective_of_surjective_length hgrFin (M.presGrSurj r) (M.presGrSurj_surjective r) hlen_r.symm

end Presentation

section PReduction

variable {R : Type*} [CommRing R] {σ : R ≃+* R} {p : ℕ}

/-- The submodule `p • S = {p • x | x ∈ S}` of an `R`-module `M`. -/
def pSmulSub (R : Type*) [CommRing R] (p : ℕ) {M : Type*} [AddCommGroup M] [Module R M]
    (S : Submodule R M) : Submodule R M :=
  Submodule.map ((p : R) • LinearMap.id) S

/-- The submodule `pM = {p • x | x ∈ M}` of an `R`-module `M`. -/
abbrev pSmulTop (R : Type*) [CommRing R] (p : ℕ) (M : Type*) [AddCommGroup M] [Module R M] :
    Submodule R M :=
  pSmulSub R p (⊤ : Submodule R M)

lemma mem_pSmulSub {R : Type*} [CommRing R] {p : ℕ} {M : Type*} [AddCommGroup M] [Module R M]
    {S : Submodule R M} {x : M} :
    x ∈ pSmulSub R p S ↔ ∃ y ∈ S, p • y = x := by
  simp only [pSmulSub, Submodule.mem_map, LinearMap.smul_apply, LinearMap.id_apply,
    Nat.cast_smul_eq_nsmul]

lemma mem_pSmulTop {R : Type*} [CommRing R] {p : ℕ} {M : Type*} [AddCommGroup M] [Module R M]
    {x : M} : x ∈ pSmulTop R p M ↔ ∃ y : M, p • y = x := by
  simp only [pSmulTop, mem_pSmulSub, Submodule.mem_top, true_and]

private def FLModule.presModP_fwd (M : FLModule R σ.toRingHom p) :
    (M.pres ⧸ pSmulTop R p M.pres) →ₗ[R]
      (∀ i : Fin (p - 1), M.gr i.1 ⧸ pSmulTop R p (M.gr i.1)) := by
  classical
  let toRaw : M.presRaw →ₗ[R] (∀ i : Fin (p - 1), M.gr i.1 ⧸ pSmulTop R p (M.gr i.1)) :=
    { toFun := fun v i => Submodule.Quotient.mk (Submodule.Quotient.mk (v i))
      map_add' := fun _ _ => funext fun _ => rfl
      map_smul' := fun _ _ => funext fun _ => rfl }
  let toPres : M.pres →ₗ[R] (∀ i : Fin (p - 1), M.gr i.1 ⧸ pSmulTop R p (M.gr i.1)) :=
    Submodule.liftQ M.presRel toRaw (by
      unfold FLModule.presRel
      rw [Submodule.span_le]
      rintro v ⟨i, hi, x, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      funext j
      change Submodule.Quotient.mk (Submodule.Quotient.mk
        ((Pi.single i (⟨x.1, M.fil_antitone (Nat.le_succ i.1) x.2⟩ : M.fil i.1) : M.presRaw) j -
          p • (Pi.single (⟨i.1 + 1, hi⟩ : Fin (p - 1)) x : M.presRaw) j)) = 0
      rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_sub, sub_eq_zero]
      by_cases hji : j = i
      · subst hji
        have hne : j ≠ ⟨j.1 + 1, hi⟩ := fun h => Nat.ne_of_lt (Nat.lt_succ_self j.1) (congrArg Fin.val h)
        rw [Pi.single_eq_same, Pi.single_eq_of_ne hne, smul_zero]
        have h0 : (Submodule.Quotient.mk
            (⟨x.1, M.fil_antitone (Nat.le_succ j.1) x.2⟩ : M.fil j.1) : M.gr j.1) = 0 :=
          (Submodule.Quotient.mk_eq_zero _).mpr x.2
        rw [h0]
        rfl
      · rw [Pi.single_eq_of_ne hji]
        by_cases hji1 : j = ⟨i.1 + 1, hi⟩
        · subst hji1
          rw [Pi.single_eq_same]
          symm
          change (Submodule.Quotient.mk (Submodule.Quotient.mk (p • x) : M.gr (i.1 + 1)) :
            M.gr (i.1 + 1) ⧸ pSmulTop R p (M.gr (i.1 + 1))) = 0
          rw [Submodule.Quotient.mk_eq_zero]
          exact mem_pSmulTop.mpr ⟨Submodule.Quotient.mk x, by rw [Submodule.Quotient.mk_smul]⟩
        · rw [Pi.single_eq_of_ne hji1, smul_zero])
  exact Submodule.liftQ (pSmulTop R p M.pres) toPres (by
    intro q hq
    rw [LinearMap.mem_ker]
    rcases mem_pSmulTop.mp hq with ⟨q', rfl⟩
    rw [map_nsmul]
    funext i
    change p • toPres q' i = 0
    refine Quotient.inductionOn' (toPres q' i) fun y => ?_
    change Submodule.Quotient.mk (p • y) = (0 : M.gr i.1 ⧸ pSmulTop R p (M.gr i.1))
    rw [Submodule.Quotient.mk_eq_zero]
    exact mem_pSmulTop.mpr ⟨y, rfl⟩)

private def FLModule.presModP_invComp0 (M : FLModule R σ.toRingHom p) (i : Fin (p - 1)) :
    M.gr i.1 →ₗ[R] (M.pres ⧸ pSmulTop R p M.pres) := by
  classical
  exact Submodule.liftQ ((M.fil (i.1 + 1)).submoduleOf (M.fil i.1))
    { toFun := fun x =>
        (pSmulTop R p M.pres).mkQ (M.presRel.mkQ (Pi.single i x : M.presRaw))
      map_add' := fun x y => by rw [Pi.single_add, map_add, map_add]
      map_smul' := fun c x => by rw [Pi.single_smul, map_smul, map_smul]; rfl }
    (by
      intro x hx
      rw [LinearMap.mem_ker]
      change Submodule.Quotient.mk (M.presRel.mkQ (Pi.single i x : M.presRaw)) =
        (0 : M.pres ⧸ pSmulTop R p M.pres)
      rw [Submodule.Quotient.mk_eq_zero]
      by_cases hlt : i.1 + 1 < p - 1
      · let x' : M.fil (i.1 + 1) := ⟨x.1, hx⟩
        have hrel : (Pi.single i x : M.presRaw) -
            p • (Pi.single (⟨i.1 + 1, hlt⟩ : Fin (p - 1)) x' : M.presRaw) ∈ M.presRel :=
          Submodule.subset_span ⟨i, hlt, x', rfl⟩
        have heq : M.presRel.mkQ (Pi.single i x : M.presRaw) =
            p • M.presRel.mkQ (Pi.single (⟨i.1 + 1, hlt⟩ : Fin (p - 1)) x' : M.presRaw) := by
          rw [← map_nsmul]
          change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
          rw [Submodule.Quotient.eq]; exact hrel
        rw [heq]
        exact mem_pSmulTop.mpr ⟨_, rfl⟩
      · have htop : M.fil (i.1 + 1) = ⊥ := M.toFilteredModule.fil_eq_bot_of_ge (by omega)
        have hx1 : x.1 ∈ M.fil (i.1 + 1) := hx
        rw [htop, Submodule.mem_bot] at hx1
        have hx0 : x = 0 := Subtype.ext hx1
        subst hx0
        simp only [Pi.single_zero, map_zero]
        exact Submodule.zero_mem _)

private def FLModule.presModP_invComp (M : FLModule R σ.toRingHom p) (i : Fin (p - 1)) :
    (M.gr i.1 ⧸ pSmulTop R p (M.gr i.1)) →ₗ[R] (M.pres ⧸ pSmulTop R p M.pres) :=
  Submodule.liftQ (pSmulTop R p (M.gr i.1)) (M.presModP_invComp0 i) (by
    intro y hy
    rw [LinearMap.mem_ker]
    rcases mem_pSmulTop.mp hy with ⟨y', rfl⟩
    rw [map_nsmul]
    refine Quotient.inductionOn' y' fun x => ?_
    have hval : M.presModP_invComp0 i (Submodule.Quotient.mk x) =
        (pSmulTop R p M.pres).mkQ (M.presRel.mkQ (Pi.single i x : M.presRaw)) := rfl
    change p • M.presModP_invComp0 i (Submodule.Quotient.mk x) = 0
    rw [hval, ← map_nsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact mem_pSmulTop.mpr ⟨M.presRel.mkQ (Pi.single i x : M.presRaw), rfl⟩)

/-- For any `FLModule M`, `pres M / p • pres M ≃ₗ[R] ∀ i : Fin (p - 1), M.gr i / p • M.gr i`. -/
def FLModule.presModP_equiv (M : FLModule R σ.toRingHom p) :
    (M.pres ⧸ pSmulTop R p M.pres) ≃ₗ[R]
      (∀ i : Fin (p - 1), M.gr i.1 ⧸ pSmulTop R p (M.gr i.1)) := by
  classical
  let inv : (∀ i : Fin (p - 1), M.gr i.1 ⧸ pSmulTop R p (M.gr i.1)) →ₗ[R]
      (M.pres ⧸ pSmulTop R p M.pres) :=
    { toFun := fun u => ∑ i : Fin (p - 1), M.presModP_invComp i (u i)
      map_add' := fun u v => by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun c u => by simp only [Pi.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply] }
  refine LinearEquiv.ofBijective M.presModP_fwd ⟨?_, ?_⟩
  · have hinv_fwd : ∀ q, inv (M.presModP_fwd q) = q := by
      intro q
      refine Quotient.inductionOn' q fun y => ?_
      refine Quotient.inductionOn' y fun v => ?_
      change ∑ i : Fin (p - 1),
          (pSmulTop R p M.pres).mkQ (M.presRel.mkQ (Pi.single i (v i) : M.presRaw)) =
        (pSmulTop R p M.pres).mkQ (M.presRel.mkQ v)
      rw [← map_sum (pSmulTop R p M.pres).mkQ, ← map_sum M.presRel.mkQ]
      congr 2
      funext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · rw [Pi.single_eq_same]
      · intro i _ hij; rw [Pi.single_eq_of_ne (Ne.symm hij)]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    intro q₁ q₂ h
    rw [← hinv_fwd q₁, ← hinv_fwd q₂, h]
  · intro u
    refine ⟨inv u, ?_⟩
    funext i
    change M.presModP_fwd (∑ j : Fin (p - 1), M.presModP_invComp j (u j)) i = u i
    rw [map_sum, Finset.sum_apply, Finset.sum_eq_single i]
    · refine Quotient.inductionOn' (u i) fun y => ?_
      refine Quotient.inductionOn' y fun x => ?_
      change Submodule.Quotient.mk (Submodule.Quotient.mk ((Pi.single i x : M.presRaw) i)) =
        Submodule.Quotient.mk (Submodule.Quotient.mk x)
      rw [Pi.single_eq_same]
    · intro j _ hji
      refine Quotient.inductionOn' (u j) fun y => ?_
      refine Quotient.inductionOn' y fun x => ?_
      change Submodule.Quotient.mk (Submodule.Quotient.mk ((Pi.single j x : M.presRaw) i)) = 0
      rw [Pi.single_eq_of_ne (Ne.symm hji)]
      rfl
    · intro hi; exact absurd (Finset.mem_univ i) hi

/-- **Strictness of multiplication by `p` on any finite-length FL module:**
`M.fil i ⊓ pM = p • M.fil i` for all `i : ℕ`. -/
theorem FLModule.fil_inf_pMul (M : FLModule R σ.toRingHom p)
    (hM : IsFiniteLength R M.Carrier) (i : ℕ) :
    M.fil i ⊓ pSmulTop R p M.Carrier = pSmulSub R p (M.fil i) := by
  have hbij := (M.presEval_bijective hM).1
  let eModP : (M.pres ⧸ pSmulTop R p M.pres) →ₛₗ[σ.toRingHom]
      (M.Carrier ⧸ pSmulTop R p M.Carrier) :=
    Submodule.liftQ (pSmulTop R p M.pres) ((pSmulTop R p M.Carrier).mkQ.comp M.presEval) (by
      intro q hq
      rw [LinearMap.mem_ker, LinearMap.comp_apply]
      rcases mem_pSmulTop.mp hq with ⟨q', rfl⟩
      rw [map_nsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact mem_pSmulTop.mpr ⟨M.presEval q', rfl⟩)
  have heModP_bij : Function.Bijective eModP := by
    refine ⟨?_, ?_⟩
    · intro q₁ q₂ h
      refine Quotient.inductionOn₂' q₁ q₂ (fun x y hxy => ?_) h
      change Submodule.Quotient.mk x = Submodule.Quotient.mk y
      rw [Submodule.Quotient.eq]
      have hsub : M.presEval (x - y) ∈ pSmulTop R p M.Carrier := by
        rw [map_sub]
        exact (Submodule.Quotient.eq _).mp hxy
      rcases mem_pSmulTop.mp hsub with ⟨z, hz⟩
      rcases hbij.2 z with ⟨w, rfl⟩
      have hwx : x - y = p • w := hbij.1 (by rw [map_nsmul, hz])
      exact mem_pSmulTop.mpr ⟨w, hwx.symm⟩
    · intro q
      refine Quotient.inductionOn' q fun y => ?_
      rcases hbij.2 y with ⟨x, rfl⟩
      exact ⟨Submodule.Quotient.mk x, rfl⟩
  have hlen_modP : Module.length R (M.Carrier ⧸ pSmulTop R p M.Carrier) =
      ∑ j : Fin (p - 1), Module.length R (M.gr j.1 ⧸ pSmulTop R p (M.gr j.1)) := by
    rw [← length_eq_of_semilinear_bijective eModP heModP_bij,
      LinearEquiv.length_eq M.presModP_equiv,
      length_pi_fin (fun j : Fin (p - 1) => M.gr j.1 ⧸ pSmulTop R p (M.gr j.1))]
  let qM : FilteredModule R (p - 1) :=
    { Carrier := M.Carrier ⧸ pSmulTop R p M.Carrier
      fil := fun j => Submodule.map (pSmulTop R p M.Carrier).mkQ (M.fil j)
      fil_zero := by
        rw [M.fil_zero, Submodule.map_top, LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective _)]
      fil_top := by rw [M.fil_top, Submodule.map_bot]
      fil_antitone := fun _ _ h => Submodule.map_mono (M.fil_antitone h) }
  let projGr (j : ℕ) : (M.gr j ⧸ pSmulTop R p (M.gr j)) →ₗ[R] qM.gr j :=
    Submodule.liftQ (pSmulTop R p (M.gr j))
      (Submodule.liftQ ((M.fil (j + 1)).submoduleOf (M.fil j))
        { toFun := fun x =>
            Submodule.Quotient.mk ⟨Submodule.Quotient.mk x.1, ⟨x.1, x.2, rfl⟩⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
        (by
          intro x hx
          rw [LinearMap.mem_ker]
          change Submodule.Quotient.mk _ = (0 : qM.gr j)
          rw [Submodule.Quotient.mk_eq_zero]
          exact ⟨x.1, hx, rfl⟩))
      (by
        intro y hy
        rw [LinearMap.mem_ker]
        rcases mem_pSmulTop.mp hy with ⟨y', rfl⟩
        rw [map_nsmul]
        refine Quotient.inductionOn' y' fun x => ?_
        change p • Submodule.Quotient.mk ⟨Submodule.Quotient.mk x.1, _⟩ = (0 : qM.gr j)
        have h0 : p • (Submodule.Quotient.mk x.1 : M.Carrier ⧸ pSmulTop R p M.Carrier) = 0 := by
          rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
          exact mem_pSmulTop.mpr ⟨x.1, rfl⟩
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
        change p • (Submodule.Quotient.mk x.1 : M.Carrier ⧸ pSmulTop R p M.Carrier) ∈ qM.fil (j + 1)
        rw [h0]
        exact Submodule.zero_mem _)
  have hprojGr_surj : ∀ j : ℕ, Function.Surjective (projGr j) := by
    intro j z
    refine Quotient.inductionOn' z fun y => ?_
    rcases y.2 with ⟨x, hx, hxy⟩
    refine ⟨Submodule.Quotient.mk (Submodule.Quotient.mk ⟨x, hx⟩), ?_⟩
    apply congrArg Submodule.Quotient.mk
    exact Subtype.ext hxy
  have hle_j : ∀ j : Fin (p - 1),
      Module.length R (qM.gr j.1) ≤ Module.length R (M.gr j.1 ⧸ pSmulTop R p (M.gr j.1)) :=
    fun j => Module.length_le_of_surjective (projGr j.1) (hprojGr_surj j.1)
  have hsum_eq : ∑ j : Fin (p - 1), Module.length R (qM.gr j.1) =
      ∑ j : Fin (p - 1), Module.length R (M.gr j.1 ⧸ pSmulTop R p (M.gr j.1)) := by
    rw [qM.sum_length_gr, hlen_modP]
  have hqMFin : IsFiniteLength R (M.Carrier ⧸ pSmulTop R p M.Carrier) :=
    isFiniteLength_quotient hM _
  have hne : ∑ j : Fin (p - 1), Module.length R (M.gr j.1 ⧸ pSmulTop R p (M.gr j.1)) ≠ ⊤ := by
    rw [← hlen_modP]
    exact Module.length_ne_top_iff.mpr hqMFin
  have hprojGr_bij : ∀ j : Fin (p - 1), Function.Bijective (projGr j.1) := by
    intro j
    have hlen_j := finset_sum_eq_of_le_enat Finset.univ _ _ (fun l _ => hle_j l) hsum_eq hne j
      (Finset.mem_univ j)
    have hgrModFin : IsFiniteLength R (M.gr j.1 ⧸ pSmulTop R p (M.gr j.1)) :=
      isFiniteLength_quotient (isFiniteLength_quotient (isFiniteLength_submodule hM _) _) _
    exact bijective_of_surjective_length hgrModFin (projGr j.1) (hprojGr_surj j.1) hlen_j.symm
  have hdesc : ∀ k : ℕ, k ≤ p - 1 →
      M.fil (p - 1 - k) ⊓ pSmulTop R p M.Carrier ≤ pSmulSub R p (M.fil (p - 1 - k)) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Nat.sub_zero, M.fil_top, bot_inf_eq]
      exact bot_le
    | succ k ih =>
      intro hk
      have hidx : p - 1 - (k + 1) + 1 = p - 1 - k := by omega
      have hlt : p - 1 - (k + 1) < p - 1 := by omega
      let j : Fin (p - 1) := ⟨p - 1 - (k + 1), hlt⟩
      intro x ⟨hx_fil, hx_p⟩
      have h0 : projGr j.1 (Submodule.Quotient.mk (Submodule.Quotient.mk ⟨x, hx_fil⟩)) = 0 := by
        change Submodule.Quotient.mk ⟨Submodule.Quotient.mk x, _⟩ = (0 : qM.gr j.1)
        rw [Submodule.Quotient.mk_eq_zero]
        have hx0 : (Submodule.Quotient.mk x : M.Carrier ⧸ pSmulTop R p M.Carrier) = 0 :=
          (Submodule.Quotient.mk_eq_zero _).mpr hx_p
        change (Submodule.Quotient.mk x : M.Carrier ⧸ pSmulTop R p M.Carrier) ∈ qM.fil (j.1 + 1)
        rw [hx0]
        exact Submodule.zero_mem _
      have hmem0 : (Submodule.Quotient.mk (Submodule.Quotient.mk ⟨x, hx_fil⟩) :
          M.gr j.1 ⧸ pSmulTop R p (M.gr j.1)) = 0 :=
        (hprojGr_bij j).1 (h0.trans (map_zero _).symm)
      rw [Submodule.Quotient.mk_eq_zero] at hmem0
      rcases mem_pSmulTop.mp hmem0 with ⟨y, hy⟩
      refine Quotient.inductionOn' y (fun z hz => ?_) hy
      have hsub_mem : x - p • z.1 ∈ M.fil (j.1 + 1) := by
        have hz' : p • (Submodule.Quotient.mk z : M.gr j.1) = Submodule.Quotient.mk ⟨x, hx_fil⟩ := hz
        have hq : (Submodule.Quotient.mk (⟨x, hx_fil⟩ - p • z) : M.gr j.1) = 0 := by
          rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul, hz', sub_self]
        exact (Submodule.Quotient.mk_eq_zero ((M.fil (j.1 + 1)).submoduleOf (M.fil j.1))).mp hq
      have hsub_p : x - p • z.1 ∈ pSmulTop R p M.Carrier :=
        Submodule.sub_mem _ hx_p (mem_pSmulTop.mpr ⟨z.1, rfl⟩)
      have hsub_in : x - p • z.1 ∈ pSmulSub R p (M.fil (p - 1 - k)) :=
        ih (Nat.le_of_succ_le hk) ⟨hidx ▸ hsub_mem, hsub_p⟩
      have hsub_in' : x - p • z.1 ∈ pSmulSub R p (M.fil j.1) :=
        Submodule.map_mono (M.fil_antitone (by dsimp only [j]; omega)) hsub_in
      have hpz_in : p • z.1 ∈ pSmulSub R p (M.fil j.1) :=
        mem_pSmulSub.mpr ⟨z.1, z.2, rfl⟩
      have hsum := Submodule.add_mem _ hsub_in' hpz_in
      simpa [sub_add_cancel] using hsum
  apply le_antisymm
  · by_cases hi : i ≤ p - 1
    · have heq : p - 1 - (p - 1 - i) = i := by omega
      have h := hdesc (p - 1 - i) (by omega)
      rwa [heq] at h
    · have hbot : M.fil i = ⊥ := M.toFilteredModule.fil_eq_bot_of_ge (by omega)
      rw [hbot, bot_inf_eq]
      exact bot_le
  · refine le_inf ?_ (Submodule.map_mono le_top)
    intro x hx
    rcases mem_pSmulSub.mp hx with ⟨y, hy, rfl⟩
    rw [← Nat.cast_smul_eq_nsmul R]
    exact Submodule.smul_mem _ (p : R) hy

/-- Helper: the induced divided Frobenius on `M / pM`. -/
def FLModule.modPDivFrob (M : FLModule R σ.toRingHom p) (hM : IsFiniteLength R M.Carrier) (i : ℕ) :
    Submodule.map (pSmulTop R p M.Carrier).mkQ (M.fil i) →ₛₗ[σ.toRingHom]
      (M.Carrier ⧸ pSmulTop R p M.Carrier) :=
  let q : M.fil i →ₗ[R] Submodule.map (pSmulTop R p M.Carrier).mkQ (M.fil i) :=
    { toFun := fun x => ⟨Submodule.Quotient.mk x.1, ⟨x.1, x.2, rfl⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hq_surj : Function.Surjective q := by
    rintro ⟨_, ⟨x, hx, rfl⟩⟩; exact ⟨⟨x, hx⟩, rfl⟩
  let qEquiv := LinearEquiv.ofBijective
    (Submodule.liftQ (LinearMap.ker q) q le_rfl)
    ⟨LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl),
     fun y => by rcases hq_surj y with ⟨x, rfl⟩; exact ⟨Submodule.Quotient.mk x, rfl⟩⟩
  let fBar : (M.fil i ⧸ LinearMap.ker q) →ₛₗ[σ.toRingHom]
      (M.Carrier ⧸ pSmulTop R p M.Carrier) :=
    Submodule.liftQ (LinearMap.ker q) ((pSmulTop R p M.Carrier).mkQ.comp (M.divFrob i)) (by
      intro x hx
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      have hx_p : x.1 ∈ pSmulTop R p M.Carrier :=
        (Submodule.Quotient.mk_eq_zero _).mp (congrArg Subtype.val hx)
      have hx_smul : x.1 ∈ pSmulSub R p (M.fil i) := by
        rw [← M.fil_inf_pMul hM i]; exact ⟨x.2, hx_p⟩
      rcases mem_pSmulSub.mp hx_smul with ⟨y, hy, hyx⟩
      have hsub : x = p • (⟨y, hy⟩ : M.fil i) := Subtype.ext hyx.symm
      rw [hsub, map_nsmul]
      exact mem_pSmulTop.mpr ⟨M.divFrob i ⟨y, hy⟩, rfl⟩)
  fBar.comp qEquiv.symm.toLinearMap

lemma FLModule.modPDivFrob_mk (M : FLModule R σ.toRingHom p) (hM : IsFiniteLength R M.Carrier)
    (i : ℕ) (x : M.fil i) :
    M.modPDivFrob hM i ⟨Submodule.Quotient.mk x.1, ⟨x.1, x.2, rfl⟩⟩ =
      Submodule.Quotient.mk (M.divFrob i x) := by
  unfold FLModule.modPDivFrob
  dsimp only
  set q : M.fil i →ₗ[R] Submodule.map (pSmulTop R p M.Carrier).mkQ (M.fil i) :=
    { toFun := fun w => ⟨Submodule.Quotient.mk w.1, ⟨w.1, w.2, rfl⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hq_surj : Function.Surjective q := by
    rintro ⟨_, ⟨w, hw, rfl⟩⟩; exact ⟨⟨w, hw⟩, rfl⟩
  set qEquiv := LinearEquiv.ofBijective
    (Submodule.liftQ (LinearMap.ker q) q le_rfl)
    ⟨LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl),
     fun w => by rcases hq_surj w with ⟨u, rfl⟩; exact ⟨Submodule.Quotient.mk u, rfl⟩⟩
  have hsymm : qEquiv.symm ⟨Submodule.Quotient.mk x.1, ⟨x.1, x.2, rfl⟩⟩ =
      Submodule.Quotient.mk x := by
    apply qEquiv.injective
    rw [LinearEquiv.apply_symm_apply]
    rfl
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, hsymm]
  rfl

/-- The `p`-reduction `M / pM` of a finite-length FL module `M` as a `p`-torsion `FLModule R σ p`. -/
def FLModule.modP (M : FLModule R σ.toRingHom p) (hM : IsFiniteLength R M.Carrier) :
    FLModule R σ.toRingHom p where
  Carrier := M.Carrier ⧸ pSmulTop R p M.Carrier
  fil i := Submodule.map (pSmulTop R p M.Carrier).mkQ (M.fil i)
  fil_zero := by
    rw [M.fil_zero, Submodule.map_top, LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective _)]
  fil_top := by rw [M.fil_top, Submodule.map_bot]
  fil_antitone _ _ h := Submodule.map_mono (M.fil_antitone h)
  divFrob := M.modPDivFrob hM
  divFrob_succ i x := by
    rcases x.2 with ⟨y, hy, hxy⟩
    have hx_eq : x = ⟨Submodule.Quotient.mk y, ⟨y, hy, rfl⟩⟩ := Subtype.ext hxy.symm
    subst hx_eq
    change M.modPDivFrob hM i ⟨Submodule.Quotient.mk y, ⟨y, M.fil_antitone (Nat.le_succ i) hy, rfl⟩⟩ =
      p • M.modPDivFrob hM (i + 1) ⟨Submodule.Quotient.mk y, ⟨y, hy, rfl⟩⟩
    rw [M.modPDivFrob_mk hM i ⟨y, M.fil_antitone (Nat.le_succ i) hy⟩,
      M.modPDivFrob_mk hM (i + 1) ⟨y, hy⟩, M.divFrob_succ i ⟨y, hy⟩, Submodule.Quotient.mk_smul]
  span_range_divFrob := by
    rw [eq_top_iff]
    intro q _
    refine Quotient.inductionOn' q fun y => ?_
    have hy : y ∈ Submodule.span R (⋃ i : Fin (p - 1), Set.range (M.divFrob i.1)) := by
      rw [M.span_range_divFrob]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨_, ⟨i, rfl⟩, ⟨x, rfl⟩⟩
      refine Submodule.subset_span ?_
      refine Set.mem_iUnion.mpr ⟨i, ⟨⟨Submodule.Quotient.mk x.1, ⟨x.1, x.2, rfl⟩⟩, ?_⟩⟩
      exact M.modPDivFrob_mk hM i.1 x
    · exact Submodule.zero_mem _
    · intro a b _ _ ha hb
      change (pSmulTop R p M.Carrier).mkQ (a + b) ∈ _
      rw [map_add]
      exact Submodule.add_mem _ ha hb
    · intro r a _ ha
      change (pSmulTop R p M.Carrier).mkQ (r • a) ∈ _
      rw [map_smul]
      exact Submodule.smul_mem _ r ha

lemma FLModule.modP_p_torsion (M : FLModule R σ.toRingHom p) (hM : IsFiniteLength R M.Carrier)
    (x : (M.modP hM).Carrier) : p • x = 0 := by
  refine Quotient.inductionOn' x fun y => ?_
  change Submodule.Quotient.mk (p • y) = (0 : M.Carrier ⧸ pSmulTop R p M.Carrier)
  rw [Submodule.Quotient.mk_eq_zero]
  exact mem_pSmulTop.mpr ⟨y, rfl⟩

/-- The canonical quotient morphism `M → M / pM` of FL modules. -/
def FLModule.modP_mkQ (M : FLModule R σ.toRingHom p) (hM : IsFiniteLength R M.Carrier) :
    FLModule.Hom M (M.modP hM) where
  toLinearMap := (pSmulTop R p M.Carrier).mkQ
  map_fil _ := le_rfl
  comm_divFrob i x := (M.modPDivFrob_mk hM i x).symm

/-- Multiplication by `p` as an endomorphism of `M : FLModule R σ p`. -/
def FLModule.mulPHom (M : FLModule R σ.toRingHom p) : FLModule.Hom M M where
  toLinearMap := (p : R) • LinearMap.id
  map_fil i := by
    rintro _ ⟨x, hx, rfl⟩
    exact Submodule.smul_mem _ (p : R) hx
  comm_divFrob i x := by
    change (p : R) • M.divFrob i x = M.divFrob i ((p : R) • x)
    rw [map_smulₛₗ, map_natCast]

lemma FLModule.mulPHom_isStrict (M : FLModule R σ.toRingHom p) (hM : IsFiniteLength R M.Carrier)
    (i : ℕ) :
    Submodule.map M.mulPHom.toLinearMap (M.fil i) =
      M.fil i ⊓ LinearMap.range M.mulPHom.toLinearMap := by
  have h1 : Submodule.map M.mulPHom.toLinearMap (M.fil i) = pSmulSub R p (M.fil i) := rfl
  have h2 : LinearMap.range M.mulPHom.toLinearMap = pSmulTop R p M.Carrier := by
    ext y
    simp only [LinearMap.mem_range, FLModule.mulPHom, LinearMap.smul_apply, LinearMap.id_apply,
      mem_pSmulTop, Nat.cast_smul_eq_nsmul]
  rw [h1, h2, M.fil_inf_pMul hM i]

end PReduction

section KerAndImageOfStrict

variable {R : Type*} [CommRing R] {σ : R ≃+* R} {p : ℕ}

/-- Given a strict morphism `u : FLModule.Hom M L`, its image `range u` is an `FLModule R σ p`
with induced filtration `L.fil i ⊓ range u = u(M.fil i)`. -/
def FLModule.rangeOfStrict {M L : FLModule R σ.toRingHom p} (u : FLModule.Hom M L)
    (hu : ∀ i : ℕ, Submodule.map u.toLinearMap (M.fil i) = L.fil i ⊓ LinearMap.range u.toLinearMap) :
    FLModule R σ.toRingHom p where
  Carrier := LinearMap.range u.toLinearMap
  fil i := (L.fil i).submoduleOf (LinearMap.range u.toLinearMap)
  fil_zero := by
    ext y
    change y.1 ∈ L.fil 0 ↔ True
    rw [L.fil_zero]; simp
  fil_top := by
    ext y
    change y.1 ∈ L.fil (p - 1) ↔ y = 0
    rw [L.fil_top, Submodule.mem_bot]
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  fil_antitone _ _ h _ hy := L.fil_antitone h hy
  divFrob i :=
    { toFun := fun y => ⟨L.divFrob i ⟨y.1.1, y.2⟩, by
        have hmem : y.1.1 ∈ Submodule.map u.toLinearMap (M.fil i) := by
          rw [hu i]; exact ⟨y.2, y.1.2⟩
        rcases hmem with ⟨x, hx, hux⟩
        refine ⟨M.divFrob i ⟨x, hx⟩, ?_⟩
        rw [u.comm_divFrob i ⟨x, hx⟩]
        congr 1
        exact Subtype.ext hux⟩
      map_add' := fun x y => Subtype.ext (map_add (L.divFrob i) ⟨x.1.1, x.2⟩ ⟨y.1.1, y.2⟩)
      map_smul' := fun r x => Subtype.ext (map_smulₛₗ (L.divFrob i) r ⟨x.1.1, x.2⟩) }
  divFrob_succ i y := Subtype.ext (L.divFrob_succ i ⟨y.1.1, y.2⟩)
  span_range_divFrob := by
    rw [eq_top_iff]
    rintro ⟨y, ⟨x, rfl⟩⟩ _
    have hx : x ∈ Submodule.span R (⋃ i : Fin (p - 1), Set.range (M.divFrob i.1)) := by
      rw [M.span_range_divFrob]; trivial
    have hmem : ∀ z ∈ Submodule.span R (⋃ i : Fin (p - 1), Set.range (M.divFrob i.1)),
        (⟨u.toLinearMap z, ⟨z, rfl⟩⟩ : LinearMap.range u.toLinearMap) ∈
          Submodule.span R (⋃ i : Fin (p - 1), Set.range (fun w :
            ↥((L.fil i.1).submoduleOf (LinearMap.range u.toLinearMap)) =>
              (⟨L.divFrob i.1 ⟨w.1.1, w.2⟩, by
                have hm : w.1.1 ∈ Submodule.map u.toLinearMap (M.fil i.1) := by
                  rw [hu i.1]; exact ⟨w.2, w.1.2⟩
                rcases hm with ⟨a, ha, hua⟩
                exact ⟨M.divFrob i.1 ⟨a, ha⟩, by rw [u.comm_divFrob]; congr 1; exact Subtype.ext hua⟩⟩ :
                LinearMap.range u.toLinearMap))) := by
      intro z hz
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨_, ⟨i, rfl⟩, ⟨a, rfl⟩⟩
        refine Submodule.subset_span ?_
        refine Set.mem_iUnion.mpr ⟨i, ⟨⟨⟨u.toLinearMap a.1, ⟨a.1, rfl⟩⟩,
          u.map_fil i.1 ⟨a.1, a.2, rfl⟩⟩, ?_⟩⟩
        exact Subtype.ext (u.comm_divFrob i.1 a).symm
      · convert Submodule.zero_mem _
        exact Subtype.ext (map_zero u.toLinearMap)
      · intro a b _ _ ha hb
        convert Submodule.add_mem _ ha hb
        exact Subtype.ext (map_add u.toLinearMap a b)
      · intro r a _ ha
        convert Submodule.smul_mem _ r ha
        exact Subtype.ext (map_smul u.toLinearMap r a)
    exact hmem x hx

/-- The canonical surjection `M → rangeOfStrict u hu`. -/
def FLModule.rangeRestrictOfStrict {M L : FLModule R σ.toRingHom p} (u : FLModule.Hom M L)
    (hu : ∀ i : ℕ, Submodule.map u.toLinearMap (M.fil i) = L.fil i ⊓ LinearMap.range u.toLinearMap) :
    FLModule.Hom M (FLModule.rangeOfStrict u hu) where
  toLinearMap :=
    { toFun := fun x => ⟨u.toLinearMap x, ⟨x, rfl⟩⟩
      map_add' := fun x y => Subtype.ext (map_add u.toLinearMap x y)
      map_smul' := fun r x => Subtype.ext (map_smul u.toLinearMap r x) }
  map_fil i := by
    rintro _ ⟨x, hx, rfl⟩
    exact u.map_fil i ⟨x, hx, rfl⟩
  comm_divFrob i x := Subtype.ext (u.comm_divFrob i x)

/-- Given any strict morphism `u : FLModule.Hom M L` between finite-length FL modules,
its kernel `ker u` is an `FLModule R σ p` with induced filtration `M.fil i ⊓ ker u`. -/
def FLModule.kerOfStrict {M L : FLModule R σ.toRingHom p}
    (hM : IsFiniteLength R M.Carrier) (hL : IsFiniteLength R L.Carrier)
    (u : FLModule.Hom M L)
    (hu : ∀ i : ℕ, Submodule.map u.toLinearMap (M.fil i) = L.fil i ⊓ LinearMap.range u.toLinearMap) :
    FLModule R σ.toRingHom p := by
  classical
  let K : Submodule R M.Carrier := LinearMap.ker u.toLinearMap
  let I := FLModule.rangeOfStrict u hu
  have hIFin : IsFiniteLength R I.Carrier := isFiniteLength_submodule hL (LinearMap.range u.toLinearMap)
  let KFil : FilteredModule R (p - 1) :=
    { Carrier := K
      fil := fun i => (M.fil i).submoduleOf K
      fil_zero := by ext x; change x.1 ∈ M.fil 0 ↔ True; rw [M.fil_zero]; simp
      fil_top := by
        ext x; change x.1 ∈ M.fil (p - 1) ↔ x = 0
        rw [M.fil_top, Submodule.mem_bot]
        exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
      fil_antitone := fun _ _ h _ hx => M.fil_antitone h hx }
  let KdivFrob (i : ℕ) : KFil.fil i →ₛₗ[σ.toRingHom] K :=
    { toFun := fun x => ⟨M.divFrob i ⟨x.1.1, x.2⟩, by
        rw [LinearMap.mem_ker, u.comm_divFrob i ⟨x.1.1, x.2⟩]
        have hx0 : u.toLinearMap x.1.1 = 0 := x.1.2
        have hsub : (⟨u.toLinearMap x.1.1, u.map_fil i ⟨x.1.1, x.2, rfl⟩⟩ : L.fil i) = 0 :=
          Subtype.ext hx0
        rw [hsub, map_zero]⟩
      map_add' := fun x y => Subtype.ext (map_add (M.divFrob i) ⟨x.1.1, x.2⟩ ⟨y.1.1, y.2⟩)
      map_smul' := fun r x => Subtype.ext (map_smulₛₗ (M.divFrob i) r ⟨x.1.1, x.2⟩) }
  let KpresRaw := ∀ i : Fin (p - 1), KFil.fil i.1
  let KpresRel : Submodule R KpresRaw :=
    Submodule.span R
      {v : KpresRaw |
        ∃ (i : Fin (p - 1)) (hi : i.1 + 1 < p - 1) (x : KFil.fil (i.1 + 1)),
          v = Pi.single i ⟨x.1, KFil.fil_antitone (Nat.le_succ i.1) x.2⟩ -
              p • Pi.single (⟨i.1 + 1, hi⟩ : Fin (p - 1)) x}
  let Kpres := KpresRaw ⧸ KpresRel
  let ιPres : Kpres →ₗ[R] M.pres :=
    Submodule.mapQ KpresRel M.presRel
      { toFun := fun v i => ⟨(v i).1.1, (v i).2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      (by
        rw [Submodule.span_le]
        rintro v ⟨i, hi, x, rfl⟩
        refine Submodule.subset_span ⟨i, hi, ⟨x.1.1, x.2⟩, ?_⟩
        funext j
        apply Subtype.ext
        change ((Pi.single i (⟨x.1, KFil.fil_antitone (Nat.le_succ i.1) x.2⟩ : KFil.fil i.1) : KpresRaw) j -
            p • (Pi.single (⟨i.1 + 1, hi⟩ : Fin (p - 1)) x : KpresRaw) j).1.1 =
          ((Pi.single i (⟨x.1.1, M.fil_antitone (Nat.le_succ i.1) x.2⟩ : M.fil i.1) : M.presRaw) j -
            p • (Pi.single (⟨i.1 + 1, hi⟩ : Fin (p - 1)) (⟨x.1.1, x.2⟩ : M.fil (i.1 + 1)) : M.presRaw) j).1
        by_cases hji : j = i
        · subst hji
          have hne : j ≠ ⟨j.1 + 1, hi⟩ := fun h => Nat.ne_of_lt (Nat.lt_succ_self j.1) (congrArg Fin.val h)
          simp only [Pi.single_eq_same, Pi.single_eq_of_ne hne, smul_zero, sub_zero]
        · by_cases hji1 : j = ⟨i.1 + 1, hi⟩
          · subst hji1
            simp only [Pi.single_eq_same, Pi.single_eq_of_ne hji, zero_sub]
            rfl
          · simp only [Pi.single_eq_of_ne hji, Pi.single_eq_of_ne hji1, smul_zero, sub_zero]
            rfl)
  let πPres : M.pres →ₗ[R] I.pres :=
    Submodule.mapQ M.presRel I.presRel
      { toFun := fun v i => ⟨⟨u.toLinearMap (v i).1, ⟨(v i).1, rfl⟩⟩,
          u.map_fil i.1 ⟨(v i).1, (v i).2, rfl⟩⟩
        map_add' := fun _ _ => funext fun _ => Subtype.ext (Subtype.ext (map_add _ _ _))
        map_smul' := fun _ _ => funext fun _ => Subtype.ext (Subtype.ext (map_smul _ _ _)) }
      (by
        unfold FLModule.presRel
        rw [Submodule.span_le]
        rintro v ⟨i, hi, x, rfl⟩
        refine Submodule.subset_span
          ⟨i, hi, ⟨⟨u.toLinearMap x.1, ⟨x.1, rfl⟩⟩, u.map_fil (i.1 + 1) ⟨x.1, x.2, rfl⟩⟩, ?_⟩
        funext j
        apply Subtype.ext; apply Subtype.ext
        change u.toLinearMap (((Pi.single i (⟨x.1, M.fil_antitone (Nat.le_succ i.1) x.2⟩ : M.fil i.1) : M.presRaw) j -
            p • (Pi.single (⟨i.1 + 1, hi⟩ : Fin (p - 1)) x : M.presRaw) j).1) =
          (((Pi.single i (⟨⟨u.toLinearMap x.1, ⟨x.1, rfl⟩⟩,
              I.fil_antitone (Nat.le_succ i.1) (u.map_fil (i.1 + 1) ⟨x.1, x.2, rfl⟩)⟩ : I.fil i.1) : I.presRaw) j -
            p • (Pi.single (⟨i.1 + 1, hi⟩ : Fin (p - 1))
              (⟨⟨u.toLinearMap x.1, ⟨x.1, rfl⟩⟩, u.map_fil (i.1 + 1) ⟨x.1, x.2, rfl⟩⟩ : I.fil (i.1 + 1)) : I.presRaw) j).1).1
        by_cases hji : j = i
        · subst hji
          have hne : j ≠ ⟨j.1 + 1, hi⟩ := fun h => Nat.ne_of_lt (Nat.lt_succ_self j.1) (congrArg Fin.val h)
          simp only [Pi.single_eq_same, Pi.single_eq_of_ne hne, smul_zero, sub_zero]
        · by_cases hji1 : j = ⟨i.1 + 1, hi⟩
          · subst hji1
            simp only [Pi.single_eq_same, Pi.single_eq_of_ne hji, zero_sub]
            change u.toLinearMap (-(p • x.1)) = -(p • u.toLinearMap x.1)
            rw [map_neg, map_nsmul]
          · simp only [Pi.single_eq_of_ne hji, Pi.single_eq_of_ne hji1, smul_zero, sub_zero]
            exact map_zero u.toLinearMap)
  have hπPres_surj : Function.Surjective πPres := by
    intro q
    refine Quotient.inductionOn' q fun w => ?_
    have hex : ∀ i : Fin (p - 1), ∃ x : M.fil i.1, u.toLinearMap x.1 = (w i).1.1 := by
      intro i
      have hmem : (w i).1.1 ∈ Submodule.map u.toLinearMap (M.fil i.1) := by
        rw [hu i.1]; exact ⟨(w i).2, (w i).1.2⟩
      rcases hmem with ⟨x, hx, hux⟩
      exact ⟨⟨x, hx⟩, hux⟩
    choose v hv using hex
    refine ⟨Submodule.Quotient.mk v, ?_⟩
    apply congrArg Submodule.Quotient.mk
    funext i
    exact Subtype.ext (Subtype.ext (hv i))
  have hcomp_zero : ∀ q : Kpres, πPres (ιPres q) = 0 := by
    intro q
    refine Quotient.inductionOn' q fun v => ?_
    change I.presRel.mkQ (fun i : Fin (p - 1) =>
      (⟨⟨u.toLinearMap (v i).1.1, ⟨(v i).1.1, rfl⟩⟩,
        u.map_fil i.1 ⟨(v i).1.1, (v i).2, rfl⟩⟩ : I.fil i.1)) = 0
    have h0 : (fun i : Fin (p - 1) =>
        (⟨⟨u.toLinearMap (v i).1.1, ⟨(v i).1.1, rfl⟩⟩,
          u.map_fil i.1 ⟨(v i).1.1, (v i).2, rfl⟩⟩ : I.fil i.1)) = 0 :=
      funext fun i => Subtype.ext (Subtype.ext (v i).1.2)
    rw [h0, map_zero]
  let KpresFil (r : ℕ) : Submodule R Kpres :=
    Submodule.map KpresRel.mkQ
      { carrier := {v : KpresRaw | ∀ j : Fin (p - 1), j.1 < r → v j = 0}
        add_mem' := fun {a b} ha hb j hj => by change a j + b j = 0; rw [ha j hj, hb j hj, add_zero]
        zero_mem' := fun _ _ => rfl
        smul_mem' := fun c a ha j hj => by change c • a j = 0; rw [ha j hj, smul_zero] }
  let KpresFiltered : FilteredModule R (p - 1) :=
    { Carrier := Kpres
      fil := KpresFil
      fil_zero := by
        rw [eq_top_iff]; intro q _; refine Quotient.inductionOn' q fun v => ?_
        exact ⟨v, fun _ h => absurd h (Nat.not_lt_zero _), rfl⟩
      fil_top := by
        rw [eq_bot_iff]; rintro _ ⟨v, hv, rfl⟩
        have hv0 : v = 0 := funext fun j => hv j j.2
        subst hv0; exact Submodule.zero_mem _
      fil_antitone := fun _ _ hab => Submodule.map_mono fun _ hv j hj => hv j (lt_of_lt_of_le hj hab) }
  have hι_step : ∀ (r : Fin (p - 1)) (q : Kpres),
      q ∈ KpresFil r.1 → ιPres q ∈ M.presFil (r.1 + 1) → q ∈ KpresFil (r.1 + 1) := by
    intro r q hqr hιr1
    rcases hqr with ⟨v, hv, rfl⟩
    have hdiff_M : M.presGrSurj r (Submodule.Quotient.mk ⟨(v r).1.1, (v r).2⟩) = 0 := by
      change Submodule.Quotient.mk (⟨M.presRel.mkQ (Pi.single r ⟨(v r).1.1, (v r).2⟩ : M.presRaw), _⟩ :
        M.presFiltered.fil r.1) = (0 : M.presFiltered.gr r.1)
      rw [Submodule.Quotient.mk_eq_zero]
      change M.presRel.mkQ (Pi.single r ⟨(v r).1.1, (v r).2⟩ : M.presRaw) ∈ M.presFil (r.1 + 1)
      have hsub : M.presRel.mkQ (Pi.single r ⟨(v r).1.1, (v r).2⟩ : M.presRaw) -
          ιPres (KpresRel.mkQ v) ∈ M.presFil (r.1 + 1) := by
        refine ⟨(Pi.single r ⟨(v r).1.1, (v r).2⟩ : M.presRaw) - (fun j => ⟨(v j).1.1, (v j).2⟩),
          fun j hj => ?_, rfl⟩
        by_cases hjr : j = r
        · subst hjr
          change (Pi.single j (⟨(v j).1.1, (v j).2⟩ : M.fil j.1) : M.presRaw) j - ⟨(v j).1.1, (v j).2⟩ = 0
          rw [Pi.single_eq_same, sub_self]
        · have hlt : j.1 < r.1 := by omega
          have hvj : v j = 0 := hv j hlt
          have hvj' : (⟨(v j).1.1, (v j).2⟩ : M.fil j.1) = 0 :=
            Subtype.ext (congrArg (fun z : KFil.fil j.1 => z.1.1) hvj)
          change (Pi.single r (⟨(v r).1.1, (v r).2⟩ : M.fil r.1) : M.presRaw) j - ⟨(v j).1.1, (v j).2⟩ = 0
          rw [Pi.single_eq_of_ne hjr, hvj', sub_self]
      have hsum := Submodule.add_mem (M.presFil (r.1 + 1)) hsub hιr1
      have hEq : M.presRel.mkQ (Pi.single r ⟨(v r).1.1, (v r).2⟩ : M.presRaw) -
          ιPres (KpresRel.mkQ v) + ιPres (KpresRel.mkQ v) =
          M.presRel.mkQ (Pi.single r ⟨(v r).1.1, (v r).2⟩ : M.presRaw) := sub_add_cancel _ _
      rwa [hEq] at hsum
    have hvr0 : (Submodule.Quotient.mk ⟨(v r).1.1, (v r).2⟩ : M.gr r.1) = 0 :=
      ((M.presEval_bijective hM).2.2 r).1 (hdiff_M.trans (map_zero _).symm)
    have hvr_next : (v r).1.1 ∈ M.fil (r.1 + 1) :=
      (Submodule.Quotient.mk_eq_zero ((M.fil (r.1 + 1)).submoduleOf (M.fil r.1))).mp hvr0
    have hsingle : KpresRel.mkQ (Pi.single r (v r) : KpresRaw) ∈ KpresFil (r.1 + 1) := by
      by_cases hlt : r.1 + 1 < p - 1
      · let x' : KFil.fil (r.1 + 1) := ⟨(v r).1, hvr_next⟩
        have hrel : (Pi.single r (v r) : KpresRaw) -
            p • (Pi.single (⟨r.1 + 1, hlt⟩ : Fin (p - 1)) x' : KpresRaw) ∈ KpresRel :=
          Submodule.subset_span ⟨r, hlt, x', rfl⟩
        have heq : KpresRel.mkQ (Pi.single r (v r) : KpresRaw) =
            KpresRel.mkQ (p • (Pi.single (⟨r.1 + 1, hlt⟩ : Fin (p - 1)) x' : KpresRaw)) := by
          change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
          rw [Submodule.Quotient.eq]; exact hrel
        rw [heq]
        refine ⟨p • (Pi.single (⟨r.1 + 1, hlt⟩ : Fin (p - 1)) x' : KpresRaw), fun j hj => ?_, rfl⟩
        have hne : j ≠ ⟨r.1 + 1, hlt⟩ := fun h => by
          have := congrArg Fin.val h; exact Nat.ne_of_lt hj this
        simp [Pi.single_eq_of_ne hne]
      · have htop : M.fil (r.1 + 1) = ⊥ := M.toFilteredModule.fil_eq_bot_of_ge (by omega)
        have h0 : v r = 0 := Subtype.ext (Subtype.ext (by rw [htop, Submodule.mem_bot] at hvr_next; exact hvr_next))
        rw [h0, Pi.single_zero, map_zero]
        exact Submodule.zero_mem _
    have hrem : KpresRel.mkQ (v - (Pi.single r (v r) : KpresRaw)) ∈ KpresFil (r.1 + 1) := by
      refine ⟨v - (Pi.single r (v r) : KpresRaw), fun j hj => ?_, rfl⟩
      by_cases hjr : j = r
      · subst hjr
        change v j - (Pi.single j (v j) : KpresRaw) j = 0
        rw [Pi.single_eq_same, sub_self]
      · have hlt : j.1 < r.1 := by omega
        change v j - (Pi.single r (v r) : KpresRaw) j = 0
        rw [Pi.single_eq_of_ne hjr, hv j hlt, sub_self]
    have hsum := Submodule.add_mem (KpresFil (r.1 + 1)) hrem hsingle
    rw [← map_add, sub_add_cancel] at hsum
    exact hsum
  have hι_inj : Function.Injective ιPres := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro q hq
    have hmem : ∀ r : ℕ, r ≤ p - 1 → q ∈ KpresFil r := by
      intro r
      induction r with
      | zero => intro _; change q ∈ KpresFiltered.fil 0; rw [KpresFiltered.fil_zero]; trivial
      | succ r ih =>
        intro hr
        apply hι_step ⟨r, by omega⟩ q (ih (by omega))
        rw [LinearMap.mem_ker.mp hq]
        exact Submodule.zero_mem _
    have hbot : q ∈ KpresFiltered.fil (p - 1) := hmem (p - 1) le_rfl
    rwa [KpresFiltered.fil_top] at hbot
  have hlen_Kpres : Module.length R Kpres = Module.length R K := by
    have hgr_eq : ∀ r : Fin (p - 1),
        Module.length R (KpresFiltered.gr r.1) = Module.length R (KFil.gr r.1) := by
      intro r
      let s_r : KFil.gr r.1 →ₗ[R] KpresFiltered.gr r.1 :=
        Submodule.liftQ ((KFil.fil (r.1 + 1)).submoduleOf (KFil.fil r.1))
          { toFun := fun x =>
              Submodule.Quotient.mk (⟨(KpresRel.mkQ (Pi.single r x : KpresRaw) : KpresFiltered.Carrier),
                ⟨(Pi.single r x : KpresRaw),
                  fun j hj => Pi.single_eq_of_ne (ne_of_lt (Fin.lt_def.mpr hj)) _, rfl⟩⟩ :
                  KpresFiltered.fil r.1)
            map_add' := fun x y => by
              rw [← Submodule.Quotient.mk_add]
              apply congrArg Submodule.Quotient.mk; apply Subtype.ext
              change KpresRel.mkQ (Pi.single r (x + y) : KpresRaw) =
                KpresRel.mkQ (Pi.single r x : KpresRaw) + KpresRel.mkQ (Pi.single r y : KpresRaw)
              rw [← map_add, Pi.single_add]
            map_smul' := fun c x => by
              rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul]
              apply congrArg Submodule.Quotient.mk; apply Subtype.ext
              change KpresRel.mkQ (Pi.single r (c • x) : KpresRaw) =
                c • KpresRel.mkQ (Pi.single r x : KpresRaw)
              rw [← map_smul, Pi.single_smul] }
          (by
            intro x hx
            rw [LinearMap.mem_ker]
            change Submodule.Quotient.mk (⟨KpresRel.mkQ (Pi.single r x : KpresRaw), _⟩ :
              KpresFiltered.fil r.1) = (0 : KpresFiltered.gr r.1)
            rw [Submodule.Quotient.mk_eq_zero]
            change KpresRel.mkQ (Pi.single r x : KpresRaw) ∈ KpresFil (r.1 + 1)
            by_cases hlt : r.1 + 1 < p - 1
            · let x' : KFil.fil (r.1 + 1) := ⟨x.1, hx⟩
              have hrel : (Pi.single r x : KpresRaw) -
                  p • (Pi.single (⟨r.1 + 1, hlt⟩ : Fin (p - 1)) x' : KpresRaw) ∈ KpresRel :=
                Submodule.subset_span ⟨r, hlt, x', rfl⟩
              have heq : KpresRel.mkQ (Pi.single r x : KpresRaw) =
                  KpresRel.mkQ (p • (Pi.single (⟨r.1 + 1, hlt⟩ : Fin (p - 1)) x' : KpresRaw)) := by
                change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
                rw [Submodule.Quotient.eq]; exact hrel
              rw [heq]
              refine ⟨p • (Pi.single (⟨r.1 + 1, hlt⟩ : Fin (p - 1)) x' : KpresRaw), fun j hj => ?_, rfl⟩
              have hne : j ≠ ⟨r.1 + 1, hlt⟩ := fun h => by
                have := congrArg Fin.val h; exact Nat.ne_of_lt hj this
              simp [Pi.single_eq_of_ne hne]
            · have htop : M.fil (r.1 + 1) = ⊥ := M.toFilteredModule.fil_eq_bot_of_ge (by omega)
              have hx1 : x.1.1 ∈ M.fil (r.1 + 1) := hx
              rw [htop, Submodule.mem_bot] at hx1
              have hx0 : x = 0 := Subtype.ext (Subtype.ext hx1)
              subst hx0; simp only [Pi.single_zero, map_zero]; exact Submodule.zero_mem _)
      have hs_surj : Function.Surjective s_r := by
        intro q
        refine Quotient.inductionOn' q fun y => ?_
        rcases y.2 with ⟨v, hv, hvy⟩
        refine ⟨Submodule.Quotient.mk (v r), ?_⟩
        change Submodule.Quotient.mk (⟨KpresRel.mkQ (Pi.single r (v r) : KpresRaw), _⟩ :
          KpresFiltered.fil r.1) = Submodule.Quotient.mk y
        rw [Submodule.Quotient.eq]
        change KpresRel.mkQ (Pi.single r (v r) : KpresRaw) - (y.1 : Kpres) ∈ KpresFil (r.1 + 1)
        have hvy' : KpresRel.mkQ v = y.1 := hvy
        rw [← hvy', ← map_sub]
        refine ⟨(Pi.single r (v r) : KpresRaw) - v, fun j hj => ?_, rfl⟩
        by_cases hjr : j = r
        · subst hjr
          change (Pi.single j (v j) : KpresRaw) j - v j = 0
          rw [Pi.single_eq_same, sub_self]
        · change (Pi.single r (v r) : KpresRaw) j - v j = 0
          rw [Pi.single_eq_of_ne hjr, hv j (by omega), sub_self]
      have hs_inj : Function.Injective s_r := by
        intro q₁ q₂ h
        refine Quotient.inductionOn₂' q₁ q₂ (fun x y hxy => ?_) h
        have hmem : KpresRel.mkQ (Pi.single r (x - y) : KpresRaw) ∈ KpresFil (r.1 + 1) := by
          rw [Pi.single_sub, map_sub]
          have hxy' : (Submodule.Quotient.mk (⟨KpresRel.mkQ (Pi.single r x : KpresRaw), _⟩ : KpresFiltered.fil r.1) :
              KpresFiltered.gr r.1) =
              Submodule.Quotient.mk (⟨KpresRel.mkQ (Pi.single r y : KpresRaw), _⟩ : KpresFiltered.fil r.1) := hxy
          exact (Submodule.Quotient.eq ((KpresFiltered.fil (r.1 + 1)).submoduleOf (KpresFiltered.fil r.1))).mp hxy'
        have hmemM : ιPres (KpresRel.mkQ (Pi.single r (x - y) : KpresRaw)) ∈ M.presFil (r.1 + 1) := by
          rcases hmem with ⟨v, hv, hvq⟩
          have hrel : (Pi.single r (x - y) : KpresRaw) - v ∈ KpresRel :=
            (Submodule.Quotient.eq _).mp hvq.symm
          have hιeq : ιPres (KpresRel.mkQ (Pi.single r (x - y) : KpresRaw)) =
              ιPres (KpresRel.mkQ v) := by
            rw [← sub_eq_zero, ← map_sub, ← map_sub]
            have h0 : KpresRel.mkQ ((Pi.single r (x - y) : KpresRaw) - v) = 0 :=
              (Submodule.Quotient.mk_eq_zero _).mpr hrel
            rw [h0, map_zero]
          rw [hιeq]
          refine ⟨fun j => ⟨(v j).1.1, (v j).2⟩, fun j hj => ?_, rfl⟩
          have hvj : v j = 0 := hv j hj
          exact Subtype.ext (congrArg (fun z : KFil.fil j.1 => z.1.1) hvj)
        have h0M : M.presGrSurj r (Submodule.Quotient.mk ⟨(x - y).1.1, (x - y).2⟩) = 0 := by
          change Submodule.Quotient.mk (⟨M.presRel.mkQ (Pi.single r ⟨(x - y).1.1, (x - y).2⟩ : M.presRaw), _⟩ :
            M.presFiltered.fil r.1) = (0 : M.presFiltered.gr r.1)
          rw [Submodule.Quotient.mk_eq_zero]
          change M.presRel.mkQ (Pi.single r ⟨(x - y).1.1, (x - y).2⟩ : M.presRaw) ∈ M.presFil (r.1 + 1)
          convert hmemM using 1
          apply congrArg M.presRel.mkQ
          funext j
          by_cases hjr : j = r
          · subst hjr
            change (Pi.single j (⟨(x - y).1.1, (x - y).2⟩ : M.fil j.1) : M.presRaw) j =
              ⟨((Pi.single j (x - y) : KpresRaw) j).1.1, _⟩
            simp only [Pi.single_eq_same]
          · change (Pi.single r (⟨(x - y).1.1, (x - y).2⟩ : M.fil r.1) : M.presRaw) j =
              ⟨((Pi.single r (x - y) : KpresRaw) j).1.1, _⟩
            rw [Pi.single_eq_of_ne hjr, Pi.single_eq_of_ne hjr]
            rfl
        have h0gr : (Submodule.Quotient.mk ⟨(x - y).1.1, (x - y).2⟩ : M.gr r.1) = 0 :=
          ((M.presEval_bijective hM).2.2 r).1 (h0M.trans (map_zero _).symm)
        change Submodule.Quotient.mk x = Submodule.Quotient.mk y
        rw [Submodule.Quotient.eq]
        exact (Submodule.Quotient.mk_eq_zero ((M.fil (r.1 + 1)).submoduleOf (M.fil r.1))).mp h0gr
      exact (LinearEquiv.length_eq (LinearEquiv.ofBijective s_r ⟨hs_inj, hs_surj⟩)).symm
    rw [← KpresFiltered.sum_length_gr, ← KFil.sum_length_gr]
    exact Finset.sum_congr rfl fun r _ => hgr_eq r
  let ιKer : Kpres →ₗ[R] LinearMap.ker πPres :=
    LinearMap.codRestrict (LinearMap.ker πPres) ιPres hcomp_zero
  have hιKer_inj : Function.Injective ιKer := fun a b h => hι_inj (congrArg Subtype.val h)
  have hlen_kerπ : Module.length R (LinearMap.ker πPres) = Module.length R K := by
    have h1 := Module.length_eq_add_of_exact (LinearMap.ker πPres).subtype πPres
      (LinearMap.ker πPres).injective_subtype hπPres_surj
      (fun x => by simp [LinearMap.mem_ker])
    have h2 := Module.length_eq_add_of_exact K.subtype u.toLinearMap.rangeRestrict
      K.injective_subtype (fun ⟨_, ⟨x, rfl⟩⟩ => ⟨x, rfl⟩)
      (fun x => by
        change u.toLinearMap.rangeRestrict x = 0 ↔ ∃ y : K, y.1 = x
        simp [K, Subtype.ext_iff])
    rw [(M.presEval_bijective hM).2.1, (I.presEval_bijective hIFin).2.1] at h1
    have hne : Module.length R I.Carrier ≠ ⊤ := Module.length_ne_top_iff.mpr hIFin
    change Module.length R M.Carrier = Module.length R K + Module.length R I.Carrier at h2
    rw [h2] at h1
    exact enat_add_right_cancel hne h1.symm
  have hPresFin : IsFiniteLength R M.pres :=
    Module.length_ne_top_iff.mp ((M.presEval_bijective hM).2.1 ▸ Module.length_ne_top_iff.mpr hM)
  have hKerπFin : IsFiniteLength R (LinearMap.ker πPres) := isFiniteLength_submodule hPresFin _
  have hιKer_bij : Function.Bijective ιKer :=
    bijective_of_injective_length hKerπFin ιKer hιKer_inj (hlen_Kpres.trans hlen_kerπ.symm)
  exact
    { toFilteredModule := KFil
      divFrob := KdivFrob
      divFrob_succ := fun i x => Subtype.ext (M.divFrob_succ i ⟨x.1.1, x.2⟩)
      span_range_divFrob := by
        rw [eq_top_iff]
        intro x _
        rcases (M.presEval_bijective hM).1.2 x.1 with ⟨qM, hqM⟩
        have hcomm_eval : ∀ z : M.pres,
            (I.presEval (πPres z)).1 = u.toLinearMap (M.presEval z) := by
          intro z
          refine Quotient.inductionOn' z fun v => ?_
          let w : I.presRaw := fun i =>
            ⟨⟨u.toLinearMap (v i).1, ⟨(v i).1, rfl⟩⟩,
              u.map_fil i.1 ⟨(v i).1, (v i).2, rfl⟩⟩
          change (I.presEval (Submodule.Quotient.mk w)).1 =
            u.toLinearMap (M.presEval (Submodule.Quotient.mk v))
          rw [FLModule.presEval_mk, FLModule.presEval_mk, map_sum]
          let subI : I.Carrier →ₗ[R] L.Carrier := (LinearMap.range u.toLinearMap).subtype
          change subI (∑ i : Fin (p - 1), I.divFrob i.1 (w i)) = _
          rw [map_sum]
          exact Finset.sum_congr rfl fun i _ => (u.comm_divFrob i.1 (v i)).symm
        have hπqM : πPres qM = 0 := by
          apply (I.presEval_bijective hIFin).1.1
          rw [map_zero]
          apply Subtype.ext
          rw [hcomm_eval qM, hqM]
          exact x.2
        rcases hιKer_bij.2 ⟨qM, hπqM⟩ with ⟨qK, hqK⟩
        refine Quotient.inductionOn' qK (fun v hv => ?_) hqK
        have hιv : ιPres (Submodule.Quotient.mk v) = qM := congrArg Subtype.val hv
        have hx_eq : x = ∑ i : Fin (p - 1), KdivFrob i.1 (v i) := by
          apply Subtype.ext
          rw [← hqM, ← hιv]
          change ∑ i : Fin (p - 1), M.divFrob i.1 ⟨(v i).1.1, (v i).2⟩ =
            (∑ i : Fin (p - 1), KdivFrob i.1 (v i)).1
          rw [AddSubmonoidClass.coe_finsetSum]
          rfl
        rw [hx_eq]
        exact Submodule.sum_mem _ fun i _ =>
          Submodule.subset_span (Set.mem_iUnion.mpr ⟨i, ⟨v i, rfl⟩⟩) }

/-- The `p`-torsion FL submodule `N[p] = ker(p : N → N)` of a finite-length FL module `N`. -/
def FLModule.pTors (N : FLModule R σ.toRingHom p) (hN : IsFiniteLength R N.Carrier) :
    FLModule R σ.toRingHom p :=
  FLModule.kerOfStrict hN hN N.mulPHom (N.mulPHom_isStrict hN)

/-- The `p`-image FL submodule `pN = range(p : N → N)` of a finite-length FL module `N`. -/
def FLModule.pMul (N : FLModule R σ.toRingHom p) (hN : IsFiniteLength R N.Carrier) :
    FLModule R σ.toRingHom p :=
  FLModule.rangeOfStrict N.mulPHom (N.mulPHom_isStrict hN)

end KerAndImageOfStrict

section StrictnessPn

variable {R : Type*} [CommRing R] {σ : R ≃+* R} {p : ℕ}
variable [hMax : (Ideal.span {(p : R)}).IsMaximal]

/-- The residue field `k = R ⧸ (p)`. -/
abbrev ResidueField (R : Type*) [CommRing R] (p : ℕ) :=
  R ⧸ Ideal.span {(p : R)}

instance instFieldResidueField : Field (ResidueField R p) :=
  Ideal.Quotient.field (Ideal.span {(p : R)})

/-- The induced Frobenius automorphism `σ̄ : (R ⧸ (p)) ≃+* (R ⧸ (p))`. -/
def residueFrob (R : Type*) [CommRing R] (σ : R ≃+* R) (p : ℕ) :
    ResidueField R p ≃+* ResidueField R p :=
  Ideal.quotientEquiv (Ideal.span {(p : R)}) (Ideal.span {(p : R)}) σ (by
    rw [Ideal.map_span, Set.image_singleton, map_natCast])

/-- Wrapper structure equipping a `p`-torsion `R`-module `V` with its `R ⧸ (p)`-module structure. -/
structure OverResidue (R : Type*) [CommRing R] (p : ℕ) (V : Type*) where
  val : V

instance {V : Type*} [AddCommGroup V] : AddCommGroup (OverResidue R p V) :=
  let e : OverResidue R p V ≃ V := ⟨OverResidue.val, OverResidue.mk, fun _ => rfl, fun _ => rfl⟩
  e.addCommGroup

/-- Scalar multiplication of `R ⧸ (p)` on a `p`-torsion `R`-module `V`. -/
@[instance_reducible]
def moduleOverResidue {V : Type*} [AddCommGroup V] [Module R V] (hpV : ∀ x : V, p • x = 0) :
    Module (ResidueField R p) (OverResidue R p V) where
  smul r x := ⟨Quotient.liftOn' r (fun a : R => a • x.val) (by
    intro a b hab
    have hmem : a - b ∈ Ideal.span {(p : R)} :=
      (Submodule.quotientRel_def (Ideal.span {(p : R)})).mp hab
    rw [Ideal.mem_span_singleton] at hmem
    rcases hmem with ⟨c, hc⟩
    have hab' : a = b + (p : R) * c := by
      have := eq_add_of_sub_eq hc
      simpa [add_comm] using this
    rw [hab', add_smul, mul_smul, Nat.cast_smul_eq_nsmul R p (c • x.val), hpV, add_zero])⟩
  one_smul x := congrArg OverResidue.mk (one_smul R x.val)
  mul_smul r s x :=
    Quotient.inductionOn₂' r s fun a b => congrArg OverResidue.mk (mul_smul a b x.val)
  smul_zero r :=
    Quotient.inductionOn' r fun a => congrArg OverResidue.mk (smul_zero a)
  smul_add r x y :=
    Quotient.inductionOn' r fun a => congrArg OverResidue.mk (smul_add a x.val y.val)
  add_smul r s x :=
    Quotient.inductionOn₂' r s fun a b => congrArg OverResidue.mk (add_smul a b x.val)
  zero_smul x := congrArg OverResidue.mk (zero_smul R x.val)

omit hMax in
lemma moduleFinite_overResidue {V : Type*} [AddCommGroup V] [Module R V]
    (hpV : ∀ x : V, p • x = 0) (hV : IsFiniteLength R V) :
    letI : Module (ResidueField R p) (OverResidue R p V) := moduleOverResidue hpV
    Module.Finite (ResidueField R p) (OverResidue R p V) := by
  let : Module (ResidueField R p) (OverResidue R p V) := moduleOverResidue hpV
  have hlen : Module.length (ResidueField R p) (OverResidue R p V) = Module.length R V := by
    apply length_eq_of_orderIso
    refine
      { toFun := fun S =>
          { carrier := {x : V | (⟨x⟩ : OverResidue R p V) ∈ S}
            add_mem' := fun hx hy => S.add_mem hx hy
            zero_mem' := S.zero_mem
            smul_mem' := fun r x hx => S.smul_mem (Ideal.Quotient.mk _ r) hx }
        invFun := fun S =>
          { carrier := {x : OverResidue R p V | x.val ∈ S}
            add_mem' := fun hx hy => S.add_mem hx hy
            zero_mem' := S.zero_mem
            smul_mem' := fun r x hx =>
              Quotient.inductionOn' r (fun a => S.smul_mem a hx) }
        left_inv := fun S => by ext ⟨x⟩; rfl
        right_inv := fun S => by ext x; rfl
        map_rel_iff' := fun {S T} =>
          ⟨fun h ⟨x⟩ hx => h hx, fun h x hx => h hx⟩ }
  have hfin : IsFiniteLength (ResidueField R p) (OverResidue R p V) :=
    Module.length_ne_top_iff.mp (hlen ▸ Module.length_ne_top_iff.mpr hV)
  have hnoeth : IsNoetherian (ResidueField R p) (OverResidue R p V) :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp hfin).1
  have htop : Module.Finite (ResidueField R p) (⊤ : Submodule (ResidueField R p) (OverResidue R p V)) :=
    Module.Finite.iff_fg.mpr (hnoeth.noetherian ⊤)
  exact Module.Finite.equiv Submodule.topEquiv

/-- View a `p`-torsion `FLModule R σ p` as a `FLModule (R ⧸ (p)) σ̄ p` over the residue field. -/
def FLModule.toResidueField (M : FLModule R σ.toRingHom p) (hpM : ∀ x : M.Carrier, p • x = 0) :
    FLModule (ResidueField R p) (residueFrob R σ p).toRingHom p :=
  letI : Module (ResidueField R p) (OverResidue R p M.Carrier) := moduleOverResidue hpM
  { Carrier := OverResidue R p M.Carrier
    fil := fun i =>
      { carrier := {x : OverResidue R p M.Carrier | x.val ∈ M.fil i}
        add_mem' := fun hx hy => (M.fil i).add_mem hx hy
        zero_mem' := (M.fil i).zero_mem
        smul_mem' := fun r x hx => Quotient.inductionOn' r fun a => (M.fil i).smul_mem a hx }
    fil_zero := by
      ext ⟨x⟩
      change x ∈ M.fil 0 ↔ True
      rw [M.fil_zero]; simp
    fil_top := by
      ext ⟨x⟩
      change x ∈ M.fil (p - 1) ↔ (⟨x⟩ : OverResidue R p M.Carrier) = ⟨0⟩
      rw [M.fil_top, Submodule.mem_bot]
      exact ⟨fun h => congrArg OverResidue.mk h, fun h => congrArg OverResidue.val h⟩
    fil_antitone := fun _ _ h _ hx => M.fil_antitone h hx
    divFrob := fun i =>
      { toFun := fun x => ⟨M.divFrob i ⟨x.1.val, x.2⟩⟩
        map_add' := fun x y => congrArg OverResidue.mk (map_add (M.divFrob i) ⟨x.1.val, x.2⟩ ⟨y.1.val, y.2⟩)
        map_smul' := fun r x =>
          Quotient.inductionOn' r fun a =>
            congrArg OverResidue.mk (map_smulₛₗ (M.divFrob i) a ⟨x.1.val, x.2⟩) }
    divFrob_succ := fun i x => congrArg OverResidue.mk (M.divFrob_succ i ⟨x.1.val, x.2⟩)
    span_range_divFrob := by
      rw [eq_top_iff]
      rintro ⟨x⟩ _
      have hx : x ∈ Submodule.span R (⋃ i : Fin (p - 1), Set.range (M.divFrob i.1)) := by
        rw [M.span_range_divFrob]; trivial
      have hmem : ∀ z ∈ Submodule.span R (⋃ i : Fin (p - 1), Set.range (M.divFrob i.1)),
          (⟨z⟩ : OverResidue R p M.Carrier) ∈ Submodule.span (ResidueField R p)
            (⋃ i : Fin (p - 1), Set.range (fun w :
              ↥({ carrier := {y : OverResidue R p M.Carrier | y.val ∈ M.fil i.1}
                  add_mem' := fun hx hy => (M.fil i.1).add_mem hx hy
                  zero_mem' := (M.fil i.1).zero_mem
                  smul_mem' := fun r y hy => Quotient.inductionOn' r fun a => (M.fil i.1).smul_mem a hy } :
                Submodule (ResidueField R p) (OverResidue R p M.Carrier)) =>
              (⟨M.divFrob i.1 ⟨w.1.val, w.2⟩⟩ : OverResidue R p M.Carrier))) := by
        intro z hz
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
        · rintro _ ⟨_, ⟨i, rfl⟩, ⟨y, rfl⟩⟩
          exact Submodule.subset_span (Set.mem_iUnion.mpr ⟨i, ⟨⟨⟨y.1⟩, y.2⟩, rfl⟩⟩)
        · exact Submodule.zero_mem _
        · intro a b _ _ ha hb; exact Submodule.add_mem _ ha hb
        · intro r a _ ha
          exact Submodule.smul_mem _ (Ideal.Quotient.mk (Ideal.span {(p : R)}) r) ha
      exact hmem x hx }

/-- Base case (`n = 1`): every morphism `f : FLModule.Hom M N` of finite-length FL modules
where `N` is `p`-torsion (`p • N = 0`) is strict, by factoring through `M.modP` and
applying `FLModule.Hom.isStrict_of_p_torsion` from `StrictnessFL.lean`. -/
theorem FLModule.Hom.isStrict_of_p_torsion_target {M N : FLModule R σ.toRingHom p}
    (hM : IsFiniteLength R M.Carrier) (hN : IsFiniteLength R N.Carrier)
    (hpN : ∀ y : N.Carrier, p • y = 0)
    (f : FLModule.Hom M N) (i : ℕ) :
    Submodule.map f.toLinearMap (M.fil i) = N.fil i ⊓ LinearMap.range f.toLinearMap := by
  let fBarLin : (M.modP hM).Carrier →ₗ[R] N.Carrier :=
    Submodule.liftQ (pSmulTop R p M.Carrier) f.toLinearMap (by
      intro x hx
      rw [LinearMap.mem_ker]
      rcases mem_pSmulTop.mp hx with ⟨y, rfl⟩
      rw [map_nsmul, hpN])
  let fBar : FLModule.Hom (M.modP hM) N :=
    { toLinearMap := fBarLin
      map_fil := fun j => by
        rintro _ ⟨q, ⟨x, hx, rfl⟩, rfl⟩
        exact f.map_fil j ⟨x, hx, rfl⟩
      comm_divFrob := fun j q => by
        rcases q.2 with ⟨x, hx, hxq⟩
        have hq_eq : q = ⟨Submodule.Quotient.mk x, ⟨x, hx, rfl⟩⟩ := Subtype.ext hxq.symm
        subst hq_eq
        have hcomm := (M.modP_mkQ hM).comm_divFrob j ⟨x, hx⟩
        change fBarLin ((M.modP hM).divFrob j ⟨Submodule.Quotient.mk x, _⟩) =
          N.divFrob j ⟨f.toLinearMap x, _⟩
        have hsub : (M.modP hM).divFrob j ⟨Submodule.Quotient.mk x, ⟨x, hx, rfl⟩⟩ =
            Submodule.Quotient.mk (M.divFrob j ⟨x, hx⟩) := hcomm.symm
        rw [hsub]
        exact f.comm_divFrob j ⟨x, hx⟩ }
  let M' := (M.modP hM).toResidueField (M.modP_p_torsion hM)
  let N' := N.toResidueField hpN
  have hModPFin : IsFiniteLength R (M.modP hM).Carrier := isFiniteLength_quotient hM _
  have hFinM' : Module.Finite (ResidueField R p) M'.Carrier :=
    moduleFinite_overResidue (M.modP_p_torsion hM) hModPFin
  have hFinN' : Module.Finite (ResidueField R p) N'.Carrier :=
    moduleFinite_overResidue hpN hN
  let fBar' : FLModule.Hom M' N' :=
    { toLinearMap :=
        { toFun := fun x => ⟨fBar.toLinearMap x.val⟩
          map_add' := fun x y => congrArg OverResidue.mk (fBar.toLinearMap.map_add' x.val y.val)
          map_smul' := fun r x =>
            Quotient.inductionOn' r fun a =>
              congrArg OverResidue.mk (fBar.toLinearMap.map_smul' a x.val) }
      map_fil := fun j => by
        rintro _ ⟨q, hq, rfl⟩
        exact fBar.map_fil j ⟨q.val, hq, rfl⟩
      comm_divFrob := fun j q => congrArg OverResidue.mk (fBar.comm_divFrob j ⟨q.1.val, q.2⟩) }
  have hpM' : ∀ x : M'.Carrier, p • x = 0 := fun ⟨x⟩ =>
    congrArg OverResidue.mk (M.modP_p_torsion hM x)
  have hpN' : ∀ y : N'.Carrier, p • y = 0 := fun ⟨y⟩ =>
    congrArg OverResidue.mk (hpN y)
  have hstrict := @FLModule.Hom.isStrict_of_p_torsion (ResidueField R p) _ (residueFrob R σ p) p
    M' N' hpM' hpN' hFinM' hFinN' fBar' i
  apply le_antisymm
  · exact le_inf (f.map_fil i) (by rintro _ ⟨x, _, rfl⟩; exact ⟨x, rfl⟩)
  · intro y ⟨hyN, ⟨x, hfx⟩⟩
    have hy_in : (⟨y⟩ : N'.Carrier) ∈ N'.fil i ⊓ LinearMap.range fBar'.toLinearMap :=
      ⟨hyN, ⟨⟨Submodule.Quotient.mk x⟩, congrArg OverResidue.mk hfx⟩⟩
    rw [← hstrict] at hy_in
    rcases hy_in with ⟨⟨q⟩, hq, hfq⟩
    rcases hq with ⟨x', hx', rfl⟩
    exact ⟨x', hx', congrArg OverResidue.val hfq⟩

/-- **Fontaine–Laffaille (1982), Proposition 1.8 (General `p^n`-Torsion Strictness):**
Let `(R, σ, p)` be a commutative ring with automorphism `σ : R ≃+* R` such that
`Ideal.span {(p : R)}` is maximal (so `R ⧸ (p)` is a field, e.g. `W(k)` or `W(k)/p^n`).
Then every morphism `f : FLModule.Hom M N` of finite-length Fontaine–Laffaille modules
with `p^n • N = 0` is strict:
`Submodule.map f.toLinearMap (M.fil i) = N.fil i ⊓ LinearMap.range f.toLinearMap` for all `i : ℕ`. -/
theorem FLModule.Hom.isStrict_of_pn_torsion :
    ∀ (n : ℕ) {M N : FLModule R σ.toRingHom p}
      (_hM : IsFiniteLength R M.Carrier) (_hN : IsFiniteLength R N.Carrier),
      (∀ y : N.Carrier, p ^ n • y = 0) →
      ∀ (f : FLModule.Hom M N) (i : ℕ),
        Submodule.map f.toLinearMap (M.fil i) = N.fil i ⊓ LinearMap.range f.toLinearMap
  | 0, M, N, _, _, h0, f, i => by
    apply le_antisymm
    · exact le_inf (f.map_fil i) (by rintro _ ⟨x, _, rfl⟩; exact ⟨x, rfl⟩)
    · intro y _
      have hy0 : y = 0 := by simpa using h0 y
      subst hy0
      exact Submodule.zero_mem _
  | 1, M, N, hM, hN, h1, f, i => by
    have hpN : ∀ y : N.Carrier, p • y = 0 := fun y => by simpa using h1 y
    exact FLModule.Hom.isStrict_of_p_torsion_target hM hN hpN f i
  | n + 2, M, N, hM, hN, hpn, f, i => by
    let π : FLModule.Hom N (N.pMul hN) :=
      FLModule.rangeRestrictOfStrict N.mulPHom (N.mulPHom_isStrict hN)
    have hpMulFin : IsFiniteLength R (N.pMul hN).Carrier := isFiniteLength_submodule hN _
    have hpMul_tors : ∀ z : (N.pMul hN).Carrier, p ^ (n + 1) • z = 0 := by
      rintro ⟨_, ⟨y, rfl⟩⟩
      apply Subtype.ext
      change p ^ (n + 1) • ((p : R) • y) = 0
      rw [Nat.cast_smul_eq_nsmul R, ← mul_nsmul', ← pow_succ]
      exact hpn y
    let u : FLModule.Hom M (N.pMul hN) := FLModule.Hom.comp π f
    have hu_strict : ∀ j : ℕ,
        Submodule.map u.toLinearMap (M.fil j) =
          (N.pMul hN).fil j ⊓ LinearMap.range u.toLinearMap :=
      fun j => FLModule.Hom.isStrict_of_pn_torsion (n + 1) hM hpMulFin hpMul_tors u j
    let K := FLModule.kerOfStrict hM hpMulFin u hu_strict
    have hKFin : IsFiniteLength R K.Carrier := isFiniteLength_submodule hM _
    have hpTorsFin : IsFiniteLength R (N.pTors hN).Carrier := isFiniteLength_submodule hN _
    let fK : FLModule.Hom K (N.pTors hN) :=
      { toLinearMap :=
          { toFun := fun x => ⟨f.toLinearMap x.1, by
              change (p : R) • f.toLinearMap x.1 = 0
              have hx0 : u.toLinearMap x.1 = 0 := x.2
              exact congrArg Subtype.val hx0⟩
            map_add' := fun _ _ => Subtype.ext (map_add f.toLinearMap _ _)
            map_smul' := fun _ _ => Subtype.ext (map_smul f.toLinearMap _ _) }
        map_fil := fun j => by
          rintro _ ⟨x, hx, rfl⟩
          exact f.map_fil j ⟨x.1, hx, rfl⟩
        comm_divFrob := fun j x => Subtype.ext (f.comm_divFrob j ⟨x.1.1, x.2⟩) }
    have hpTors : ∀ z : (N.pTors hN).Carrier, p • z = 0 := by
      intro z
      apply Subtype.ext
      change p • z.1 = 0
      rw [← Nat.cast_smul_eq_nsmul R]
      exact z.2
    have hfK_strict := FLModule.Hom.isStrict_of_p_torsion_target hKFin hpTorsFin hpTors fK i
    apply le_antisymm
    · exact le_inf (f.map_fil i) (by rintro _ ⟨x, _, rfl⟩; exact ⟨x, rfl⟩)
    · intro y ⟨hyN, ⟨x, hfx⟩⟩
      have huy : π.toLinearMap y ∈ (N.pMul hN).fil i ⊓ LinearMap.range u.toLinearMap :=
        ⟨π.map_fil i ⟨y, hyN, rfl⟩,
          ⟨x, by change π.toLinearMap (f.toLinearMap x) = _; rw [hfx]⟩⟩
      rw [← hu_strict i] at huy
      rcases huy with ⟨x₁, hx₁_fil, hux₁⟩
      have hdiff_ker : x - x₁ ∈ LinearMap.ker u.toLinearMap := by
        rw [LinearMap.mem_ker, map_sub, hux₁]
        change π.toLinearMap (f.toLinearMap x) - π.toLinearMap y = 0
        rw [hfx, sub_self]
      have hdiff_N : y - f.toLinearMap x₁ ∈ N.fil i :=
        Submodule.sub_mem _ hyN (f.map_fil i ⟨x₁, hx₁_fil, rfl⟩)
      have hdiff_p : y - f.toLinearMap x₁ ∈ LinearMap.ker N.mulPHom.toLinearMap := by
        change (p : R) • (y - f.toLinearMap x₁) = 0
        have : π.toLinearMap (y - f.toLinearMap x₁) = 0 := by
          rw [map_sub]
          have hux₁' : π.toLinearMap (f.toLinearMap x₁) = π.toLinearMap y := hux₁
          rw [hux₁', sub_self]
        exact congrArg Subtype.val this
      have hdiff_in : (⟨y - f.toLinearMap x₁, hdiff_p⟩ : (N.pTors hN).Carrier) ∈
          (N.pTors hN).fil i ⊓ LinearMap.range fK.toLinearMap :=
        ⟨hdiff_N, ⟨⟨x - x₁, hdiff_ker⟩, Subtype.ext (by
          change f.toLinearMap (x - x₁) = y - f.toLinearMap x₁
          rw [map_sub, hfx])⟩⟩
      rw [← hfK_strict] at hdiff_in
      rcases hdiff_in with ⟨x₂, hx₂_fil, hfx₂⟩
      refine ⟨x₁ + x₂.1, Submodule.add_mem _ hx₁_fil hx₂_fil, ?_⟩
      rw [map_add]
      have hfx₂' : f.toLinearMap x₂.1 = y - f.toLinearMap x₁ := congrArg Subtype.val hfx₂
      rw [hfx₂', add_sub_cancel]

end StrictnessPn

end New.Congruences.FontaineLaffaille
