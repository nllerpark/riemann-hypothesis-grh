/-
Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
-/
import New.Congruences.FontaineLaffaille.O6CrystallineBridge
import New.Congruences.FontaineLaffaille.HigherTruncationStrictImage

/-!
# Reduction of the integral comparison data to the prescribed-lattice fields

The conditional endpoints of `O6CrystallineBridge` take a structure
`UnramFLIntegralComparisonData` with nine fields. Four of them are statements about the category
of finite Fontaine–Laffaille modules over `W_m(k)` and do not involve the modules chosen for the
lattices:

* `faithful`, `full`, `map_surjective_strictShortExact`: the comparison theorems of
  `HigherTruncationExactness` and `HigherTruncationFullFaithfulness`;
* `exact_reflect`: reflection of strict short exact sequences, proved here
  (`TcrisHom.reflects_strictShortExact_unram_level`) from exactness, nonvanishing and
  faithfulness of the realization and strictness of morphisms.

`UnramFLPrescribedLatticeData` keeps the five remaining fields (`M`, `hfin`, `evalMod`,
`evalMod_equivariant`, `gr_projective`), with the field types of the original structure, and
`UnramFLPrescribedLatticeData.toComparisonData` produces the original structure from it. The
structure of the bridge quantifies over all levels `m : ℕ`, including `m = 0`, where the
coefficient ring is zero; that case is treated separately.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1200000

namespace New.Congruences.FontaineLaffaille

open New New.Period New.Lift New.Variety TensorProduct

attribute [local instance] coeffQuotAlgebraZMod

universe u v w

variable {p : ℕ} [hp : ThePrime p]

/-! ## Finiteness of the truncated Witt vectors of a finite field -/

/-- A commutative ring that surjects onto a finite ring, with kernel inside the ideal of a
nilpotent element, is finite. -/
theorem finite_of_surjective_of_ker_le_of_pow_eq_zero {R S : Type*} [CommRing R] [CommRing S]
    [Finite S] (f : R →+* S) (hf : Function.Surjective f) (q : R)
    (hker : ∀ r : R, f r = 0 → ∃ d : R, r = q * d) (n : ℕ) (hq : q ^ n = 0) : Finite R := by
  classical
  let s : S → R := Function.surjInv hf
  have hs : ∀ a, f (s a) = a := Function.surjInv_eq hf
  have key : ∀ i : ℕ, i ≤ n → (Set.range fun r : R => q ^ (n - i) * r).Finite := by
    intro i
    induction i with
    | zero =>
      intro _
      refine (Set.finite_singleton (0 : R)).subset ?_
      rintro _ ⟨r, rfl⟩
      show q ^ (n - 0) * r = 0
      rw [Nat.sub_zero, hq, zero_mul]
    | succ i ih =>
      intro hi
      have hfin := ih (Nat.le_of_succ_le hi)
      obtain ⟨e, he⟩ : ∃ e, n - i = e + 1 := ⟨n - i - 1, by omega⟩
      have he' : n - (i + 1) = e := by omega
      rw [he] at hfin
      rw [he']
      refine (((Set.finite_univ (α := S)).prod hfin).image
        (fun z : S × R => q ^ e * s z.1 + z.2)).subset ?_
      rintro _ ⟨r, rfl⟩
      obtain ⟨d, hd⟩ := hker (r - s (f r)) (by rw [map_sub, hs, sub_self])
      refine ⟨(f r, q ^ (e + 1) * d), Set.mk_mem_prod (Set.mem_univ _) ⟨d, rfl⟩, ?_⟩
      show q ^ e * s (f r) + q ^ (e + 1) * d = q ^ e * r
      have hr : r = s (f r) + q * d := by rw [← hd]; ring
      conv_rhs => rw [hr]
      ring
  have h := key n le_rfl
  rw [Nat.sub_self] at h
  have huniv : (Set.univ : Set R) ⊆ Set.range fun r : R => q ^ 0 * r :=
    fun r _ => ⟨r, show q ^ 0 * r = r by rw [pow_zero, one_mul]⟩
  exact Set.finite_univ_iff.mp (h.subset huniv)

/-- The ring `W(k) / p^0` is the zero ring. -/
theorem WittMod.subsingleton_zero (k : Type*) [CommRing k] :
    Subsingleton (@WittMod p ⟨hp.out⟩ k _ 0) := by
  have : Fact p.Prime := ⟨hp.out⟩
  have h : ((1 : ℕ) : WittMod p k 0) = 0 := WittMod.natCast_p_pow_eq_zero p k 0
  have h1 : (1 : WittMod p k 0) = 0 := (Nat.cast_one (R := WittMod p k 0)).symm.trans h
  exact subsingleton_of_zero_eq_one h1.symm

/-- The truncated Witt vectors of a finite field are finite. -/
theorem WittMod.finite_of_finite {k : Type*} [Field k] [CharP k p] [Finite k]
    (hperf : Function.Surjective (frobenius k p)) (m : ℕ) :
    Finite (@WittMod p ⟨hp.out⟩ k _ m) := by
  have : Fact p.Prime := ⟨hp.out⟩
  cases m with
  | zero =>
    have := WittMod.subsingleton_zero (p := p) k
    exact Finite.of_subsingleton
  | succ n =>
    have h1 : Finite (WittMod p k 1) :=
      Finite.of_equiv k (WittMod.equivModOne p hperf).symm.toEquiv
    exact finite_of_surjective_of_ker_le_of_pow_eq_zero (WittMod.projOne (p := p) k n)
      (WittMod.projOne_surjective (p := p) k n) (p : WittMod p k (n + 1))
      (WittMod.exists_eq_p_mul_of_projOne_eq_zero k n) (n + 1)
      (WittMod.natCast_p_pow_succ_eq_zero k n)

/-- A finitely generated module over the truncated Witt vectors of a finite field has finite
length. -/
theorem isFiniteLength_wittMod_of_moduleFinite {k : Type*} [Field k] [CharP k p] [Finite k]
    (hperf : Function.Surjective (frobenius k p)) (m : ℕ)
    (X : Type*) [AddCommGroup X] [Module (@WittMod p ⟨hp.out⟩ k _ m) X]
    (hX : Module.Finite (@WittMod p ⟨hp.out⟩ k _ m) X) :
    IsFiniteLength (@WittMod p ⟨hp.out⟩ k _ m) X := by
  have : Fact p.Prime := ⟨hp.out⟩
  have := WittMod.finite_of_finite (p := p) hperf m
  have : Finite X := Module.finite_of_finite (WittMod p k m)
  exact isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩

/-! ## Reflection of strict short exact sequences at every level -/

section Reflect

variable {k : Type u} [Field k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
  (ι : k →+* OFlat (p := p)) {m : ℕ} (hm : 1 ≤ m)
  {Γ : Type w} [Group Γ] (ψ : Γ →* Gp p) (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)

include hperf hm in
/-- The kernel of a morphism of finite-length Fontaine–Laffaille modules is a strict submodule. -/
theorem FLModule.Hom.exists_strictSubmodule_ker
    {A B : FLModule.{u, v} (@WittMod p ⟨hp.out⟩ k _ m) (@WittMod.frob p ⟨hp.out⟩ k _ _ m) p}
    (hA : IsFiniteLength (@WittMod p ⟨hp.out⟩ k _ m) A.Carrier) (f : FLModule.Hom A B) :
    ∃ K : FLModule.StrictSubmodule A, K.carrier = LinearMap.ker f.toLinearMap := by
  refine FLModule.StrictSubmodule.exists_of_stable hperf hm hA _ (fun i x hx => ?_)
  rw [LinearMap.mem_ker] at hx ⊢
  rw [f.comm_divFrob i x]
  have h0 : (⟨f.toLinearMap x.1, f.map_fil i ⟨x.1, x.2, rfl⟩⟩ : B.fil i) = 0 := Subtype.ext hx
  rw [h0, map_zero]

include hperf hm in
/-- The image of a morphism of finite-length Fontaine–Laffaille modules is a strict
submodule. -/
theorem FLModule.Hom.exists_strictSubmodule_range
    {A B : FLModule.{u, v} (@WittMod p ⟨hp.out⟩ k _ m) (@WittMod.frob p ⟨hp.out⟩ k _ _ m) p}
    (hA : IsFiniteLength (@WittMod p ⟨hp.out⟩ k _ m) A.Carrier)
    (hB : IsFiniteLength (@WittMod p ⟨hp.out⟩ k _ m) B.Carrier) (f : FLModule.Hom A B) :
    ∃ K : FLModule.StrictSubmodule B, K.carrier = LinearMap.range f.toLinearMap := by
  have : Fact p.Prime := ⟨hp.out⟩
  have hstrict := FLModule.Hom.isStrict_wittMod (p := p) hperf hm hA hB f
  refine FLModule.StrictSubmodule.exists_of_stable hperf hm hB _ (fun i x hx => ?_)
  have hx' : x.1 ∈ Submodule.map f.toLinearMap (A.fil i) := by
    rw [hstrict i]
    exact ⟨x.2, hx⟩
  obtain ⟨y, hy, hyx⟩ := hx'
  refine ⟨A.divFrob i ⟨y, hy⟩, ?_⟩
  rw [f.comm_divFrob i ⟨y, hy⟩]
  congr 1
  exact Subtype.ext hyx

include hperf hm in
/-- A morphism whose realization is surjective is injective. -/
theorem TcrisHom.injective_of_map_surjective_unram
    {A B : FLModule.{u, v} (@WittMod p ⟨hp.out⟩ k _ m) (@WittMod.frob p ⟨hp.out⟩ k _ _ m) p}
    (hA : IsFiniteLength (@WittMod p ⟨hp.out⟩ k _ m) A.Carrier) (f : FLModule.Hom A B)
    (hsurj : Function.Surjective (TcrisHom.map (AcrisModUnramTarget (p := p) ι m ψ hfix) f)) :
    Function.Injective f.toLinearMap := by
  have : Fact p.Prime := ⟨hp.out⟩
  obtain ⟨K, hK⟩ := FLModule.Hom.exists_strictSubmodule_ker hperf hm hA f
  have hQ : IsFiniteLength (WittMod p k m) K.quotientFL.Carrier :=
    isFiniteLength_quotient hA K.carrier
  have hKfl : IsFiniteLength (WittMod p k m) K.toFLModule.Carrier :=
    IsFiniteLength.of_injective hA (f := K.carrier.subtype) Subtype.val_injective
  have hres := TcrisHom.map_surjective_unram_level hperf ι hm ψ hfix hQ K.strictShortExact
  have hzero : ∀ t : TcrisHom K.toFLModule (AcrisModUnramTarget (p := p) ι m ψ hfix), t = 0 := by
    intro t
    obtain ⟨s, rfl⟩ := hres t
    obtain ⟨r, rfl⟩ := hsurj s
    refine TcrisHom.ext fun x => ?_
    have hker : ∀ y ∈ K.carrier, f.toLinearMap y = 0 := fun y hy => by
      rw [hK] at hy
      exact hy
    have hx : f.toLinearMap (K.carrier.subtype x) = 0 :=
      hker _ (show ↥K.carrier from x).2
    show r.toLinearMap (f.toLinearMap (K.carrier.subtype x)) = 0
    rw [hx, map_zero]
  have hsub : Subsingleton K.toFLModule.Carrier := by
    by_contra hns
    rw [not_subsingleton_iff_nontrivial] at hns
    obtain ⟨t₁, t₂, hne⟩ :=
      (TcrisHom.nontrivial_unram_level hperf ι hm ψ hfix hKfl hns).exists_pair_ne
    exact hne ((hzero t₁).trans (hzero t₂).symm)
  rw [← LinearMap.ker_eq_bot, ← hK, Submodule.eq_bot_iff]
  intro x hx
  have h := Subsingleton.elim (α := K.toFLModule.Carrier) ⟨x, hx⟩ 0
  exact congrArg (K.carrier.subtype) h

include hperf hm in
/-- A morphism whose realization is injective is surjective. -/
theorem TcrisHom.surjective_of_map_injective_unram
    {A B : FLModule.{u, v} (@WittMod p ⟨hp.out⟩ k _ m) (@WittMod.frob p ⟨hp.out⟩ k _ _ m) p}
    (hA : IsFiniteLength (@WittMod p ⟨hp.out⟩ k _ m) A.Carrier)
    (hB : IsFiniteLength (@WittMod p ⟨hp.out⟩ k _ m) B.Carrier) (f : FLModule.Hom A B)
    (hinj : Function.Injective (TcrisHom.map (AcrisModUnramTarget (p := p) ι m ψ hfix) f)) :
    Function.Surjective f.toLinearMap := by
  have : Fact p.Prime := ⟨hp.out⟩
  obtain ⟨K, hK⟩ := FLModule.Hom.exists_strictSubmodule_range hperf hm hA hB f
  have hQ : IsFiniteLength (WittMod p k m) K.quotientFL.Carrier :=
    isFiniteLength_quotient hB K.carrier
  have hzero : ∀ t : TcrisHom K.quotientFL (AcrisModUnramTarget (p := p) ι m ψ hfix), t = 0 := by
    intro t
    apply TcrisHom.map_π_injective _ K.strictShortExact
    apply hinj
    refine TcrisHom.ext fun a => ?_
    have h0 : K.mkQHom.toLinearMap (f.toLinearMap a) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (by rw [hK]; exact ⟨a, rfl⟩)
    show t.toLinearMap (K.mkQHom.toLinearMap (f.toLinearMap a)) =
      (0 : TcrisHom K.quotientFL (AcrisModUnramTarget (p := p) ι m ψ hfix)).toLinearMap
        (K.mkQHom.toLinearMap (f.toLinearMap a))
    rw [h0, map_zero, map_zero]
  have hsub : Subsingleton K.quotientFL.Carrier := by
    by_contra hns
    rw [not_subsingleton_iff_nontrivial] at hns
    obtain ⟨t₁, t₂, hne⟩ :=
      (TcrisHom.nontrivial_unram_level hperf ι hm ψ hfix hQ hns).exists_pair_ne
    exact hne ((hzero t₁).trans (hzero t₂).symm)
  intro b
  have hb : K.carrier.mkQ b = 0 := Subsingleton.elim (α := K.quotientFL.Carrier) _ _
  have hb' : b ∈ K.carrier := (Submodule.Quotient.mk_eq_zero _).mp hb
  rw [hK] at hb'
  exact LinearMap.mem_range.mp hb'

include hperf hm in
/-- **Reflection of strict short exact sequences at every truncation level.** Let
`M₃ --u--> M₂ --v--> M₁` be morphisms of finite-length Fontaine–Laffaille modules over `W_m(k)`,
`m ≥ 1`. If the realization sends them to a short exact sequence
`0 → T(M₁) → T(M₂) → T(M₃) → 0`, then `0 → M₃ → M₂ → M₁ → 0` is strict short exact. -/
theorem TcrisHom.reflects_strictShortExact_unram_level
    {M₃ M₂ M₁ : FLModule.{u, v} (@WittMod p ⟨hp.out⟩ k _ m)
      (@WittMod.frob p ⟨hp.out⟩ k _ _ m) p}
    (h₃ : IsFiniteLength (@WittMod p ⟨hp.out⟩ k _ m) M₃.Carrier)
    (h₂ : IsFiniteLength (@WittMod p ⟨hp.out⟩ k _ m) M₂.Carrier)
    (h₁ : IsFiniteLength (@WittMod p ⟨hp.out⟩ k _ m) M₁.Carrier)
    (u : FLModule.Hom M₃ M₂) (v : FLModule.Hom M₂ M₁)
    (hv_inj : Function.Injective (TcrisHom.map (AcrisModUnramTarget (p := p) ι m ψ hfix) v))
    (hu_surj : Function.Surjective (TcrisHom.map (AcrisModUnramTarget (p := p) ι m ψ hfix) u))
    (hex : ∀ x, TcrisHom.map (AcrisModUnramTarget (p := p) ι m ψ hfix) u x = 0 ↔
      ∃ y, TcrisHom.map (AcrisModUnramTarget (p := p) ι m ψ hfix) v y = x) :
    Function.Injective u.toLinearMap ∧ Function.Surjective v.toLinearMap ∧
      LinearMap.range u.toLinearMap = LinearMap.ker v.toLinearMap ∧
      (∀ i, Submodule.map u.toLinearMap (M₃.fil i) =
        M₂.fil i ⊓ LinearMap.range u.toLinearMap) ∧
      (∀ i, Submodule.map v.toLinearMap (M₂.fil i) = M₁.fil i) := by
  have : Fact p.Prime := ⟨hp.out⟩
  have hu := TcrisHom.injective_of_map_surjective_unram hperf ι hm ψ hfix h₃ u hu_surj
  have hv := TcrisHom.surjective_of_map_injective_unram hperf ι hm ψ hfix h₂ h₁ v hv_inj
  -- the composite vanishes, by faithfulness
  have hvu : ∀ a, v.toLinearMap (u.toLinearMap a) = 0 := by
    have hmap : TcrisHom.map (AcrisModUnramTarget (p := p) ι m ψ hfix) (FLModule.Hom.comp v u) =
        TcrisHom.map (AcrisModUnramTarget (p := p) ι m ψ hfix) (FLModule.Hom.zero M₃ M₁) := by
      refine AddMonoidHom.ext fun y => TcrisHom.ext fun a => ?_
      have h0 : TcrisHom.map (AcrisModUnramTarget (p := p) ι m ψ hfix) u
          (TcrisHom.map (AcrisModUnramTarget (p := p) ι m ψ hfix) v y) = 0 := (hex _).mpr ⟨y, rfl⟩
      have h1 := congrArg
        (fun t : TcrisHom M₃ (AcrisModUnramTarget (p := p) ι m ψ hfix) => t.toLinearMap a) h0
      show y.toLinearMap (v.toLinearMap (u.toLinearMap a)) = y.toLinearMap 0
      rw [map_zero]
      exact h1
    have h := TcrisHom.map_injective_unram_level hperf ι hm ψ hfix h₃ h₁ hmap
    intro a
    exact congrArg (fun w : FLModule.Hom M₃ M₁ => w.toLinearMap a) h
  -- the quotient by the image of `u` and the morphism induced by `v`
  obtain ⟨J, hJ⟩ := FLModule.Hom.exists_strictSubmodule_range hperf hm h₃ h₂ u
  have hJle : J.carrier ≤ LinearMap.ker v.toLinearMap := by
    rw [hJ]
    rintro _ ⟨a, rfl⟩
    exact hvu a
  let vbar : FLModule.Hom J.quotientFL M₁ :=
    { toLinearMap := J.carrier.liftQ v.toLinearMap hJle
      map_fil := fun i => by
        rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        exact v.map_fil i ⟨y, hy, rfl⟩
      comm_divFrob := fun i x => by
        have hx2 : x.1 ∈ Submodule.map J.carrier.mkQ (M₂.fil i) := x.2
        obtain ⟨y, hy, hyx⟩ := hx2
        have hx : x = ⟨J.carrier.mkQ y, ⟨y, hy, rfl⟩⟩ := Subtype.ext hyx.symm
        subst hx
        have h1 := J.mkQHom.comm_divFrob i ⟨y, hy⟩
        have h2 := v.comm_divFrob i ⟨y, hy⟩
        calc (J.carrier.liftQ v.toLinearMap hJle)
              (J.quotientFL.divFrob i ⟨J.carrier.mkQ y, ⟨y, hy, rfl⟩⟩)
            = (J.carrier.liftQ v.toLinearMap hJle) (J.carrier.mkQ (M₂.divFrob i ⟨y, hy⟩)) :=
              congrArg (J.carrier.liftQ v.toLinearMap hJle) h1.symm
          _ = v.toLinearMap (M₂.divFrob i ⟨y, hy⟩) := rfl
          _ = M₁.divFrob i ⟨v.toLinearMap y, v.map_fil i ⟨y, hy, rfl⟩⟩ := h2 }
  have hvbar_surj : Function.Surjective
      (TcrisHom.map (AcrisModUnramTarget (p := p) ι m ψ hfix) vbar) := by
    intro s
    have hk : TcrisHom.map (AcrisModUnramTarget (p := p) ι m ψ hfix) u
        (TcrisHom.map (AcrisModUnramTarget (p := p) ι m ψ hfix) J.strictShortExact.π s) = 0 := by
      refine TcrisHom.ext fun a => ?_
      have h0 : J.mkQHom.toLinearMap (u.toLinearMap a) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr (by rw [hJ]; exact ⟨a, rfl⟩)
      show s.toLinearMap (J.mkQHom.toLinearMap (u.toLinearMap a)) = 0
      rw [h0, map_zero]
    obtain ⟨y, hy⟩ := (hex _).mp hk
    refine ⟨y, ?_⟩
    apply TcrisHom.map_π_injective _ J.strictShortExact
    rw [← hy]
    exact TcrisHom.ext fun b => rfl
  have hQ : IsFiniteLength (WittMod p k m) J.quotientFL.Carrier :=
    isFiniteLength_quotient h₂ J.carrier
  have hvbar_inj :=
    TcrisHom.injective_of_map_surjective_unram hperf ι hm ψ hfix hQ vbar hvbar_surj
  have hexact : LinearMap.range u.toLinearMap = LinearMap.ker v.toLinearMap := by
    apply le_antisymm
    · rw [← hJ]
      exact hJle
    · intro b hb
      have h0 : vbar.toLinearMap (J.mkQHom.toLinearMap b) = vbar.toLinearMap 0 := by
        rw [map_zero]
        exact LinearMap.mem_ker.mp hb
      have h1 : J.mkQHom.toLinearMap b = 0 := hvbar_inj h0
      rw [← hJ]
      exact (Submodule.Quotient.mk_eq_zero _).mp h1
  have hstrict_u := FLModule.Hom.isStrict_wittMod (p := p) hperf hm h₃ h₂ u
  have hstrict_v := FLModule.Hom.isStrict_wittMod (p := p) hperf hm h₂ h₁ v
  refine ⟨hu, hv, hexact, hstrict_u, fun i => ?_⟩
  rw [hstrict_v i, LinearMap.range_eq_top.mpr hv, inf_top_eq]

end Reflect

/-! ## The four categorical fields for finitely generated modules, at every `m : ℕ` -/

section FiniteField

variable {k : Type u} [Field k] [CharP k p] [Fintype k]
  (hperf : Function.Surjective (frobenius k p)) (ι : k →+* OFlat (p := p)) (m : ℕ)

include hperf in
/-- Faithfulness on finitely generated modules, at every `m : ℕ`. -/
theorem TcrisHom.map_injective_unram_of_moduleFinite
    {Γ : Type w} [Group Γ] (ψ : Γ →* Gp p) (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    {M N : FLModule.{u, v} (@WittMod p ⟨hp.out⟩ k _ m) (@WittMod.frob p ⟨hp.out⟩ k _ _ m) p}
    (hM : Module.Finite (@WittMod p ⟨hp.out⟩ k _ m) M.Carrier)
    (hN : Module.Finite (@WittMod p ⟨hp.out⟩ k _ m) N.Carrier) :
    Function.Injective
      (TcrisHom.map (AcrisModUnramTarget (p := p) ι m ψ hfix) (M := M) (N := N)) := by
  have : Fact p.Prime := ⟨hp.out⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have := WittMod.subsingleton_zero (p := p) k
    have : Subsingleton N.Carrier := Module.subsingleton (WittMod p k 0) N.Carrier
    intro u₁ u₂ _
    exact FLModule.Hom.ext fun x => Subsingleton.elim _ _
  · exact TcrisHom.map_injective_unram_level hperf ι hm ψ hfix
      (isFiniteLength_wittMod_of_moduleFinite hperf m _ hM)
      (isFiniteLength_wittMod_of_moduleFinite hperf m _ hN)

include hperf in
/-- Exactness on strict short exact sequences with finitely generated quotient, at every
`m : ℕ`. -/
theorem TcrisHom.map_surjective_unram_of_moduleFinite
    {Γ : Type w} [Group Γ] (ψ : Γ →* Gp p) (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    {A E B : FLModule.{u, v} (@WittMod p ⟨hp.out⟩ k _ m) (@WittMod.frob p ⟨hp.out⟩ k _ _ m) p}
    (hB : Module.Finite (@WittMod p ⟨hp.out⟩ k _ m) B.Carrier)
    (S : FLModule.StrictShortExact A E B) :
    Function.Surjective (TcrisHom.map (AcrisModUnramTarget (p := p) ι m ψ hfix) S.ι) := by
  have : Fact p.Prime := ⟨hp.out⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have := WittMod.subsingleton_zero (p := p) k
    have : Subsingleton A.Carrier := Module.subsingleton (WittMod p k 0) A.Carrier
    intro t
    refine ⟨0, TcrisHom.ext fun x => ?_⟩
    rw [Subsingleton.elim x 0, map_zero, map_zero]
  · exact TcrisHom.map_surjective_unram_level hperf ι hm ψ hfix
      (isFiniteLength_wittMod_of_moduleFinite hperf m _ hB) S

include hperf in
/-- Reflection of strict short exact sequences of finitely generated modules, at every
`m : ℕ`. -/
theorem TcrisHom.reflects_strictShortExact_unram_of_moduleFinite
    {Γ : Type w} [Group Γ] (ψ : Γ →* Gp p) (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    {M₃ M₂ M₁ : FLModule.{u, v} (@WittMod p ⟨hp.out⟩ k _ m)
      (@WittMod.frob p ⟨hp.out⟩ k _ _ m) p}
    (h₃ : Module.Finite (@WittMod p ⟨hp.out⟩ k _ m) M₃.Carrier)
    (h₂ : Module.Finite (@WittMod p ⟨hp.out⟩ k _ m) M₂.Carrier)
    (h₁ : Module.Finite (@WittMod p ⟨hp.out⟩ k _ m) M₁.Carrier)
    (u : FLModule.Hom M₃ M₂) (v : FLModule.Hom M₂ M₁)
    (hv_inj : Function.Injective (TcrisHom.map (AcrisModUnramTarget (p := p) ι m ψ hfix) v))
    (hu_surj : Function.Surjective (TcrisHom.map (AcrisModUnramTarget (p := p) ι m ψ hfix) u))
    (hex : ∀ x, TcrisHom.map (AcrisModUnramTarget (p := p) ι m ψ hfix) u x = 0 ↔
      ∃ y, TcrisHom.map (AcrisModUnramTarget (p := p) ι m ψ hfix) v y = x) :
    Function.Injective u.toLinearMap ∧ Function.Surjective v.toLinearMap ∧
      LinearMap.range u.toLinearMap = LinearMap.ker v.toLinearMap ∧
      (∀ i, Submodule.map u.toLinearMap (M₃.fil i) =
        M₂.fil i ⊓ LinearMap.range u.toLinearMap) ∧
      (∀ i, Submodule.map v.toLinearMap (M₂.fil i) = M₁.fil i) := by
  have : Fact p.Prime := ⟨hp.out⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have := WittMod.subsingleton_zero (p := p) k
    have s₃ : Subsingleton M₃.Carrier := Module.subsingleton (WittMod p k 0) M₃.Carrier
    have s₂ : Subsingleton M₂.Carrier := Module.subsingleton (WittMod p k 0) M₂.Carrier
    have s₁ : Subsingleton M₁.Carrier := Module.subsingleton (WittMod p k 0) M₁.Carrier
    have t₂ : Subsingleton (Submodule (WittMod p k 0) M₂.Carrier) :=
      (_root_.Submodule.subsingleton_iff (R := WittMod p k 0)).mpr s₂
    have t₁ : Subsingleton (Submodule (WittMod p k 0) M₁.Carrier) :=
      (_root_.Submodule.subsingleton_iff (R := WittMod p k 0)).mpr s₁
    exact ⟨fun a b _ => Subsingleton.elim a b, fun b => ⟨0, Subsingleton.elim _ _⟩,
      Subsingleton.elim _ _, fun i => Subsingleton.elim _ _, fun i => Subsingleton.elim _ _⟩
  · exact TcrisHom.reflects_strictShortExact_unram_level hperf ι hm ψ hfix
      (isFiniteLength_wittMod_of_moduleFinite hperf m _ h₃)
      (isFiniteLength_wittMod_of_moduleFinite hperf m _ h₂)
      (isFiniteLength_wittMod_of_moduleFinite hperf m _ h₁) u v hv_inj hu_surj hex

end FiniteField

include hp in
/-- Fullness on finitely generated modules over the truncated Witt vectors of a finite field, at
every `m : ℕ`. -/
theorem TcrisHom.unram_isFullOn_of_moduleFinite
    (hp5 : 5 ≤ p) {k : Type u} [Field k] [CharP k p] [Fintype k]
    (hperf : Function.Surjective (frobenius k p)) (ι : k →+* OFlat (p := p)) (m : ℕ)
    {Γ : Type} [Group Γ] (ψ : Γ →* Gp p) (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (hψ_K0 : ∀ g : Gp p, (∀ x : k, g • ι x = ι x) → g ∈ Set.range ψ)
    {M N : FLModule.{u, u} (@WittMod p ⟨hp.out⟩ k _ m) (@WittMod.frob p ⟨hp.out⟩ k _ _ m) p}
    (hM : Module.Finite (@WittMod p ⟨hp.out⟩ k _ m) M.Carrier)
    (hN : Module.Finite (@WittMod p ⟨hp.out⟩ k _ m) N.Carrier) :
    TcrisHom.UnramIsFullOn (AcrisModUnramTarget (p := p) ι m ψ hfix) M N := by
  have : Fact p.Prime := ⟨hp.out⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have := WittMod.subsingleton_zero (p := p) k
    have : Subsingleton M.Carrier := Module.subsingleton (WittMod p k 0) M.Carrier
    intro α _
    refine ⟨FLModule.Hom.zero M N, AddMonoidHom.ext fun t => TcrisHom.ext fun x => ?_⟩
    rw [Subsingleton.elim x 0, map_zero, map_zero]
  · exact (TcrisHom.unram_full_faithful_and_ext1Injective_level_finite hp5 hperf ι hm ψ hfix
      hψ_K0 (isFiniteLength_wittMod_of_moduleFinite hperf m _ hM)
      (isFiniteLength_wittMod_of_moduleFinite hperf m _ hN)).2.1

/-! ## The remaining fields -/

/-- The fields of `UnramFLIntegralComparisonData` that are not consequences of the comparison
theorems for finite Fontaine–Laffaille modules: the modules realizing the crystalline lattices,
their finiteness, the equivariant comparison isomorphisms at every level, and projectivity of
the graded pieces of a coefficient lift. The field types are those of the original structure. -/
structure UnramFLPrescribedLatticeData
    (p : ℕ) [hp : ThePrime p]
    (Γ : Type) [Group Γ] [OverGp Γ p]
    (k : Type) [Field k] [Fintype k] [CharP k p]
    (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p))
    (hfix : ∀ (g : Γ) (a : k), toGp g • ι a = ι a) where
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

/-- **The integral comparison data from the prescribed-lattice fields.** For `p ≥ 5` and a finite
residue field whose stabilizer is the image of `Γ`, the fields `faithful`, `full`,
`exact_reflect` and `map_surjective_strictShortExact` of `UnramFLIntegralComparisonData` hold
for any choice of the remaining fields. -/
def UnramFLPrescribedLatticeData.toComparisonData
    (hp5 : 5 ≤ p)
    {Γ : Type} [Group Γ] [OverGp Γ p]
    {k : Type} [Field k] [Fintype k] [CharP k p]
    {hperf : Function.Surjective (frobenius k p)}
    {ι : k →+* OFlat (p := p)}
    {hfix : ∀ (g : Γ) (a : k), toGp g • ι a = ι a}
    (hψ_K0 : ∀ g : Gp p, (∀ a : k, g • ι a = ι a) → g ∈ Set.range (toGp : Γ → Gp p))
    (d : UnramFLPrescribedLatticeData p Γ k hperf ι hfix) :
    UnramFLIntegralComparisonData p hp5 Γ k hperf ι hfix hψ_K0 where
  M := d.M
  hfin := d.hfin
  evalMod := d.evalMod
  evalMod_equivariant := d.evalMod_equivariant
  faithful := fun m =>
    TcrisHom.map_injective_unram_of_moduleFinite hperf ι m (toGp : Γ →* Gp p) hfix
      (d.hfin _ _ _ _ m) (d.hfin _ _ _ _ m)
  full := fun m α hα =>
    TcrisHom.unram_isFullOn_of_moduleFinite hp5 hperf ι m (toGp : Γ →* Gp p) hfix hψ_K0
      (d.hfin _ _ _ _ m) (d.hfin _ _ _ _ m) α hα
  exact_reflect := fun m u v h1 h2 h3 =>
    TcrisHom.reflects_strictShortExact_unram_of_moduleFinite hperf ι m
      (toGp : Γ →* Gp p) hfix (d.hfin _ _ _ _ m) (d.hfin _ _ _ _ m) (d.hfin _ _ _ _ m)
      u v h1 h2 h3
  gr_projective := d.gr_projective
  map_surjective_strictShortExact := fun m _ _ _ _ hB S =>
    TcrisHom.map_surjective_unram_of_moduleFinite hperf ι m (toGp : Γ →* Gp p) hfix hB S

end New.Congruences.FontaineLaffaille
