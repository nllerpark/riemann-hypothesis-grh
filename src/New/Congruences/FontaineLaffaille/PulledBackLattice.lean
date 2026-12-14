/-
Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
-/
import New.Congruences.FontaineLaffaille.PrescribedLatticeLevel

/-!
# The Fontaine–Laffaille lattice of a stable sublattice

Let `M` be a `p`-saturated Fontaine–Laffaille module over `W(k)`, `n` a natural number and `K` a
strict submodule of `M / p^n`.

* `FLModule.pullbackStrict`: the preimage `M_K` of `K` in `M`, with the induced filtration and
  divided Frobenius maps, is a Fontaine–Laffaille module over `W(k)`. It is `p`-saturated
  (`FLModule.pullbackStrict_sat`). It contains `p^n M`; multiplication by `p^n` is a morphism
  `M → M_K` (`FLModule.pullbackStrictMulPow`).
* `TcrisHom.map_pullbackStrictMulPow_injective`,
  `TcrisHom.mem_range_map_pullbackStrictMulPow_iff`: the induced map `T(M_K) → T(M)` on
  realizations in `A_cris` is injective, and its image consists of the realizations of `M` whose
  reduction modulo `p^n` comes from `(M / p^n) / K`.
* `TcrisHom.exists_pullback_realization_of_stable_sublattice`: let `k` be finite, `p ≥ 5`, `M`
  finite free, and `evalL : L₀ ≃ T(M)` an equivariant isomorphism. Every `Γ`-stable sublattice
  `L` with `p^n L₀ ⊆ L ⊆ L₀`, `n ≥ 1`, is the realization of a finite free `p`-saturated
  Fontaine–Laffaille module, equivariantly.

The last statement is the assertion that the image of the integral functor contains every stable
lattice commensurable with one lattice in the image. The module is `M_K`, where `K` is the strict
submodule that the level-`n` strict-image theorem attaches to the image of `L` in `L₀ / p^n`.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1200000

namespace New.Congruences.FontaineLaffaille

open New New.Period New.Variety Ideal TensorProduct

universe u

variable {p : ℕ} [hp : ThePrime p]

/-! ## The preimage of a strict submodule of `M / p^n` -/

section Pullback

variable {k : Type*} [CommRing k] [CharP k p]
  (M : FLModule (WittVector p k) (wittFrob p k) p)
  (hsat : ∀ (i : ℕ) (x : M.Carrier), (p : WittVector p k) • x ∈ M.fil i → x ∈ M.fil i)
  (n : ℕ)

/-- The reduction map `M → M / p^n`. -/
def FLModule.modPowWittMk (x : M.Carrier) : (M.modPowWitt hsat n).Carrier :=
  Submodule.mkQ (Ideal.span {(p : WittVector p k) ^ n} •
    (⊤ : Submodule (WittVector p k) M.Carrier)) x

lemma FLModule.modPowWittMk_pow_smul (x : M.Carrier) :
    M.modPowWittMk hsat n (((p : WittVector p k) ^ n) • x) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr
    (Submodule.smul_mem_smul (Ideal.subset_span rfl) trivial)

variable (K : FLModule.StrictSubmodule (M.modPowWitt hsat n))

/-- The preimage in `M` of a strict submodule of `M / p^n`. -/
def FLModule.pullbackCarrier : Submodule (WittVector p k) M.Carrier where
  carrier := {x | M.modPowWittMk hsat n x ∈ K.carrier}
  add_mem' := fun {a b} ha hb => by
    have h : M.modPowWittMk hsat n (a + b) =
        M.modPowWittMk hsat n a + M.modPowWittMk hsat n b := rfl
    change M.modPowWittMk hsat n (a + b) ∈ K.carrier
    rw [h]
    exact K.carrier.add_mem ha hb
  zero_mem' := K.carrier.zero_mem
  smul_mem' := fun c x hx => by
    have : Fact p.Prime := ⟨hp.out⟩
    have h : M.modPowWittMk hsat n (c • x) =
        (WittMod.mk p k n c) • M.modPowWittMk hsat n x := rfl
    change M.modPowWittMk hsat n (c • x) ∈ K.carrier
    rw [h]
    exact K.carrier.smul_mem _ hx

lemma FLModule.pow_smul_mem_pullbackCarrier (x : M.Carrier) :
    ((p : WittVector p k) ^ n) • x ∈ M.pullbackCarrier hsat n K := by
  change M.modPowWittMk hsat n (((p : WittVector p k) ^ n) • x) ∈ K.carrier
  rw [M.modPowWittMk_pow_smul hsat n x]
  exact K.carrier.zero_mem

lemma FLModule.divFrob_mem_pullbackCarrier (i : ℕ) (x : M.Carrier) (hx : x ∈ M.fil i)
    (hxK : x ∈ M.pullbackCarrier hsat n K) :
    M.divFrob i ⟨x, hx⟩ ∈ M.pullbackCarrier hsat n K := by
  have : Fact p.Prime := ⟨hp.out⟩
  let q : (M.modPowWitt hsat n).fil i := ⟨M.modPowWittMk hsat n x, ⟨x, hx, rfl⟩⟩
  have h := K.divFrob_mem i q hxK
  rw [FLModule.modPowWitt_divFrob_mk M hsat n i x hx q rfl] at h
  exact h

/-- **The preimage of a strict submodule of `M / p^n` is a Fontaine–Laffaille module.** -/
def FLModule.pullbackStrict : FLModule (WittVector p k) (wittFrob p k) p where
  Carrier := M.pullbackCarrier hsat n K
  fil i := Submodule.comap (M.pullbackCarrier hsat n K).subtype (M.fil i)
  fil_zero := by rw [M.fil_zero, Submodule.comap_top]
  fil_top := by
    rw [M.fil_top]
    ext x
    simp only [Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_bot]
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  fil_antitone _ _ h _ hx := M.fil_antitone h hx
  divFrob i :=
    { toFun := fun x => ⟨M.divFrob i ⟨x.1.1, x.2⟩,
        M.divFrob_mem_pullbackCarrier hsat n K i x.1.1 x.2 x.1.2⟩
      map_add' := fun x y => Subtype.ext (map_add (M.divFrob i) ⟨x.1.1, x.2⟩ ⟨y.1.1, y.2⟩)
      map_smul' := fun r x => Subtype.ext (map_smulₛₗ (M.divFrob i) r ⟨x.1.1, x.2⟩) }
  divFrob_succ i x := Subtype.ext (M.divFrob_succ i ⟨x.1.1, x.2⟩)
  span_range_divFrob := by
    have : Fact p.Prime := ⟨hp.out⟩
    let C := M.pullbackCarrier hsat n K
    let dF : ∀ i : ℕ, ↥(Submodule.comap C.subtype (M.fil i)) → ↥C := fun i x =>
      ⟨M.divFrob i ⟨x.1.1, x.2⟩, M.divFrob_mem_pullbackCarrier hsat n K i x.1.1 x.2 x.1.2⟩
    let S' : Submodule (WittVector p k) ↥C :=
      Submodule.span (WittVector p k) (⋃ i : Fin (p - 1), Set.range (dF i.1))
    change S' = ⊤
    let S : Submodule (WittVector p k) M.Carrier := S'.map C.subtype
    -- the generators
    have hgen : ∀ (i : ℕ) (_ : i < p - 1) (x : M.Carrier) (hx : x ∈ M.fil i), x ∈ C →
        M.divFrob i ⟨x, hx⟩ ∈ S := by
      intro i hi x hx hxC
      exact ⟨dF i ⟨⟨x, hxC⟩, hx⟩,
        Submodule.subset_span (Set.mem_iUnion.mpr ⟨⟨i, hi⟩, ⟨⟨⟨x, hxC⟩, hx⟩, rfl⟩⟩), rfl⟩
    -- `p^n M` lies in the span
    have hpow : ∀ m ∈ Submodule.span (WittVector p k)
        (⋃ i : Fin (p - 1), Set.range (M.divFrob i.1)), ((p : WittVector p k) ^ n) • m ∈ S := by
      intro m hm
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hm
      · rintro _ ⟨_, ⟨i, rfl⟩, ⟨x, rfl⟩⟩
        have hx' : ((p : WittVector p k) ^ n) • x.1 ∈ M.fil i.1 := Submodule.smul_mem _ _ x.2
        have heq : ((p : WittVector p k) ^ n) • M.divFrob i.1 x =
            M.divFrob i.1 ⟨((p : WittVector p k) ^ n) • x.1, hx'⟩ := by
          have h := map_smulₛₗ (M.divFrob i.1) ((p : WittVector p k) ^ n) x
          rw [map_pow, map_natCast] at h
          exact h.symm
        rw [heq]
        exact hgen i.1 i.2 _ hx' (M.pow_smul_mem_pullbackCarrier hsat n K x.1)
      · rw [smul_zero]; exact S.zero_mem
      · intro a b _ _ ha hb; rw [smul_add]; exact S.add_mem ha hb
      · intro r a _ ha; rw [smul_comm]; exact S.smul_mem r ha
    have hpow' : ∀ m : M.Carrier, ((p : WittVector p k) ^ n) • m ∈ S := fun m =>
      hpow m (by rw [M.span_range_divFrob]; trivial)
    -- every element of `K` is the reduction of an element of the span
    have hK : ∀ q ∈ K.carrier, ∃ s ∈ S, M.modPowWittMk hsat n s = q := by
      intro q hq
      have hq' : q ∈ Submodule.span (WittMod p k n)
          (⋃ i : Fin (p - 1), {y : (M.modPowWitt hsat n).Carrier |
            ∃ x : (M.modPowWitt hsat n).fil i.1, x.1 ∈ K.carrier ∧
              y = (M.modPowWitt hsat n).divFrob i.1 x}) := by
        rw [K.span_divFrob]; exact hq
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hq'
      · rintro _ ⟨_, ⟨i, rfl⟩, ⟨x', hx'K, rfl⟩⟩
        obtain ⟨x, hx, hxq⟩ := x'.2
        have hxC : x ∈ C := by
          change M.modPowWittMk hsat n x ∈ K.carrier
          have h : M.modPowWittMk hsat n x = x'.1 := hxq
          rw [h]; exact hx'K
        exact ⟨M.divFrob i.1 ⟨x, hx⟩, hgen i.1 i.2 x hx hxC,
          (FLModule.modPowWitt_divFrob_mk M hsat n i.1 x hx x' hxq).symm⟩
      · exact ⟨0, S.zero_mem, rfl⟩
      · rintro a b _ _ ⟨sa, hsa, rfl⟩ ⟨sb, hsb, rfl⟩
        exact ⟨sa + sb, S.add_mem hsa hsb, rfl⟩
      · rintro c a _ ⟨sa, hsa, rfl⟩
        obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective c
        exact ⟨w • sa, S.smul_mem w hsa, rfl⟩
    rw [eq_top_iff]
    rintro ⟨y, hyC⟩ _
    obtain ⟨s, hsS, hsy⟩ := hK _ hyC
    have hdiff : y - s ∈ Ideal.span {(p : WittVector p k) ^ n} •
        (⊤ : Submodule (WittVector p k) M.Carrier) :=
      (Submodule.Quotient.eq _).mp hsy.symm
    have hIS : Ideal.span {(p : WittVector p k) ^ n} •
        (⊤ : Submodule (WittVector p k) M.Carrier) ≤ S := by
      rw [Submodule.smul_le]
      intro a ha m _
      rcases Ideal.mem_span_singleton.mp ha with ⟨c, rfl⟩
      rw [mul_smul]
      exact hpow' (c • m)
    have hyS : y ∈ S := by
      have h := S.add_mem (hIS hdiff) hsS
      rwa [sub_add_cancel] at h
    obtain ⟨y', hy', hyy⟩ := hyS
    have hy'eq : y' = ⟨y, hyC⟩ := Subtype.ext hyy
    rw [← hy'eq]
    exact hy'

/-- The preimage of a strict submodule is `p`-saturated. -/
lemma FLModule.pullbackStrict_sat :
    ∀ (i : ℕ) (x : (M.pullbackStrict hsat n K).Carrier),
      (p : WittVector p k) • x ∈ (M.pullbackStrict hsat n K).fil i →
        x ∈ (M.pullbackStrict hsat n K).fil i :=
  fun i x hx => hsat i x.1 hx

/-- The inclusion `M_K → M`. -/
def FLModule.pullbackStrictIncl : FLModule.Hom (M.pullbackStrict hsat n K) M where
  toLinearMap := (M.pullbackCarrier hsat n K).subtype
  map_fil _ := by rintro _ ⟨x, hx, rfl⟩; exact hx
  comm_divFrob _ _ := rfl

/-- Multiplication by `p^n`, as a morphism `M → M_K`. -/
def FLModule.pullbackStrictMulPow : FLModule.Hom M (M.pullbackStrict hsat n K) where
  toLinearMap :=
    { toFun := fun x => ⟨((p : WittVector p k) ^ n) • x,
        M.pow_smul_mem_pullbackCarrier hsat n K x⟩
      map_add' := fun x y => Subtype.ext (smul_add _ x y)
      map_smul' := fun c x => Subtype.ext (smul_comm _ c x) }
  map_fil i := by
    rintro _ ⟨x, hx, rfl⟩
    exact Submodule.smul_mem (M.fil i) _ hx
  comm_divFrob i x := by
    apply Subtype.ext
    have h := map_smulₛₗ (M.divFrob i) ((p : WittVector p k) ^ n) x
    rw [map_pow, map_natCast] at h
    exact h.symm

end Pullback

/-! ## Realizations of the preimage -/

section Realization

variable {k : Type*} [CommRing k] [CharP k p]
  (M : FLModule (WittVector p k) (wittFrob p k) p)
  (hsat : ∀ (i : ℕ) (x : M.Carrier), (p : WittVector p k) • x ∈ M.fil i → x ∈ M.fil i)
  (n : ℕ) (K : FLModule.StrictSubmodule (M.modPowWitt hsat n))
  (ι : k →+* OFlat (p := p)) {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p)
  (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)

/-- The scalar `p^n` of `W(k)` acts on `A_cris` as multiplication by `p^n`. -/
private lemma acrisUnram_witt_pow_smul (a : (AcrisUnramTarget (p := p) ι ψ hfix).Carrier) :
    ((p : WittVector p k) ^ n) • a = (p : Acris (p := p)) ^ n * asAcrisU a := by
  change Acris.ofWitt (p := p) ι ((p : WittVector p k) ^ n) * asAcrisU a = _
  rw [map_pow, map_natCast]

/-- The scalar `p^n` of `ℤ_p` acts on `A_cris` as multiplication by `p^n`. -/
private lemma acris_zp_pow_smul (a : Acris (p := p)) :
    ((p : ℤ_[p]) ^ n) • a = (p : Acris (p := p)) ^ n * a := by
  rw [Algebra.smul_def, map_pow, map_natCast]

/-- **Realizations of `M_K` embed in realizations of `M`.** -/
theorem TcrisHom.map_pullbackStrictMulPow_injective :
    Function.Injective (TcrisHom.map (AcrisUnramTarget (p := p) ι ψ hfix)
      (M.pullbackStrictMulPow hsat n K)) := by
  intro t₁ t₂ h
  ext y
  have hy : (M.pullbackStrictMulPow hsat n K).toLinearMap y.1 =
      ((p : WittVector p k) ^ n) • y := Subtype.ext rfl
  have h1 : t₁.toLinearMap ((M.pullbackStrictMulPow hsat n K).toLinearMap y.1) =
      t₂.toLinearMap ((M.pullbackStrictMulPow hsat n K).toLinearMap y.1) :=
    congrArg (fun t : TcrisHom M (AcrisUnramTarget (p := p) ι ψ hfix) => t.toLinearMap y.1) h
  rw [hy, map_smul, map_smul, acrisUnram_witt_pow_smul, acrisUnram_witt_pow_smul] at h1
  exact Acris.p_pow_regular (p := p) n h1

/-- **The image of `T(M_K) → T(M)`.** A realization of `M` comes from `M_K` exactly when its
reduction modulo `p^n` factors through the quotient of `M / p^n` by `K`. -/
theorem TcrisHom.mem_range_map_pullbackStrictMulPow_iff
    (s : TcrisHom M (AcrisUnramTarget (p := p) ι ψ hfix)) :
    s ∈ Set.range (TcrisHom.map (AcrisUnramTarget (p := p) ι ψ hfix)
        (M.pullbackStrictMulPow hsat n K)) ↔
      (TcrisHom.modPowWittEquiv (p := p) ι ψ hfix M hsat n).symm
          (TcrisHom.reduceAcrisToModUnram (p := p) ι ψ hfix M n s) ∈
        Set.range (TcrisHom.map (AcrisModUnramTarget (p := p) ι n ψ hfix) K.mkQHom) := by
  have : Fact p.Prime := ⟨hp.out⟩
  let P := AcrisUnramTarget (p := p) ι ψ hfix
  let Pn := AcrisModUnramTarget (p := p) ι n ψ hfix
  let M' := M.pullbackStrict hsat n K
  let incl := M.pullbackStrictIncl hsat n K
  let mul := M.pullbackStrictMulPow hsat n K
  let E := TcrisHom.modPowWittEquiv (p := p) ι ψ hfix M hsat n
  let u := E.symm (TcrisHom.reduceAcrisToModUnram (p := p) ι ψ hfix M n s)
  -- values of `u` on reductions
  have hu : ∀ y : M.Carrier, u.toLinearMap (M.modPowWittMk hsat n y) =
      AcrisMod.mk (p := p) n (asAcrisU (s.toLinearMap y)) := fun y =>
    congrArg (fun t : TcrisHom M (AcrisModUnramTarget.ofWitt (p := p) ι n ψ hfix) =>
      t.toLinearMap y) (E.apply_symm_apply
        (TcrisHom.reduceAcrisToModUnram (p := p) ι ψ hfix M n s))
  -- Step A: the right-hand side says that `s` vanishes modulo `p^n` on the preimage of `K`
  have hA : u ∈ Set.range (TcrisHom.map Pn K.mkQHom) ↔
      ∀ y ∈ M.pullbackCarrier hsat n K,
        AcrisMod.mk (p := p) n (asAcrisU (s.toLinearMap y)) = 0 := by
    have hrk : Set.range (TcrisHom.map Pn K.mkQHom) =
        {t | TcrisHom.map Pn K.subtypeHom t = 0} :=
      TcrisHom.range_eq_ker_of_strictShortExact Pn K.strictShortExact
    rw [hrk]
    constructor
    · intro h y hy
      have h1 := congrArg (fun t : TcrisHom K.toFLModule Pn =>
        t.toLinearMap ⟨M.modPowWittMk hsat n y, hy⟩) h
      rw [← hu y]
      exact h1
    · intro h
      change TcrisHom.map Pn K.subtypeHom u = 0
      ext ⟨q, hq⟩
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
      change u.toLinearMap (M.modPowWittMk hsat n y) = 0
      rw [hu y]
      exact h y hq
  -- Step B, C: vanishing modulo `p^n` on `M_K` is divisibility by `p^n` in `T(M_K)`
  have hBC : (∀ y ∈ M.pullbackCarrier hsat n K,
        AcrisMod.mk (p := p) n (asAcrisU (s.toLinearMap y)) = 0) ↔
      ∃ t : TcrisHom M' P, ((p : ℤ_[p]) ^ n) • t = TcrisHom.map P incl s := by
    have hker := TcrisHom.ker_reduceAcrisToModUnram (p := p) ι ψ hfix M' n
    have hmem : (∀ y ∈ M.pullbackCarrier hsat n K,
          AcrisMod.mk (p := p) n (asAcrisU (s.toLinearMap y)) = 0) ↔
        TcrisHom.map P incl s ∈
          LinearMap.ker (TcrisHom.reduceAcrisToModUnram (p := p) ι ψ hfix M' n) := by
      rw [LinearMap.mem_ker]
      constructor
      · intro h
        ext ⟨y, hy⟩
        exact h y hy
      · intro h y hy
        exact congrArg (fun t : TcrisHom M' (AcrisModUnramTarget.ofWitt (p := p) ι n ψ hfix) =>
          t.toLinearMap ⟨y, hy⟩) h
    rw [hmem, hker]
    constructor
    · intro h
      refine Submodule.smul_induction_on h ?_ ?_
      · intro a ha t _
        rcases Ideal.mem_span_singleton.mp ha with ⟨c, rfl⟩
        exact ⟨c • t, by rw [mul_smul]⟩
      · rintro _ _ ⟨t₁, rfl⟩ ⟨t₂, rfl⟩
        exact ⟨t₁ + t₂, smul_add _ _ _⟩
    · rintro ⟨t, ht⟩
      rw [← ht]
      exact Submodule.smul_mem_smul (Ideal.subset_span rfl) trivial
  -- Step E: divisibility by `p^n` after restriction is membership in the image
  have hE : (∃ t : TcrisHom M' P, ((p : ℤ_[p]) ^ n) • t = TcrisHom.map P incl s) ↔
      s ∈ Set.range (TcrisHom.map P mul) := by
    constructor
    · rintro ⟨t, ht⟩
      refine ⟨t, ?_⟩
      ext x
      have h1 : (((p : ℤ_[p]) ^ n) • t).toLinearMap (mul.toLinearMap x) =
          s.toLinearMap (((p : WittVector p k) ^ n) • x) :=
        congrArg (fun v : TcrisHom M' P => v.toLinearMap (mul.toLinearMap x)) ht
      rw [TcrisHom.smul_acrisUnram_apply, map_smul, acris_zp_pow_smul,
        acrisUnram_witt_pow_smul] at h1
      exact Acris.p_pow_regular (p := p) n h1
    · rintro ⟨t, rfl⟩
      refine ⟨t, ?_⟩
      ext y
      have hy : mul.toLinearMap y.1 = ((p : WittVector p k) ^ n) • y := Subtype.ext rfl
      change (((p : ℤ_[p]) ^ n) • t).toLinearMap y = t.toLinearMap (mul.toLinearMap y.1)
      rw [hy, map_smul, TcrisHom.smul_acrisUnram_apply, acris_zp_pow_smul,
        acrisUnram_witt_pow_smul]
  exact hE.symm.trans (hBC.symm.trans hA.symm)

end Realization

/-! ## Every stable sublattice is a realization -/

/-- **Stable sublattices are realizations.** Let `p ≥ 5`, `k` a finite field, `M` a finite free
`p`-saturated Fontaine–Laffaille module over `W(k)` and `evalL : L₀ ≃ T(M)` an equivariant
isomorphism. If `L` is a `Γ`-stable submodule of `L₀` containing `p^n L₀`, `n ≥ 1`, then `L` is
equivariantly isomorphic to the realization of a finite free `p`-saturated Fontaine–Laffaille
module over `W(k)`. -/
theorem TcrisHom.exists_pullback_realization_of_stable_sublattice
    (hp5 : 5 ≤ p)
    {k : Type u} [Field k] [CharP k p] [Fintype k]
    (ι : k →+* OFlat (p := p))
    {Γ : Type} [Group Γ] (ψ : Γ →* Gp p)
    (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (hψ_K0 : ∀ g : Gp p, (∀ x : k, g • ι x = ι x) → g ∈ Set.range ψ)
    (M : FLModule.{u, u} (WittVector p k) (wittFrob p k) p)
    [Module.Finite (WittVector p k) M.Carrier] [Module.Free (WittVector p k) M.Carrier]
    (hsat : ∀ (i : ℕ) (x : M.Carrier), (p : WittVector p k) • x ∈ M.fil i → x ∈ M.fil i)
    {L₀ : Type*} [AddCommGroup L₀] [Module ℤ_[p] L₀]
    (evalL : L₀ ≃ₗ[ℤ_[p]] TcrisHom M (AcrisUnramTarget (p := p) ι ψ hfix))
    (ρ : Γ → L₀ → L₀)
    (hequiv : ∀ (g : Γ) (ℓ : L₀), evalL (ρ g ℓ) =
      TcrisHom.galAction M (AcrisUnramTarget (p := p) ι ψ hfix) g (evalL ℓ))
    (L : Submodule ℤ_[p] L₀) (hL : ∀ (g : Γ) (ℓ : L₀), ℓ ∈ L → ρ g ℓ ∈ L)
    {n : ℕ} (hn : 1 ≤ n) (hpn : ∀ x : L₀, ((p : ℤ_[p]) ^ n) • x ∈ L) :
    ∃ (M' : FLModule.{u, u} (WittVector p k) (wittFrob p k) p)
      (_ : Module.Finite (WittVector p k) M'.Carrier)
      (_ : Module.Free (WittVector p k) M'.Carrier)
      (_ : ∀ (i : ℕ) (x : M'.Carrier), (p : WittVector p k) • x ∈ M'.fil i → x ∈ M'.fil i)
      (evalL' : L ≃ₗ[ℤ_[p]] TcrisHom M' (AcrisUnramTarget (p := p) ι ψ hfix)),
      ∀ (g : Γ) (ℓ : L), evalL' ⟨ρ g ℓ.1, hL g ℓ.1 ℓ.2⟩ =
        TcrisHom.galAction M' (AcrisUnramTarget (p := p) ι ψ hfix) g (evalL' ℓ) := by
  have : Fact p.Prime := ⟨hp.out⟩
  let P := AcrisUnramTarget (p := p) ι ψ hfix
  let Pn := AcrisModUnramTarget (p := p) ι n ψ hfix
  let f := TcrisHom.evalLModUnram (p := p) ι ψ hfix M hsat evalL.toLinearMap n
  let J := Ideal.span {(p : ℤ_[p]) ^ n} • (⊤ : Submodule ℤ_[p] L₀)
  let q := Submodule.mkQ J
  have hstrict := TcrisHom.exists_strictSubmodule_range_eq_evalLModUnram_image hp5 ι ψ hfix hψ_K0
    M hsat evalL.toLinearMap ρ hequiv L hL hn
  obtain ⟨K, hK, -, -⟩ := hstrict
  have hfbij : Function.Bijective f :=
    TcrisHom.evalLModUnram_bijective_of_evalL_bijective_unconditional (p := p) ι ψ hfix M hsat
      evalL.toLinearMap evalL.bijective n
  let M' := M.pullbackStrict hsat n K
  let μ₀ := TcrisHom.map P (M.pullbackStrictMulPow hsat n K)
  have hμ_inj : Function.Injective μ₀ :=
    TcrisHom.map_pullbackStrictMulPow_injective M hsat n K ι ψ hfix
  have hrange : ∀ t : TcrisHom (M.modPowWitt hsat n) Pn,
      t ∈ Set.range (TcrisHom.map Pn K.mkQHom) ↔ t ∈ Submodule.map f (Submodule.map q L) := by
    intro t
    rw [← AddMonoidHom.coe_range, hK]
    rfl
  have hJL : J ≤ L := by
    rw [Submodule.smul_le]
    intro a ha y _
    rcases Ideal.mem_span_singleton.mp ha with ⟨c, rfl⟩
    rw [mul_comm, mul_smul]
    exact L.smul_mem c (hpn y)
  have hkey : ∀ ℓ : L₀, ℓ ∈ L ↔ evalL ℓ ∈ Set.range μ₀ := by
    intro ℓ
    rw [TcrisHom.mem_range_map_pullbackStrictMulPow_iff]
    have hfq : f (q ℓ) = (TcrisHom.modPowWittEquiv (p := p) ι ψ hfix M hsat n).symm
        (TcrisHom.reduceAcrisToModUnram (p := p) ι ψ hfix M n (evalL ℓ)) := rfl
    rw [← hfq, hrange]
    constructor
    · intro hℓ
      exact ⟨q ℓ, ⟨ℓ, hℓ, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨ℓ', hℓ', rfl⟩, hfy⟩
      have hq : q ℓ' = q ℓ := hfbij.1 hfy
      have hdiff : ℓ' - ℓ ∈ J := (Submodule.Quotient.eq J).mp hq
      have hℓeq : ℓ = ℓ' - (ℓ' - ℓ) := by abel
      rw [hℓeq]
      exact L.sub_mem hℓ' (hJL hdiff)
  let μ : TcrisHom M' P →ₗ[ℤ_[p]] TcrisHom M P :=
    { toFun := μ₀
      map_add' := μ₀.map_add
      map_smul' := fun c t => by ext x; rfl }
  let eμ := LinearEquiv.ofInjective μ hμ_inj
  let g₀ : L →ₗ[ℤ_[p]] LinearMap.range μ :=
    (evalL.toLinearMap.comp L.subtype).codRestrict (LinearMap.range μ)
      (fun ℓ => (hkey ℓ.1).mp ℓ.2)
  let g : L →ₗ[ℤ_[p]] TcrisHom M' P := eμ.symm.toLinearMap.comp g₀
  have hg : ∀ ℓ : L, μ₀ (g ℓ) = evalL ℓ.1 := fun ℓ =>
    congrArg Subtype.val (eμ.apply_symm_apply (g₀ ℓ))
  have hg_bij : Function.Bijective g := by
    constructor
    · intro a b hab
      have h := congrArg μ₀ hab
      rw [hg, hg] at h
      exact Subtype.ext (evalL.injective h)
    · intro t
      obtain ⟨ℓ, hℓ⟩ := evalL.surjective (μ₀ t)
      have hℓL : ℓ ∈ L := (hkey ℓ).mpr ⟨t, hℓ.symm⟩
      exact ⟨⟨ℓ, hℓL⟩, hμ_inj ((hg ⟨ℓ, hℓL⟩).trans hℓ)⟩
  have : PerfectRing k p := inferInstance
  have hfin' : Module.Finite (WittVector p k) M'.Carrier :=
    (inferInstance : Module.Finite (WittVector p k) ↥(M.pullbackCarrier hsat n K))
  have hfree' : Module.Free (WittVector p k) M'.Carrier :=
    (inferInstance : Module.Free (WittVector p k) ↥(M.pullbackCarrier hsat n K))
  refine ⟨M', hfin', hfree', M.pullbackStrict_sat hsat n K, LinearEquiv.ofBijective g hg_bij, ?_⟩
  intro γ ℓ
  apply hμ_inj
  change μ₀ (g ⟨ρ γ ℓ.1, hL γ ℓ.1 ℓ.2⟩) = μ₀ (TcrisHom.galAction M' P γ (g ℓ))
  rw [hg, TcrisHom.map_galAction, hg, hequiv]

end New.Congruences.FontaineLaffaille
