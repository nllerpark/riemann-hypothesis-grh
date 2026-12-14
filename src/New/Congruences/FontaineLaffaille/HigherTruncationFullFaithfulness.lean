/-
Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
-/
import New.Congruences.FontaineLaffaille.HigherTruncationExactness
import New.Congruences.FontaineLaffaille.FiniteLevelOneCupVanishing

/-!
# Fullness and `Ext¹`-injectivity of the unramified realization at every truncation level

Let `k` be a finite field of characteristic `p ≥ 5`. For finite-length Fontaine–Laffaille modules
`M`, `N` over `W_m(k)`, `m ≥ 1`, the realization in `A_cris / p^m` is faithful, full on
Galois-equivariant maps, and injective on `Ext¹`
(`TcrisHom.unram_full_faithful_and_ext1Injective_level_finite`).

The proof is a double induction on the exponents of `M` and `N`.

* When both are killed by `p` they are inflations of level-one modules. Fullness is transported
  from the level-one theorem by `TcrisHom.unram_isFullOn_restrictScalars`. For `Ext¹`, the middle
  term of a Galois-split extension of two modules killed by `p` is itself killed by `p`
  (`TcrisHom.natCast_p_smul_eq_zero_of_galoisSplits`): its realization is killed by `p`, and the
  realization is faithful. Such an extension is therefore an inflation of an extension of
  level-one modules, and the level-one theorem applies
  (`TcrisHom.splits_of_ext1Injective_restrictScalars`).
* The inductive steps use the `p`-torsion submodule and the four upstream propagation lemmas
  along a strict short exact sequence, whose exactness hypotheses are supplied by
  `TcrisHom.map_surjective_unram_succ`.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1200000

namespace New.Congruences.FontaineLaffaille

open New New.Period New.Variety Ideal Submodule Nat TensorProduct

universe u v w

variable {p : ℕ} [hp : ThePrime p]

/-! ## Realizations of an extension killed by `m` on both sides -/

section Generic

variable {R : Type*} [CommRing R] {σ : R →+* R} {q : ℕ} {Γ : Type*} [Group Γ]

lemma TcrisHom.nsmul_toLinearMap_apply {M : FLModule R σ q} (P : FLPeriodTarget R σ q Γ)
    (m : ℕ) (t : TcrisHom M P) (x : M.Carrier) :
    (m • t).toLinearMap x = m • t.toLinearMap x := by
  induction m with
  | zero => rw [zero_nsmul, zero_nsmul]; rfl
  | succ m ih => rw [_root_.succ_nsmul, _root_.succ_nsmul, ← ih]; rfl

/-- Multiplication by a scalar fixed by `σ`, as an endomorphism of a Fontaine–Laffaille
module. -/
def FLModule.Hom.smulFixed (M : FLModule R σ q) (c : R) (hc : σ c = c) : FLModule.Hom M M where
  toLinearMap := c • LinearMap.id
  map_fil i := by
    rintro _ ⟨x, hx, rfl⟩
    exact Submodule.smul_mem _ c hx
  comm_divFrob i x := by
    change c • M.divFrob i x = M.divFrob i (c • x)
    rw [map_smulₛₗ, hc]

lemma FLModule.Hom.smulFixed_apply (M : FLModule R σ q) (c : R) (hc : σ c = c)
    (x : M.Carrier) : (FLModule.Hom.smulFixed M c hc).toLinearMap x = c • x := rfl

/-- In a Galois-split strict short exact sequence `0 → A → E → B → 0` with `A` and `B` killed by
a natural number `m`, every realization of `E` vanishes on `m • E`. -/
theorem TcrisHom.apply_natCast_smul_eq_zero_of_galoisSplits (P : FLPeriodTarget R σ q Γ)
    {A E B : FLModule R σ q} (S : FLModule.StrictShortExact A E B) (m : ℕ)
    (hA : ∀ a : A.Carrier, (m : R) • a = 0) (hB : ∀ b : B.Carrier, (m : R) • b = 0)
    (hsplit : TcrisHom.UnramGaloisSplits P S) (t : TcrisHom E P) (x : E.Carrier) :
    t.toLinearMap ((m : R) • x) = 0 := by
  obtain ⟨τ, -, hτ⟩ := hsplit
  have hT : ∀ (s : TcrisHom E P) (y : E.Carrier),
      (m • s).toLinearMap y = s.toLinearMap ((m : R) • y) := by
    intro s y
    rw [TcrisHom.nsmul_toLinearMap_apply, map_smul, Nat.cast_smul_eq_nsmul]
  let t' : TcrisHom E P := t - TcrisHom.map P S.π (τ t)
  have hτt' : τ t' = 0 := by
    change τ (t - TcrisHom.map P S.π (τ t)) = 0
    rw [map_sub, hτ, sub_self]
  have h1 : TcrisHom.map P S.ι (m • t') = 0 := by
    ext a
    change (m • t').toLinearMap (S.ι.toLinearMap a) = 0
    rw [hT, ← map_smul, hA, map_zero, map_zero]
  obtain ⟨s', hs'⟩ := (TcrisHom.map_ι_eq_zero_iff_exists_π P S (m • t')).mp h1
  have hs'0 : s' = 0 := by
    have h2 := hτ s'
    rw [hs', map_nsmul, hτt', nsmul_zero] at h2
    exact h2.symm
  have h3 : m • t' = 0 := by rw [← hs', hs'0, map_zero]
  have h5 : t'.toLinearMap ((m : R) • x) = 0 :=
    (hT t' x).symm.trans (by rw [h3]; rfl)
  have h6 : (TcrisHom.map P S.π (τ t)).toLinearMap ((m : R) • x) = 0 := by
    change (τ t).toLinearMap (S.π.toLinearMap ((m : R) • x)) = 0
    rw [map_smul, hB, map_zero]
  have h7 : t.toLinearMap ((m : R) • x) +
      -((TcrisHom.map P S.π (τ t)).toLinearMap ((m : R) • x)) = 0 := h5
  rw [h6, neg_zero, add_zero] at h7
  exact h7

end Generic

section Level

variable {k : Type u} [Field k] [CharP k p]

/-- The `p`-torsion submodule of a module killed by `p^{e+1}`, with the properties used in the
inductions on the exponent. -/
theorem FLModule.exists_strictSubmodule_p_torsion_devissage
    (hperf : Function.Surjective (frobenius k p)) (n : ℕ)
    {M : FLModule.{u, v} (@WittMod p ⟨hp.out⟩ k _ (n + 1))
      (@WittMod.frob p ⟨hp.out⟩ k _ _ (n + 1)) p}
    (hM_fl : IsFiniteLength (@WittMod p ⟨hp.out⟩ k _ (n + 1)) M.Carrier) (e : ℕ)
    (hMe : ∀ x : M.Carrier, (p : @WittMod p ⟨hp.out⟩ k _ (n + 1)) ^ (e + 1) • x = 0) :
    ∃ K : FLModule.StrictSubmodule M,
      IsFiniteLength (@WittMod p ⟨hp.out⟩ k _ (n + 1)) K.toFLModule.Carrier ∧
      (∀ b : K.toFLModule.Carrier, (p : @WittMod p ⟨hp.out⟩ k _ (n + 1)) • b = 0) ∧
      IsFiniteLength (@WittMod p ⟨hp.out⟩ k _ (n + 1)) K.quotientFL.Carrier ∧
      (∀ y : K.quotientFL.Carrier, (p : @WittMod p ⟨hp.out⟩ k _ (n + 1)) ^ e • y = 0) := by
  have : Fact p.Prime := ⟨hp.out⟩
  obtain ⟨K, hK⟩ := FLModule.exists_strictSubmodule_p_torsion hperf n hM_fl
  refine ⟨K, IsFiniteLength.of_injective hM_fl (f := K.carrier.subtype) Subtype.val_injective,
    fun b => Subtype.ext ((hK b.1).mp b.2),
    IsFiniteLength.of_surjective hM_fl (f := K.carrier.mkQ) (Submodule.mkQ_surjective _),
    fun y => ?_⟩
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective K.carrier y
  have hmem : (p : WittMod p k (n + 1)) ^ e • x ∈ K.carrier := by
    rw [hK, smul_smul, ← _root_.pow_succ']
    exact hMe x
  exact (map_smul K.carrier.mkQ _ x).symm.trans ((Submodule.Quotient.mk_eq_zero _).mpr hmem)

/-- **The middle term of a Galois-split extension of modules killed by `p` is killed by `p`.** -/
theorem TcrisHom.natCast_p_smul_eq_zero_of_galoisSplits
    (hperf : Function.Surjective (frobenius k p)) (ι : k →+* OFlat (p := p))
    {m : ℕ} (hm : 1 ≤ m)
    {Γ : Type w} [Group Γ] (ψ : Γ →* Gp p) (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    {A E B : FLModule.{u, v} (@WittMod p ⟨hp.out⟩ k _ m) (@WittMod.frob p ⟨hp.out⟩ k _ _ m) p}
    (hA_fl : IsFiniteLength (@WittMod p ⟨hp.out⟩ k _ m) A.Carrier)
    (hB_fl : IsFiniteLength (@WittMod p ⟨hp.out⟩ k _ m) B.Carrier)
    (hA : ∀ a : A.Carrier, (p : @WittMod p ⟨hp.out⟩ k _ m) • a = 0)
    (hB : ∀ b : B.Carrier, (p : @WittMod p ⟨hp.out⟩ k _ m) • b = 0)
    (S : FLModule.StrictShortExact A E B)
    (hsplit : TcrisHom.UnramGaloisSplits (AcrisModUnramTarget (p := p) ι m ψ hfix) S)
    (x : E.Carrier) : (p : @WittMod p ⟨hp.out⟩ k _ m) • x = 0 := by
  have : Fact p.Prime := ⟨hp.out⟩
  have hE_fl : IsFiniteLength (WittMod p k m) E.Carrier := Module.length_ne_top_iff.mp (by
    intro h
    rw [S.length_eq] at h
    rcases ENat.add_eq_top.mp h with h | h
    · exact Module.length_ne_top_iff.mpr hA_fl h
    · exact Module.length_ne_top_iff.mpr hB_fl h)
  let u : FLModule.Hom E E :=
    FLModule.Hom.smulFixed E (p : WittMod p k m) (map_natCast (WittMod.frob p k m) p)
  have hu : TcrisHom.map (AcrisModUnramTarget (p := p) ι m ψ hfix) u =
      TcrisHom.map (AcrisModUnramTarget (p := p) ι m ψ hfix) (FLModule.Hom.zero E E) := by
    ext t y
    change t.toLinearMap ((p : WittMod p k m) • y) = t.toLinearMap 0
    rw [TcrisHom.apply_natCast_smul_eq_zero_of_galoisSplits _ S p hA hB hsplit t y, map_zero]
  have h0 := TcrisHom.map_injective_unram_level hperf ι hm ψ hfix hE_fl hE_fl hu
  exact congrArg (fun v : FLModule.Hom E E => v.toLinearMap x) h0

end Level

/-! ## The case of two modules killed by `p` -/

section FiniteField

variable (hp5 : 5 ≤ p) {k : Type u} [Field k] [CharP k p] [Fintype k]
  (hperf : Function.Surjective (frobenius k p)) (ι : k →+* OFlat (p := p)) (n : ℕ)
  {Γ : Type} [Group Γ] (ψ : Γ →* Gp p) (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
  (hψ_K0 : ∀ g : Gp p, (∀ x : k, g • ι x = ι x) → g ∈ Set.range ψ)

include hp5 hψ_K0 in
/-- Fullness for inflations of level-one modules. -/
theorem TcrisHom.unram_isFullOn_inflOne
    {X Y : FLModule.{u, u} (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p}
    (hX : IsFiniteLength (@WittMod p ⟨hp.out⟩ k _ 1) X.Carrier)
    (hY : IsFiniteLength (@WittMod p ⟨hp.out⟩ k _ 1) Y.Carrier) :
    TcrisHom.UnramIsFullOn (AcrisModUnramTarget (p := p) ι (n + 1) ψ hfix)
      (X.inflOne hperf n) (Y.inflOne hperf n) :=
  TcrisHom.unram_isFullOn_restrictScalars (WittMod.projOne (p := p) k n)
    (WittMod.projOne_frob (p := p) k n) (WittMod.frob_one_surjective (p := p) k hperf)
    (AcrisModUnramTarget.levelEmbedding ι n ψ hfix) (WittMod.projOne_surjective (p := p) k n)
    (WittMod.natCast_p_one_eq_zero k)
    (TcrisHom.unram_full_faithful_and_ext1Injective_wittModOne_finite hp5 hperf ι ψ hfix hψ_K0
      hX hY).2.1

include hp5 hψ_K0 in
/-- `Ext¹`-injectivity for inflations of level-one modules. -/
theorem TcrisHom.unram_ext1Injective_inflOne
    {X Y : FLModule.{u, u} (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p}
    (hX : IsFiniteLength (@WittMod p ⟨hp.out⟩ k _ 1) X.Carrier)
    (hY : IsFiniteLength (@WittMod p ⟨hp.out⟩ k _ 1) Y.Carrier) :
    TcrisHom.UnramExt1Injective.{u, u, 0, 0} (AcrisModUnramTarget (p := p) ι (n + 1) ψ hfix)
      (X.inflOne hperf n) (Y.inflOne hperf n) := by
  have : Fact p.Prime := ⟨hp.out⟩
  intro E₀ S₀ hsplit
  have hE₀ : ∀ x : E₀.Carrier, (p : WittMod p k (n + 1)) • x = 0 :=
    TcrisHom.natCast_p_smul_eq_zero_of_galoisSplits hperf ι (Nat.le_add_left 1 n) ψ hfix
      (FLModule.isFiniteLength_inflOne hperf n Y hY) (FLModule.isFiniteLength_inflOne hperf n X hX)
      (FLModule.inflOne_p_smul hperf n Y) (FLModule.inflOne_p_smul hperf n X) S₀ hsplit
  have hker : ∀ r : WittMod p k (n + 1), WittMod.projOne (p := p) k n r = 0 →
      ∀ x : E₀.Carrier, r • x = 0 := by
    intro r hr x
    obtain ⟨d, rfl⟩ := WittMod.exists_eq_p_mul_of_projOne_eq_zero k n r hr
    rw [mul_comm, mul_smul, hE₀, smul_zero]
  exact TcrisHom.splits_of_ext1Injective_restrictScalars (WittMod.projOne (p := p) k n)
    (WittMod.projOne_frob (p := p) k n) (WittMod.frob_one_surjective (p := p) k hperf)
    (AcrisModUnramTarget.levelEmbedding ι n ψ hfix) (WittMod.projOne_surjective (p := p) k n)
    (WittMod.natCast_p_one_eq_zero k)
    (TcrisHom.unram_full_faithful_and_ext1Injective_wittModOne_finite hp5 hperf ι ψ hfix hψ_K0
      hX hY).2.2 S₀ hker hsplit

/-! ## The induction on the exponents -/

include hp5 hperf hψ_K0 in
/-- **Fullness and `Ext¹`-injectivity over `W_{n+1}(k)`.** -/
theorem TcrisHom.unram_full_and_ext1Injective_succ_finite
    {M N : FLModule.{u, u} (@WittMod p ⟨hp.out⟩ k _ (n + 1))
      (@WittMod.frob p ⟨hp.out⟩ k _ _ (n + 1)) p}
    (hM_fl : IsFiniteLength (@WittMod p ⟨hp.out⟩ k _ (n + 1)) M.Carrier)
    (hN_fl : IsFiniteLength (@WittMod p ⟨hp.out⟩ k _ (n + 1)) N.Carrier) :
    TcrisHom.UnramIsFullOn (AcrisModUnramTarget (p := p) ι (n + 1) ψ hfix) M N ∧
      TcrisHom.UnramExt1Injective.{u, u, 0, 0}
        (AcrisModUnramTarget (p := p) ι (n + 1) ψ hfix) M N := by
  have : Fact p.Prime := ⟨hp.out⟩
  -- both modules killed by `p`
  have base : ∀ {M N : FLModule.{u, u} (WittMod p k (n + 1)) (WittMod.frob p k (n + 1)) p},
      IsFiniteLength (WittMod p k (n + 1)) M.Carrier →
      IsFiniteLength (WittMod p k (n + 1)) N.Carrier →
      (∀ x : M.Carrier, (p : WittMod p k (n + 1)) • x = 0) →
      (∀ y : N.Carrier, (p : WittMod p k (n + 1)) • y = 0) →
      TcrisHom.UnramIsFullOn (AcrisModUnramTarget (p := p) ι (n + 1) ψ hfix) M N ∧
        TcrisHom.UnramExt1Injective.{u, u, 0, 0}
          (AcrisModUnramTarget (p := p) ι (n + 1) ψ hfix) M N := by
    intro M N hM hN hpM hpN
    obtain ⟨X, ⟨eM⟩, hX⟩ := FLModule.exists_iso_inflOne_of_p_torsion hperf n M hpM
    obtain ⟨Y, ⟨eN⟩, hY⟩ := FLModule.exists_iso_inflOne_of_p_torsion hperf n N hpN
    exact ⟨TcrisHom.unram_isFullOn_of_iso _ eM eN
        (TcrisHom.unram_isFullOn_inflOne hp5 hperf ι n ψ hfix hψ_K0 (hX hM) (hY hN)),
      TcrisHom.unram_ext1Injective_of_iso _ eM eN
        (TcrisHom.unram_ext1Injective_inflOne hp5 hperf ι n ψ hfix hψ_K0 (hX hM) (hY hN))⟩
  -- the first module killed by `p`, induction on the exponent of the second
  have step₁ : ∀ (b : ℕ)
      {M N : FLModule.{u, u} (WittMod p k (n + 1)) (WittMod.frob p k (n + 1)) p},
      IsFiniteLength (WittMod p k (n + 1)) M.Carrier →
      IsFiniteLength (WittMod p k (n + 1)) N.Carrier →
      (∀ x : M.Carrier, (p : WittMod p k (n + 1)) • x = 0) →
      (∀ y : N.Carrier, (p : WittMod p k (n + 1)) ^ b • y = 0) →
      TcrisHom.UnramIsFullOn (AcrisModUnramTarget (p := p) ι (n + 1) ψ hfix) M N ∧
        TcrisHom.UnramExt1Injective.{u, u, 0, 0}
          (AcrisModUnramTarget (p := p) ι (n + 1) ψ hfix) M N := by
    intro b
    induction b with
    | zero =>
      intro M N _ _ _ hN0
      have hsub : Subsingleton N.Carrier := ⟨fun y₁ y₂ => by
        have h1 := hN0 y₁
        have h2 := hN0 y₂
        rw [_root_.pow_zero, one_smul] at h1 h2
        rw [h1, h2]⟩
      exact ⟨TcrisHom.unram_isFullOn_of_subsingleton_right _ hsub,
        TcrisHom.unram_ext1Injective_of_subsingleton_right _ hsub⟩
    | succ b ih =>
      intro M N hM hN hpM hNb
      obtain ⟨K, hK_fl, hK_p, hQ_fl, hQ_p⟩ :=
        FLModule.exists_strictSubmodule_p_torsion_devissage hperf n hN b hNb
      obtain ⟨hFullK, hExtK⟩ := base hM hK_fl hpM hK_p
      obtain ⟨hFullQ, hExtQ⟩ := ih hM hQ_fl hpM hQ_p
      have hSurj := TcrisHom.map_surjective_unram_succ hperf ι n ψ hfix hQ_fl K.strictShortExact
      exact ⟨TcrisHom.unram_full_of_strictShortExact_right _ K.strictShortExact
          (TcrisHom.map_ι_eq_zero_iff_exists_π _ K.strictShortExact) hSurj hFullK hFullQ hExtK,
        TcrisHom.unram_ext1Injective_of_strictShortExact_right _ K.strictShortExact hSurj
          (fun S => TcrisHom.map_surjective_unram_succ hperf ι n ψ hfix hM S)
          hFullQ hExtK hExtQ⟩
  -- induction on the exponent of the first module
  have step₂ : ∀ (a : ℕ)
      {M N : FLModule.{u, u} (WittMod p k (n + 1)) (WittMod.frob p k (n + 1)) p},
      IsFiniteLength (WittMod p k (n + 1)) M.Carrier →
      IsFiniteLength (WittMod p k (n + 1)) N.Carrier →
      (∀ x : M.Carrier, (p : WittMod p k (n + 1)) ^ a • x = 0) →
      TcrisHom.UnramIsFullOn (AcrisModUnramTarget (p := p) ι (n + 1) ψ hfix) M N ∧
        TcrisHom.UnramExt1Injective.{u, u, 0, 0}
          (AcrisModUnramTarget (p := p) ι (n + 1) ψ hfix) M N := by
    intro a
    induction a with
    | zero =>
      intro M N _ _ hM0
      have hsub : Subsingleton M.Carrier := ⟨fun x₁ x₂ => by
        have h1 := hM0 x₁
        have h2 := hM0 x₂
        rw [_root_.pow_zero, one_smul] at h1 h2
        rw [h1, h2]⟩
      exact ⟨TcrisHom.unram_isFullOn_of_subsingleton_left _ hsub,
        TcrisHom.unram_ext1Injective_of_subsingleton_left _ hsub⟩
    | succ a ih =>
      intro M N hM hN hMa
      obtain ⟨K, hK_fl, hK_p, hQ_fl, hQ_p⟩ :=
        FLModule.exists_strictSubmodule_p_torsion_devissage hperf n hM a hMa
      obtain ⟨hFullK, hExtK⟩ := step₁ (n + 1) hK_fl hN hK_p
        (fun y => by rw [WittMod.natCast_p_pow_succ_eq_zero, zero_smul])
      obtain ⟨hFullQ, hExtQ⟩ := ih hQ_fl hN hQ_p
      exact ⟨TcrisHom.unram_full_of_strictShortExact_left _ K.strictShortExact
          hFullK hFullQ hExtQ,
        TcrisHom.unram_ext1Injective_of_strictShortExact_left _ K.strictShortExact
          (fun S => TcrisHom.map_surjective_unram_succ hperf ι n ψ hfix hM S)
          hFullK hExtK hExtQ⟩
  exact step₂ (n + 1) hM_fl hN_fl
    (fun x => by rw [WittMod.natCast_p_pow_succ_eq_zero, zero_smul])

end FiniteField

/-- **Full faithfulness and `Ext¹`-injectivity of the unramified realization at every truncation
level.** Let `k` be a finite field of characteristic `p ≥ 5`, `m ≥ 1`, and let `ψ : Γ → G_{Q_p}`
have image containing the stabilizer of `k`. For finite-length Fontaine–Laffaille modules `M`,
`N` over `W_m(k)`, the realization in `A_cris / p^m` is injective on morphisms, every
Galois-equivariant map of realizations comes from a morphism, and every Galois-split strict
extension splits. -/
theorem TcrisHom.unram_full_faithful_and_ext1Injective_level_finite
    (hp5 : 5 ≤ p)
    {k : Type u} [Field k] [CharP k p] [Fintype k]
    (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p)) {m : ℕ} (hm : 1 ≤ m)
    {Γ : Type} [Group Γ] (ψ : Γ →* Gp p)
    (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (hψ_K0 : ∀ g : Gp p, (∀ x : k, g • ι x = ι x) → g ∈ Set.range ψ)
    {M N : FLModule.{u, u} (@WittMod p ⟨hp.out⟩ k _ m) (@WittMod.frob p ⟨hp.out⟩ k _ _ m) p}
    (hM_fl : IsFiniteLength (@WittMod p ⟨hp.out⟩ k _ m) M.Carrier)
    (hN_fl : IsFiniteLength (@WittMod p ⟨hp.out⟩ k _ m) N.Carrier) :
    let P := AcrisModUnramTarget (p := p) ι m ψ hfix
    Function.Injective (TcrisHom.map P (M := M) (N := N)) ∧
    TcrisHom.UnramIsFullOn P M N ∧ TcrisHom.UnramExt1Injective.{u, u, 0, 0} P M N := by
  intro P
  refine ⟨TcrisHom.map_injective_unram_level hperf ι hm ψ hfix hM_fl hN_fl, ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  exact TcrisHom.unram_full_and_ext1Injective_succ_finite hp5 hperf ι n ψ hfix hψ_K0 hM_fl hN_fl

end New.Congruences.FontaineLaffaille
