/-
Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
-/
import New.Congruences.FontaineLaffaille.ComparisonDataReduction

/-!
# Exactness on graded pieces from exactness of the realization

Let `M` be a finite-length Fontaine–Laffaille module over the truncated Witt vectors `W_m(k)` of a
perfect field, `m ≥ 1`, with realization `T_cris^*(M)` in `A_cris / p^m`.

* `TcrisHom.eq_zero_of_forall_apply_eq_zero`: the realizations of `M` separate the points of
  `M`.
* `FLModule.Hom.mem_range_of_realization_exact`: for endomorphisms `u`, `v` of `M`, if every
  realization killed by `u` factors through `v`, then the kernel of `v` is contained in the image
  of `u`.
* `FLModule.Hom.exists_add_of_realization_exact`: the same statement on the graded pieces. If
  `x ∈ Fil^i M` and `v x ∈ Fil^{i+1} M`, then `x ∈ u (Fil^i M) + Fil^{i+1} M`.

The proofs use that stable submodules are strict, that the realization is exact and does not kill
a nonzero module, and that morphisms are strict.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1200000

namespace New.Congruences.FontaineLaffaille

open New New.Period New.Lift New.Variety

universe u v w

variable {p : ℕ} [hp : ThePrime p]

section Exactness

variable {k : Type u} [Field k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
  (ι : k →+* OFlat (p := p)) {m : ℕ} (hm : 1 ≤ m)
  {Γ : Type w} [Group Γ] (ψ : Γ →* Gp p) (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)

include hperf hm in
/-- **Realizations separate points.** An element of a finite-length Fontaine–Laffaille module
on which every realization vanishes is zero. -/
theorem TcrisHom.eq_zero_of_forall_apply_eq_zero
    {N : FLModule.{u, v} (@WittMod p ⟨hp.out⟩ k _ m) (@WittMod.frob p ⟨hp.out⟩ k _ _ m) p}
    (hN : IsFiniteLength (@WittMod p ⟨hp.out⟩ k _ m) N.Carrier) (y : N.Carrier)
    (hy : ∀ g : TcrisHom N (AcrisModUnramTarget (p := p) ι m ψ hfix), g.toLinearMap y = 0) :
    y = 0 := by
  have : Fact p.Prime := ⟨hp.out⟩
  let P := AcrisModUnramTarget (p := p) ι m ψ hfix
  let C : Submodule (WittMod p k m) N.Carrier :=
    { carrier := {z | ∀ g : TcrisHom N P, g.toLinearMap z = 0}
      add_mem' := fun {a b} ha hb g => by rw [map_add, ha g, hb g, add_zero]
      zero_mem' := fun g => map_zero _
      smul_mem' := fun c z hz g => by rw [map_smul, hz g, smul_zero] }
  have hstable : ∀ (i : ℕ) (x : N.fil i), x.1 ∈ C → N.divFrob i x ∈ C := by
    intro i x hx g
    by_cases hi : i ≤ p - 1
    · rw [g.comm_divFrob i hi x]
      have h0 : (⟨g.toLinearMap x.1, g.map_fil i hi ⟨x.1, x.2, rfl⟩⟩ : P.fil i) = 0 :=
        Subtype.ext (hx g)
      rw [h0, map_zero]
    · have hbot : N.fil i = ⊥ := N.toFilteredModule.fil_eq_bot_of_ge (by omega)
      have hx0 : x = 0 := by
        apply Subtype.ext
        have hx' : x.1 ∈ (⊥ : Submodule (WittMod p k m) N.Carrier) := hbot ▸ x.2
        exact (Submodule.mem_bot _).mp hx'
      rw [hx0, map_zero, map_zero]
  obtain ⟨K, hK⟩ := FLModule.StrictSubmodule.exists_of_stable hperf hm hN C hstable
  by_contra hy0
  have hyK : y ∈ K.carrier := by rw [hK]; exact hy
  have hnt : Nontrivial K.toFLModule.Carrier :=
    ⟨⟨⟨y, hyK⟩, 0, fun h => hy0 (congrArg Subtype.val h)⟩⟩
  have hKfl : IsFiniteLength (WittMod p k m) K.toFLModule.Carrier :=
    isFiniteLength_submodule hN K.carrier
  have hQfl : IsFiniteLength (WittMod p k m) K.quotientFL.Carrier :=
    isFiniteLength_quotient hN K.carrier
  have hzero : ∀ t : TcrisHom K.toFLModule P, t = 0 := by
    intro t
    obtain ⟨g, rfl⟩ := TcrisHom.map_surjective_unram_level hperf ι hm ψ hfix hQfl
      K.strictShortExact t
    ext ⟨z, hz⟩
    have hzC : z ∈ C := by rw [← hK]; exact hz
    exact hzC g
  obtain ⟨t, t', htt'⟩ :=
    (TcrisHom.nontrivial_unram_level hperf ι hm ψ hfix hKfl hnt).exists_pair_ne
  exact htt' ((hzero t).trans (hzero t').symm)

include hperf hm in
/-- **Exactness of the realization gives exactness.** For endomorphisms `u`, `v` of a
finite-length Fontaine–Laffaille module, if every realization killed by `u` factors through `v`,
then the kernel of `v` lies in the image of `u`. -/
theorem FLModule.Hom.mem_range_of_realization_exact
    {M : FLModule.{u, v} (@WittMod p ⟨hp.out⟩ k _ m) (@WittMod.frob p ⟨hp.out⟩ k _ _ m) p}
    (hM : IsFiniteLength (@WittMod p ⟨hp.out⟩ k _ m) M.Carrier)
    (u v : FLModule.Hom M M)
    (h : ∀ f : TcrisHom M (AcrisModUnramTarget (p := p) ι m ψ hfix),
      TcrisHom.map (AcrisModUnramTarget (p := p) ι m ψ hfix) u f = 0 →
        ∃ g : TcrisHom M (AcrisModUnramTarget (p := p) ι m ψ hfix),
          f = TcrisHom.map (AcrisModUnramTarget (p := p) ι m ψ hfix) v g)
    (x : M.Carrier) (hx : v.toLinearMap x = 0) : x ∈ LinearMap.range u.toLinearMap := by
  have : Fact p.Prime := ⟨hp.out⟩
  let P := AcrisModUnramTarget (p := p) ι m ψ hfix
  obtain ⟨I, hI⟩ := FLModule.Hom.exists_strictSubmodule_range hperf hm hM hM u
  have hQ : IsFiniteLength (WittMod p k m) I.quotientFL.Carrier :=
    isFiniteLength_quotient hM I.carrier
  have h0 : I.mkQHom.toLinearMap x = 0 := by
    apply TcrisHom.eq_zero_of_forall_apply_eq_zero hperf ι hm ψ hfix hQ
    intro g
    have hkill : TcrisHom.map P u (TcrisHom.map P I.mkQHom g) = 0 := by
      ext y
      have hy : I.mkQHom.toLinearMap (u.toLinearMap y) = 0 := by
        change I.carrier.mkQ (u.toLinearMap y) = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hI]
        exact ⟨y, rfl⟩
      change g.toLinearMap (I.mkQHom.toLinearMap (u.toLinearMap y)) = 0
      rw [hy, map_zero]
    obtain ⟨g', hg'⟩ := h (TcrisHom.map P I.mkQHom g) hkill
    have hval := congrArg (fun t : TcrisHom M P => t.toLinearMap x) hg'
    change g.toLinearMap (I.mkQHom.toLinearMap x) = g'.toLinearMap (v.toLinearMap x) at hval
    rw [hval, hx, map_zero]
  have hxI : x ∈ I.carrier := by
    change I.carrier.mkQ x = 0 at h0
    rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
  rw [hI] at hxI
  exact hxI

include hperf hm in
/-- **Exactness on graded pieces.** Under the hypothesis of
`FLModule.Hom.mem_range_of_realization_exact`, an element `x` of `Fil^i` with `v x ∈ Fil^{i+1}`
lies in `u (Fil^i) + Fil^{i+1}`. -/
theorem FLModule.Hom.exists_add_of_realization_exact
    {M : FLModule.{u, v} (@WittMod p ⟨hp.out⟩ k _ m) (@WittMod.frob p ⟨hp.out⟩ k _ _ m) p}
    (hM : IsFiniteLength (@WittMod p ⟨hp.out⟩ k _ m) M.Carrier)
    (u v : FLModule.Hom M M)
    (h : ∀ f : TcrisHom M (AcrisModUnramTarget (p := p) ι m ψ hfix),
      TcrisHom.map (AcrisModUnramTarget (p := p) ι m ψ hfix) u f = 0 →
        ∃ g : TcrisHom M (AcrisModUnramTarget (p := p) ι m ψ hfix),
          f = TcrisHom.map (AcrisModUnramTarget (p := p) ι m ψ hfix) v g)
    (i : ℕ) (x : M.Carrier) (hx : x ∈ M.fil i) (hvx : v.toLinearMap x ∈ M.fil (i + 1)) :
    ∃ z ∈ M.fil i, ∃ y ∈ M.fil (i + 1), x = u.toLinearMap z + y := by
  have : Fact p.Prime := ⟨hp.out⟩
  have hsv := FLModule.Hom.isStrict_wittMod (p := p) hperf hm hM hM v (i + 1)
  have hsu := FLModule.Hom.isStrict_wittMod (p := p) hperf hm hM hM u i
  have h1 : v.toLinearMap x ∈ Submodule.map v.toLinearMap (M.fil (i + 1)) := by
    rw [hsv]
    exact ⟨hvx, x, rfl⟩
  obtain ⟨y, hy, hyx⟩ := h1
  have h2 : v.toLinearMap (x - y) = 0 := by rw [map_sub, hyx, sub_self]
  have h3 := FLModule.Hom.mem_range_of_realization_exact hperf ι hm ψ hfix hM u v h (x - y) h2
  have h4 : x - y ∈ Submodule.map u.toLinearMap (M.fil i) := by
    rw [hsu]
    exact ⟨(M.fil i).sub_mem hx (M.fil_antitone (Nat.le_succ i) hy), h3⟩
  obtain ⟨z, hz, hzx⟩ := h4
  refine ⟨z, hz, y, hy, ?_⟩
  rw [hzx]
  abel

end Exactness

end New.Congruences.FontaineLaffaille
