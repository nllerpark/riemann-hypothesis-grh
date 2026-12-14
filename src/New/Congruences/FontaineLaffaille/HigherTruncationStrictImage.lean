/-
Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
-/
import New.Congruences.FontaineLaffaille.HigherTruncationFullFaithfulness

/-!
# The strict-image theorem for the unramified realization at every truncation level

Let `k` be a finite field of characteristic `p ≥ 5` and `M` a finite-length Fontaine–Laffaille
module over `W_m(k)`, `m ≥ 1`. Every Galois-stable subgroup `W` of the realization of `M` in
`A_cris / p^m` is the realization of a strict quotient of `M`
(`TcrisHom.subquotient_closure_level_finite`), and `W` is the set of realizations that vanish on
the common kernel of `W` (`TcrisHom.mem_of_doubleAnnihilator_level_finite`).

The proof is by induction on the exponent of `M`.

* For `M` killed by `p`, the double-annihilator property is transported from the level-one theorem
  through the inflation equivalence (`TcrisHom.mem_of_doubleAnnihilator_restrictScalars`), and the
  criterion `TcrisHom.exists_strictSubmodule_range_eq_of_doubleAnnihilator`, valid at every
  level, produces the strict submodule.
* The inductive step is the lemma `TcrisHom.subquotient_closure_of_strictShortExact`
  applied to `0 → M[p] → M → M / M[p] → 0`; its exactness, fullness and `Ext¹`-injectivity
  hypotheses are the theorems of `HigherTruncationExactness` and
  `HigherTruncationFullFaithfulness`.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1200000

namespace New.Congruences.FontaineLaffaille

open New New.Period New.Variety Ideal Submodule Nat TensorProduct

universe u

variable {p : ℕ} [hp : ThePrime p]

/-- The double-annihilator property passes along an isomorphism of Fontaine–Laffaille
modules. -/
theorem TcrisHom.mem_of_doubleAnnihilator_of_iso
    {R : Type*} [CommRing R] {σ : R →+* R} {q : ℕ} {Γ : Type*} [Group Γ]
    (P : FLPeriodTarget R σ q Γ) {M M' : FLModule R σ q} (e : FLModule.Iso M M')
    (hDA : ∀ W' : AddSubgroup (TcrisHom M' P),
      (∀ (g : Γ) (t : TcrisHom M' P), t ∈ W' → TcrisHom.galAction M' P g t ∈ W') →
      ∀ t : TcrisHom M' P,
        (∀ x : M'.Carrier, (∀ w ∈ W', w.toLinearMap x = 0) → t.toLinearMap x = 0) → t ∈ W')
    (W : AddSubgroup (TcrisHom M P))
    (hW : ∀ (g : Γ) (t : TcrisHom M P), t ∈ W → TcrisHom.galAction M P g t ∈ W)
    (t : TcrisHom M P)
    (ht : ∀ x : M.Carrier, (∀ w ∈ W, w.toLinearMap x = 0) → t.toLinearMap x = 0) : t ∈ W := by
  let W' : AddSubgroup (TcrisHom M' P) := W.map (TcrisHom.map P e.inv)
  have hW' : ∀ (g : Γ) (t : TcrisHom M' P), t ∈ W' → TcrisHom.galAction M' P g t ∈ W' := by
    rintro g _ ⟨w, hw, rfl⟩
    exact ⟨TcrisHom.galAction M P g w, hW g w hw, by ext x; rfl⟩
  obtain ⟨w, hw, hwt⟩ := hDA W' hW' (TcrisHom.map P e.inv t) (by
    intro x hx
    change t.toLinearMap (e.inv.toLinearMap x) = 0
    apply ht
    intro w hw
    exact hx (TcrisHom.map P e.inv w) ⟨w, hw, rfl⟩)
  have hwt' : w = t := by
    ext y
    have h1 := congrArg (fun f : TcrisHom M' P => f.toLinearMap (e.hom.toLinearMap y)) hwt
    have h2 : e.inv.toLinearMap (e.hom.toLinearMap y) = y :=
      congrArg (fun f : FLModule.Hom M M => f.toLinearMap y) e.inv_hom
    change w.toLinearMap (e.inv.toLinearMap (e.hom.toLinearMap y)) =
      t.toLinearMap (e.inv.toLinearMap (e.hom.toLinearMap y)) at h1
    rwa [h2] at h1
  exact hwt' ▸ hw

section FiniteField

variable (hp5 : 5 ≤ p) {k : Type u} [Field k] [CharP k p] [Fintype k]
  (hperf : Function.Surjective (frobenius k p)) (ι : k →+* OFlat (p := p)) (n : ℕ)
  {Γ : Type} [Group Γ] (ψ : Γ →* Gp p) (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
  (hψ_K0 : ∀ g : Gp p, (∀ x : k, g • ι x = ι x) → g ∈ Set.range ψ)

include hp5 hψ_K0 in
/-- The double-annihilator property for inflations of level-one modules. -/
theorem TcrisHom.mem_of_doubleAnnihilator_inflOne
    {X : FLModule.{u, u} (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p}
    (hX : IsFiniteLength (@WittMod p ⟨hp.out⟩ k _ 1) X.Carrier)
    (W : AddSubgroup (TcrisHom (X.inflOne hperf n)
      (AcrisModUnramTarget (p := p) ι (n + 1) ψ hfix)))
    (hW : ∀ (g : Γ) (t : TcrisHom (X.inflOne hperf n)
        (AcrisModUnramTarget (p := p) ι (n + 1) ψ hfix)), t ∈ W →
      TcrisHom.galAction (X.inflOne hperf n)
        (AcrisModUnramTarget (p := p) ι (n + 1) ψ hfix) g t ∈ W)
    (t : TcrisHom (X.inflOne hperf n) (AcrisModUnramTarget (p := p) ι (n + 1) ψ hfix))
    (ht : ∀ x : (X.inflOne hperf n).Carrier,
      (∀ w ∈ W, w.toLinearMap x = 0) → t.toLinearMap x = 0) : t ∈ W :=
  TcrisHom.mem_of_doubleAnnihilator_restrictScalars (WittMod.projOne (p := p) k n)
    (WittMod.projOne_frob (p := p) k n) (WittMod.frob_one_surjective (p := p) k hperf)
    (AcrisModUnramTarget.levelEmbedding ι n ψ hfix) (WittMod.projOne_surjective (p := p) k n)
    (WittMod.natCast_p_one_eq_zero k) X
    (fun W₁ hW₁ t₁ ht₁ => by
      obtain ⟨K, hK, -⟩ := TcrisHom.subquotient_closure_wittModOne_finite hp5 hperf ι ψ hfix
        hψ_K0 hX W₁ hW₁
      exact TcrisHom.mem_of_vanishing_on_commonKernel_of_range_eq _ K W₁ hK t₁ ht₁)
    W hW t ht

include hp5 hperf hψ_K0 in
/-- **Strict image over `W_{n+1}(k)`.** Every Galois-stable subgroup of the realization of a
finite-length module is the realization of a strict quotient. -/
theorem TcrisHom.exists_strictSubmodule_range_eq_succ_finite
    {M : FLModule.{u, u} (@WittMod p ⟨hp.out⟩ k _ (n + 1))
      (@WittMod.frob p ⟨hp.out⟩ k _ _ (n + 1)) p}
    (hM_fl : IsFiniteLength (@WittMod p ⟨hp.out⟩ k _ (n + 1)) M.Carrier)
    (W : AddSubgroup (TcrisHom M (AcrisModUnramTarget (p := p) ι (n + 1) ψ hfix)))
    (hW : ∀ (g : Γ) (t : TcrisHom M (AcrisModUnramTarget (p := p) ι (n + 1) ψ hfix)),
      t ∈ W → TcrisHom.galAction M (AcrisModUnramTarget (p := p) ι (n + 1) ψ hfix) g t ∈ W) :
    ∃ K : FLModule.StrictSubmodule M,
      (TcrisHom.map (AcrisModUnramTarget (p := p) ι (n + 1) ψ hfix) K.mkQHom).range = W := by
  have : Fact p.Prime := ⟨hp.out⟩
  -- modules killed by `p`
  have base : ∀ {M : FLModule.{u, u} (WittMod p k (n + 1)) (WittMod.frob p k (n + 1)) p},
      IsFiniteLength (WittMod p k (n + 1)) M.Carrier →
      (∀ x : M.Carrier, (p : WittMod p k (n + 1)) • x = 0) →
      ∀ W : AddSubgroup (TcrisHom M (AcrisModUnramTarget (p := p) ι (n + 1) ψ hfix)),
      (∀ (g : Γ) (t : TcrisHom M (AcrisModUnramTarget (p := p) ι (n + 1) ψ hfix)),
        t ∈ W → TcrisHom.galAction M (AcrisModUnramTarget (p := p) ι (n + 1) ψ hfix) g t ∈ W) →
      ∃ K : FLModule.StrictSubmodule M,
        (TcrisHom.map (AcrisModUnramTarget (p := p) ι (n + 1) ψ hfix) K.mkQHom).range = W := by
    intro M hM hpM W hW
    obtain ⟨X, ⟨eM⟩, hX⟩ := FLModule.exists_iso_inflOne_of_p_torsion hperf n M hpM
    exact TcrisHom.exists_strictSubmodule_range_eq_of_doubleAnnihilator hperf
      (Nat.le_add_left 1 n) _ hM W
      (fun t ht => TcrisHom.mem_of_doubleAnnihilator_of_iso _ eM
        (fun W' hW' t' ht' => TcrisHom.mem_of_doubleAnnihilator_inflOne hp5 hperf ι n ψ hfix
          hψ_K0 (hX hM) W' hW' t' ht') W hW t ht)
  -- induction on the exponent
  have key : ∀ (e : ℕ)
      {M : FLModule.{u, u} (WittMod p k (n + 1)) (WittMod.frob p k (n + 1)) p},
      IsFiniteLength (WittMod p k (n + 1)) M.Carrier →
      (∀ x : M.Carrier, (p : WittMod p k (n + 1)) ^ e • x = 0) →
      ∀ W : AddSubgroup (TcrisHom M (AcrisModUnramTarget (p := p) ι (n + 1) ψ hfix)),
      (∀ (g : Γ) (t : TcrisHom M (AcrisModUnramTarget (p := p) ι (n + 1) ψ hfix)),
        t ∈ W → TcrisHom.galAction M (AcrisModUnramTarget (p := p) ι (n + 1) ψ hfix) g t ∈ W) →
      ∃ K : FLModule.StrictSubmodule M,
        (TcrisHom.map (AcrisModUnramTarget (p := p) ι (n + 1) ψ hfix) K.mkQHom).range = W := by
    intro e
    induction e with
    | zero =>
      intro M hM hM0 W hW
      refine base hM (fun x => ?_) W hW
      have h1 := hM0 x
      rw [_root_.pow_zero, one_smul] at h1
      rw [h1, smul_zero]
    | succ e ih =>
      intro M hM hMe W hW
      obtain ⟨K₀, hK₀_fl, hK₀_p, hQ₀_fl, hQ₀_p⟩ :=
        FLModule.exists_strictSubmodule_p_torsion_devissage hperf n hM e hMe
      have hW₂ : ∀ (g : Γ) (t : TcrisHom K₀.quotientFL
          (AcrisModUnramTarget (p := p) ι (n + 1) ψ hfix)),
          t ∈ W.comap (TcrisHom.map (AcrisModUnramTarget (p := p) ι (n + 1) ψ hfix)
            K₀.strictShortExact.π) →
          TcrisHom.galAction K₀.quotientFL (AcrisModUnramTarget (p := p) ι (n + 1) ψ hfix) g t ∈
            W.comap (TcrisHom.map (AcrisModUnramTarget (p := p) ι (n + 1) ψ hfix)
              K₀.strictShortExact.π) := by
        intro g t ht
        change TcrisHom.map (AcrisModUnramTarget (p := p) ι (n + 1) ψ hfix)
          K₀.strictShortExact.π (TcrisHom.galAction K₀.quotientFL
            (AcrisModUnramTarget (p := p) ι (n + 1) ψ hfix) g t) ∈ W
        rw [TcrisHom.map_galAction]
        exact hW g _ ht
      have hW₁ : ∀ (g : Γ) (t : TcrisHom K₀.toFLModule
          (AcrisModUnramTarget (p := p) ι (n + 1) ψ hfix)),
          t ∈ W.map (TcrisHom.map (AcrisModUnramTarget (p := p) ι (n + 1) ψ hfix)
            K₀.strictShortExact.ι) →
          TcrisHom.galAction K₀.toFLModule (AcrisModUnramTarget (p := p) ι (n + 1) ψ hfix) g t ∈
            W.map (TcrisHom.map (AcrisModUnramTarget (p := p) ι (n + 1) ψ hfix)
              K₀.strictShortExact.ι) := by
        rintro g _ ⟨w, hw, rfl⟩
        exact ⟨TcrisHom.galAction M (AcrisModUnramTarget (p := p) ι (n + 1) ψ hfix) g w,
          hW g w hw, by ext x; rfl⟩
      obtain ⟨K₂, hK₂⟩ := ih hQ₀_fl hQ₀_p _ hW₂
      obtain ⟨K₁, hK₁⟩ := base hK₀_fl hK₀_p _ hW₁
      have hK₂_fl : IsFiniteLength (WittMod p k (n + 1)) K₂.toFLModule.Carrier :=
        IsFiniteLength.of_injective hQ₀_fl (f := K₂.carrier.subtype) Subtype.val_injective
      have hK₁Q_fl : IsFiniteLength (WittMod p k (n + 1)) K₁.quotientFL.Carrier :=
        IsFiniteLength.of_surjective hK₀_fl (f := K₁.carrier.mkQ) (Submodule.mkQ_surjective _)
      obtain ⟨hFull, hExt⟩ := TcrisHom.unram_full_and_ext1Injective_succ_finite hp5 hperf ι n ψ
        hfix hψ_K0 hK₂_fl hK₁Q_fl
      obtain ⟨K, hK, -⟩ := TcrisHom.subquotient_closure_of_strictShortExact
        (AcrisModUnramTarget (p := p) ι (n + 1) ψ hfix) K₀.strictShortExact W hW K₂ hK₂ K₁ hK₁
        (TcrisHom.map_surjective_unram_succ hperf ι n ψ hfix hQ₀_fl K₀.strictShortExact)
        (fun E SE _ hsplit => hExt E SE hsplit) hFull
      exact ⟨K, hK⟩
  exact key (n + 1) hM_fl
    (fun x => by rw [WittMod.natCast_p_pow_succ_eq_zero, zero_smul]) W hW

end FiniteField

/-- **The strict-image theorem at every truncation level.** Let `k` be a finite field of
characteristic `p ≥ 5`, `m ≥ 1`, and let `ψ : Γ → G_{Q_p}` have image containing the stabilizer
of `k`. For a finite-length Fontaine–Laffaille module `M` over `W_m(k)`, every Galois-stable
subgroup `W` of the realization of `M` is the image of the realization of a strict quotient
`M ⧸ K`; the realization of `M ⧸ K` is `W` and the realization of `K` is the quotient by `W`. -/
theorem TcrisHom.subquotient_closure_level_finite
    (hp5 : 5 ≤ p)
    {k : Type u} [Field k] [CharP k p] [Fintype k]
    (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p)) {m : ℕ} (hm : 1 ≤ m)
    {Γ : Type} [Group Γ] (ψ : Γ →* Gp p)
    (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (hψ_K0 : ∀ g : Gp p, (∀ x : k, g • ι x = ι x) → g ∈ Set.range ψ)
    {M : FLModule.{u, u} (@WittMod p ⟨hp.out⟩ k _ m) (@WittMod.frob p ⟨hp.out⟩ k _ _ m) p}
    (hM_fl : IsFiniteLength (@WittMod p ⟨hp.out⟩ k _ m) M.Carrier)
    (W : AddSubgroup (TcrisHom M (AcrisModUnramTarget (p := p) ι m ψ hfix)))
    (hW : ∀ (g : Γ) (t : TcrisHom M (AcrisModUnramTarget (p := p) ι m ψ hfix)),
      t ∈ W → TcrisHom.galAction M (AcrisModUnramTarget (p := p) ι m ψ hfix) g t ∈ W) :
    let P := AcrisModUnramTarget (p := p) ι m ψ hfix
    ∃ K : FLModule.StrictSubmodule M,
      (TcrisHom.map P K.mkQHom).range = W ∧
      Nonempty (TcrisHom K.quotientFL P ≃+ W) ∧
      Nonempty ((TcrisHom M P ⧸ W) ≃+ TcrisHom K.toFLModule P) := by
  have : Fact p.Prime := ⟨hp.out⟩
  intro P
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  obtain ⟨K, hK⟩ := TcrisHom.exists_strictSubmodule_range_eq_succ_finite hp5 hperf ι n ψ hfix
    hψ_K0 hM_fl W hW
  have hQ_fl : IsFiniteLength (WittMod p k (n + 1)) K.quotientFL.Carrier :=
    isFiniteLength_quotient hM_fl K.carrier
  have hsurj := TcrisHom.map_surjective_unram_succ hperf ι n ψ hfix hQ_fl K.strictShortExact
  have heq := TcrisHom.subquotient_equivs_of_realizes P K W hK hsurj
  exact ⟨K, hK, ⟨heq.1⟩, ⟨heq.2⟩⟩

/-- **The double-annihilator property at every truncation level.** A Galois-stable subgroup `W`
of the realization of `M` contains every realization that vanishes on the common kernel
of `W`. -/
theorem TcrisHom.mem_of_doubleAnnihilator_level_finite
    (hp5 : 5 ≤ p)
    {k : Type u} [Field k] [CharP k p] [Fintype k]
    (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p)) {m : ℕ} (hm : 1 ≤ m)
    {Γ : Type} [Group Γ] (ψ : Γ →* Gp p)
    (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (hψ_K0 : ∀ g : Gp p, (∀ x : k, g • ι x = ι x) → g ∈ Set.range ψ)
    {M : FLModule.{u, u} (@WittMod p ⟨hp.out⟩ k _ m) (@WittMod.frob p ⟨hp.out⟩ k _ _ m) p}
    (hM_fl : IsFiniteLength (@WittMod p ⟨hp.out⟩ k _ m) M.Carrier)
    (W : AddSubgroup (TcrisHom M (AcrisModUnramTarget (p := p) ι m ψ hfix)))
    (hW : ∀ (g : Γ) (t : TcrisHom M (AcrisModUnramTarget (p := p) ι m ψ hfix)),
      t ∈ W → TcrisHom.galAction M (AcrisModUnramTarget (p := p) ι m ψ hfix) g t ∈ W)
    (t : TcrisHom M (AcrisModUnramTarget (p := p) ι m ψ hfix))
    (ht : ∀ x : M.Carrier, (∀ w ∈ W, w.toLinearMap x = 0) → t.toLinearMap x = 0) : t ∈ W := by
  obtain ⟨K, hK, -⟩ := TcrisHom.subquotient_closure_level_finite hp5 hperf ι hm ψ hfix hψ_K0
    hM_fl W hW
  exact TcrisHom.mem_of_vanishing_on_commonKernel_of_range_eq _ K W hK t ht

end New.Congruences.FontaineLaffaille
