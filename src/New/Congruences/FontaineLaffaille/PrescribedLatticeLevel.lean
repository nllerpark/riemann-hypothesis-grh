/-
Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
-/
import New.Congruences.FontaineLaffaille.PrescribedLatticeLevelOne
import New.Congruences.FontaineLaffaille.ComparisonDataReduction

/-!
# The prescribed lattice at every truncation level

Let `M` be a finite `p`-saturated Fontaine–Laffaille module over `W(k)`, `k` a finite field, with
an equivariant evaluation `evalL : L₀ → T(M)` from a `ℤ_p`-module with an action of `Γ`. For a
`Γ`-stable submodule `L` of `L₀` and every `n ≥ 1`, the image of `L` under the mod-`p^n` evaluation
`L₀ / p^n → T(M / p^n)` is the image of the realization of a strict quotient of `M / p^n`
(`TcrisHom.exists_strictSubmodule_range_eq_evalLModUnram_image`).

This is the statement of `PrescribedLatticeLevelOne` at every level; the proof is the same, with
the level-`n` strict-image theorem `TcrisHom.subquotient_closure_level_finite` in place of the
level-one theorem.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1200000

namespace New.Congruences.FontaineLaffaille

open New New.Period New.Variety Ideal TensorProduct

universe u

variable {p : ℕ} [hp : ThePrime p]

/-- The reduction modulo `p^n` of a finite Fontaine–Laffaille module over `W(k)` is a finite
module over `W_n(k)`. -/
theorem FLModule.moduleFinite_modPowWitt_carrier
    {k : Type u} [CommRing k] [CharP k p]
    (M : FLModule (WittVector p k) (wittFrob p k) p)
    [Module.Finite (WittVector p k) M.Carrier]
    (hsat_p : ∀ (i : ℕ) (x : M.Carrier), (p : WittVector p k) • x ∈ M.fil i → x ∈ M.fil i)
    (n : ℕ) :
    Module.Finite (@WittMod p ⟨hp.out⟩ k _ n) (M.modPowWitt hsat_p n).Carrier := by
  have : Fact p.Prime := ⟨hp.out⟩
  let I : Ideal (WittVector p k) := Ideal.span {(p : WittVector p k) ^ n}
  let mkQ' : M.Carrier →ₛₗ[WittMod.mk p k n] (M.modPowWitt hsat_p n).Carrier :=
    { toFun := Submodule.mkQ (I • (⊤ : Submodule (WittVector p k) M.Carrier))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Finite.of_surjective mkQ'
    (Submodule.mkQ_surjective (I • (⊤ : Submodule (WittVector p k) M.Carrier)))

/-- **The prescribed lattice at level `n`.** For `p ≥ 5`, a finite field `k`, a finite
`p`-saturated Fontaine–Laffaille module `M` over `W(k)`, an equivariant evaluation
`evalL : L₀ → T(M)`, a `Γ`-stable submodule `L` of `L₀` and `n ≥ 1`, the image of `L` under the
mod-`p^n` evaluation is the image of the realization of a strict quotient of `M / p^n`. -/
theorem TcrisHom.exists_strictSubmodule_range_eq_evalLModUnram_image
    (hp5 : 5 ≤ p)
    {k : Type u} [Field k] [CharP k p] [Fintype k]
    (ι : k →+* OFlat (p := p))
    {Γ : Type} [Group Γ] (ψ : Γ →* Gp p)
    (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (hψ_K0 : ∀ g : Gp p, (∀ x : k, g • ι x = ι x) → g ∈ Set.range ψ)
    (M : FLModule.{u, u} (WittVector p k) (wittFrob p k) p)
    [Module.Finite (WittVector p k) M.Carrier]
    (hsat_p : ∀ (i : ℕ) (x : M.Carrier), (p : WittVector p k) • x ∈ M.fil i → x ∈ M.fil i)
    {L₀ : Type*} [AddCommGroup L₀] [Module ℤ_[p] L₀]
    (evalL : L₀ →ₗ[ℤ_[p]] TcrisHom M (AcrisUnramTarget (p := p) ι ψ hfix))
    (ρ : Γ → L₀ → L₀)
    (hequiv : ∀ (g : Γ) (ℓ : L₀), evalL (ρ g ℓ) =
      TcrisHom.galAction M (AcrisUnramTarget (p := p) ι ψ hfix) g (evalL ℓ))
    (L : Submodule ℤ_[p] L₀) (hL : ∀ (g : Γ) (ℓ : L₀), ℓ ∈ L → ρ g ℓ ∈ L)
    {n : ℕ} (hn : 1 ≤ n) :
    let P := AcrisModUnramTarget (p := p) ι n ψ hfix
    let f := TcrisHom.evalLModUnram (p := p) ι ψ hfix M hsat_p evalL n
    let q := Submodule.mkQ (Ideal.span {(p : ℤ_[p]) ^ n} • (⊤ : Submodule ℤ_[p] L₀))
    let W := (Submodule.map f (Submodule.map q L)).toAddSubgroup
    ∃ K : FLModule.StrictSubmodule (M.modPowWitt hsat_p n),
      (TcrisHom.map P K.mkQHom).range = W ∧
      Nonempty (TcrisHom K.quotientFL P ≃+ W) ∧
      Nonempty ((TcrisHom (M.modPowWitt hsat_p n) P ⧸ W) ≃+ TcrisHom K.toFLModule P) := by
  have : Fact p.Prime := ⟨hp.out⟩
  intro P f q W
  have hperf : Function.Surjective (frobenius k p) :=
    Finite.surjective_of_injective (frobenius_inj k p)
  have hfl : IsFiniteLength (WittMod p k n) (M.modPowWitt hsat_p n).Carrier :=
    isFiniteLength_wittMod_of_moduleFinite hperf n _
      (FLModule.moduleFinite_modPowWitt_carrier M hsat_p n)
  have hW : ∀ (g : Γ) (t : TcrisHom (M.modPowWitt hsat_p n) P),
      t ∈ W → TcrisHom.galAction (M.modPowWitt hsat_p n) P g t ∈ W := by
    rintro g _ ⟨_, ⟨ℓ, hℓ, rfl⟩, rfl⟩
    exact ⟨q (ρ g ℓ), ⟨ρ g ℓ, hL g ℓ hℓ, rfl⟩,
      (TcrisHom.galAction_evalLModUnram ι ψ hfix M hsat_p evalL ρ hequiv n g ℓ).symm⟩
  exact TcrisHom.subquotient_closure_level_finite (p := p) hp5 hperf ι hn ψ hfix hψ_K0 hfl W hW

end New.Congruences.FontaineLaffaille
