/-
Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
-/
import New.Congruences.FontaineLaffaille.FiniteLevelOneCupVanishing
import New.Congruences.FontaineLaffaille.O3UnramifiedRealization

/-!
# The prescribed lattice at level one

Let `M` be a finite `p`-saturated Fontaine–Laffaille module over `W(k)`, `k` a finite field, with
an equivariant evaluation `evalL : L₀ → T(M)` from a `ℤ_p`-module with an action of `Γ`. For a
`Γ`-stable submodule `L` of `L₀`, the image of `L` under the mod-`p` evaluation
`L₀ / p → T(M / p)` is the image of the realization of a strict quotient of `M / p`
(`TcrisHom.exists_strictSubmodule_range_eq_evalLModUnram_one_image`).

This is the level-one case of the strict-image statement for a prescribed lattice: only the
stability of `L` under `Γ` is used, and the divided-Frobenius closure and the generation condition
of the strict submodule are part of the conclusion.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1200000

namespace New.Congruences.FontaineLaffaille

open New New.Period New.Variety Ideal Submodule TensorProduct

open private isFiniteLength_of_finite_carrier
  from New.Congruences.FontaineLaffaille.O1UnconditionalExt1

universe u

variable {p : ℕ} [hp : ThePrime p]

/-- The reduction modulo `p` of a finite Fontaine–Laffaille module over `W(k)`, for a finite
field `k`, has a finite carrier. -/
theorem FLModule.finite_modPowWitt_one_carrier
    {k : Type u} [Field k] [CharP k p] [Finite k]
    (M : FLModule (WittVector p k) (wittFrob p k) p)
    [Module.Finite (WittVector p k) M.Carrier]
    (hsat_p : ∀ (i : ℕ) (x : M.Carrier), (p : WittVector p k) • x ∈ M.fil i → x ∈ M.fil i) :
    Finite (M.modPowWitt hsat_p 1).Carrier := by
  have : Fact p.Prime := ⟨hp.out⟩
  have hperf : Function.Surjective (frobenius k p) :=
    Finite.surjective_of_injective (frobenius_inj k p)
  have : Finite (WittMod p k 1) := Finite.of_equiv k (WittMod.equivModOne p hperf).symm.toEquiv
  let I : Ideal (WittVector p k) := Ideal.span {(p : WittVector p k) ^ 1}
  let mkQ' : M.Carrier →ₛₗ[WittMod.mk p k 1] (M.modPowWitt hsat_p 1).Carrier :=
    { toFun := Submodule.mkQ (I • (⊤ : Submodule (WittVector p k) M.Carrier))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have : Module.Finite (WittMod p k 1) (M.modPowWitt hsat_p 1).Carrier :=
    Module.Finite.of_surjective mkQ'
      (Submodule.mkQ_surjective (I • (⊤ : Submodule (WittVector p k) M.Carrier)))
  exact Module.finite_of_finite (WittMod p k 1)

/-- The mod-`p^n` evaluation of an equivariant evaluation is equivariant. -/
theorem TcrisHom.galAction_evalLModUnram
    {k : Type*} [CommRing k] [CharP k p]
    (ι : k →+* OFlat (p := p))
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p)
    (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (M : FLModule (WittVector p k) (wittFrob p k) p)
    (hsat_p : ∀ (i : ℕ) (x : M.Carrier), (p : WittVector p k) • x ∈ M.fil i → x ∈ M.fil i)
    {L₀ : Type*} [AddCommGroup L₀] [Module ℤ_[p] L₀]
    (evalL : L₀ →ₗ[ℤ_[p]] TcrisHom M (AcrisUnramTarget (p := p) ι ψ hfix))
    (ρ : Γ → L₀ → L₀)
    (hequiv : ∀ (g : Γ) (ℓ : L₀), evalL (ρ g ℓ) =
      TcrisHom.galAction M (AcrisUnramTarget (p := p) ι ψ hfix) g (evalL ℓ))
    (n : ℕ) (g : Γ) (ℓ : L₀) :
    TcrisHom.galAction (M.modPowWitt hsat_p n) (AcrisModUnramTarget (p := p) ι n ψ hfix) g
        (TcrisHom.evalLModUnram (p := p) ι ψ hfix M hsat_p evalL n (Submodule.Quotient.mk ℓ)) =
      TcrisHom.evalLModUnram (p := p) ι ψ hfix M hsat_p evalL n
        (Submodule.Quotient.mk (ρ g ℓ)) := by
  let E := TcrisHom.modPowWittEquiv (p := p) ι ψ hfix M hsat_p n
  let r := TcrisHom.reduceAcrisToModUnram (p := p) ι ψ hfix M n
  have hE_gal : ∀ t : TcrisHom (M.modPowWitt hsat_p n) (AcrisModUnramTarget (p := p) ι n ψ hfix),
      E (TcrisHom.galAction _ _ g t) =
        TcrisHom.galAction M (AcrisModUnramTarget.ofWitt (p := p) ι n ψ hfix) g (E t) := fun t => by
    ext x; rfl
  have hr_gal : ∀ s : TcrisHom M (AcrisUnramTarget (p := p) ι ψ hfix),
      r (TcrisHom.galAction M (AcrisUnramTarget (p := p) ι ψ hfix) g s) =
        TcrisHom.galAction M (AcrisModUnramTarget.ofWitt (p := p) ι n ψ hfix) g (r s) := fun s => by
    ext x; rfl
  rw [TcrisHom.evalLModUnram_comm_reduce, TcrisHom.evalLModUnram_comm_reduce]
  apply E.injective
  change E (TcrisHom.galAction _ _ g (E.symm (r (evalL ℓ)))) = E (E.symm (r (evalL (ρ g ℓ))))
  rw [hE_gal, E.apply_symm_apply, E.apply_symm_apply, hequiv, hr_gal]

/-- **The prescribed lattice at level one.** For `p ≥ 5`, a finite field `k`, a finite
`p`-saturated Fontaine–Laffaille module `M` over `W(k)`, an equivariant evaluation
`evalL : L₀ → T(M)` and a `Γ`-stable submodule `L` of `L₀`, the image of `L` under the mod-`p`
evaluation is the image of the realization of a strict quotient of `M / p`. -/
theorem TcrisHom.exists_strictSubmodule_range_eq_evalLModUnram_one_image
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
    (L : Submodule ℤ_[p] L₀) (hL : ∀ (g : Γ) (ℓ : L₀), ℓ ∈ L → ρ g ℓ ∈ L) :
    let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
    let f := TcrisHom.evalLModUnram (p := p) ι ψ hfix M hsat_p evalL 1
    let q := Submodule.mkQ (Ideal.span {(p : ℤ_[p]) ^ 1} • (⊤ : Submodule ℤ_[p] L₀))
    let W := (Submodule.map f (Submodule.map q L)).toAddSubgroup
    ∃ K : FLModule.StrictSubmodule (M.modPowWitt hsat_p 1),
      (TcrisHom.map P K.mkQHom).range = W ∧
      Nonempty (TcrisHom K.quotientFL P ≃+ W) ∧
      Nonempty ((TcrisHom (M.modPowWitt hsat_p 1) P ⧸ W) ≃+ TcrisHom K.toFLModule P) := by
  have : Fact p.Prime := ⟨hp.out⟩
  intro P f q W
  have hperf : Function.Surjective (frobenius k p) :=
    Finite.surjective_of_injective (frobenius_inj k p)
  have hfinC : Finite (M.modPowWitt hsat_p 1).Carrier :=
    FLModule.finite_modPowWitt_one_carrier M hsat_p
  have hfl : IsFiniteLength (WittMod p k 1) (M.modPowWitt hsat_p 1).Carrier :=
    isFiniteLength_of_finite_carrier (WittMod p k 1) (M.modPowWitt hsat_p 1).Carrier
  have hW : ∀ (g : Γ) (t : TcrisHom (M.modPowWitt hsat_p 1) P),
      t ∈ W → TcrisHom.galAction (M.modPowWitt hsat_p 1) P g t ∈ W := by
    rintro g _ ⟨_, ⟨ℓ, hℓ, rfl⟩, rfl⟩
    exact ⟨q (ρ g ℓ), ⟨ρ g ℓ, hL g ℓ hℓ, rfl⟩,
      (TcrisHom.galAction_evalLModUnram ι ψ hfix M hsat_p evalL ρ hequiv 1 g ℓ).symm⟩
  exact TcrisHom.subquotient_closure_wittModOne_finite (p := p) hp5 hperf ι ψ hfix hψ_K0 hfl W hW

end New.Congruences.FontaineLaffaille
