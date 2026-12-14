/-
Copyright (c) 2026 Park Junhu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Park Junhu
-/
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Finite-Length Fontaine–Laffaille Modules (`FilteredModules`)

Formalizes the algebraic category of finitely filtered modules equipped with
divided Frobenius operators (`Φ^i : Fil^i M →_σ M` satisfying
`Φ^i|_{Fil^{i+1}} = p • Φ^{i+1}` and image generation `span_R (⋃_{i < p - 1} im Φ^i) = ⊤`),
matching the integral/torsion Fontaine–Laffaille objects over
`R_n = O_{K_v} ⊗_{ℤ_p} (O / p^n)` in `manuscript/sections/galois_local_derivation.tex`
(`local:fl-zero`, lines 129–177).
-/

noncomputable section

namespace New.Congruences.FontaineLaffaille

open Submodule

/-- A finitely filtered `R`-module with decreasing filtration supported in `[0, N)`. -/
structure FilteredModule (R : Type*) [CommRing R] (N : ℕ) where
  Carrier : Type*
  [addCommGroup : AddCommGroup Carrier]
  [module : Module R Carrier]
  fil : ℕ → Submodule R Carrier
  fil_zero : fil 0 = ⊤
  fil_top : fil N = ⊥
  fil_antitone : Antitone fil

attribute [instance] FilteredModule.addCommGroup FilteredModule.module

namespace FilteredModule

variable {R : Type*} [CommRing R] {N : ℕ}

lemma fil_eq_bot_of_ge (M : FilteredModule R N) {i : ℕ} (hi : N ≤ i) : M.fil i = ⊥ :=
  le_bot_iff.mp ((M.fil_antitone hi).trans_eq M.fil_top)

/-- A filtered `R`-linear map between finitely filtered `R`-modules. -/
structure Hom (A B : FilteredModule R N) where
  toLinearMap : A.Carrier →ₗ[R] B.Carrier
  map_fil : ∀ i : ℕ, Submodule.map toLinearMap (A.fil i) ≤ B.fil i

/-- A strict surjection of finitely filtered `R`-modules: `π(Fil^i E) = Fil^i B` for all `i`. -/
structure StrictSurj (E B : FilteredModule R N) extends Hom E B where
  strict_surj : ∀ i : ℕ, Submodule.map toLinearMap (E.fil i) = B.fil i

lemma StrictSurj.surjective {E B : FilteredModule R N} (π : StrictSurj E B) :
    Function.Surjective π.toLinearMap := by
  intro b
  have hb : b ∈ B.fil 0 := by rw [B.fil_zero]; trivial
  rw [← π.strict_surj 0] at hb
  rcases hb with ⟨e, _, rfl⟩
  exact ⟨e, rfl⟩

/-- The `i`-th graded piece `Fil^i M / Fil^{i+1} M`. -/
abbrev gr (M : FilteredModule R N) (i : ℕ) : Type _ :=
  M.fil i ⧸ (M.fil (i + 1)).submoduleOf (M.fil i)

end FilteredModule

/-- A Fontaine–Laffaille module over `(R, σ, p)` with filtration supported in `[0, p - 1)`,
divided Frobenius operators `divFrob i : Fil^i M →ₛₗ[σ] M`, compatibility
`Φ^i|_{Fil^{i+1}} = p • Φ^{i+1}`, and image generation `span_R (⋃_{i < p - 1} im Φ^i) = ⊤`. -/
structure FLModule (R : Type*) [CommRing R] (σ : R →+* R) (p : ℕ)
    extends FilteredModule R (p - 1) where
  divFrob : ∀ i : ℕ, fil i →ₛₗ[σ] Carrier
  divFrob_succ : ∀ (i : ℕ) (x : fil (i + 1)),
    divFrob i ⟨x.1, fil_antitone (Nat.le_succ i) x.2⟩ = p • divFrob (i + 1) x
  span_range_divFrob :
    Submodule.span R (⋃ i : Fin (p - 1), Set.range (divFrob i.1)) = ⊤

namespace FLModule

variable {R : Type*} [CommRing R] {σ : R →+* R} {p : ℕ}

/-- A morphism of Fontaine–Laffaille modules: a filtered `R`-linear map commuting with
every divided Frobenius operator `Φ^i`. -/
structure Hom (A B : FLModule R σ p) extends FilteredModule.Hom A.toFilteredModule B.toFilteredModule where
  comm_divFrob : ∀ (i : ℕ) (x : A.fil i),
    toLinearMap (A.divFrob i x) = B.divFrob i ⟨toLinearMap x.1, map_fil i ⟨x.1, x.2, rfl⟩⟩

/-- Identity morphism of Fontaine–Laffaille modules. -/
def Hom.id (A : FLModule R σ p) : Hom A A where
  toLinearMap := LinearMap.id
  map_fil _ := by simp
  comm_divFrob _ _ := rfl

/-- Composition of morphisms of Fontaine–Laffaille modules. -/
def Hom.comp {A B C : FLModule R σ p} (g : Hom B C) (f : Hom A B) : Hom A C where
  toLinearMap := g.toLinearMap.comp f.toLinearMap
  map_fil i := by
    rw [Submodule.map_comp]
    exact (Submodule.map_mono (f.map_fil i)).trans (g.map_fil i)
  comm_divFrob i x := by
    simp only [LinearMap.comp_apply, f.comm_divFrob, g.comm_divFrob]

/-- A strict short exact sequence `0 → A → E → B → 0` of Fontaine–Laffaille modules. -/
structure StrictShortExact (A E B : FLModule R σ p) where
  ι : Hom A E
  π : Hom E B
  inj : Function.Injective ι.toLinearMap
  surj : Function.Surjective π.toLinearMap
  exact : LinearMap.range ι.toLinearMap = LinearMap.ker π.toLinearMap
  strict_ι : ∀ i : ℕ,
    Submodule.map ι.toLinearMap (A.fil i) = E.fil i ⊓ LinearMap.range ι.toLinearMap
  strict_π : ∀ i : ℕ,
    Submodule.map π.toLinearMap (E.fil i) = B.fil i

end FLModule

end New.Congruences.FontaineLaffaille
