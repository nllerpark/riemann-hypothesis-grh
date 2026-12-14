/-
Copyright (c) 2026 Park Junhu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Park Junhu
-/
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.Flat.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import New.Congruences.FontaineLaffaille.FLFullFaithfulnessGeneral

/-!
# Unramified Coefficient Ring `W_n(k) ⊗ (O/p^n)` & Full-Faithfulness Applicability

Two questions bear on the applicability of `FLFullFaithfulnessGeneral.lean`: unramified
coefficient rings, and the scope of the hypothesis `HasTorsionRankOneDevissage`. This module treats both:

1. **Restriction of Scalars & Unramified Tensor Coefficient Ring `W_n(k) ⊗_{ℤ/p^n} (O/p^n)`:**
   - Constructs general restriction of scalars `FLModule.restrictScalars`, `FLModule.Hom.restrictScalars`,
     `FLModule.StrictShortExact.restrictScalars`, `FLPeriodTarget.restrictScalars`, and
     `TcrisHom.restrictScalars` along any Frobenius-compatible ring hom `f : R₀ →+* R` with
     surjective `σ : R →+* R` (proving `span_range_divFrob` using surjectivity of `σ`).
   - Proves surjectivity of `WittMod.frob p k n` for every perfect characteristic-`p` ring `k`
     (in particular every finite field `k`).
   - Constructs `UnramCoeffRing p k n A := TensorProduct (ZMod (p ^ n)) (WittMod p k n) A` with
     semilinear Frobenius `UnramCoeffRing.frob = WittMod.frob ⊗ id_A`, proves surjectivity of
     `UnramCoeffRing.frob`, constructs the canonical `A`-action on `TcrisHom`, and proves
     automatic `A`-linearity (`FLModule.Hom.autoCoeffLinear_of_faithful`) and full-faithfulness
     lifting (`TcrisHom.full_faithful_coeffTensor_of_base`).
   - Proves full-faithfulness over `ZMod (p ^ n)` and over `O / p^n` (for any `ℤ_[p]`-algebra `O`
     whose mod-`p^n` FL modules admit a `ℤ_[p]`-torsion rank-1 dévissage).
   - Constructs the splitting product homomorphism `wittTensorProdHom : UnramCoeffRing p k n A →+* (ι → A)`
     matching `galois_local_derivation.tex`.

2. **Scope and Lifting of `FLModule.HasTorsionRankOneDevissage`:**
   - Proves closure of `HasTorsionRankOneDevissage` under isomorphisms, level monotonicity,
     strict short exact sequences, and finite direct sums (`FLModule.prod`), plus automatic
     `p^n`-torsion.
   - Describes the scope of `HasTorsionRankOneDevissage`: proves that every nontrivial
     module with `HasTorsionRankOneDevissage n` admits a strict injection from some
     `FLModule.rankOneMod m r hr` (`1 ≤ m ≤ n`), and exhibits a nonzero rank-2 FL module
     over `ℤ_[p] / (p)` (`2 < p`) with irreducible Frobenius that does not satisfy
     `HasTorsionRankOneDevissage 1`.
   - Lifts faithfulness to `WittMod p k n` and `UnramCoeffRing p k n A`.
   - Constructs flat base change `FLModule.baseChange` along `R →+* R'` and proves Galois descent
     of FL morphisms (`FLModule.Hom.galoisDescent`) and of full faithfulness
     (`TcrisHom.full_faithful_of_galoisDescent`) from any splitting unramified extension `R ↪ R'`.

3. **Examples** over nontrivial unramified `WittMod p k n` (`f ≥ 2`),
   `UnramCoeffRing p k n A`, and `O / p^n`.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

namespace New.Congruences.FontaineLaffaille

open New New.Period New.Variety Ideal Submodule Nat TensorProduct

/-! ============================================================================================
## Section 1: General Restriction of Scalars for `FLModule`, `FLPeriodTarget`, and `TcrisHom`
============================================================================================ -/

section RestrictScalars

variable {R₀ R : Type*} [CommRing R₀] [CommRing R]
variable {σ₀ : R₀ →+* R₀} {σ : R →+* R} {p : ℕ}

/-- Restricting scalars of an `FLModule R σ p` along a Frobenius-compatible ring homomorphism
`f : R₀ →+* R` (`f ∘ σ₀ = σ ∘ f`) when `σ` is surjective.
The underlying abelian group, filtration sets, and divided Frobenius maps are identical;
`span_range_divFrob` over `R₀` holds because surjectivity of `σ` implies
`⋃ i, Set.range (M.divFrob i)` is already closed under `R`-scalar multiplication. -/
def FLModule.restrictScalars (f : R₀ →+* R) (hf : ∀ r : R₀, f (σ₀ r) = σ (f r))
    (hσ : Function.Surjective σ) (M : FLModule R σ p) : FLModule R₀ σ₀ p :=
  letI : Module R₀ M.Carrier := Module.compHom M.Carrier f
  { Carrier := M.Carrier
    addCommGroup := M.addCommGroup
    module := Module.compHom M.Carrier f
    fil := fun i =>
      { carrier := (M.fil i : Set M.Carrier)
        add_mem' := fun ha hb => Submodule.add_mem _ ha hb
        zero_mem' := Submodule.zero_mem _
        smul_mem' := fun c _ hx => Submodule.smul_mem _ (f c) hx }
    fil_zero := by
      ext x
      change x ∈ M.fil 0 ↔ True
      rw [M.fil_zero]
      simp
    fil_top := by
      ext x
      change x ∈ M.fil (p - 1) ↔ x = 0
      rw [M.fil_top, Submodule.mem_bot]
    fil_antitone := fun _ _ h _ hx => M.fil_antitone h hx
    divFrob := fun i =>
      { toFun := fun x => M.divFrob i ⟨x.1, x.2⟩
        map_add' := fun x y => (M.divFrob i).map_add' ⟨x.1, x.2⟩ ⟨y.1, y.2⟩
        map_smul' := fun c x => by
          have h1 := (M.divFrob i).map_smul' (f c) ⟨x.1, x.2⟩
          change M.divFrob i ⟨f c • x.1, _⟩ = f (σ₀ c) • M.divFrob i ⟨x.1, x.2⟩
          rw [hf c]
          exact h1 }
    divFrob_succ := fun i x => M.divFrob_succ i ⟨x.1, x.2⟩
    span_range_divFrob := by
      let S₀ : Submodule R₀ M.Carrier :=
        Submodule.span R₀ (⋃ i : Fin (p - 1),
          Set.range (fun x : {y : M.Carrier // y ∈ M.fil i.1} => M.divFrob i.1 x))
      have hsub : ∀ x ∈ Submodule.span R (⋃ i : Fin (p - 1), Set.range (M.divFrob i.1)), x ∈ S₀ := by
        intro x hx
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
        · rintro _ ⟨_, ⟨i, rfl⟩, ⟨y, rfl⟩⟩
          exact Submodule.subset_span (Set.mem_iUnion.mpr ⟨i, ⟨⟨y.1, y.2⟩, rfl⟩⟩)
        · exact Submodule.zero_mem S₀
        · intro a b _ _ ha hb
          exact Submodule.add_mem S₀ ha hb
        · intro r a _ ha
          -- Show `r • a ∈ S₀` by induction on `a ∈ S₀` using surjectivity of `σ`.
          have hsmul : ∀ z ∈ S₀, r • z ∈ S₀ := by
            intro z hz
            refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
            · rintro _ ⟨_, ⟨i, rfl⟩, ⟨y, rfl⟩⟩
              obtain ⟨s, hs⟩ := hσ r
              have heq : r • M.divFrob i.1 y = M.divFrob i.1 (s • y) := by
                rw [map_smulₛₗ, hs]
              rw [heq]
              exact Submodule.subset_span (Set.mem_iUnion.mpr ⟨i, ⟨⟨(s • y).1, (s • y).2⟩, rfl⟩⟩)
            · rw [smul_zero]; exact Submodule.zero_mem S₀
            · intro u v _ _ hu hv; rw [smul_add]; exact Submodule.add_mem S₀ hu hv
            · intro c u _ hu
              change r • (f c • u) ∈ S₀
              rw [smul_comm]
              exact Submodule.smul_mem S₀ c hu
          exact hsmul a ha
      rw [eq_top_iff]
      intro x _
      exact hsub x (by rw [M.span_range_divFrob]; trivial) }

/-- Restriction of scalars on morphisms of Fontaine–Laffaille modules. -/
def FLModule.Hom.restrictScalars (f : R₀ →+* R) (hf : ∀ r : R₀, f (σ₀ r) = σ (f r))
    (hσ : Function.Surjective σ) {M N : FLModule R σ p} (u : FLModule.Hom M N) :
    FLModule.Hom (M.restrictScalars f hf hσ) (N.restrictScalars f hf hσ) where
  toLinearMap :=
    { toFun := fun x : M.Carrier => u.toLinearMap x
      map_add' := fun (x y : M.Carrier) => map_add u.toLinearMap x y
      map_smul' := fun (c : R₀) (x : M.Carrier) => by
        change u.toLinearMap (f c • x) = f c • u.toLinearMap x
        exact map_smul u.toLinearMap (f c) x }
  map_fil i := by
    rintro _ ⟨x, hx, rfl⟩
    exact u.map_fil i ⟨x, hx, rfl⟩
  comm_divFrob i x := u.comm_divFrob i ⟨x.1, x.2⟩

lemma FLModule.Hom.restrictScalars_injective (f : R₀ →+* R)
    (hf : ∀ r : R₀, f (σ₀ r) = σ (f r)) (hσ : Function.Surjective σ)
    {M N : FLModule R σ p} :
    Function.Injective (FLModule.Hom.restrictScalars f hf hσ (M := M) (N := N)) := by
  intro u₁ u₂ h
  apply FLModule.Hom.ext
  intro x
  exact congrArg (fun w : FLModule.Hom (M.restrictScalars f hf hσ) (N.restrictScalars f hf hσ) =>
    w.toLinearMap x) h

lemma FLModule.Hom.restrictScalars_id (f : R₀ →+* R)
    (hf : ∀ r : R₀, f (σ₀ r) = σ (f r)) (hσ : Function.Surjective σ)
    (M : FLModule R σ p) :
    FLModule.Hom.restrictScalars f hf hσ (FLModule.Hom.id M) =
      FLModule.Hom.id (M.restrictScalars f hf hσ) :=
  FLModule.Hom.ext fun _ => rfl

lemma FLModule.Hom.restrictScalars_comp (f : R₀ →+* R)
    (hf : ∀ r : R₀, f (σ₀ r) = σ (f r)) (hσ : Function.Surjective σ)
    {A B C : FLModule R σ p} (g : FLModule.Hom B C) (u : FLModule.Hom A B) :
    FLModule.Hom.restrictScalars f hf hσ (FLModule.Hom.comp g u) =
      FLModule.Hom.comp (FLModule.Hom.restrictScalars f hf hσ g)
        (FLModule.Hom.restrictScalars f hf hσ u) :=
  FLModule.Hom.ext fun _ => rfl

/-- When `f : R₀ →+* R` is surjective, `FLModule.Hom.restrictScalars` is bijective:
every `R₀`-linear FL morphism between restricted modules is automatically `R`-linear. -/
def FLModule.Hom.equivRestrictScalarsOfSurjective (f : R₀ →+* R)
    (hf : ∀ r : R₀, f (σ₀ r) = σ (f r)) (hσ : Function.Surjective σ)
    (hf_surj : Function.Surjective f) (M N : FLModule R σ p) :
    FLModule.Hom M N ≃ FLModule.Hom (M.restrictScalars f hf hσ) (N.restrictScalars f hf hσ) where
  toFun := FLModule.Hom.restrictScalars f hf hσ
  invFun u :=
    { toLinearMap :=
        { toFun := u.toLinearMap
          map_add' := fun x y => map_add u.toLinearMap x y
          map_smul' := fun r x => by
            obtain ⟨c, rfl⟩ := hf_surj r
            exact u.toLinearMap.map_smul' c x }
      map_fil := fun i => by
        rintro _ ⟨x, hx, rfl⟩
        exact u.map_fil i ⟨x, hx, rfl⟩
      comm_divFrob := fun i x => u.comm_divFrob i ⟨x.1, x.2⟩ }
  left_inv _ := FLModule.Hom.ext fun _ => rfl
  right_inv _ := FLModule.Hom.ext fun _ => rfl

/-- Restriction of scalars preserves strict short exact sequences. -/
def FLModule.StrictShortExact.restrictScalars (f : R₀ →+* R)
    (hf : ∀ r : R₀, f (σ₀ r) = σ (f r)) (hσ : Function.Surjective σ)
    {A E B : FLModule R σ p} (S : FLModule.StrictShortExact A E B) :
    FLModule.StrictShortExact (A.restrictScalars f hf hσ) (E.restrictScalars f hf hσ)
      (B.restrictScalars f hf hσ) where
  ι := S.ι.restrictScalars f hf hσ
  π := S.π.restrictScalars f hf hσ
  inj := S.inj
  surj := S.surj
  exact := by
    ext x
    exact SetLike.ext_iff.mp S.exact x
  strict_ι i := by
    ext x
    exact SetLike.ext_iff.mp (S.strict_ι i) x
  strict_π i := by
    ext x
    exact SetLike.ext_iff.mp (S.strict_π i) x

/-- Restriction of scalars on a period target `FLPeriodTarget R σ p G` along `f : R₀ →+* R`. -/
def FLPeriodTarget.restrictScalars {G : Type*} [Group G] (f : R₀ →+* R)
    (hf : ∀ r : R₀, f (σ₀ r) = σ (f r)) (P : FLPeriodTarget R σ p G) :
    FLPeriodTarget R₀ σ₀ p G :=
  letI : Module R₀ P.Carrier := Module.compHom P.Carrier f
  { Carrier := P.Carrier
    addCommGroup := P.addCommGroup
    module := Module.compHom P.Carrier f
    fil := fun r =>
      { carrier := (P.fil r : Set P.Carrier)
        add_mem' := fun ha hb => Submodule.add_mem _ ha hb
        zero_mem' := Submodule.zero_mem _
        smul_mem' := fun c _ hx => Submodule.smul_mem _ (f c) hx }
    fil_zero := by
      ext x
      change x ∈ P.fil 0 ↔ True
      rw [P.fil_zero]
      simp
    fil_antitone := fun _ _ h _ hx => P.fil_antitone h hx
    divFrob := fun r hr =>
      { toFun := fun x => P.divFrob r hr ⟨x.1, x.2⟩
        map_add' := fun x y => (P.divFrob r hr).map_add' ⟨x.1, x.2⟩ ⟨y.1, y.2⟩
        map_smul' := fun c x => by
          have h1 := (P.divFrob r hr).map_smul' (f c) ⟨x.1, x.2⟩
          change P.divFrob r hr ⟨f c • x.1, _⟩ = f (σ₀ c) • P.divFrob r hr ⟨x.1, x.2⟩
          rw [hf c]
          exact h1 }
    divFrob_succ := fun r hr x => P.divFrob_succ r hr ⟨x.1, x.2⟩
    galAct :=
      { toFun := fun g =>
          { toFun := P.galAct g
            map_add' := fun x y => map_add (P.galAct g) x y
            map_smul' := fun c x => by
              change P.galAct g (f c • x) = f c • P.galAct g x
              exact map_smul (P.galAct g) (f c) x }
        map_one' := LinearMap.ext fun x => by
          change P.galAct 1 x = x
          rw [map_one]; rfl
        map_mul' := fun g₁ g₂ => LinearMap.ext fun x => by
          change P.galAct (g₁ * g₂) x = P.galAct g₁ (P.galAct g₂ x)
          rw [map_mul]; rfl }
    galAct_fil := fun g r _ hx => P.galAct_fil g r hx
    galAct_divFrob := fun g r hr x => P.galAct_divFrob g r hr ⟨x.1, x.2⟩ }

/-- Restriction of scalars on `TcrisHom`: canonical injective `G`-equivariant homomorphism
`TcrisHom M P →+ TcrisHom (M.restrictScalars ...) (P.restrictScalars ...)`. -/
def TcrisHom.restrictScalars {G : Type*} [Group G] (f : R₀ →+* R)
    (hf : ∀ r : R₀, f (σ₀ r) = σ (f r)) (hσ : Function.Surjective σ)
    (M : FLModule R σ p) (P : FLPeriodTarget R σ p G) :
    TcrisHom M P →+ TcrisHom (M.restrictScalars f hf hσ) (P.restrictScalars f hf) where
  toFun t :=
    { toLinearMap :=
        { toFun := fun x : M.Carrier => t.toLinearMap x
          map_add' := fun (x y : M.Carrier) => map_add t.toLinearMap x y
          map_smul' := fun (c : R₀) (x : M.Carrier) => by
            change t.toLinearMap (f c • x) = f c • t.toLinearMap x
            exact map_smul t.toLinearMap (f c) x }
      map_fil := fun r hr => by
        rintro _ ⟨x, hx, rfl⟩
        exact t.map_fil r hr ⟨x, hx, rfl⟩
      comm_divFrob := fun r hr x => t.comm_divFrob r hr ⟨x.1, x.2⟩ }
  map_zero' := by ext x; rfl
  map_add' _ _ := by ext x; rfl

lemma TcrisHom.restrictScalars_injective {G : Type*} [Group G] (f : R₀ →+* R)
    (hf : ∀ r : R₀, f (σ₀ r) = σ (f r)) (hσ : Function.Surjective σ)
    (M : FLModule R σ p) (P : FLPeriodTarget R σ p G) :
    Function.Injective (TcrisHom.restrictScalars f hf hσ M P) := by
  intro t₁ t₂ h
  ext x
  exact congrArg (fun ψ : TcrisHom (M.restrictScalars f hf hσ) (P.restrictScalars f hf) =>
    ψ.toLinearMap x) h

lemma TcrisHom.restrictScalars_galAction {G : Type*} [Group G] (f : R₀ →+* R)
    (hf : ∀ r : R₀, f (σ₀ r) = σ (f r)) (hσ : Function.Surjective σ)
    (M : FLModule R σ p) (P : FLPeriodTarget R σ p G) (g : G) (t : TcrisHom M P) :
    TcrisHom.restrictScalars f hf hσ M P (TcrisHom.galAction M P g t) =
      TcrisHom.galAction (M.restrictScalars f hf hσ) (P.restrictScalars f hf) g
        (TcrisHom.restrictScalars f hf hσ M P t) := by
  ext x; rfl

lemma TcrisHom.restrictScalars_map {G : Type*} [Group G] (f : R₀ →+* R)
    (hf : ∀ r : R₀, f (σ₀ r) = σ (f r)) (hσ : Function.Surjective σ)
    {M N : FLModule R σ p} (P : FLPeriodTarget R σ p G)
    (u : FLModule.Hom M N) (t : TcrisHom N P) :
    TcrisHom.restrictScalars f hf hσ M P (TcrisHom.map P u t) =
      TcrisHom.map (P.restrictScalars f hf) (u.restrictScalars f hf hσ)
        (TcrisHom.restrictScalars f hf hσ N P t) := by
  ext x; rfl

/-- When `f : R₀ →+* R` is surjective, `TcrisHom.restrictScalars` is an additive isomorphism. -/
def TcrisHom.equivRestrictScalarsOfSurjective {G : Type*} [Group G] (f : R₀ →+* R)
    (hf : ∀ r : R₀, f (σ₀ r) = σ (f r)) (hσ : Function.Surjective σ)
    (hf_surj : Function.Surjective f) (M : FLModule R σ p) (P : FLPeriodTarget R σ p G) :
    TcrisHom M P ≃+ TcrisHom (M.restrictScalars f hf hσ) (P.restrictScalars f hf) where
  toFun := TcrisHom.restrictScalars f hf hσ M P
  invFun ψ :=
    { toLinearMap :=
        { toFun := fun x : M.Carrier => ψ.toLinearMap x
          map_add' := fun (x y : M.Carrier) => map_add ψ.toLinearMap x y
          map_smul' := fun (r : R) (x : M.Carrier) => by
            obtain ⟨c, rfl⟩ := hf_surj r
            exact ψ.toLinearMap.map_smul' c x }
      map_fil := fun r hr => by
        rintro _ ⟨x, hx, rfl⟩
        exact ψ.map_fil r hr ⟨x, hx, rfl⟩
      comm_divFrob := fun r hr x => ψ.comm_divFrob r hr ⟨x.1, x.2⟩ }
  left_inv _ := by ext x; rfl
  right_inv _ := by ext x; rfl
  map_add' _ _ := by ext x; rfl

end RestrictScalars

/-! ============================================================================================
## Section 2: Unramified Witt Ring `W_n(k)` & Tensor Coefficient Ring `W_n(k) ⊗_{ℤ/p^n} A`
============================================================================================ -/

section UnramifiedCoeffRing

variable {p : ℕ} [hp : ThePrime p]

/-- The torsion unramified coefficient ring `W(k) / p^n`. -/
abbrev WittMod (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] (n : ℕ) : Type _ :=
  WittVector p k ⧸ Ideal.span {(p : WittVector p k) ^ n}

/-- Quotient map `W(k) →+* W(k) / p^n`. -/
def WittMod.mk (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] (n : ℕ) :
    WittVector p k →+* WittMod p k n :=
  Ideal.Quotient.mk (Ideal.span {(p : WittVector p k) ^ n})

/-- Frobenius endomorphism on `W(k) / p^n` induced by `WittVector.frobenius`. -/
def WittMod.frob (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [CharP k p] (n : ℕ) :
    WittMod p k n →+* WittMod p k n :=
  Ideal.Quotient.lift (Ideal.span {(p : WittVector p k) ^ n})
    ((WittMod.mk p k n).comp (WittVector.frobenius (p := p) (R := k))) (by
      intro a ha
      rcases Ideal.mem_span_singleton.mp ha with ⟨c, rfl⟩
      rw [RingHom.comp_apply, map_mul, map_pow, map_natCast]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)))

lemma WittMod.frob_mk (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [CharP k p] (n : ℕ)
    (w : WittVector p k) :
    WittMod.frob p k n (WittMod.mk p k n w) = WittMod.mk p k n (WittVector.frobenius w) := rfl

/-- When `k` is a perfect characteristic-`p` ring (`Function.Surjective (frobenius k p)`),
`WittVector.frobenius` is surjective on `W(k)`. -/
lemma WittVector.frobenius_surjective_of_perfect (p : ℕ) [Fact p.Prime]
    {k : Type*} [CommRing k] [CharP k p] (hperf : Function.Surjective (frobenius k p)) :
    Function.Surjective (WittVector.frobenius (p := p) (R := k)) := by
  intro w
  refine ⟨WittVector.mk p (fun m => (hperf (w.coeff m)).choose), ?_⟩
  ext m
  rw [WittVector.coeff_frobenius_charP, WittVector.coeff_mk]
  exact (hperf (w.coeff m)).choose_spec

/-- For any perfect characteristic-`p` ring `k` (in particular every finite field `k`),
`WittMod.frob p k n` is surjective. -/
theorem WittMod.frob_surjective (p : ℕ) [Fact p.Prime]
    {k : Type*} [CommRing k] [CharP k p] (hperf : Function.Surjective (frobenius k p)) (n : ℕ) :
    Function.Surjective (WittMod.frob p k n) := by
  intro y
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {(p : WittVector p k) ^ n}) y
  obtain ⟨w', hw'⟩ := WittVector.frobenius_surjective_of_perfect p hperf w
  exact ⟨WittMod.mk p k n w', by rw [WittMod.frob_mk, hw']; rfl⟩

lemma WittMod.natCast_p_pow_eq_zero (p : ℕ) [Fact p.Prime]
    (k : Type*) [CommRing k] (n : ℕ) :
    ((p ^ n : ℕ) : WittMod p k n) = 0 := by
  rw [Nat.cast_pow]
  change WittMod.mk p k n ((p : WittVector p k) ^ n) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)

/-- Canonical ring homomorphism `ZMod (p ^ n) →+* WittMod p k n`. -/
def WittMod.fromZMod (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] (n : ℕ) :
    ZMod (p ^ n) →+* WittMod p k n :=
  have hchar : ((p ^ n : ℕ) : WittMod p k n) = 0 := WittMod.natCast_p_pow_eq_zero p k n
  have : NeZero (p ^ n) := ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩
  { toFun := fun c => (c.val : WittMod p k n)
    map_one' := by
      by_cases h1 : p ^ n = 1
      · have hn0 : n = 0 := by
          rcases n with _ | n
          · rfl
          · have : 1 < p ^ (n + 1) := one_lt_pow₀ (Fact.out : p.Prime).one_lt (Nat.succ_ne_zero n)
            omega
        subst hn0
        have h10 : (1 : WittMod p k 0) = 0 := by simpa using hchar
        have hval0 : (1 : ZMod (p ^ 0)).val = 0 := by rw [pow_zero]; rfl
        rw [hval0, Nat.cast_zero, h10]
      · have : Fact (1 < p ^ n) := ⟨Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨NeZero.ne _, h1⟩⟩
        simp [ZMod.val_one]
    map_mul' := fun a b => by
      have hdiv := (Nat.div_add_mod (a.val * b.val) (p ^ n)).symm
      have hcast := congrArg (Nat.cast : ℕ → WittMod p k n) hdiv
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, hchar, zero_mul, zero_add] at hcast
      simpa [ZMod.val_mul] using hcast.symm
    map_zero' := by simp
    map_add' := fun a b => by
      have hdiv := (Nat.div_add_mod (a.val + b.val) (p ^ n)).symm
      have hcast := congrArg (Nat.cast : ℕ → WittMod p k n) hdiv
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, hchar, zero_mul, zero_add] at hcast
      simpa [ZMod.val_add] using hcast.symm }

lemma WittMod.fromZMod_apply (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] (n : ℕ)
    (c : ZMod (p ^ n)) :
    WittMod.fromZMod p k n c = (c.val : WittMod p k n) := rfl

/-- Canonical `ZMod (p ^ n)`-algebra structure on `WittMod p k n`. -/
@[instance_reducible]
def WittMod.algebraZMod (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] (n : ℕ) :
    Algebra (ZMod (p ^ n)) (WittMod p k n) :=
  (WittMod.fromZMod p k n).toAlgebra

lemma WittMod.frob_fromZMod (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [CharP k p] (n : ℕ)
    (c : ZMod (p ^ n)) :
    WittMod.frob p k n (WittMod.fromZMod p k n c) = WittMod.fromZMod p k n c := by
  rw [WittMod.fromZMod_apply, map_natCast]

/-- `WittMod.frob p k n` as a `ZMod (p ^ n)`-algebra endomorphism of `WittMod p k n`. -/
def WittMod.frobAlgHom (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [CharP k p] (n : ℕ) :
    @AlgHom (ZMod (p ^ n)) (WittMod p k n) (WittMod p k n) _ _ _
      (WittMod.algebraZMod p k n) (WittMod.algebraZMod p k n) :=
  letI : Algebra (ZMod (p ^ n)) (WittMod p k n) := WittMod.algebraZMod p k n
  { toRingHom := WittMod.frob p k n
    commutes' := fun c => WittMod.frob_fromZMod p k n c }

/-- Canonical ring homomorphism `ℤ_[p] →+* WittMod p k n` factoring through `ZMod (p ^ n)`. -/
def WittMod.fromZp (k : Type*) [CommRing k] (n : ℕ) :
    ℤ_[p] →+* @WittMod p ⟨hp.out⟩ k _ n :=
  haveI : Fact p.Prime := ⟨hp.out⟩
  (WittMod.fromZMod p k n).comp (PadicInt.toZModPow n)

lemma WittMod.frob_fromZp (k : Type*) [CommRing k] [CharP k p] (n : ℕ) (c : ℤ_[p]) :
    have : Fact p.Prime := ⟨hp.out⟩
    WittMod.frob p k n (WittMod.fromZp (p := p) k n c) = WittMod.fromZp (p := p) k n c := by
  have : Fact p.Prime := ⟨hp.out⟩
  exact WittMod.frob_fromZMod p k n (PadicInt.toZModPow n c)

/-- **The unramified tensor-product coefficient ring `R_n = W_n(k) ⊗_{ℤ/p^n} A`:**
models `O_{K_v} ⊗_{ℤ_p} (O / p^n) ≅ W_n(k) ⊗_{ℤ/p^n} (O / p^n)` with `A = O / p^n`. -/
abbrev UnramCoeffRing (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] (n : ℕ)
    (A : Type*) [CommRing A] [Algebra (ZMod (p ^ n)) A] : Type _ :=
  letI : Algebra (ZMod (p ^ n)) (WittMod p k n) := WittMod.algebraZMod p k n
  TensorProduct (ZMod (p ^ n)) (WittMod p k n) A

section UnramCoeffRingOps

variable (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [CharP k p] (n : ℕ)
variable (A : Type*) [CommRing A] [Algebra (ZMod (p ^ n)) A]

attribute [local instance] WittMod.algebraZMod

/-- Semilinear Frobenius `σ ⊗ id_A` on `UnramCoeffRing p k n A = W_n(k) ⊗_{ℤ/p^n} A`. -/
def UnramCoeffRing.frob : UnramCoeffRing p k n A →+* UnramCoeffRing p k n A :=
  (Algebra.TensorProduct.map (WittMod.frobAlgHom p k n) (AlgHom.id (ZMod (p ^ n)) A)).toRingHom

@[simp]
lemma UnramCoeffRing.frob_tmul (w : WittMod p k n) (a : A) :
    UnramCoeffRing.frob p k n A (w ⊗ₜ[ZMod (p ^ n)] a) =
      WittMod.frob p k n w ⊗ₜ[ZMod (p ^ n)] a := rfl

/-- When `k` is perfect (`Function.Surjective (frobenius k p)`), `σ ⊗ id_A` is surjective on
`UnramCoeffRing p k n A = W_n(k) ⊗_{ℤ/p^n} A`. -/
theorem UnramCoeffRing.frob_surjective (hperf : Function.Surjective (frobenius k p)) :
    Function.Surjective (UnramCoeffRing.frob p k n A) := by
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul w a =>
    obtain ⟨w', hw'⟩ := WittMod.frob_surjective p hperf n w
    exact ⟨w' ⊗ₜ[ZMod (p ^ n)] a, by rw [UnramCoeffRing.frob_tmul, hw']⟩
  | add x y hx hy =>
    rcases hx with ⟨x', rfl⟩
    rcases hy with ⟨y', rfl⟩
    exact ⟨x' + y', map_add _ x' y'⟩

/-- Canonical inclusion `W_n(k) →+* W_n(k) ⊗_{ℤ/p^n} A`, `w ↦ w ⊗ 1`. -/
def UnramCoeffRing.includeLeft : WittMod p k n →+* UnramCoeffRing p k n A :=
  (Algebra.TensorProduct.includeLeft (R := ZMod (p ^ n)) (S := ZMod (p ^ n))
    (A := WittMod p k n) (B := A)).toRingHom

omit [CharP k p] in
@[simp]
lemma UnramCoeffRing.includeLeft_apply (w : WittMod p k n) :
    UnramCoeffRing.includeLeft p k n A w = w ⊗ₜ[ZMod (p ^ n)] (1 : A) := rfl

lemma UnramCoeffRing.frob_includeLeft (w : WittMod p k n) :
    UnramCoeffRing.includeLeft p k n A (WittMod.frob p k n w) =
      UnramCoeffRing.frob p k n A (UnramCoeffRing.includeLeft p k n A w) := rfl

/-- Canonical coefficient inclusion `A →+* W_n(k) ⊗_{ℤ/p^n} A`, `a ↦ 1 ⊗ a`. -/
def UnramCoeffRing.includeRight : A →+* UnramCoeffRing p k n A :=
  (Algebra.TensorProduct.includeRight (R := ZMod (p ^ n))
    (A := WittMod p k n) (B := A)).toRingHom

omit [CharP k p] in
@[simp]
lemma UnramCoeffRing.includeRight_apply (a : A) :
    UnramCoeffRing.includeRight p k n A a = (1 : WittMod p k n) ⊗ₜ[ZMod (p ^ n)] a := rfl

/-- `UnramCoeffRing.frob = σ ⊗ id_A` fixes every coefficient scalar `1 ⊗ a`. -/
lemma UnramCoeffRing.frob_includeRight (a : A) :
    UnramCoeffRing.frob p k n A (UnramCoeffRing.includeRight p k n A a) =
      UnramCoeffRing.includeRight p k n A a := by
  change WittMod.frob p k n 1 ⊗ₜ[ZMod (p ^ n)] a = (1 : WittMod p k n) ⊗ₜ[ZMod (p ^ n)] a
  rw [map_one]

/-- Every `FLModule` over `UnramCoeffRing p k n A` restricts to an `FLModule` over
`(WittMod p k n, WittMod.frob p k n, p)` when `k` is perfect. -/
abbrev FLModule.toWittFL (hperf : Function.Surjective (frobenius k p))
    (M : FLModule (UnramCoeffRing p k n A) (UnramCoeffRing.frob p k n A) p) :
    FLModule (WittMod p k n) (WittMod.frob p k n) p :=
  M.restrictScalars (UnramCoeffRing.includeLeft p k n A)
    (UnramCoeffRing.frob_includeLeft p k n A)
    (UnramCoeffRing.frob_surjective p k n A hperf)

/-- Scalar multiplication by `1 ⊗ a` (`a : A`) is a Fontaine–Laffaille endomorphism of
`M.toWittFL` because `σ ⊗ id_A` fixes `1 ⊗ a`. -/
def FLModule.Hom.smulCoeffWitt (hperf : Function.Surjective (frobenius k p))
    (M : FLModule (UnramCoeffRing p k n A) (UnramCoeffRing.frob p k n A) p) (a : A) :
    FLModule.Hom (M.toWittFL p k n A hperf) (M.toWittFL p k n A hperf) where
  toLinearMap :=
    { toFun := fun x : M.Carrier => UnramCoeffRing.includeRight p k n A a • x
      map_add' := fun (x y : M.Carrier) => smul_add _ x y
      map_smul' := fun (w : WittMod p k n) (x : M.Carrier) => by
        change UnramCoeffRing.includeRight p k n A a • (UnramCoeffRing.includeLeft p k n A w • x) =
          UnramCoeffRing.includeLeft p k n A w • (UnramCoeffRing.includeRight p k n A a • x)
        rw [smul_comm] }
  map_fil i := by
    rintro _ ⟨x, hx, rfl⟩
    exact Submodule.smul_mem _ (UnramCoeffRing.includeRight p k n A a) hx
  comm_divFrob i x := by
    let x' : M.fil i := ⟨x.1, x.2⟩
    have h1 := map_smulₛₗ (M.divFrob i) (UnramCoeffRing.includeRight p k n A a) x'
    change UnramCoeffRing.includeRight p k n A a • M.divFrob i x' =
      M.divFrob i (UnramCoeffRing.includeRight p k n A a • x')
    rw [h1, UnramCoeffRing.frob_includeRight]

/-- Canonical `A`-module structure on `TcrisHom (M.toWittFL ...) P` via `(a • t)(x) = t((1 ⊗ a) • x)`. -/
@[instance_reducible]
def TcrisHom.moduleCoeffWitt {G : Type*} [Group G]
    (hperf : Function.Surjective (frobenius k p))
    (M : FLModule (UnramCoeffRing p k n A) (UnramCoeffRing.frob p k n A) p)
    (P : FLPeriodTarget (WittMod p k n) (WittMod.frob p k n) p G) :
    Module A (TcrisHom (M.toWittFL p k n A hperf) P) where
  smul a t := TcrisHom.map P (FLModule.Hom.smulCoeffWitt p k n A hperf M a) t
  one_smul t := by
    ext x
    let x' : M.Carrier := x
    change t.toLinearMap (UnramCoeffRing.includeRight p k n A 1 • x') = t.toLinearMap x'
    rw [map_one, one_smul]
  mul_smul a b t := by
    ext x
    let x' : M.Carrier := x
    change t.toLinearMap (UnramCoeffRing.includeRight p k n A (a * b) • x') =
      t.toLinearMap (UnramCoeffRing.includeRight p k n A b • (UnramCoeffRing.includeRight p k n A a • x'))
    rw [map_mul, mul_comm, mul_smul]
  smul_zero a := by ext x; change (0 : P.Carrier) = 0; rfl
  smul_add a t₁ t₂ := by ext x; rfl
  add_smul a b t := by
    ext x
    let x' : M.Carrier := x
    change t.toLinearMap (UnramCoeffRing.includeRight p k n A (a + b) • x') =
      t.toLinearMap (UnramCoeffRing.includeRight p k n A a • x') +
        t.toLinearMap (UnramCoeffRing.includeRight p k n A b • x')
    rw [map_add, add_smul]
    exact map_add t.toLinearMap _ _
  zero_smul t := by
    ext x
    let x' : M.Carrier := x
    have h0 : UnramCoeffRing.includeRight p k n A 0 • x' = 0 := by
      rw [map_zero]; exact zero_smul (UnramCoeffRing p k n A) x'
    change t.toLinearMap (UnramCoeffRing.includeRight p k n A 0 • x') = 0
    rw [h0]
    exact map_zero t.toLinearMap

/-- **Automatic `A`-Linearity from Faithfulness over `W_n(k)`:**
If `TcrisHom.map P` is faithful on `(M.toWittFL, N.toWittFL)` and a `W_n(k)`-FL-morphism
`u : M.toWittFL → N.toWittFL` induces an `A`-linear map `TcrisHom.map P u`, then `u` is
automatically `W_n(k) ⊗ A`-linear and lifts uniquely to `FLModule.Hom M N`. -/
theorem FLModule.Hom.autoCoeffLinear_of_faithful {G : Type*} [Group G]
    (hperf : Function.Surjective (frobenius k p))
    {M N : FLModule (UnramCoeffRing p k n A) (UnramCoeffRing.frob p k n A) p}
    (P : FLPeriodTarget (WittMod p k n) (WittMod.frob p k n) p G)
    (hfaith : Function.Injective (TcrisHom.map P (M := M.toWittFL p k n A hperf)
      (N := N.toWittFL p k n A hperf)))
    (u : FLModule.Hom (M.toWittFL p k n A hperf) (N.toWittFL p k n A hperf))
    (hA : ∀ (a : A) (t : TcrisHom (N.toWittFL p k n A hperf) P),
      TcrisHom.map P u (TcrisHom.map P (FLModule.Hom.smulCoeffWitt p k n A hperf N a) t) =
        TcrisHom.map P (FLModule.Hom.smulCoeffWitt p k n A hperf M a) (TcrisHom.map P u t)) :
    ∃! U : FLModule.Hom M N,
      U.restrictScalars (UnramCoeffRing.includeLeft p k n A)
        (UnramCoeffRing.frob_includeLeft p k n A)
        (UnramCoeffRing.frob_surjective p k n A hperf) = u := by
  let uFun : M.Carrier → N.Carrier := fun x => u.toLinearMap x
  have hcommA : ∀ (a : A) (x : M.Carrier),
      uFun (UnramCoeffRing.includeRight p k n A a • x) =
        UnramCoeffRing.includeRight p k n A a • uFun x := by
    intro a
    have heq : FLModule.Hom.comp (FLModule.Hom.smulCoeffWitt p k n A hperf N a) u =
        FLModule.Hom.comp u (FLModule.Hom.smulCoeffWitt p k n A hperf M a) := by
      apply hfaith
      ext t x
      have h1 : TcrisHom.map P (FLModule.Hom.comp (FLModule.Hom.smulCoeffWitt p k n A hperf N a) u) t =
          TcrisHom.map P u (TcrisHom.map P (FLModule.Hom.smulCoeffWitt p k n A hperf N a) t) :=
        TcrisHom.map_comp P (FLModule.Hom.smulCoeffWitt p k n A hperf N a) u t
      have h2 : TcrisHom.map P (FLModule.Hom.comp u (FLModule.Hom.smulCoeffWitt p k n A hperf M a)) t =
          TcrisHom.map P (FLModule.Hom.smulCoeffWitt p k n A hperf M a) (TcrisHom.map P u t) :=
        TcrisHom.map_comp P u (FLModule.Hom.smulCoeffWitt p k n A hperf M a) t
      rw [h1, h2, hA a t]
    intro x
    exact (congrArg (fun w : FLModule.Hom (M.toWittFL p k n A hperf) (N.toWittFL p k n A hperf) =>
      w.toLinearMap x) heq).symm
  let U : FLModule.Hom M N :=
    { toLinearMap :=
        { toFun := uFun
          map_add' := fun (x y : M.Carrier) => map_add u.toLinearMap x y
          map_smul' := fun (r : UnramCoeffRing p k n A) (x : M.Carrier) => by
            simp only [RingHom.id_apply]
            induction r using TensorProduct.inductionOn with
            | tmul w a =>
              have hwa : w ⊗ₜ[ZMod (p ^ n)] a =
                  UnramCoeffRing.includeLeft p k n A w * UnramCoeffRing.includeRight p k n A a := by
                change w ⊗ₜ[ZMod (p ^ n)] a = (w ⊗ₜ[ZMod (p ^ n)] (1 : A)) * ((1 : WittMod p k n) ⊗ₜ[ZMod (p ^ n)] a)
                rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
              rw [hwa, mul_smul, mul_smul]
              have hW := u.toLinearMap.map_smul' w (UnramCoeffRing.includeRight p k n A a • x)
              change uFun (UnramCoeffRing.includeLeft p k n A w •
                  (UnramCoeffRing.includeRight p k n A a • x)) =
                UnramCoeffRing.includeLeft p k n A w •
                  uFun (UnramCoeffRing.includeRight p k n A a • x) at hW
              rw [hW, hcommA a x]
            | add r₁ r₂ hr₁ hr₂ =>
              rw [add_smul, add_smul]
              exact (map_add u.toLinearMap (r₁ • x) (r₂ • x)).trans (congrArg₂ (· + ·) hr₁ hr₂) }
      map_fil := fun i => by
        rintro _ ⟨x, hx, rfl⟩
        exact u.map_fil i ⟨x, hx, rfl⟩
      comm_divFrob := fun i x => u.comm_divFrob i ⟨x.1, x.2⟩ }
  refine ⟨U, FLModule.Hom.ext fun _ => rfl, fun U' hU' => ?_⟩
  exact FLModule.Hom.restrictScalars_injective _ _ _ (hU'.trans (FLModule.Hom.ext fun _ => rfl))

/-- **Full-Faithfulness Lifting from `W_n(k)` to `W_n(k) ⊗_{ℤ/p^n} A`:**
Whenever `TcrisHom (-, P)` is full and faithful on `(M.toWittFL, N.toWittFL)` over `W_n(k)`,
every `G`-equivariant `A`-linear map `α : TcrisHom N.toWittFL P →+ TcrisHom M.toWittFL P`
is realized by a unique `W_n(k) ⊗_{ℤ/p^n} A`-linear FL morphism `U : FLModule.Hom M N`. -/
theorem TcrisHom.full_faithful_unramCoeff_of_wittFullFaithful {G : Type*} [Group G]
    (hperf : Function.Surjective (frobenius k p))
    {M N : FLModule (UnramCoeffRing p k n A) (UnramCoeffRing.frob p k n A) p}
    (P : FLPeriodTarget (WittMod p k n) (WittMod.frob p k n) p G)
    (hfaith : Function.Injective (TcrisHom.map P (M := M.toWittFL p k n A hperf)
      (N := N.toWittFL p k n A hperf)))
    (hfull : ∀ α : TcrisHom (N.toWittFL p k n A hperf) P →+
        TcrisHom (M.toWittFL p k n A hperf) P,
      (∀ (g : G) (t : TcrisHom (N.toWittFL p k n A hperf) P),
        α (TcrisHom.galAction _ P g t) = TcrisHom.galAction _ P g (α t)) →
      ∃ u : FLModule.Hom (M.toWittFL p k n A hperf) (N.toWittFL p k n A hperf),
        TcrisHom.map P u = α)
    (α : TcrisHom (N.toWittFL p k n A hperf) P →+ TcrisHom (M.toWittFL p k n A hperf) P)
    (hG : ∀ (g : G) (t : TcrisHom (N.toWittFL p k n A hperf) P),
      α (TcrisHom.galAction _ P g t) = TcrisHom.galAction _ P g (α t))
    (hA : ∀ (a : A) (t : TcrisHom (N.toWittFL p k n A hperf) P),
      α (TcrisHom.map P (FLModule.Hom.smulCoeffWitt p k n A hperf N a) t) =
        TcrisHom.map P (FLModule.Hom.smulCoeffWitt p k n A hperf M a) (α t)) :
    ∃! U : FLModule.Hom M N,
      TcrisHom.map P (U.restrictScalars (UnramCoeffRing.includeLeft p k n A)
        (UnramCoeffRing.frob_includeLeft p k n A)
        (UnramCoeffRing.frob_surjective p k n A hperf)) = α := by
  obtain ⟨u, hu⟩ := hfull α hG
  have huA : ∀ (a : A) (t : TcrisHom (N.toWittFL p k n A hperf) P),
      TcrisHom.map P u (TcrisHom.map P (FLModule.Hom.smulCoeffWitt p k n A hperf N a) t) =
        TcrisHom.map P (FLModule.Hom.smulCoeffWitt p k n A hperf M a) (TcrisHom.map P u t) := by
    intro a t
    rw [hu]
    exact hA a t
  obtain ⟨U, hU_eq, hU_uniq⟩ := FLModule.Hom.autoCoeffLinear_of_faithful p k n A hperf P hfaith u huA
  refine ⟨U, ?_, fun U' hU' => ?_⟩
  · dsimp only
    rw [hU_eq, hu]
  · exact hU_uniq U' (hfaith (hU'.trans hu.symm))

/-- **Splitting Product Homomorphism `W_n(k) ⊗_{ℤ/p^n} A →+* (ι → A)`:**
Given a family of `ZMod (p ^ n)`-algebra homomorphisms `e : ι → (WittMod p k n →ₐ[ZMod (p ^ n)] A)`
(e.g., all embeddings `W(k) ↪ O'` when `O'` splits `W(k)`, as in `galois_local_derivation.tex`),
constructs the canonical ring homomorphism `w ⊗ a ↦ (j ↦ e j w * a)`. -/
def wittTensorProdHom {ι : Type*}
    (e : ι → (WittMod p k n →ₐ[ZMod (p ^ n)] A)) :
    UnramCoeffRing p k n A →+* (ι → A) :=
  RingHom.pi fun j =>
    (Algebra.TensorProduct.lift (e j) (AlgHom.id (ZMod (p ^ n)) A)
      (fun _ _ => Commute.all _ _)).toRingHom

omit [CharP k p] in
@[simp]
lemma wittTensorProdHom_tmul {ι : Type*}
    (e : ι → (WittMod p k n →ₐ[ZMod (p ^ n)] A)) (w : WittMod p k n) (a : A) (j : ι) :
    wittTensorProdHom p k n A e (w ⊗ₜ[ZMod (p ^ n)] a) j = e j w * a := rfl

end UnramCoeffRingOps

/-! ### Section 2b: Unramified Period Target on `A_cris / p^n` & Rank-1 Nonvanishing -/

section UnramPeriodTarget

/-- `(p ^ n : AcrisMod n) = 0`. -/
lemma AcrisMod.natCast_p_pow_eq_zero' (n : ℕ) :
    ((p ^ n : ℕ) : AcrisMod (p := p) n) = 0 := by
  rw [Nat.cast_pow]
  change AcrisMod.mk n ((p : Acris (p := p)) ^ n) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)

/-- Canonical Witt-vector embedding `W(k) →+* A_cris` induced by `ι : k →+* O^♭`. -/
def Acris.ofWitt {k : Type*} [CommRing k] (ι : k →+* OFlat (p := p)) :
    WittVector p k →+* Acris (p := p) :=
  haveI : Fact p.Prime := ⟨hp.out⟩
  (Acris.ofAinf (p := p)).toRingHom.comp (WittVector.map ι)

lemma Acris.frob_ofWitt {k : Type*} [CommRing k] [CharP k p]
    (ι : k →+* OFlat (p := p)) (w : WittVector p k) :
    have : Fact p.Prime := ⟨hp.out⟩
    Acris.frob (Acris.ofWitt ι w) = Acris.ofWitt ι (WittVector.frobenius w) := by
  have : Fact p.Prime := ⟨hp.out⟩
  change Acris.frob (Acris.ofAinf (WittVector.map ι w)) =
    Acris.ofAinf (WittVector.map ι (WittVector.frobenius w))
  rw [Acris.frob, Acris.act_ofAinf]
  change Acris.ofAinf (frobEnd (WittVector.map ι w)) = _
  rw [frobEnd_eq_frobenius]
  congr 1
  ext m
  simp [WittVector.coeff_frobenius_charP, map_pow]

lemma Acris.galAct_ofWitt {k : Type*} [CommRing k]
    (ι : k →+* OFlat (p := p)) (g : Gp p) (hfix : ∀ x : k, g • ι x = ι x)
    (w : WittVector p k) :
    Acris.galAct g (Acris.ofWitt ι w) = Acris.ofWitt ι w := by
  have : Fact p.Prime := ⟨hp.out⟩
  change Acris.act (1, g) (Acris.ofAinf (WittVector.map ι w)) = Acris.ofAinf (WittVector.map ι w)
  rw [Acris.act_ofAinf]
  congr 1
  change g • WittVector.map ι w = WittVector.map ι w
  ext m
  change g • (WittVector.map ι w).coeff m = (WittVector.map ι w).coeff m
  simp only [WittVector.map_coeff]
  exact hfix (w.coeff m)

/-- Induced ring homomorphism `W_n(k) →+* A_cris / p^n`. -/
def AcrisMod.ofWittMod {k : Type*} [CommRing k] (ι : k →+* OFlat (p := p)) (n : ℕ) :
    @WittMod p ⟨hp.out⟩ k _ n →+* AcrisMod (p := p) n :=
  haveI : Fact p.Prime := ⟨hp.out⟩
  Ideal.Quotient.lift (Ideal.span {(p : WittVector p k) ^ n})
    ((AcrisMod.mk (p := p) n).toRingHom.comp (Acris.ofWitt ι)) (by
      intro a ha
      rcases Ideal.mem_span_singleton.mp ha with ⟨c, rfl⟩
      rw [RingHom.comp_apply, map_mul, map_pow, map_natCast,
        RingHom.map_mul, map_pow, map_natCast]
      have hp0 : ((p : AcrisMod (p := p) n) ^ n) = 0 := by
        rw [← Nat.cast_pow]; exact AcrisMod.natCast_p_pow_eq_zero' (p := p) n
      rw [hp0, zero_mul])

lemma AcrisMod.ofWittMod_mk {k : Type*} [CommRing k] (ι : k →+* OFlat (p := p))
    (n : ℕ) (w : WittVector p k) :
    AcrisMod.ofWittMod ι n (@WittMod.mk p ⟨hp.out⟩ k _ n w) = AcrisMod.mk n (Acris.ofWitt ι w) := rfl

/-- `WittMod p k n`-module structure on `AcrisMod n` induced by `AcrisMod.ofWittMod ι n`. -/
@[instance_reducible]
def AcrisMod.moduleWittMod {k : Type*} [CommRing k] (ι : k →+* OFlat (p := p)) (n : ℕ) :
    Module (@WittMod p ⟨hp.out⟩ k _ n) (AcrisMod (p := p) n) :=
  Module.compHom (AcrisMod (p := p) n) (AcrisMod.ofWittMod ι n)

private lemma AcrisMod.divFrob_ofWittMod_mul' {k : Type*} [CommRing k] [CharP k p]
    (ι : k →+* OFlat (p := p)) (n r : ℕ) (hr : r ≤ p - 1)
    (c : @WittMod p ⟨hp.out⟩ k _ n) (x : AcrisMod (p := p) n) (hx : x ∈ AcrisMod.fil (p := p) n r) :
    have : Fact p.Prime := ⟨hp.out⟩
    AcrisMod.divFrob n r hr
        ⟨AcrisMod.ofWittMod ι n c * x, Ideal.mul_mem_left _ (AcrisMod.ofWittMod ι n c) hx⟩ =
      AcrisMod.ofWittMod ι n (WittMod.frob p k n c) * AcrisMod.divFrob n r hr ⟨x, hx⟩ := by
  have : Fact p.Prime := ⟨hp.out⟩
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {(p : WittVector p k) ^ n}) c
  obtain ⟨a, ha, hax⟩ := (AcrisMod.mem_fil_iff n r x).mp hx
  have hmul : AcrisMod.ofWittMod ι n (WittMod.mk p k n w) * x =
      AcrisMod.mk n (a * Acris.ofWitt ι w) := by
    rw [AcrisMod.ofWittMod_mk, ← hax, mul_comm]
    exact ((AcrisMod.mk (p := p) n).map_mul' a (Acris.ofWitt ι w)).symm
  have hL : (⟨AcrisMod.ofWittMod ι n (WittMod.mk p k n w) * x,
        Ideal.mul_mem_left _ (AcrisMod.ofWittMod ι n (WittMod.mk p k n w)) hx⟩ :
        (AcrisMod.fil (p := p) n r).restrictScalars ℤ_[p]) =
      ⟨AcrisMod.mk n (a * Acris.ofWitt ι w),
        Ideal.mem_map_of_mem (AcrisMod.mk (p := p) n).toRingHom (Ideal.mul_mem_right _ _ ha)⟩ :=
    Subtype.ext hmul
  have hR : (⟨x, hx⟩ : (AcrisMod.fil (p := p) n r).restrictScalars ℤ_[p]) =
      ⟨AcrisMod.mk n a, Ideal.mem_map_of_mem (AcrisMod.mk (p := p) n).toRingHom ha⟩ :=
    Subtype.ext hax.symm
  have h1 : AcrisMod.divFrob n r hr
      ⟨AcrisMod.ofWittMod ι n (WittMod.mk p k n w) * x,
        Ideal.mul_mem_left _ (AcrisMod.ofWittMod ι n (WittMod.mk p k n w)) hx⟩ =
      AcrisMod.mk n (Acris.divFrob r hr ⟨a * Acris.ofWitt ι w, Ideal.mul_mem_right _ _ ha⟩) :=
    (congrArg (AcrisMod.divFrob n r hr) hL).trans
      (AcrisMod.divFrob_mk n r hr ⟨a * Acris.ofWitt ι w, Ideal.mul_mem_right _ _ ha⟩)
  have h2 : AcrisMod.divFrob n r hr ⟨x, hx⟩ = AcrisMod.mk n (Acris.divFrob r hr ⟨a, ha⟩) :=
    (congrArg (AcrisMod.divFrob n r hr) hR).trans (AcrisMod.divFrob_mk n r hr ⟨a, ha⟩)
  have h3 : Acris.divFrob r hr ⟨a * Acris.ofWitt ι w, Ideal.mul_mem_right _ _ ha⟩ =
      Acris.divFrob r hr ⟨a, ha⟩ * Acris.ofWitt ι (WittVector.frobenius w) :=
    (Acris.divFrob_mul_right r hr ⟨a, ha⟩ (Acris.ofWitt ι w)).trans
      (congrArg (Acris.divFrob r hr ⟨a, ha⟩ * ·) (Acris.frob_ofWitt ι w))
  have hm := (AcrisMod.mk (p := p) n).map_mul' (Acris.divFrob r hr ⟨a, ha⟩)
    (Acris.ofWitt ι (WittVector.frobenius w))
  change AcrisMod.mk n (Acris.divFrob r hr ⟨a, ha⟩ * Acris.ofWitt ι (WittVector.frobenius w)) =
    AcrisMod.mk n (Acris.divFrob r hr ⟨a, ha⟩) *
      AcrisMod.mk n (Acris.ofWitt ι (WittVector.frobenius w)) at hm
  calc AcrisMod.divFrob n r hr
        ⟨AcrisMod.ofWittMod ι n (WittMod.mk p k n w) * x,
          Ideal.mul_mem_left _ (AcrisMod.ofWittMod ι n (WittMod.mk p k n w)) hx⟩
      = AcrisMod.mk n (Acris.divFrob r hr ⟨a * Acris.ofWitt ι w, Ideal.mul_mem_right _ _ ha⟩) := h1
    _ = AcrisMod.mk n (Acris.divFrob r hr ⟨a, ha⟩ * Acris.ofWitt ι (WittVector.frobenius w)) :=
          congrArg (AcrisMod.mk n) h3
    _ = AcrisMod.mk n (Acris.divFrob r hr ⟨a, ha⟩) *
          AcrisMod.mk n (Acris.ofWitt ι (WittVector.frobenius w)) := hm
    _ = AcrisMod.ofWittMod ι n (WittMod.frob p k n (WittMod.mk p k n w)) *
          AcrisMod.divFrob n r hr ⟨x, hx⟩ := by
          rw [h2, WittMod.frob_mk, AcrisMod.ofWittMod_mk, mul_comm]

/-- General unramified period target `(A_cris / p^n)` over `(W_n(k), WittMod.frob, p)` for
any group `Γ` mapping into `Gp p` via `ψ` fixing `ι : k →+* O^♭`. -/
def AcrisModUnramTarget {k : Type*} [CommRing k] [CharP k p]
    (ι : k →+* OFlat (p := p)) (n : ℕ)
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p)
    (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x) :
    FLPeriodTarget (@WittMod p ⟨hp.out⟩ k _ n) (@WittMod.frob p ⟨hp.out⟩ k _ _ n) p Γ :=
  haveI : Fact p.Prime := ⟨hp.out⟩
  letI : Module (WittMod p k n) (AcrisMod (p := p) n) := AcrisMod.moduleWittMod ι n
  { Carrier := AcrisMod (p := p) n
    module := AcrisMod.moduleWittMod ι n
    fil := fun r =>
      { carrier := (AcrisMod.fil (p := p) n r : Set (AcrisMod (p := p) n))
        add_mem' := fun ha hb => Submodule.add_mem _ ha hb
        zero_mem' := Submodule.zero_mem _
        smul_mem' := fun c _ hx => Ideal.mul_mem_left _ (AcrisMod.ofWittMod ι n c) hx }
    fil_zero := by
      ext x
      change x ∈ AcrisMod.fil (p := p) n 0 ↔ True
      rw [AcrisMod.fil_zero]; simp
    fil_antitone := fun _ _ h _ hx => AcrisMod.fil_antitone n h hx
    divFrob := fun r hr =>
      { toFun := fun x => AcrisMod.divFrob n r hr ⟨x.1, x.2⟩
        map_add' := fun x y => (AcrisMod.divFrob n r hr).map_add' ⟨x.1, x.2⟩ ⟨y.1, y.2⟩
        map_smul' := fun c x => AcrisMod.divFrob_ofWittMod_mul' ι n r hr c x.1 x.2 }
    divFrob_succ := fun r hr x => AcrisMod.divFrob_succ n hr ⟨x.1, x.2⟩
    galAct :=
      { toFun := fun g =>
          { toFun := fun x => AcrisMod.galAct n (ψ g) x
            map_add' := fun x y => (AcrisMod.galAct (p := p) n (ψ g)).map_add' x y
            map_smul' := fun c x => by
              obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective
                (I := Ideal.span {(p : WittVector p k) ^ n}) c
              change AcrisMod.galAct n (ψ g) (AcrisMod.ofWittMod ι n (WittMod.mk p k n w) * x) =
                AcrisMod.ofWittMod ι n (WittMod.mk p k n w) * AcrisMod.galAct n (ψ g) x
              have hm := (AcrisMod.galAct (p := p) n (ψ g)).map_mul'
                (AcrisMod.ofWittMod ι n (WittMod.mk p k n w)) x
              change AcrisMod.galAct n (ψ g) (AcrisMod.ofWittMod ι n (WittMod.mk p k n w) * x) =
                AcrisMod.galAct n (ψ g) (AcrisMod.ofWittMod ι n (WittMod.mk p k n w)) *
                  AcrisMod.galAct n (ψ g) x at hm
              rw [hm, AcrisMod.ofWittMod_mk, AcrisMod.galAct_mk, Acris.galAct_ofWitt ι (ψ g) (hfix g) w] }
        map_one' := LinearMap.ext fun a => by
          change AcrisMod.galAct n (ψ 1) a = a
          rw [map_one]; exact AlgHom.congr_fun (AcrisMod.galAct_one n) a
        map_mul' := fun g₁ g₂ => LinearMap.ext fun a => by
          change AcrisMod.galAct n (ψ (g₁ * g₂)) a =
            AcrisMod.galAct n (ψ g₁) (AcrisMod.galAct n (ψ g₂) a)
          rw [map_mul]; exact AlgHom.congr_fun (AcrisMod.galAct_mul n (ψ g₁) (ψ g₂)) a }
    galAct_fil := fun g r _ hx => AcrisMod.galAct_mem_fil n (ψ g) r hx
    galAct_divFrob := fun g r hr x => AcrisMod.galAct_divFrob n (ψ g) r hr ⟨x.1, x.2⟩ }

/-- Canonical generator of `TcrisHom (FLModule.rankOne (WittMod p k n) (WittMod.frob p k n) p r hr)
(AcrisModUnramTarget ι n ψ hfix)` sending `1 ↦ AcrisMod.mk n (Acris.tPrim ^ r)`. -/
def TcrisHom.unramRankOneGen {k : Type*} [CommRing k] [CharP k p]
    (ι : k →+* OFlat (p := p)) (n r : ℕ) (hr : r < p - 1)
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p)
    (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x) :
    TcrisHom (FLModule.rankOne (@WittMod p ⟨hp.out⟩ k _ n) (@WittMod.frob p ⟨hp.out⟩ k _ _ n) p r hr)
      (AcrisModUnramTarget (p := p) ι n ψ hfix) :=
  haveI : Fact p.Prime := ⟨hp.out⟩
  let P := AcrisModUnramTarget (p := p) ι n ψ hfix
  (TcrisHom.equivRankOne P r hr).symm
    ⟨⟨(AcrisMod.mk n (Acris.tPrim (p := p) ^ r) : P.Carrier),
      Ideal.mem_map_of_mem (AcrisMod.mk (p := p) n).toRingHom (Acris.tPrim_pow_mem_pdFil r)⟩,
      (AcrisMod.divFrob_mk n r (Nat.le_of_lt hr)
        ⟨Acris.tPrim (p := p) ^ r, Acris.tPrim_pow_mem_pdFil r⟩).trans
        (congrArg (AcrisMod.mk n) (Acris.divFrob_tPrim_pow r (Nat.le_of_lt hr)))⟩

/-- **Unramified Rank-1 Nonvanishing:**
For every `n ≥ 1` and `0 ≤ r < p - 1`, `TcrisHom.unramRankOneGen ι n r hr ψ hfix ≠ 0`. -/
theorem TcrisHom.unramRankOneGen_ne_zero {k : Type*} [CommRing k] [CharP k p]
    (ι : k →+* OFlat (p := p)) {n : ℕ} (hn : 1 ≤ n) (r : ℕ) (hr : r < p - 1)
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p)
    (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x) :
    TcrisHom.unramRankOneGen (p := p) ι n r hr ψ hfix ≠ 0 := by
  intro h0
  have h1 : (TcrisHom.unramRankOneGen (p := p) ι n r hr ψ hfix).toLinearMap 1 = 0 :=
    congrArg (fun f : TcrisHom _ _ => f.toLinearMap 1) h0
  change AcrisMod.ofWittMod ι n 1 * AcrisMod.mk n (Acris.tPrim (p := p) ^ r) = 0 at h1
  rw [map_one, one_mul] at h1
  have hsmul : (1 : ℤ_[p]) • AcrisMod.mk (p := p) n (Acris.tPrim (p := p) ^ r) = 0 := by
    rwa [one_smul]
  have hdvd : (p : ℤ_[p]) ^ n ∣ (1 : ℤ_[p]) :=
    (AcrisMod.smul_tPrim_pow_eq_zero_iff n hr 1).mp hsmul
  have hpdvd : (p : ℤ_[p]) ∣ (1 : ℤ_[p]) :=
    (dvd_pow_self (p : ℤ_[p]) (by omega : n ≠ 0)).trans hdvd
  have hmax := padicInt_span_p_isMaximal (p := p)
  exact hmax.ne_top (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_span_singleton.mpr hpdvd) isUnit_one)

end UnramPeriodTarget

end UnramifiedCoeffRing

/-! ============================================================================================
## Section 3: Full Faithfulness over `O / p^n` & Faithfulness on `W_n(k) ⊗ (O/p^n)`
============================================================================================ -/

section CoeffModFullFaithfulness

variable {p : ℕ} [hp : ThePrime p]

/-- Restrict an `FLModule A (RingHom.id A) p` (for any commutative `ℤ_[p]`-algebra `A`,
e.g. `A = ZMod (p ^ n)` or `A = O ⧸ Ideal.span {(p : O) ^ n}`) to `(ℤ_[p], id, p)`. -/
abbrev FLModule.toZpOfAlg {A : Type} [CommRing A] [Algebra ℤ_[p] A]
    (M : FLModule.{0, 0} A (RingHom.id A) p) :
    FLModule.{0, 0} ℤ_[p] (RingHom.id ℤ_[p]) p :=
  M.restrictScalars (algebraMap ℤ_[p] A) (fun _ => rfl) Function.surjective_id

/-- Scalar multiplication by `a : A` is an FL-endomorphism of `M.toZpOfAlg`. -/
def FLModule.Hom.smulAlgZp {A : Type} [CommRing A] [Algebra ℤ_[p] A]
    (M : FLModule.{0, 0} A (RingHom.id A) p) (a : A) :
    FLModule.Hom (M.toZpOfAlg (p := p)) (M.toZpOfAlg (p := p)) where
  toLinearMap :=
    { toFun := fun x : M.Carrier => a • x
      map_add' := fun (x y : M.Carrier) => smul_add a x y
      map_smul' := fun (c : ℤ_[p]) (x : M.Carrier) => by
        change a • (algebraMap ℤ_[p] A c • x) = algebraMap ℤ_[p] A c • (a • x)
        rw [smul_comm] }
  map_fil i := by
    rintro _ ⟨x, hx, rfl⟩
    exact Submodule.smul_mem _ a hx
  comm_divFrob i x := by
    let x' : M.fil i := ⟨x.1, x.2⟩
    have h1 := map_smulₛₗ (M.divFrob i) a x'
    change a • M.divFrob i x' = M.divFrob i (a • x')
    rw [h1]; rfl

/-- Canonical `A`-module structure on `TcrisHom M.toZpOfAlg (AcrisModPeriodTarget n)`. -/
@[instance_reducible]
def TcrisHom.moduleAlgZp {A : Type} [CommRing A] [Algebra ℤ_[p] A] (n : ℕ)
    (M : FLModule.{0, 0} A (RingHom.id A) p) :
    Module A (TcrisHom (M.toZpOfAlg (p := p)) (AcrisModPeriodTarget (p := p) n)) where
  smul a t := TcrisHom.map (AcrisModPeriodTarget (p := p) n) (FLModule.Hom.smulAlgZp M a) t
  one_smul t := by
    ext x; let x' : M.Carrier := x
    change t.toLinearMap ((1 : A) • x') = t.toLinearMap x'
    rw [one_smul]
  mul_smul a b t := by
    ext x; let x' : M.Carrier := x
    change t.toLinearMap ((a * b) • x') = t.toLinearMap (b • (a • x'))
    rw [mul_comm, mul_smul]
  smul_zero a := by ext x; change (0 : AcrisMod (p := p) n) = 0; rfl
  smul_add a t₁ t₂ := by ext x; rfl
  add_smul a b t := by
    ext x; let x' : M.Carrier := x
    change t.toLinearMap ((a + b) • x') = t.toLinearMap (a • x') + t.toLinearMap (b • x')
    rw [add_smul]; exact map_add t.toLinearMap _ _
  zero_smul t := by
    ext x; let x' : M.Carrier := x
    have h0 : (0 : A) • x' = 0 := zero_smul A x'
    change t.toLinearMap ((0 : A) • x') = 0
    rw [h0]; exact map_zero t.toLinearMap

/-- **Full Faithfulness over Any `p^n`-Torsion `ℤ_[p]`-Algebra `A` (including `ZMod (p ^ n)` and `O / p^n`):**
For any commutative `ℤ_[p]`-algebra `A` with `(p : A) ^ n = 0` and any `M, N : FLModule A id p`
whose underlying `ℤ_[p]`-FL modules admit a torsion rank-1 dévissage (`HasTorsionRankOneDevissage n`),
every `Gp p`-equivariant `A`-linear map `α : T_cris^*(N, A_cris / p^n) → T_cris^*(M, A_cris / p^n)`
is realized by a unique `A`-linear Fontaine–Laffaille morphism `U : FLModule.Hom M N`. -/
theorem TcrisHom.full_faithful_coeffRing_of_torsionDevissage
    {A : Type} [CommRing A] [Algebra ℤ_[p] A] (n : ℕ) (hApn : (p : A) ^ n = 0)
    {M N : FLModule.{0, 0} A (RingHom.id A) p}
    (hM : FLModule.HasTorsionRankOneDevissage (p := p) n (M.toZpOfAlg (p := p)))
    (hN : FLModule.HasTorsionRankOneDevissage (p := p) n (N.toZpOfAlg (p := p)))
    (α : TcrisHom (N.toZpOfAlg (p := p)) (AcrisModPeriodTarget (p := p) n) →ₗ[ℤ_[p]]
      TcrisHom (M.toZpOfAlg (p := p)) (AcrisModPeriodTarget (p := p) n))
    (hG : TcrisHom.IsGaloisEquiv (AcrisModPeriodTarget (p := p) n) α)
    (hA : ∀ (a : A) (t : TcrisHom (N.toZpOfAlg (p := p)) (AcrisModPeriodTarget (p := p) n)),
      α (TcrisHom.map (AcrisModPeriodTarget (p := p) n) (FLModule.Hom.smulAlgZp N a) t) =
        TcrisHom.map (AcrisModPeriodTarget (p := p) n) (FLModule.Hom.smulAlgZp M a) (α t)) :
    ∃! U : FLModule.Hom M N,
      TcrisHom.mapLinearZp (AcrisModPeriodTarget (p := p) n)
        (U.restrictScalars (algebraMap ℤ_[p] A) (fun _ => rfl) Function.surjective_id) = α := by
  let P := AcrisModPeriodTarget (p := p) n
  have hM_tors : ∀ x : (M.toZpOfAlg (p := p)).Carrier, p ^ n • x = 0 := fun x => by
    let x' : M.Carrier := x
    change p ^ n • x' = 0
    rw [← Nat.cast_smul_eq_nsmul A, Nat.cast_pow, hApn, zero_smul]
  have hN_tors : ∀ y : (N.toZpOfAlg (p := p)).Carrier, p ^ n • y = 0 := fun y => by
    let y' : N.Carrier := y
    change p ^ n • y' = 0
    rw [← Nat.cast_smul_eq_nsmul A, Nat.cast_pow, hApn, zero_smul]
  obtain ⟨u, hu, hu_uniq⟩ :=
    TcrisHom.full_faithful_of_torsionDevissage n hM hN hM_tors hN_tors α hG
  have hfaith := TcrisHom.map_injective_of_torsionDevissage n hM hN hM_tors hN_tors
  let uFun : M.Carrier → N.Carrier := fun x => u.toLinearMap x
  have hcommA : ∀ (a : A) (x : M.Carrier), uFun (a • x) = a • uFun x := by
    intro a
    have heq : FLModule.Hom.comp (FLModule.Hom.smulAlgZp N a) u =
        FLModule.Hom.comp u (FLModule.Hom.smulAlgZp M a) := by
      apply hfaith
      ext t x
      have h1 : TcrisHom.map P (FLModule.Hom.comp (FLModule.Hom.smulAlgZp N a) u) t =
          TcrisHom.map P u (TcrisHom.map P (FLModule.Hom.smulAlgZp N a) t) :=
        TcrisHom.map_comp P (FLModule.Hom.smulAlgZp N a) u t
      have h2 : TcrisHom.map P (FLModule.Hom.comp u (FLModule.Hom.smulAlgZp M a)) t =
          TcrisHom.map P (FLModule.Hom.smulAlgZp M a) (TcrisHom.map P u t) :=
        TcrisHom.map_comp P u (FLModule.Hom.smulAlgZp M a) t
      have hu_app : ∀ s, TcrisHom.map P u s = α s := fun s =>
        congrArg (fun F : TcrisHom _ P →ₗ[ℤ_[p]] TcrisHom _ P => F s) hu
      change (TcrisHom.map P (FLModule.Hom.comp (FLModule.Hom.smulAlgZp N a) u) t).toLinearMap x =
        (TcrisHom.map P (FLModule.Hom.comp u (FLModule.Hom.smulAlgZp M a)) t).toLinearMap x
      rw [h1, h2, hu_app, hu_app, hA a t]
    intro x
    exact (congrArg (fun w : FLModule.Hom (M.toZpOfAlg (p := p)) (N.toZpOfAlg (p := p)) =>
      w.toLinearMap x) heq).symm
  let U : FLModule.Hom M N :=
    { toLinearMap :=
        { toFun := uFun
          map_add' := fun (x y : M.Carrier) => map_add u.toLinearMap x y
          map_smul' := fun (a : A) (x : M.Carrier) => hcommA a x }
      map_fil := fun i => by
        rintro _ ⟨x, hx, rfl⟩
        exact u.map_fil i ⟨x, hx, rfl⟩
      comm_divFrob := fun i x => u.comm_divFrob i ⟨x.1, x.2⟩ }
  refine ⟨U, ?_, fun U' hU' => ?_⟩
  · have hU_res : U.restrictScalars (algebraMap ℤ_[p] A) (fun _ => rfl) Function.surjective_id = u :=
      FLModule.Hom.ext fun _ => rfl
    dsimp only
    rw [hU_res, hu]
  · exact FLModule.Hom.restrictScalars_injective _ _ _ (hu_uniq _ hU')

/-- Restriction of an `UnramCoeffRing p k n A`-FL-module directly to `(ℤ_[p], id, p)`. -/
abbrev FLModule.toZpOfUnramCoeff {k : Type} [CommRing k] [CharP k p] (n : ℕ)
    {A : Type} [CommRing A] [Algebra (ZMod (p ^ n)) A]
    (hperf : Function.Surjective (frobenius k p))
    (M : FLModule.{0, 0} (@UnramCoeffRing p ⟨hp.out⟩ k _ n A _ _)
      (@UnramCoeffRing.frob p ⟨hp.out⟩ k _ _ n A _ _) p) :
    FLModule.{0, 0} ℤ_[p] (RingHom.id ℤ_[p]) p :=
  haveI : Fact p.Prime := ⟨hp.out⟩
  M.restrictScalars
    ((UnramCoeffRing.includeLeft p k n A).comp (WittMod.fromZp (p := p) k n))
    (fun c => by
      change UnramCoeffRing.includeLeft p k n A (WittMod.fromZp (p := p) k n c) =
        UnramCoeffRing.frob p k n A (UnramCoeffRing.includeLeft p k n A (WittMod.fromZp (p := p) k n c))
      rw [← UnramCoeffRing.frob_includeLeft, WittMod.frob_fromZp])
    (UnramCoeffRing.frob_surjective p k n A hperf)

/-- Every `FLModule` over `UnramCoeffRing p k n A` is automatically `p^n`-torsion. -/
lemma FLModule.toZpOfUnramCoeff_pn_torsion {k : Type} [CommRing k] [CharP k p] (n : ℕ)
    {A : Type} [CommRing A] [Algebra (ZMod (p ^ n)) A]
    (hperf : Function.Surjective (frobenius k p))
    (M : FLModule.{0, 0} (@UnramCoeffRing p ⟨hp.out⟩ k _ n A _ _)
      (@UnramCoeffRing.frob p ⟨hp.out⟩ k _ _ n A _ _) p)
    (x : (M.toZpOfUnramCoeff (p := p) n hperf).Carrier) :
    p ^ n • x = 0 := by
  have : Fact p.Prime := ⟨hp.out⟩
  let x' : M.Carrier := x
  change p ^ n • x' = 0
  rw [← Nat.cast_smul_eq_nsmul (UnramCoeffRing p k n A)]
  have h0 : ((p ^ n : ℕ) : UnramCoeffRing p k n A) = 0 := by
    rw [← map_natCast (UnramCoeffRing.includeLeft p k n A),
      WittMod.natCast_p_pow_eq_zero p k n, map_zero]
  rw [h0]
  exact zero_smul (UnramCoeffRing p k n A) x'

/-- Restriction of a morphism over `UnramCoeffRing p k n A` to `(ℤ_[p], id, p)`. -/
abbrev FLModule.Hom.toZpOfUnramCoeff {k : Type} [CommRing k] [CharP k p] (n : ℕ)
    {A : Type} [CommRing A] [Algebra (ZMod (p ^ n)) A]
    (hperf : Function.Surjective (frobenius k p))
    {M N : FLModule.{0, 0} (@UnramCoeffRing p ⟨hp.out⟩ k _ n A _ _)
      (@UnramCoeffRing.frob p ⟨hp.out⟩ k _ _ n A _ _) p}
    (U : FLModule.Hom M N) :
    FLModule.Hom (M.toZpOfUnramCoeff (p := p) n hperf) (N.toZpOfUnramCoeff (p := p) n hperf) :=
  U.restrictScalars (σ₀ := RingHom.id ℤ_[p])
    ((@UnramCoeffRing.includeLeft p ⟨hp.out⟩ k _ n A _ _).comp (WittMod.fromZp (p := p) k n))
    (fun c => by
      have : Fact p.Prime := ⟨hp.out⟩
      change UnramCoeffRing.includeLeft p k n A (WittMod.fromZp (p := p) k n c) =
        UnramCoeffRing.frob p k n A
          (UnramCoeffRing.includeLeft p k n A (WittMod.fromZp (p := p) k n c))
      rw [← UnramCoeffRing.frob_includeLeft, WittMod.frob_fromZp])
    (@UnramCoeffRing.frob_surjective p ⟨hp.out⟩ k _ _ n A _ _ hperf)

/-- **Faithfulness Lifting to `W_n(k) ⊗_{ℤ/p^n} A` (Torsion Dévissage):**
`T_cris^*(-, A_cris / p^n)` is faithful on `FLModule.Hom M N` over `UnramCoeffRing p k n A`
whenever `M.toZpOfUnramCoeff` and `N.toZpOfUnramCoeff` admit a torsion rank-1 dévissage. -/
theorem TcrisHom.map_injective_unramCoeff_of_torsionDevissage
    {k : Type} [CommRing k] [CharP k p] (n : ℕ)
    {A : Type} [CommRing A] [Algebra (ZMod (p ^ n)) A]
    (hperf : Function.Surjective (frobenius k p))
    {M N : FLModule.{0, 0} (@UnramCoeffRing p ⟨hp.out⟩ k _ n A _ _)
      (@UnramCoeffRing.frob p ⟨hp.out⟩ k _ _ n A _ _) p}
    (hM : FLModule.HasTorsionRankOneDevissage (p := p) n (M.toZpOfUnramCoeff (p := p) n hperf))
    (hN : FLModule.HasTorsionRankOneDevissage (p := p) n (N.toZpOfUnramCoeff (p := p) n hperf)) :
    Function.Injective (fun U : FLModule.Hom M N =>
      TcrisHom.mapLinearZp (AcrisModPeriodTarget (p := p) n) (U.toZpOfUnramCoeff (p := p) n hperf)) := by
  intro U₁ U₂ h
  have h1 := TcrisHom.map_injective_of_torsionDevissage n hM hN
    (FLModule.toZpOfUnramCoeff_pn_torsion n hperf M)
    (FLModule.toZpOfUnramCoeff_pn_torsion n hperf N) h
  exact FLModule.Hom.restrictScalars_injective _ _ _ h1

end CoeffModFullFaithfulness

/-! ============================================================================================
## Section 4: Closure Properties and Scope of `HasTorsionRankOneDevissage`, Base Change & Galois Descent
============================================================================================ -/

section DevissageAuditAndClosure

variable {p : ℕ} [hp : ThePrime p]

/-- Direct sum `M × N` of two Fontaine–Laffaille modules over `(R, σ, p)`. -/
@[reducible]
def FLModule.prod {R : Type*} [CommRing R] {σ : R →+* R} {q : ℕ}
    (M N : FLModule R σ q) : FLModule R σ q where
  Carrier := M.Carrier × N.Carrier
  fil i := (M.fil i).prod (N.fil i)
  fil_zero := by rw [M.fil_zero, N.fil_zero, Submodule.prod_top]
  fil_top := by rw [M.fil_top, N.fil_top, Submodule.prod_bot]
  fil_antitone _ _ h := Submodule.prod_mono (M.fil_antitone h) (N.fil_antitone h)
  divFrob i :=
    { toFun := fun z => (M.divFrob i ⟨z.1.1, z.2.1⟩, N.divFrob i ⟨z.1.2, z.2.2⟩)
      map_add' := fun z₁ z₂ =>
        Prod.ext (map_add (M.divFrob i) ⟨z₁.1.1, z₁.2.1⟩ ⟨z₂.1.1, z₂.2.1⟩)
          (map_add (N.divFrob i) ⟨z₁.1.2, z₁.2.2⟩ ⟨z₂.1.2, z₂.2.2⟩)
      map_smul' := fun r z =>
        Prod.ext (map_smulₛₗ (M.divFrob i) r ⟨z.1.1, z.2.1⟩)
          (map_smulₛₗ (N.divFrob i) r ⟨z.1.2, z.2.2⟩) }
  divFrob_succ i z := Prod.ext (M.divFrob_succ i ⟨z.1.1, z.2.1⟩) (N.divFrob_succ i ⟨z.1.2, z.2.2⟩)
  span_range_divFrob := by
    let Sp : Submodule R (M.Carrier × N.Carrier) :=
      Submodule.span R (⋃ i : Fin (q - 1),
        Set.range (fun z : ↥((M.fil i.1).prod (N.fil i.1)) =>
          (M.divFrob i.1 ⟨z.1.1, z.2.1⟩, N.divFrob i.1 ⟨z.1.2, z.2.2⟩)))
    change Sp = ⊤
    have hM : ∀ x : M.Carrier, (x, (0 : N.Carrier)) ∈ Sp := by
      have hmem : ∀ x ∈ Submodule.span R (⋃ i : Fin (q - 1), Set.range (M.divFrob i.1)),
          (x, (0 : N.Carrier)) ∈ Sp := by
        intro x hx
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
        · rintro _ ⟨_, ⟨i, rfl⟩, ⟨y, rfl⟩⟩
          have h0 : N.divFrob i.1 ⟨(0 : N.Carrier), Submodule.zero_mem _⟩ = 0 := map_zero _
          rw [← h0]
          exact Submodule.subset_span (Set.mem_iUnion.mpr
            ⟨i, ⟨⟨(y.1, 0), ⟨y.2, Submodule.zero_mem _⟩⟩, rfl⟩⟩)
        · exact Submodule.zero_mem Sp
        · intro a b _ _ ha hb
          convert Submodule.add_mem Sp ha hb using 1
          simp
        · intro r a _ ha
          convert Submodule.smul_mem Sp r ha using 1
          simp
      intro x; exact hmem x (by rw [M.span_range_divFrob]; trivial)
    have hN : ∀ y : N.Carrier, ((0 : M.Carrier), y) ∈ Sp := by
      have hmem : ∀ y ∈ Submodule.span R (⋃ i : Fin (q - 1), Set.range (N.divFrob i.1)),
          ((0 : M.Carrier), y) ∈ Sp := by
        intro y hy
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
        · rintro _ ⟨_, ⟨i, rfl⟩, ⟨x, rfl⟩⟩
          have h0 : M.divFrob i.1 ⟨(0 : M.Carrier), Submodule.zero_mem _⟩ = 0 := map_zero _
          rw [← h0]
          exact Submodule.subset_span (Set.mem_iUnion.mpr
            ⟨i, ⟨⟨(0, x.1), ⟨Submodule.zero_mem _, x.2⟩⟩, rfl⟩⟩)
        · exact Submodule.zero_mem Sp
        · intro a b _ _ ha hb
          convert Submodule.add_mem Sp ha hb using 1
          simp
        · intro r a _ ha
          convert Submodule.smul_mem Sp r ha using 1
          simp
      intro y; exact hmem y (by rw [N.span_range_divFrob]; trivial)
    rw [eq_top_iff]
    rintro ⟨x, y⟩ _
    have hsplit : (x, y) = (x, (0 : N.Carrier)) + ((0 : M.Carrier), y) := by simp
    rw [hsplit]
    exact Submodule.add_mem Sp (hM x) (hN y)

/-- Canonical split strict short exact sequence `0 → M → M × N → N → 0`. -/
def FLModule.prod_strictShortExact {R : Type*} [CommRing R] {σ : R →+* R} {q : ℕ}
    (M N : FLModule R σ q) : FLModule.StrictShortExact M (FLModule.prod M N) N where
  ι :=
    { toLinearMap :=
        { toFun := fun x : M.Carrier => (x, (0 : N.Carrier))
          map_add' := fun x₁ x₂ => Prod.ext rfl (add_zero 0).symm
          map_smul' := fun r x => Prod.ext rfl (smul_zero r).symm }
      map_fil := fun i => by rintro _ ⟨x, hx, rfl⟩; exact ⟨hx, Submodule.zero_mem _⟩
      comm_divFrob := fun i x => Prod.ext rfl (map_zero (N.divFrob i)).symm }
  π :=
    { toLinearMap :=
        { toFun := fun z : M.Carrier × N.Carrier => z.2
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      map_fil := fun i => by rintro _ ⟨z, hz, rfl⟩; exact hz.2
      comm_divFrob := fun _ _ => rfl }
  inj := fun _ _ h => (Prod.mk.inj h).1
  surj := fun y => ⟨(0, y), rfl⟩
  exact := by
    ext z
    rcases z with ⟨x, y⟩
    simp only [LinearMap.mem_range, LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq]
    exact ⟨fun ⟨_, _, hy⟩ => hy.symm, fun hy => ⟨x, rfl, hy.symm⟩⟩
  strict_ι i := by
    ext z
    rcases z with ⟨x, y⟩
    simp only [Submodule.mem_map, Submodule.mem_inf, LinearMap.mem_range, LinearMap.coe_mk,
      AddHom.coe_mk, Prod.mk.injEq, FLModule.prod, Submodule.mem_prod]
    constructor
    · rintro ⟨a, ha, rfl, rfl⟩
      exact ⟨⟨ha, Submodule.zero_mem _⟩, a, rfl, rfl⟩
    · rintro ⟨⟨hx, _⟩, a, rfl, rfl⟩
      exact ⟨a, hx, rfl, rfl⟩
  strict_π i := by
    ext y
    simp only [Submodule.mem_map, LinearMap.coe_mk, AddHom.coe_mk, FLModule.prod, Submodule.mem_prod]
    exact ⟨fun ⟨_, ⟨_, hy⟩, h⟩ => h ▸ hy, fun hy => ⟨(0, y), ⟨Submodule.zero_mem _, hy⟩, rfl⟩⟩

/-- Closure of `HasTorsionRankOneDevissage` under `FLModule.Iso`. -/
theorem FLModule.HasTorsionRankOneDevissage.of_iso {n : ℕ}
    {M N : FLModule.{0, 0} ℤ_[p] (RingHom.id ℤ_[p]) p}
    (e : FLModule.Iso M N) (hN : FLModule.HasTorsionRankOneDevissage (p := p) n N) :
    FLModule.HasTorsionRankOneDevissage (p := p) n M := by
  cases hN with
  | zero _ hsub =>
    refine FLModule.HasTorsionRankOneDevissage.zero M ⟨fun x y => ?_⟩
    apply e.hom_bijective.1
    exact hsub.elim _ _
  | rankOneMod m r hm hr _ e' =>
    exact FLModule.HasTorsionRankOneDevissage.rankOneMod m r hm hr M
      { hom := FLModule.Hom.comp e'.hom e.hom
        inv := FLModule.Hom.comp e.inv e'.inv
        hom_inv := by
          apply FLModule.Hom.ext; intro x
          have h1 := congrArg (fun w : FLModule.Hom N N => w.toLinearMap (e'.inv.toLinearMap x)) e.hom_inv
          have h2 := congrArg (fun w : FLModule.Hom _ _ => w.toLinearMap x) e'.hom_inv
          exact (congrArg e'.hom.toLinearMap h1).trans h2
        inv_hom := by
          apply FLModule.Hom.ext; intro x
          have h1 := congrArg (fun w : FLModule.Hom N N => w.toLinearMap (e.hom.toLinearMap x)) e'.inv_hom
          have h2 := congrArg (fun w : FLModule.Hom M M => w.toLinearMap x) e.inv_hom
          exact (congrArg e.inv.toLinearMap h1).trans h2 }
  | @ext B₁ _ B₂ SB h₁ h₂ =>
    have hinv_inj : Function.Injective e.inv.toLinearMap := fun y₁ y₂ hy => by
      have h1 := congrArg (fun w : FLModule.Hom N N => w.toLinearMap y₁) e.hom_inv
      have h2 := congrArg (fun w : FLModule.Hom N N => w.toLinearMap y₂) e.hom_inv
      exact h1.symm.trans ((congrArg e.hom.toLinearMap hy).trans h2)
    refine FLModule.HasTorsionRankOneDevissage.ext ?_ h₁ h₂
    exact
      { ι := FLModule.Hom.comp e.inv SB.ι
        π := FLModule.Hom.comp SB.π e.hom
        inj := hinv_inj.comp SB.inj
        surj := SB.surj.comp e.hom_bijective.2
        exact := by
          ext x
          simp only [LinearMap.mem_range, LinearMap.mem_ker, FLModule.Hom.comp, LinearMap.comp_apply]
          constructor
          · rintro ⟨a, rfl⟩
            have h1 : e.hom.toLinearMap (e.inv.toLinearMap (SB.ι.toLinearMap a)) = SB.ι.toLinearMap a :=
              congrArg (fun w : FLModule.Hom N N => w.toLinearMap (SB.ι.toLinearMap a)) e.hom_inv
            rw [h1]
            exact LinearMap.mem_ker.mp (SB.exact ▸ ⟨a, rfl⟩)
          · intro hx
            have hmem : e.hom.toLinearMap x ∈ LinearMap.range SB.ι.toLinearMap := by
              rw [SB.exact]; exact hx
            rcases hmem with ⟨a, ha⟩
            refine ⟨a, ?_⟩
            have h1 : e.inv.toLinearMap (e.hom.toLinearMap x) = x :=
              congrArg (fun w : FLModule.Hom M M => w.toLinearMap x) e.inv_hom
            rw [ha, h1]
        strict_ι := fun i => by
          ext x
          simp only [Submodule.mem_map, Submodule.mem_inf, LinearMap.mem_range, FLModule.Hom.comp,
            LinearMap.comp_apply]
          constructor
          · rintro ⟨a, ha, rfl⟩
            exact ⟨e.inv.map_fil i ⟨SB.ι.toLinearMap a, SB.ι.map_fil i ⟨a, ha, rfl⟩, rfl⟩, a, rfl⟩
          · rintro ⟨hx, a, rfl⟩
            have hmem : SB.ι.toLinearMap a ∈ N.fil i ⊓ LinearMap.range SB.ι.toLinearMap := by
              refine ⟨?_, a, rfl⟩
              have h1 : e.hom.toLinearMap (e.inv.toLinearMap (SB.ι.toLinearMap a)) = SB.ι.toLinearMap a :=
                congrArg (fun w : FLModule.Hom N N => w.toLinearMap (SB.ι.toLinearMap a)) e.hom_inv
              rw [← h1]
              exact e.hom.map_fil i ⟨_, hx, rfl⟩
            rw [← SB.strict_ι i] at hmem
            rcases hmem with ⟨a', ha', ha'eq⟩
            exact ⟨a', ha', congrArg e.inv.toLinearMap ha'eq⟩
        strict_π := fun i => by
          change Submodule.map (SB.π.toLinearMap.comp e.hom.toLinearMap) (M.fil i) = B₂.fil i
          rw [Submodule.map_comp]
          have hmap : Submodule.map e.hom.toLinearMap (M.fil i) = N.fil i := by
            apply le_antisymm (e.hom.map_fil i)
            intro y hy
            refine ⟨e.inv.toLinearMap y, e.inv.map_fil i ⟨y, hy, rfl⟩, ?_⟩
            exact congrArg (fun w : FLModule.Hom N N => w.toLinearMap y) e.hom_inv
          rw [hmap, SB.strict_π i] }

/-- Monotonicity of `HasTorsionRankOneDevissage` in the torsion level `n`. -/
theorem FLModule.HasTorsionRankOneDevissage.mono {m n : ℕ} (hmn : m ≤ n)
    {M : FLModule.{0, 0} ℤ_[p] (RingHom.id ℤ_[p]) p}
    (hM : FLModule.HasTorsionRankOneDevissage (p := p) m M) :
    FLModule.HasTorsionRankOneDevissage (p := p) n M := by
  induction hM with
  | zero B hsub => exact FLModule.HasTorsionRankOneDevissage.zero B hsub
  | rankOneMod k r hk hr B e =>
    exact FLModule.HasTorsionRankOneDevissage.rankOneMod k r (le_trans hk hmn) hr B e
  | ext SB _ _ ih₁ ih₂ => exact FLModule.HasTorsionRankOneDevissage.ext SB ih₁ ih₂

/-- Closure of `HasTorsionRankOneDevissage` under finite direct sums (`FLModule.prod`). -/
theorem FLModule.HasTorsionRankOneDevissage.prod {n : ℕ}
    {M N : FLModule.{0, 0} ℤ_[p] (RingHom.id ℤ_[p]) p}
    (hM : FLModule.HasTorsionRankOneDevissage (p := p) n M)
    (hN : FLModule.HasTorsionRankOneDevissage (p := p) n N) :
    FLModule.HasTorsionRankOneDevissage (p := p) n (FLModule.prod M N) :=
  FLModule.HasTorsionRankOneDevissage.ext (FLModule.prod_strictShortExact M N) hM hN

/-- Every module satisfying `HasTorsionRankOneDevissage n` is annihilated by some `p^N`
(note: an extension of `p^n`-torsion modules can be `p^{2n}`-torsion, e.g.
`0 → ℤ/p → ℤ/p^2 → ℤ/p → 0`, which is why `FLFullFaithfulnessGeneral` keeps `p^n`-torsion
as an explicit hypothesis). -/
theorem FLModule.HasTorsionRankOneDevissage.exists_pow_torsion {n : ℕ}
    {M : FLModule.{0, 0} ℤ_[p] (RingHom.id ℤ_[p]) p}
    (hM : FLModule.HasTorsionRankOneDevissage (p := p) n M) :
    ∃ N : ℕ, ∀ x : M.Carrier, p ^ N • x = 0 := by
  induction hM with
  | zero B hsub => exact ⟨0, fun x => hsub.elim _ _⟩
  | rankOneMod m r hm hr B e =>
    refine ⟨n, fun x => ?_⟩
    apply e.hom_bijective.1
    rw [map_nsmul, map_zero]
    exact FLModule.rankOneMod_pn_torsion hm r hr (e.hom.toLinearMap x)
  | @ext B₁ B B₂ SB _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨N₁, hN₁⟩
    rcases ih₂ with ⟨N₂, hN₂⟩
    refine ⟨N₁ + N₂, fun x => ?_⟩
    have hπ : SB.π.toLinearMap (p ^ N₂ • x) = 0 := by
      rw [map_nsmul, hN₂ (SB.π.toLinearMap x)]
    have hmem : p ^ N₂ • x ∈ LinearMap.range SB.ι.toLinearMap := by
      rw [SB.exact]; exact hπ
    rcases hmem with ⟨a, ha⟩
    rw [pow_add, mul_nsmul', ← ha, ← map_nsmul, hN₁ a, map_zero]

/-- **Structure of Modules with `HasTorsionRankOneDevissage`:**
Every nontrivial Fontaine–Laffaille module `M` over `(ℤ_[p], id, p)` satisfying
`HasTorsionRankOneDevissage n M` admits a strict injective morphism
`FLModule.rankOneMod m r hr ↪ M` with `1 ≤ m ≤ n` and `r < p - 1`.
In particular, any irreducible rank-`d` (`d ≥ 2`) FL module over `𝔽_p` (or any FL module
without an eigenvector of eigenvalue `1` for `Φ^r`) cannot satisfy `HasTorsionRankOneDevissage n`. -/
theorem FLModule.exists_injective_rankOneMod_of_hasTorsionRankOneDevissage {n : ℕ}
    {M : FLModule.{0, 0} ℤ_[p] (RingHom.id ℤ_[p]) p}
    (hM : FLModule.HasTorsionRankOneDevissage (p := p) n M)
    (hne : Nontrivial M.Carrier) :
    ∃ (m r : ℕ) (_hm1 : 1 ≤ m) (_hmn : m ≤ n) (hr : r < p - 1)
      (ι : FLModule.Hom (FLModule.rankOneMod (p := p) m r hr) M),
      Function.Injective ι.toLinearMap := by
  induction hM with
  | zero B hsub =>
    exact absurd hne (not_nontrivial_iff_subsingleton.mpr hsub)
  | rankOneMod m r hm hr B e =>
    have hm1 : 1 ≤ m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      subst hm0
      obtain ⟨x, y, hxy⟩ := hne
      apply hxy
      apply e.hom_bijective.1
      have hsub : Subsingleton (ZpMod p 0) := ⟨fun a b => by
        obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a
        obtain ⟨b', rfl⟩ := Ideal.Quotient.mk_surjective b
        rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, pow_zero]
        exact one_dvd _⟩
      exact hsub.elim _ _
    have hinv_inj : Function.Injective e.inv.toLinearMap := fun y₁ y₂ hy => by
      have h1 := congrArg (fun w : FLModule.Hom _ _ => w.toLinearMap y₁) e.hom_inv
      have h2 := congrArg (fun w : FLModule.Hom _ _ => w.toLinearMap y₂) e.hom_inv
      exact h1.symm.trans ((congrArg e.hom.toLinearMap hy).trans h2)
    exact ⟨m, r, hm1, hm, hr, e.inv, hinv_inj⟩
  | @ext B₁ B B₂ SB _ _ ih₁ ih₂ =>
    by_cases hB₁ : Nontrivial B₁.Carrier
    · obtain ⟨m, r, hm1, hmn, hr, ι₁, hι₁⟩ := ih₁ hB₁
      exact ⟨m, r, hm1, hmn, hr, FLModule.Hom.comp SB.ι ι₁, SB.inj.comp hι₁⟩
    · rw [not_nontrivial_iff_subsingleton] at hB₁
      have hπ_inj : Function.Injective SB.π.toLinearMap := by
        intro x y hxy
        have hker : x - y ∈ LinearMap.ker SB.π.toLinearMap := by
          rw [LinearMap.mem_ker, map_sub, hxy, sub_self]
        rw [← SB.exact] at hker
        rcases hker with ⟨a, ha⟩
        have ha0 : a = 0 := hB₁.elim a 0
        rw [ha0, map_zero] at ha
        exact sub_eq_zero.mp ha.symm
      have hB₂ : Nontrivial B₂.Carrier := by
        obtain ⟨x, y, hxy⟩ := hne
        exact ⟨⟨SB.π.toLinearMap x, SB.π.toLinearMap y, fun h => hxy (hπ_inj h)⟩⟩
      obtain ⟨m, r, hm1, hmn, hr, ι₂, hι₂⟩ := ih₂ hB₂
      let eπ : B.Carrier ≃ₗ[ℤ_[p]] B₂.Carrier := LinearEquiv.ofBijective SB.π.toLinearMap ⟨hπ_inj, SB.surj⟩
      have heπ_fil : ∀ (i : ℕ) (b : B₂.Carrier), b ∈ B₂.fil i → eπ.symm b ∈ B.fil i := by
        intro i b hb
        rw [← SB.strict_π i] at hb
        rcases hb with ⟨x, hx, hxb⟩
        have hEq : eπ.symm b = x := hπ_inj ((eπ.apply_symm_apply b).trans hxb.symm)
        rwa [hEq]
      let πInv : FLModule.Hom B₂ B :=
        { toLinearMap := eπ.symm.toLinearMap
          map_fil := fun i => by rintro _ ⟨b, hb, rfl⟩; exact heπ_fil i b hb
          comm_divFrob := fun i b => by
            apply hπ_inj
            have h1 : SB.π.toLinearMap (eπ.symm (B₂.divFrob i b)) = B₂.divFrob i b :=
              eπ.apply_symm_apply _
            have h2 : SB.π.toLinearMap (B.divFrob i ⟨eπ.symm b.1, heπ_fil i b.1 b.2⟩) =
                B₂.divFrob i ⟨SB.π.toLinearMap (eπ.symm b.1), _⟩ :=
              SB.π.comm_divFrob i ⟨eπ.symm b.1, heπ_fil i b.1 b.2⟩
            change SB.π.toLinearMap (eπ.symm (B₂.divFrob i b)) =
              SB.π.toLinearMap (B.divFrob i ⟨eπ.symm b.1, heπ_fil i b.1 b.2⟩)
            rw [h1, h2]
            congr 1
            exact Subtype.ext (eπ.apply_symm_apply b.1).symm }
      exact ⟨m, r, hm1, hmn, hr, FLModule.Hom.comp πInv ι₂, eπ.symm.injective.comp hι₂⟩

/-- **Concrete Rank-2 Irreducible FL Module over `ℤ_[p] / (p)` (`2 < p`):**
Carrier `(ℤ_[p] / (p)) × (ℤ_[p] / (p))`, pure weight `0` (`Fil^0 = ⊤`, `Fil^{j+1} = ⊥`),
and `Φ^0(x, y) = (a • y, x)` where `a : ℤ_[p]` is a unit modulo `p` (e.g. a non-square mod `p`). -/
def FLModule.irredRankTwoModP (hp2 : 2 < p) (a : ℤ_[p]) (ha_unit : IsUnit (Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ 1}) a)) :
    FLModule.{0, 0} ℤ_[p] (RingHom.id ℤ_[p]) p where
  Carrier := ZpMod p 1 × ZpMod p 1
  fil j := if j = 0 then ⊤ else ⊥
  fil_zero := by simp
  fil_top := by
    have hne : p - 1 ≠ 0 := by omega
    simp [hne]
  fil_antitone a' b' hab := by
    by_cases ha' : a' = 0 <;> by_cases hb' : b' = 0
    · simp [ha', hb']
    · simp [ha', hb']
    · omega
    · simp [ha', hb']
  divFrob j :=
    if hj : j = 0 then
      { toFun := fun z => (a • z.1.2, z.1.1)
        map_add' := fun z₁ z₂ => Prod.ext (smul_add a _ _) rfl
        map_smul' := fun c z => Prod.ext (smul_comm a c z.1.2) rfl }
    else 0
  divFrob_succ j z := by
    by_cases hj : j = 0
    · subst hj
      have hz0 : z.1 = 0 := by
        have hz := z.2
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Submodule.mem_bot] at hz
        exact hz
      simp [hz0]
    · simp only [hj, Nat.add_eq_zero_iff, one_ne_zero, and_false, dite_false,
        LinearMap.zero_apply, smul_zero]
  span_range_divFrob := by
    rw [eq_top_iff]
    rintro ⟨x, y⟩ _
    rcases ha_unit.exists_left_inv with ⟨ainv, hainv⟩
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective ainv
    have hba : b • (a • x) = x := by
      rw [smul_smul]
      change Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ 1}) (b * a) * x = x
      rw [map_mul, hb, hainv, one_mul]
    have h0 : (0 : ℕ) < p - 1 := by omega
    have heq : (a • (b • x), y) = (x, y) := Prod.ext (by rw [smul_comm, hba]) rfl
    rw [← heq]
    refine Submodule.subset_span (Set.mem_iUnion.mpr ⟨⟨0, h0⟩, ⟨⟨(y, b • x), by simp⟩, ?_⟩⟩)
    simp only [↓reduceDIte, LinearMap.coe_mk, AddHom.coe_mk]

/-- **Counterexample for `HasTorsionRankOneDevissage`:**
For `2 < p` and any `a : ℤ_[p]` whose mod-`p` class is a unit and `a ≢ 1 (mod p)` (in particular
any non-square `a ∈ (ℤ/pℤ)ˣ`), the nonzero `p`-torsion rank-2 FL module
`FLModule.irredRankTwoModP hp2 a ha_unit` does not satisfy `HasTorsionRankOneDevissage n`
for any `n : ℕ`. -/
theorem FLModule.not_hasTorsionRankOneDevissage_irredRankTwoModP
    (hp2 : 2 < p) (a : ℤ_[p])
    (ha_unit : IsUnit (Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ 1}) a))
    (ha_ne_one : Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ 1}) a ≠ 1)
    (n : ℕ) :
    ¬ FLModule.HasTorsionRankOneDevissage (p := p) n
      (FLModule.irredRankTwoModP (p := p) hp2 a ha_unit) := by
  intro hdev
  have h1ne0 : (1 : ZpMod p 1) ≠ 0 := by
    intro h0
    have hmem := Ideal.Quotient.eq_zero_iff_mem.mp h0
    rw [pow_one] at hmem
    exact (padicInt_span_p_isMaximal (p := p)).ne_top (Ideal.eq_top_of_isUnit_mem _ hmem isUnit_one)
  have hne : Nontrivial (FLModule.irredRankTwoModP (p := p) hp2 a ha_unit).Carrier :=
    ⟨⟨(1, 0), (0, 0), fun h => h1ne0 (Prod.mk.inj h).1⟩⟩
  obtain ⟨m, r, hm1, _, hr, ι, hι_inj⟩ :=
    FLModule.exists_injective_rankOneMod_of_hasTorsionRankOneDevissage hdev hne
  have h1m_ne0 : (1 : ZpMod p m) ≠ 0 := by
    intro h0
    have hdvd : (p : ℤ_[p]) ^ m ∣ (1 : ℤ_[p]) :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    have hpdvd : (p : ℤ_[p]) ∣ (1 : ℤ_[p]) :=
      (dvd_pow_self (p : ℤ_[p]) (by omega : m ≠ 0)).trans hdvd
    exact (padicInt_span_p_isMaximal (p := p)).ne_top
      (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_span_singleton.mpr hpdvd) isUnit_one)
  -- `r` must be `0`, because if `r ≥ 1` then `1 ∈ rankOneMod.fil 1` maps into `irredRankTwoModP.fil 1 = ⊥`.
  have hr0 : r = 0 := by
    by_contra hr_ne
    have h1_fil : (1 : ZpMod p m) ∈ (FLModule.rankOneMod (p := p) m r hr).fil 1 := by
      have h1r : 1 ≤ r := by omega
      simp only [FLModule.rankOneMod, h1r, ↓reduceIte]
      trivial
    have hmem := ι.map_fil 1 ⟨(1 : ZpMod p m), h1_fil, rfl⟩
    simp only [FLModule.irredRankTwoModP, one_ne_zero, ↓reduceIte] at hmem
    have h0 : ι.toLinearMap (1 : ZpMod p m) = 0 := (Submodule.mem_bot ℤ_[p]).mp hmem
    exact h1m_ne0 (hι_inj (h0.trans (map_zero ι.toLinearMap).symm))
  subst hr0
  -- Now `ι(1) = (x, y)` is fixed by `Φ^0`, so `(a • y, x) = (x, y)`, hence `(a - 1) • x = 0`.
  set z : ZpMod p 1 × ZpMod p 1 := ι.toLinearMap (1 : ZpMod p m)
  have hz_ne0 : z ≠ 0 := fun h0 => h1m_ne0 (hι_inj (h0.trans (map_zero ι.toLinearMap).symm))
  have hfix : (a • z.2, z.1) = z := by
    have hc := ι.comm_divFrob 0 ⟨(1 : ZpMod p m), by simp [FLModule.rankOneMod]⟩
    have hL : (FLModule.rankOneMod (p := p) m 0 hr).divFrob 0
        ⟨(1 : ZpMod p m), by simp [FLModule.rankOneMod]⟩ = (1 : ZpMod p m) := by
      simp [FLModule.rankOneMod]
    rw [hL] at hc
    exact hc.symm
  have hxy : z.1 = z.2 := (Prod.mk.inj hfix).2
  have hax : a • z.1 = z.1 := by rw [hxy]; exact (Prod.mk.inj hfix).1.trans hxy
  have hsub0 : (Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ 1}) a - 1) * z.1 = 0 := by
    rw [sub_mul, one_mul]
    exact sub_eq_zero.mpr hax
  -- Since `ZpMod p 1 = ℤ_[p] / (p)` is a field (`padicInt_span_p_isMaximal`), `z.1 = 0`.
  let hmax : (Ideal.span {(p : ℤ_[p]) ^ 1}).IsMaximal := by
    simpa [pow_one] using padicInt_span_p_isMaximal (p := p)
  let _hF : Field (ZpMod p 1) := Ideal.Quotient.field (Ideal.span {(p : ℤ_[p]) ^ 1})
  have hane0 : Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ 1}) a - 1 ≠ 0 :=
    sub_ne_zero.mpr ha_ne_one
  have hz1 : z.1 = 0 := (mul_eq_zero.mp hsub0).resolve_left hane0
  have hz2 : z.2 = 0 := hxy.symm.trans hz1
  exact hz_ne0 (Prod.ext hz1 hz2)

end DevissageAuditAndClosure

/-! ### Section 4b: Flat Base Change & Galois Descent of Full Faithfulness -/

section FlatBaseChangeAndGaloisDescent

variable {R R' : Type*} [CommRing R] [CommRing R'] [Algebra R R'] [Module.Flat R R']
variable {σ : R →+* R} {σ' : R' →+* R'} {q : ℕ}

private structure SigmaTwist {R : Type*} [CommRing R] (σ : R →+* R) (W : Type*) [AddCommGroup W] [Module R W] where
  val : W

private instance {R : Type*} [CommRing R] (σ : R →+* R) (W : Type*) [AddCommGroup W] [Module R W] :
    AddCommGroup (SigmaTwist σ W) where
  add a b := ⟨a.val + b.val⟩
  zero := ⟨0⟩
  neg a := ⟨-a.val⟩
  nsmul n a := ⟨n • a.val⟩
  zsmul z a := ⟨z • a.val⟩
  add_assoc a b c := congrArg SigmaTwist.mk (add_assoc a.val b.val c.val)
  zero_add a := congrArg SigmaTwist.mk (zero_add a.val)
  add_zero a := congrArg SigmaTwist.mk (add_zero a.val)
  neg_add_cancel a := congrArg SigmaTwist.mk (neg_add_cancel a.val)
  add_comm a b := congrArg SigmaTwist.mk (add_comm a.val b.val)
  nsmul_zero a := congrArg SigmaTwist.mk (zero_nsmul a.val)
  nsmul_succ n a := congrArg SigmaTwist.mk (succ_nsmul a.val n)
  zsmul_zero' a := congrArg SigmaTwist.mk (zero_zsmul a.val)
  zsmul_succ' n a := congrArg SigmaTwist.mk (by change ((n + 1 : ℕ) : ℤ) • a.val = _ ; rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul]; rfl)
  zsmul_neg' n a := congrArg SigmaTwist.mk (by change (Int.negSucc n) • a.val = -(((n + 1 : ℕ) : ℤ) • a.val); rw [negSucc_zsmul, natCast_zsmul])

private instance {R : Type*} [CommRing R] (σ : R →+* R) (W : Type*) [AddCommGroup W] [Module R W] :
    Module R (SigmaTwist σ W) where
  smul c a := ⟨σ c • a.val⟩
  one_smul a := congrArg SigmaTwist.mk (by rw [map_one, one_smul])
  mul_smul c₁ c₂ a := congrArg SigmaTwist.mk (by rw [map_mul, mul_smul]; rfl)
  smul_zero c := congrArg SigmaTwist.mk (smul_zero (σ c))
  smul_add c a b := congrArg SigmaTwist.mk (smul_add (σ c) a.val b.val)
  add_smul c₁ c₂ a := congrArg SigmaTwist.mk (by rw [map_add, add_smul]; rfl)
  zero_smul a := congrArg SigmaTwist.mk (by rw [map_zero, zero_smul])

private def baseChangeDivFrobRaw (hσ : ∀ r : R, algebraMap R R' (σ r) = σ' (algebraMap R R' r))
    (M : FLModule R σ q) (i : ℕ) :
    (R' ⊗[R] M.fil i) →ₛₗ[σ'] (R' ⊗[R] M.Carrier) :=
  let bil : R' →ₗ[R] M.fil i →ₗ[R] SigmaTwist σ (R' ⊗[R] M.Carrier) :=
    { toFun := fun r' =>
        { toFun := fun y => ⟨σ' r' ⊗ₜ[R] M.divFrob i y⟩
          map_add' := fun y₁ y₂ => congrArg SigmaTwist.mk (by rw [map_add, TensorProduct.tmul_add])
          map_smul' := fun c y => congrArg SigmaTwist.mk (by
            change σ' r' ⊗ₜ[R] M.divFrob i (c • y) = σ c • (σ' r' ⊗ₜ[R] M.divFrob i y)
            rw [map_smulₛₗ, TensorProduct.tmul_smul]) }
      map_add' := fun r₁' r₂' => LinearMap.ext fun y => congrArg SigmaTwist.mk (by
        change σ' (r₁' + r₂') ⊗ₜ[R] M.divFrob i y =
          σ' r₁' ⊗ₜ[R] M.divFrob i y + σ' r₂' ⊗ₜ[R] M.divFrob i y
        rw [map_add, TensorProduct.add_tmul])
      map_smul' := fun c r' => LinearMap.ext fun y => congrArg SigmaTwist.mk (by
        change σ' (c • r') ⊗ₜ[R] M.divFrob i y = σ c • (σ' r' ⊗ₜ[R] M.divFrob i y)
        rw [Algebra.smul_def, map_mul, ← hσ c, ← Algebra.smul_def, TensorProduct.smul_tmul']) }
  let raw : R' ⊗[R] M.fil i →ₗ[R] SigmaTwist σ (R' ⊗[R] M.Carrier) := TensorProduct.lift bil
  { toFun := fun z => (raw z).val
    map_add' := fun z₁ z₂ => by
      have h := map_add raw z₁ z₂
      exact congrArg SigmaTwist.val h
    map_smul' := fun a z => by
      induction z using TensorProduct.inductionOn with
      | tmul r' y =>
        change (raw ((a * r') ⊗ₜ[R] y)).val = σ' a • (raw (r' ⊗ₜ[R] y)).val
        change σ' (a * r') ⊗ₜ[R] M.divFrob i y = σ' a • (σ' r' ⊗ₜ[R] M.divFrob i y)
        rw [map_mul, TensorProduct.smul_tmul', smul_eq_mul]
      | add z₁ z₂ hz₁ hz₂ =>
        rw [smul_add]
        have h1 : (raw (a • z₁ + a • z₂)).val = (raw (a • z₁)).val + (raw (a • z₂)).val :=
          congrArg SigmaTwist.val (map_add raw _ _)
        have h2 : (raw (z₁ + z₂)).val = (raw z₁).val + (raw z₂).val :=
          congrArg SigmaTwist.val (map_add raw _ _)
        rw [h1, h2, hz₁, hz₂, smul_add] }

omit [Module.Flat R R'] in
private lemma baseChangeDivFrobRaw_tmul (hσ : ∀ r : R, algebraMap R R' (σ r) = σ' (algebraMap R R' r))
    (M : FLModule R σ q) (i : ℕ) (r' : R') (y : M.fil i) :
    baseChangeDivFrobRaw (R := R) (R' := R') (σ' := σ') hσ M i (r' ⊗ₜ[R] y) =
      σ' r' ⊗ₜ[R] M.divFrob i y := rfl

/-- **Flat Base Change `R' ⊗_R M` of a Fontaine–Laffaille Module:**
For any flat `R`-algebra `R'` equipped with a Frobenius lift `σ' : R' →+* R'` extending `σ`,
constructs `M.baseChange R' σ' hσ : FLModule R' σ' q` with carrier `R' ⊗[R] M.Carrier`,
filtration `Fil^i(R' ⊗_R M) = im(R' ⊗_R Fil^i M → R' ⊗_R M)`, and `Φ^i(r' ⊗ y) = σ'(r') ⊗ Φ^i(y)`. -/
@[reducible]
def FLModule.baseChange (R' : Type*) [CommRing R'] [Algebra R R'] [Module.Flat R R']
    (σ' : R' →+* R') (hσ : ∀ r : R, algebraMap R R' (σ r) = σ' (algebraMap R R' r))
    (M : FLModule R σ q) : FLModule R' σ' q :=
  let filMap (i : ℕ) : (R' ⊗[R] M.fil i) →ₗ[R'] (R' ⊗[R] M.Carrier) :=
    LinearMap.baseChange R' (M.fil i).subtype
  have hfil_inj : ∀ i : ℕ, Function.Injective (filMap i) := fun i =>
    Module.Flat.lTensor_preserves_injective_linearMap (M.fil i).subtype Subtype.val_injective
  let filEquiv (i : ℕ) : (R' ⊗[R] M.fil i) ≃ₗ[R'] LinearMap.range (filMap i) :=
    LinearEquiv.ofInjective (filMap i) (hfil_inj i)
  { Carrier := R' ⊗[R] M.Carrier
    fil := fun i => LinearMap.range (filMap i)
    fil_zero := by
      rw [eq_top_iff]
      have hall : ∀ z : R' ⊗[R] M.Carrier, z ∈ LinearMap.range (filMap 0) := fun z => by
        induction z using TensorProduct.inductionOn with
        | tmul r' x =>
          have hx : x ∈ M.fil 0 := by rw [M.fil_zero]; trivial
          exact ⟨r' ⊗ₜ[R] ⟨x, hx⟩, rfl⟩
        | add z₁ z₂ hz₁ hz₂ => exact Submodule.add_mem _ hz₁ hz₂
      exact fun z _ => hall z
    fil_top := by
      rw [eq_bot_iff]
      rintro _ ⟨z, rfl⟩
      induction z using TensorProduct.inductionOn with
      | tmul r' y =>
        have hy0 : y.1 = 0 := by
          rcases y with ⟨v, hv⟩
          rw [M.fil_top] at hv
          exact (Submodule.mem_bot R).mp hv
        change r' ⊗ₜ[R] y.1 = 0
        rw [hy0, TensorProduct.tmul_zero]
      | add z₁ z₂ hz₁ hz₂ =>
        rw [map_add]
        exact Submodule.add_mem _ hz₁ hz₂
    fil_antitone := fun i j hij => by
      rintro _ ⟨z, rfl⟩
      induction z using TensorProduct.inductionOn with
      | tmul r' y =>
        exact ⟨r' ⊗ₜ[R] ⟨y.1, M.fil_antitone hij y.2⟩, rfl⟩
      | add z₁ z₂ hz₁ hz₂ =>
        rw [map_add]
        exact Submodule.add_mem _ hz₁ hz₂
    divFrob := fun i =>
      (baseChangeDivFrobRaw hσ M i).comp (filEquiv i).symm.toLinearMap
    divFrob_succ := fun i z => by
      obtain ⟨w, hw⟩ := (filEquiv (i + 1)).surjective z
      rw [← hw]
      have hsymm1 : (filEquiv (i + 1)).symm (filEquiv (i + 1) w) = w :=
        (filEquiv (i + 1)).symm_apply_apply w
      let incl : M.fil (i + 1) →ₗ[R] M.fil i := Submodule.inclusion (M.fil_antitone (Nat.le_succ i))
      have hfil_comm : ∀ u : R' ⊗[R] M.fil (i + 1),
          filMap (i + 1) u = filMap i (LinearMap.baseChange R' incl u) := fun u => by
        induction u using TensorProduct.inductionOn with
        | tmul r' y => rfl
        | add u₁ u₂ hu₁ hu₂ =>
          rw [map_add, map_add, map_add, hu₁, hu₂]
      have hsymm0 : (filEquiv i).symm ⟨(filEquiv (i + 1) w).1,
          (by rcases z with ⟨_, hz⟩; exact (show LinearMap.range (filMap (i + 1)) ≤ LinearMap.range (filMap i) from by
            rintro _ ⟨u, rfl⟩; exact ⟨LinearMap.baseChange R' incl u, (hfil_comm u).symm⟩) (hw ▸ hz))⟩ =
          LinearMap.baseChange R' incl w := by
        apply (filEquiv i).injective
        rw [(filEquiv i).apply_symm_apply]
        exact Subtype.ext (hfil_comm w)
      have hdiv_comm : ∀ u : R' ⊗[R] M.fil (i + 1),
          baseChangeDivFrobRaw hσ M i (LinearMap.baseChange R' incl u) =
            q • baseChangeDivFrobRaw hσ M (i + 1) u := fun u => by
        induction u using TensorProduct.inductionOn with
        | tmul r' y =>
          change baseChangeDivFrobRaw hσ M i (r' ⊗ₜ[R] ⟨y.1, M.fil_antitone (Nat.le_succ i) y.2⟩) =
            q • baseChangeDivFrobRaw hσ M (i + 1) (r' ⊗ₜ[R] y)
          rw [baseChangeDivFrobRaw_tmul, baseChangeDivFrobRaw_tmul, M.divFrob_succ i y,
            TensorProduct.tmul_smul]
        | add u₁ u₂ hu₁ hu₂ =>
          rw [map_add, map_add, map_add, smul_add, hu₁, hu₂]
      change baseChangeDivFrobRaw hσ M i ((filEquiv i).symm _) =
        q • baseChangeDivFrobRaw hσ M (i + 1) ((filEquiv (i + 1)).symm (filEquiv (i + 1) w))
      rw [hsymm0, hsymm1, hdiv_comm w]
    span_range_divFrob := by
      let Sp : Submodule R' (R' ⊗[R] M.Carrier) :=
        Submodule.span R' (⋃ i : Fin (q - 1),
          Set.range ((baseChangeDivFrobRaw hσ M i.1).comp (filEquiv i.1).symm.toLinearMap))
      change Sp = ⊤
      have hpure : ∀ x : M.Carrier, (1 : R') ⊗ₜ[R] x ∈ Sp := by
        have hmem : ∀ x ∈ Submodule.span R (⋃ i : Fin (q - 1), Set.range (M.divFrob i.1)),
            (1 : R') ⊗ₜ[R] x ∈ Sp := by
          intro x hx
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
          · rintro _ ⟨_, ⟨i, rfl⟩, ⟨y, rfl⟩⟩
            have heq : (1 : R') ⊗ₜ[R] M.divFrob i.1 y =
                ((baseChangeDivFrobRaw hσ M i.1).comp (filEquiv i.1).symm.toLinearMap)
                  (filEquiv i.1 ((1 : R') ⊗ₜ[R] y)) := by
              change (1 : R') ⊗ₜ[R] M.divFrob i.1 y =
                baseChangeDivFrobRaw hσ M i.1 ((filEquiv i.1).symm (filEquiv i.1 ((1 : R') ⊗ₜ[R] y)))
              rw [(filEquiv i.1).symm_apply_apply, baseChangeDivFrobRaw_tmul, map_one]
            rw [heq]
            exact Submodule.subset_span (Set.mem_iUnion.mpr ⟨i, ⟨_, rfl⟩⟩)
          · rw [TensorProduct.tmul_zero]; exact Submodule.zero_mem Sp
          · intro a b _ _ ha hb
            rw [TensorProduct.tmul_add]; exact Submodule.add_mem Sp ha hb
          · intro c a _ ha
            have hc : (1 : R') ⊗ₜ[R] (c • a) = algebraMap R R' c • ((1 : R') ⊗ₜ[R] a) := by
              rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one,
                smul_eq_mul, mul_one]
            rw [hc]
            exact Submodule.smul_mem Sp (algebraMap R R' c) ha
        intro x; exact hmem x (by rw [M.span_range_divFrob]; trivial)
      rw [eq_top_iff]
      have hall : ∀ z : R' ⊗[R] M.Carrier, z ∈ Sp := fun z => by
        induction z using TensorProduct.inductionOn with
        | tmul r' x =>
          have h1 : r' ⊗ₜ[R] x = r' • ((1 : R') ⊗ₜ[R] x) := by
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
          rw [h1]
          exact Submodule.smul_mem Sp r' (hpure x)
        | add z₁ z₂ hz₁ hz₂ => exact Submodule.add_mem Sp hz₁ hz₂
      exact fun z _ => hall z }

/-- Base change of an FL morphism `u : FLModule.Hom M N` along `R →+* R'`. -/
def FLModule.Hom.baseChange (R' : Type*) [CommRing R'] [Algebra R R'] [Module.Flat R R']
    (σ' : R' →+* R') (hσ : ∀ r : R, algebraMap R R' (σ r) = σ' (algebraMap R R' r))
    {M N : FLModule R σ q} (u : FLModule.Hom M N) :
    FLModule.Hom (M.baseChange R' σ' hσ) (N.baseChange R' σ' hσ) where
  toLinearMap := LinearMap.baseChange R' u.toLinearMap
  map_fil i := by
    rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
    induction z using TensorProduct.inductionOn with
    | tmul r' y =>
      exact ⟨r' ⊗ₜ[R] ⟨u.toLinearMap y.1, u.map_fil i ⟨y.1, y.2, rfl⟩⟩, rfl⟩
    | add z₁ z₂ hz₁ hz₂ =>
      rw [map_add, map_add]
      exact Submodule.add_mem _ hz₁ hz₂
  comm_divFrob i z := by
    rcases z with ⟨zval, ⟨w, hw⟩⟩
    induction w using TensorProduct.inductionOn generalizing zval with
    | tmul r' y =>
      subst hw
      have hL : (M.baseChange R' σ' hσ).divFrob i
          ⟨LinearMap.baseChange R' (M.fil i).subtype (r' ⊗ₜ[R] y), ⟨r' ⊗ₜ[R] y, rfl⟩⟩ =
          σ' r' ⊗ₜ[R] M.divFrob i y := by
        have hinjM : Function.Injective (LinearMap.baseChange R' (M.fil i).subtype) :=
          Module.Flat.lTensor_preserves_injective_linearMap (M.fil i).subtype Subtype.val_injective
        change baseChangeDivFrobRaw hσ M i
          ((LinearEquiv.ofInjective (LinearMap.baseChange R' (M.fil i).subtype) hinjM).symm
            (LinearEquiv.ofInjective (LinearMap.baseChange R' (M.fil i).subtype) hinjM (r' ⊗ₜ[R] y))) = _
        rw [LinearEquiv.symm_apply_apply, baseChangeDivFrobRaw_tmul]
      have hmemN : LinearMap.baseChange R' u.toLinearMap
          (LinearMap.baseChange R' (M.fil i).subtype (r' ⊗ₜ[R] y)) ∈ (N.baseChange R' σ' hσ).fil i :=
        ⟨r' ⊗ₜ[R] ⟨u.toLinearMap y.1, u.map_fil i ⟨y.1, y.2, rfl⟩⟩, rfl⟩
      have hR : (N.baseChange R' σ' hσ).divFrob i
          ⟨LinearMap.baseChange R' u.toLinearMap (LinearMap.baseChange R' (M.fil i).subtype (r' ⊗ₜ[R] y)), hmemN⟩ =
          σ' r' ⊗ₜ[R] N.divFrob i ⟨u.toLinearMap y.1, u.map_fil i ⟨y.1, y.2, rfl⟩⟩ := by
        have hinjN : Function.Injective (LinearMap.baseChange R' (N.fil i).subtype) :=
          Module.Flat.lTensor_preserves_injective_linearMap (N.fil i).subtype Subtype.val_injective
        have hsub : (⟨LinearMap.baseChange R' u.toLinearMap
              (LinearMap.baseChange R' (M.fil i).subtype (r' ⊗ₜ[R] y)), hmemN⟩ :
              (N.baseChange R' σ' hσ).fil i) =
            LinearEquiv.ofInjective (LinearMap.baseChange R' (N.fil i).subtype) hinjN
              (r' ⊗ₜ[R] ⟨u.toLinearMap y.1, u.map_fil i ⟨y.1, y.2, rfl⟩⟩) :=
          Subtype.ext rfl
        change baseChangeDivFrobRaw hσ N i
          ((LinearEquiv.ofInjective (LinearMap.baseChange R' (N.fil i).subtype) hinjN).symm _) = _
        rw [hsub, LinearEquiv.symm_apply_apply, baseChangeDivFrobRaw_tmul]
      rw [hL, hR]
      change σ' r' ⊗ₜ[R] u.toLinearMap (M.divFrob i y) =
        σ' r' ⊗ₜ[R] N.divFrob i ⟨u.toLinearMap y.1, u.map_fil i ⟨y.1, y.2, rfl⟩⟩
      rw [u.comm_divFrob i y]
    | add w₁ w₂ hw₁ hw₂ =>
      subst hw
      have hmap_fil : ∀ w : R' ⊗[R] M.fil i,
          LinearMap.baseChange R' u.toLinearMap (LinearMap.baseChange R' (M.fil i).subtype w) ∈
            (N.baseChange R' σ' hσ).fil i := fun w => by
        induction w using TensorProduct.inductionOn with
        | tmul r' y => exact ⟨r' ⊗ₜ[R] ⟨u.toLinearMap y.1, u.map_fil i ⟨y.1, y.2, rfl⟩⟩, rfl⟩
        | add u₁ u₂ hu₁ hu₂ => rw [map_add, map_add]; exact Submodule.add_mem _ hu₁ hu₂
      have hsplit : (⟨LinearMap.baseChange R' (M.fil i).subtype (w₁ + w₂), ⟨w₁ + w₂, rfl⟩⟩ :
            (M.baseChange R' σ' hσ).fil i) =
          ⟨LinearMap.baseChange R' (M.fil i).subtype w₁, ⟨w₁, rfl⟩⟩ +
          ⟨LinearMap.baseChange R' (M.fil i).subtype w₂, ⟨w₂, rfl⟩⟩ :=
        Subtype.ext (map_add _ w₁ w₂)
      have h1 := hw₁ _ rfl
      have h2 := hw₂ _ rfl
      rw [hsplit, map_add, map_add]
      have hmem12 : LinearMap.baseChange R' u.toLinearMap
          (LinearMap.baseChange R' (M.fil i).subtype w₁ + LinearMap.baseChange R' (M.fil i).subtype w₂) ∈
          (N.baseChange R' σ' hσ).fil i := by
        rw [map_add]; exact Submodule.add_mem _ (hmap_fil w₁) (hmap_fil w₂)
      have hsplitN : (⟨LinearMap.baseChange R' u.toLinearMap
            (LinearMap.baseChange R' (M.fil i).subtype w₁ + LinearMap.baseChange R' (M.fil i).subtype w₂),
            hmem12⟩ : (N.baseChange R' σ' hσ).fil i) =
          ⟨LinearMap.baseChange R' u.toLinearMap (LinearMap.baseChange R' (M.fil i).subtype w₁), hmap_fil w₁⟩ +
          ⟨LinearMap.baseChange R' u.toLinearMap (LinearMap.baseChange R' (M.fil i).subtype w₂), hmap_fil w₂⟩ :=
        Subtype.ext (map_add _ _ _)
      change LinearMap.baseChange R' u.toLinearMap ((M.baseChange R' σ' hσ).divFrob i _) +
          LinearMap.baseChange R' u.toLinearMap ((M.baseChange R' σ' hσ).divFrob i _) =
        (N.baseChange R' σ' hσ).divFrob i ⟨LinearMap.baseChange R' u.toLinearMap
          (LinearMap.baseChange R' (M.fil i).subtype w₁ + LinearMap.baseChange R' (M.fil i).subtype w₂), hmem12⟩
      rw [hsplitN, map_add, h1, h2]

/-- **Galois Descent of `FLModule.Hom` along a Flat Extension `R ↪ R'`:**
Suppose a group `H` acts on `R'` by `R`-algebra automorphisms commuting with `σ'` such that:
1. `R'` admits an `R`-linear retraction `ρ : R' →ₗ[R] R` with `ρ 1 = 1` (e.g. any finite
   unramified extension `W_n(k) ↪ W_n(k')` where `1` extends to a `W_n(k)`-basis).
2. The `H`-invariants of `R' ⊗_R N` equal `1 ⊗ N` (`∀ z, (∀ h, (act h ⊗ id) z = z) → ∃ y, 1 ⊗ y = z`).
Then every `H`-equivariant morphism `u' : FLModule.Hom (M.baseChange R' σ' hσ) (N.baseChange R' σ' hσ)`
descends uniquely to a morphism `u : FLModule.Hom M N` with `u.baseChange R' σ' hσ = u'`. -/
theorem FLModule.Hom.galoisDescent
    (R' : Type*) [CommRing R'] [Algebra R R'] [Module.Flat R R']
    (σ' : R' →+* R') (hσ : ∀ r : R, algebraMap R R' (σ r) = σ' (algebraMap R R' r))
    {H : Type*} [Group H] (act : H →* (R' ≃ₐ[R] R'))
    {M N : FLModule R σ q}
    (hret : ∃ ρ : R' →ₗ[R] R, ρ 1 = 1)
    (hfixed : ∀ z : R' ⊗[R] N.Carrier,
      (∀ h : H, LinearMap.rTensor N.Carrier (act h).toLinearMap z = z) →
        ∃ y : N.Carrier, (1 : R') ⊗ₜ[R] y = z)
    (u' : FLModule.Hom (M.baseChange R' σ' hσ) (N.baseChange R' σ' hσ))
    (hH : ∀ (h : H) (z : R' ⊗[R] M.Carrier),
      u'.toLinearMap (LinearMap.rTensor M.Carrier (act h).toLinearMap z) =
        LinearMap.rTensor N.Carrier (act h).toLinearMap (u'.toLinearMap z)) :
    ∃! u : FLModule.Hom M N, u.baseChange R' σ' hσ = u' := by
  rcases hret with ⟨ρ, hρ1⟩
  -- Retraction `ρ_N : R' ⊗_R N →ₗ[R] N` with `ρ_N (1 ⊗ y) = y`.
  let ρN : R' ⊗[R] N.Carrier →ₗ[R] N.Carrier :=
    TensorProduct.lift
      { toFun := fun r' =>
          { toFun := fun y => ρ r' • y
            map_add' := fun y₁ y₂ => smul_add (ρ r') y₁ y₂
            map_smul' := fun c y => smul_comm (ρ r') c y }
        map_add' := fun r₁' r₂' => LinearMap.ext fun y => by
          change ρ (r₁' + r₂') • y = ρ r₁' • y + ρ r₂' • y
          rw [map_add, add_smul]
        map_smul' := fun c r' => LinearMap.ext fun y => by
          change ρ (c • r') • y = c • (ρ r' • y)
          rw [map_smul, smul_eq_mul, mul_smul] }
  have hρN_one : ∀ y : N.Carrier, ρN ((1 : R') ⊗ₜ[R] y) = y := fun y => by
    change ρ 1 • y = y; rw [hρ1, one_smul]
  have hone_inj : Function.Injective (fun y : N.Carrier => (1 : R') ⊗ₜ[R] y) := fun y₁ y₂ h => by
    have := congrArg ρN h
    rwa [hρN_one, hρN_one] at this
  -- For every `x : M.Carrier`, `u'(1 ⊗ x)` is `H`-invariant, hence equals `1 ⊗ u(x)`.
  have hex : ∀ x : M.Carrier, ∃ y : N.Carrier, (1 : R') ⊗ₜ[R] y = u'.toLinearMap ((1 : R') ⊗ₜ[R] x) := by
    intro x
    apply hfixed
    intro h
    rw [← hH h ((1 : R') ⊗ₜ[R] x)]
    have hact1 : LinearMap.rTensor M.Carrier (act h).toLinearMap ((1 : R') ⊗ₜ[R] x) = (1 : R') ⊗ₜ[R] x := by
      change (act h 1) ⊗ₜ[R] x = (1 : R') ⊗ₜ[R] x
      rw [map_one]
    rw [hact1]
  let uLin : M.Carrier →ₗ[R] N.Carrier :=
    { toFun := fun x => (hex x).choose
      map_add' := fun x₁ x₂ => by
        apply hone_inj
        set y₁₂ := (hex (x₁ + x₂)).choose
        set y₁ := (hex x₁).choose
        set y₂ := (hex x₂).choose
        have h₁₂ : (1 : R') ⊗ₜ[R] y₁₂ = u'.toLinearMap ((1 : R') ⊗ₜ[R] (x₁ + x₂)) :=
          (hex (x₁ + x₂)).choose_spec
        have h₁ : (1 : R') ⊗ₜ[R] y₁ = u'.toLinearMap ((1 : R') ⊗ₜ[R] x₁) := (hex x₁).choose_spec
        have h₂ : (1 : R') ⊗ₜ[R] y₂ = u'.toLinearMap ((1 : R') ⊗ₜ[R] x₂) := (hex x₂).choose_spec
        change (1 : R') ⊗ₜ[R] y₁₂ = (1 : R') ⊗ₜ[R] (y₁ + y₂)
        rw [TensorProduct.tmul_add, h₁₂, h₁, h₂, TensorProduct.tmul_add, map_add]
      map_smul' := fun c x => by
        apply hone_inj
        simp only [RingHom.id_apply]
        set ycx := (hex (c • x)).choose
        set yx := (hex x).choose
        have hcx : (1 : R') ⊗ₜ[R] ycx = u'.toLinearMap ((1 : R') ⊗ₜ[R] (c • x)) :=
          (hex (c • x)).choose_spec
        have hx : (1 : R') ⊗ₜ[R] yx = u'.toLinearMap ((1 : R') ⊗ₜ[R] x) := (hex x).choose_spec
        change (1 : R') ⊗ₜ[R] ycx = (1 : R') ⊗ₜ[R] (c • yx)
        have h1 : (1 : R') ⊗ₜ[R] (c • x) = algebraMap R R' c • ((1 : R') ⊗ₜ[R] x) := by
          rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one,
            smul_eq_mul, mul_one]
        have h2 : (1 : R') ⊗ₜ[R] (c • yx) = algebraMap R R' c • ((1 : R') ⊗ₜ[R] yx) := by
          rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one,
            smul_eq_mul, mul_one]
        rw [hcx, h1, map_smul, h2, hx] }
  have hu_tmul : ∀ x : M.Carrier, (1 : R') ⊗ₜ[R] uLin x = u'.toLinearMap ((1 : R') ⊗ₜ[R] x) :=
    fun x => (hex x).choose_spec
  -- Check `map_fil`: if `x ∈ M.fil i`, then `1 ⊗ u(x) ∈ (N.baseChange).fil i`, so applying `ρN` gives `u(x) ∈ N.fil i`.
  have hρN_fil : ∀ (i : ℕ) (z : R' ⊗[R] N.Carrier),
      z ∈ (N.baseChange R' σ' hσ).fil i → ρN z ∈ N.fil i := by
    intro i z hz
    rcases hz with ⟨w, rfl⟩
    induction w using TensorProduct.inductionOn with
    | tmul r' y =>
      change ρ r' • y.1 ∈ N.fil i
      exact Submodule.smul_mem _ (ρ r') y.2
    | add w₁ w₂ hw₁ hw₂ =>
      rw [map_add, map_add]
      exact Submodule.add_mem _ hw₁ hw₂
  let u : FLModule.Hom M N :=
    { toLinearMap := uLin
      map_fil := fun i => by
        rintro _ ⟨x, hx, rfl⟩
        have hmem : (1 : R') ⊗ₜ[R] uLin x ∈ (N.baseChange R' σ' hσ).fil i := by
          rw [hu_tmul x]
          exact u'.map_fil i ⟨(1 : R') ⊗ₜ[R] x, ⟨(1 : R') ⊗ₜ[R] ⟨x, hx⟩, rfl⟩, rfl⟩
        simpa only [hρN_one] using hρN_fil i _ hmem
      comm_divFrob := fun i x => by
        apply hone_inj
        change (1 : R') ⊗ₜ[R] uLin (M.divFrob i x) =
          (1 : R') ⊗ₜ[R] N.divFrob i ⟨uLin x.1, _⟩
        rw [hu_tmul (M.divFrob i x)]
        have hM_div : (1 : R') ⊗ₜ[R] M.divFrob i x =
            (M.baseChange R' σ' hσ).divFrob i
              ⟨(1 : R') ⊗ₜ[R] x.1, ⟨(1 : R') ⊗ₜ[R] x, rfl⟩⟩ := by
          have hinjM : Function.Injective (LinearMap.baseChange R' (M.fil i).subtype) :=
            Module.Flat.lTensor_preserves_injective_linearMap (M.fil i).subtype Subtype.val_injective
          change (1 : R') ⊗ₜ[R] M.divFrob i x =
            baseChangeDivFrobRaw hσ M i
              ((LinearEquiv.ofInjective (LinearMap.baseChange R' (M.fil i).subtype) hinjM).symm
                (LinearEquiv.ofInjective (LinearMap.baseChange R' (M.fil i).subtype) hinjM ((1 : R') ⊗ₜ[R] x)))
          rw [LinearEquiv.symm_apply_apply, baseChangeDivFrobRaw_tmul, map_one]
        rw [hM_div, u'.comm_divFrob i ⟨(1 : R') ⊗ₜ[R] x.1, ⟨(1 : R') ⊗ₜ[R] x, rfl⟩⟩]
        have hmem_u' : u'.toLinearMap ((1 : R') ⊗ₜ[R] x.1) ∈ (N.baseChange R' σ' hσ).fil i :=
          u'.map_fil i ⟨(1 : R') ⊗ₜ[R] x.1, ⟨(1 : R') ⊗ₜ[R] x, rfl⟩, rfl⟩
        have hu_fil : uLin x.1 ∈ N.fil i := by
          have hmem : (1 : R') ⊗ₜ[R] uLin x.1 ∈ (N.baseChange R' σ' hσ).fil i := by
            rw [hu_tmul x.1]; exact hmem_u'
          simpa only [hρN_one] using hρN_fil i _ hmem
        have hinjN : Function.Injective (LinearMap.baseChange R' (N.fil i).subtype) :=
          Module.Flat.lTensor_preserves_injective_linearMap (N.fil i).subtype Subtype.val_injective
        have hsub : (⟨u'.toLinearMap ((1 : R') ⊗ₜ[R] x.1), hmem_u'⟩ : (N.baseChange R' σ' hσ).fil i) =
            LinearEquiv.ofInjective (LinearMap.baseChange R' (N.fil i).subtype) hinjN
              ((1 : R') ⊗ₜ[R] ⟨uLin x.1, hu_fil⟩) :=
          Subtype.ext (hu_tmul x.1).symm
        change baseChangeDivFrobRaw hσ N i
          ((LinearEquiv.ofInjective (LinearMap.baseChange R' (N.fil i).subtype) hinjN).symm
            ⟨u'.toLinearMap ((1 : R') ⊗ₜ[R] x.1), hmem_u'⟩) = _
        rw [hsub, LinearEquiv.symm_apply_apply, baseChangeDivFrobRaw_tmul, map_one] }
  have hu_bc : u.baseChange R' σ' hσ = u' := by
    apply FLModule.Hom.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul r' x =>
      change r' ⊗ₜ[R] uLin x = u'.toLinearMap (r' ⊗ₜ[R] x)
      have h1 : r' ⊗ₜ[R] x = r' • ((1 : R') ⊗ₜ[R] x) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      have h2 : r' ⊗ₜ[R] uLin x = r' • ((1 : R') ⊗ₜ[R] uLin x) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [h1, h2, map_smul, hu_tmul x]
    | add z₁ z₂ hz₁ hz₂ =>
      rw [map_add, map_add, hz₁, hz₂]
  refine ⟨u, hu_bc, fun u₂ hu₂ => ?_⟩
  apply FLModule.Hom.ext
  intro x
  apply hone_inj
  have h1 := congrArg (fun w : FLModule.Hom (M.baseChange R' σ' hσ) (N.baseChange R' σ' hσ) =>
    w.toLinearMap ((1 : R') ⊗ₜ[R] x)) (hu₂.trans hu_bc.symm)
  exact h1

/-- **Galois Descent of Full Faithfulness from a Splitting Unramified Extension `R ↪ R'`:**
Suppose a Galois group `H` acts on `(R', σ')` over `(R, σ)` satisfying the descent hypotheses
of `FLModule.Hom.galoisDescent`, and we have a contravariant realization functor `F` over `R`
and `F'` over `R'` (e.g. `T_cris^*(-, A_cris / p^n)`) intertwined by base change `bc` and `H`.
If `F'` is full and faithful on `(M.baseChange, N.baseChange)` (for instance because
`M.baseChange` and `N.baseChange` split into rank-1 dévissage pieces over `W_n(k')`),
then `F` is full and faithful on `(M, N)` over `R`. -/
theorem TcrisHom.full_faithful_of_galoisDescent
    (R' : Type*) [CommRing R'] [Algebra R R'] [Module.Flat R R']
    (σ' : R' →+* R') (hσ : ∀ r : R, algebraMap R R' (σ r) = σ' (algebraMap R R' r))
    {H : Type*} [Group H] (act : H →* (R' ≃ₐ[R] R'))
    {M N : FLModule R σ q}
    (hret : ∃ ρ : R' →ₗ[R] R, ρ 1 = 1)
    (hfixed : ∀ z : R' ⊗[R] N.Carrier,
      (∀ h : H, LinearMap.rTensor N.Carrier (act h).toLinearMap z = z) →
        ∃ y : N.Carrier, (1 : R') ⊗ₜ[R] y = z)
    {HomGal HomGal' : Type*}
    (mapR : FLModule.Hom M N → HomGal)
    (mapR' : FLModule.Hom (M.baseChange R' σ' hσ) (N.baseChange R' σ' hσ) → HomGal')
    (bcHom : HomGal → HomGal')
    (hbc_comm : ∀ u : FLModule.Hom M N, mapR' (u.baseChange R' σ' hσ) = bcHom (mapR u))
    (hbc_inj : Function.Injective bcHom)
    (hconj : ∀ (h : H) (u' : FLModule.Hom (M.baseChange R' σ' hσ) (N.baseChange R' σ' hσ)),
      ∃ u'h : FLModule.Hom (M.baseChange R' σ' hσ) (N.baseChange R' σ' hσ),
        (∀ z, u'h.toLinearMap (LinearMap.rTensor M.Carrier (act h).toLinearMap z) =
          LinearMap.rTensor N.Carrier (act h).toLinearMap (u'.toLinearMap z)) ∧
        (∀ α : HomGal, mapR' u' = bcHom α → mapR' u'h = bcHom α))
    (hFF' : Function.Bijective mapR') :
    Function.Bijective mapR := by
  refine ⟨fun u₁ u₂ hu => ?_, fun α => ?_⟩
  · -- Faithfulness over `R` from faithfulness over `R'` + injectivity of `baseChange`.
    have hbc : u₁.baseChange R' σ' hσ = u₂.baseChange R' σ' hσ :=
      hFF'.1 (by rw [hbc_comm, hbc_comm, hu])
    obtain ⟨u, _, huniq⟩ := FLModule.Hom.galoisDescent R' σ' hσ act hret hfixed
      (u₁.baseChange R' σ' hσ) (fun h z => by
        induction z using TensorProduct.inductionOn with
        | tmul r' x => rfl
        | add z₁ z₂ hz₁ hz₂ => rw [map_add, map_add, map_add, map_add, hz₁, hz₂])
    exact (huniq u₁ rfl).trans (huniq u₂ hbc.symm).symm
  · -- Fullness over `R`: lift `bcHom α` to `u'`, deduce `H`-equivariance by faithfulness of `mapR'`,
    -- and descend `u'` via `FLModule.Hom.galoisDescent`.
    obtain ⟨u', hu'⟩ := hFF'.2 (bcHom α)
    have hu'_H : ∀ (h : H) (z : R' ⊗[R] M.Carrier),
        u'.toLinearMap (LinearMap.rTensor M.Carrier (act h).toLinearMap z) =
          LinearMap.rTensor N.Carrier (act h).toLinearMap (u'.toLinearMap z) := by
      intro h z
      obtain ⟨u'h, hu'h_act, hu'h_map⟩ := hconj h u'
      have heq : u'h = u' := hFF'.1 ((hu'h_map α hu').trans hu'.symm)
      exact (congrArg (fun w : FLModule.Hom (M.baseChange R' σ' hσ) (N.baseChange R' σ' hσ) =>
        w.toLinearMap (LinearMap.rTensor M.Carrier (act h).toLinearMap z)) heq.symm).trans (hu'h_act z)
    obtain ⟨u, hu_bc, _⟩ := FLModule.Hom.galoisDescent R' σ' hσ act hret hfixed u' hu'_H
    refine ⟨u, hbc_inj ?_⟩
    rw [← hbc_comm, hu_bc, hu']

end FlatBaseChangeAndGaloisDescent

/-! ============================================================================================
## Section 5: Examples
============================================================================================ -/

section RegressionTheorems

variable {p : ℕ} [hp : ThePrime p]

/-- Over a finite field `k` of characteristic `p` with `p < Fintype.card k` (in particular
`k = GaloisField p 2`, where `Fintype.card k = p^2 > p`), `frobenius k p` is surjective
and nontrivial (`∃ x : k, x ^ p ≠ x`). -/
lemma exists_frobenius_ne_self_of_card_gt {k : Type*} [Field k] [Fintype k] [CharP k p]
    (hcard : p < Fintype.card k) :
    ∃ x : k, x ^ p ≠ x := by
  classical
  by_contra hall
  push Not at hall
  let P : Polynomial k := Polynomial.X ^ p - Polynomial.X
  have hP_ne : P ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun f : Polynomial k => f.coeff p) h0
    simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow, ite_true, Polynomial.coeff_X,
      Polynomial.coeff_zero] at hcoeff
    have hp1 : p ≠ 1 := hp.out.ne_one
    simp only [hp1.symm, ↓reduceIte, sub_zero, one_ne_zero] at hcoeff
  have hdeg : P.natDegree ≤ p := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · exact Polynomial.natDegree_X_pow_le p
    · exact le_trans Polynomial.natDegree_X_le hp.out.one_lt.le
  have hsub : (Finset.univ : Finset k) ⊆ P.roots.toFinset := by
    intro x _
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
    simp [P, hall x]
  have hle : Fintype.card k ≤ p :=
    calc Fintype.card k = (Finset.univ : Finset k).card := rfl
      _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ ≤ p := hdeg
  omega

/-- **Example 1 (Nontrivial Unramified `WittMod p k n` with `f ≥ 2`):**
For any prime `p`, `k = GaloisField p 2` (degree `f = 2`), `n ≥ 1`, `r < p - 1`, and any
embedding `ι : k →+* OFlat` fixed by `ψ : Γ →* Gp p`:
1. `WittMod.frob p k n` is surjective and nontrivial (`≠ RingHom.id _`).
2. `M = FLModule.rankOne (WittMod p k n) (WittMod.frob p k n) p r hr` is nontrivial.
3. `TcrisHom M (AcrisModUnramTarget ι n ψ hfix)` is nontrivial (witnessed by
   `TcrisHom.unramRankOneGen ≠ 0`). -/
theorem regression_unramified_wittMod_nontrivial_frob_and_tcris
    {n r : ℕ} (hn : 1 ≤ n) (hr : r < p - 1)
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p)
    (ι : @GaloisField p ⟨hp.out⟩ 2 →+* OFlat (p := p))
    (hfix : ∀ (g : Γ) (x : @GaloisField p ⟨hp.out⟩ 2), ψ g • ι x = ι x) :
    haveI : Fact p.Prime := ⟨hp.out⟩
    let k := GaloisField p 2
    Function.Surjective (WittMod.frob p k n) ∧
    WittMod.frob p k n ≠ RingHom.id (WittMod p k n) ∧
    Nontrivial (TcrisHom (FLModule.rankOne (WittMod p k n) (WittMod.frob p k n) p r hr)
      (AcrisModUnramTarget (p := p) ι n ψ hfix)) := by
  have : Fact p.Prime := ⟨hp.out⟩
  let k := GaloisField p 2
  let _ : Fintype k := Fintype.ofFinite k
  have hcard : Fintype.card k = p ^ 2 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p 2 (by decide)
  have hgt : p < Fintype.card k := by
    rw [hcard, sq]
    exact lt_mul_of_one_lt_right hp.out.pos hp.out.one_lt
  have hperf : Function.Surjective (frobenius k p) :=
    Finite.surjective_of_injective (frobenius_inj k p)
  refine ⟨WittMod.frob_surjective p hperf n, ?_,
    ⟨⟨TcrisHom.unramRankOneGen (p := p) ι n r hr ψ hfix, 0,
      TcrisHom.unramRankOneGen_ne_zero (p := p) ι hn r hr ψ hfix⟩⟩⟩
  intro hid
  obtain ⟨x, hx⟩ := exists_frobenius_ne_self_of_card_gt (p := p) (k := k) hgt
  let w : WittVector p k := WittVector.teichmuller p x
  have hfw : WittMod.frob p k n (WittMod.mk p k n w) = WittMod.mk p k n w :=
    congrArg (fun f : WittMod p k n →+* WittMod p k n => f (WittMod.mk p k n w)) hid
  rw [WittMod.frob_mk] at hfw
  have hmem : WittVector.frobenius w - w ∈ Ideal.span {(p : WittVector p k) ^ n} :=
    Ideal.Quotient.eq.mp hfw
  rcases Ideal.mem_span_singleton.mp hmem with ⟨c, hc⟩
  have hcc := congrArg (WittVector.constantCoeff (p := p) (R := k)) hc
  rw [map_sub, map_mul, map_pow, map_natCast, CharP.cast_eq_zero k p,
    zero_pow (by omega : n ≠ 0), zero_mul] at hcc
  have h0 : (WittVector.constantCoeff (WittVector.frobenius w)) = x ^ p := by
    change (WittVector.frobenius w).coeff 0 = x ^ p
    rw [WittVector.coeff_frobenius_charP, WittVector.teichmuller_coeff_zero]
  have h1 : WittVector.constantCoeff w = x := WittVector.teichmuller_coeff_zero p x
  rw [h0, h1] at hcc
  exact hx (sub_eq_zero.mp hcc)

/-- **Example 2 (Nontrivial `UnramCoeffRing p k n (ZMod (p ^ n))` with `f = 2`):**
For any prime `p`, `k = GaloisField p 2`, and `n ≥ 1`, `UnramCoeffRing.frob` on
`W_n(k) ⊗_{ℤ/p^n} (ℤ/p^n)` is both surjective and nontrivial (`≠ RingHom.id _`). -/
theorem regression_unramCoeffRing_tensor_nontrivial {n : ℕ} (hn : 1 ≤ n) :
    haveI : Fact p.Prime := ⟨hp.out⟩
    let k := GaloisField p 2
    Function.Surjective (UnramCoeffRing.frob p k n (ZMod (p ^ n))) ∧
    UnramCoeffRing.frob p k n (ZMod (p ^ n)) ≠ RingHom.id (UnramCoeffRing p k n (ZMod (p ^ n))) := by
  have : Fact p.Prime := ⟨hp.out⟩
  let _ : Algebra (ZMod (p ^ n)) (WittMod p (GaloisField p 2) n) :=
    WittMod.algebraZMod p (GaloisField p 2) n
  let k := GaloisField p 2
  let _ : Fintype k := Fintype.ofFinite k
  have hcard : Fintype.card k = p ^ 2 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p 2 (by decide)
  have hgt : p < Fintype.card k := by
    rw [hcard, sq]
    exact lt_mul_of_one_lt_right hp.out.pos hp.out.one_lt
  have hperf : Function.Surjective (frobenius k p) :=
    Finite.surjective_of_injective (frobenius_inj k p)
  refine ⟨UnramCoeffRing.frob_surjective p k n (ZMod (p ^ n)) hperf, ?_⟩
  intro hid
  obtain ⟨x, hx⟩ := exists_frobenius_ne_self_of_card_gt (p := p) (k := k) hgt
  let w : WittVector p k := WittVector.teichmuller p x
  have htmul : WittMod.frob p k n (WittMod.mk p k n w) ⊗ₜ[ZMod (p ^ n)] (1 : ZMod (p ^ n)) =
      WittMod.mk p k n w ⊗ₜ[ZMod (p ^ n)] (1 : ZMod (p ^ n)) :=
    congrArg (fun f : UnramCoeffRing p k n (ZMod (p ^ n)) →+* UnramCoeffRing p k n (ZMod (p ^ n)) =>
      f (WittMod.mk p k n w ⊗ₜ[ZMod (p ^ n)] (1 : ZMod (p ^ n)))) hid
  let e : UnramCoeffRing p k n (ZMod (p ^ n)) ≃ₗ[ZMod (p ^ n)] WittMod p k n :=
    TensorProduct.rid (ZMod (p ^ n)) (WittMod p k n)
  have hfw : WittMod.frob p k n (WittMod.mk p k n w) = WittMod.mk p k n w := by
    simpa [e] using congrArg e htmul
  rw [WittMod.frob_mk] at hfw
  rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hfw) with ⟨c, hc⟩
  have hcc := congrArg (WittVector.constantCoeff (p := p) (R := k)) hc
  rw [map_sub, map_mul, map_pow, map_natCast, CharP.cast_eq_zero k p,
    zero_pow (by omega : n ≠ 0), zero_mul] at hcc
  have h0 : WittVector.constantCoeff (WittVector.frobenius w) = x ^ p := by
    change (WittVector.frobenius w).coeff 0 = x ^ p
    rw [WittVector.coeff_frobenius_charP, WittVector.teichmuller_coeff_zero]
  have h1 : WittVector.constantCoeff w = x := WittVector.teichmuller_coeff_zero p x
  rw [h0, h1] at hcc
  exact hx (sub_eq_zero.mp hcc)

/-- **Example 3 (Full Faithfulness over `ZMod (p ^ n)` with Automatic Linearity):**
For any prime `p`, `n ≥ 1`, and `r < p - 1`, `M = FLModule.rankOne (ZMod (p ^ n)) id p r hr`
is a nonzero `ZMod (p ^ n)`-FL-module whose `ℤ_[p]`-restriction is isomorphic to
`FLModule.rankOneMod n r hr`, satisfies `HasTorsionRankOneDevissage n`, and enjoys full
faithfulness of `T_cris^*(-, A_cris / p^n)` with automatic `ZMod (p ^ n)`-linearity. -/
theorem regression_coeffMod_full_faithful_rankOne {n r : ℕ} (hn : 1 ≤ n) (hr : r < p - 1) :
    haveI : Fact p.Prime := ⟨hp.out⟩
    letI : Algebra ℤ_[p] (ZMod (p ^ n)) := (PadicInt.toZModPow n).toAlgebra
    let M : FLModule.{0, 0} (ZMod (p ^ n)) (RingHom.id (ZMod (p ^ n))) p :=
      FLModule.rankOne (ZMod (p ^ n)) (RingHom.id (ZMod (p ^ n))) p r hr
    Nontrivial M.Carrier ∧
    FLModule.HasTorsionRankOneDevissage (p := p) n (M.toZpOfAlg (p := p)) ∧
    ∀ (α : TcrisHom (M.toZpOfAlg (p := p)) (AcrisModPeriodTarget (p := p) n) →ₗ[ℤ_[p]]
        TcrisHom (M.toZpOfAlg (p := p)) (AcrisModPeriodTarget (p := p) n)),
      TcrisHom.IsGaloisEquiv (AcrisModPeriodTarget (p := p) n) α →
      (∀ (a : ZMod (p ^ n)) (t : TcrisHom (M.toZpOfAlg (p := p)) (AcrisModPeriodTarget (p := p) n)),
        α (TcrisHom.map (AcrisModPeriodTarget (p := p) n) (FLModule.Hom.smulAlgZp M a) t) =
          TcrisHom.map (AcrisModPeriodTarget (p := p) n) (FLModule.Hom.smulAlgZp M a) (α t)) →
      ∃! U : FLModule.Hom M M,
        TcrisHom.mapLinearZp (AcrisModPeriodTarget (p := p) n)
          (U.restrictScalars (algebraMap ℤ_[p] (ZMod (p ^ n))) (fun _ => rfl) Function.surjective_id) = α := by
  have : Fact p.Prime := ⟨hp.out⟩
  let _ : Algebra ℤ_[p] (ZMod (p ^ n)) := (PadicInt.toZModPow n).toAlgebra
  let M : FLModule.{0, 0} (ZMod (p ^ n)) (RingHom.id (ZMod (p ^ n))) p :=
    FLModule.rankOne (ZMod (p ^ n)) (RingHom.id (ZMod (p ^ n))) p r hr
  have h1lt : 1 < p ^ n := by
    calc 1 < p := hp.out.one_lt
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ n := Nat.pow_le_pow_right hp.out.pos hn
  have : Fact (1 < p ^ n) := ⟨h1lt⟩
  have hne : Nontrivial M.Carrier := inferInstanceAs (Nontrivial (ZMod (p ^ n)))
  -- Construct `FLModule.Iso (M.toZpOfAlg) (FLModule.rankOneMod n r hr)` via `PadicInt.toZModPow n`.
  have hker : RingHom.ker (PadicInt.toZModPow (p := p) n) = Ideal.span {(p : ℤ_[p]) ^ n} :=
    PadicInt.ker_toZModPow n
  have hsurj : Function.Surjective (PadicInt.toZModPow (p := p) n) := fun c =>
    ⟨(c.val : ℤ_[p]), by rw [map_natCast, ZMod.natCast_zmod_val]⟩
  let qEquiv : ZpMod p n ≃+* ZMod (p ^ n) :=
    (Ideal.quotEquivOfEq hker.symm).trans
      (RingHom.quotientKerEquivOfSurjective hsurj)
  have hqEquiv_mk : ∀ a : ℤ_[p],
      qEquiv (Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ n}) a) = PadicInt.toZModPow n a :=
    fun _ => rfl
  let e : FLModule.Iso (M.toZpOfAlg (p := p)) (FLModule.rankOneMod (p := p) n r hr) :=
    { hom :=
        { toLinearMap :=
            { toFun := fun x : ZMod (p ^ n) => qEquiv.symm x
              map_add' := fun (x y : ZMod (p ^ n)) => map_add qEquiv.symm x y
              map_smul' := fun (c : ℤ_[p]) (x : ZMod (p ^ n)) => by
                change qEquiv.symm (PadicInt.toZModPow n c * x) = c • qEquiv.symm x
                rw [map_mul]
                have hc : qEquiv.symm (PadicInt.toZModPow n c) =
                    Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ n}) c := by
                  rw [← hqEquiv_mk c, RingEquiv.symm_apply_apply]
                rw [hc]; rfl }
          map_fil := fun j => by
            rintro _ ⟨x, hx, rfl⟩
            by_cases hj : j ≤ r
            · simp [FLModule.rankOneMod, hj]
            · let x' : ZMod (p ^ n) := x
              change x' ∈ (if j ≤ r then (⊤ : Submodule (ZMod (p ^ n)) (ZMod (p ^ n))) else ⊥) at hx
              simp only [hj, ↓reduceIte] at hx
              have hx0 : x' = 0 := (Submodule.mem_bot (ZMod (p ^ n))).mp hx
              change qEquiv.symm x' ∈ _
              rw [hx0, map_zero]; exact Submodule.zero_mem _
          comm_divFrob := fun j x => by
            by_cases hj : j ≤ r
            · change qEquiv.symm ((M.divFrob j) ⟨x.1, x.2⟩) =
                (FLModule.rankOneMod (p := p) n r hr).divFrob j ⟨qEquiv.symm x.1, _⟩
              simp only [M, FLModule.rankOne, FLModule.rankOneMod, hj, dite_true,
                LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply]
              exact map_nsmul qEquiv.symm (p ^ (r - j)) x.1
            · change qEquiv.symm ((M.divFrob j) ⟨x.1, x.2⟩) =
                (FLModule.rankOneMod (p := p) n r hr).divFrob j ⟨qEquiv.symm x.1, _⟩
              simp only [M, FLModule.rankOne, FLModule.rankOneMod, hj, dite_false,
                LinearMap.zero_apply]
              exact map_zero qEquiv.symm }
      inv :=
        { toLinearMap :=
            { toFun := fun x : ZpMod p n => qEquiv x
              map_add' := fun (x y : ZpMod p n) => map_add qEquiv x y
              map_smul' := fun (c : ℤ_[p]) (x : ZpMod p n) => by
                change qEquiv (Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ n}) c * x) =
                  PadicInt.toZModPow n c * qEquiv x
                rw [map_mul, hqEquiv_mk] }
          map_fil := fun j => by
            rintro _ ⟨x, hx, rfl⟩
            by_cases hj : j ≤ r
            · change qEquiv x ∈ (if j ≤ r then (⊤ : Submodule (ZMod (p ^ n)) (ZMod (p ^ n))) else ⊥)
              simp only [hj, ↓reduceIte]; trivial
            · simp only [FLModule.rankOneMod, hj, ↓reduceIte] at hx
              have hx0 : x = 0 := (Submodule.mem_bot ℤ_[p]).mp hx
              change qEquiv x ∈ _
              rw [hx0, map_zero]; exact Submodule.zero_mem _
          comm_divFrob := fun j x => by
            by_cases hj : j ≤ r
            · change qEquiv ((FLModule.rankOneMod (p := p) n r hr).divFrob j x) =
                M.divFrob j ⟨qEquiv x.1, _⟩
              simp only [M, FLModule.rankOne, FLModule.rankOneMod, hj, dite_true,
                LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply]
              exact map_nsmul qEquiv (p ^ (r - j)) x.1
            · change qEquiv ((FLModule.rankOneMod (p := p) n r hr).divFrob j x) =
                M.divFrob j ⟨qEquiv x.1, _⟩
              simp only [M, FLModule.rankOne, FLModule.rankOneMod, hj, dite_false,
                LinearMap.zero_apply]
              exact map_zero qEquiv }
      hom_inv := FLModule.Hom.ext fun x => RingEquiv.symm_apply_apply qEquiv x
      inv_hom := FLModule.Hom.ext fun x => RingEquiv.apply_symm_apply qEquiv x }
  have hdev : FLModule.HasTorsionRankOneDevissage (p := p) n (M.toZpOfAlg (p := p)) :=
    FLModule.HasTorsionRankOneDevissage.rankOneMod n r le_rfl hr _ e
  have hpn : ((p : ZMod (p ^ n)) ^ n) = 0 := by
    rw [← Nat.cast_pow]; exact ZMod.natCast_self (p ^ n)
  exact ⟨hne, hdev, fun α hG hA =>
    TcrisHom.full_faithful_coeffRing_of_torsionDevissage (p := p) n hpn hdev hdev α hG hA⟩

end RegressionTheorems

end New.Congruences.FontaineLaffaille
