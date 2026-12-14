/-
Copyright (c) 2026 Park Junhu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Park Junhu
-/
import Mathlib.RepresentationTheory.Basic
import New.Congruences.FontaineLaffaille.FilteredModules
import New.Congruences.FontaineLaffaille.AcrisDivFrob

/-!
# The Fontaine–Laffaille Comparison Functor `T_cris^*`

Constructs the contravariant Fontaine–Laffaille realization functor
`T_cris^*(M) = Hom_{Fil, Φ}(M, A_cris)` (and its coefficient-extended version for any
period target `P` equipped with a decreasing filtration, divided Frobenius operators `φ_r`
for `r ≤ p - 1`, and a commuting Galois action):

1. `FLPeriodTarget`: period ring structure `(P, Fil^r P, φ_r, galAct)` over `(R, σ, p)`.
2. `AcrisPeriodTarget`: concrete instantiation on `A_cris` using `Acris.pdFil`,
   `Acris.divFrob`, `Acris.galAct`, and `Acris.galAct_divFrob` from `AcrisDivFrob.lean`.
3. `TcrisHom M P`: the `ℤ_[p]`-module (or `C`-module) of filtered, divided-Frobenius-compatible
   maps `M → P`.
4. `TcrisRep M P`: the Galois representation `Representation ℤ_[p] G (TcrisHom M P)`.
5. `TcrisMap`: functoriality (`map_id`, `map_comp`) and Galois equivariance.
6. `Tcris.leftExact`: exactness on the left for every `FLModule.StrictShortExact` sequence
   `0 → A → E → B → 0` (injectivity of `T_cris^*(π)` and `range (T_cris^*(π)) = ker (T_cris^*(ι))`).
-/

noncomputable section

namespace New.Congruences.FontaineLaffaille

open New New.Period Submodule

/-- A crystalline period target over `(R, σ, p)` with a group `G` acting by filtered
automorphisms commuting with the divided Frobenius operators `φ_r` (`r ≤ p - 1`). -/
structure FLPeriodTarget (R : Type*) [CommRing R] (σ : R →+* R) (p : ℕ) (G : Type*) [Group G] where
  Carrier : Type*
  [addCommGroup : AddCommGroup Carrier]
  [module : Module R Carrier]
  fil : ℕ → Submodule R Carrier
  fil_zero : fil 0 = ⊤
  fil_antitone : Antitone fil
  divFrob : ∀ (r : ℕ), r ≤ p - 1 → fil r →ₛₗ[σ] Carrier
  divFrob_succ : ∀ (r : ℕ) (hr : r + 1 ≤ p - 1) (x : fil (r + 1)),
    divFrob r (Nat.le_of_succ_le hr) ⟨x.1, fil_antitone (Nat.le_succ r) x.2⟩ =
      p • divFrob (r + 1) hr x
  galAct : G →* (Carrier →ₗ[R] Carrier)
  galAct_fil : ∀ (g : G) (r : ℕ) {x : Carrier}, x ∈ fil r → galAct g x ∈ fil r
  galAct_divFrob : ∀ (g : G) (r : ℕ) (hr : r ≤ p - 1) (x : fil r),
    galAct g (divFrob r hr x) = divFrob r hr ⟨galAct g x.1, galAct_fil g r x.2⟩

attribute [instance] FLPeriodTarget.addCommGroup FLPeriodTarget.module

/-- Concrete instantiation of `FLPeriodTarget` on Fontaine's crystalline period ring `A_cris`
over `(ℤ_[p], id, p)` with the `Gp p`-action. -/
def AcrisPeriodTarget {p : ℕ} [hp : ThePrime p] :
    FLPeriodTarget ℤ_[p] (RingHom.id ℤ_[p]) p (Gp p) where
  Carrier := Acris (p := p)
  fil r := (Acris.pdFil (p := p) r).restrictScalars ℤ_[p]
  fil_zero := by
    ext x
    change x ∈ Acris.pdFil (p := p) 0 ↔ True
    rw [Acris.pdFil_zero]
    simp
  fil_antitone := fun _ _ h _ hx => Acris.pdFil_antitone h hx
  divFrob r hr :=
    { toFun := fun x => Acris.divFrob r hr ⟨x.1, x.2⟩
      map_add' := fun x y => (Acris.divFrob r hr).map_add' ⟨x.1, x.2⟩ ⟨y.1, y.2⟩
      map_smul' := fun c x => (Acris.divFrob r hr).map_smul' c ⟨x.1, x.2⟩ }
  divFrob_succ r hr x := by
    have h := Acris.divFrob_succ (p := p) hr ⟨x.1, x.2⟩
    simpa [nsmul_eq_mul] using h
  galAct :=
    { toFun := fun g => (Acris.galAct (p := p) g).toLinearMap
      map_one' := LinearMap.ext fun a => by
        change Acris.act (1, 1) a = a
        rw [show ((1, 1) : FrobGal (p := p)) = 1 from rfl, Acris.act_one]
        rfl
      map_mul' := fun g₁ g₂ => LinearMap.ext fun a => by
        change Acris.act (1, g₁ * g₂) a = Acris.act (1, g₁) (Acris.act (1, g₂) a)
        have h : ((1, g₁ * g₂) : FrobGal (p := p)) = (1, g₁) * (1, g₂) := by ext <;> simp
        rw [h, Acris.act_mul]
        rfl }
  galAct_fil g r _ hx := Acris.galAct_mem_pdFil g r hx
  galAct_divFrob g r hr x := Acris.galAct_divFrob g r hr ⟨x.1, x.2⟩

section Functor

variable {R : Type*} [CommRing R] {σ : R →+* R} {p : ℕ} {G : Type*} [Group G]

/-- The type of filtered, divided-Frobenius-compatible `R`-linear maps `M → P`,
forming the underlying module of `T_cris^*(M) = Hom_{Fil, Φ}(M, P)`. -/
structure TcrisHom (M : FLModule R σ p) (P : FLPeriodTarget R σ p G) where
  toLinearMap : M.Carrier →ₗ[R] P.Carrier
  map_fil : ∀ (r : ℕ), r ≤ p - 1 → Submodule.map toLinearMap (M.fil r) ≤ P.fil r
  comm_divFrob : ∀ (r : ℕ) (hr : r ≤ p - 1) (x : M.fil r),
    toLinearMap (M.divFrob r x) = P.divFrob r hr ⟨toLinearMap x.1, map_fil r hr ⟨x.1, x.2, rfl⟩⟩

namespace TcrisHom

@[ext]
lemma ext {M : FLModule R σ p} {P : FLPeriodTarget R σ p G} {f₁ f₂ : TcrisHom M P}
    (h : ∀ x, f₁.toLinearMap x = f₂.toLinearMap x) : f₁ = f₂ := by
  cases f₁; cases f₂
  congr
  exact LinearMap.ext h

instance (M : FLModule R σ p) (P : FLPeriodTarget R σ p G) : Zero (TcrisHom M P) where
  zero :=
    { toLinearMap := 0
      map_fil := fun _ _ => by simp
      comm_divFrob := fun r hr x => by
        change (0 : P.Carrier) = P.divFrob r hr 0
        exact (map_zero (P.divFrob r hr)).symm }

instance (M : FLModule R σ p) (P : FLPeriodTarget R σ p G) : Add (TcrisHom M P) where
  add f₁ f₂ :=
    { toLinearMap := f₁.toLinearMap + f₂.toLinearMap
      map_fil := fun r hr => by
        rintro _ ⟨x, hx, rfl⟩
        exact Submodule.add_mem _ (f₁.map_fil r hr ⟨x, hx, rfl⟩) (f₂.map_fil r hr ⟨x, hx, rfl⟩)
      comm_divFrob := fun r hr x => by
        have h1 : f₁.toLinearMap x.1 ∈ P.fil r := f₁.map_fil r hr ⟨x.1, x.2, rfl⟩
        have h2 : f₂.toLinearMap x.1 ∈ P.fil r := f₂.map_fil r hr ⟨x.1, x.2, rfl⟩
        change f₁.toLinearMap (M.divFrob r x) + f₂.toLinearMap (M.divFrob r x) =
          P.divFrob r hr (⟨f₁.toLinearMap x.1, h1⟩ + ⟨f₂.toLinearMap x.1, h2⟩)
        rw [map_add, f₁.comm_divFrob, f₂.comm_divFrob] }

instance (M : FLModule R σ p) (P : FLPeriodTarget R σ p G) : Neg (TcrisHom M P) where
  neg f :=
    { toLinearMap := -f.toLinearMap
      map_fil := fun r hr => by
        rintro _ ⟨x, hx, rfl⟩
        exact Submodule.neg_mem _ (f.map_fil r hr ⟨x, hx, rfl⟩)
      comm_divFrob := fun r hr x => by
        have h1 : f.toLinearMap x.1 ∈ P.fil r := f.map_fil r hr ⟨x.1, x.2, rfl⟩
        change -(f.toLinearMap (M.divFrob r x)) = P.divFrob r hr (-⟨f.toLinearMap x.1, h1⟩)
        rw [map_neg, f.comm_divFrob] }

instance (M : FLModule R σ p) (P : FLPeriodTarget R σ p G) : AddCommGroup (TcrisHom M P) where
  add_assoc _ _ _ := ext fun _ => add_assoc _ _ _
  zero_add _ := ext fun _ => zero_add _
  add_zero _ := ext fun _ => add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := ext fun _ => neg_add_cancel _
  add_comm _ _ := ext fun _ => add_comm _ _

/-- Any scalar `c ∈ R` fixed by `σ` acts on `TcrisHom M P` (in particular `ℤ_[p]`-scalars
when `σ = id` on `ℤ_[p]`). -/
def smulFixed (M : FLModule R σ p) (P : FLPeriodTarget R σ p G)
    (c : R) (hc : σ c = c) (f : TcrisHom M P) : TcrisHom M P where
  toLinearMap := c • f.toLinearMap
  map_fil r hr := by
    rintro _ ⟨x, hx, rfl⟩
    exact Submodule.smul_mem _ c (f.map_fil r hr ⟨x, hx, rfl⟩)
  comm_divFrob r hr x := by
    have hfx : f.toLinearMap x.1 ∈ P.fil r := f.map_fil r hr ⟨x.1, x.2, rfl⟩
    change c • f.toLinearMap (M.divFrob r x) = P.divFrob r hr (c • ⟨f.toLinearMap x.1, hfx⟩)
    rw [map_smulₛₗ, hc, f.comm_divFrob]

/-- `G`-action on `TcrisHom M P` induced by `P.galAct`. -/
def galAction (M : FLModule R σ p) (P : FLPeriodTarget R σ p G) (g : G) (f : TcrisHom M P) :
    TcrisHom M P where
  toLinearMap := (P.galAct g).comp f.toLinearMap
  map_fil r hr := by
    rintro _ ⟨x, hx, rfl⟩
    exact P.galAct_fil g r (f.map_fil r hr ⟨x, hx, rfl⟩)
  comm_divFrob r hr x := by
    change P.galAct g (f.toLinearMap (M.divFrob r x)) =
      P.divFrob r hr ⟨P.galAct g (f.toLinearMap x.1), _⟩
    rw [f.comm_divFrob r hr x, P.galAct_divFrob]

lemma galAction_one (M : FLModule R σ p) (P : FLPeriodTarget R σ p G) (f : TcrisHom M P) :
    galAction M P 1 f = f := by
  ext x
  change P.galAct 1 (f.toLinearMap x) = f.toLinearMap x
  rw [map_one]
  rfl

lemma galAction_mul (M : FLModule R σ p) (P : FLPeriodTarget R σ p G) (g₁ g₂ : G)
    (f : TcrisHom M P) :
    galAction M P (g₁ * g₂) f = galAction M P g₁ (galAction M P g₂ f) := by
  ext x
  change P.galAct (g₁ * g₂) (f.toLinearMap x) = P.galAct g₁ (P.galAct g₂ (f.toLinearMap x))
  rw [map_mul]
  rfl

/-- Contravariant functoriality `T_cris^*(u) : TcrisHom N P →+ TcrisHom M P`. -/
def map {M N : FLModule R σ p} (P : FLPeriodTarget R σ p G) (u : FLModule.Hom M N) :
    TcrisHom N P →+ TcrisHom M P where
  toFun f :=
    { toLinearMap := f.toLinearMap.comp u.toLinearMap
      map_fil := fun r hr => by
        rw [Submodule.map_comp]
        exact (Submodule.map_mono (u.map_fil r)).trans (f.map_fil r hr)
      comm_divFrob := fun r hr x => by
        change f.toLinearMap (u.toLinearMap (M.divFrob r x)) =
          P.divFrob r hr ⟨f.toLinearMap (u.toLinearMap x.1), _⟩
        rw [u.comm_divFrob r x, f.comm_divFrob r hr] }
  map_zero' := by ext x; rfl
  map_add' _ _ := by ext x; rfl

lemma map_id (M : FLModule R σ p) (P : FLPeriodTarget R σ p G) (f : TcrisHom M P) :
    map P (FLModule.Hom.id M) f = f := by
  ext x; rfl

lemma map_comp {A B C : FLModule R σ p} (P : FLPeriodTarget R σ p G)
    (g : FLModule.Hom B C) (f : FLModule.Hom A B) (h : TcrisHom C P) :
    map P (FLModule.Hom.comp g f) h = map P f (map P g h) := by
  ext x; rfl

lemma map_galAction {M N : FLModule R σ p} (P : FLPeriodTarget R σ p G)
    (u : FLModule.Hom M N) (g : G) (f : TcrisHom N P) :
    map P u (galAction N P g f) = galAction M P g (map P u f) := by
  ext x; rfl

/-- Left-exactness of `T_cris^*` (part 1): for any `StrictShortExact A E B`,
`T_cris^*(π) : TcrisHom B P →+ TcrisHom E P` is injective. -/
theorem map_injective_of_strictShortExact {A E B : FLModule R σ p}
    (P : FLPeriodTarget R σ p G) (S : FLModule.StrictShortExact A E B) :
    Function.Injective (map P S.π) := by
  intro f₁ f₂ h
  ext b
  rcases S.surj b with ⟨e, rfl⟩
  have he := congrArg (fun g : TcrisHom E P => g.toLinearMap e) h
  exact he

/-- Left-exactness of `T_cris^*` (part 2): for any `StrictShortExact A E B`,
`range (T_cris^*(π)) = ker (T_cris^*(ι))`. -/
theorem range_eq_ker_of_strictShortExact {A E B : FLModule R σ p}
    (P : FLPeriodTarget R σ p G) (S : FLModule.StrictShortExact A E B) :
    Set.range (map P S.π) = {f : TcrisHom E P | map P S.ι f = 0} := by
  ext f
  constructor
  · rintro ⟨g, rfl⟩
    ext a
    change g.toLinearMap (S.π.toLinearMap (S.ι.toLinearMap a)) = 0
    have hmem : S.ι.toLinearMap a ∈ LinearMap.ker S.π.toLinearMap := by
      rw [← S.exact]; exact ⟨a, rfl⟩
    rw [LinearMap.mem_ker.mp hmem, map_zero]
  · intro hf
    have hker : LinearMap.ker S.π.toLinearMap ≤ LinearMap.ker f.toLinearMap := by
      rw [← S.exact]
      rintro _ ⟨a, rfl⟩
      exact congrArg (fun g : TcrisHom A P => g.toLinearMap a) hf
    -- Lift `f.toLinearMap` along the surjection `S.π.toLinearMap` to `gLin : B.Carrier →ₗ[R] P.Carrier`.
    let gLin : B.Carrier →ₗ[R] P.Carrier :=
      (Submodule.liftQ (LinearMap.ker S.π.toLinearMap) f.toLinearMap hker).comp
        (LinearEquiv.ofBijective
          (Submodule.liftQ (LinearMap.ker S.π.toLinearMap) S.π.toLinearMap le_rfl)
          ⟨LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl),
           fun b => by rcases S.surj b with ⟨e, rfl⟩; exact ⟨Submodule.Quotient.mk e, rfl⟩⟩).symm.toLinearMap
    have hg_comp : ∀ e : E.Carrier, gLin (S.π.toLinearMap e) = f.toLinearMap e := by
      intro e
      let qEquiv := LinearEquiv.ofBijective
        (Submodule.liftQ (LinearMap.ker S.π.toLinearMap) S.π.toLinearMap le_rfl)
        ⟨LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl),
         fun b => by rcases S.surj b with ⟨e', rfl⟩; exact ⟨Submodule.Quotient.mk e', rfl⟩⟩
      have hq : qEquiv.symm (S.π.toLinearMap e) = Submodule.Quotient.mk e := by
        apply qEquiv.injective
        rw [LinearEquiv.apply_symm_apply]
        rfl
      change Submodule.liftQ _ f.toLinearMap hker (qEquiv.symm (S.π.toLinearMap e)) = f.toLinearMap e
      rw [hq]
      rfl
    refine ⟨{
      toLinearMap := gLin
      map_fil := fun r hr => by
        rintro _ ⟨b, hb, rfl⟩
        rw [← S.strict_π r] at hb
        rcases hb with ⟨e, he, rfl⟩
        rw [hg_comp e]
        exact f.map_fil r hr ⟨e, he, rfl⟩
      comm_divFrob := fun r hr b => by
        have hb : b.1 ∈ Submodule.map S.π.toLinearMap (E.fil r) := (S.strict_π r).symm ▸ b.2
        rcases hb with ⟨e, he, hpe⟩
        have h1 : B.divFrob r b = S.π.toLinearMap (E.divFrob r ⟨e, he⟩) := by
          have := S.π.comm_divFrob r ⟨e, he⟩
          have hsub : (⟨S.π.toLinearMap e, S.π.map_fil r ⟨e, he, rfl⟩⟩ : B.fil r) = b :=
            Subtype.ext hpe
          rw [hsub] at this
          exact this.symm
        rw [h1, hg_comp, f.comm_divFrob r hr ⟨e, he⟩]
        congr 1
        apply Subtype.ext
        change f.toLinearMap e = gLin b.1
        rw [← hpe, hg_comp e]
    }, ?_⟩
    ext e
    exact hg_comp e

instance instModuleId (M : FLModule R (RingHom.id R) p)
    (P : FLPeriodTarget R (RingHom.id R) p G) : Module R (TcrisHom M P) where
  smul c f := TcrisHom.smulFixed M P c rfl f
  one_smul _ := TcrisHom.ext fun _ => one_smul _ _
  mul_smul _ _ _ := TcrisHom.ext fun _ => mul_smul _ _ _
  smul_zero _ := TcrisHom.ext fun _ => smul_zero _
  smul_add _ _ _ := TcrisHom.ext fun _ => smul_add _ _ _
  add_smul _ _ _ := TcrisHom.ext fun _ => add_smul _ _ _
  zero_smul _ := TcrisHom.ext fun _ => zero_smul R _

end TcrisHom

/-- `T_cris^*(M)` as a `ℤ_[p]`-linear Galois representation of `Gp p` for any
Fontaine–Laffaille module `M` over `(ℤ_[p], id, p)`. -/
def TcrisAcrisRep {p : ℕ} [hp : ThePrime p] (M : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p) :
    Representation ℤ_[p] (Gp p) (TcrisHom M (AcrisPeriodTarget (p := p))) where
  toFun g :=
    { toFun := TcrisHom.galAction M (AcrisPeriodTarget (p := p)) g
      map_add' := fun _ _ => TcrisHom.ext fun _ =>
        (Acris.galAct (p := p) g).toLinearMap.map_add' _ _
      map_smul' := fun c f => TcrisHom.ext fun x =>
        (Acris.galAct (p := p) g).toLinearMap.map_smul' c (f.toLinearMap x) }
  map_one' := LinearMap.ext fun f => TcrisHom.galAction_one M (AcrisPeriodTarget (p := p)) f
  map_mul' g₁ g₂ := LinearMap.ext fun f =>
    TcrisHom.galAction_mul M (AcrisPeriodTarget (p := p)) g₁ g₂ f

end Functor

end New.Congruences.FontaineLaffaille
