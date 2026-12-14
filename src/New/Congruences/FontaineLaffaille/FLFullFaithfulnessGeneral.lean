/-
Copyright (c) 2026 Park Junhu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Park Junhu
-/
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import New.Congruences.FontaineLaffaille.FLFullFaithfulness

/-!
# General Full Faithfulness of `T_cris^*(-, A_cris / p^n)` (Fontaine–Laffaille Theorem 6.1)

This module proves Fontaine–Laffaille (1982), Theorem 6.1, together with its sub-lemmas, for
finite-length `p^n`-torsion Fontaine–Laffaille modules admitting a torsion
rank-1 dévissage:

1. **Pushout of strict short exact sequences in `FLModule`** (`FLModule.pushout`,
   `FLModule.pushoutInr`, `FLModule.pushout_strictShortExact`, `FLModule.pushout_comm`).
2. **Left-propagation of fullness** (`TcrisHom.full_of_strictShortExact_left`) dual to
   `TcrisHom.full_of_strictShortExact_right`.
3. **Dévissage propagation of `Ext1Injective`** (`TcrisHom.ext1Injective_of_strictShortExact_left`,
   `TcrisHom.ext1Injective_of_strictShortExact_right`) and reduction from `rankOneMod m` to
   `rankOneMod 1`.
4. **Rank-1 `Ext1Injective` for `0 ≤ r ≤ s < p - 1`** (`TcrisHom.ext1Injective_rankOne_le`,
   `TcrisHom.ext1Injective_rankOneMod_one`) via `A_cris` and `O^♭` valuations/Galois action.
5. **General Full Faithfulness** (`TcrisHom.full_faithful_of_torsionDevissage`).
-/

noncomputable section

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1600000

namespace New.Congruences.FontaineLaffaille

open New New.Period New.Variety Ideal Submodule Nat

/-! ### Section 1: Pushout of Strict Short Exact Sequences in `FLModule` -/

section Pushout

variable {R : Type*} [CommRing R] {σ : R →+* R} {p : ℕ}

/-- The relation submodule `{(f a, -S.ι a) | a : A.Carrier}` of `A'.Carrier × E.Carrier`
defining the pushout `A' ⊕_A E`. -/
def FLModule.pushoutRel {A E B A' : FLModule R σ p}
    (S : FLModule.StrictShortExact A E B) (f : FLModule.Hom A A') :
    Submodule R (A'.Carrier × E.Carrier) :=
  LinearMap.range
    ({ toFun := fun a : A.Carrier => (f.toLinearMap a, -(S.ι.toLinearMap a))
       map_add' := fun a₁ a₂ => by
         apply Prod.ext
         · exact map_add f.toLinearMap a₁ a₂
         · change -(S.ι.toLinearMap (a₁ + a₂)) = -(S.ι.toLinearMap a₁) + -(S.ι.toLinearMap a₂)
           rw [map_add, neg_add]
       map_smul' := fun r a => by
         apply Prod.ext
         · exact map_smul f.toLinearMap r a
         · change -(S.ι.toLinearMap (r • a)) = r • -(S.ι.toLinearMap a)
           rw [map_smul, smul_neg] } : A.Carrier →ₗ[R] A'.Carrier × E.Carrier)

lemma FLModule.mem_pushoutRel {A E B A' : FLModule R σ p}
    (S : FLModule.StrictShortExact A E B) (f : FLModule.Hom A A')
    (z : A'.Carrier × E.Carrier) :
    z ∈ FLModule.pushoutRel S f ↔
      ∃ a : A.Carrier, (f.toLinearMap a, -(S.ι.toLinearMap a)) = z :=
  LinearMap.mem_range

private lemma FLModule.pushout_divFrob_wellDef {A E B A' : FLModule R σ p}
    (S : FLModule.StrictShortExact A E B) (f : FLModule.Hom A A') (i : ℕ)
    {z₁ z₂ : A'.Carrier × E.Carrier}
    (hz₁ : z₁ ∈ (A'.fil i).prod (E.fil i))
    (hz₂ : z₂ ∈ (A'.fil i).prod (E.fil i))
    (heq : (FLModule.pushoutRel S f).mkQ z₁ = (FLModule.pushoutRel S f).mkQ z₂) :
    (FLModule.pushoutRel S f).mkQ (A'.divFrob i ⟨z₁.1, hz₁.1⟩, E.divFrob i ⟨z₁.2, hz₁.2⟩) =
      (FLModule.pushoutRel S f).mkQ (A'.divFrob i ⟨z₂.1, hz₂.1⟩, E.divFrob i ⟨z₂.2, hz₂.2⟩) := by
  have hrel : z₁ - z₂ ∈ FLModule.pushoutRel S f := (Submodule.Quotient.eq _).mp heq
  rcases (FLModule.mem_pushoutRel S f (z₁ - z₂)).mp hrel with ⟨a, ha⟩
  have h1 : f.toLinearMap a = z₁.1 - z₂.1 := congrArg Prod.fst ha
  have h2 : -(S.ι.toLinearMap a) = z₁.2 - z₂.2 := congrArg Prod.snd ha
  have ha_mem : S.ι.toLinearMap (-a) ∈ E.fil i ⊓ LinearMap.range S.ι.toLinearMap := by
    refine ⟨?_, ⟨-a, rfl⟩⟩
    rw [map_neg, h2]
    exact Submodule.sub_mem _ hz₁.2 hz₂.2
  rw [← S.strict_ι i] at ha_mem
  rcases ha_mem with ⟨a₀, ha₀_fil, ha₀_eq⟩
  have ha_fil : a ∈ A.fil i := by
    have hneg : -a = a₀ := S.inj ha₀_eq.symm
    have : a = -a₀ := by rw [← neg_neg a, hneg]
    rw [this]
    exact Submodule.neg_mem _ ha₀_fil
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  refine (FLModule.mem_pushoutRel S f _).mpr ⟨A.divFrob i ⟨a, ha_fil⟩, ?_⟩
  apply Prod.ext
  · change f.toLinearMap (A.divFrob i ⟨a, ha_fil⟩) =
      A'.divFrob i ⟨z₁.1, hz₁.1⟩ - A'.divFrob i ⟨z₂.1, hz₂.1⟩
    rw [f.comm_divFrob i ⟨a, ha_fil⟩, ← map_sub (A'.divFrob i)]
    congr 1
    exact Subtype.ext h1
  · change -(S.ι.toLinearMap (A.divFrob i ⟨a, ha_fil⟩)) =
      E.divFrob i ⟨z₁.2, hz₁.2⟩ - E.divFrob i ⟨z₂.2, hz₂.2⟩
    rw [S.ι.comm_divFrob i ⟨a, ha_fil⟩, ← map_neg (E.divFrob i), ← map_sub (E.divFrob i)]
    congr 1
    exact Subtype.ext h2

/-- **Pushout of a Fontaine–Laffaille strict short exact sequence:**
Given `S : StrictShortExact A E B` and `f : Hom A A'`, constructs `A' ⊕_A E` as an
`FLModule R σ p`. -/
def FLModule.pushout {A E B A' : FLModule R σ p}
    (S : FLModule.StrictShortExact A E B) (f : FLModule.Hom A A') : FLModule R σ p where
  Carrier := (A'.Carrier × E.Carrier) ⧸ FLModule.pushoutRel S f
  fil i := Submodule.map (FLModule.pushoutRel S f).mkQ ((A'.fil i).prod (E.fil i))
  fil_zero := by
    rw [A'.fil_zero, E.fil_zero, Submodule.prod_top, Submodule.map_top,
      LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective _)]
  fil_top := by
    rw [A'.fil_top, E.fil_top, Submodule.prod_bot, Submodule.map_bot]
  fil_antitone _ _ h := Submodule.map_mono (Submodule.prod_mono (A'.fil_antitone h) (E.fil_antitone h))
  divFrob i := by
    classical
    refine
      { toFun := fun y =>
          (FLModule.pushoutRel S f).mkQ
            (A'.divFrob i ⟨y.2.choose.1, y.2.choose_spec.1.1⟩,
             E.divFrob i ⟨y.2.choose.2, y.2.choose_spec.1.2⟩)
        map_add' := fun y₁ y₂ => by
          have hsum : (FLModule.pushoutRel S f).mkQ (y₁ + y₂).2.choose =
              (FLModule.pushoutRel S f).mkQ (y₁.2.choose + y₂.2.choose) := by
            rw [map_add, y₁.2.choose_spec.2, y₂.2.choose_spec.2, (y₁ + y₂).2.choose_spec.2]; rfl
          rw [FLModule.pushout_divFrob_wellDef S f i (y₁ + y₂).2.choose_spec.1
            (Submodule.add_mem _ y₁.2.choose_spec.1 y₂.2.choose_spec.1) hsum]
          have h1 : A'.divFrob i ⟨(y₁.2.choose + y₂.2.choose).1,
              (Submodule.add_mem _ y₁.2.choose_spec.1 y₂.2.choose_spec.1).1⟩ =
              A'.divFrob i ⟨y₁.2.choose.1, y₁.2.choose_spec.1.1⟩ +
              A'.divFrob i ⟨y₂.2.choose.1, y₂.2.choose_spec.1.1⟩ :=
            map_add (A'.divFrob i) ⟨y₁.2.choose.1, y₁.2.choose_spec.1.1⟩
              ⟨y₂.2.choose.1, y₂.2.choose_spec.1.1⟩
          have h2 : E.divFrob i ⟨(y₁.2.choose + y₂.2.choose).2,
              (Submodule.add_mem _ y₁.2.choose_spec.1 y₂.2.choose_spec.1).2⟩ =
              E.divFrob i ⟨y₁.2.choose.2, y₁.2.choose_spec.1.2⟩ +
              E.divFrob i ⟨y₂.2.choose.2, y₂.2.choose_spec.1.2⟩ :=
            map_add (E.divFrob i) ⟨y₁.2.choose.2, y₁.2.choose_spec.1.2⟩
              ⟨y₂.2.choose.2, y₂.2.choose_spec.1.2⟩
          rw [h1, h2, ← Prod.mk_add_mk, map_add]
        map_smul' := fun r y => by
          have hsm : (FLModule.pushoutRel S f).mkQ (r • y).2.choose =
              (FLModule.pushoutRel S f).mkQ (r • y.2.choose) := by
            rw [map_smul, y.2.choose_spec.2, (r • y).2.choose_spec.2]; rfl
          rw [FLModule.pushout_divFrob_wellDef S f i (r • y).2.choose_spec.1
            (Submodule.smul_mem _ r y.2.choose_spec.1) hsm]
          have h1 : A'.divFrob i ⟨(r • y.2.choose).1,
              (Submodule.smul_mem _ r y.2.choose_spec.1).1⟩ =
              σ r • A'.divFrob i ⟨y.2.choose.1, y.2.choose_spec.1.1⟩ :=
            map_smulₛₗ (A'.divFrob i) r ⟨y.2.choose.1, y.2.choose_spec.1.1⟩
          have h2 : E.divFrob i ⟨(r • y.2.choose).2,
              (Submodule.smul_mem _ r y.2.choose_spec.1).2⟩ =
              σ r • E.divFrob i ⟨y.2.choose.2, y.2.choose_spec.1.2⟩ :=
            map_smulₛₗ (E.divFrob i) r ⟨y.2.choose.2, y.2.choose_spec.1.2⟩
          rw [h1, h2, ← Prod.smul_mk, map_smul] }
  divFrob_succ i y := by
    classical
    let z1 := y.2.choose
    have hz1 : z1 ∈ (A'.fil (i + 1)).prod (E.fil (i + 1)) := y.2.choose_spec.1
    have hz1_eq : (FLModule.pushoutRel S f).mkQ z1 = y.1 := y.2.choose_spec.2
    let y0 : Submodule.map (FLModule.pushoutRel S f).mkQ ((A'.fil i).prod (E.fil i)) :=
      ⟨y.1, Submodule.map_mono (Submodule.prod_mono (A'.fil_antitone (Nat.le_succ i))
        (E.fil_antitone (Nat.le_succ i))) y.2⟩
    let z0 := y0.2.choose
    have hz0 : z0 ∈ (A'.fil i).prod (E.fil i) := y0.2.choose_spec.1
    have hz0_eq : (FLModule.pushoutRel S f).mkQ z0 = y.1 := y0.2.choose_spec.2
    have hz1_i : z1 ∈ (A'.fil i).prod (E.fil i) :=
      ⟨A'.fil_antitone (Nat.le_succ i) hz1.1, E.fil_antitone (Nat.le_succ i) hz1.2⟩
    change (FLModule.pushoutRel S f).mkQ (A'.divFrob i ⟨z0.1, hz0.1⟩, E.divFrob i ⟨z0.2, hz0.2⟩) =
      p • (FLModule.pushoutRel S f).mkQ (A'.divFrob (i + 1) ⟨z1.1, hz1.1⟩, E.divFrob (i + 1) ⟨z1.2, hz1.2⟩)
    rw [FLModule.pushout_divFrob_wellDef S f i hz0 hz1_i (hz0_eq.trans hz1_eq.symm),
      A'.divFrob_succ i ⟨z1.1, hz1.1⟩, E.divFrob_succ i ⟨z1.2, hz1.2⟩,
      ← Prod.smul_mk, map_nsmul]
  span_range_divFrob := by
    classical
    let q := (FLModule.pushoutRel S f).mkQ
    let divF (i : ℕ) :
        ↥(Submodule.map q ((A'.fil i).prod (E.fil i))) →
          (A'.Carrier × E.Carrier) ⧸ FLModule.pushoutRel S f := fun y =>
      q (A'.divFrob i ⟨y.2.choose.1, y.2.choose_spec.1.1⟩,
         E.divFrob i ⟨y.2.choose.2, y.2.choose_spec.1.2⟩)
    let Sp : Submodule R ((A'.Carrier × E.Carrier) ⧸ FLModule.pushoutRel S f) :=
      Submodule.span R (⋃ i : Fin (p - 1), Set.range (divF i.1))
    change Sp = ⊤
    have hA' : ∀ a' : A'.Carrier, q (a', 0) ∈ Sp := by
      have hmem : ∀ a' ∈ Submodule.span R (⋃ i : Fin (p - 1), Set.range (A'.divFrob i.1)),
          q (a', 0) ∈ Sp := by
        intro a' ha'
        refine Submodule.span_induction ?_ ?_ ?_ ?_ ha'
        · rintro _ ⟨_, ⟨i, rfl⟩, ⟨x, rfl⟩⟩
          let qx : ↥(Submodule.map q ((A'.fil i.1).prod (E.fil i.1))) :=
            ⟨q (x.1, 0), ⟨(x.1, 0), ⟨x.2, Submodule.zero_mem _⟩, rfl⟩⟩
          have heq : q (A'.divFrob i.1 x, 0) = divF i.1 qx := by
            have h0 : E.divFrob i.1 ⟨(0 : E.Carrier), Submodule.zero_mem _⟩ = 0 :=
              map_zero (E.divFrob i.1)
            rw [← h0]
            exact FLModule.pushout_divFrob_wellDef S f i.1
              ⟨x.2, Submodule.zero_mem _⟩ qx.2.choose_spec.1 qx.2.choose_spec.2.symm
          rw [heq]
          exact Submodule.subset_span (Set.mem_iUnion.mpr ⟨i, ⟨qx, rfl⟩⟩)
        · exact Submodule.zero_mem Sp
        · intro x y _ _ hx hy
          convert Submodule.add_mem Sp hx hy using 1
          rw [← map_add, Prod.mk_add_mk, add_zero]
        · intro r x _ hx
          convert Submodule.smul_mem Sp r hx using 1
          rw [← map_smul, Prod.smul_mk, smul_zero]
      intro a'
      exact hmem a' (by rw [A'.span_range_divFrob]; trivial)
    have hE : ∀ e : E.Carrier, q (0, e) ∈ Sp := by
      have hmem : ∀ e ∈ Submodule.span R (⋃ i : Fin (p - 1), Set.range (E.divFrob i.1)),
          q (0, e) ∈ Sp := by
        intro e he
        refine Submodule.span_induction ?_ ?_ ?_ ?_ he
        · rintro _ ⟨_, ⟨i, rfl⟩, ⟨x, rfl⟩⟩
          let qx : ↥(Submodule.map q ((A'.fil i.1).prod (E.fil i.1))) :=
            ⟨q (0, x.1), ⟨(0, x.1), ⟨Submodule.zero_mem _, x.2⟩, rfl⟩⟩
          have heq : q (0, E.divFrob i.1 x) = divF i.1 qx := by
            have h0 : A'.divFrob i.1 ⟨(0 : A'.Carrier), Submodule.zero_mem _⟩ = 0 :=
              map_zero (A'.divFrob i.1)
            rw [← h0]
            exact FLModule.pushout_divFrob_wellDef S f i.1
              ⟨Submodule.zero_mem _, x.2⟩ qx.2.choose_spec.1 qx.2.choose_spec.2.symm
          rw [heq]
          exact Submodule.subset_span (Set.mem_iUnion.mpr ⟨i, ⟨qx, rfl⟩⟩)
        · exact Submodule.zero_mem Sp
        · intro x y _ _ hx hy
          convert Submodule.add_mem Sp hx hy using 1
          rw [← map_add, Prod.mk_add_mk, add_zero]
        · intro r x _ hx
          convert Submodule.smul_mem Sp r hx using 1
          rw [← map_smul, Prod.smul_mk, smul_zero]
      intro e
      exact hmem e (by rw [E.span_range_divFrob]; trivial)
    rw [eq_top_iff]
    intro z _
    obtain ⟨⟨a', e⟩, rfl⟩ := Submodule.mkQ_surjective (FLModule.pushoutRel S f) z
    have hsplit : q (a', e) = q (a', 0) + q (0, e) := by
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    rw [hsplit]
    exact Submodule.add_mem Sp (hA' a') (hE e)

/-- The canonical morphism `E → A' ⊕_A E` into the pushout. -/
def FLModule.pushoutInr {A E B A' : FLModule R σ p}
    (S : FLModule.StrictShortExact A E B) (f : FLModule.Hom A A') :
    FLModule.Hom E (FLModule.pushout S f) where
  toLinearMap :=
    { toFun := fun e => (FLModule.pushoutRel S f).mkQ (0, e)
      map_add' := fun e₁ e₂ => by
        change (FLModule.pushoutRel S f).mkQ (0, e₁ + e₂) =
          (FLModule.pushoutRel S f).mkQ (0, e₁) + (FLModule.pushoutRel S f).mkQ (0, e₂)
        rw [← map_add, Prod.mk_add_mk, add_zero]
      map_smul' := fun r e => by
        change (FLModule.pushoutRel S f).mkQ (0, r • e) =
          r • (FLModule.pushoutRel S f).mkQ (0, e)
        rw [← map_smul, Prod.smul_mk, smul_zero] }
  map_fil i := by
    rintro _ ⟨e, he, rfl⟩
    exact ⟨(0, e), ⟨Submodule.zero_mem _, he⟩, rfl⟩
  comm_divFrob i x := by
    classical
    let qx : ↥((FLModule.pushout S f).fil i) :=
      ⟨(FLModule.pushoutRel S f).mkQ (0, x.1), ⟨(0, x.1), ⟨Submodule.zero_mem _, x.2⟩, rfl⟩⟩
    change (FLModule.pushoutRel S f).mkQ (0, E.divFrob i x) =
      (FLModule.pushoutRel S f).mkQ
        (A'.divFrob i ⟨qx.2.choose.1, qx.2.choose_spec.1.1⟩,
         E.divFrob i ⟨qx.2.choose.2, qx.2.choose_spec.1.2⟩)
    have h0 : A'.divFrob i ⟨(0 : A'.Carrier), Submodule.zero_mem _⟩ = 0 := map_zero (A'.divFrob i)
    rw [← h0]
    exact FLModule.pushout_divFrob_wellDef S f i
      ⟨Submodule.zero_mem _, x.2⟩ qx.2.choose_spec.1 qx.2.choose_spec.2.symm

/-- The canonical morphism `A' → A' ⊕_A E` into the pushout. -/
def FLModule.pushoutInl {A E B A' : FLModule R σ p}
    (S : FLModule.StrictShortExact A E B) (f : FLModule.Hom A A') :
    FLModule.Hom A' (FLModule.pushout S f) where
  toLinearMap :=
    { toFun := fun a' => (FLModule.pushoutRel S f).mkQ (a', 0)
      map_add' := fun a₁ a₂ => by
        change (FLModule.pushoutRel S f).mkQ (a₁ + a₂, 0) =
          (FLModule.pushoutRel S f).mkQ (a₁, 0) + (FLModule.pushoutRel S f).mkQ (a₂, 0)
        rw [← map_add, Prod.mk_add_mk, add_zero]
      map_smul' := fun r a => by
        change (FLModule.pushoutRel S f).mkQ (r • a, 0) =
          r • (FLModule.pushoutRel S f).mkQ (a, 0)
        rw [← map_smul, Prod.smul_mk, smul_zero] }
  map_fil i := by
    rintro _ ⟨a', ha', rfl⟩
    exact ⟨(a', 0), ⟨ha', Submodule.zero_mem _⟩, rfl⟩
  comm_divFrob i x := by
    classical
    let qx : ↥((FLModule.pushout S f).fil i) :=
      ⟨(FLModule.pushoutRel S f).mkQ (x.1, 0), ⟨(x.1, 0), ⟨x.2, Submodule.zero_mem _⟩, rfl⟩⟩
    change (FLModule.pushoutRel S f).mkQ (A'.divFrob i x, 0) =
      (FLModule.pushoutRel S f).mkQ
        (A'.divFrob i ⟨qx.2.choose.1, qx.2.choose_spec.1.1⟩,
         E.divFrob i ⟨qx.2.choose.2, qx.2.choose_spec.1.2⟩)
    have h0 : E.divFrob i ⟨(0 : E.Carrier), Submodule.zero_mem _⟩ = 0 := map_zero (E.divFrob i)
    rw [← h0]
    exact FLModule.pushout_divFrob_wellDef S f i
      ⟨x.2, Submodule.zero_mem _⟩ qx.2.choose_spec.1 qx.2.choose_spec.2.symm

/-- The canonical projection `A' ⊕_A E → B` from the pushout. -/
def FLModule.pushoutProj {A E B A' : FLModule R σ p}
    (S : FLModule.StrictShortExact A E B) (f : FLModule.Hom A A') :
    FLModule.Hom (FLModule.pushout S f) B :=
  let πLin : ((A'.Carrier × E.Carrier) ⧸ FLModule.pushoutRel S f) →ₗ[R] B.Carrier :=
    Submodule.liftQ (FLModule.pushoutRel S f)
      (S.π.toLinearMap.comp (LinearMap.snd R A'.Carrier E.Carrier))
      (by
        intro z hz
        rcases (FLModule.mem_pushoutRel S f z).mp hz with ⟨a, rfl⟩
        rw [LinearMap.mem_ker, LinearMap.comp_apply]
        change S.π.toLinearMap (-(S.ι.toLinearMap a)) = 0
        rw [map_neg]
        have hmem : S.ι.toLinearMap a ∈ LinearMap.ker S.π.toLinearMap := by
          rw [← S.exact]; exact ⟨a, rfl⟩
        rw [LinearMap.mem_ker.mp hmem, neg_zero])
  { toLinearMap := πLin
    map_fil := fun i => by
      rintro _ ⟨_, ⟨⟨a', e⟩, ⟨_, he⟩, rfl⟩, rfl⟩
      exact S.π.map_fil i ⟨e, he, rfl⟩
    comm_divFrob := fun i y => by
      classical
      change S.π.toLinearMap (E.divFrob i ⟨y.2.choose.2, y.2.choose_spec.1.2⟩) =
        B.divFrob i ⟨πLin y.1, _⟩
      rw [S.π.comm_divFrob i ⟨y.2.choose.2, y.2.choose_spec.1.2⟩]
      congr 1
      apply Subtype.ext
      have hy : (FLModule.pushoutRel S f).mkQ y.2.choose = y.1 := y.2.choose_spec.2
      exact congrArg πLin hy }

/-- **Pushout preserves strict short exactness:**
`0 → A' → A' ⊕_A E → B → 0` is a `FLModule.StrictShortExact` sequence. -/
def FLModule.pushout_strictShortExact {A E B A' : FLModule R σ p}
    (S : FLModule.StrictShortExact A E B) (f : FLModule.Hom A A') :
    FLModule.StrictShortExact A' (FLModule.pushout S f) B where
  ι := FLModule.pushoutInl S f
  π := FLModule.pushoutProj S f
  inj := by
    intro a₁ a₂ h
    change (FLModule.pushoutRel S f).mkQ (a₁, (0 : E.Carrier)) =
      (FLModule.pushoutRel S f).mkQ (a₂, (0 : E.Carrier)) at h
    have hrel : (a₁ - a₂, (0 : E.Carrier)) ∈ FLModule.pushoutRel S f := by
      have h' : (a₁, (0 : E.Carrier)) - (a₂, (0 : E.Carrier)) ∈ FLModule.pushoutRel S f :=
        (Submodule.Quotient.eq (FLModule.pushoutRel S f)).mp h
      simpa [Prod.mk_sub_mk] using h'
    rcases (FLModule.mem_pushoutRel S f _).mp hrel with ⟨a, ha⟩
    have h1 : f.toLinearMap a = a₁ - a₂ := congrArg Prod.fst ha
    have h2 : -(S.ι.toLinearMap a) = 0 := congrArg Prod.snd ha
    have ha0 : a = 0 := S.inj (neg_eq_zero.mp h2 |>.trans (map_zero S.ι.toLinearMap).symm)
    rw [ha0, map_zero] at h1
    exact sub_eq_zero.mp h1.symm
  surj := fun b => by
    obtain ⟨e, he⟩ := S.surj b
    exact ⟨(FLModule.pushoutRel S f).mkQ (0, e), he⟩
  exact := by
    ext q
    obtain ⟨⟨a', e⟩, rfl⟩ := Submodule.mkQ_surjective (FLModule.pushoutRel S f) q
    constructor
    · rintro ⟨a'₀, ha'₀⟩
      change S.π.toLinearMap e = 0
      change (FLModule.pushoutRel S f).mkQ (a'₀, (0 : E.Carrier)) =
        (FLModule.pushoutRel S f).mkQ (a', e) at ha'₀
      have hrel : (a'₀ - a', -e) ∈ FLModule.pushoutRel S f := by
        have h' : (a'₀, (0 : E.Carrier)) - (a', e) ∈ FLModule.pushoutRel S f :=
          (Submodule.Quotient.eq (FLModule.pushoutRel S f)).mp ha'₀
        simpa [Prod.mk_sub_mk] using h'
      rcases (FLModule.mem_pushoutRel S f _).mp hrel with ⟨a, ha⟩
      have he_eq : S.ι.toLinearMap a = e := by
        have := congrArg Prod.snd ha
        exact neg_inj.mp this
      rw [← he_eq]
      exact LinearMap.mem_ker.mp (S.exact ▸ ⟨a, rfl⟩)
    · intro hker
      change S.π.toLinearMap e = 0 at hker
      have he_range : e ∈ LinearMap.range S.ι.toLinearMap := S.exact.symm ▸ LinearMap.mem_ker.mpr hker
      rcases he_range with ⟨a, ha⟩
      refine ⟨a' + f.toLinearMap a, ?_⟩
      change (FLModule.pushoutRel S f).mkQ (a' + f.toLinearMap a, 0) =
        (FLModule.pushoutRel S f).mkQ (a', e)
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      refine (FLModule.mem_pushoutRel S f _).mpr ⟨a, ?_⟩
      apply Prod.ext
      · change f.toLinearMap a = a' + f.toLinearMap a - a'; abel
      · change -(S.ι.toLinearMap a) = 0 - e; rw [ha, zero_sub]
  strict_ι := fun i => by
    ext q
    constructor
    · rintro ⟨a', ha', rfl⟩
      exact ⟨⟨(a', 0), ⟨ha', Submodule.zero_mem _⟩, rfl⟩, ⟨a', rfl⟩⟩
    · rintro ⟨⟨⟨a'₁, e₁⟩, ⟨ha'₁, he₁⟩, hq₁⟩, ⟨a', hq₂⟩⟩
      have hrel : (a' - a'₁, -e₁) ∈ FLModule.pushoutRel S f := by
        have h : (FLModule.pushoutRel S f).mkQ (a', (0 : E.Carrier)) =
            (FLModule.pushoutRel S f).mkQ (a'₁, e₁) := hq₂.trans hq₁.symm
        have h' : (a', (0 : E.Carrier)) - (a'₁, e₁) ∈ FLModule.pushoutRel S f :=
          (Submodule.Quotient.eq (FLModule.pushoutRel S f)).mp h
        simpa [Prod.mk_sub_mk] using h'
      rcases (FLModule.mem_pushoutRel S f _).mp hrel with ⟨a, ha⟩
      have h1 : f.toLinearMap a = a' - a'₁ := congrArg Prod.fst ha
      have h2 : S.ι.toLinearMap a = e₁ := neg_inj.mp (congrArg Prod.snd ha)
      have ha_mem : e₁ ∈ E.fil i ⊓ LinearMap.range S.ι.toLinearMap := ⟨he₁, ⟨a, h2⟩⟩
      rw [← S.strict_ι i] at ha_mem
      rcases ha_mem with ⟨a₀, ha₀_fil, ha₀_eq⟩
      have ha_fil : a ∈ A.fil i := S.inj (h2.trans ha₀_eq.symm) ▸ ha₀_fil
      have ha'_fil : a' ∈ A'.fil i := by
        have : a' = a'₁ + f.toLinearMap a := by rw [h1]; abel
        rw [this]
        exact Submodule.add_mem _ ha'₁ (f.map_fil i ⟨a, ha_fil, rfl⟩)
      exact ⟨a', ha'_fil, hq₂⟩
  strict_π := fun i => by
    ext b
    constructor
    · rintro ⟨_, ⟨⟨a', e⟩, ⟨_, he⟩, rfl⟩, rfl⟩
      exact S.π.map_fil i ⟨e, he, rfl⟩
    · intro hb
      rw [← S.strict_π i] at hb
      rcases hb with ⟨e, he, rfl⟩
      exact ⟨(FLModule.pushoutRel S f).mkQ (0, e), ⟨(0, e), ⟨Submodule.zero_mem _, he⟩, rfl⟩, rfl⟩

/-- Commutativity of the pushout square: `pushoutInr ∘ S.ι = (pushout_strictShortExact).ι ∘ f`. -/
lemma FLModule.pushout_comm {A E B A' : FLModule R σ p}
    (S : FLModule.StrictShortExact A E B) (f : FLModule.Hom A A') :
    FLModule.Hom.comp (FLModule.pushoutInr S f) S.ι =
      FLModule.Hom.comp (FLModule.pushout_strictShortExact S f).ι f := by
  apply FLModule.Hom.ext
  intro a
  change (FLModule.pushoutRel S f).mkQ (0, S.ι.toLinearMap a) =
    (FLModule.pushoutRel S f).mkQ (f.toLinearMap a, 0)
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  refine (FLModule.mem_pushoutRel S f _).mpr ⟨-a, ?_⟩
  apply Prod.ext
  · change f.toLinearMap (-a) = 0 - f.toLinearMap a; rw [map_neg, zero_sub]
  · change -(S.ι.toLinearMap (-a)) = S.ι.toLinearMap a - 0; rw [map_neg, neg_neg, sub_zero]

/-- Compatibility of pushout projection: `(pushout_strictShortExact).π ∘ pushoutInr = S.π`. -/
lemma FLModule.pushout_π_inr {A E B A' : FLModule R σ p}
    (S : FLModule.StrictShortExact A E B) (f : FLModule.Hom A A') :
    FLModule.Hom.comp (FLModule.pushout_strictShortExact S f).π (FLModule.pushoutInr S f) = S.π :=
  FLModule.Hom.ext fun _ => rfl

/-- If `A'` and `E` are `p^n`-torsion, then so is `FLModule.pushout S f`. -/
lemma FLModule.pushout_pn_torsion {A E B A' : FLModule R σ p}
    (S : FLModule.StrictShortExact A E B) (f : FLModule.Hom A A') (n : ℕ)
    (hA' : ∀ a' : A'.Carrier, p ^ n • a' = 0) (hE : ∀ e : E.Carrier, p ^ n • e = 0)
    (z : (FLModule.pushout S f).Carrier) :
    p ^ n • z = 0 := by
  obtain ⟨⟨a', e⟩, rfl⟩ := Submodule.mkQ_surjective (FLModule.pushoutRel S f) z
  change p ^ n • (FLModule.pushoutRel S f).mkQ (a', e) = 0
  rw [← map_nsmul, Prod.smul_mk, hA' a', hE e]
  exact map_zero _

/-- A splitting `s : B → E` of `S : StrictShortExact A E B` yields a retraction `r : E → A` of `S.ι`. -/
def FLModule.StrictShortExact.retractionOfSplits {A E B : FLModule R σ p}
    (S : FLModule.StrictShortExact A E B)
    (s : FLModule.Hom B E) (hs : FLModule.Hom.comp S.π s = FLModule.Hom.id B) :
    { r : FLModule.Hom E A // FLModule.Hom.comp r S.ι = FLModule.Hom.id A } := by
  classical
  have hπs : ∀ b : B.Carrier, S.π.toLinearMap (s.toLinearMap b) = b := fun b =>
    congrArg (fun u : FLModule.Hom B B => u.toLinearMap b) hs
  have hker : ∀ e : E.Carrier, e - s.toLinearMap (S.π.toLinearMap e) ∈ LinearMap.range S.ι.toLinearMap := by
    intro e
    rw [S.exact, LinearMap.mem_ker, map_sub, hπs, sub_self]
  let eA : A.Carrier ≃ₗ[R] LinearMap.range S.ι.toLinearMap :=
    LinearEquiv.ofInjective S.ι.toLinearMap S.inj
  let rLin : E.Carrier →ₗ[R] A.Carrier :=
    { toFun := fun e => eA.symm ⟨e - s.toLinearMap (S.π.toLinearMap e), hker e⟩
      map_add' := fun x y => by
        apply S.inj
        have h1 : S.ι.toLinearMap (eA.symm ⟨x + y - s.toLinearMap (S.π.toLinearMap (x + y)), hker (x + y)⟩) =
            x + y - s.toLinearMap (S.π.toLinearMap (x + y)) := congrArg Subtype.val (eA.apply_symm_apply _)
        have h2 : S.ι.toLinearMap (eA.symm ⟨x - s.toLinearMap (S.π.toLinearMap x), hker x⟩) =
            x - s.toLinearMap (S.π.toLinearMap x) := congrArg Subtype.val (eA.apply_symm_apply _)
        have h3 : S.ι.toLinearMap (eA.symm ⟨y - s.toLinearMap (S.π.toLinearMap y), hker y⟩) =
            y - s.toLinearMap (S.π.toLinearMap y) := congrArg Subtype.val (eA.apply_symm_apply _)
        rw [h1, map_add S.ι.toLinearMap, h2, h3, map_add, map_add]; abel
      map_smul' := fun c x => by
        apply S.inj
        have h1 : S.ι.toLinearMap (eA.symm ⟨c • x - s.toLinearMap (S.π.toLinearMap (c • x)), hker (c • x)⟩) =
            c • x - s.toLinearMap (S.π.toLinearMap (c • x)) := congrArg Subtype.val (eA.apply_symm_apply _)
        have h2 : S.ι.toLinearMap (eA.symm ⟨x - s.toLinearMap (S.π.toLinearMap x), hker x⟩) =
            x - s.toLinearMap (S.π.toLinearMap x) := congrArg Subtype.val (eA.apply_symm_apply _)
        simp only [RingHom.id_apply]
        rw [h1, map_smul S.ι.toLinearMap, h2, map_smul, map_smul, smul_sub] }
  have hι_r : ∀ e : E.Carrier, S.ι.toLinearMap (rLin e) = e - s.toLinearMap (S.π.toLinearMap e) :=
    fun e => congrArg Subtype.val (eA.apply_symm_apply _)
  refine ⟨{
    toLinearMap := rLin
    map_fil := fun i => by
      rintro _ ⟨e, he, rfl⟩
      have hsub : e - s.toLinearMap (S.π.toLinearMap e) ∈ E.fil i ⊓ LinearMap.range S.ι.toLinearMap :=
        ⟨Submodule.sub_mem _ he (s.map_fil i ⟨S.π.toLinearMap e, S.π.map_fil i ⟨e, he, rfl⟩, rfl⟩),
         hker e⟩
      rw [← S.strict_ι i] at hsub
      rcases hsub with ⟨a, ha, hae⟩
      have hra : rLin e = a := S.inj ((hι_r e).trans hae.symm)
      rw [hra]
      exact ha
    comm_divFrob := fun i x => by
      apply S.inj
      rw [hι_r (E.divFrob i x), S.ι.comm_divFrob i ⟨rLin x.1, _⟩,
        S.π.comm_divFrob i x, s.comm_divFrob i ⟨S.π.toLinearMap x.1, S.π.map_fil i ⟨x.1, x.2, rfl⟩⟩,
        ← map_sub (E.divFrob i)]
      congr 1
      exact Subtype.ext (hι_r x.1).symm
  }, ?_⟩
  apply FLModule.Hom.ext
  intro a
  apply S.inj
  have hπι : S.π.toLinearMap (S.ι.toLinearMap a) = 0 :=
    LinearMap.mem_ker.mp (S.exact ▸ ⟨a, rfl⟩)
  change S.ι.toLinearMap (rLin (S.ι.toLinearMap a)) = S.ι.toLinearMap a
  rw [hι_r, hπι, map_zero, sub_zero]

end Pushout

/-! ### Section 2: Left-Propagation of Fullness and Dévissage Propagation of `Ext1Injective` -/

section FullnessAndExt1Propagation

variable {p : ℕ} [hp : ThePrime p]

/-- **Pushout / 5-Lemma Fullness Propagation on the Source:**
Given a strict short exact sequence `S : StrictShortExact A E B` of `p^n`-torsion FL modules
with `HasTorsionRankOneDevissage n B`, if `T_cris^*` is full on `(A, N)` and `(B, N)` and
`Ext1Injective n B N` holds, then `T_cris^*` is full on `(E, N)`. -/
theorem TcrisHom.full_of_strictShortExact_left (n : ℕ)
    {A E B N : FLModule.{0, 0} ℤ_[p] (RingHom.id ℤ_[p]) p}
    (hE_tors : ∀ e : E.Carrier, p ^ n • e = 0)
    (hN_tors : ∀ x : N.Carrier, p ^ n • x = 0)
    (S : FLModule.StrictShortExact A E B)
    (hB : FLModule.HasTorsionRankOneDevissage (p := p) n B)
    (hFullA : TcrisHom.IsFullOn (p := p) n A N)
    (hFullB : TcrisHom.IsFullOn (p := p) n B N)
    (hExt1 : TcrisHom.Ext1Injective (p := p) n B N) :
    TcrisHom.IsFullOn (p := p) n E N := by
  classical
  intro α hαG
  let P := AcrisModPeriodTarget (p := p) n
  obtain ⟨hSE_inj, hSE_exact, _⟩ :=
    TcrisHom.shortExact_acrisMod_of_torsionDevissage n hE_tors S hB
  -- Step 1: Restrict `α` along `T(S.ι)` to get `uA : Hom A N` with `T(uA) = T(S.ι) ∘ α`.
  let αA : TcrisHom N P →ₗ[ℤ_[p]] TcrisHom A P := (TcrisHom.mapLinearZp P S.ι).comp α
  have hαAG : TcrisHom.IsGaloisEquiv P αA := fun g f => by
    change TcrisHom.map P S.ι (α (TcrisHom.galAction N P g f)) = _
    rw [hαG g f, TcrisHom.map_galAction]
    rfl
  obtain ⟨uA, huA⟩ := hFullA αA hαAG
  -- Step 2: Form the pushout `E' = N ⊕_A E` and show `S' : 0 → N → E' → B → 0` is Galois-split.
  let E' := FLModule.pushout S uA
  let S' := FLModule.pushout_strictShortExact S uA
  let inr : FLModule.Hom E E' := FLModule.pushoutInr S uA
  have hE'_tors : ∀ z : E'.Carrier, p ^ n • z = 0 :=
    FLModule.pushout_pn_torsion S uA n hN_tors hE_tors
  have hcomm_po : FLModule.Hom.comp inr S.ι = FLModule.Hom.comp S'.ι uA :=
    FLModule.pushout_comm S uA
  have hπ_po : FLModule.Hom.comp S'.π inr = S.π := FLModule.pushout_π_inr S uA
  have hS'_exact : Set.range (TcrisHom.map P S'.π) =
      {h : TcrisHom E' P | TcrisHom.map P S'.ι h = 0} :=
    TcrisHom.range_eq_ker_of_strictShortExact P S'
  -- For every `h : TcrisHom E' P`, `T(inr) h - α (T(S'.ι) h)` lies in `ker T(S.ι) = range T(S.π)`.
  have hex_y : ∀ h : TcrisHom E' P,
      ∃ y : TcrisHom B P, TcrisHom.map P S.π y = TcrisHom.map P inr h - α (TcrisHom.map P S'.ι h) := by
    intro h
    have hker : TcrisHom.map P inr h - α (TcrisHom.map P S'.ι h) ∈ Set.range (TcrisHom.map P S.π) := by
      rw [hSE_exact]
      change TcrisHom.map P S.ι (TcrisHom.map P inr h - α (TcrisHom.map P S'.ι h)) = 0
      rw [map_sub, ← TcrisHom.map_comp, hcomm_po, TcrisHom.map_comp]
      have huA_h : TcrisHom.map P uA (TcrisHom.map P S'.ι h) =
          TcrisHom.map P S.ι (α (TcrisHom.map P S'.ι h)) :=
        congrArg (fun F => F (TcrisHom.map P S'.ι h)) huA
      rw [huA_h, sub_self]
    exact hker
  let τFun : TcrisHom E' P → TcrisHom B P := fun h => (hex_y h).choose
  have hτ_spec : ∀ h : TcrisHom E' P,
      TcrisHom.map P S.π (τFun h) = TcrisHom.map P inr h - α (TcrisHom.map P S'.ι h) :=
    fun h => (hex_y h).choose_spec
  let τ : TcrisHom E' P →ₗ[ℤ_[p]] TcrisHom B P :=
    { toFun := τFun
      map_add' := fun h₁ h₂ => by
        apply hSE_inj
        rw [map_add, hτ_spec, hτ_spec, hτ_spec, map_add, map_add, map_add]
        abel
      map_smul' := fun c h => by
        apply hSE_inj
        simp only [RingHom.id_apply]
        change TcrisHom.map P S.π (τFun (c • h)) = TcrisHom.mapLinearZp P S.π (c • τFun h)
        rw [map_smul]
        change TcrisHom.map P S.π (τFun (c • h)) = c • TcrisHom.map P S.π (τFun h)
        rw [hτ_spec, hτ_spec]
        change TcrisHom.mapLinearZp P inr (c • h) - α (TcrisHom.mapLinearZp P S'.ι (c • h)) =
          c • (TcrisHom.mapLinearZp P inr h - α (TcrisHom.mapLinearZp P S'.ι h))
        rw [map_smul, map_smul, map_smul, smul_sub] }
  have hτ_gal : TcrisHom.IsGaloisEquiv P τ := fun gamma h => by
    apply hSE_inj
    rw [TcrisHom.map_galAction]
    change TcrisHom.map P S.π (τFun (TcrisHom.galAction E' P gamma h)) =
      TcrisHom.galAction E P gamma (TcrisHom.map P S.π (τFun h))
    rw [hτ_spec, hτ_spec, TcrisHom.map_galAction, TcrisHom.map_galAction, hαG gamma]
    ext x
    change P.galAct gamma ((TcrisHom.map P inr h).toLinearMap x) +
        -(P.galAct gamma ((α (TcrisHom.map P S'.ι h)).toLinearMap x)) =
      P.galAct gamma ((TcrisHom.map P inr h).toLinearMap x +
        -((α (TcrisHom.map P S'.ι h)).toLinearMap x))
    rw [map_add, map_neg]
  have hτ_sec : ∀ f : TcrisHom B P, τ (TcrisHom.map P S'.π f) = f := fun f => by
    apply hSE_inj
    change TcrisHom.map P S.π (τFun (TcrisHom.map P S'.π f)) = TcrisHom.map P S.π f
    rw [hτ_spec, ← TcrisHom.map_comp, hπ_po]
    have h0 : TcrisHom.map P S'.ι (TcrisHom.map P S'.π f) = 0 := by
      have hmem : TcrisHom.map P S'.π f ∈ Set.range (TcrisHom.map P S'.π) := ⟨f, rfl⟩
      rw [hS'_exact] at hmem
      exact hmem
    rw [h0, map_zero, sub_zero]
  -- Step 3: Split `S'` in `FLModule` via `hExt1`, get retraction `r : E' → N`, set `u₁ = r ∘ inr`.
  obtain ⟨σ, hσ⟩ := hExt1 E' hE'_tors S' ⟨τ, hτ_gal, hτ_sec⟩
  obtain ⟨r, hr⟩ := S'.retractionOfSplits σ hσ
  let u₁ : FLModule.Hom E N := FLModule.Hom.comp r inr
  have hu₁_ι : FLModule.Hom.comp u₁ S.ι = uA := by
    apply FLModule.Hom.ext
    intro a
    have h1 := congrArg (fun u : FLModule.Hom A E' => r.toLinearMap (u.toLinearMap a)) hcomm_po
    have h2 := congrArg (fun u : FLModule.Hom N N => u.toLinearMap (uA.toLinearMap a)) hr
    exact h1.trans h2
  -- Step 4: `β = α - T(u₁)` lands in `ker T(S.ι) = range T(S.π)`, so factors through `γ : T(N) → T(B)`.
  let β : TcrisHom N P →ₗ[ℤ_[p]] TcrisHom E P := α - TcrisHom.mapLinearZp P u₁
  have hex_γ : ∀ g : TcrisHom N P, ∃ y : TcrisHom B P, TcrisHom.map P S.π y = β g := by
    intro g
    have hker : β g ∈ Set.range (TcrisHom.map P S.π) := by
      rw [hSE_exact]
      change TcrisHom.map P S.ι (α g - TcrisHom.map P u₁ g) = 0
      rw [map_sub, ← TcrisHom.map_comp, hu₁_ι]
      have huA_g : TcrisHom.map P uA g = TcrisHom.map P S.ι (α g) := congrArg (fun F => F g) huA
      rw [huA_g, sub_self]
    exact hker
  let γFun : TcrisHom N P → TcrisHom B P := fun g => (hex_γ g).choose
  have hγ_spec : ∀ g : TcrisHom N P, TcrisHom.map P S.π (γFun g) = β g :=
    fun g => (hex_γ g).choose_spec
  let γ : TcrisHom N P →ₗ[ℤ_[p]] TcrisHom B P :=
    { toFun := γFun
      map_add' := fun g₁ g₂ => by
        apply hSE_inj
        rw [map_add, hγ_spec, hγ_spec, hγ_spec, map_add]
      map_smul' := fun c g => by
        apply hSE_inj
        simp only [RingHom.id_apply]
        change TcrisHom.map P S.π (γFun (c • g)) = TcrisHom.mapLinearZp P S.π (c • γFun g)
        rw [map_smul]
        change TcrisHom.map P S.π (γFun (c • g)) = c • TcrisHom.map P S.π (γFun g)
        rw [hγ_spec, hγ_spec, map_smul] }
  have hγG : TcrisHom.IsGaloisEquiv P γ := fun gamma g => by
    apply hSE_inj
    rw [TcrisHom.map_galAction]
    change TcrisHom.map P S.π (γFun (TcrisHom.galAction N P gamma g)) =
      TcrisHom.galAction E P gamma (TcrisHom.map P S.π (γFun g))
    rw [hγ_spec, hγ_spec]
    change α (TcrisHom.galAction N P gamma g) - TcrisHom.map P u₁ (TcrisHom.galAction N P gamma g) =
      TcrisHom.galAction E P gamma (α g - TcrisHom.map P u₁ g)
    rw [hαG gamma g, TcrisHom.map_galAction]
    ext x
    change P.galAct gamma ((α g).toLinearMap x) + -(P.galAct gamma ((TcrisHom.map P u₁ g).toLinearMap x)) =
      P.galAct gamma ((α g).toLinearMap x + -((TcrisHom.map P u₁ g).toLinearMap x))
    rw [map_add, map_neg]
  obtain ⟨uB, huB⟩ := hFullB γ hγG
  refine ⟨FLModule.Hom.add u₁ (FLModule.Hom.comp uB S.π), ?_⟩
  apply LinearMap.ext
  intro g
  change TcrisHom.map P (FLModule.Hom.add u₁ (FLModule.Hom.comp uB S.π)) g = α g
  rw [TcrisHom.map_add_hom, TcrisHom.map_comp P uB S.π g]
  have huB_g : TcrisHom.map P uB g = γ g := congrArg (fun F => F g) huB
  rw [huB_g, show TcrisHom.map P S.π (γ g) = β g from hγ_spec g]
  change TcrisHom.map P u₁ g + (α g - TcrisHom.map P u₁ g) = α g
  abel

/-- Transport `IsFullOn` along isomorphisms on both arguments. -/
lemma TcrisHom.isFullOn_of_iso (n : ℕ)
    {M M' N N' : FLModule.{0, 0} ℤ_[p] (RingHom.id ℤ_[p]) p}
    (eM : FLModule.Iso M M') (eN : FLModule.Iso N N')
    (hFull : TcrisHom.IsFullOn (p := p) n M' N') :
    TcrisHom.IsFullOn (p := p) n M N := by
  intro α hαG
  let P := AcrisModPeriodTarget (p := p) n
  let α' : TcrisHom N' P →ₗ[ℤ_[p]] TcrisHom M' P :=
    (TcrisHom.mapLinearZp P eM.inv).comp (α.comp (TcrisHom.mapLinearZp P eN.hom))
  have hα'G : TcrisHom.IsGaloisEquiv P α' := fun g f => by
    change TcrisHom.map P eM.inv (α (TcrisHom.map P eN.hom (TcrisHom.galAction N' P g f))) = _
    rw [TcrisHom.map_galAction, hαG g, TcrisHom.map_galAction]
    rfl
  obtain ⟨u', hu'⟩ := hFull α' hα'G
  refine ⟨FLModule.Hom.comp eN.inv (FLModule.Hom.comp u' eM.hom), ?_⟩
  apply LinearMap.ext
  intro f
  change TcrisHom.map P (FLModule.Hom.comp eN.inv (FLModule.Hom.comp u' eM.hom)) f = α f
  rw [TcrisHom.map_comp, TcrisHom.map_comp]
  have hu'_f : TcrisHom.map P u' (TcrisHom.map P eN.inv f) =
      TcrisHom.map P eM.inv (α (TcrisHom.map P eN.hom (TcrisHom.map P eN.inv f))) :=
    congrArg (fun F => F (TcrisHom.map P eN.inv f)) hu'
  rw [hu'_f, ← TcrisHom.map_comp, eM.inv_hom, ← TcrisHom.map_comp, eN.inv_hom]
  ext x
  rfl

/-- Transport `Ext1Injective` along isomorphisms on both arguments. -/
lemma TcrisHom.ext1Injective_of_iso (n : ℕ)
    {M M' A A' : FLModule.{0, 0} ℤ_[p] (RingHom.id ℤ_[p]) p}
    (eM : FLModule.Iso M M') (eA : FLModule.Iso A A')
    (hExt : TcrisHom.Ext1Injective (p := p) n M' A') :
    TcrisHom.Ext1Injective (p := p) n M A := by
  intro E hE S ⟨τ, hτG, hτ_sec⟩
  let P := AcrisModPeriodTarget (p := p) n
  let eA_symm : FLModule.Iso A' A := ⟨eA.inv, eA.hom, eA.inv_hom, eA.hom_inv⟩
  let S' : FLModule.StrictShortExact A' E M' := (S.compIsoLeft eA_symm).compIsoRight eM
  let τ' : TcrisHom E P →ₗ[ℤ_[p]] TcrisHom M' P := (TcrisHom.mapLinearZp P eM.inv).comp τ
  have hτ'G : TcrisHom.IsGaloisEquiv P τ' := fun g f => by
    change TcrisHom.map P eM.inv (τ (TcrisHom.galAction E P g f)) = _
    rw [hτG g f, TcrisHom.map_galAction]
    rfl
  have hτ'_sec : ∀ f : TcrisHom M' P, τ' (TcrisHom.map P S'.π f) = f := fun f => by
    change TcrisHom.map P eM.inv (τ (TcrisHom.map P (FLModule.Hom.comp eM.hom S.π) f)) = f
    rw [TcrisHom.map_comp, hτ_sec, ← TcrisHom.map_comp, eM.hom_inv]
    ext x; rfl
  obtain ⟨σ', hσ'⟩ := hExt E hE S' ⟨τ', hτ'G, hτ'_sec⟩
  refine ⟨FLModule.Hom.comp σ' eM.hom, ?_⟩
  apply FLModule.Hom.ext
  intro x
  have h1 := congrArg (fun u : FLModule.Hom M' M' => eM.inv.toLinearMap (u.toLinearMap (eM.hom.toLinearMap x))) hσ'
  have h2 := congrArg (fun u : FLModule.Hom M M => u.toLinearMap (S.π.toLinearMap (σ'.toLinearMap (eM.hom.toLinearMap x)))) eM.inv_hom
  have h3 := congrArg (fun u : FLModule.Hom M M => u.toLinearMap x) eM.inv_hom
  exact h2.symm.trans (h1.trans h3)

/-- `IsFullOn` holds trivially when the source is `Subsingleton`. -/
lemma TcrisHom.isFullOn_of_subsingleton_left (n : ℕ)
    {M N : FLModule.{0, 0} ℤ_[p] (RingHom.id ℤ_[p]) p}
    (hM : Subsingleton M.Carrier) :
    TcrisHom.IsFullOn (p := p) n M N := by
  intro α _
  refine ⟨FLModule.Hom.zero M N, ?_⟩
  apply LinearMap.ext
  intro f
  ext x
  have hx : x = 0 := hM.elim x 0
  rw [hx, map_zero, map_zero]

/-- `IsFullOn` holds trivially when the target is `Subsingleton`. -/
lemma TcrisHom.isFullOn_of_subsingleton_right (n : ℕ)
    {M N : FLModule.{0, 0} ℤ_[p] (RingHom.id ℤ_[p]) p}
    (hN : Subsingleton N.Carrier) :
    TcrisHom.IsFullOn (p := p) n M N := by
  intro α _
  refine ⟨FLModule.Hom.zero M N, ?_⟩
  apply LinearMap.ext
  intro f
  have hf : f = 0 := by
    ext y
    have hy : y = 0 := hN.elim y 0
    rw [hy, map_zero]; rfl
  rw [hf, map_zero, map_zero]

/-- `Ext1Injective` holds trivially when the quotient is `Subsingleton`. -/
lemma TcrisHom.ext1Injective_of_subsingleton_left (n : ℕ)
    {M A : FLModule.{0, 0} ℤ_[p] (RingHom.id ℤ_[p]) p}
    (hM : Subsingleton M.Carrier) :
    TcrisHom.Ext1Injective (p := p) n M A := by
  intro E _ S _
  refine ⟨FLModule.Hom.zero M E, FLModule.Hom.ext fun x => hM.elim _ _⟩

/-- `Ext1Injective` holds trivially when the submodule is `Subsingleton`. -/
lemma TcrisHom.ext1Injective_of_subsingleton_right (n : ℕ)
    {M A : FLModule.{0, 0} ℤ_[p] (RingHom.id ℤ_[p]) p}
    (hA : Subsingleton A.Carrier) :
    TcrisHom.Ext1Injective (p := p) n M A := by
  classical
  intro E _ S _
  have hπ_inj : Function.Injective S.π.toLinearMap := by
    intro e₁ e₂ h
    have hker : e₁ - e₂ ∈ LinearMap.range S.ι.toLinearMap :=
      S.exact.symm ▸ LinearMap.mem_ker.mpr (by rw [map_sub, h, sub_self])
    rcases hker with ⟨a, ha⟩
    have ha0 : a = 0 := hA.elim a 0
    rw [ha0, map_zero] at ha
    exact sub_eq_zero.mp ha.symm
  let eEquiv : E.Carrier ≃ₗ[ℤ_[p]] M.Carrier := LinearEquiv.ofBijective S.π.toLinearMap ⟨hπ_inj, S.surj⟩
  refine ⟨{
    toLinearMap := eEquiv.symm.toLinearMap
    map_fil := fun i => by
      rintro _ ⟨m, hm, rfl⟩
      rw [← S.strict_π i] at hm
      rcases hm with ⟨e, he, rfl⟩
      have heq : eEquiv.symm (S.π.toLinearMap e) = e := eEquiv.symm_apply_apply e
      change eEquiv.symm (S.π.toLinearMap e) ∈ E.fil i
      rw [heq]
      exact he
    comm_divFrob := fun i x => by
      have hπ_symm : ∀ m : M.Carrier, S.π.toLinearMap (eEquiv.symm m) = m :=
        fun m => eEquiv.apply_symm_apply m
      apply hπ_inj
      change S.π.toLinearMap (eEquiv.symm (M.divFrob i x)) =
        S.π.toLinearMap (E.divFrob i ⟨eEquiv.symm x.1, _⟩)
      rw [hπ_symm, S.π.comm_divFrob]
      congr 1
      exact Subtype.ext (hπ_symm x.1).symm
  }, FLModule.Hom.ext fun x => eEquiv.apply_symm_apply x⟩

set_option maxHeartbeats 600000 in
/-- **Dévissage propagation of `Ext1Injective` in the first variable (quotient):**
Given `SM : StrictShortExact M₁ M M₂` with `HasTorsionRankOneDevissage n M₁` and
`HasTorsionRankOneDevissage n M₂`, if `IsFullOn n M₁ A`, `Ext1Injective n M₁ A`, and
`Ext1Injective n M₂ A`, then `Ext1Injective n M A`. -/
theorem TcrisHom.ext1Injective_of_strictShortExact_left (n : ℕ)
    {M₁ M M₂ A : FLModule.{0, 0} ℤ_[p] (RingHom.id ℤ_[p]) p}
    (SM : FLModule.StrictShortExact M₁ M M₂)
    (hM₁ : FLModule.HasTorsionRankOneDevissage (p := p) n M₁)
    (hM₂ : FLModule.HasTorsionRankOneDevissage (p := p) n M₂)
    (hFull₁ : TcrisHom.IsFullOn (p := p) n M₁ A)
    (hExt₁ : TcrisHom.Ext1Injective (p := p) n M₁ A)
    (hExt₂ : TcrisHom.Ext1Injective (p := p) n M₂ A) :
    TcrisHom.Ext1Injective (p := p) n M A := by
  classical
  intro E hE S ⟨τ, hτG, hτ_sec⟩
  let P := AcrisModPeriodTarget (p := p) n
  have hM : FLModule.HasTorsionRankOneDevissage (p := p) n M :=
    FLModule.HasTorsionRankOneDevissage.ext SM hM₁ hM₂
  have hM_tors : ∀ m : M.Carrier, p ^ n • m = 0 := fun m => by
    obtain ⟨e, rfl⟩ := S.surj m; rw [← map_nsmul, hE e, map_zero]
  have hM₁_tors : ∀ m₁ : M₁.Carrier, p ^ n • m₁ = 0 := fun m₁ => by
    apply SM.inj; rw [map_nsmul, map_zero, hM_tors]
  obtain ⟨hS_inj, hS_exact, hS_surj⟩ :=
    TcrisHom.shortExact_acrisMod_of_torsionDevissage n hE S hM
  obtain ⟨hSM_inj, hSM_exact, _⟩ :=
    TcrisHom.shortExact_acrisMod_of_torsionDevissage n hM_tors SM hM₂
  -- Step 1: Pull back `S` along `SM.ι` and show `S₁ : 0 → A → E₁ → M₁ → 0` is Galois-split.
  let E₁ := FLModule.pullback S SM.ι
  let S₁ := FLModule.pullback_strictShortExact S SM.ι
  let fst : FLModule.Hom E₁ E := FLModule.pullbackFst S SM.ι
  have hE₁_tors : ∀ z : E₁.Carrier, p ^ n • z = 0 := fun z =>
    Subtype.ext (Prod.ext (hE z.1.1) (hM₁_tors z.1.2))
  have hcomm_pb : FLModule.Hom.comp S.π fst = FLModule.Hom.comp SM.ι S₁.π :=
    FLModule.pullback_comm S SM.ι
  have hι_pb : FLModule.Hom.comp fst S₁.ι = S.ι := FLModule.Hom.ext fun _ => rfl
  have hS₁_inj : Function.Injective (TcrisHom.map P S₁.π) :=
    TcrisHom.map_injective_of_strictShortExact P S₁
  have hS₁_exact : Set.range (TcrisHom.map P S₁.π) =
      {h : TcrisHom E₁ P | TcrisHom.map P S₁.ι h = 0} :=
    TcrisHom.range_eq_ker_of_strictShortExact P S₁
  have hex_gy : ∀ h : TcrisHom E₁ P,
      ∃ (g : TcrisHom E P) (y : TcrisHom M₁ P),
        TcrisHom.map P S.ι g = TcrisHom.map P S₁.ι h ∧
        TcrisHom.map P S₁.π y = h - TcrisHom.map P fst g := by
    intro h
    obtain ⟨g, hg⟩ := hS_surj (TcrisHom.map P S₁.ι h)
    have hker : h - TcrisHom.map P fst g ∈ Set.range (TcrisHom.map P S₁.π) := by
      rw [hS₁_exact]
      change TcrisHom.map P S₁.ι (h - TcrisHom.map P fst g) = 0
      rw [map_sub, ← TcrisHom.map_comp, hι_pb, hg, sub_self]
    rcases hker with ⟨y, hy⟩
    exact ⟨g, y, hg, hy⟩
  have hwell_gy : ∀ {h : TcrisHom E₁ P} {g₁ g₂ : TcrisHom E P} {y₁ y₂ : TcrisHom M₁ P},
      TcrisHom.map P S.ι g₁ = TcrisHom.map P S₁.ι h →
      TcrisHom.map P S₁.π y₁ = h - TcrisHom.map P fst g₁ →
      TcrisHom.map P S.ι g₂ = TcrisHom.map P S₁.ι h →
      TcrisHom.map P S₁.π y₂ = h - TcrisHom.map P fst g₂ →
      y₁ + TcrisHom.map P SM.ι (τ g₁) = y₂ + TcrisHom.map P SM.ι (τ g₂) := by
    intro h g₁ g₂ y₁ y₂ hg₁ hy₁ hg₂ hy₂
    have hdiff_ker : g₁ - g₂ ∈ Set.range (TcrisHom.map P S.π) := by
      rw [hS_exact]
      change TcrisHom.map P S.ι (g₁ - g₂) = 0
      rw [map_sub, hg₁, hg₂, sub_self]
    rcases hdiff_ker with ⟨z, hz⟩
    have hy_diff : y₂ - y₁ = TcrisHom.map P SM.ι (τ (g₁ - g₂)) := by
      apply hS₁_inj
      rw [map_sub, hy₂, hy₁, ← hz, hτ_sec z]
      have h1 : (h - TcrisHom.map P fst g₂) - (h - TcrisHom.map P fst g₁) =
          TcrisHom.map P fst (g₁ - g₂) := by rw [map_sub]; abel
      rw [h1, ← hz, ← TcrisHom.map_comp, hcomm_pb, TcrisHom.map_comp]
    rw [map_sub, map_sub] at hy_diff
    have h0 : (y₁ + TcrisHom.map P SM.ι (τ g₁)) - (y₂ + TcrisHom.map P SM.ι (τ g₂)) = 0 := by
      calc (y₁ + TcrisHom.map P SM.ι (τ g₁)) - (y₂ + TcrisHom.map P SM.ι (τ g₂))
          = (TcrisHom.map P SM.ι (τ g₁) - TcrisHom.map P SM.ι (τ g₂)) - (y₂ - y₁) := by abel
        _ = 0 := by rw [hy_diff, sub_self]
    exact sub_eq_zero.mp h0
  let τ₁Fun : TcrisHom E₁ P → TcrisHom M₁ P := fun h =>
    let ex := hex_gy h
    ex.choose_spec.choose + TcrisHom.map P SM.ι (τ ex.choose)
  have hτ₁_val : ∀ {h : TcrisHom E₁ P} {g : TcrisHom E P} {y : TcrisHom M₁ P},
      TcrisHom.map P S.ι g = TcrisHom.map P S₁.ι h →
      TcrisHom.map P S₁.π y = h - TcrisHom.map P fst g →
      τ₁Fun h = y + TcrisHom.map P SM.ι (τ g) := fun hg hy =>
    hwell_gy (hex_gy _).choose_spec.choose_spec.1 (hex_gy _).choose_spec.choose_spec.2 hg hy
  let τ₁ : TcrisHom E₁ P →ₗ[ℤ_[p]] TcrisHom M₁ P :=
    { toFun := τ₁Fun
      map_add' := fun h₁ h₂ => by
        obtain ⟨g₁, y₁, hg₁, hy₁⟩ := hex_gy h₁
        obtain ⟨g₂, y₂, hg₂, hy₂⟩ := hex_gy h₂
        rw [hτ₁_val hg₁ hy₁, hτ₁_val hg₂ hy₂]
        have hg₁₂ : TcrisHom.map P S.ι (g₁ + g₂) = TcrisHom.map P S₁.ι (h₁ + h₂) := by
          rw [map_add, map_add, hg₁, hg₂]
        have hy₁₂ : TcrisHom.map P S₁.π (y₁ + y₂) = (h₁ + h₂) - TcrisHom.map P fst (g₁ + g₂) := by
          rw [map_add, map_add, hy₁, hy₂]; abel
        rw [hτ₁_val hg₁₂ hy₁₂, map_add, map_add]; abel
      map_smul' := fun c h => by
        obtain ⟨g, y, hg, hy⟩ := hex_gy h
        rw [hτ₁_val hg hy]
        have hgc : TcrisHom.map P S.ι (c • g) = TcrisHom.map P S₁.ι (c • h) := by
          change TcrisHom.mapLinearZp P S.ι (c • g) = TcrisHom.mapLinearZp P S₁.ι (c • h)
          rw [map_smul, map_smul]; exact congrArg (c • ·) hg
        have hyc : TcrisHom.map P S₁.π (c • y) = c • h - TcrisHom.map P fst (c • g) := by
          change TcrisHom.mapLinearZp P S₁.π (c • y) = c • h - TcrisHom.mapLinearZp P fst (c • g)
          rw [map_smul, map_smul, ← smul_sub]
          exact congrArg (c • ·) hy
        simp only [RingHom.id_apply]
        rw [hτ₁_val hgc hyc, map_smul]
        change c • y + TcrisHom.mapLinearZp P SM.ι (c • τ g) = c • (y + TcrisHom.map P SM.ι (τ g))
        rw [map_smul, smul_add]; rfl }
  have hτ₁_gal : TcrisHom.IsGaloisEquiv P τ₁ := fun gamma h => by
    obtain ⟨g, y, hg, hy⟩ := hex_gy h
    have hgg : TcrisHom.map P S.ι (TcrisHom.galAction E P gamma g) =
        TcrisHom.map P S₁.ι (TcrisHom.galAction E₁ P gamma h) := by
      rw [TcrisHom.map_galAction, TcrisHom.map_galAction, hg]
    have hyg : TcrisHom.map P S₁.π (TcrisHom.galAction M₁ P gamma y) =
        TcrisHom.galAction E₁ P gamma h - TcrisHom.map P fst (TcrisHom.galAction E P gamma g) := by
      rw [TcrisHom.map_galAction, TcrisHom.map_galAction, hy]
      ext x
      change P.galAct gamma (h.toLinearMap x + -((TcrisHom.map P fst g).toLinearMap x)) =
        P.galAct gamma (h.toLinearMap x) + -(P.galAct gamma ((TcrisHom.map P fst g).toLinearMap x))
      rw [map_add, map_neg]
    change τ₁Fun (TcrisHom.galAction E₁ P gamma h) = TcrisHom.galAction M₁ P gamma (τ₁Fun h)
    rw [hτ₁_val hgg hyg, hτ₁_val hg hy, hτG gamma g, TcrisHom.map_galAction]
    ext x; exact (map_add (P.galAct gamma) _ _).symm
  have hτ₁_sec : ∀ f : TcrisHom M₁ P, τ₁ (TcrisHom.map P S₁.π f) = f := fun f => by
    have hg0 : TcrisHom.map P S.ι (0 : TcrisHom E P) = TcrisHom.map P S₁.ι (TcrisHom.map P S₁.π f) := by
      rw [map_zero]
      have hmem : TcrisHom.map P S₁.π f ∈ Set.range (TcrisHom.map P S₁.π) := ⟨f, rfl⟩
      rw [hS₁_exact] at hmem; exact hmem.symm
    have hy0 : TcrisHom.map P S₁.π f = TcrisHom.map P S₁.π f - TcrisHom.map P fst 0 := by
      rw [map_zero, sub_zero]
    change τ₁Fun (TcrisHom.map P S₁.π f) = f
    rw [hτ₁_val hg0 hy0, map_zero, map_zero, add_zero]
  -- Step 2: Split `S₁` to get `j₁ : M₁ → E`, and adjust `j₁` using `hFull₁` so `T(j₁') = T(SM.ι) ∘ τ`.
  obtain ⟨σ₁, hσ₁⟩ := hExt₁ E₁ hE₁_tors S₁ ⟨τ₁, hτ₁_gal, hτ₁_sec⟩
  let j₁ : FLModule.Hom M₁ E := FLModule.Hom.comp fst σ₁
  have hπj₁ : FLModule.Hom.comp S.π j₁ = SM.ι := by
    apply FLModule.Hom.ext
    intro m₁
    have h1 := congrArg (fun u : FLModule.Hom E₁ M => u.toLinearMap (σ₁.toLinearMap m₁)) hcomm_pb
    have h2 := congrArg (fun u : FLModule.Hom M₁ M₁ => u.toLinearMap m₁) hσ₁
    exact h1.trans (congrArg SM.ι.toLinearMap h2)
  let diff : TcrisHom E P →ₗ[ℤ_[p]] TcrisHom M₁ P :=
    (TcrisHom.mapLinearZp P SM.ι).comp τ - TcrisHom.mapLinearZp P j₁
  have hdiff_π : ∀ z : TcrisHom M P, diff (TcrisHom.map P S.π z) = 0 := fun z => by
    change TcrisHom.map P SM.ι (τ (TcrisHom.map P S.π z)) -
      TcrisHom.map P j₁ (TcrisHom.map P S.π z) = 0
    rw [hτ_sec z, ← TcrisHom.map_comp, hπj₁, sub_self]
  let δFun : TcrisHom A P → TcrisHom M₁ P := fun f => diff (hS_surj f).choose
  have hδ_val : ∀ {f : TcrisHom A P} {g : TcrisHom E P},
      TcrisHom.map P S.ι g = f → δFun f = diff g := by
    intro f g hg
    have hker : (hS_surj f).choose - g ∈ Set.range (TcrisHom.map P S.π) := by
      rw [hS_exact]
      change TcrisHom.map P S.ι ((hS_surj f).choose - g) = 0
      rw [map_sub, (hS_surj f).choose_spec, hg, sub_self]
    rcases hker with ⟨z, hz⟩
    have h0 : diff (hS_surj f).choose - diff g = 0 := by rw [← map_sub, ← hz, hdiff_π z]
    exact sub_eq_zero.mp h0
  let δ : TcrisHom A P →ₗ[ℤ_[p]] TcrisHom M₁ P :=
    { toFun := δFun
      map_add' := fun f₁ f₂ => by
        obtain ⟨g₁, hg₁⟩ := hS_surj f₁
        obtain ⟨g₂, hg₂⟩ := hS_surj f₂
        rw [hδ_val hg₁, hδ_val hg₂, hδ_val (by rw [map_add, hg₁, hg₂] : TcrisHom.map P S.ι (g₁ + g₂) = f₁ + f₂), map_add]
      map_smul' := fun c f => by
        obtain ⟨g, hg⟩ := hS_surj f
        have hcg : TcrisHom.map P S.ι (c • g) = c • f := by
          change TcrisHom.mapLinearZp P S.ι (c • g) = c • f
          rw [map_smul]; exact congrArg (c • ·) hg
        simp only [RingHom.id_apply]
        rw [hδ_val hg, hδ_val hcg, map_smul] }
  have hδG : TcrisHom.IsGaloisEquiv P δ := fun gamma f => by
    obtain ⟨g, hg⟩ := hS_surj f
    have hgg : TcrisHom.map P S.ι (TcrisHom.galAction E P gamma g) = TcrisHom.galAction A P gamma f := by
      rw [TcrisHom.map_galAction, hg]
    change δFun (TcrisHom.galAction A P gamma f) = TcrisHom.galAction M₁ P gamma (δFun f)
    rw [hδ_val hgg, hδ_val hg]
    change TcrisHom.map P SM.ι (τ (TcrisHom.galAction E P gamma g)) -
        TcrisHom.map P j₁ (TcrisHom.galAction E P gamma g) =
      TcrisHom.galAction M₁ P gamma (TcrisHom.map P SM.ι (τ g) - TcrisHom.map P j₁ g)
    rw [hτG gamma g, TcrisHom.map_galAction, TcrisHom.map_galAction]
    ext x
    change P.galAct gamma ((TcrisHom.map P SM.ι (τ g)).toLinearMap x) +
        -(P.galAct gamma ((TcrisHom.map P j₁ g).toLinearMap x)) =
      P.galAct gamma ((TcrisHom.map P SM.ι (τ g)).toLinearMap x + -((TcrisHom.map P j₁ g).toLinearMap x))
    rw [map_add, map_neg]
  obtain ⟨u, hu⟩ := hFull₁ δ hδG
  let j₁' : FLModule.Hom M₁ E := FLModule.Hom.add j₁ (FLModule.Hom.comp S.ι u)
  have hπj₁' : FLModule.Hom.comp S.π j₁' = SM.ι := by
    apply FLModule.Hom.ext
    intro m₁
    change S.π.toLinearMap (j₁.toLinearMap m₁ + S.ι.toLinearMap (u.toLinearMap m₁)) = SM.ι.toLinearMap m₁
    have hπι : S.π.toLinearMap (S.ι.toLinearMap (u.toLinearMap m₁)) = 0 :=
      LinearMap.mem_ker.mp (S.exact ▸ ⟨u.toLinearMap m₁, rfl⟩)
    rw [map_add, hπι, add_zero]
    exact congrArg (fun v : FLModule.Hom M₁ M => v.toLinearMap m₁) hπj₁
  have hTj₁' : ∀ g : TcrisHom E P, TcrisHom.map P j₁' g = TcrisHom.map P SM.ι (τ g) := fun g => by
    rw [TcrisHom.map_add_hom, TcrisHom.map_comp P S.ι u g]
    have hu_g : TcrisHom.map P u (TcrisHom.map P S.ι g) = δ (TcrisHom.map P S.ι g) :=
      congrArg (fun F => F (TcrisHom.map P S.ι g)) hu
    rw [hu_g, show δ (TcrisHom.map P S.ι g) = diff g from hδ_val rfl]
    change TcrisHom.map P j₁ g + (TcrisHom.map P SM.ι (τ g) - TcrisHom.map P j₁ g) = _
    abel
  -- Step 3: Form `E₂ = cokerOfStrict j₁'` and `S₂ : 0 → A → E₂ → M₂ → 0`.
  have hj₁'_strict : ∀ i : ℕ, Submodule.map j₁'.toLinearMap (M₁.fil i) =
      E.fil i ⊓ LinearMap.range j₁'.toLinearMap := by
    intro i
    apply le_antisymm
    · exact le_inf (j₁'.map_fil i) (fun _ ⟨m₁, _, h⟩ => ⟨m₁, h⟩)
    · rintro _ ⟨he, ⟨m₁, rfl⟩⟩
      have hm : SM.ι.toLinearMap m₁ ∈ M.fil i ⊓ LinearMap.range SM.ι.toLinearMap := by
        refine ⟨?_, ⟨m₁, rfl⟩⟩
        have h1 : S.π.toLinearMap (j₁'.toLinearMap m₁) = SM.ι.toLinearMap m₁ :=
          congrArg (fun v : FLModule.Hom M₁ M => v.toLinearMap m₁) hπj₁'
        rw [← h1]
        exact S.π.map_fil i ⟨j₁'.toLinearMap m₁, he, rfl⟩
      rw [← SM.strict_ι i] at hm
      rcases hm with ⟨m₁', hm₁'_fil, hm₁'_eq⟩
      exact ⟨m₁, SM.inj hm₁'_eq ▸ hm₁'_fil, rfl⟩
  let E₂ := FLModule.cokerOfStrict j₁' hj₁'_strict
  let qHom : FLModule.Hom E E₂ := (FLModule.range_coker_strictShortExact j₁' hj₁'_strict).π
  have hE₂_tors : ∀ z : E₂.Carrier, p ^ n • z = 0 := fun z => by
    obtain ⟨e, rfl⟩ := Submodule.mkQ_surjective (LinearMap.range j₁'.toLinearMap) z
    change p ^ n • (LinearMap.range j₁'.toLinearMap).mkQ e = 0
    rw [← map_nsmul, hE e, map_zero]
  let π₂Lin : E₂.Carrier →ₗ[ℤ_[p]] M₂.Carrier :=
    Submodule.liftQ (LinearMap.range j₁'.toLinearMap) (SM.π.toLinearMap.comp S.π.toLinearMap) (by
      rintro _ ⟨m₁, rfl⟩
      rw [LinearMap.mem_ker, LinearMap.comp_apply]
      have h1 : S.π.toLinearMap (j₁'.toLinearMap m₁) = SM.ι.toLinearMap m₁ :=
        congrArg (fun v : FLModule.Hom M₁ M => v.toLinearMap m₁) hπj₁'
      rw [h1]
      exact LinearMap.mem_ker.mp (SM.exact ▸ ⟨m₁, rfl⟩))
  let π₂ : FLModule.Hom E₂ M₂ :=
    { toLinearMap := π₂Lin
      map_fil := fun i => by
        rintro _ ⟨_, ⟨e, he, rfl⟩, rfl⟩
        exact SM.π.map_fil i ⟨S.π.toLinearMap e, S.π.map_fil i ⟨e, he, rfl⟩, rfl⟩
      comm_divFrob := fun i y => by
        let e : E.Carrier := y.2.choose
        have he : e ∈ E.fil i := y.2.choose_spec.1
        have he_eq : (LinearMap.range j₁'.toLinearMap).mkQ e = y.1 := y.2.choose_spec.2
        change SM.π.toLinearMap (S.π.toLinearMap (E.divFrob i ⟨e, he⟩)) =
          M₂.divFrob i ⟨π₂Lin y.1, _⟩
        rw [S.π.comm_divFrob i ⟨e, he⟩, SM.π.comm_divFrob i ⟨S.π.toLinearMap e, S.π.map_fil i ⟨e, he, rfl⟩⟩]
        congr 1
        apply Subtype.ext
        exact congrArg π₂Lin he_eq }
  let S₂ : FLModule.StrictShortExact A E₂ M₂ :=
    { ι := FLModule.Hom.comp qHom S.ι
      π := π₂
      inj := fun a₁ a₂ h => by
        change (LinearMap.range j₁'.toLinearMap).mkQ (S.ι.toLinearMap a₁) =
          (LinearMap.range j₁'.toLinearMap).mkQ (S.ι.toLinearMap a₂) at h
        have hsub : S.ι.toLinearMap (a₁ - a₂) ∈ LinearMap.range j₁'.toLinearMap := by
          rw [map_sub]; exact (Submodule.Quotient.eq _).mp h
        rcases hsub with ⟨m₁, hm₁⟩
        have hm₁0 : m₁ = 0 := by
          apply SM.inj
          rw [map_zero]
          have h1 : S.π.toLinearMap (j₁'.toLinearMap m₁) = SM.ι.toLinearMap m₁ :=
            congrArg (fun v : FLModule.Hom M₁ M => v.toLinearMap m₁) hπj₁'
          rw [← h1, hm₁]
          exact LinearMap.mem_ker.mp (S.exact ▸ ⟨a₁ - a₂, rfl⟩)
        rw [hm₁0, map_zero] at hm₁
        exact sub_eq_zero.mp (S.inj (hm₁.symm.trans (map_zero S.ι.toLinearMap).symm))
      surj := fun m₂ => by
        obtain ⟨m, rfl⟩ := SM.surj m₂
        obtain ⟨e, rfl⟩ := S.surj m
        exact ⟨(LinearMap.range j₁'.toLinearMap).mkQ e, rfl⟩
      exact := by
        ext z
        obtain ⟨e, rfl⟩ := Submodule.mkQ_surjective (LinearMap.range j₁'.toLinearMap) z
        constructor
        · rintro ⟨a, ha⟩
          change SM.π.toLinearMap (S.π.toLinearMap e) = 0
          have hsub : S.ι.toLinearMap a - e ∈ LinearMap.range j₁'.toLinearMap :=
            (Submodule.Quotient.eq _).mp ha
          rcases hsub with ⟨m₁, hm₁⟩
          have he_eq : e = S.ι.toLinearMap a - j₁'.toLinearMap m₁ := by rw [hm₁]; abel
          rw [he_eq, map_sub, map_sub]
          have h1 : S.π.toLinearMap (S.ι.toLinearMap a) = 0 :=
            LinearMap.mem_ker.mp (S.exact ▸ ⟨a, rfl⟩)
          have h2 : S.π.toLinearMap (j₁'.toLinearMap m₁) = SM.ι.toLinearMap m₁ :=
            congrArg (fun v : FLModule.Hom M₁ M => v.toLinearMap m₁) hπj₁'
          have h3 : SM.π.toLinearMap (SM.ι.toLinearMap m₁) = 0 :=
            LinearMap.mem_ker.mp (SM.exact ▸ ⟨m₁, rfl⟩)
          rw [h1, h2, map_zero, h3, sub_self]
        · intro hker
          change SM.π.toLinearMap (S.π.toLinearMap e) = 0 at hker
          have hm : S.π.toLinearMap e ∈ LinearMap.range SM.ι.toLinearMap :=
            SM.exact.symm ▸ LinearMap.mem_ker.mpr hker
          rcases hm with ⟨m₁, hm₁⟩
          have hker_e : e - j₁'.toLinearMap m₁ ∈ LinearMap.ker S.π.toLinearMap := by
            rw [LinearMap.mem_ker, map_sub]
            have h1 : S.π.toLinearMap (j₁'.toLinearMap m₁) = SM.ι.toLinearMap m₁ :=
              congrArg (fun v : FLModule.Hom M₁ M => v.toLinearMap m₁) hπj₁'
            rw [h1, hm₁, sub_self]
          rw [← S.exact] at hker_e
          rcases hker_e with ⟨a, ha⟩
          refine ⟨a, ?_⟩
          change (LinearMap.range j₁'.toLinearMap).mkQ (S.ι.toLinearMap a) =
            (LinearMap.range j₁'.toLinearMap).mkQ e
          rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, ha]
          refine ⟨-m₁, ?_⟩
          rw [map_neg]; abel
      strict_ι := fun i => by
        ext z
        constructor
        · rintro ⟨a, ha, rfl⟩
          exact ⟨⟨S.ι.toLinearMap a, S.ι.map_fil i ⟨a, ha, rfl⟩, rfl⟩, ⟨a, rfl⟩⟩
        · rintro ⟨⟨e, he, hze⟩, ⟨a, hza⟩⟩
          have hsub : S.ι.toLinearMap a - e ∈ LinearMap.range j₁'.toLinearMap :=
            (Submodule.Quotient.eq _).mp (hza.trans hze.symm)
          rcases hsub with ⟨m₁, hm₁⟩
          have hm₁_fil : m₁ ∈ M₁.fil i := by
            have hmem : SM.ι.toLinearMap m₁ ∈ M.fil i ⊓ LinearMap.range SM.ι.toLinearMap := by
              refine ⟨?_, ⟨m₁, rfl⟩⟩
              have h1 : S.π.toLinearMap (j₁'.toLinearMap m₁) = SM.ι.toLinearMap m₁ :=
                congrArg (fun v : FLModule.Hom M₁ M => v.toLinearMap m₁) hπj₁'
              have h2 : S.π.toLinearMap (S.ι.toLinearMap a) = 0 :=
                LinearMap.mem_ker.mp (S.exact ▸ ⟨a, rfl⟩)
              rw [← h1, hm₁, map_sub, h2, zero_sub]
              exact Submodule.neg_mem _ (S.π.map_fil i ⟨e, he, rfl⟩)
            rw [← SM.strict_ι i] at hmem
            rcases hmem with ⟨m₁', hm₁'f, hm₁'e⟩
            exact SM.inj hm₁'e ▸ hm₁'f
          have ha_mem : S.ι.toLinearMap a ∈ E.fil i ⊓ LinearMap.range S.ι.toLinearMap := by
            refine ⟨?_, ⟨a, rfl⟩⟩
            have heq : S.ι.toLinearMap a = e + j₁'.toLinearMap m₁ := by rw [hm₁]; abel
            rw [heq]
            exact Submodule.add_mem _ he (j₁'.map_fil i ⟨m₁, hm₁_fil, rfl⟩)
          rw [← S.strict_ι i] at ha_mem
          rcases ha_mem with ⟨a', ha'f, ha'e⟩
          exact ⟨a, S.inj ha'e ▸ ha'f, hza⟩
      strict_π := fun i => by
        ext m₂
        constructor
        · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩
          exact SM.π.map_fil i ⟨S.π.toLinearMap e, S.π.map_fil i ⟨e, he, rfl⟩, rfl⟩
        · intro hm₂
          rw [← SM.strict_π i] at hm₂
          rcases hm₂ with ⟨m, hm, rfl⟩
          rw [← S.strict_π i] at hm
          rcases hm with ⟨e, he, rfl⟩
          exact ⟨(LinearMap.range j₁'.toLinearMap).mkQ e, ⟨e, he, rfl⟩, rfl⟩ }
  -- Step 4: Show `S₂` is Galois-split and split it via `hExt₂`.
  have hex_τ₂ : ∀ h : TcrisHom E₂ P, ∃ y : TcrisHom M₂ P,
      TcrisHom.map P SM.π y = τ (TcrisHom.map P qHom h) := by
    intro h
    rw [← Set.mem_range, hSM_exact]
    change TcrisHom.map P SM.ι (τ (TcrisHom.map P qHom h)) = 0
    rw [← hTj₁', ← TcrisHom.map_comp]
    ext m₁
    change h.toLinearMap (qHom.toLinearMap (j₁'.toLinearMap m₁)) = 0
    have h0 : qHom.toLinearMap (j₁'.toLinearMap m₁) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨m₁, rfl⟩
    rw [h0, map_zero]
  let τ₂Fun : TcrisHom E₂ P → TcrisHom M₂ P := fun h => (hex_τ₂ h).choose
  have hτ₂_spec : ∀ h : TcrisHom E₂ P, TcrisHom.map P SM.π (τ₂Fun h) = τ (TcrisHom.map P qHom h) :=
    fun h => (hex_τ₂ h).choose_spec
  let τ₂ : TcrisHom E₂ P →ₗ[ℤ_[p]] TcrisHom M₂ P :=
    { toFun := τ₂Fun
      map_add' := fun h₁ h₂ => by
        apply hSM_inj
        rw [map_add, hτ₂_spec, hτ₂_spec, hτ₂_spec, map_add, map_add]
      map_smul' := fun c h => by
        apply hSM_inj
        simp only [RingHom.id_apply]
        change TcrisHom.map P SM.π (τ₂Fun (c • h)) = TcrisHom.mapLinearZp P SM.π (c • τ₂Fun h)
        rw [map_smul]
        change TcrisHom.map P SM.π (τ₂Fun (c • h)) = c • TcrisHom.map P SM.π (τ₂Fun h)
        rw [hτ₂_spec, hτ₂_spec]
        change τ (TcrisHom.mapLinearZp P qHom (c • h)) = c • τ (TcrisHom.mapLinearZp P qHom h)
        rw [map_smul, map_smul] }
  have hτ₂_gal : TcrisHom.IsGaloisEquiv P τ₂ := fun gamma h => by
    apply hSM_inj
    rw [TcrisHom.map_galAction]
    change TcrisHom.map P SM.π (τ₂Fun (TcrisHom.galAction E₂ P gamma h)) =
      TcrisHom.galAction M P gamma (TcrisHom.map P SM.π (τ₂Fun h))
    rw [hτ₂_spec, hτ₂_spec, TcrisHom.map_galAction, hτG gamma]
  have hτ₂_sec : ∀ f : TcrisHom M₂ P, τ₂ (TcrisHom.map P S₂.π f) = f := fun f => by
    apply hSM_inj
    change TcrisHom.map P SM.π (τ₂Fun (TcrisHom.map P S₂.π f)) = TcrisHom.map P SM.π f
    rw [hτ₂_spec, ← TcrisHom.map_comp]
    have hcomp : FLModule.Hom.comp S₂.π qHom = FLModule.Hom.comp SM.π S.π := FLModule.Hom.ext fun _ => rfl
    rw [hcomp, TcrisHom.map_comp, hτ_sec]
  obtain ⟨σ₂, hσ₂⟩ := hExt₂ E₂ hE₂_tors S₂ ⟨τ₂, hτ₂_gal, hτ₂_sec⟩
  -- Step 5: Lift `σ₂` to a splitting `σ : M → E` of `S` via `{e | qHom e = σ₂ (SM.π (S.π e))}`.
  have hex_σ : ∀ m : M.Carrier, ∃ e : E.Carrier,
      S.π.toLinearMap e = m ∧ qHom.toLinearMap e = σ₂.toLinearMap (SM.π.toLinearMap m) := by
    intro m
    obtain ⟨e, he⟩ := S.surj m
    have hker : qHom.toLinearMap e - σ₂.toLinearMap (SM.π.toLinearMap m) ∈ LinearMap.ker S₂.π.toLinearMap := by
      rw [LinearMap.mem_ker, map_sub]
      have h1 : S₂.π.toLinearMap (qHom.toLinearMap e) = SM.π.toLinearMap (S.π.toLinearMap e) := rfl
      have h2 : S₂.π.toLinearMap (σ₂.toLinearMap (SM.π.toLinearMap m)) = SM.π.toLinearMap m :=
        congrArg (fun v : FLModule.Hom M₂ M₂ => v.toLinearMap (SM.π.toLinearMap m)) hσ₂
      rw [h1, he, h2, sub_self]
    rw [← S₂.exact] at hker
    rcases hker with ⟨a, ha⟩
    refine ⟨e - S.ι.toLinearMap a, ?_, ?_⟩
    · have hπι : S.π.toLinearMap (S.ι.toLinearMap a) = 0 :=
        LinearMap.mem_ker.mp (S.exact ▸ ⟨a, rfl⟩)
      rw [map_sub, he, hπι, sub_zero]
    · rw [map_sub]
      change qHom.toLinearMap e - S₂.ι.toLinearMap a = σ₂.toLinearMap (SM.π.toLinearMap m)
      rw [ha]; abel
  have huniq_σ : ∀ {e₁ e₂ : E.Carrier},
      S.π.toLinearMap e₁ = S.π.toLinearMap e₂ →
      qHom.toLinearMap e₁ = qHom.toLinearMap e₂ → e₁ = e₂ := by
    intro e₁ e₂ hπ hq
    have hsub : e₁ - e₂ ∈ LinearMap.range j₁'.toLinearMap := (Submodule.Quotient.eq _).mp hq
    rcases hsub with ⟨m₁, hm₁⟩
    have hm₁0 : m₁ = 0 := by
      apply SM.inj
      rw [map_zero]
      have h1 : S.π.toLinearMap (j₁'.toLinearMap m₁) = SM.ι.toLinearMap m₁ :=
        congrArg (fun v : FLModule.Hom M₁ M => v.toLinearMap m₁) hπj₁'
      rw [← h1, hm₁, map_sub, hπ, sub_self]
    rw [hm₁0, map_zero] at hm₁
    exact sub_eq_zero.mp hm₁.symm
  let σFun : M.Carrier → E.Carrier := fun m => (hex_σ m).choose
  have hσ_π : ∀ m, S.π.toLinearMap (σFun m) = m := fun m => (hex_σ m).choose_spec.1
  have hσ_q : ∀ m, qHom.toLinearMap (σFun m) = σ₂.toLinearMap (SM.π.toLinearMap m) :=
    fun m => (hex_σ m).choose_spec.2
  refine ⟨{
    toLinearMap :=
      { toFun := σFun
        map_add' := fun m₁ m₂ => huniq_σ
          (by rw [map_add, hσ_π, hσ_π, hσ_π])
          (by rw [map_add, hσ_q, hσ_q, hσ_q, map_add, map_add])
        map_smul' := fun c m => huniq_σ
          (by simp only [RingHom.id_apply]; rw [map_smul, hσ_π, hσ_π])
          (by simp only [RingHom.id_apply]; rw [map_smul, hσ_q, hσ_q, map_smul, map_smul]) }
    map_fil := fun i => by
      rintro _ ⟨m, hm, rfl⟩
      rw [← S.strict_π i] at hm
      rcases hm with ⟨e, he, rfl⟩
      have hmem : qHom.toLinearMap e - σ₂.toLinearMap (SM.π.toLinearMap (S.π.toLinearMap e)) ∈
          E₂.fil i ⊓ LinearMap.range S₂.ι.toLinearMap := by
        refine ⟨Submodule.sub_mem _ (qHom.map_fil i ⟨e, he, rfl⟩)
          (σ₂.map_fil i ⟨SM.π.toLinearMap (S.π.toLinearMap e),
            SM.π.map_fil i ⟨S.π.toLinearMap e, S.π.map_fil i ⟨e, he, rfl⟩, rfl⟩, rfl⟩), ?_⟩
        rw [S₂.exact]
        change S₂.π.toLinearMap (qHom.toLinearMap e - σ₂.toLinearMap (SM.π.toLinearMap (S.π.toLinearMap e))) = 0
        rw [map_sub]
        have h1 : S₂.π.toLinearMap (qHom.toLinearMap e) = SM.π.toLinearMap (S.π.toLinearMap e) := rfl
        have h2 : S₂.π.toLinearMap (σ₂.toLinearMap (SM.π.toLinearMap (S.π.toLinearMap e))) =
            SM.π.toLinearMap (S.π.toLinearMap e) :=
          congrArg (fun v : FLModule.Hom M₂ M₂ => v.toLinearMap (SM.π.toLinearMap (S.π.toLinearMap e))) hσ₂
        rw [h1, h2, sub_self]
      rw [← S₂.strict_ι i] at hmem
      rcases hmem with ⟨a, ha_fil, ha_eq⟩
      have heq : σFun (S.π.toLinearMap e) = e - S.ι.toLinearMap a := by
        apply huniq_σ
        · have hπι : S.π.toLinearMap (S.ι.toLinearMap a) = 0 :=
            LinearMap.mem_ker.mp (S.exact ▸ ⟨a, rfl⟩)
          rw [hσ_π, map_sub, hπι, sub_zero]
        · rw [hσ_q, map_sub]
          change σ₂.toLinearMap (SM.π.toLinearMap (S.π.toLinearMap e)) =
            qHom.toLinearMap e - S₂.ι.toLinearMap a
          rw [ha_eq]; abel
      change σFun (S.π.toLinearMap e) ∈ E.fil i
      rw [heq]
      exact Submodule.sub_mem _ he (S.ι.map_fil i ⟨a, ha_fil, rfl⟩)
    comm_divFrob := fun i x => by
      apply huniq_σ
      · change S.π.toLinearMap (σFun (M.divFrob i x)) = S.π.toLinearMap (E.divFrob i ⟨σFun x.1, _⟩)
        rw [hσ_π, S.π.comm_divFrob]
        congr 1; exact Subtype.ext (hσ_π x.1).symm
      · change qHom.toLinearMap (σFun (M.divFrob i x)) = qHom.toLinearMap (E.divFrob i ⟨σFun x.1, _⟩)
        rw [hσ_q, SM.π.comm_divFrob i x,
          σ₂.comm_divFrob i ⟨SM.π.toLinearMap x.1, SM.π.map_fil i ⟨x.1, x.2, rfl⟩⟩,
          qHom.comm_divFrob]
        congr 1; exact Subtype.ext (hσ_q x.1).symm
  }, FLModule.Hom.ext hσ_π⟩

/-- **Dévissage propagation of `Ext1Injective` in the second variable (submodule):**
Given `SA : StrictShortExact A₁ A A₂` with `HasTorsionRankOneDevissage n M` and
`HasTorsionRankOneDevissage n A₂`, if `IsFullOn n M A₂`, `Ext1Injective n M A₁`, and
`Ext1Injective n M A₂`, then `Ext1Injective n M A`. -/
theorem TcrisHom.ext1Injective_of_strictShortExact_right (n : ℕ)
    {M A₁ A A₂ : FLModule.{0, 0} ℤ_[p] (RingHom.id ℤ_[p]) p}
    (SA : FLModule.StrictShortExact A₁ A A₂)
    (hM : FLModule.HasTorsionRankOneDevissage (p := p) n M)
    (hA₂ : FLModule.HasTorsionRankOneDevissage (p := p) n A₂)
    (hFull₂ : TcrisHom.IsFullOn (p := p) n M A₂)
    (hExt₁ : TcrisHom.Ext1Injective (p := p) n M A₁)
    (hExt₂ : TcrisHom.Ext1Injective (p := p) n M A₂) :
    TcrisHom.Ext1Injective (p := p) n M A := by
  classical
  intro E hE S ⟨τ, hτG, hτ_sec⟩
  let P := AcrisModPeriodTarget (p := p) n
  have hA_tors : ∀ a : A.Carrier, p ^ n • a = 0 := fun a => by
    apply S.inj; rw [map_nsmul, map_zero, hE]
  have hA₂_tors : ∀ a₂ : A₂.Carrier, p ^ n • a₂ = 0 := fun a₂ => by
    obtain ⟨a, rfl⟩ := SA.surj a₂; rw [← map_nsmul, hA_tors a, map_zero]
  have hM_tors : ∀ m : M.Carrier, p ^ n • m = 0 := fun m => by
    obtain ⟨e, rfl⟩ := S.surj m; rw [← map_nsmul, hE e, map_zero]
  obtain ⟨_, _, hS_surj⟩ :=
    TcrisHom.shortExact_acrisMod_of_torsionDevissage n hE S hM
  obtain ⟨_, _, hSA_surj⟩ :=
    TcrisHom.shortExact_acrisMod_of_torsionDevissage n hA_tors SA hA₂
  -- Step 1: Push out `S` along `SA.π` to get `S₂ : 0 → A₂ → E₂ → M → 0` and split it.
  let E₂ := FLModule.pushout S SA.π
  let S₂ := FLModule.pushout_strictShortExact S SA.π
  let inr : FLModule.Hom E E₂ := FLModule.pushoutInr S SA.π
  have hE₂_tors : ∀ z : E₂.Carrier, p ^ n • z = 0 :=
    FLModule.pushout_pn_torsion S SA.π n hA₂_tors hE
  have hcomm_po : FLModule.Hom.comp inr S.ι = FLModule.Hom.comp S₂.ι SA.π :=
    FLModule.pushout_comm S SA.π
  have hπ_po : FLModule.Hom.comp S₂.π inr = S.π := FLModule.pushout_π_inr S SA.π
  obtain ⟨_, hS₂_exact, hS₂_surj⟩ :=
    TcrisHom.shortExact_acrisMod_of_torsionDevissage n hE₂_tors S₂ hM
  let τ₂ : TcrisHom E₂ P →ₗ[ℤ_[p]] TcrisHom M P := τ.comp (TcrisHom.mapLinearZp P inr)
  have hτ₂G : TcrisHom.IsGaloisEquiv P τ₂ := fun g f => by
    change τ (TcrisHom.map P inr (TcrisHom.galAction E₂ P g f)) = _
    rw [TcrisHom.map_galAction, hτG g]; rfl
  have hτ₂_sec : ∀ f : TcrisHom M P, τ₂ (TcrisHom.map P S₂.π f) = f := fun f => by
    change τ (TcrisHom.map P inr (TcrisHom.map P S₂.π f)) = f
    rw [← TcrisHom.map_comp, hπ_po, hτ_sec]
  obtain ⟨σ₂, hσ₂⟩ := hExt₂ E₂ hE₂_tors S₂ ⟨τ₂, hτ₂G, hτ₂_sec⟩
  -- Step 2: Adjust `σ₂` using `hFull₂` so `T(σ₂') = τ₂ = τ ∘ T(inr)`.
  let diff : TcrisHom E₂ P →ₗ[ℤ_[p]] TcrisHom M P := τ₂ - TcrisHom.mapLinearZp P σ₂
  have hdiff_π : ∀ f : TcrisHom M P, diff (TcrisHom.map P S₂.π f) = 0 := fun f => by
    change τ₂ (TcrisHom.map P S₂.π f) - TcrisHom.map P σ₂ (TcrisHom.map P S₂.π f) = 0
    rw [hτ₂_sec f, ← TcrisHom.map_comp, hσ₂]
    have hid : TcrisHom.map P (FLModule.Hom.id M) f = f := by ext x; rfl
    rw [hid, sub_self]
  let δFun : TcrisHom A₂ P → TcrisHom M P := fun f => diff (hS₂_surj f).choose
  have hδ_val : ∀ {f : TcrisHom A₂ P} {g : TcrisHom E₂ P},
      TcrisHom.map P S₂.ι g = f → δFun f = diff g := by
    intro f g hg
    have hker : (hS₂_surj f).choose - g ∈ Set.range (TcrisHom.map P S₂.π) := by
      rw [hS₂_exact]
      change TcrisHom.map P S₂.ι ((hS₂_surj f).choose - g) = 0
      rw [map_sub, (hS₂_surj f).choose_spec, hg, sub_self]
    rcases hker with ⟨z, hz⟩
    have h0 : diff (hS₂_surj f).choose - diff g = 0 := by rw [← map_sub, ← hz, hdiff_π z]
    exact sub_eq_zero.mp h0
  let δ : TcrisHom A₂ P →ₗ[ℤ_[p]] TcrisHom M P :=
    { toFun := δFun
      map_add' := fun f₁ f₂ => by
        obtain ⟨g₁, hg₁⟩ := hS₂_surj f₁
        obtain ⟨g₂, hg₂⟩ := hS₂_surj f₂
        rw [hδ_val hg₁, hδ_val hg₂, hδ_val (by rw [map_add, hg₁, hg₂] : TcrisHom.map P S₂.ι (g₁ + g₂) = f₁ + f₂), map_add]
      map_smul' := fun c f => by
        obtain ⟨g, hg⟩ := hS₂_surj f
        have hcg : TcrisHom.map P S₂.ι (c • g) = c • f := by
          change TcrisHom.mapLinearZp P S₂.ι (c • g) = c • f
          rw [map_smul]; exact congrArg (c • ·) hg
        simp only [RingHom.id_apply]
        rw [hδ_val hg, hδ_val hcg, map_smul] }
  have hδG : TcrisHom.IsGaloisEquiv P δ := fun gamma f => by
    obtain ⟨g, hg⟩ := hS₂_surj f
    have hgg : TcrisHom.map P S₂.ι (TcrisHom.galAction E₂ P gamma g) = TcrisHom.galAction A₂ P gamma f := by
      rw [TcrisHom.map_galAction, hg]
    change δFun (TcrisHom.galAction A₂ P gamma f) = TcrisHom.galAction M P gamma (δFun f)
    rw [hδ_val hgg, hδ_val hg]
    change τ₂ (TcrisHom.galAction E₂ P gamma g) - TcrisHom.map P σ₂ (TcrisHom.galAction E₂ P gamma g) =
      TcrisHom.galAction M P gamma (τ₂ g - TcrisHom.map P σ₂ g)
    rw [hτ₂G gamma g, TcrisHom.map_galAction]
    ext x
    change P.galAct gamma ((τ₂ g).toLinearMap x) + -(P.galAct gamma ((TcrisHom.map P σ₂ g).toLinearMap x)) =
      P.galAct gamma ((τ₂ g).toLinearMap x + -((TcrisHom.map P σ₂ g).toLinearMap x))
    rw [map_add, map_neg]
  obtain ⟨u, hu⟩ := hFull₂ δ hδG
  let σ₂' : FLModule.Hom M E₂ := FLModule.Hom.add σ₂ (FLModule.Hom.comp S₂.ι u)
  have hπσ₂' : FLModule.Hom.comp S₂.π σ₂' = FLModule.Hom.id M := by
    apply FLModule.Hom.ext
    intro m
    change S₂.π.toLinearMap (σ₂.toLinearMap m + S₂.ι.toLinearMap (u.toLinearMap m)) = m
    have hπι : S₂.π.toLinearMap (S₂.ι.toLinearMap (u.toLinearMap m)) = 0 :=
      LinearMap.mem_ker.mp (S₂.exact ▸ ⟨u.toLinearMap m, rfl⟩)
    rw [map_add, hπι, add_zero]
    exact congrArg (fun v : FLModule.Hom M M => v.toLinearMap m) hσ₂
  have hTσ₂' : ∀ g : TcrisHom E₂ P, TcrisHom.map P σ₂' g = τ (TcrisHom.map P inr g) := fun g => by
    rw [TcrisHom.map_add_hom, TcrisHom.map_comp P S₂.ι u g]
    have hu_g : TcrisHom.map P u (TcrisHom.map P S₂.ι g) = δ (TcrisHom.map P S₂.ι g) :=
      congrArg (fun F => F (TcrisHom.map P S₂.ι g)) hu
    rw [hu_g, show δ (TcrisHom.map P S₂.ι g) = diff g from hδ_val rfl]
    change TcrisHom.map P σ₂ g + (τ (TcrisHom.map P inr g) - TcrisHom.map P σ₂ g) = _
    abel
  -- Step 3: Build `S_mid : 0 → A₁ → E → E₂ → 0` and pull it back along `σ₂' : M → E₂`.
  let S_mid : FLModule.StrictShortExact A₁ E E₂ :=
    { ι := FLModule.Hom.comp S.ι SA.ι
      π := inr
      inj := S.inj.comp SA.inj
      surj := fun z => by
        obtain ⟨⟨a₂, e⟩, rfl⟩ := Submodule.mkQ_surjective (FLModule.pushoutRel S SA.π) z
        obtain ⟨a, ha⟩ := SA.surj a₂
        refine ⟨e + S.ι.toLinearMap a, ?_⟩
        change (FLModule.pushoutRel S SA.π).mkQ (0, e + S.ι.toLinearMap a) =
          (FLModule.pushoutRel S SA.π).mkQ (a₂, e)
        rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
        refine (FLModule.mem_pushoutRel S SA.π _).mpr ⟨-a, ?_⟩
        apply Prod.ext
        · change SA.π.toLinearMap (-a) = 0 - a₂; rw [map_neg, ha, zero_sub]
        · change -(S.ι.toLinearMap (-a)) = e + S.ι.toLinearMap a - e; rw [map_neg, neg_neg]; abel
      exact := by
        ext e
        constructor
        · rintro ⟨a₁, rfl⟩
          change (FLModule.pushoutRel S SA.π).mkQ (0, S.ι.toLinearMap (SA.ι.toLinearMap a₁)) = 0
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          refine (FLModule.mem_pushoutRel S SA.π _).mpr ⟨-(SA.ι.toLinearMap a₁), ?_⟩
          apply Prod.ext
          · change SA.π.toLinearMap (-(SA.ι.toLinearMap a₁)) = 0
            rw [map_neg, LinearMap.mem_ker.mp (SA.exact ▸ ⟨a₁, rfl⟩), neg_zero]
          · change -(S.ι.toLinearMap (-(SA.ι.toLinearMap a₁))) = S.ι.toLinearMap (SA.ι.toLinearMap a₁)
            rw [map_neg, neg_neg]
        · intro hker
          change (FLModule.pushoutRel S SA.π).mkQ (0, e) = 0 at hker
          have hrel : ((0 : A₂.Carrier), e) ∈ FLModule.pushoutRel S SA.π :=
            (Submodule.Quotient.mk_eq_zero _).mp hker
          rcases (FLModule.mem_pushoutRel S SA.π _).mp hrel with ⟨a, ha⟩
          have h1 : SA.π.toLinearMap a = 0 := congrArg Prod.fst ha
          have h2 : -(S.ι.toLinearMap a) = e := congrArg Prod.snd ha
          have ha_range : -a ∈ LinearMap.range SA.ι.toLinearMap :=
            SA.exact.symm ▸ LinearMap.mem_ker.mpr (by rw [map_neg, h1, neg_zero])
          rcases ha_range with ⟨a₁, ha₁⟩
          refine ⟨a₁, ?_⟩
          change S.ι.toLinearMap (SA.ι.toLinearMap a₁) = e
          rw [ha₁, map_neg, h2]
      strict_ι := fun i => by
        ext e
        constructor
        · rintro ⟨a₁, ha₁, rfl⟩
          exact ⟨S.ι.map_fil i ⟨SA.ι.toLinearMap a₁, SA.ι.map_fil i ⟨a₁, ha₁, rfl⟩, rfl⟩, ⟨a₁, rfl⟩⟩
        · rintro ⟨he, ⟨a₁, rfl⟩⟩
          have h1 : S.ι.toLinearMap (SA.ι.toLinearMap a₁) ∈ E.fil i ⊓ LinearMap.range S.ι.toLinearMap :=
            ⟨he, ⟨SA.ι.toLinearMap a₁, rfl⟩⟩
          rw [← S.strict_ι i] at h1
          rcases h1 with ⟨a, ha_fil, ha_eq⟩
          have ha_mem : SA.ι.toLinearMap a₁ ∈ A.fil i ⊓ LinearMap.range SA.ι.toLinearMap :=
            ⟨S.inj ha_eq ▸ ha_fil, ⟨a₁, rfl⟩⟩
          rw [← SA.strict_ι i] at ha_mem
          rcases ha_mem with ⟨a₁', ha₁'f, ha₁'e⟩
          exact ⟨a₁, SA.inj ha₁'e ▸ ha₁'f, rfl⟩
      strict_π := fun i => by
        ext z
        constructor
        · rintro ⟨e, he, rfl⟩
          exact ⟨(0, e), ⟨Submodule.zero_mem _, he⟩, rfl⟩
        · rintro ⟨⟨a₂, e⟩, ⟨ha₂, he⟩, rfl⟩
          rw [← SA.strict_π i] at ha₂
          rcases ha₂ with ⟨a, ha_fil, rfl⟩
          refine ⟨e + S.ι.toLinearMap a, Submodule.add_mem _ he (S.ι.map_fil i ⟨a, ha_fil, rfl⟩), ?_⟩
          change (FLModule.pushoutRel S SA.π).mkQ (0, e + S.ι.toLinearMap a) =
            (FLModule.pushoutRel S SA.π).mkQ (SA.π.toLinearMap a, e)
          rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
          refine (FLModule.mem_pushoutRel S SA.π _).mpr ⟨-a, ?_⟩
          apply Prod.ext
          · change SA.π.toLinearMap (-a) = 0 - SA.π.toLinearMap a; rw [map_neg, zero_sub]
          · change -(S.ι.toLinearMap (-a)) = e + S.ι.toLinearMap a - e; rw [map_neg, neg_neg]; abel }
  let E₁ := FLModule.pullback S_mid σ₂'
  let S₁ := FLModule.pullback_strictShortExact S_mid σ₂'
  let fst : FLModule.Hom E₁ E := FLModule.pullbackFst S_mid σ₂'
  have hE₁_tors : ∀ z : E₁.Carrier, p ^ n • z = 0 := fun z =>
    Subtype.ext (Prod.ext (hE z.1.1) (hM_tors z.1.2))
  have hcomm_pb : FLModule.Hom.comp inr fst = FLModule.Hom.comp σ₂' S₁.π :=
    FLModule.pullback_comm S_mid σ₂'
  have hι_pb : FLModule.Hom.comp fst S₁.ι = S_mid.ι := FLModule.Hom.ext fun _ => rfl
  have hS_mid_exact : Set.range (TcrisHom.map P inr) =
      {g : TcrisHom E P | TcrisHom.map P S_mid.ι g = 0} :=
    TcrisHom.range_eq_ker_of_strictShortExact P S_mid
  have hS₁_inj : Function.Injective (TcrisHom.map P S₁.π) :=
    TcrisHom.map_injective_of_strictShortExact P S₁
  have hS₁_exact : Set.range (TcrisHom.map P S₁.π) =
      {h : TcrisHom E₁ P | TcrisHom.map P S₁.ι h = 0} :=
    TcrisHom.range_eq_ker_of_strictShortExact P S₁
  have hS_mid_surj : Function.Surjective (TcrisHom.map P S_mid.ι) := by
    intro f
    obtain ⟨fA, hfA⟩ := hSA_surj f
    obtain ⟨g, hg⟩ := hS_surj fA
    refine ⟨g, ?_⟩
    change TcrisHom.map P (FLModule.Hom.comp S.ι SA.ι) g = f
    rw [TcrisHom.map_comp, hg, hfA]
  have hex_gy : ∀ h : TcrisHom E₁ P,
      ∃ (g : TcrisHom E P) (y : TcrisHom M P),
        TcrisHom.map P S_mid.ι g = TcrisHom.map P S₁.ι h ∧
        TcrisHom.map P S₁.π y = h - TcrisHom.map P fst g := by
    intro h
    obtain ⟨g, hg⟩ := hS_mid_surj (TcrisHom.map P S₁.ι h)
    have hker : h - TcrisHom.map P fst g ∈ Set.range (TcrisHom.map P S₁.π) := by
      rw [hS₁_exact]
      change TcrisHom.map P S₁.ι (h - TcrisHom.map P fst g) = 0
      rw [map_sub, ← TcrisHom.map_comp, hι_pb, hg, sub_self]
    rcases hker with ⟨y, hy⟩
    exact ⟨g, y, hg, hy⟩
  have hwell_gy : ∀ {h : TcrisHom E₁ P} {g₁ g₂ : TcrisHom E P} {y₁ y₂ : TcrisHom M P},
      TcrisHom.map P S_mid.ι g₁ = TcrisHom.map P S₁.ι h →
      TcrisHom.map P S₁.π y₁ = h - TcrisHom.map P fst g₁ →
      TcrisHom.map P S_mid.ι g₂ = TcrisHom.map P S₁.ι h →
      TcrisHom.map P S₁.π y₂ = h - TcrisHom.map P fst g₂ →
      y₁ + τ g₁ = y₂ + τ g₂ := by
    intro h g₁ g₂ y₁ y₂ hg₁ hy₁ hg₂ hy₂
    have hdiff_ker : g₁ - g₂ ∈ Set.range (TcrisHom.map P inr) := by
      rw [hS_mid_exact]
      change TcrisHom.map P S_mid.ι (g₁ - g₂) = 0
      rw [map_sub, hg₁, hg₂, sub_self]
    rcases hdiff_ker with ⟨z, hz⟩
    have hy_diff : y₂ - y₁ = τ (g₁ - g₂) := by
      apply hS₁_inj
      rw [map_sub, hy₂, hy₁, ← hz, ← hTσ₂' z]
      have h1 : (h - TcrisHom.map P fst g₂) - (h - TcrisHom.map P fst g₁) =
          TcrisHom.map P fst (g₁ - g₂) := by rw [map_sub]; abel
      rw [h1, ← hz, ← TcrisHom.map_comp, hcomm_pb, TcrisHom.map_comp]
    rw [map_sub] at hy_diff
    have h0 : (y₁ + τ g₁) - (y₂ + τ g₂) = 0 := by
      calc (y₁ + τ g₁) - (y₂ + τ g₂) = (τ g₁ - τ g₂) - (y₂ - y₁) := by abel
        _ = 0 := by rw [hy_diff, sub_self]
    exact sub_eq_zero.mp h0
  let τ₁Fun : TcrisHom E₁ P → TcrisHom M P := fun h =>
    let ex := hex_gy h
    ex.choose_spec.choose + τ ex.choose
  have hτ₁_val : ∀ {h : TcrisHom E₁ P} {g : TcrisHom E P} {y : TcrisHom M P},
      TcrisHom.map P S_mid.ι g = TcrisHom.map P S₁.ι h →
      TcrisHom.map P S₁.π y = h - TcrisHom.map P fst g →
      τ₁Fun h = y + τ g := fun hg hy =>
    hwell_gy (hex_gy _).choose_spec.choose_spec.1 (hex_gy _).choose_spec.choose_spec.2 hg hy
  let τ₁ : TcrisHom E₁ P →ₗ[ℤ_[p]] TcrisHom M P :=
    { toFun := τ₁Fun
      map_add' := fun h₁ h₂ => by
        obtain ⟨g₁, y₁, hg₁, hy₁⟩ := hex_gy h₁
        obtain ⟨g₂, y₂, hg₂, hy₂⟩ := hex_gy h₂
        rw [hτ₁_val hg₁ hy₁, hτ₁_val hg₂ hy₂]
        have hg₁₂ : TcrisHom.map P S_mid.ι (g₁ + g₂) = TcrisHom.map P S₁.ι (h₁ + h₂) := by
          rw [map_add, map_add, hg₁, hg₂]
        have hy₁₂ : TcrisHom.map P S₁.π (y₁ + y₂) = (h₁ + h₂) - TcrisHom.map P fst (g₁ + g₂) := by
          rw [map_add, map_add, hy₁, hy₂]; abel
        rw [hτ₁_val hg₁₂ hy₁₂, map_add]; abel
      map_smul' := fun c h => by
        obtain ⟨g, y, hg, hy⟩ := hex_gy h
        rw [hτ₁_val hg hy]
        have hgc : TcrisHom.map P S_mid.ι (c • g) = TcrisHom.map P S₁.ι (c • h) := by
          change TcrisHom.mapLinearZp P S_mid.ι (c • g) = TcrisHom.mapLinearZp P S₁.ι (c • h)
          rw [map_smul, map_smul]; exact congrArg (c • ·) hg
        have hyc : TcrisHom.map P S₁.π (c • y) = c • h - TcrisHom.map P fst (c • g) := by
          change TcrisHom.mapLinearZp P S₁.π (c • y) = c • h - TcrisHom.mapLinearZp P fst (c • g)
          rw [map_smul, map_smul, ← smul_sub]
          exact congrArg (c • ·) hy
        simp only [RingHom.id_apply]
        rw [hτ₁_val hgc hyc, map_smul, smul_add] }
  have hτ₁_gal : TcrisHom.IsGaloisEquiv P τ₁ := fun gamma h => by
    obtain ⟨g, y, hg, hy⟩ := hex_gy h
    have hgg : TcrisHom.map P S_mid.ι (TcrisHom.galAction E P gamma g) =
        TcrisHom.map P S₁.ι (TcrisHom.galAction E₁ P gamma h) := by
      rw [TcrisHom.map_galAction, TcrisHom.map_galAction, hg]
    have hyg : TcrisHom.map P S₁.π (TcrisHom.galAction M P gamma y) =
        TcrisHom.galAction E₁ P gamma h - TcrisHom.map P fst (TcrisHom.galAction E P gamma g) := by
      rw [TcrisHom.map_galAction, TcrisHom.map_galAction, hy]
      ext x
      change P.galAct gamma (h.toLinearMap x + -((TcrisHom.map P fst g).toLinearMap x)) =
        P.galAct gamma (h.toLinearMap x) + -(P.galAct gamma ((TcrisHom.map P fst g).toLinearMap x))
      rw [map_add, map_neg]
    change τ₁Fun (TcrisHom.galAction E₁ P gamma h) = TcrisHom.galAction M P gamma (τ₁Fun h)
    rw [hτ₁_val hgg hyg, hτ₁_val hg hy, hτG gamma g]
    ext x; exact (map_add (P.galAct gamma) _ _).symm
  have hτ₁_sec : ∀ f : TcrisHom M P, τ₁ (TcrisHom.map P S₁.π f) = f := fun f => by
    have hg0 : TcrisHom.map P S_mid.ι (0 : TcrisHom E P) = TcrisHom.map P S₁.ι (TcrisHom.map P S₁.π f) := by
      rw [map_zero]
      have hmem : TcrisHom.map P S₁.π f ∈ Set.range (TcrisHom.map P S₁.π) := ⟨f, rfl⟩
      rw [hS₁_exact] at hmem; exact hmem.symm
    have hy0 : TcrisHom.map P S₁.π f = TcrisHom.map P S₁.π f - TcrisHom.map P fst 0 := by
      rw [map_zero, sub_zero]
    change τ₁Fun (TcrisHom.map P S₁.π f) = f
    rw [hτ₁_val hg0 hy0, map_zero, add_zero]
  -- Step 4: Split `S₁` via `hExt₁` and compose with `fst` to split `S`.
  obtain ⟨σ₁, hσ₁⟩ := hExt₁ E₁ hE₁_tors S₁ ⟨τ₁, hτ₁_gal, hτ₁_sec⟩
  refine ⟨FLModule.Hom.comp fst σ₁, ?_⟩
  apply FLModule.Hom.ext
  intro m
  have h1 : S₂.π.toLinearMap (inr.toLinearMap (fst.toLinearMap (σ₁.toLinearMap m))) =
      S.π.toLinearMap (fst.toLinearMap (σ₁.toLinearMap m)) := rfl
  have h2 : inr.toLinearMap (fst.toLinearMap (σ₁.toLinearMap m)) =
      σ₂'.toLinearMap (S₁.π.toLinearMap (σ₁.toLinearMap m)) :=
    congrArg (fun v : FLModule.Hom E₁ E₂ => v.toLinearMap (σ₁.toLinearMap m)) hcomm_pb
  have h3 : S₁.π.toLinearMap (σ₁.toLinearMap m) = m :=
    congrArg (fun v : FLModule.Hom M M => v.toLinearMap m) hσ₁
  have h4 : S₂.π.toLinearMap (σ₂'.toLinearMap m) = m :=
    congrArg (fun v : FLModule.Hom M M => v.toLinearMap m) hπσ₂'
  change S.π.toLinearMap (fst.toLinearMap (σ₁.toLinearMap m)) = m
  rw [← h1, h2, h3, h4]

/-- The canonical strict short exact sequence
`0 → rankOneMod k r hr → rankOneMod (k + 1) r hr → rankOneMod 1 r hr → 0`. -/
def FLModule.rankOneMod_succ_strictShortExact (k r : ℕ) (hr : r < p - 1) :
    FLModule.StrictShortExact
      (FLModule.rankOneMod (p := p) k r hr)
      (FLModule.rankOneMod (p := p) (k + 1) r hr)
      (FLModule.rankOneMod (p := p) 1 r hr) :=
  let ιLin : ZpMod p k →ₗ[ℤ_[p]] ZpMod p (k + 1) :=
    Submodule.liftQ (Ideal.span {(p : ℤ_[p]) ^ k})
      { toFun := fun a => Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ (k + 1)}) ((p : ℤ_[p]) * a)
        map_add' := fun a b => by rw [mul_add, map_add]
        map_smul' := fun c a => by
          change Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ (k + 1)}) ((p : ℤ_[p]) * (c * a)) =
            c • Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ (k + 1)}) ((p : ℤ_[p]) * a)
          rw [mul_left_comm, map_mul]; rfl }
      (by
        intro a ha
        rw [LinearMap.mem_ker]
        rcases Ideal.mem_span_singleton.mp ha with ⟨d, rfl⟩
        change Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ (k + 1)}) ((p : ℤ_[p]) * ((p : ℤ_[p]) ^ k * d)) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        exact ⟨d, by rw [_root_.pow_succ', mul_assoc]⟩)
  let πLin : ZpMod p (k + 1) →ₗ[ℤ_[p]] ZpMod p 1 :=
    Submodule.liftQ (Ideal.span {(p : ℤ_[p]) ^ (k + 1)})
      { toFun := fun a => Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ 1}) a
        map_add' := fun a b => map_add _ a b
        map_smul' := fun c a => by
          change Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ 1}) (c * a) =
            c • Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ 1}) a
          rw [map_mul]; rfl }
      (by
        intro a ha
        rw [LinearMap.mem_ker]
        rcases Ideal.mem_span_singleton.mp ha with ⟨d, rfl⟩
        change Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ 1}) ((p : ℤ_[p]) ^ (k + 1) * d) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        exact ⟨(p : ℤ_[p]) ^ k * d, by rw [pow_one, _root_.pow_succ', mul_assoc]⟩)
  { ι :=
      { toLinearMap := ιLin
        map_fil := fun j => by
          rintro _ ⟨x, hx, rfl⟩
          by_cases hj : j ≤ r
          · simp [FLModule.rankOneMod, hj]
          · simp only [FLModule.rankOneMod, hj, ↓reduceIte] at hx
            rw [(Submodule.mem_bot ℤ_[p]).mp hx, map_zero]; exact Submodule.zero_mem _
        comm_divFrob := fun j x => by
          by_cases hj : j ≤ r
          · simp only [FLModule.rankOneMod, hj, dite_true, LinearMap.coe_mk, AddHom.coe_mk]
            exact map_nsmul ιLin (p ^ (r - j)) x.1
          · simp [FLModule.rankOneMod, hj] }
    π :=
      { toLinearMap := πLin
        map_fil := fun j => by
          rintro _ ⟨x, hx, rfl⟩
          by_cases hj : j ≤ r
          · simp [FLModule.rankOneMod, hj]
          · simp only [FLModule.rankOneMod, hj, ↓reduceIte] at hx
            rw [(Submodule.mem_bot ℤ_[p]).mp hx, map_zero]; exact Submodule.zero_mem _
        comm_divFrob := fun j x => by
          by_cases hj : j ≤ r
          · simp only [FLModule.rankOneMod, hj, dite_true, LinearMap.coe_mk, AddHom.coe_mk]
            exact map_nsmul πLin (p ^ (r - j)) x.1
          · simp [FLModule.rankOneMod, hj] }
    inj := by
      intro x₁ x₂ h
      obtain ⟨a₁, rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {(p : ℤ_[p]) ^ k}) x₁
      obtain ⟨a₂, rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {(p : ℤ_[p]) ^ k}) x₂
      change Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ (k + 1)}) ((p : ℤ_[p]) * a₁) =
        Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ (k + 1)}) ((p : ℤ_[p]) * a₂) at h
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at h ⊢
      rw [← mul_sub] at h
      have h' : (p : ℤ_[p]) ^ (1 + k) ∣ (p : ℤ_[p]) ^ 1 * (a₁ - a₂) := by
        simpa [pow_one, add_comm] using h
      exact zp_pow_dvd_mul_iff.mp h'
    surj := fun y => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {(p : ℤ_[p]) ^ 1}) y
      exact ⟨Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ (k + 1)}) a, rfl⟩
    exact := by
      ext y
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {(p : ℤ_[p]) ^ (k + 1)}) y
      constructor
      · rintro ⟨x, hx⟩
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {(p : ℤ_[p]) ^ k}) x
        change Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ 1}) a = 0
        change Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ (k + 1)}) ((p : ℤ_[p]) * b) =
          Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ (k + 1)}) a at hx
        rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at hx
        rcases hx with ⟨d, hd⟩
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, pow_one]
        refine ⟨b - (p : ℤ_[p]) ^ k * d, ?_⟩
        linear_combination -hd
      · intro hker
        change Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ 1}) a = 0 at hker
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, pow_one] at hker
        rcases hker with ⟨b, rfl⟩
        exact ⟨Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ k}) b, rfl⟩
    strict_ι := fun j => by
      by_cases hj : j ≤ r
      · ext y
        simp only [FLModule.rankOneMod, hj, ↓reduceIte, Submodule.mem_map, Submodule.mem_top,
          true_and, Submodule.mem_inf, LinearMap.mem_range]
      · ext y
        simp only [FLModule.rankOneMod, hj, ↓reduceIte, Submodule.map_bot, bot_inf_eq]
    strict_π := fun j => by
      by_cases hj : j ≤ r
      · ext y
        simp only [FLModule.rankOneMod, hj, ↓reduceIte, Submodule.mem_map, Submodule.mem_top,
          true_and, iff_true]
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {(p : ℤ_[p]) ^ 1}) y
        exact ⟨Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ (k + 1)}) a, rfl⟩
      · ext y
        simp only [FLModule.rankOneMod, hj, ↓reduceIte, Submodule.map_bot] }

end FullnessAndExt1Propagation

/-! ### Section 3a: Ax's Hasse-Derivative Quantitative Bound on `PadicAlgCl p` -/

section AxQuantitative

open Polynomial IsUltrametricDist IntermediateField

variable {p : ℕ} [hp : ThePrime p]

/-- Ultrametric identity: if `‖y‖ < ‖x‖`, then `‖x - y‖ = ‖x‖`. -/
private lemma norm_sub_eq_left_of_lt {x y : ℂ_[p]} (h : ‖y‖ < ‖x‖) : ‖x - y‖ = ‖x‖ := by
  apply le_antisymm
  · rw [sub_eq_add_neg]
    exact le_trans (norm_add_le_max x (-y)) (by rw [norm_neg]; exact max_le le_rfl h.le)
  · by_contra hlt
    push Not at hlt
    have h2 : ‖x‖ ≤ max ‖x - y‖ ‖y‖ := by
      calc ‖x‖ = ‖(x - y) + y‖ := by congr 1; abel
        _ ≤ max ‖x - y‖ ‖y‖ := norm_add_le_max _ _
    linarith [max_lt hlt h]

/-- For `p ^ k ≤ n < p ^ (k + 1)`, `padicValNat p (Nat.choose n (p ^ k)) = 0`. -/
private lemma padicValNat_choose_pow_eq_zero {n k : ℕ} (hlo : p ^ k ≤ n) (hhi : n < p ^ (k + 1)) :
    padicValNat p (Nat.choose n (p ^ k)) = 0 := by
  have : Fact p.Prime := ⟨hp.out⟩
  have hfac : n ! = Nat.choose n (p ^ k) * (p ^ k)! * (n - p ^ k)! :=
    (Nat.choose_mul_factorial_mul_factorial hlo).symm
  have hne1 : Nat.choose n (p ^ k) ≠ 0 := Nat.ne_of_gt (Nat.choose_pos hlo)
  have hne2 : (p ^ k)! ≠ 0 := Nat.factorial_ne_zero _
  have hne3 : (n - p ^ k)! ≠ 0 := Nat.factorial_ne_zero _
  have hv := congrArg (padicValNat p) hfac
  rw [padicValNat.mul (mul_ne_zero hne1 hne2) hne3, padicValNat.mul hne1 hne2] at hv
  have hb1 : Nat.log p n < k + 1 := Nat.log_lt_of_lt_pow (by have := pow_pos hp.out.pos k; omega) hhi
  have hb2 : Nat.log p (p ^ k) < k + 1 :=
    Nat.log_lt_of_lt_pow (pow_ne_zero k hp.out.ne_zero) (lt_of_le_of_lt hlo hhi)
  have hb3 : Nat.log p (n - p ^ k) < k + 1 := by
    by_cases h0 : n - p ^ k = 0
    · rw [h0, Nat.log_zero_right]; omega
    · exact Nat.log_lt_of_lt_pow h0 (lt_of_le_of_lt (Nat.sub_le _ _) hhi)
  rw [padicValNat_factorial hb1, padicValNat_factorial hb2, padicValNat_factorial hb3] at hv
  have hsum : ∑ i ∈ Finset.Ico 1 (k + 1), n / p ^ i =
      (∑ i ∈ Finset.Ico 1 (k + 1), p ^ k / p ^ i) +
      (∑ i ∈ Finset.Ico 1 (k + 1), (n - p ^ k) / p ^ i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hi).2
    have hdvd : p ^ i ∣ p ^ k := pow_dvd_pow p hik
    have hsplit : n = p ^ k + (n - p ^ k) := (Nat.add_sub_of_le hlo).symm
    conv_lhs => rw [hsplit]
    exact Nat.add_div_of_dvd_right hdvd
  omega

/-- For `k ≥ 1`, `padicValNat p (Nat.choose (p ^ k) (p ^ (k - 1))) = 1`. -/
private lemma padicValNat_choose_pow_pred_eq_one {k : ℕ} (hk : 1 ≤ k) :
    padicValNat p (Nat.choose (p ^ k) (p ^ (k - 1))) = 1 := by
  have : Fact p.Prime := ⟨hp.out⟩
  have hle : p ^ (k - 1) ≤ p ^ k := Nat.pow_le_pow_right hp.out.pos (Nat.sub_le k 1)
  have hfac : (p ^ k)! = Nat.choose (p ^ k) (p ^ (k - 1)) * (p ^ (k - 1))! * (p ^ k - p ^ (k - 1))! :=
    (Nat.choose_mul_factorial_mul_factorial hle).symm
  have hne1 : Nat.choose (p ^ k) (p ^ (k - 1)) ≠ 0 := Nat.ne_of_gt (Nat.choose_pos hle)
  have hne2 : (p ^ (k - 1))! ≠ 0 := Nat.factorial_ne_zero _
  have hne3 : (p ^ k - p ^ (k - 1))! ≠ 0 := Nat.factorial_ne_zero _
  have hv := congrArg (padicValNat p) hfac
  rw [padicValNat.mul (mul_ne_zero hne1 hne2) hne3, padicValNat.mul hne1 hne2] at hv
  have hlt1 : p ^ k < p ^ (k + 1) := Nat.pow_lt_pow_right hp.out.one_lt (Nat.lt_succ_self k)
  have hb1 : Nat.log p (p ^ k) < k + 1 := Nat.log_lt_of_lt_pow (pow_ne_zero k hp.out.ne_zero) hlt1
  have hb2 : Nat.log p (p ^ (k - 1)) < k + 1 :=
    Nat.log_lt_of_lt_pow (pow_ne_zero _ hp.out.ne_zero) (lt_of_le_of_lt hle hlt1)
  have hb3 : Nat.log p (p ^ k - p ^ (k - 1)) < k + 1 := by
    have hlt_sub : p ^ (k - 1) < p ^ k := Nat.pow_lt_pow_right hp.out.one_lt (by omega)
    exact Nat.log_lt_of_lt_pow (by omega) (lt_of_le_of_lt (Nat.sub_le _ _) hlt1)
  rw [padicValNat_factorial hb1, padicValNat_factorial hb2, padicValNat_factorial hb3] at hv
  have hsum : ∑ i ∈ Finset.Ico 1 (k + 1), p ^ k / p ^ i =
      1 + ((∑ i ∈ Finset.Ico 1 (k + 1), p ^ (k - 1) / p ^ i) +
           (∑ i ∈ Finset.Ico 1 (k + 1), (p ^ k - p ^ (k - 1)) / p ^ i)) := by
    rw [Finset.sum_Ico_succ_top hk, Finset.sum_Ico_succ_top hk, Finset.sum_Ico_succ_top hk]
    have hdiv1 : p ^ k / p ^ k = 1 := Nat.div_self (pow_pos hp.out.pos k)
    have hlt2 : p ^ (k - 1) < p ^ k := Nat.pow_lt_pow_right hp.out.one_lt (by omega)
    have hdiv2 : p ^ (k - 1) / p ^ k = 0 := Nat.div_eq_of_lt hlt2
    have hlt3 : p ^ k - p ^ (k - 1) < p ^ k := Nat.sub_lt (pow_pos hp.out.pos k) (pow_pos hp.out.pos _)
    have hdiv3 : (p ^ k - p ^ (k - 1)) / p ^ k = 0 := Nat.div_eq_of_lt hlt3
    rw [hdiv1, hdiv2, hdiv3, add_zero, add_zero]
    have hrest : ∑ i ∈ Finset.Ico 1 k, p ^ k / p ^ i =
        (∑ i ∈ Finset.Ico 1 k, p ^ (k - 1) / p ^ i) +
        (∑ i ∈ Finset.Ico 1 k, (p ^ k - p ^ (k - 1)) / p ^ i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hik : i ≤ k - 1 := by
        have := (Finset.mem_Ico.mp hi).2; omega
      have hdvd : p ^ i ∣ p ^ (k - 1) := pow_dvd_pow p hik
      have hsplit : p ^ k = p ^ (k - 1) + (p ^ k - p ^ (k - 1)) := (Nat.add_sub_of_le hle).symm
      conv_lhs => rw [hsplit]
      exact Nat.add_div_of_dvd_right hdvd
    omega
  omega

private lemma natDegree_prod_X_add_C_le (S : Multiset ℂ_[p]) :
    ((S.map (fun c : ℂ_[p] => X + C c)).prod).natDegree ≤ S.card := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    refine le_trans (Polynomial.natDegree_mul_le) ?_
    have h1 : (X + C a).natDegree ≤ 1 := by simp
    omega

/-- Ultrametric norm bound on the `d`-th coefficient of `∏_{c ∈ S} (X + C c)`. -/
private lemma norm_coeff_prod_X_add_C_le (S : Multiset ℂ_[p]) {δ : ℝ} (hδ : 0 ≤ δ)
    (hS : ∀ c ∈ S, ‖c‖ ≤ δ) (d : ℕ) :
    ‖((S.map (fun c : ℂ_[p] => X + C c)).prod).coeff d‖ ≤ δ ^ (S.card - d) := by
  induction S using Multiset.induction_on generalizing d with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.card_zero, Nat.zero_sub, pow_zero]
    by_cases hd : d = 0
    · subst hd; simp
    · simp [Polynomial.coeff_one, hd]
  | cons a S ih =>
    have ha : ‖a‖ ≤ δ := hS a (Multiset.mem_cons_self a S)
    have hS' : ∀ c ∈ S, ‖c‖ ≤ δ := fun c hc => hS c (Multiset.mem_cons_of_mem hc)
    set F : ℂ_[p][X] := (S.map (fun c : ℂ_[p] => X + C c)).prod
    have hdegF : F.natDegree ≤ S.card := natDegree_prod_X_add_C_le S
    have hprod : ((a ::ₘ S).map (fun c : ℂ_[p] => X + C c)).prod = (X + C a) * F := by
      simp [F]
    rw [hprod, Multiset.card_cons]
    cases d with
    | zero =>
      have hcoeff0 : ((X + C a) * F).coeff 0 = a * F.coeff 0 := by
        rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul_zero, Polynomial.coeff_C_mul, zero_add]
      rw [Nat.sub_zero, hcoeff0, norm_mul, _root_.pow_succ']
      exact mul_le_mul ha (ih hS' 0) (norm_nonneg _) hδ
    | succ d =>
      rw [Nat.succ_sub_succ_eq_sub]
      have hcoeff : ((X + C a) * F).coeff (d + 1) = F.coeff d + a * F.coeff (d + 1) := by
        rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
      rw [hcoeff]
      refine le_trans (norm_add_le_max _ _) (max_le (ih hS' d) ?_)
      by_cases hlt : d < S.card
      · have hexp : S.card - d = (S.card - (d + 1)) + 1 := by omega
        rw [norm_mul, hexp, _root_.pow_succ']
        exact mul_le_mul ha (ih hS' (d + 1)) (norm_nonneg _) hδ
      · have hgt : F.natDegree < d + 1 := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero, norm_zero]
        exact pow_nonneg hδ _

/-- Every root of `minpoly ℚ_[p] w` in `PadicAlgCl p` is a `Gp p`-conjugate of `w`. -/
private lemma exists_gp_eq_of_mem_aroots_minpoly (w r : PadicAlgCl p)
    (hr : r ∈ (minpoly ℚ_[p] w).aroots (PadicAlgCl p)) :
    ∃ g : Gp p, g w = r := by
  have : Fact p.Prime := ⟨hp.out⟩
  have hw_int : IsIntegral ℚ_[p] w := Algebra.IsIntegral.isIntegral w
  have hr_root : Polynomial.aeval r (minpoly ℚ_[p] w) = 0 := by
    have h1 := (Polynomial.mem_aroots.mp hr).2
    simpa [Polynomial.IsRoot, Polynomial.aeval_def, Polynomial.eval_map] using h1
  have hmin_eq : minpoly ℚ_[p] w = minpoly ℚ_[p] r :=
    minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hw_int) hr_root (minpoly.monic hw_int)
  have hr_int : IsIntegral ℚ_[p] r := Algebra.IsIntegral.isIntegral r
  have hmin_gen : minpoly ℚ_[p] (AdjoinSimple.gen ℚ_[p] w) = minpoly ℚ_[p] (AdjoinSimple.gen ℚ_[p] r) := by
    have h1 : minpoly ℚ_[p] (AdjoinSimple.gen ℚ_[p] w) = minpoly ℚ_[p] w :=
      (minpoly.algHom_eq (IntermediateField.val _) Subtype.val_injective (AdjoinSimple.gen ℚ_[p] w)).symm
    have h2 : minpoly ℚ_[p] (AdjoinSimple.gen ℚ_[p] r) = minpoly ℚ_[p] r :=
      (minpoly.algHom_eq (IntermediateField.val _) Subtype.val_injective (AdjoinSimple.gen ℚ_[p] r)).symm
    rw [h1, h2, hmin_eq]
  let e : ℚ_[p]⟮w⟯ ≃ₐ[ℚ_[p]] ℚ_[p]⟮r⟯ :=
    (IntermediateField.adjoin.powerBasis hw_int).equivOfMinpoly
      (IntermediateField.adjoin.powerBasis hr_int) (by
        simpa [IntermediateField.adjoin.powerBasis_gen] using hmin_gen)
  let g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p :=
    AlgEquiv.liftNormal e (PadicAlgCl p)
  refine ⟨g, ?_⟩
  have hg := AlgEquiv.liftNormal_commutes e (PadicAlgCl p) (AdjoinSimple.gen ℚ_[p] w)
  have hew : e (AdjoinSimple.gen ℚ_[p] w) = AdjoinSimple.gen ℚ_[p] r := by
    simpa [e, IntermediateField.adjoin.powerBasis_gen] using
      (IntermediateField.adjoin.powerBasis hw_int).equivOfMinpoly_gen
        (IntermediateField.adjoin.powerBasis hr_int) (by
          simpa [IntermediateField.adjoin.powerBasis_gen] using hmin_gen)
  simpa [g, hew] using hg

/-- Bound `‖aeval (w : ℂ_[p]) (hasseDeriv d (minpoly ℚ_[p] w))‖ ≤ δ ^ (n - d)`. -/
private lemma norm_aeval_hasseDeriv_minpoly_le (w : PadicAlgCl p) {δ : ℝ} (hδ : 0 ≤ δ)
    (hw : ∀ g : Gp p, ‖(g w : ℂ_[p]) - (w : ℂ_[p])‖ ≤ δ) (d : ℕ) :
    ‖aeval (w : ℂ_[p]) (hasseDeriv d (minpoly ℚ_[p] w))‖ ≤ δ ^ ((minpoly ℚ_[p] w).natDegree - d) := by
  have : Fact p.Prime := ⟨hp.out⟩
  set P : ℚ_[p][X] := minpoly ℚ_[p] w
  have hP_monic : P.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral w)
  let Pc : ℂ_[p][X] := P.map (algebraMap ℚ_[p] ℂ_[p])
  let Pa : (PadicAlgCl p)[X] := P.map (algebraMap ℚ_[p] (PadicAlgCl p))
  have hPa_splits : Pa.Splits := IsAlgClosed.splits Pa
  have hPa_monic : Pa.Monic := hP_monic.map _
  have hPa_prod : Pa = (Pa.roots.map (fun r : PadicAlgCl p => X - C r)).prod := by
    have h := hPa_splits.eq_prod_roots
    rw [hPa_monic.leadingCoeff, map_one, one_mul] at h
    exact h
  have hPc_eq : Pc = Pa.map (algebraMap (PadicAlgCl p) ℂ_[p]) := by
    simp [Pc, Pa, Polynomial.map_map, IsScalarTower.algebraMap_eq ℚ_[p] (PadicAlgCl p) ℂ_[p]]
  have hPc_comp : Pc.comp (X + C (w : ℂ_[p])) =
      ((Pa.roots.map (fun r : PadicAlgCl p => (w : ℂ_[p]) - (r : ℂ_[p]))).map
        (fun c : ℂ_[p] => X + C c)).prod := by
    conv_lhs => rw [hPc_eq, hPa_prod]
    rw [Polynomial.map_multiset_prod, Polynomial.multiset_prod_comp,
      Multiset.map_map, Multiset.map_map, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun r _ => ?_
    simp only [Function.comp_apply, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, map_sub]
    change X + C (w : ℂ_[p]) - C (r : ℂ_[p]) = X + (C (w : ℂ_[p]) - C (r : ℂ_[p]))
    abel
  have haeval_eq : aeval (w : ℂ_[p]) (hasseDeriv d P) = (Pc.comp (X + C (w : ℂ_[p]))).coeff d := by
    have h1 : aeval (w : ℂ_[p]) (hasseDeriv d P) = (hasseDeriv d Pc).eval (w : ℂ_[p]) := by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map, Polynomial.hasseDeriv_map]
    rw [h1, ← Polynomial.taylor_coeff, Polynomial.taylor_apply]
  rw [haeval_eq, hPc_comp]
  have hcard : (Pa.roots.map (fun r : PadicAlgCl p => (w : ℂ_[p]) - (r : ℂ_[p]))).card = P.natDegree := by
    rw [Multiset.card_map, hPa_splits.natDegree_eq_card_roots.symm]
    exact Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ_[p] (PadicAlgCl p)).injective P
  rw [← hcard]
  refine norm_coeff_prod_X_add_C_le _ hδ ?_ d
  intro c hc
  rcases Multiset.mem_map.mp hc with ⟨r, hr, rfl⟩
  obtain ⟨g, rfl⟩ := exists_gp_eq_of_mem_aroots_minpoly w r hr
  rw [norm_sub_rev]
  exact hw g

/-- The geometric-series exponent `axExp p k = ∑ j ∈ range k, 1 / (p^j * (p - 1))`. -/
private def axExp (p k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, (1 : ℝ) / ((p : ℝ) ^ j * ((p : ℝ) - 1))

private lemma axExp_nonneg (k : ℕ) : 0 ≤ axExp p k := by
  unfold axExp
  refine Finset.sum_nonneg fun j _ => ?_
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.out.one_lt
  positivity

private lemma axExp_mono {a b : ℕ} (hab : a ≤ b) : axExp p a ≤ axExp p b := by
  unfold axExp
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) fun j _ _ => ?_
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.out.one_lt
  positivity

private lemma axExp_lt (k : ℕ) : axExp p k < (p : ℝ) / ((p : ℝ) - 1) ^ 2 := by
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.out.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hgeom : ∑ j ∈ Finset.range k, ((p : ℝ)⁻¹) ^ j =
      (1 - ((p : ℝ)⁻¹) ^ k) / (1 - (p : ℝ)⁻¹) := by
    rw [geom_sum_eq (ne_of_lt (inv_lt_one_of_one_lt₀ hp1)), ← neg_div_neg_eq, neg_sub, neg_sub]
  have hrew : axExp p k = (1 / ((p : ℝ) - 1)) * ∑ j ∈ Finset.range k, ((p : ℝ)⁻¹) ^ j := by
    unfold axExp
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inv_pow]
    field_simp
  rw [hrew, hgeom]
  have hpos : (0 : ℝ) < ((p : ℝ)⁻¹) ^ k := pow_pos (inv_pos.mpr hp0) k
  have h1 : 1 - ((p : ℝ)⁻¹) ^ k < 1 := by linarith
  have hden : 1 - (p : ℝ)⁻¹ = ((p : ℝ) - 1) / (p : ℝ) := by field_simp
  rw [hden]
  have h2 : (1 / ((p : ℝ) - 1)) * ((1 - ((p : ℝ)⁻¹) ^ k) / (((p : ℝ) - 1) / (p : ℝ))) <
      (1 / ((p : ℝ) - 1)) * (1 / (((p : ℝ) - 1) / (p : ℝ))) := by
    apply mul_lt_mul_of_pos_left _ (by positivity)
    exact div_lt_div_of_pos_right h1 (by positivity)
  have h3 : (1 / ((p : ℝ) - 1)) * (1 / (((p : ℝ) - 1) / (p : ℝ))) = (p : ℝ) / ((p : ℝ) - 1) ^ 2 := by
    field_simp
  linarith

/-- **Ax's Quantitative Lemma (1970) via Hasse Derivatives:**
For every `w ∈ PadicAlgCl p` and `δ ≥ 0`, if `‖g w - w‖ ≤ δ` for all `g ∈ Gp p`, then there exists
`a ∈ ℚ_[p]` with `‖(w : ℂ_[p]) - a‖ ≤ p ^ (axExp p (Nat.log p (minpoly ℚ_[p] w).natDegree)) * δ`. -/
theorem exists_padic_norm_sub_le_axExp (n : ℕ) :
    ∀ (w : PadicAlgCl p), (minpoly ℚ_[p] w).natDegree ≤ n →
    ∀ {δ : ℝ}, 0 ≤ δ → (∀ g : Gp p, ‖(g w : ℂ_[p]) - (w : ℂ_[p])‖ ≤ δ) →
    ∃ a : ℚ_[p], ‖(w : ℂ_[p]) - (a : ℂ_[p])‖ ≤ (p : ℝ) ^ axExp p (Nat.log p n) * δ := by
  have : Fact p.Prime := ⟨hp.out⟩
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.out.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w hdeg δ hδ hw
    set P : ℚ_[p][X] := minpoly ℚ_[p] w
    have hP_monic : P.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral w)
    have hP_pos : 1 ≤ P.natDegree := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral w)
    by_cases h1 : P.natDegree = 1
    · -- Degree 1: `w ∈ ℚ_[p]`.
      have hP_eq : P = X - C (-(P.coeff 0)) := by
        ext i
        rcases i with _ | _ | i
        · simp
        · rw [show P.coeff 1 = 1 from by rw [← h1]; exact hP_monic.coeff_natDegree]
          simp
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < i + 2)]
          simp [Polynomial.coeff_X]
      have hw_eq : w = algebraMap ℚ_[p] (PadicAlgCl p) (-(P.coeff 0)) := by
        have h0 := minpoly.aeval ℚ_[p] w
        change aeval w P = 0 at h0
        rw [hP_eq, map_sub, aeval_X, aeval_C, sub_eq_zero] at h0
        exact h0
      refine ⟨-(P.coeff 0), ?_⟩
      have hcw : (w : ℂ_[p]) = ((-(P.coeff 0) : ℚ_[p]) : ℂ_[p]) := by rw [hw_eq]
      rw [hcw, sub_self, norm_zero]
      exact mul_nonneg (Real.rpow_nonneg hp0.le _) hδ
    · -- Degree `m = P.natDegree ≥ 2`.
      set m := P.natDegree
      set k := Nat.log p m
      have hpk_le : p ^ k ≤ m := Nat.pow_log_le_self p (by omega)
      have hm_lt : m < p ^ (k + 1) := Nat.lt_pow_succ_log_self hp.out.one_lt m
      have hk_le_n : k ≤ Nat.log p n := Nat.log_mono_right hdeg
      by_cases hgt : p ^ k < m
      · -- Subcase 1: `p ^ k < m < p ^ (k + 1)`. Use `Q = hasseDeriv (p ^ k) P` (unit leading coeff).
        set d := p ^ k
        have hd_pos : 1 ≤ d := Nat.one_le_pow k p hp.out.pos
        set Q : ℚ_[p][X] := hasseDeriv d P
        have hQ_coeff : ∀ j, Q.coeff j = (Nat.choose (j + d) d : ℚ_[p]) * P.coeff (j + d) :=
          fun j => by simpa [Q, Nat.add_comm] using Polynomial.hasseDeriv_coeff d P j
        have hchoose_ne : (Nat.choose m d : ℚ_[p]) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hpk_le))
        have hQ_deg : Q.natDegree = m - d := by
          apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
          · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
            intro j hj
            rw [hQ_coeff j, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < j + d), mul_zero]
          · rw [hQ_coeff (m - d), Nat.sub_add_cancel hpk_le, hP_monic.coeff_natDegree, mul_one]
            exact hchoose_ne
        have hQ_lead : Q.leadingCoeff = (Nat.choose m d : ℚ_[p]) := by
          rw [Polynomial.leadingCoeff, hQ_deg, hQ_coeff (m - d), Nat.sub_add_cancel hpk_le,
            hP_monic.coeff_natDegree, mul_one]
        have hQ_lead_norm : ‖algebraMap (PadicAlgCl p) ℂ_[p]
            (Q.map (algebraMap ℚ_[p] (PadicAlgCl p))).leadingCoeff‖ = 1 := by
          rw [Polynomial.leadingCoeff_map_of_injective (algebraMap ℚ_[p] (PadicAlgCl p)).injective,
            hQ_lead, ← IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) ℂ_[p],
            norm_algebraMap' ℂ_[p] (Nat.choose m d : ℚ_[p])]
          have hv0 : padicValNat p (Nat.choose m d) = 0 := padicValNat_choose_pow_eq_zero hpk_le hm_lt
          rw [Padic.norm_eq_zpow_neg_valuation hchoose_ne]
          have hval : Padic.valuation (Nat.choose m d : ℚ_[p]) = 0 := by
            rw [Padic.valuation_natCast, hv0]; rfl
          rw [hval]; simp
        -- Find a root `y` of `Q` in `PadicAlgCl p` with `‖w - y‖ ≤ δ`.
        let Qa : (PadicAlgCl p)[X] := Q.map (algebraMap ℚ_[p] (PadicAlgCl p))
        have hQa_deg : Qa.natDegree = m - d := by
          rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ_[p] (PadicAlgCl p)).injective, hQ_deg]
        have hQa_ne : Qa ≠ 0 := by
          intro h0; have := congrArg Polynomial.natDegree h0; rw [hQa_deg, Polynomial.natDegree_zero] at this; omega
        have hy_ex : ∃ y ∈ Qa.roots, ‖(w : ℂ_[p]) - (y : ℂ_[p])‖ ≤ δ := by
          by_contra hfar
          push Not at hfar
          have hfar' : ∀ y ∈ Qa.roots, δ ≤ ‖(w : ℂ_[p]) - (y : ℂ_[p])‖ := fun y hy => le_of_lt (hfar y hy)
          have hroots_ne : Qa.roots ≠ 0 := by
            intro h0
            have := (IsAlgClosed.splits Qa).natDegree_eq_card_roots
            rw [h0, Multiset.card_zero, hQa_deg] at this
            omega
          have hstrict : δ ^ Qa.natDegree < ‖aeval (w : ℂ_[p]) Qa‖ := by
            have hnorm_eq : ‖aeval (w : ℂ_[p]) Qa‖ =
                ‖algebraMap (PadicAlgCl p) ℂ_[p] Qa.leadingCoeff‖ *
                  (Qa.roots.map fun y : PadicAlgCl p => ‖(w : ℂ_[p]) - (y : ℂ_[p])‖).prod := by
              nth_rw 1 [(IsAlgClosed.splits Qa).eq_prod_roots]
              simp only [map_mul, aeval_C, map_multiset_prod, Multiset.map_map, Function.comp_def,
                map_sub, aeval_X, ← normHom_apply]
              rfl
            rw [hnorm_eq, hQ_lead_norm, one_mul]
            have hcard_eq : Qa.roots.card = Qa.natDegree := (IsAlgClosed.splits Qa).natDegree_eq_card_roots.symm
            rw [← hcard_eq]
            have hlt_prod : (Qa.roots.map (fun _ => δ)).prod <
                (Qa.roots.map fun y : PadicAlgCl p => ‖(w : ℂ_[p]) - (y : ℂ_[p])‖).prod := by
              obtain ⟨y₀, hy₀⟩ := Multiset.exists_mem_of_ne_zero hroots_ne
              obtain ⟨S, hS_eq⟩ := Multiset.exists_cons_of_mem hy₀
              rw [hS_eq]
              simp only [Multiset.map_cons, Multiset.prod_cons]
              have hprod_le : (S.map (fun _ => δ)).prod ≤
                  (S.map fun y : PadicAlgCl p => ‖(w : ℂ_[p]) - (y : ℂ_[p])‖).prod := by
                simpa using Multiset.prod_map_le_prod_map₀ (fun _ => δ) _ (fun _ _ => hδ)
                  (fun y hy => hfar' y (by rw [hS_eq]; exact Multiset.mem_cons_of_mem hy))
              have hy₀_lt : δ < ‖(w : ℂ_[p]) - (y₀ : ℂ_[p])‖ :=
                hfar y₀ (by rw [hS_eq]; exact Multiset.mem_cons_self _ _)
              by_cases hδ0 : δ = 0
              · subst hδ0
                have hpos1 : 0 < ‖(w : ℂ_[p]) - (y₀ : ℂ_[p])‖ := hy₀_lt
                have hpos2 : 0 < (S.map fun y : PadicAlgCl p => ‖(w : ℂ_[p]) - (y : ℂ_[p])‖).prod := by
                  refine Multiset.prod_pos fun t ht => ?_
                  rcases Multiset.mem_map.mp ht with ⟨y, hy, rfl⟩
                  exact hfar y (by rw [hS_eq]; exact Multiset.mem_cons_of_mem hy)
                simp [mul_pos hpos1 hpos2]
              · have hδpos : 0 < δ := lt_of_le_of_ne hδ (Ne.symm hδ0)
                have hprod_pos : 0 < (S.map (fun _ => δ)).prod := by
                  simp [pow_pos hδpos]
                exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hy₀_lt hprod_pos)
                  (mul_le_mul_of_nonneg_left hprod_le (by linarith))
            simpa using hlt_prod
          have haeval_le : ‖aeval (w : ℂ_[p]) Qa‖ ≤ δ ^ Qa.natDegree := by
            rw [hQa_deg]
            have heq : aeval (w : ℂ_[p]) Qa = aeval (w : ℂ_[p]) Q := by
              simp [Qa, Polynomial.aeval_map_algebraMap]
            rw [heq]
            exact norm_aeval_hasseDeriv_minpoly_le w hδ hw d
          linarith
        rcases hy_ex with ⟨y, hy_mem, hy_dist⟩
        have hy_root : aeval y Q = 0 := by
          have h1 := (Polynomial.mem_roots hQa_ne).mp hy_mem
          simpa [Qa, Polynomial.IsRoot, Polynomial.aeval_def, Polynomial.eval_map] using h1
        have hQ_ne : Q ≠ 0 := by
          intro h0; rw [h0, Polynomial.leadingCoeff_zero] at hQ_lead; exact hchoose_ne hQ_lead.symm
        have hy_deg : (minpoly ℚ_[p] y).natDegree ≤ m - d := by
          have hdvd : minpoly ℚ_[p] y ∣ Q := minpoly.dvd ℚ_[p] y hy_root
          exact (Polynomial.natDegree_le_of_dvd hdvd hQ_ne).trans hQ_deg.le
        have hy_gal : ∀ g : Gp p, ‖(g y : ℂ_[p]) - (y : ℂ_[p])‖ ≤ δ := by
          intro g
          have hsplit : (g y : ℂ_[p]) - (y : ℂ_[p]) =
              ((g y : ℂ_[p]) - (g w : ℂ_[p])) + (((g w : ℂ_[p]) - (w : ℂ_[p])) + ((w : ℂ_[p]) - (y : ℂ_[p]))) := by
            abel
          rw [hsplit]
          refine le_trans (norm_add_le_max _ _) (max_le ?_ (le_trans (norm_add_le_max _ _) (max_le (hw g) hy_dist)))
          have hiso : ‖(g y : ℂ_[p]) - (g w : ℂ_[p])‖ = ‖(w : ℂ_[p]) - (y : ℂ_[p])‖ := by
            rw [norm_sub_rev, ← norm_smul_Cp g ((w : ℂ_[p]) - (y : ℂ_[p])),
              smul_sub, smul_coe_Cp, smul_coe_Cp]
          rw [hiso]; exact hy_dist
        have hlt_n : m - d < n := by omega
        obtain ⟨a, ha⟩ := ih (m - d) hlt_n y hy_deg hδ hy_gal
        refine ⟨a, ?_⟩
        have hsplit : (w : ℂ_[p]) - (a : ℂ_[p]) = ((w : ℂ_[p]) - (y : ℂ_[p])) + ((y : ℂ_[p]) - (a : ℂ_[p])) := by abel
        rw [hsplit]
        have hpow_ge1 : (1 : ℝ) ≤ (p : ℝ) ^ axExp p (Nat.log p n) :=
          Real.one_le_rpow hp1.le (axExp_nonneg _)
        have hexp_le : (p : ℝ) ^ axExp p (Nat.log p (m - d)) ≤ (p : ℝ) ^ axExp p (Nat.log p n) :=
          Real.rpow_le_rpow_of_exponent_le hp1.le (axExp_mono (Nat.log_mono_right (le_of_lt hlt_n)))
        refine le_trans (norm_add_le_max _ _) (max_le ?_ ?_)
        · exact hy_dist.trans (le_mul_of_one_le_left hδ hpow_ge1)
        · exact ha.trans (mul_le_mul_of_nonneg_right hexp_le hδ)
      · -- Subcase 2: `m = p ^ k` (with `k ≥ 1`). Use `Q = hasseDeriv (p ^ (k - 1)) P`.
        have hm_eq : m = p ^ k := by omega
        have hk1 : 1 ≤ k := by
          by_contra hk0
          have : k = 0 := by omega
          rw [this, pow_zero] at hm_eq
          exact h1 hm_eq
        set d := p ^ (k - 1)
        have hd_pos : 1 ≤ d := Nat.one_le_pow (k - 1) p hp.out.pos
        set Q : ℚ_[p][X] := hasseDeriv d P
        have hd_le : d ≤ m := by
          rw [hm_eq]; exact Nat.pow_le_pow_right hp.out.pos (Nat.sub_le k 1)
        have hd_lt : d < m := by
          rw [hm_eq]; exact Nat.pow_lt_pow_right hp.out.one_lt (by omega)
        have hQ_coeff : ∀ j, Q.coeff j = (Nat.choose (j + d) d : ℚ_[p]) * P.coeff (j + d) :=
          fun j => by simpa [Q, Nat.add_comm] using Polynomial.hasseDeriv_coeff d P j
        have hchoose_ne : (Nat.choose m d : ℚ_[p]) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hd_le))
        have hQ_deg : Q.natDegree = m - d := by
          apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
          · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
            intro j hj
            rw [hQ_coeff j, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < j + d), mul_zero]
          · rw [hQ_coeff (m - d), Nat.sub_add_cancel hd_le, hP_monic.coeff_natDegree, mul_one]
            exact hchoose_ne
        have hQ_lead : Q.leadingCoeff = (Nat.choose m d : ℚ_[p]) := by
          rw [Polynomial.leadingCoeff, hQ_deg, hQ_coeff (m - d), Nat.sub_add_cancel hd_le,
            hP_monic.coeff_natDegree, mul_one]
        have hQ_lead_norm : ‖algebraMap (PadicAlgCl p) ℂ_[p]
            (Q.map (algebraMap ℚ_[p] (PadicAlgCl p))).leadingCoeff‖ = (p : ℝ)⁻¹ := by
          rw [Polynomial.leadingCoeff_map_of_injective (algebraMap ℚ_[p] (PadicAlgCl p)).injective,
            hQ_lead, ← IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) ℂ_[p],
            norm_algebraMap' ℂ_[p] (Nat.choose m d : ℚ_[p])]
          have hv1 : padicValNat p (Nat.choose m d) = 1 := by
            rw [hm_eq]; exact padicValNat_choose_pow_pred_eq_one hk1
          rw [Padic.norm_eq_zpow_neg_valuation hchoose_ne]
          have hval : Padic.valuation (Nat.choose m d : ℚ_[p]) = 1 := by
            rw [Padic.valuation_natCast, hv1]; rfl
          rw [hval]; simp
        -- Step factor: `step := p ^ (1 / ((m - d) : ℝ))`.
        set step : ℝ := (p : ℝ) ^ ((1 : ℝ) / ((m - d : ℕ) : ℝ))
        have hstep_pos : 0 < step := Real.rpow_pos_of_pos hp0 _
        have hstep_ge1 : 1 ≤ step := Real.one_le_rpow hp1.le (by positivity)
        have hstep_pow : step ^ (m - d) = (p : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
          have hne : ((m - d : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rw [one_div_mul_cancel hne, Real.rpow_one]
        let Qa : (PadicAlgCl p)[X] := Q.map (algebraMap ℚ_[p] (PadicAlgCl p))
        have hQa_deg : Qa.natDegree = m - d := by
          rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ_[p] (PadicAlgCl p)).injective, hQ_deg]
        have hQa_ne : Qa ≠ 0 := by
          intro h0; have := congrArg Polynomial.natDegree h0; rw [hQa_deg, Polynomial.natDegree_zero] at this; omega
        have hy_ex : ∃ y ∈ Qa.roots, ‖(w : ℂ_[p]) - (y : ℂ_[p])‖ ≤ step * δ := by
          by_contra hfar
          push Not at hfar
          have hfar' : ∀ y ∈ Qa.roots, step * δ ≤ ‖(w : ℂ_[p]) - (y : ℂ_[p])‖ := fun y hy => le_of_lt (hfar y hy)
          have hroots_ne : Qa.roots ≠ 0 := by
            intro h0
            have := (IsAlgClosed.splits Qa).natDegree_eq_card_roots
            rw [h0, Multiset.card_zero, hQa_deg] at this
            omega
          have hstrict : (p : ℝ)⁻¹ * (step * δ) ^ Qa.natDegree < ‖aeval (w : ℂ_[p]) Qa‖ := by
            have hnorm_eq : ‖aeval (w : ℂ_[p]) Qa‖ =
                ‖algebraMap (PadicAlgCl p) ℂ_[p] Qa.leadingCoeff‖ *
                  (Qa.roots.map fun y : PadicAlgCl p => ‖(w : ℂ_[p]) - (y : ℂ_[p])‖).prod := by
              nth_rw 1 [(IsAlgClosed.splits Qa).eq_prod_roots]
              simp only [map_mul, aeval_C, map_multiset_prod, Multiset.map_map, Function.comp_def,
                map_sub, aeval_X, ← normHom_apply]
              rfl
            rw [hnorm_eq, hQ_lead_norm]
            apply mul_lt_mul_of_pos_left _ (inv_pos.mpr hp0)
            have hcard_eq : Qa.roots.card = Qa.natDegree := (IsAlgClosed.splits Qa).natDegree_eq_card_roots.symm
            rw [← hcard_eq]
            have hlt_prod : (Qa.roots.map (fun _ => step * δ)).prod <
                (Qa.roots.map fun y : PadicAlgCl p => ‖(w : ℂ_[p]) - (y : ℂ_[p])‖).prod := by
              obtain ⟨y₀, hy₀⟩ := Multiset.exists_mem_of_ne_zero hroots_ne
              obtain ⟨S, hS_eq⟩ := Multiset.exists_cons_of_mem hy₀
              rw [hS_eq]
              simp only [Multiset.map_cons, Multiset.prod_cons]
              have hprod_le : (S.map (fun _ => step * δ)).prod ≤
                  (S.map fun y : PadicAlgCl p => ‖(w : ℂ_[p]) - (y : ℂ_[p])‖).prod := by
                simpa using Multiset.prod_map_le_prod_map₀ (fun _ => step * δ) _
                  (fun _ _ => mul_nonneg hstep_pos.le hδ)
                  (fun y hy => hfar' y (by rw [hS_eq]; exact Multiset.mem_cons_of_mem hy))
              have hy₀_lt : step * δ < ‖(w : ℂ_[p]) - (y₀ : ℂ_[p])‖ :=
                hfar y₀ (by rw [hS_eq]; exact Multiset.mem_cons_self _ _)
              by_cases hδ0 : δ = 0
              · subst hδ0
                have hpos1 : 0 < ‖(w : ℂ_[p]) - (y₀ : ℂ_[p])‖ := by simpa using hy₀_lt
                have hpos2 : 0 < (S.map fun y : PadicAlgCl p => ‖(w : ℂ_[p]) - (y : ℂ_[p])‖).prod := by
                  refine Multiset.prod_pos fun t ht => ?_
                  rcases Multiset.mem_map.mp ht with ⟨y, hy, rfl⟩
                  simpa using hfar y (by rw [hS_eq]; exact Multiset.mem_cons_of_mem hy)
                simp [mul_pos hpos1 hpos2]
              · have hδpos : 0 < step * δ := mul_pos hstep_pos (lt_of_le_of_ne hδ (Ne.symm hδ0))
                have hprod_pos : 0 < (S.map (fun _ => step * δ)).prod := by
                  simp [pow_pos hδpos]
                exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hy₀_lt hprod_pos)
                  (mul_le_mul_of_nonneg_left hprod_le (by linarith))
            simpa using hlt_prod
          have haeval_le : ‖aeval (w : ℂ_[p]) Qa‖ ≤ δ ^ Qa.natDegree := by
            rw [hQa_deg]
            have heq : aeval (w : ℂ_[p]) Qa = aeval (w : ℂ_[p]) Q := by
              simp [Qa, Polynomial.aeval_map_algebraMap]
            rw [heq]
            exact norm_aeval_hasseDeriv_minpoly_le w hδ hw d
          have hlhs : (p : ℝ)⁻¹ * (step * δ) ^ Qa.natDegree = δ ^ Qa.natDegree := by
            rw [hQa_deg, mul_pow, hstep_pow, ← mul_assoc, inv_mul_cancel₀ hp0.ne', one_mul]
          linarith
        rcases hy_ex with ⟨y, hy_mem, hy_dist⟩
        have hy_root : aeval y Q = 0 := by
          have h1 := (Polynomial.mem_roots hQa_ne).mp hy_mem
          simpa [Qa, Polynomial.IsRoot, Polynomial.aeval_def, Polynomial.eval_map] using h1
        have hQ_ne : Q ≠ 0 := by
          intro h0; rw [h0, Polynomial.leadingCoeff_zero] at hQ_lead; exact hchoose_ne hQ_lead.symm
        have hy_deg : (minpoly ℚ_[p] y).natDegree ≤ m - d := by
          have hdvd : minpoly ℚ_[p] y ∣ Q := minpoly.dvd ℚ_[p] y hy_root
          exact (Polynomial.natDegree_le_of_dvd hdvd hQ_ne).trans hQ_deg.le
        have hy_gal : ∀ g : Gp p, ‖(g y : ℂ_[p]) - (y : ℂ_[p])‖ ≤ step * δ := by
          intro g
          have hsplit : (g y : ℂ_[p]) - (y : ℂ_[p]) =
              ((g y : ℂ_[p]) - (g w : ℂ_[p])) + (((g w : ℂ_[p]) - (w : ℂ_[p])) + ((w : ℂ_[p]) - (y : ℂ_[p]))) := by
            abel
          rw [hsplit]
          refine le_trans (norm_add_le_max _ _) (max_le ?_ (le_trans (norm_add_le_max _ _) (max_le ?_ hy_dist)))
          · have hiso : ‖(g y : ℂ_[p]) - (g w : ℂ_[p])‖ = ‖(w : ℂ_[p]) - (y : ℂ_[p])‖ := by
              rw [norm_sub_rev, ← norm_smul_Cp g ((w : ℂ_[p]) - (y : ℂ_[p])),
                smul_sub, smul_coe_Cp, smul_coe_Cp]
            rw [hiso]; exact hy_dist
          · exact (hw g).trans (le_mul_of_one_le_left hδ hstep_ge1)
        have hlt_n : m - d < n := by omega
        obtain ⟨a, ha⟩ := ih (m - d) hlt_n y hy_deg (mul_nonneg hstep_pos.le hδ) hy_gal
        have hlog_md : Nat.log p (m - d) ≤ k - 1 := by
          have hlt_pk : m - d < p ^ k := by omega
          have h1 : Nat.log p (m - d) < k := Nat.log_lt_of_lt_pow (by omega) hlt_pk
          omega
        have hmd_eq : ((m - d : ℕ) : ℝ) = (p : ℝ) ^ (k - 1) * ((p : ℝ) - 1) := by
          have hnat : m - d = p ^ (k - 1) * (p - 1) := by
            have hpk : p ^ k = p ^ (k - 1) * p := by
              rw [← pow_succ, Nat.sub_add_cancel hk1]
            rw [hm_eq, hpk]
            calc p ^ (k - 1) * p - p ^ (k - 1)
                = p ^ (k - 1) * p - p ^ (k - 1) * 1 := by rw [mul_one]
              _ = p ^ (k - 1) * (p - 1) := (Nat.mul_sub _ _ _).symm
          rw [hnat, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.out.pos, Nat.cast_one]
        have hcomb : (p : ℝ) ^ axExp p (Nat.log p (m - d)) * step ≤ (p : ℝ) ^ axExp p (Nat.log p n) := by
          calc (p : ℝ) ^ axExp p (Nat.log p (m - d)) * step
              ≤ (p : ℝ) ^ axExp p (k - 1) * step := by
                apply mul_le_mul_of_nonneg_right _ hstep_pos.le
                exact Real.rpow_le_rpow_of_exponent_le hp1.le (axExp_mono hlog_md)
            _ = (p : ℝ) ^ (axExp p (k - 1) + (1 : ℝ) / ((p : ℝ) ^ (k - 1) * ((p : ℝ) - 1))) := by
                dsimp only [step]
                rw [Real.rpow_add hp0, hmd_eq]
            _ = (p : ℝ) ^ axExp p k := by
                congr 1
                have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk1).symm
                conv_rhs => rw [hk_eq]
                unfold axExp
                rw [Finset.sum_range_succ]
            _ ≤ (p : ℝ) ^ axExp p (Nat.log p n) :=
                Real.rpow_le_rpow_of_exponent_le hp1.le (axExp_mono hk_le_n)
        refine ⟨a, ?_⟩
        have hsplit : (w : ℂ_[p]) - (a : ℂ_[p]) = ((w : ℂ_[p]) - (y : ℂ_[p])) + ((y : ℂ_[p]) - (a : ℂ_[p])) := by abel
        rw [hsplit]
        refine le_trans (norm_add_le_max _ _) (max_le ?_ ?_)
        · have h1 : step ≤ (p : ℝ) ^ axExp p (Nat.log p n) := by
            calc step = 1 * step := (one_mul _).symm
              _ ≤ (p : ℝ) ^ axExp p (Nat.log p (m - d)) * step :=
                  mul_le_mul_of_nonneg_right (Real.one_le_rpow hp1.le (axExp_nonneg _)) hstep_pos.le
              _ ≤ (p : ℝ) ^ axExp p (Nat.log p n) := hcomb
          exact hy_dist.trans (mul_le_mul_of_nonneg_right h1 hδ)
        · exact ha.trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hcomb hδ)

/-- **No almost-`G_p`-fixed element of `ℂ_[p]` has norm `‖p‖ ^ (k / p)` for `p ≥ 5` and `1 ≤ k ≤ p - 2`:** -/
theorem not_exists_norm_pow_eq_p_pow_of_smul_sub_le (hp5 : 5 ≤ p)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ p - 2)
    (z : ℂ_[p]) (hnorm : ‖z‖ ^ p = ‖(p : ℂ_[p])‖ ^ k)
    (hgal : ∀ g : Gp p, ‖g • z - z‖ ≤ ‖(p : ℂ_[p])‖) : False := by
  have : Fact p.Prime := ⟨hp.out⟩
  have hp_norm : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
    have h1 : ‖(p : ℚ_[p])‖ = ‖(p : ℂ_[p])‖ := by
      simpa using (norm_algebraMap' ℂ_[p] (p : ℚ_[p])).symm
    rw [← h1, Padic.norm_p]
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hp_norm_pos : 0 < ‖(p : ℂ_[p])‖ := by rw [hp_norm]; exact inv_pos.mpr hp_pos
  -- Approximate `z` by an algebraic element `w ∈ PadicAlgCl p` with `‖z - w‖ < ‖p‖`.
  obtain ⟨w, hw_dist⟩ : ∃ w : PadicAlgCl p, ‖z - (w : ℂ_[p])‖ < ‖(p : ℂ_[p])‖ := by
    simpa [dist_eq_norm] using UniformSpace.Completion.denseRange_coe.exists_dist_lt z hp_norm_pos
  have hz_gt_p : ‖(p : ℂ_[p])‖ < ‖z‖ := by
    by_contra hle
    push Not at hle
    have h1 : ‖z‖ ^ p ≤ ‖(p : ℂ_[p])‖ ^ p := pow_le_pow_left₀ (norm_nonneg _) hle p
    rw [hnorm] at h1
    have hlt : ‖(p : ℂ_[p])‖ ^ p < ‖(p : ℂ_[p])‖ ^ k :=
      pow_lt_pow_right_of_lt_one₀ hp_norm_pos
        (by rw [hp_norm]; exact inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr hp.out.one_lt)) (by omega)
    linarith
  have hw_norm : ‖(w : ℂ_[p])‖ = ‖z‖ := by
    have h1 : (w : ℂ_[p]) = z - (z - (w : ℂ_[p])) := by abel
    rw [h1]
    exact norm_sub_eq_left_of_lt (lt_trans hw_dist hz_gt_p)
  have hw_gal : ∀ g : Gp p, ‖(g w : ℂ_[p]) - (w : ℂ_[p])‖ ≤ ‖(p : ℂ_[p])‖ := by
    intro g
    have hsplit : (g w : ℂ_[p]) - (w : ℂ_[p]) =
        ((g w : ℂ_[p]) - g • z) + ((g • z - z) + (z - (w : ℂ_[p]))) := by abel
    rw [hsplit]
    refine le_trans (norm_add_le_max _ _) (max_le ?_ (le_trans (norm_add_le_max _ _) (max_le (hgal g) hw_dist.le)))
    have hiso : ‖(g w : ℂ_[p]) - g • z‖ = ‖z - (w : ℂ_[p])‖ := by
      rw [norm_sub_rev, ← norm_smul_Cp g (z - (w : ℂ_[p])), smul_sub, smul_coe_Cp]
    rw [hiso]; exact hw_dist.le
  obtain ⟨a, ha⟩ := exists_padic_norm_sub_le_axExp (minpoly ℚ_[p] w).natDegree w le_rfl hp_norm_pos.le hw_gal
  -- For `p ≥ 5`, `p ^ axExp * ‖p‖ < ‖z‖`, forcing `‖a‖ = ‖w‖ = ‖z‖`.
  have hbound_lt : (p : ℝ) ^ axExp p (Nat.log p (minpoly ℚ_[p] w).natDegree) * ‖(p : ℂ_[p])‖ < ‖z‖ := by
    have hp_real : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
    have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hexp_lt : axExp p (Nat.log p (minpoly ℚ_[p] w).natDegree) < 2 / (p : ℝ) := by
      refine lt_trans (axExp_lt _) ?_
      rw [div_lt_div_iff₀ (pow_pos hpm1 2) hp_pos]
      nlinarith
    have hpow_lt : ((p : ℝ) ^ axExp p (Nat.log p (minpoly ℚ_[p] w).natDegree) * ‖(p : ℂ_[p])‖) ^ p < ‖z‖ ^ p := by
      rw [hnorm, mul_pow, hp_norm, inv_pow, ← Real.rpow_natCast ((p : ℝ) ^ _),
        ← Real.rpow_mul hp_pos.le]
      have h1 : axExp p (Nat.log p (minpoly ℚ_[p] w).natDegree) * (p : ℝ) < (p : ℝ) - (k : ℝ) := by
        have hk_le : (k : ℝ) ≤ (p : ℝ) - 2 := by
          have hk2' : k + 2 ≤ p := by omega
          have h' : (k : ℝ) + 2 ≤ (p : ℝ) := by exact_mod_cast hk2'
          linarith
        have h2 : axExp p (Nat.log p (minpoly ℚ_[p] w).natDegree) * (p : ℝ) < 2 := by
          have := mul_lt_mul_of_pos_right hexp_lt hp_pos
          rwa [div_mul_cancel₀ _ hp_pos.ne'] at this
        linarith
      have h2 : (p : ℝ) ^ (axExp p (Nat.log p (minpoly ℚ_[p] w).natDegree) * (p : ℝ)) <
          (p : ℝ) ^ ((p : ℝ) - (k : ℝ)) :=
        Real.rpow_lt_rpow_of_exponent_lt (by linarith) h1
      have h3 : (p : ℝ) ^ ((p : ℝ) - (k : ℝ)) * ((p : ℝ) ^ p)⁻¹ = ((p : ℝ) ^ k)⁻¹ := by
        rw [Real.rpow_sub hp_pos, Real.rpow_natCast, Real.rpow_natCast]
        field_simp
      rw [inv_pow]
      calc (p : ℝ) ^ (axExp p (Nat.log p (minpoly ℚ_[p] w).natDegree) * (p : ℝ)) * ((p : ℝ) ^ p)⁻¹
          < (p : ℝ) ^ ((p : ℝ) - (k : ℝ)) * ((p : ℝ) ^ p)⁻¹ :=
            mul_lt_mul_of_pos_right h2 (inv_pos.mpr (pow_pos hp_pos p))
        _ = ((p : ℝ) ^ k)⁻¹ := h3
    exact lt_of_pow_lt_pow_left₀ p (norm_nonneg _) hpow_lt
  have ha_norm : ‖(a : ℂ_[p])‖ = ‖z‖ := by
    have hlt : ‖(w : ℂ_[p]) - (a : ℂ_[p])‖ < ‖(w : ℂ_[p])‖ := by
      rw [hw_norm]; exact lt_of_le_of_lt ha hbound_lt
    have h1 : (a : ℂ_[p]) = (w : ℂ_[p]) - ((w : ℂ_[p]) - (a : ℂ_[p])) := by abel
    rw [h1, norm_sub_eq_left_of_lt hlt, hw_norm]
  -- Now `‖a‖ ^ p = ‖p‖ ^ k` with `a : ℚ_[p]` and `1 ≤ k ≤ p - 2`: contradiction.
  have ha_ne : a ≠ 0 := by
    intro ha0
    have h0c : ((a : ℚ_[p]) : ℂ_[p]) = 0 := by rw [ha0]; simp
    rw [h0c, norm_zero] at ha_norm
    have h0 : (0 : ℝ) = ‖(p : ℂ_[p])‖ ^ k := by
      rw [← hnorm, ← ha_norm, zero_pow hp.out.ne_zero]
    exact (pow_pos hp_norm_pos k).ne h0
  have ha_val : ‖(a : ℚ_[p])‖ = (p : ℝ) ^ (-(Padic.valuation a)) := Padic.norm_eq_zpow_neg_valuation ha_ne
  have ha_pow : ((p : ℝ) ^ (-(Padic.valuation a))) ^ p = ((p : ℝ)⁻¹) ^ k := by
    have h1 : ‖(a : ℚ_[p])‖ = ‖(a : ℂ_[p])‖ := (norm_algebraMap' ℂ_[p] a).symm
    rw [← ha_val, h1, ha_norm, hnorm, hp_norm]
  rw [← zpow_natCast, ← zpow_mul, ← zpow_neg_one, ← zpow_natCast, ← zpow_mul] at ha_pow
  have hexp_eq : -(Padic.valuation a) * (p : ℤ) = (-1 : ℤ) * (k : ℤ) :=
    (zpow_right_strictMono₀ (by exact_mod_cast hp.out.one_lt : (1 : ℝ) < p)).injective ha_pow
  have hdvd : (p : ℤ) ∣ (k : ℤ) := ⟨Padic.valuation a, by linarith⟩
  have hdvd_nat : p ∣ k := Int.natCast_dvd_natCast.mp hdvd
  have hle_k : p ≤ k := Nat.le_of_dvd (by omega) hdvd_nat
  omega

end AxQuantitative

/-! ### Section 3b: `A_cris → OFlat` Bridge Lemma and the `r = s` Case -/

section AcrisOFlatBridge

open WittVector IsLocalRing

variable {p : ℕ} [hp : ThePrime p]

/-- **Bridge Lemma (`A_cris → OFlat`):**
If `z ∈ Acris.pdFil p` and `p ∣ Acris.ofAinf a + z` in `A_cris`, then
`(constantCoeff xi)^p ∣ constantCoeff a` in `OFlat`. -/
lemma Acris.xi_pow_p_dvd_constantCoeff_of_mem_p_add_pdFil_p
    {a : Ainf (p := p)} {z : Acris (p := p)} (hz : z ∈ Acris.pdFil (p := p) p)
    (hp_dvd : (p : Acris (p := p)) ∣ Acris.ofAinf a + z) :
    (WittVector.constantCoeff (xi (p := p))) ^ p ∣ WittVector.constantCoeff a := by
  have : Fact p.Prime := ⟨hp.out⟩
  rcases hp_dvd with ⟨w, hw⟩
  obtain ⟨a', y, hy, rfl⟩ := Acris.exists_ofAinf_add_mem_pdFil w
  have hsub_pd : Acris.ofAinf (a - (p : Ainf (p := p)) * a') ∈ Acris.pdFil (p := p) p := by
    have heq : Acris.ofAinf (a - (p : Ainf (p := p)) * a') = (p : Acris (p := p)) * y - z := by
      have hsub := RingHom.map_sub (Acris.ofAinf (p := p)).toRingHom a ((p : Ainf (p := p)) * a')
      have hmul := RingHom.map_mul (Acris.ofAinf (p := p)).toRingHom (p : Ainf (p := p)) a'
      change Acris.ofAinf (a - (p : Ainf (p := p)) * a') =
        Acris.ofAinf a - Acris.ofAinf ((p : Ainf (p := p)) * a') at hsub
      change Acris.ofAinf ((p : Ainf (p := p)) * a') =
        Acris.ofAinf (p : Ainf (p := p)) * Acris.ofAinf a' at hmul
      rw [hsub, hmul, map_natCast]
      linear_combination hw
    rw [heq]
    exact Submodule.sub_mem _ (Ideal.mul_mem_left _ _ hy) hz
  have hsub_fil : Acris.ofAinf (a - (p : Ainf (p := p)) * a') ∈ Acris.fil (p := p) p :=
    Acris.pdFil_le_fil p hsub_pd
  have hdvd_bdr : (algebraMap Ainf BdRPlus (xi (p := p))) ^ p ∣
      algebraMap Ainf BdRPlus (a - (p : Ainf (p := p)) * a') := by
    rw [Acris.fil, Ideal.mem_comap, Ideal.mem_span_singleton, Acris.toBdRPlus_ofAinf] at hsub_fil
    exact hsub_fil
  have hdvd_bplus : (algebraMap Ainf BPlus (xi (p := p))) ^ p ∣
      algebraMap Ainf BPlus (a - (p : Ainf (p := p)) * a') := by
    rw [IsScalarTower.algebraMap_apply Ainf BPlus BdRPlus] at hdvd_bdr
    exact BdRPlus.xi_pow_dvd_iff.mp hdvd_bdr
  have hdvd_ainf : xi (p := p) ^ p ∣ a - (p : Ainf (p := p)) * a' :=
    xi_pow_dvd_of_algebraMap_BPlus_dvd hdvd_bplus
  have h1 := map_dvd (WittVector.constantCoeff (p := p) (R := OFlat (p := p))) hdvd_ainf
  rw [map_pow, map_sub, map_mul, map_natCast, CharP.cast_eq_zero (OFlat (p := p)) p,
    zero_mul, sub_zero] at h1
  exact h1

/-- Basic relations between `constantCoeff xi`, `constantCoeff tau`, and `constantCoeff mu` in `OFlat`. -/
private lemma oflat_constantCoeff_xi_tau_mu :
    WittVector.constantCoeff (mu (p := p)) = (WittVector.constantCoeff (tau (p := p))) ^ p ∧
    WittVector.constantCoeff (xi (p := p)) = (WittVector.constantCoeff (tau (p := p))) ^ (p - 1) ∧
    WittVector.constantCoeff (tau (p := p)) ≠ 0 ∧
    IsLocalRing.residue (OFlat (p := p)) (WittVector.constantCoeff (tau (p := p))) = 0 := by
  have : Fact p.Prime := ⟨hp.out⟩
  have hmu_eq_tau_pow : WittVector.constantCoeff (mu (p := p)) =
      (WittVector.constantCoeff (tau (p := p))) ^ p := by
    rw [← frobEnd_tau, constantCoeff_frobEnd]
  have hmu_eq_xi_tau : WittVector.constantCoeff (xi (p := p)) *
      WittVector.constantCoeff (tau (p := p)) = WittVector.constantCoeff (mu (p := p)) := by
    rw [← map_mul, xi_mul_tau]
  have htau_ne : WittVector.constantCoeff (tau (p := p)) ≠ 0 := by
    intro htau0
    have hmu0 : WittVector.constantCoeff (mu (p := p)) = 0 := by
      rw [hmu_eq_tau_pow, htau0, zero_pow hp.out.ne_zero]
    exact constantCoeff_mu_ne_zero hmu0
  have hxi_eq : WittVector.constantCoeff (xi (p := p)) =
      (WittVector.constantCoeff (tau (p := p))) ^ (p - 1) := by
    apply mul_right_cancel₀ htau_ne
    rw [hmu_eq_xi_tau, hmu_eq_tau_pow, ← pow_succ, Nat.sub_add_cancel hp.out.pos]
  have hres_tau : IsLocalRing.residue (OFlat (p := p)) (WittVector.constantCoeff (tau (p := p))) = 0 := by
    have h := congrArg WittVector.constantCoeff (toWittResidue_tau (p := p))
    simpa [toWittResidue] using h
  exact ⟨hmu_eq_tau_pow, hxi_eq, htau_ne, hres_tau⟩

/-- Explicit `A_inf` + `pdFil p` decomposition of `u_xi = φ_1(ξ)`:
there exists `u₀ : (Ainf (p := p))ˣ` with `toWittResidue u₀ = 1` and `z ∈ Acris.pdFil p`
and `w : Acris` such that `(p : Acris) * (Acris.ofAinf u₀.val + p * w + z) = Acris.frob (Acris.ofAinf xi)`. -/
private lemma Acris.frob_ofAinf_xi_decomp :
    ∃ (u₀ : (Ainf (p := p))ˣ) (w : Acris (p := p)) (z : Acris (p := p)),
      z ∈ Acris.pdFil (p := p) p ∧
      IsLocalRing.residue (OFlat (p := p)) (WittVector.constantCoeff u₀.val) = 1 ∧
      Acris.frob (Acris.ofAinf (xi (p := p))) =
        (p : Acris (p := p)) * (Acris.ofAinf u₀.val + (p : Acris (p := p)) * w + z) := by
  have : Fact p.Prime := ⟨hp.out⟩
  set t : Ainf (p := p) := WittVector.teichmuller p (WittVector.constantCoeff (xi (p := p)))
  obtain ⟨u, hu⟩ : ∃ u : (Ainf (p := p))ˣ, (p : Ainf (p := p)) * u.val = xi (p := p) - t :=
    associated_p_xi_sub_teichmuller
  have hres_u : IsLocalRing.residue (OFlat (p := p)) (WittVector.constantCoeff u.val) = 1 := by
    have h_teich : toWittResidue (WittVector.teichmuller p (epsRoot (p := p))) = 1 := by
      simpa [tau, sub_eq_zero] using toWittResidue_tau (p := p)
    have h_xi : toWittResidue (xi (p := p)) =
        (p : WittVector p (IsLocalRing.ResidueField (OFlat (p := p)))) := by
      simp [xi, h_teich]
    have h_res_xi : IsLocalRing.residue (OFlat (p := p)) (WittVector.constantCoeff (xi (p := p))) = 0 := by
      have h1 := congrArg WittVector.constantCoeff h_xi
      have h2 : WittVector.constantCoeff (toWittResidue (xi (p := p))) =
          IsLocalRing.residue (OFlat (p := p)) (WittVector.constantCoeff (xi (p := p))) := rfl
      rw [h2, map_natCast, CharP.cast_eq_zero] at h1
      exact h1
    have h_t : toWittResidue t = 0 := by
      change WittVector.map (IsLocalRing.residue (OFlat (p := p)))
          (WittVector.teichmuller p (WittVector.constantCoeff (xi (p := p)))) = 0
      rw [WittVector.map_teichmuller, h_res_xi, WittVector.teichmuller_zero]
    have h_red : (p : WittVector p (IsLocalRing.ResidueField (OFlat (p := p)))) * toWittResidue u.val =
        (p : WittVector p (IsLocalRing.ResidueField (OFlat (p := p)))) := by
      have h1 := congrArg (toWittResidue (p := p)) hu
      rw [map_mul, map_natCast, map_sub, h_xi, h_t, sub_zero] at h1
      exact h1
    have h_eq : toWittResidue u.val = 1 := by
      have hsub : (p : WittVector p (IsLocalRing.ResidueField (OFlat (p := p)))) *
          (toWittResidue u.val - 1) = 0 := by
        linear_combination h_red
      have hp_ne : (p : WittVector p (IsLocalRing.ResidueField (OFlat (p := p)))) ≠ 0 := by
        intro hp0
        have h1 := congrArg (fun v : WittVector p (IsLocalRing.ResidueField (OFlat (p := p))) => v.coeff 1) hp0
        simp [WittVector.coeff_p] at h1
      exact sub_eq_zero.mp (mul_left_cancel₀ hp_ne (hsub.trans (mul_zero _).symm))
    have h1 := congrArg WittVector.constantCoeff h_eq
    simpa [toWittResidue] using h1
  -- `(xi - p * u)^p - xi^p` is divisible by `p^2` in `A_inf`.
  have hpow_diff : ((p : Ainf (p := p)) ^ 2) ∣ t ^ p - xi (p := p) ^ p := by
    have ht_eq : t = xi (p := p) + (-((p : Ainf (p := p)) * u.val)) := by linear_combination hu
    rw [ht_eq, add_pow, Finset.sum_range_succ]
    simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, add_sub_cancel_right]
    refine Finset.dvd_sum fun k hk => ?_
    have hk_lt : k < p := Finset.mem_range.mp hk
    rw [neg_pow, mul_pow]
    by_cases hk0 : k = 0
    · -- `k = 0`: `p ^ p` is divisible by `p ^ 2` since `p ≥ 2`.
      rw [hk0, Nat.sub_zero]
      rcases pow_dvd_pow (p : Ainf (p := p)) hp.out.two_le with ⟨d, hd⟩
      refine ⟨d * (xi (p := p) ^ 0 * (-1 : Ainf (p := p)) ^ p * u.val ^ p * (Nat.choose p 0 : Ainf (p := p))), ?_⟩
      linear_combination (xi (p := p) ^ 0 * (-1 : Ainf (p := p)) ^ p * u.val ^ p * (Nat.choose p 0 : Ainf (p := p))) * hd
    · -- `1 ≤ k < p`: `p ∣ Nat.choose p k` and `p ∣ p ^ (p - k)`.
      have hp_ch : p ∣ Nat.choose p k :=
        hp.out.dvd_choose_self hk0 hk_lt
      have h1 : (p : Ainf (p := p)) ∣ (Nat.choose p k : Ainf (p := p)) :=
        Nat.cast_dvd_cast hp_ch
      have h2 : (p : Ainf (p := p)) ∣ (p : Ainf (p := p)) ^ (p - k) :=
        dvd_pow_self _ (by omega)
      have h12 : (p : Ainf (p := p)) ^ 2 ∣
          (p : Ainf (p := p)) ^ (p - k) * (Nat.choose p k : Ainf (p := p)) := by
        rw [sq]; exact mul_dvd_mul h2 h1
      rcases h12 with ⟨d, hd⟩
      refine ⟨d * (xi (p := p) ^ k * ((-1 : Ainf (p := p)) ^ (p - k) * u.val ^ (p - k))), ?_⟩
      linear_combination (xi (p := p) ^ k * ((-1 : Ainf (p := p)) ^ (p - k) * u.val ^ (p - k))) * hd
  rcases hpow_diff with ⟨w₀, hw₀⟩
  let u₀ : (Ainf (p := p))ˣ := u.map (frobEnd (p := p)).toMonoidHom
  have hres_u₀ : IsLocalRing.residue (OFlat (p := p)) (WittVector.constantCoeff u₀.val) = 1 := by
    change IsLocalRing.residue (OFlat (p := p)) (WittVector.constantCoeff (frobEnd u.val)) = 1
    rw [constantCoeff_frobEnd, map_pow, hres_u, one_pow]
  set z : Acris (p := p) :=
    ((p - 1)! : Acris (p := p)) * Acris.pd p (Acris.ofAinf (xi (p := p))) Acris.ofAinf_xi_mem_pdIdeal
  have hz_pd : z ∈ Acris.pdFil (p := p) p :=
    Ideal.mul_mem_left _ _ (Acris.pd_xi_mem_pdFil p)
  refine ⟨u₀, Acris.ofAinf w₀, z, hz_pd, hres_u₀, ?_⟩
  have hfrob_t : Acris.frob (Acris.ofAinf t) = (Acris.ofAinf t) ^ p := by
    rw [Acris.frob, Acris.act_ofAinf]
    change Acris.ofAinf (frobEnd t) = (Acris.ofAinf t) ^ p
    rw [frobEnd_teichmuller, map_pow]
  have hxi_p : (Acris.ofAinf (xi (p := p))) ^ p = (p : Acris (p := p)) * z := by
    have hfac := Acris.factorial_mul_pd p (Acris.ofAinf (xi (p := p))) Acris.ofAinf_xi_mem_pdIdeal
    have hp_fac : ((p * (p - 1)! : ℕ) : Acris (p := p)) = (p ! : Acris (p := p)) :=
      congrArg (Nat.cast : ℕ → Acris (p := p)) (Nat.mul_factorial_pred hp.out.ne_zero)
    rw [← hfac, ← hp_fac]
    simp only [z, Nat.cast_mul]; ring
  have hxi_split : Acris.ofAinf (xi (p := p)) =
      Acris.ofAinf t + (p : Acris (p := p)) * Acris.ofAinf u.val := by
    have h := congrArg (Acris.ofAinf (p := p)) (by linear_combination -hu : xi (p := p) = t + (p : Ainf (p := p)) * u.val)
    simpa [map_add, map_mul, map_natCast] using h
  have ht_p_eq : (Acris.ofAinf t) ^ p =
      (Acris.ofAinf (xi (p := p))) ^ p + (p : Acris (p := p)) ^ 2 * Acris.ofAinf w₀ := by
    have h := congrArg (Acris.ofAinf (p := p)) (by linear_combination hw₀ : t ^ p = xi (p := p) ^ p + (p : Ainf (p := p)) ^ 2 * w₀)
    simpa [map_add, map_mul, map_pow, map_natCast] using h
  have hfrob_u : Acris.frob (Acris.ofAinf u.val) = Acris.ofAinf u₀.val := by
    rw [Acris.frob, Acris.act_ofAinf]; rfl
  have hfrob_add : Acris.frob (Acris.ofAinf t + (p : Acris (p := p)) * Acris.ofAinf u.val) =
      Acris.frob (Acris.ofAinf t) + (p : Acris (p := p)) * Acris.frob (Acris.ofAinf u.val) := by
    have h1 := (Acris.frob (p := p)).map_add' (Acris.ofAinf t) ((p : Acris (p := p)) * Acris.ofAinf u.val)
    have h2 := (Acris.frob (p := p)).map_mul' (p : Acris (p := p)) (Acris.ofAinf u.val)
    change Acris.frob _ = Acris.frob (Acris.ofAinf t) + Acris.frob ((p : Acris (p := p)) * Acris.ofAinf u.val) at h1
    change Acris.frob ((p : Acris (p := p)) * Acris.ofAinf u.val) =
      Acris.frob (p : Acris (p := p)) * Acris.frob (Acris.ofAinf u.val) at h2
    rw [h1, h2, map_natCast]
  rw [hxi_split, hfrob_add, hfrob_t, ht_p_eq, hxi_p, hfrob_u]
  ring

/-- Action of a Frobenius element `frobG ∈ Gp p` (`IsFrob (intQpBar p) p frobG`) on `ResidueField OFlat`:
`residue (frobG • d) = (residue d) ^ p` for all `d : OFlat`. -/
private lemma residue_smul_of_isFrob {frobG : Gp p} (hfrobG : IsFrob (intQpBar p) p frobG) (d : OFlat (p := p)) :
    IsLocalRing.residue (OFlat (p := p)) (frobG • d) =
      (IsLocalRing.residue (OFlat (p := p)) d) ^ p := by
  have : Fact p.Prime := ⟨hp.out⟩
  rw [← map_pow, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hunit
  -- If `frobG • d - d ^ p` were a unit in `OFlat`, its untilt would have norm `1` in `ℂ_[p]`.
  have hnorm1 : ‖(((frobG • d - d ^ p).untilt : OC (p := p)) : ℂ_[p])‖ = 1 := by
    have h1 : IsUnit (frobG • d - d ^ p).untilt := hunit.map (PreTilt.untilt (p := p))
    obtain ⟨v, hv⟩ := h1.exists_right_inv
    have hle1 : ‖(((frobG • d - d ^ p).untilt : OC (p := p)) : ℂ_[p])‖ ≤ 1 :=
      mem_valRingCp.mp (frobG • d - d ^ p).untilt.2
    have hle2 : ‖((v : OC (p := p)) : ℂ_[p])‖ ≤ 1 := mem_valRingCp.mp v.2
    have hmul : ‖(((frobG • d - d ^ p).untilt : OC (p := p)) : ℂ_[p])‖ * ‖((v : OC (p := p)) : ℂ_[p])‖ = 1 := by
      rw [← norm_mul]
      have hcast : (((frobG • d - d ^ p).untilt : OC (p := p)) : ℂ_[p]) * ((v : OC (p := p)) : ℂ_[p]) = 1 := by
        simpa using congrArg Subtype.val hv
      rw [hcast, norm_one]
    nlinarith [norm_nonneg (((frobG • d - d ^ p).untilt : OC (p := p)) : ℂ_[p]),
               norm_nonneg ((v : OC (p := p)) : ℂ_[p])]
  -- Approximate `d.untilt` by `x : PadicAlgCl p` with `‖d.untilt - x‖ < 1`.
  obtain ⟨x, hx_dist⟩ : ∃ x : PadicAlgCl p, ‖((d.untilt : OC (p := p)) : ℂ_[p]) - (x : ℂ_[p])‖ < 1 := by
    simpa [dist_eq_norm] using UniformSpace.Completion.denseRange_coe.exists_dist_lt
      ((d.untilt : OC (p := p)) : ℂ_[p]) zero_lt_one
  have hd_le : ‖((d.untilt : OC (p := p)) : ℂ_[p])‖ ≤ 1 := mem_valRingCp.mp d.untilt.2
  have hx_le : ‖(x : ℂ_[p])‖ ≤ 1 := by
    have h1 : (x : ℂ_[p]) = ((d.untilt : OC (p := p)) : ℂ_[p]) - (((d.untilt : OC (p := p)) : ℂ_[p]) - (x : ℂ_[p])) := by abel
    rw [h1, sub_eq_add_neg]
    exact le_trans (IsUltrametricDist.norm_add_le_max _ _) (by rw [norm_neg]; exact max_le hd_le hx_dist.le)
  have hx_mem : intQpBar p x ≤ 1 := by
    have h1 : intQpBar p x ≤ intQpBar p 1 :=
      (Selmer.valuation_intQpBar_le_iff x 1).mpr (by simpa using hx_le)
    simpa using h1
  have hφx_lt : ‖(frobG x : ℂ_[p]) - (x : ℂ_[p]) ^ p‖ < 1 := by
    have hval := hfrobG.2 x hx_mem
    have hlt : ‖(frobG x - x ^ p : PadicAlgCl p)‖ < 1 :=
      Selmer.valuation_intQpBar_lt_one_iff.mp hval
    have hcast : (frobG x : ℂ_[p]) - (x : ℂ_[p]) ^ p = ((frobG x - x ^ p : PadicAlgCl p) : ℂ_[p]) := by
      change algebraMap (PadicAlgCl p) ℂ_[p] (frobG x) - (algebraMap (PadicAlgCl p) ℂ_[p] x) ^ p =
        algebraMap (PadicAlgCl p) ℂ_[p] (frobG x - x ^ p)
      rw [map_sub, map_pow]
    rw [hcast, UniformSpace.Completion.norm_coe]
    exact hlt
  have hpow_lt : ‖(x : ℂ_[p]) ^ p - ((d.untilt : OC (p := p)) : ℂ_[p]) ^ p‖ < 1 := by
    have hfac : (x : ℂ_[p]) ^ p - ((d.untilt : OC (p := p)) : ℂ_[p]) ^ p =
        ((x : ℂ_[p]) - ((d.untilt : OC (p := p)) : ℂ_[p])) *
          ∑ i ∈ Finset.range p, (x : ℂ_[p]) ^ i * ((d.untilt : OC (p := p)) : ℂ_[p]) ^ (p - 1 - i) := by
      rw [mul_comm, geom_sum₂_mul]
    rw [hfac, norm_mul]
    have hsum_le : ‖∑ i ∈ Finset.range p, (x : ℂ_[p]) ^ i * ((d.untilt : OC (p := p)) : ℂ_[p]) ^ (p - 1 - i)‖ ≤ 1 := by
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
      rw [norm_mul, norm_pow, norm_pow]
      have h1 := pow_le_one₀ (norm_nonneg (x : ℂ_[p])) hx_le (n := i)
      have h2 := pow_le_one₀ (norm_nonneg ((d.untilt : OC (p := p)) : ℂ_[p])) hd_le (n := p - 1 - i)
      nlinarith [pow_nonneg (norm_nonneg (x : ℂ_[p])) i,
                 pow_nonneg (norm_nonneg ((d.untilt : OC (p := p)) : ℂ_[p])) (p - 1 - i)]
    have hxd : ‖(x : ℂ_[p]) - ((d.untilt : OC (p := p)) : ℂ_[p])‖ < 1 := by
      rwa [norm_sub_rev]
    calc ‖(x : ℂ_[p]) - ((d.untilt : OC (p := p)) : ℂ_[p])‖ *
          ‖∑ i ∈ Finset.range p, (x : ℂ_[p]) ^ i * ((d.untilt : OC (p := p)) : ℂ_[p]) ^ (p - 1 - i)‖
        ≤ ‖(x : ℂ_[p]) - ((d.untilt : OC (p := p)) : ℂ_[p])‖ * 1 :=
          mul_le_mul_of_nonneg_left hsum_le (norm_nonneg _)
      _ < 1 := by linarith
  have hdiff_lt : ‖(((frobG • d).untilt : OC (p := p)) : ℂ_[p]) - (((d ^ p).untilt : OC (p := p)) : ℂ_[p])‖ < 1 := by
    have h1 : (((frobG • d).untilt : OC (p := p)) : ℂ_[p]) = frobG • ((d.untilt : OC (p := p)) : ℂ_[p]) := by
      have hfg : ((1, frobG) : FrobGal (p := p)) • d = frobG • d := rfl
      have hval := untilt_frobGal_smul ((1, frobG) : FrobGal (p := p)) d
      rw [hfg] at hval
      simpa using congrArg Subtype.val hval
    have h2 : (((d ^ p).untilt : OC (p := p)) : ℂ_[p]) = ((d.untilt : OC (p := p)) : ℂ_[p]) ^ p := by
      rw [map_pow]; push_cast; rfl
    rw [h1, h2]
    have hsplit : frobG • ((d.untilt : OC (p := p)) : ℂ_[p]) - ((d.untilt : OC (p := p)) : ℂ_[p]) ^ p =
        (frobG • ((d.untilt : OC (p := p)) : ℂ_[p]) - (frobG x : ℂ_[p])) +
        (((frobG x : ℂ_[p]) - (x : ℂ_[p]) ^ p) + ((x : ℂ_[p]) ^ p - ((d.untilt : OC (p := p)) : ℂ_[p]) ^ p)) := by
      abel
    rw [hsplit]
    have hφd : ‖frobG • ((d.untilt : OC (p := p)) : ℂ_[p]) - (frobG x : ℂ_[p])‖ < 1 := by
      rw [← smul_coe_Cp frobG x, ← smul_sub, norm_smul_Cp]
      exact hx_dist
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
      (max_lt hφd (lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hφx_lt hpow_lt)))
  -- Compare `(frobG • d - d ^ p).untilt` with `(frobG • d).untilt - (d ^ p).untilt` modulo `p`.
  have hp_dvd_diff : (p : OC (p := p)) ∣ (frobG • d - d ^ p).untilt - ((frobG • d).untilt - (d ^ p).untilt) := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
    change Ideal.Quotient.mk (Ideal.span {(p : OC (p := p))}) ((frobG • d - d ^ p).untilt - ((frobG • d).untilt - (d ^ p).untilt)) = 0
    rw [RingHom.map_sub, RingHom.map_sub]
    have hmk : ∀ y : OFlat (p := p),
        Ideal.Quotient.mk (Ideal.span {(p : OC (p := p))}) y.untilt = y.coeff 0 :=
      fun y => OFlat.mk_untiltRoot 0 y
    rw [hmk, hmk, hmk, map_sub, sub_self]
  have hp_norm_lt : ‖(p : ℂ_[p])‖ < 1 := by
    have hnp : ‖(p : ℚ_[p])‖ = ‖(p : ℂ_[p])‖ := by
      simpa using (norm_algebraMap' ℂ_[p] (p : ℚ_[p])).symm
    rw [← hnp, Padic.norm_p]
    exact inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr hp.out.one_lt)
  have hmod_lt : ‖(((frobG • d - d ^ p).untilt : OC (p := p)) : ℂ_[p]) -
      ((((frobG • d).untilt : OC (p := p)) : ℂ_[p]) - (((d ^ p).untilt : OC (p := p)) : ℂ_[p]))‖ < 1 := by
    rcases hp_dvd_diff with ⟨q, hq⟩
    have hcast : (((frobG • d - d ^ p).untilt : OC (p := p)) : ℂ_[p]) -
        ((((frobG • d).untilt : OC (p := p)) : ℂ_[p]) - (((d ^ p).untilt : OC (p := p)) : ℂ_[p])) =
        (p : ℂ_[p]) * ((q : OC (p := p)) : ℂ_[p]) := by
      have := congrArg Subtype.val hq
      simpa using this
    rw [hcast, norm_mul]
    calc ‖(p : ℂ_[p])‖ * ‖((q : OC (p := p)) : ℂ_[p])‖
        ≤ ‖(p : ℂ_[p])‖ * 1 := mul_le_mul_of_nonneg_left (mem_valRingCp.mp q.2) (norm_nonneg _)
      _ < 1 := by linarith
  have htot_lt : ‖(((frobG • d - d ^ p).untilt : OC (p := p)) : ℂ_[p])‖ < 1 := by
    have hsplit : (((frobG • d - d ^ p).untilt : OC (p := p)) : ℂ_[p]) =
        ((((frobG • d - d ^ p).untilt : OC (p := p)) : ℂ_[p]) -
          ((((frobG • d).untilt : OC (p := p)) : ℂ_[p]) - (((d ^ p).untilt : OC (p := p)) : ℂ_[p]))) +
        ((((frobG • d).untilt : OC (p := p)) : ℂ_[p]) - (((d ^ p).untilt : OC (p := p)) : ℂ_[p])) := by
      abel
    rw [hsplit]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hmod_lt hdiff_lt)
  linarith

set_option maxHeartbeats 1200000 in
/-- **`r = s` case of the `A_cris` key lemma (all primes `p`):** -/
theorem Acris.p_dvd_of_divFrob_sub_self_mod_p_eq
    {r : ℕ} (hr : r < p - 1)
    {x : Acris (p := p)} (hx : x ∈ Acris.pdFil (p := p) r) {c : ℤ_[p]}
    (hfrob : (p : Acris (p := p)) ∣
      Acris.divFrob r (Nat.le_of_lt hr) ⟨x, hx⟩ - x - c • Acris.tPrim (p := p) ^ r)
    (hgal : ∀ g : Gp p, (p : Acris (p := p)) ∣
      Acris.galAct g x - ((cyclotomicGp g : ℤ_[p]) ^ r) • x) :
    (p : ℤ_[p]) ∣ c := by
  have : Fact p.Prime := ⟨hp.out⟩
  by_contra hnot_dvd
  -- `c` is a unit in `ℤ_[p]`, so its image `c₀` in `OFlat` is a unit.
  have hc_unit : IsUnit c := by
    by_contra hnu
    have hlt : ‖c‖ < 1 := lt_of_le_of_ne (PadicInt.norm_le_one c)
      (fun h1 => hnu (PadicInt.isUnit_iff.mpr h1))
    by_cases hc0 : c = 0
    · subst hc0; exact hnot_dvd (dvd_zero _)
    · have hval_pos : 1 ≤ PadicInt.valuation c := by
        have hval_eq : ‖(c : ℚ_[p])‖ = (p : ℝ) ^ (-(PadicInt.valuation c : ℤ)) := by
          rw [← PadicInt.norm_def, PadicInt.norm_eq_zpow_neg_valuation hc0]
        rw [PadicInt.norm_def, hval_eq] at hlt
        by_contra hlt1
        push Not at hlt1
        have hv0 : PadicInt.valuation c = 0 := by omega
        rw [hv0] at hlt; simp at hlt
      have hnorm_le : ‖(c : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(1 : ℤ)) := by
        rw [← PadicInt.norm_def, PadicInt.norm_eq_zpow_neg_valuation hc0]
        exact zpow_le_zpow_right₀ (Nat.one_le_cast.mpr hp.out.one_lt.le) (by omega)
      have hmem := (PadicInt.norm_le_pow_iff_mem_span_pow c 1).mp (by simpa using hnorm_le)
      exact hnot_dvd (by simpa [pow_one, Ideal.mem_span_singleton] using hmem)
  have hc_res_ne : IsLocalRing.residue (OFlat (p := p))
      (WittVector.constantCoeff (algebraMap ℤ_[p] (Ainf (p := p)) c)) ≠ 0 :=
    ((hc_unit.map (algebraMap ℤ_[p] (Ainf (p := p)))).map WittVector.constantCoeff
      |>.map (IsLocalRing.residue (OFlat (p := p)))).ne_zero
  -- Step 1: Decompose `x = ofAinf (xi^r * b) + y` with `y ∈ pdFil p`.
  obtain ⟨a, y, hy_pd, hx_eq⟩ := Acris.exists_ofAinf_add_mem_pdFil x
  have hy_r : y ∈ Acris.pdFil (p := p) r := Acris.pdFil_antitone (by omega) hy_pd
  have ha_pd : Acris.ofAinf a ∈ Acris.pdFil (p := p) r := by
    have := Submodule.sub_mem _ hx hy_r
    rwa [hx_eq, add_sub_cancel_right] at this
  have hdvd_bdr : (algebraMap Ainf BdRPlus (xi (p := p))) ^ r ∣ algebraMap Ainf BdRPlus a := by
    simpa [Acris.fil, Ideal.mem_comap, Ideal.mem_span_singleton, Acris.toBdRPlus_ofAinf] using
      Acris.pdFil_le_fil r ha_pd
  have hdvd_bplus : (algebraMap Ainf BPlus (xi (p := p))) ^ r ∣ algebraMap Ainf BPlus a := by
    rw [IsScalarTower.algebraMap_apply Ainf BPlus BdRPlus] at hdvd_bdr
    exact BdRPlus.xi_pow_dvd_iff.mp hdvd_bdr
  obtain ⟨b, rfl⟩ : xi (p := p) ^ r ∣ a := xi_pow_dvd_of_algebraMap_BPlus_dvd hdvd_bplus
  -- Step 2: Decompose `u_xi` and `tPrim = ofAinf mu * u_t`.
  obtain ⟨u₀, w_xi, z_xi, hz_xi, hres_u₀, hfrob_xi⟩ := Acris.frob_ofAinf_xi_decomp (p := p)
  obtain ⟨u_t, hu_t⟩ := Acris.associated_mu_tPrim (p := p)
  obtain ⟨v_t, z_t, hz_t, huv_t⟩ := Acris.exists_ofAinf_add_mem_pdFil (u_t : Acris (p := p))
  -- Show `v_t` is a unit in `Ainf` (via `u_t⁻¹`).
  obtain ⟨v_t', z_t', hz_t', huv_t'⟩ := Acris.exists_ofAinf_add_mem_pdFil ((u_t⁻¹ : (Acris (p := p))ˣ) : Acris (p := p))
  have hv_unit : IsUnit (WittVector.constantCoeff v_t) := by
    have hmul1 : Acris.ofAinf (v_t * v_t' - 1) + (Acris.ofAinf v_t * z_t' + z_t * Acris.ofAinf v_t' + z_t * z_t') = 0 := by
      have h1 : (u_t : Acris (p := p)) * ((u_t⁻¹ : (Acris (p := p))ˣ) : Acris (p := p)) = 1 := Units.mul_inv u_t
      rw [huv_t, huv_t'] at h1
      have hsub : Acris.ofAinf (v_t * v_t' - 1) = Acris.ofAinf v_t * Acris.ofAinf v_t' - 1 := by
        rw [map_sub, map_mul, map_one]
      rw [hsub]; linear_combination h1
    have hz_mem : Acris.ofAinf v_t * z_t' + z_t * Acris.ofAinf v_t' + z_t * z_t' ∈ Acris.pdFil (p := p) p :=
      Submodule.add_mem _ (Submodule.add_mem _ (Ideal.mul_mem_left _ _ hz_t')
        (Ideal.mul_mem_right _ _ hz_t)) (Ideal.mul_mem_right _ _ hz_t)
    have hdvd := Acris.xi_pow_p_dvd_constantCoeff_of_mem_p_add_pdFil_p hz_mem (hmul1 ▸ dvd_zero _)
    obtain ⟨_, hxi_eq, _, hres_tau⟩ := oflat_constantCoeff_xi_tau_mu (p := p)
    have hres_xi : IsLocalRing.residue (OFlat (p := p)) (WittVector.constantCoeff (xi (p := p))) = 0 := by
      rw [hxi_eq, map_pow, hres_tau, zero_pow (by have := hp.out.two_le; omega)]
    have hres_mul : IsLocalRing.residue (OFlat (p := p)) (WittVector.constantCoeff v_t) *
        IsLocalRing.residue (OFlat (p := p)) (WittVector.constantCoeff v_t') = 1 := by
      rcases hdvd with ⟨q, hq⟩
      have h := congrArg (IsLocalRing.residue (OFlat (p := p))) hq
      simp only [map_sub, map_mul, map_one, map_pow, hres_xi, zero_pow hp.out.ne_zero, zero_mul] at h
      exact sub_eq_zero.mp h
    have hne : IsLocalRing.residue (OFlat (p := p)) (WittVector.constantCoeff v_t) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hres_mul; exact zero_ne_one hres_mul
    by_contra hnu
    exact hne ((IsLocalRing.residue_eq_zero_iff _).mpr ((IsLocalRing.mem_maximalIdeal _).mpr hnu))
  -- Also `((residue (constantCoeff v_t))^r)^p = (residue (constantCoeff v_t))^r` from `frob tPrim = p * tPrim`.
  have hres_vr_frob : ((IsLocalRing.residue (OFlat (p := p)) (WittVector.constantCoeff v_t)) ^ r) ^ p =
      (IsLocalRing.residue (OFlat (p := p)) (WittVector.constantCoeff v_t)) ^ r := by
    by_cases hr0 : r = 0
    · subst hr0; simp
    · have hp3 : 3 ≤ p := by omega
      have hfrob_mu : Acris.frob (Acris.ofAinf (mu (p := p))) =
          (p : Acris (p := p)) * (Acris.ofAinf u₀.val + (p : Acris (p := p)) * w_xi + z_xi) *
            Acris.ofAinf (mu (p := p)) := by
        have h1 : Acris.ofAinf (mu (p := p)) = Acris.ofAinf (xi (p := p)) * Acris.ofAinf (tau (p := p)) := by
          rw [← xi_mul_tau, map_mul]
        have h2 := (Acris.frob (p := p)).map_mul' (Acris.ofAinf (xi (p := p))) (Acris.ofAinf (tau (p := p)))
        change Acris.frob (Acris.ofAinf (xi (p := p)) * Acris.ofAinf (tau (p := p))) =
          Acris.frob (Acris.ofAinf (xi (p := p))) * Acris.frob (Acris.ofAinf (tau (p := p))) at h2
        have h3 : Acris.frob (Acris.ofAinf (tau (p := p))) = Acris.ofAinf (mu (p := p)) := by
          rw [Acris.frob, Acris.act_ofAinf]; change Acris.ofAinf (frobEnd (tau (p := p))) = _; rw [frobEnd_tau]
        rw [h1, h2, hfrob_xi, h3, ← h1]
      have hfrob_ut : Acris.frob (Acris.ofAinf (mu (p := p))) * Acris.frob (u_t : Acris (p := p)) =
          (p : Acris (p := p)) * (Acris.ofAinf (mu (p := p)) * (u_t : Acris (p := p))) := by
        have h1 : Acris.frob (Acris.ofAinf (mu (p := p)) * (u_t : Acris (p := p))) =
            Acris.frob (Acris.ofAinf (mu (p := p))) * Acris.frob (u_t : Acris (p := p)) :=
          map_mul (Acris.frob (p := p)) _ _
        rw [← h1, hu_t, Acris.frob_tPrim]
      rw [hfrob_mu] at hfrob_ut
      have hcancel : (Acris.ofAinf u₀.val + (p : Acris (p := p)) * w_xi + z_xi) *
          Acris.ofAinf (mu (p := p)) * Acris.frob (u_t : Acris (p := p)) =
          Acris.ofAinf (mu (p := p)) * (u_t : Acris (p := p)) := by
        apply Acris.p_regular (p := p)
        change (p : Acris (p := p)) * _ = (p : Acris (p := p)) * _
        linear_combination hfrob_ut
      have hp_dvd_fzt : (p : Acris (p := p)) ∣ Acris.frob z_t := by
        refine ⟨Acris.divFrob 1 (by omega) ⟨z_t, Acris.pdFil_antitone (by omega) hz_t⟩, ?_⟩
        simpa [pow_one] using (Acris.p_pow_mul_divFrob 1 (by omega)
          ⟨z_t, Acris.pdFil_antitone (by omega) hz_t⟩).symm
      rcases hp_dvd_fzt with ⟨w_zt, hw_zt⟩
      have hfrob_ut_eq : Acris.frob (u_t : Acris (p := p)) =
          Acris.ofAinf (frobEnd v_t) + (p : Acris (p := p)) * w_zt := by
        rw [huv_t]
        have h1 := (Acris.frob (p := p)).map_add' (Acris.ofAinf v_t) z_t
        change Acris.frob (Acris.ofAinf v_t + z_t) = Acris.frob (Acris.ofAinf v_t) + Acris.frob z_t at h1
        rw [h1, hw_zt, Acris.frob, Acris.act_ofAinf]; rfl
      have hdiff_mem : (p : Acris (p := p)) ∣
          Acris.ofAinf (u₀.val * mu (p := p) * frobEnd v_t - mu (p := p) * v_t) +
          (z_xi * Acris.ofAinf (mu (p := p)) * Acris.ofAinf (frobEnd v_t) - Acris.ofAinf (mu (p := p)) * z_t) := by
        refine ⟨-(w_xi * Acris.ofAinf (mu (p := p)) * (Acris.ofAinf (frobEnd v_t) + (p : Acris (p := p)) * w_zt) +
          (Acris.ofAinf u₀.val + z_xi) * Acris.ofAinf (mu (p := p)) * w_zt), ?_⟩
        have hmap : Acris.ofAinf (u₀.val * mu (p := p) * frobEnd v_t - mu (p := p) * v_t) =
            Acris.ofAinf u₀.val * Acris.ofAinf (mu (p := p)) * Acris.ofAinf (frobEnd v_t) -
              Acris.ofAinf (mu (p := p)) * Acris.ofAinf v_t := by
          simp only [map_sub, map_mul]
        rw [hmap]
        rw [hfrob_ut_eq, huv_t] at hcancel
        linear_combination hcancel
      have hz_mem : z_xi * Acris.ofAinf (mu (p := p)) * Acris.ofAinf (frobEnd v_t) -
          Acris.ofAinf (mu (p := p)) * z_t ∈ Acris.pdFil (p := p) p :=
        Submodule.sub_mem _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ hz_xi))
          (Ideal.mul_mem_left _ _ hz_t)
      have hdvd := Acris.xi_pow_p_dvd_constantCoeff_of_mem_p_add_pdFil_p hz_mem hdiff_mem
      obtain ⟨hmu_eq, hxi_eq, htau_ne, hres_tau⟩ := oflat_constantCoeff_xi_tau_mu (p := p)
      simp only [map_sub, map_mul, constantCoeff_frobEnd, hmu_eq, hxi_eq, ← pow_mul] at hdvd
      have hpow_split : (WittVector.constantCoeff (tau (p := p))) ^ ((p - 1) * p) =
          (WittVector.constantCoeff (tau (p := p))) ^ p *
          ((WittVector.constantCoeff (tau (p := p))) *
           (WittVector.constantCoeff (tau (p := p))) ^ ((p - 2) * p - 1)) := by
        rw [← _root_.pow_succ', ← pow_add]
        congr 1
        have : 1 ≤ (p - 2) * p := Nat.mul_pos (by omega) hp.out.pos
        have : (p - 1) * p = p + (p - 2) * p := by
          have h1 : p - 1 = 1 + (p - 2) := by omega
          rw [h1, add_mul, one_mul]
        omega
      rcases hdvd with ⟨q, hq⟩
      have htau_dvd : WittVector.constantCoeff (tau (p := p)) ∣
          WittVector.constantCoeff u₀.val * (WittVector.constantCoeff v_t) ^ p -
            WittVector.constantCoeff v_t := by
        refine ⟨(WittVector.constantCoeff (tau (p := p))) ^ ((p - 2) * p - 1) * q, ?_⟩
        apply mul_left_cancel₀ (pow_ne_zero p htau_ne)
        calc (WittVector.constantCoeff (tau (p := p))) ^ p *
              (WittVector.constantCoeff u₀.val * (WittVector.constantCoeff v_t) ^ p -
                WittVector.constantCoeff v_t)
            = WittVector.constantCoeff u₀.val * (WittVector.constantCoeff (tau (p := p))) ^ p *
                (WittVector.constantCoeff v_t) ^ p -
                (WittVector.constantCoeff (tau (p := p))) ^ p * WittVector.constantCoeff v_t := by ring
          _ = (WittVector.constantCoeff (tau (p := p))) ^ ((p - 1) * p) * q := hq
          _ = (WittVector.constantCoeff (tau (p := p))) ^ p *
                (WittVector.constantCoeff (tau (p := p)) *
                  ((WittVector.constantCoeff (tau (p := p))) ^ ((p - 2) * p - 1) * q)) := by
                rw [hpow_split]; ring
      rcases htau_dvd with ⟨q', hq'⟩
      have hres := congrArg (IsLocalRing.residue (OFlat (p := p))) hq'
      simp only [map_sub, map_mul, map_pow, hres_u₀, one_mul, hres_tau, zero_mul] at hres
      have hvt : (IsLocalRing.residue (OFlat (p := p)) (WittVector.constantCoeff v_t)) ^ p =
          IsLocalRing.residue (OFlat (p := p)) (WittVector.constantCoeff v_t) := sub_eq_zero.mp hres
      rw [← pow_mul, mul_comm r p, pow_mul, hvt]
  -- Step 3: Compute `divFrob r x` and apply the bridge lemma to `hfrob`.
  have hdiv_a : Acris.divFrob r (Nat.le_of_lt hr) ⟨Acris.ofAinf (xi (p := p) ^ r * b), ha_pd⟩ =
      (Acris.ofAinf u₀.val + (p : Acris (p := p)) * w_xi + z_xi) ^ r * Acris.ofAinf (frobEnd b) := by
    apply Acris.p_pow_regular (p := p) r
    change (p : Acris (p := p)) ^ r * Acris.divFrob r (Nat.le_of_lt hr) ⟨Acris.ofAinf (xi (p := p) ^ r * b), ha_pd⟩ = _
    rw [Acris.p_pow_mul_divFrob]
    change Acris.frob (Acris.ofAinf (xi (p := p) ^ r * b)) =
      (p : Acris (p := p)) ^ r * ((Acris.ofAinf u₀.val + (p : Acris (p := p)) * w_xi + z_xi) ^ r * Acris.ofAinf (frobEnd b))
    have hmul : Acris.ofAinf (xi (p := p) ^ r * b) = (Acris.ofAinf (xi (p := p))) ^ r * Acris.ofAinf b := by
      rw [map_mul, map_pow]
    rw [hmul]
    have hf1 := (Acris.frob (p := p)).map_mul' ((Acris.ofAinf (xi (p := p))) ^ r) (Acris.ofAinf b)
    change Acris.frob ((Acris.ofAinf (xi (p := p))) ^ r * Acris.ofAinf b) =
      Acris.frob ((Acris.ofAinf (xi (p := p))) ^ r) * Acris.frob (Acris.ofAinf b) at hf1
    have hf2 : Acris.frob ((Acris.ofAinf (xi (p := p))) ^ r) = (Acris.frob (Acris.ofAinf (xi (p := p)))) ^ r :=
      map_pow (Acris.frob (p := p)) _ r
    have hf3 : Acris.frob (Acris.ofAinf b) = Acris.ofAinf (frobEnd b) := by
      rw [Acris.frob, Acris.act_ofAinf]; rfl
    rw [hf1, hf2, hfrob_xi, mul_pow, hf3, mul_assoc]
  -- Expand `(ofAinf u₀ + p * w_xi + z_xi)^r` as `ofAinf (u₀^r) + p * (...) + (mem pdFil p)`.
  have hexp_u : ∀ m : ℕ, ∃ (w₁ z₁ : Acris (p := p)), z₁ ∈ Acris.pdFil (p := p) p ∧
      (Acris.ofAinf u₀.val + (p : Acris (p := p)) * w_xi + z_xi) ^ m =
        Acris.ofAinf (u₀.val ^ m) + (p : Acris (p := p)) * w₁ + z₁ := by
    intro m
    induction m with
    | zero => exact ⟨0, 0, Submodule.zero_mem _, by simp⟩
    | succ k ih =>
      obtain ⟨w₁, z₁, hz₁, hk⟩ := ih
      refine ⟨(Acris.ofAinf (u₀.val ^ k) + (p : Acris (p := p)) * w₁ + z₁) * w_xi +
          w₁ * (Acris.ofAinf u₀.val + z_xi),
        Acris.ofAinf (u₀.val ^ k) * z_xi + z₁ * (Acris.ofAinf u₀.val + z_xi),
        Submodule.add_mem _ (Ideal.mul_mem_left _ _ hz_xi) (Ideal.mul_mem_right _ _ hz₁), ?_⟩
      have hu1 : Acris.ofAinf (u₀.val ^ (k + 1)) =
          Acris.ofAinf (u₀.val ^ k) * Acris.ofAinf u₀.val := by
        rw [pow_succ, map_mul]
      rw [pow_succ, hk, hu1]
      ring
  obtain ⟨w₁, z₁, hz₁, hu_pow⟩ := hexp_u r
  -- Expand `tPrim ^ r = (ofAinf mu * (ofAinf v_t + z_t)) ^ r` as `ofAinf ((mu * v_t)^r) + (mem pdFil p)`.
  have hexp_t : ∀ m : ℕ, ∃ z₂ : Acris (p := p), z₂ ∈ Acris.pdFil (p := p) p ∧
      Acris.tPrim (p := p) ^ m = Acris.ofAinf ((mu (p := p) * v_t) ^ m) + z₂ := by
    have ht1 : Acris.tPrim (p := p) = Acris.ofAinf (mu (p := p) * v_t) + Acris.ofAinf (mu (p := p)) * z_t := by
      rw [← hu_t, huv_t, map_mul, mul_add]
    have hzt1 : Acris.ofAinf (mu (p := p)) * z_t ∈ Acris.pdFil (p := p) p := Ideal.mul_mem_left _ _ hz_t
    intro m
    rw [ht1]
    induction m with
    | zero => exact ⟨0, Submodule.zero_mem _, by simp⟩
    | succ k ih =>
      obtain ⟨z₂, hz₂, hk⟩ := ih
      refine ⟨Acris.ofAinf ((mu (p := p) * v_t) ^ k) * (Acris.ofAinf (mu (p := p)) * z_t) +
          z₂ * (Acris.ofAinf (mu (p := p) * v_t) + Acris.ofAinf (mu (p := p)) * z_t),
        Submodule.add_mem _ (Ideal.mul_mem_left _ _ hzt1) (Ideal.mul_mem_right _ _ hz₂), ?_⟩
      have hmv : Acris.ofAinf ((mu (p := p) * v_t) ^ (k + 1)) =
          Acris.ofAinf ((mu (p := p) * v_t) ^ k) * Acris.ofAinf (mu (p := p) * v_t) := by
        rw [pow_succ, map_mul]
      rw [pow_succ, hk, hmv]
      ring
  obtain ⟨z₂, hz₂, ht_pow⟩ := hexp_t r
  -- Apply bridge lemma to `hfrob`.
  have hdiv_x : Acris.divFrob r (Nat.le_of_lt hr) ⟨x, hx⟩ =
      Acris.divFrob r (Nat.le_of_lt hr) ⟨Acris.ofAinf (xi (p := p) ^ r * b), ha_pd⟩ +
      Acris.divFrob r (Nat.le_of_lt hr) ⟨y, hy_r⟩ := by
    have hsub : (⟨x, hx⟩ : Acris.pdFil (p := p) r) = ⟨Acris.ofAinf (xi (p := p) ^ r * b), ha_pd⟩ + ⟨y, hy_r⟩ :=
      Subtype.ext hx_eq
    rw [hsub, map_add]
  obtain ⟨wy, hwy⟩ := Acris.p_dvd_divFrob_of_mem_pdFil_p hr hy_pd
  have hfrob_oflat : (WittVector.constantCoeff (xi (p := p))) ^ p ∣
      WittVector.constantCoeff (u₀.val ^ r * frobEnd b - xi (p := p) ^ r * b -
        algebraMap ℤ_[p] (Ainf (p := p)) c * (mu (p := p) * v_t) ^ r) := by
    have hmem_z : z₁ * Acris.ofAinf (frobEnd b) - y - c • z₂ ∈ Acris.pdFil (p := p) p :=
      Submodule.sub_mem _ (Submodule.sub_mem _ (Ideal.mul_mem_right _ _ hz₁) hy_pd)
        (by rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ hz₂)
    refine Acris.xi_pow_p_dvd_constantCoeff_of_mem_p_add_pdFil_p hmem_z ?_
    rcases hfrob with ⟨wf, hwf⟩
    refine ⟨wf - w₁ * Acris.ofAinf (frobEnd b) - wy, ?_⟩
    have hmap : Acris.ofAinf (u₀.val ^ r * frobEnd b - xi (p := p) ^ r * b -
        algebraMap ℤ_[p] (Ainf (p := p)) c * (mu (p := p) * v_t) ^ r) =
        Acris.ofAinf (u₀.val ^ r) * Acris.ofAinf (frobEnd b) -
          Acris.ofAinf (xi (p := p) ^ r * b) -
          c • Acris.ofAinf ((mu (p := p) * v_t) ^ r) := by
      simp only [map_sub, map_mul, Algebra.smul_def, AlgHom.commutes]
    rw [hmap]
    rw [hdiv_x, hdiv_a, hu_pow, hwy, hx_eq, ht_pow, smul_add] at hwf
    linear_combination hwf
  -- Step 4: Set `τ₀, ξ₀, μ₀, b₀, u₀c, v₀c, c₀` in `OFlat` and show `b₀ = (τ₀ * v₀c)^r * d'` with `IsUnit d'`.
  obtain ⟨hmu_eq, hxi_eq, htau_ne, hres_tau⟩ := oflat_constantCoeff_xi_tau_mu (p := p)
  set τ₀ := WittVector.constantCoeff (tau (p := p))
  set b₀ := WittVector.constantCoeff b
  set u₀c := WittVector.constantCoeff u₀.val
  set v₀c := WittVector.constantCoeff v_t
  set c₀ := WittVector.constantCoeff (algebraMap ℤ_[p] (Ainf (p := p)) c)
  have hfrob_oflat' : τ₀ ^ (p * (p - 1)) ∣
      u₀c ^ r * b₀ ^ p - τ₀ ^ (r * (p - 1)) * b₀ - c₀ * (τ₀ ^ p * v₀c) ^ r := by
    simp only [map_sub, map_mul, map_pow, constantCoeff_frobEnd, hmu_eq, hxi_eq, ← pow_mul] at hfrob_oflat
    rw [mul_comm (p - 1) p, mul_comm (p - 1) r] at hfrob_oflat
    exact hfrob_oflat
  have hc₀_unit : IsUnit c₀ := by
    by_contra hnu
    exact hc_res_ne ((IsLocalRing.residue_eq_zero_iff _).mpr ((IsLocalRing.mem_maximalIdeal _).mpr hnu))
  have hu₀_unit : IsUnit u₀c := u₀.isUnit.map WittVector.constantCoeff
  -- Show `τ₀ ^ r ∣ b₀` using `ValuationRing (OFlat (p := p))`.
  have htau_r_dvd_b₀ : τ₀ ^ r ∣ b₀ := by
    by_contra hndvd
    have hb_dvd : b₀ ∣ τ₀ ^ r := (ValuationRing.dvd_total (τ₀ ^ r) b₀).resolve_left hndvd
    rcases hb_dvd with ⟨q, hq⟩
    have hq_nu : ¬ IsUnit q := by
      intro hqu
      rcases hqu.exists_right_inv with ⟨qi, hqi⟩
      exact hndvd ⟨qi, by rw [hq, mul_assoc, hqi, mul_one]⟩
    have hq_res : IsLocalRing.residue (OFlat (p := p)) q = 0 :=
      (IsLocalRing.residue_eq_zero_iff _).mpr ((IsLocalRing.mem_maximalIdeal _).mpr hq_nu)
    have hb₀_ne : b₀ ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at hq
      exact pow_ne_zero r htau_ne hq
    -- Every term except `u₀c ^ r * b₀ ^ p` is divisible by `b₀ ^ p * q` (or `b₀ ^ p * τ₀`).
    have h1 : b₀ ^ p * q ∣ τ₀ ^ (r * (p - 1)) * b₀ := by
      have : τ₀ ^ (r * (p - 1)) * b₀ = b₀ ^ p * q ^ (p - 1) := by
        rw [pow_mul, hq, mul_pow]
        have hbp : b₀ ^ (p - 1) * b₀ = b₀ ^ p := by rw [← _root_.pow_succ, Nat.sub_add_cancel hp.out.pos]
        linear_combination q ^ (p - 1) * hbp
      rw [this]
      refine ⟨q ^ (p - 2), ?_⟩
      have hq1 : q * q ^ (p - 2) = q ^ (p - 1) := by
        rw [← _root_.pow_succ']; congr 1; have := hp.out.two_le; omega
      rw [mul_assoc, hq1]
    have h2 : b₀ ^ p * q ∣ c₀ * (τ₀ ^ p * v₀c) ^ r := by
      have : (τ₀ ^ p * v₀c) ^ r = b₀ ^ p * q ^ p * v₀c ^ r := by
        rw [mul_pow, ← pow_mul, mul_comm p r, pow_mul, hq, mul_pow]
      rw [this]
      refine ⟨c₀ * q ^ (p - 1) * v₀c ^ r, ?_⟩
      have hqp : q ^ p = q * q ^ (p - 1) := by rw [← _root_.pow_succ', Nat.sub_add_cancel hp.out.pos]
      rw [hqp]; ring
    have h3 : b₀ ^ p * q ∣ τ₀ ^ (p * (p - 1)) := by
      have hle : p * r ≤ p * (p - 1) := Nat.mul_le_mul_left p (Nat.le_of_lt hr)
      have hsplit : τ₀ ^ (p * (p - 1)) = τ₀ ^ (p * r) * τ₀ ^ (p * (p - 1) - p * r) := by
        rw [← pow_add, Nat.add_sub_of_le hle]
      rw [hsplit, mul_comm p r, pow_mul, hq, mul_pow]
      have hqp : q ^ p = q * q ^ (p - 1) := by rw [← _root_.pow_succ', Nat.sub_add_cancel hp.out.pos]
      rw [hqp]
      exact ⟨q ^ (p - 1) * τ₀ ^ (p * (p - 1) - p * r), by ring⟩
    have hdvd_u : b₀ ^ p * q ∣ u₀c ^ r * b₀ ^ p := by
      have hsub := dvd_add (dvd_add (h3.trans hfrob_oflat') h2) h1
      simpa [sub_add_cancel] using hsub
    rcases hdvd_u with ⟨w, hw⟩
    have hcancel : u₀c ^ r = q * w := by
      apply mul_right_cancel₀ (pow_ne_zero p hb₀_ne)
      linear_combination hw
    have hres := congrArg (IsLocalRing.residue (OFlat (p := p))) hcancel
    rw [map_mul, hq_res, zero_mul] at hres
    exact ((hu₀_unit.pow r).map (IsLocalRing.residue (OFlat (p := p)))).ne_zero hres
  rcases htau_r_dvd_b₀ with ⟨d, hd_eq⟩
  -- Cancel `τ₀ ^ (p * r)` from `hfrob_oflat'`.
  have htau_dvd_eq : τ₀ ∣ u₀c ^ r * d ^ p - d - c₀ * v₀c ^ r := by
    rcases hfrob_oflat' with ⟨q, hq⟩
    have hpow_le : p * r + 1 ≤ p * (p - 1) := by
      have : r + 1 ≤ p - 1 := hr
      have h1 : p * (r + 1) ≤ p * (p - 1) := Nat.mul_le_mul_left p this
      have h2 : p * (r + 1) = p * r + p := by ring
      have := hp.out.two_le; omega
    have hsplit : τ₀ ^ (p * (p - 1)) = τ₀ ^ (p * r) * (τ₀ * τ₀ ^ (p * (p - 1) - (p * r + 1))) := by
      rw [← _root_.pow_succ', ← pow_add]; congr 1; omega
    refine ⟨τ₀ ^ (p * (p - 1) - (p * r + 1)) * q, ?_⟩
    apply mul_left_cancel₀ (pow_ne_zero (p * r) htau_ne)
    have hrew1 : u₀c ^ r * b₀ ^ p = τ₀ ^ (p * r) * (u₀c ^ r * d ^ p) := by
      rw [hd_eq, mul_pow, ← pow_mul, mul_comm r p]; ring
    have hrew2 : τ₀ ^ (r * (p - 1)) * b₀ = τ₀ ^ (p * r) * d := by
      rw [hd_eq, ← mul_assoc, ← pow_add]
      have hexp : r * (p - 1) + r = p * r := by
        have := hp.out.pos
        calc r * (p - 1) + r = r * (p - 1 + 1) := by ring
          _ = r * p := by rw [Nat.sub_add_cancel this]
          _ = p * r := mul_comm r p
      rw [hexp]
    have hrew3 : c₀ * (τ₀ ^ p * v₀c) ^ r = τ₀ ^ (p * r) * (c₀ * v₀c ^ r) := by
      rw [mul_pow, ← pow_mul]; ring
    calc τ₀ ^ (p * r) * (u₀c ^ r * d ^ p - d - c₀ * v₀c ^ r)
        = u₀c ^ r * b₀ ^ p - τ₀ ^ (r * (p - 1)) * b₀ - c₀ * (τ₀ ^ p * v₀c) ^ r := by
          rw [hrew1, hrew2, hrew3]; ring
      _ = τ₀ ^ (p * (p - 1)) * q := hq
      _ = τ₀ ^ (p * r) * (τ₀ * (τ₀ ^ (p * (p - 1) - (p * r + 1)) * q)) := by rw [hsplit]; ring
  -- Step 5: Pick Frobenius `frobG ∈ Gp p` (`IsFrob (intQpBar p) p frobG`) and apply `hgal frobG`.
  obtain ⟨frobG, hfrobG_frob⟩ := (isLocalGalois_padic (p := p)).frobenius_spec.1
  have hfrobG : IsFrob (intQpBar p) p frobG := by simpa [Selmer.residueCard_padic] using hfrobG_frob
  -- Apply bridge lemma to `hgal frobG` and to `Acris.galAct_tPrim_pow r frobG`.
  have hgal_oflat : τ₀ ^ (p * (p - 1)) ∣
      frobG • (τ₀ ^ (p * r) * d) -
        WittVector.constantCoeff (algebraMap ℤ_[p] (Ainf (p := p)) ((cyclotomicGp frobG : ℤ_[p]) ^ r)) *
          (τ₀ ^ (p * r) * d) := by
    have hgal_x : (p : Acris (p := p)) ∣
        Acris.ofAinf (frobG • (xi (p := p) ^ r * b) -
          algebraMap ℤ_[p] (Ainf (p := p)) ((cyclotomicGp frobG : ℤ_[p]) ^ r) * (xi (p := p) ^ r * b)) +
        (Acris.galAct frobG y - ((cyclotomicGp frobG : ℤ_[p]) ^ r) • y) := by
      rcases hgal frobG with ⟨wg, hwg⟩
      refine ⟨wg, ?_⟩
      have hmap : Acris.ofAinf (frobG • (xi (p := p) ^ r * b) -
          algebraMap ℤ_[p] (Ainf (p := p)) ((cyclotomicGp frobG : ℤ_[p]) ^ r) * (xi (p := p) ^ r * b)) =
          Acris.galAct frobG (Acris.ofAinf (xi (p := p) ^ r * b)) -
          ((cyclotomicGp frobG : ℤ_[p]) ^ r) • Acris.ofAinf (xi (p := p) ^ r * b) := by
        rw [map_sub, map_mul, Algebra.smul_def, AlgHom.commutes]
        congr 1
        exact (Acris.act_ofAinf (1, frobG) (xi (p := p) ^ r * b)).symm
      rw [hmap]
      have hgx : Acris.galAct frobG x = Acris.galAct frobG (Acris.ofAinf (xi (p := p) ^ r * b)) + Acris.galAct frobG y := by
        rw [hx_eq]; exact (Acris.galAct (p := p) frobG).map_add' _ _
      rw [hgx, hx_eq, smul_add] at hwg
      linear_combination hwg
    have hy_gal : Acris.galAct frobG y - ((cyclotomicGp frobG : ℤ_[p]) ^ r) • y ∈ Acris.pdFil (p := p) p :=
      Submodule.sub_mem _ (Acris.galAct_mem_pdFil frobG p hy_pd)
        (by rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ hy_pd)
    have hdvd := Acris.xi_pow_p_dvd_constantCoeff_of_mem_p_add_pdFil_p hy_gal hgal_x
    have hcc_smul : WittVector.constantCoeff (frobG • (xi (p := p) ^ r * b)) =
        frobG • (τ₀ ^ (p * r) * d) := by
      have h1 : WittVector.constantCoeff (frobG • (xi (p := p) ^ r * b)) =
          frobG • WittVector.constantCoeff (xi (p := p) ^ r * b) := rfl
      rw [h1, map_mul, map_pow, hxi_eq, ← pow_mul, show WittVector.constantCoeff b = b₀ from rfl,
        hd_eq, ← mul_assoc, ← pow_add]
      have hexp : (p - 1) * r + r = p * r := by
        have := hp.out.pos
        calc (p - 1) * r + r = (p - 1 + 1) * r := by ring
          _ = p * r := by rw [Nat.sub_add_cancel this]
      rw [hexp]
    have hcc_rhs : WittVector.constantCoeff (xi (p := p) ^ r * b) = τ₀ ^ (p * r) * d := by
      rw [map_mul, map_pow, hxi_eq, ← pow_mul, show WittVector.constantCoeff b = b₀ from rfl,
        hd_eq, ← mul_assoc, ← pow_add]
      have hexp : (p - 1) * r + r = p * r := by
        have := hp.out.pos
        calc (p - 1) * r + r = (p - 1 + 1) * r := by ring
          _ = p * r := by rw [Nat.sub_add_cancel this]
      rw [hexp]
    rw [map_sub, map_mul, hcc_smul, hcc_rhs, hxi_eq, ← pow_mul, mul_comm (p - 1) p] at hdvd
    exact hdvd
  -- Also apply bridge lemma to `Acris.galAct_tPrim_pow r frobG`.
  have hgal_t : τ₀ ^ (p * (p - 1)) ∣
      frobG • (τ₀ ^ (p * r) * v₀c ^ r) -
        WittVector.constantCoeff (algebraMap ℤ_[p] (Ainf (p := p)) ((cyclotomicGp frobG : ℤ_[p]) ^ r)) *
          (τ₀ ^ (p * r) * v₀c ^ r) := by
    have hgt : Acris.ofAinf (frobG • ((mu (p := p) * v_t) ^ r) -
        algebraMap ℤ_[p] (Ainf (p := p)) ((cyclotomicGp frobG : ℤ_[p]) ^ r) * (mu (p := p) * v_t) ^ r) +
        (Acris.galAct frobG z₂ - ((cyclotomicGp frobG : ℤ_[p]) ^ r) • z₂) = 0 := by
      have h1 := Acris.galAct_tPrim_pow (p := p) r frobG
      rw [ht_pow] at h1
      have hadd := (Acris.galAct (p := p) frobG).map_add' (Acris.ofAinf ((mu (p := p) * v_t) ^ r)) z₂
      change Acris.galAct frobG (_ + z₂) = Acris.galAct frobG _ + Acris.galAct frobG z₂ at hadd
      rw [hadd, smul_add] at h1
      have hmap : Acris.ofAinf (frobG • ((mu (p := p) * v_t) ^ r) -
          algebraMap ℤ_[p] (Ainf (p := p)) ((cyclotomicGp frobG : ℤ_[p]) ^ r) * (mu (p := p) * v_t) ^ r) =
          Acris.galAct frobG (Acris.ofAinf ((mu (p := p) * v_t) ^ r)) -
          ((cyclotomicGp frobG : ℤ_[p]) ^ r) • Acris.ofAinf ((mu (p := p) * v_t) ^ r) := by
        rw [map_sub, map_mul, Algebra.smul_def, AlgHom.commutes]
        congr 1
        exact (Acris.act_ofAinf (1, frobG) ((mu (p := p) * v_t) ^ r)).symm
      rw [hmap]; linear_combination h1
    have hz₂_gal : Acris.galAct frobG z₂ - ((cyclotomicGp frobG : ℤ_[p]) ^ r) • z₂ ∈ Acris.pdFil (p := p) p :=
      Submodule.sub_mem _ (Acris.galAct_mem_pdFil frobG p hz₂)
        (by rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ hz₂)
    have hdvd := Acris.xi_pow_p_dvd_constantCoeff_of_mem_p_add_pdFil_p hz₂_gal (hgt ▸ dvd_zero _)
    have hcc_t : WittVector.constantCoeff ((mu (p := p) * v_t) ^ r) = τ₀ ^ (p * r) * v₀c ^ r := by
      rw [map_pow, map_mul, hmu_eq, mul_pow, ← pow_mul]
    have hcc_smul : WittVector.constantCoeff (frobG • ((mu (p := p) * v_t) ^ r)) = frobG • (τ₀ ^ (p * r) * v₀c ^ r) := by
      change frobG • WittVector.constantCoeff ((mu (p := p) * v_t) ^ r) = _; rw [hcc_t]
    rw [map_sub, map_mul, hcc_smul, hcc_t, hxi_eq, ← pow_mul, mul_comm (p - 1) p] at hdvd
    exact hdvd
  -- Combine `hgal_oflat` and `hgal_t` to get `residue (frobG • (d * v₀c⁻¹^r)) = residue (d * v₀c⁻¹^r)`.
  rcases hv_unit.exists_right_inv with ⟨v₀inv, hv₀inv⟩
  set d' : OFlat (p := p) := d * v₀inv ^ r
  have hd_eq' : d = v₀c ^ r * d' := by
    dsimp only [d']
    calc d = d * 1 := (mul_one d).symm
      _ = d * (v₀c * v₀inv) ^ r := by rw [hv₀inv, one_pow]
      _ = v₀c ^ r * (d * v₀inv ^ r) := by rw [mul_pow]; ring
  set χ₀ := WittVector.constantCoeff (algebraMap ℤ_[p] (Ainf (p := p)) ((cyclotomicGp frobG : ℤ_[p]) ^ r))
  have hχ₀_unit : IsUnit χ₀ :=
    (((cyclotomicGp frobG).isUnit.pow r).map (algebraMap ℤ_[p] (Ainf (p := p)))).map WittVector.constantCoeff
  have hgal_d' : τ₀ ^ (p * (p - 1)) ∣ (frobG • (τ₀ ^ (p * r) * v₀c ^ r)) * (frobG • d' - d') := by
    have h1 : frobG • (τ₀ ^ (p * r) * d) = (frobG • (τ₀ ^ (p * r) * v₀c ^ r)) * (frobG • d') := by
      rw [hd_eq', show τ₀ ^ (p * r) * (v₀c ^ r * d') = (τ₀ ^ (p * r) * v₀c ^ r) * d' by ring, smul_mul']
    have h2 : (frobG • (τ₀ ^ (p * r) * v₀c ^ r)) * (frobG • d' - d') =
        (frobG • (τ₀ ^ (p * r) * d) - χ₀ * (τ₀ ^ (p * r) * d)) -
        d' * (frobG • (τ₀ ^ (p * r) * v₀c ^ r) - χ₀ * (τ₀ ^ (p * r) * v₀c ^ r)) := by
      rw [h1, hd_eq']; ring
    rw [h2]
    exact dvd_sub hgal_oflat (dvd_mul_of_dvd_right hgal_t d')
  have hgal_d'' : τ₀ ^ (p * (p - 1)) ∣ χ₀ * (τ₀ ^ (p * r) * v₀c ^ r) * (frobG • d' - d') := by
    have hsplit : χ₀ * (τ₀ ^ (p * r) * v₀c ^ r) * (frobG • d' - d') =
        (frobG • (τ₀ ^ (p * r) * v₀c ^ r)) * (frobG • d' - d') -
        (frobG • (τ₀ ^ (p * r) * v₀c ^ r) - χ₀ * (τ₀ ^ (p * r) * v₀c ^ r)) * (frobG • d' - d') := by ring
    rw [hsplit]
    exact dvd_sub hgal_d' (dvd_mul_of_dvd_left hgal_t _)
  have htau_dvd_d' : τ₀ ∣ frobG • d' - d' := by
    rcases hgal_d'' with ⟨q, hq⟩
    have hpow_le : p * r + 1 ≤ p * (p - 1) := by
      have : r + 1 ≤ p - 1 := hr
      have h1 : p * (r + 1) ≤ p * (p - 1) := Nat.mul_le_mul_left p this
      have h2 : p * (r + 1) = p * r + p := by ring
      have := hp.out.two_le; omega
    have hsplit : τ₀ ^ (p * (p - 1)) = τ₀ ^ (p * r) * (τ₀ * τ₀ ^ (p * (p - 1) - (p * r + 1))) := by
      rw [← _root_.pow_succ', ← pow_add]; congr 1; omega
    rcases hχ₀_unit.exists_left_inv with ⟨χinv, hχinv⟩
    refine ⟨χinv * v₀inv ^ r * τ₀ ^ (p * (p - 1) - (p * r + 1)) * q, ?_⟩
    have hcancel : χ₀ * v₀c ^ r * (frobG • d' - d') = τ₀ * (τ₀ ^ (p * (p - 1) - (p * r + 1)) * q) := by
      apply mul_left_cancel₀ (pow_ne_zero (p * r) htau_ne)
      calc τ₀ ^ (p * r) * (χ₀ * v₀c ^ r * (frobG • d' - d'))
          = χ₀ * (τ₀ ^ (p * r) * v₀c ^ r) * (frobG • d' - d') := by ring
        _ = τ₀ ^ (p * (p - 1)) * q := hq
        _ = τ₀ ^ (p * r) * (τ₀ * (τ₀ ^ (p * (p - 1) - (p * r + 1)) * q)) := by rw [hsplit]; ring
    calc frobG • d' - d'
        = (χinv * χ₀) * (v₀inv * v₀c) ^ r * (frobG • d' - d') := by
          rw [hχinv, mul_comm v₀inv v₀c, hv₀inv, one_pow, one_mul, one_mul]
      _ = χinv * v₀inv ^ r * (χ₀ * v₀c ^ r * (frobG • d' - d')) := by rw [mul_pow]; ring
      _ = χinv * v₀inv ^ r * (τ₀ * (τ₀ ^ (p * (p - 1) - (p * r + 1)) * q)) := by rw [hcancel]
      _ = τ₀ * (χinv * v₀inv ^ r * τ₀ ^ (p * (p - 1) - (p * r + 1)) * q) := by ring
  -- Now reduce `htau_dvd_d'` and `htau_dvd_eq` modulo `m_{OFlat}`.
  have hres_d'_fix : (IsLocalRing.residue (OFlat (p := p)) d') ^ p =
      IsLocalRing.residue (OFlat (p := p)) d' := by
    rw [← residue_smul_of_isFrob hfrobG d']
    rcases htau_dvd_d' with ⟨q, hq⟩
    have h := congrArg (IsLocalRing.residue (OFlat (p := p))) hq
    rw [map_sub, map_mul (IsLocalRing.residue (OFlat (p := p))) τ₀ q, hres_tau, zero_mul] at h
    exact sub_eq_zero.mp h
  rcases htau_dvd_eq with ⟨q, hq⟩
  have hres_eq := congrArg (IsLocalRing.residue (OFlat (p := p))) hq
  rw [hd_eq'] at hres_eq
  simp only [map_sub, map_mul, map_pow, hres_u₀, one_pow, one_mul, hres_tau, zero_mul] at hres_eq
  rw [mul_pow, hres_vr_frob, hres_d'_fix] at hres_eq
  have hc_zero : IsLocalRing.residue (OFlat (p := p)) c₀ *
      (IsLocalRing.residue (OFlat (p := p)) v₀c) ^ r = 0 := by
    linear_combination -hres_eq
  have hv_res_ne : (IsLocalRing.residue (OFlat (p := p)) v₀c) ^ r ≠ 0 :=
    ((hv_unit.map (IsLocalRing.residue (OFlat (p := p)))).pow r).ne_zero
  exact (mul_ne_zero hc_res_ne hv_res_ne) hc_zero

end AcrisOFlatBridge

/-! ### Section 3c: The `r < s` Case (`p ≥ 5` via Ax + `p = 3` via Explicit Kummer) -/

section AcrisLtCase

variable {p : ℕ} [hp : ThePrime p]

/-- For `x : OFlat`, `(x.untiltRoot 1) ^ p = x.untilt`. -/
private lemma untiltRoot_one_pow (x : OFlat (p := p)) :
    (x.untiltRoot 1) ^ p = x.untilt := by
  have : Fact p.Prime := ⟨hp.out⟩
  change (PreTilt.untilt ((frobeniusEquiv (PreTilt (OC (p := p)) p) p).symm x)) ^ p = PreTilt.untilt x
  rw [← map_pow]
  congr 1
  change (frobeniusEquiv (PreTilt (OC (p := p)) p) p) ((frobeniusEquiv (PreTilt (OC (p := p)) p) p).symm x) = x
  exact (frobeniusEquiv (PreTilt (OC (p := p)) p) p).apply_symm_apply x

/-- For `g : Gp p` and `x : OFlat`, `(g • x).coeff 1 = mk (g • x.untiltRoot 1)` in `OC / (p)`. -/
private lemma coeff_one_smul_oflat (g : Gp p) (x : OFlat (p := p)) :
    (g • x).coeff 1 = Ideal.Quotient.mk (Ideal.span {(p : OC (p := p))}) (g • x.untiltRoot 1) := by
  have : Fact p.Prime := ⟨hp.out⟩
  have hsm : g • x = tiltMap (MulSemiringAction.toRingHom (Gp p) (OC (p := p)) g) x := pow_one _
  exact (congrArg (fun y : OFlat (p := p) => y.coeff 1) hsm).trans
    (coeff_tiltMap _ (x.mk_untiltRoot 1)).symm

/-- `xi.constantCoeff.untilt` is a unit multiple of `p` in `OC`, so `‖xi.constantCoeff.untilt‖ = ‖p‖`
and `(xi.constantCoeff ^ p).coeff 1 = 0`. -/
private lemma xi_constantCoeff_untilt_props :
    ‖(((WittVector.constantCoeff (xi (p := p))).untilt : OC (p := p)) : ℂ_[p])‖ = ‖(p : ℂ_[p])‖ ∧
    ((WittVector.constantCoeff (xi (p := p))) ^ p).coeff 1 = 0 := by
  have : Fact p.Prime := ⟨hp.out⟩
  have hdvd1 : (WittVector.constantCoeff (xi (p := p))).untilt ∣ (p : OC (p := p)) :=
    untilt_constantCoeff_xi_dvd_p
  have hdvd2 : (p : OC (p := p)) ∣ (WittVector.constantCoeff (xi (p := p))).untilt := by
    obtain ⟨u, hu⟩ : ∃ u : (Ainf (p := p))ˣ,
        (p : Ainf (p := p)) * u.val = xi (p := p) - WittVector.teichmuller p (WittVector.constantCoeff (xi (p := p))) :=
      associated_p_xi_sub_teichmuller
    have hth := congrArg (theta (p := p)) hu
    rw [map_mul, map_natCast, map_sub, theta_xi, zero_sub, theta_teichmuller] at hth
    exact ⟨-theta u.val, by linear_combination hth⟩
  have hnorm_eq : ‖(((WittVector.constantCoeff (xi (p := p))).untilt : OC (p := p)) : ℂ_[p])‖ = ‖(p : ℂ_[p])‖ := by
    apply le_antisymm
    · rcases hdvd2 with ⟨q, hq⟩
      have hcast : (((WittVector.constantCoeff (xi (p := p))).untilt : OC (p := p)) : ℂ_[p]) =
          (p : ℂ_[p]) * ((q : OC (p := p)) : ℂ_[p]) := by
        simpa using congrArg Subtype.val hq
      rw [hcast, norm_mul]
      calc ‖(p : ℂ_[p])‖ * ‖((q : OC (p := p)) : ℂ_[p])‖
          ≤ ‖(p : ℂ_[p])‖ * 1 := mul_le_mul_of_nonneg_left (mem_valRingCp.mp q.2) (norm_nonneg _)
        _ = ‖(p : ℂ_[p])‖ := mul_one _
    · rcases hdvd1 with ⟨q, hq⟩
      have hcast : (p : ℂ_[p]) =
          (((WittVector.constantCoeff (xi (p := p))).untilt : OC (p := p)) : ℂ_[p]) * ((q : OC (p := p)) : ℂ_[p]) := by
        simpa using congrArg Subtype.val hq
      rw [hcast, norm_mul]
      calc ‖(((WittVector.constantCoeff (xi (p := p))).untilt : OC (p := p)) : ℂ_[p])‖ * ‖((q : OC (p := p)) : ℂ_[p])‖
          ≤ ‖(((WittVector.constantCoeff (xi (p := p))).untilt : OC (p := p)) : ℂ_[p])‖ * 1 :=
            mul_le_mul_of_nonneg_left (mem_valRingCp.mp q.2) (norm_nonneg _)
        _ = ‖(((WittVector.constantCoeff (xi (p := p))).untilt : OC (p := p)) : ℂ_[p])‖ := mul_one _
  refine ⟨hnorm_eq, ?_⟩
  rw [map_pow, PreTilt.coeff_pow_p, ← OFlat.mk_untiltRoot 0]
  change Ideal.Quotient.mk (Ideal.span {(p : OC (p := p))}) (WittVector.constantCoeff (xi (p := p))).untilt = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact hdvd2

set_option maxHeartbeats 2000000 in
/-- **Key `r = 0` impossibility for `5 ≤ p`:**
For `5 ≤ p` and `1 ≤ k < p - 1`, there is no `x ∈ Acris.pdFil k` with
`φ_k(x) - x ≡ 1 (mod p)` and `g • x ≡ x (mod p)` for all `g : Gp p`. -/
private lemma Acris.not_exists_divFrob_sub_self_eq_one_of_five_le
    (hp5 : 5 ≤ p) {k : ℕ} (hk1 : 1 ≤ k) (hk : k < p - 1)
    {x : Acris (p := p)} (hx : x ∈ Acris.pdFil (p := p) k)
    (hfrob : (p : Acris (p := p)) ∣ Acris.divFrob k (Nat.le_of_lt hk) ⟨x, hx⟩ - x - 1)
    (hgal : ∀ g : Gp p, (p : Acris (p := p)) ∣ Acris.galAct g x - x) : False := by
  have : Fact p.Prime := ⟨hp.out⟩
  -- Step 1: Decompose `x = ofAinf (xi^k * b) + y` with `y ∈ pdFil p`.
  obtain ⟨a, y, hy_pd, hx_eq⟩ := Acris.exists_ofAinf_add_mem_pdFil x
  have hy_k : y ∈ Acris.pdFil (p := p) k := Acris.pdFil_antitone (by omega) hy_pd
  have ha_pd : Acris.ofAinf a ∈ Acris.pdFil (p := p) k := by
    have := Submodule.sub_mem _ hx hy_k
    rwa [hx_eq, add_sub_cancel_right] at this
  have hdvd_bdr : (algebraMap Ainf BdRPlus (xi (p := p))) ^ k ∣ algebraMap Ainf BdRPlus a := by
    simpa [Acris.fil, Ideal.mem_comap, Ideal.mem_span_singleton, Acris.toBdRPlus_ofAinf] using
      Acris.pdFil_le_fil k ha_pd
  have hdvd_bplus : (algebraMap Ainf BPlus (xi (p := p))) ^ k ∣ algebraMap Ainf BPlus a := by
    rw [IsScalarTower.algebraMap_apply Ainf BPlus BdRPlus] at hdvd_bdr
    exact BdRPlus.xi_pow_dvd_iff.mp hdvd_bdr
  obtain ⟨b, rfl⟩ : xi (p := p) ^ k ∣ a := xi_pow_dvd_of_algebraMap_BPlus_dvd hdvd_bplus
  -- Step 2: Decompose `frob (ofAinf xi)` and apply bridge lemma to `hfrob` to deduce `IsUnit b₀`.
  obtain ⟨u₀, w_xi, z_xi, hz_xi, hres_u₀, hfrob_xi⟩ := Acris.frob_ofAinf_xi_decomp (p := p)
  have hdiv_a : Acris.divFrob k (Nat.le_of_lt hk) ⟨Acris.ofAinf (xi (p := p) ^ k * b), ha_pd⟩ =
      (Acris.ofAinf u₀.val + (p : Acris (p := p)) * w_xi + z_xi) ^ k * Acris.ofAinf (frobEnd b) := by
    apply Acris.p_pow_regular (p := p) k
    change (p : Acris (p := p)) ^ k * Acris.divFrob k (Nat.le_of_lt hk) ⟨Acris.ofAinf (xi (p := p) ^ k * b), ha_pd⟩ =
      (p : Acris (p := p)) ^ k * ((Acris.ofAinf u₀.val + (p : Acris (p := p)) * w_xi + z_xi) ^ k * Acris.ofAinf (frobEnd b))
    rw [Acris.p_pow_mul_divFrob]
    change Acris.frob (Acris.ofAinf (xi (p := p) ^ k * b)) = _
    have hmul : Acris.ofAinf (xi (p := p) ^ k * b) = (Acris.ofAinf (xi (p := p))) ^ k * Acris.ofAinf b := by
      rw [map_mul, map_pow]
    rw [hmul, map_mul, map_pow, hfrob_xi, mul_pow]
    have hf3 : Acris.frob (Acris.ofAinf b) = Acris.ofAinf (frobEnd b) := by
      rw [Acris.frob, Acris.act_ofAinf]; rfl
    rw [hf3, mul_assoc]
  have hexp_u : ∀ m : ℕ, ∃ (w₁ z₁ : Acris (p := p)), z₁ ∈ Acris.pdFil (p := p) p ∧
      (Acris.ofAinf u₀.val + (p : Acris (p := p)) * w_xi + z_xi) ^ m =
        Acris.ofAinf (u₀.val ^ m) + (p : Acris (p := p)) * w₁ + z₁ := by
    intro m
    induction m with
    | zero => exact ⟨0, 0, Submodule.zero_mem _, by simp⟩
    | succ j ih =>
      obtain ⟨w₁, z₁, hz₁, hj⟩ := ih
      refine ⟨(Acris.ofAinf (u₀.val ^ j) + (p : Acris (p := p)) * w₁ + z₁) * w_xi +
          w₁ * (Acris.ofAinf u₀.val + z_xi),
        Acris.ofAinf (u₀.val ^ j) * z_xi + z₁ * (Acris.ofAinf u₀.val + z_xi),
        Submodule.add_mem _ (Ideal.mul_mem_left _ _ hz_xi) (Ideal.mul_mem_right _ _ hz₁), ?_⟩
      have hu1 : Acris.ofAinf (u₀.val ^ (j + 1)) = Acris.ofAinf (u₀.val ^ j) * Acris.ofAinf u₀.val := by
        rw [pow_succ, map_mul]
      rw [pow_succ, hj, hu1]; ring
  obtain ⟨w₁, z₁, hz₁, hu_pow⟩ := hexp_u k
  have hdiv_x : Acris.divFrob k (Nat.le_of_lt hk) ⟨x, hx⟩ =
      Acris.divFrob k (Nat.le_of_lt hk) ⟨Acris.ofAinf (xi (p := p) ^ k * b), ha_pd⟩ +
      Acris.divFrob k (Nat.le_of_lt hk) ⟨y, hy_k⟩ := by
    have hsub : (⟨x, hx⟩ : Acris.pdFil (p := p) k) = ⟨Acris.ofAinf (xi (p := p) ^ k * b), ha_pd⟩ + ⟨y, hy_k⟩ :=
      Subtype.ext hx_eq
    rw [hsub, map_add]
  obtain ⟨wy, hwy⟩ := Acris.p_dvd_divFrob_of_mem_pdFil_p hk hy_pd
  have hfrob_oflat : (WittVector.constantCoeff (xi (p := p))) ^ p ∣
      WittVector.constantCoeff (u₀.val ^ k * frobEnd b - xi (p := p) ^ k * b - 1) := by
    have hmem_z : z₁ * Acris.ofAinf (frobEnd b) - y ∈ Acris.pdFil (p := p) p :=
      Submodule.sub_mem _ (Ideal.mul_mem_right _ _ hz₁) hy_pd
    refine Acris.xi_pow_p_dvd_constantCoeff_of_mem_p_add_pdFil_p hmem_z ?_
    rcases hfrob with ⟨wf, hwf⟩
    refine ⟨wf - w₁ * Acris.ofAinf (frobEnd b) - wy, ?_⟩
    have hmap : Acris.ofAinf (u₀.val ^ k * frobEnd b - xi (p := p) ^ k * b - 1) =
        Acris.ofAinf (u₀.val ^ k) * Acris.ofAinf (frobEnd b) - Acris.ofAinf (xi (p := p) ^ k * b) - 1 := by
      simp only [map_sub, map_mul, map_one]
    rw [hmap]
    rw [hdiv_x, hdiv_a, hu_pow, hwy, hx_eq] at hwf
    linear_combination hwf
  set ξ₀ := WittVector.constantCoeff (xi (p := p))
  set b₀ := WittVector.constantCoeff b
  have hb₀_unit : IsUnit b₀ := by
    obtain ⟨_, hxi_eq, _, hres_tau⟩ := oflat_constantCoeff_xi_tau_mu (p := p)
    have hres_xi : IsLocalRing.residue (OFlat (p := p)) ξ₀ = 0 := by
      rw [show ξ₀ = WittVector.constantCoeff (xi (p := p)) from rfl, hxi_eq, map_pow, hres_tau,
        zero_pow (by omega)]
    rcases hfrob_oflat with ⟨q, hq⟩
    have hres := congrArg (IsLocalRing.residue (OFlat (p := p))) hq
    simp only [map_sub, map_mul, map_pow, map_one, constantCoeff_frobEnd, hres_u₀, one_pow, one_mul,
      show WittVector.constantCoeff (xi (p := p)) = ξ₀ from rfl,
      show WittVector.constantCoeff b = b₀ from rfl,
      hres_xi, zero_pow (by omega : k ≠ 0), zero_pow hp.out.ne_zero, zero_mul, sub_zero] at hres
    have hne : IsLocalRing.residue (OFlat (p := p)) b₀ ≠ 0 := by
      intro h0; rw [h0, zero_pow hp.out.ne_zero, zero_sub] at hres
      exact neg_ne_zero.mpr one_ne_zero hres
    by_contra hnu
    exact hne ((IsLocalRing.residue_eq_zero_iff _).mpr ((IsLocalRing.mem_maximalIdeal _).mpr hnu))
  -- Step 3: Set `w := ξ₀ ^ k * b₀` and `z := (w.untiltRoot 1 : ℂ_[p])`, check norm and Galois bound.
  set w : OFlat (p := p) := ξ₀ ^ k * b₀
  set z : ℂ_[p] := ((w.untiltRoot 1 : OC (p := p)) : ℂ_[p])
  obtain ⟨hxi_norm, hxi_p_coeff1⟩ := xi_constantCoeff_untilt_props (p := p)
  have hb₀_norm : ‖((b₀.untilt : OC (p := p)) : ℂ_[p])‖ = 1 := by
    have h1 : IsUnit b₀.untilt := hb₀_unit.map (PreTilt.untilt (p := p))
    obtain ⟨v, hv⟩ := h1.exists_right_inv
    have hle1 : ‖((b₀.untilt : OC (p := p)) : ℂ_[p])‖ ≤ 1 := mem_valRingCp.mp b₀.untilt.2
    have hle2 : ‖((v : OC (p := p)) : ℂ_[p])‖ ≤ 1 := mem_valRingCp.mp v.2
    have hmul : ‖((b₀.untilt : OC (p := p)) : ℂ_[p])‖ * ‖((v : OC (p := p)) : ℂ_[p])‖ = 1 := by
      rw [← norm_mul]
      have hcast : ((b₀.untilt : OC (p := p)) : ℂ_[p]) * ((v : OC (p := p)) : ℂ_[p]) = 1 := by
        simpa using congrArg Subtype.val hv
      rw [hcast, norm_one]
    nlinarith [norm_nonneg ((b₀.untilt : OC (p := p)) : ℂ_[p]), norm_nonneg ((v : OC (p := p)) : ℂ_[p])]
  have hz_norm : ‖z‖ ^ p = ‖(p : ℂ_[p])‖ ^ k := by
    rw [← norm_pow]
    have hpow : z ^ p = ((w.untilt : OC (p := p)) : ℂ_[p]) := by
      have := congrArg Subtype.val (untiltRoot_one_pow w)
      simpa [z] using this
    rw [hpow]
    have hw_untilt : ((w.untilt : OC (p := p)) : ℂ_[p]) =
        (((ξ₀.untilt : OC (p := p)) : ℂ_[p])) ^ k * ((b₀.untilt : OC (p := p)) : ℂ_[p]) := by
      simp only [w, map_mul, map_pow]; push_cast; rfl
    rw [hw_untilt, norm_mul, norm_pow, hxi_norm, hb₀_norm, mul_one]
  have hz_gal : ∀ g : Gp p, ‖g • z - z‖ ≤ ‖(p : ℂ_[p])‖ := by
    intro g
    have hgal_x : (p : Acris (p := p)) ∣
        Acris.ofAinf (g • (xi (p := p) ^ k * b) - xi (p := p) ^ k * b) + (Acris.galAct g y - y) := by
      rcases hgal g with ⟨wg, hwg⟩
      refine ⟨wg, ?_⟩
      have hmap : Acris.ofAinf (g • (xi (p := p) ^ k * b) - xi (p := p) ^ k * b) =
          Acris.galAct g (Acris.ofAinf (xi (p := p) ^ k * b)) - Acris.ofAinf (xi (p := p) ^ k * b) := by
        rw [map_sub]; congr 1; exact (Acris.act_ofAinf (1, g) _).symm
      rw [hmap]
      have hgx : Acris.galAct g x = Acris.galAct g (Acris.ofAinf (xi (p := p) ^ k * b)) + Acris.galAct g y := by
        rw [hx_eq]; exact (Acris.galAct (p := p) g).map_add' _ _
      rw [hgx, hx_eq] at hwg
      linear_combination hwg
    have hy_gal : Acris.galAct g y - y ∈ Acris.pdFil (p := p) p :=
      Submodule.sub_mem _ (Acris.galAct_mem_pdFil g p hy_pd) hy_pd
    have hdvd := Acris.xi_pow_p_dvd_constantCoeff_of_mem_p_add_pdFil_p hy_gal hgal_x
    have hdvd_w : ξ₀ ^ p ∣ g • w - w := by
      have hcc_w : WittVector.constantCoeff (xi (p := p) ^ k * b) = w := by
        simp only [w, ξ₀, b₀, map_mul, map_pow]
      have hcc_gw : WittVector.constantCoeff (g • (xi (p := p) ^ k * b)) = g • w := by
        change g • WittVector.constantCoeff (xi (p := p) ^ k * b) = g • w
        rw [hcc_w]
      rw [map_sub, hcc_gw, hcc_w] at hdvd
      exact hdvd
    -- Apply `OFlat.coeff 1` to `ξ₀ ^ p ∣ g • w - w`: `(g • w).coeff 1 = w.coeff 1`.
    have hcoeff_eq : (g • w).coeff 1 = w.coeff 1 := by
      rcases hdvd_w with ⟨q, hq⟩
      have h1 := congrArg (fun u : OFlat (p := p) => u.coeff 1) hq
      rw [map_sub, map_mul (PreTilt.coeff 1) (ξ₀ ^ p) q, hxi_p_coeff1, zero_mul] at h1
      exact sub_eq_zero.mp h1
    have hp_dvd_oc : (p : OC (p := p)) ∣ g • w.untiltRoot 1 - w.untiltRoot 1 := by
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub,
        ← coeff_one_smul_oflat g w, OFlat.mk_untiltRoot 1, hcoeff_eq, sub_self]
    rcases hp_dvd_oc with ⟨q, hq⟩
    have hcast : g • z - z = (p : ℂ_[p]) * ((q : OC (p := p)) : ℂ_[p]) := by
      have h1 := congrArg Subtype.val hq
      simpa [z] using h1
    rw [hcast, norm_mul]
    calc ‖(p : ℂ_[p])‖ * ‖((q : OC (p := p)) : ℂ_[p])‖
        ≤ ‖(p : ℂ_[p])‖ * 1 := mul_le_mul_of_nonneg_left (mem_valRingCp.mp q.2) (norm_nonneg _)
      _ = ‖(p : ℂ_[p])‖ := mul_one _
  exact not_exists_norm_pow_eq_p_pow_of_smul_sub_le hp5 hk1 (by omega) z hz_norm hz_gal

set_option maxHeartbeats 600000 in
/-- Helper for `p = 3`: for any `r₀ : PadicAlgCl 3` with `r₀ ^ 3 = 4`, there exists `g : Gp 3`
such that `(3 : ℤ_[3]) ∣ (cyclotomicGp (p := 3) g : ℤ_[3]) - 1` and `g r₀ ≠ r₀`. -/
private lemma exists_gp3_chi_eq_one_mod_3_and_move_cbrt4 [ThePrime 3]
    (r₀ : PadicAlgCl 3) (hr₀_cube : r₀ ^ 3 = 4) :
    ∃ g : Gp 3, (3 : ℤ_[3]) ∣ (cyclotomicGp (p := 3) g : ℤ_[3]) - 1 ∧ g r₀ ≠ r₀ := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  -- Pick a primitive 3rd root of unity `ζ₃ : PadicAlgCl 3`.
  have hζ₃_ex : ∃ ζ₃ : PadicAlgCl 3, ζ₃ ^ 2 + ζ₃ + 1 = 0 := by
    have hQ_deg : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (PadicAlgCl 3)).degree ≠ 0 := by
      have hnat : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (PadicAlgCl 3)).natDegree = 2 := by
        compute_degree!
      rw [Polynomial.degree_eq_natDegree (by intro h0; rw [h0] at hnat; norm_num at hnat), hnat]
      decide
    obtain ⟨ω, hω⟩ := IsAlgClosed.exists_root _ hQ_deg
    exact ⟨ω, by simpa [Polynomial.IsRoot] using hω⟩
  obtain ⟨ζ₃, hζ₃_eq⟩ := hζ₃_ex
  have hζ₃_cube : ζ₃ ^ 3 = 1 := by linear_combination (ζ₃ - 1) * hζ₃_eq
  have hζ₃_ne1 : ζ₃ ≠ 1 := by
    intro h1; rw [h1] at hζ₃_eq; norm_num at hζ₃_eq
  -- Show `r₀ ∉ ℚ_[3](ζ₃)`: `X^3 - 4` has no root in `ℚ_[3]`, so `[ℚ_[3](r₀) : ℚ_[3]] = 3` while `[ℚ_[3](ζ₃) : ℚ_[3]] ≤ 2`.
  let L : IntermediateField ℚ_[3] (PadicAlgCl 3) := IntermediateField.adjoin ℚ_[3] {ζ₃}
  have hr₀_not_mem : r₀ ∉ L := by
    intro hr₀_mem
    have hζ_int : IsIntegral ℚ_[3] ζ₃ := Algebra.IsIntegral.isIntegral ζ₃
    have hfin_L : Module.finrank ℚ_[3] L ≤ 2 := by
      have hdim : Module.finrank ℚ_[3] L = (minpoly ℚ_[3] ζ₃).natDegree := by
        rw [show L = IntermediateField.adjoin ℚ_[3] {ζ₃} from rfl,
          (IntermediateField.adjoin.powerBasis hζ_int).finrank,
          IntermediateField.adjoin.powerBasis_dim]
      rw [hdim]
      have hdvd : minpoly ℚ_[3] ζ₃ ∣ Polynomial.X ^ 2 + Polynomial.X + 1 := by
        refine minpoly.dvd ℚ_[3] ζ₃ ?_
        simp [hζ₃_eq]
      have hne0 : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℚ_[3]) ≠ 0 := by
        intro h0
        have := congrArg (fun P : Polynomial ℚ_[3] => P.coeff 0) h0
        simp at this
      have hle := Polynomial.natDegree_le_of_dvd hdvd hne0
      have hdeg2 : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℚ_[3]).natDegree = 2 := by
        compute_degree!
      omega
    have hno_root : ∀ t : ℚ_[3], t ^ 3 ≠ 4 := by
      intro t ht
      have ht_norm : ‖t‖ = 1 := by
        have h4 : ‖(4 : ℚ_[3])‖ = 1 := by
          have h4_ne : (4 : ℚ_[3]) ≠ 0 := by norm_num
          rw [Padic.norm_eq_zpow_neg_valuation h4_ne]
          have hv : Padic.valuation (4 : ℚ_[3]) = 0 := by
            have h4c : (4 : ℚ_[3]) = ((4 : ℕ) : ℚ_[3]) := by norm_num
            rw [h4c, Padic.valuation_natCast]
            have : padicValNat 3 4 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
            exact_mod_cast this
          rw [hv]; simp
        have hpow : ‖t‖ ^ 3 = 1 := by rw [← norm_pow, ht, h4]
        nlinarith [norm_nonneg t, sq_nonneg (‖t‖ - 1)]
      let ti : ℤ_[3] := ⟨t, ht_norm.le⟩
      have hti3 : ti ^ 3 = 4 := Subtype.ext (by
        rw [PadicInt.coe_pow]
        have h4c : ((4 : ℤ_[3]) : ℚ_[3]) = 4 := map_ofNat (algebraMap ℤ_[3] ℚ_[3]) 4
        rw [h4c]; exact ht)
      let proj : ℤ_[3] →+* ZMod (3 ^ 2) := PadicInt.toZModPow 2
      have hmod := congrArg proj hti3
      rw [map_pow, map_ofNat] at hmod
      have hbad : ∀ u : ZMod 9, u ^ 3 ≠ 4 := by decide
      exact hbad (proj ti) hmod
    have hirr : Irreducible (Polynomial.X ^ 3 - Polynomial.C (4 : ℚ_[3])) := by
      set P : Polynomial ℚ_[3] := Polynomial.X ^ 3 - Polynomial.C (4 : ℚ_[3])
      have hdeg3 : P.natDegree = 3 := by dsimp [P]; compute_degree!
      have hP_ne : P ≠ 0 := fun h0 => by rw [h0] at hdeg3; norm_num at hdeg3
      refine ⟨fun hu => by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, fun A B hAB => ?_⟩
      have hA_ne : A ≠ 0 := fun h0 => hP_ne (by rw [hAB, h0, zero_mul])
      have hB_ne : B ≠ 0 := fun h0 => hP_ne (by rw [hAB, h0, mul_zero])
      have hsum : A.natDegree + B.natDegree = 3 := by
        rw [← Polynomial.natDegree_mul hA_ne hB_ne, ← hAB, hdeg3]
      by_cases hA0 : A.natDegree = 0
      · left
        rw [Polynomial.eq_C_of_natDegree_eq_zero hA0]
        refine Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun hc => hA_ne ?_)
        rw [Polynomial.eq_C_of_natDegree_eq_zero hA0, hc, map_zero]
      · by_cases hB0 : B.natDegree = 0
        · right
          rw [Polynomial.eq_C_of_natDegree_eq_zero hB0]
          refine Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun hc => hB_ne ?_)
          rw [Polynomial.eq_C_of_natDegree_eq_zero hB0, hc, map_zero]
        · exfalso
          have hlin : ∃ Q : Polynomial ℚ_[3], Q.natDegree = 1 ∧ Q ∣ P := by
            by_cases hA1 : A.natDegree = 1
            · exact ⟨A, hA1, ⟨B, hAB⟩⟩
            · exact ⟨B, by omega, ⟨A, by rw [hAB, mul_comm]⟩⟩
          obtain ⟨Q, hQ1, ⟨R, hQR⟩⟩ := hlin
          have hQ_eq : Q = Polynomial.C (Q.coeff 1) * Polynomial.X + Polynomial.C (Q.coeff 0) := by
            ext i
            match i with
            | 0 => simp
            | 1 => simp
            | i + 2 =>
              simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
              have h0 : Q.coeff (i + 2) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
              simp [h0]
          have hlc : Q.coeff 1 ≠ 0 := by
            rw [← hQ1]; exact Polynomial.leadingCoeff_ne_zero.mpr (fun h0 => by rw [h0] at hQ1; norm_num at hQ1)
          let t : ℚ_[3] := -(Q.coeff 0) / Q.coeff 1
          have hQt : Q.eval t = 0 := by
            rw [hQ_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_C]
            dsimp [t]; field_simp; ring
          have hPt : P.eval t = 0 := by rw [hQR, Polynomial.eval_mul, hQt, zero_mul]
          exact hno_root t (by simpa [P, sub_eq_zero] using hPt)
    have hmonic : (Polynomial.X ^ 3 - Polynomial.C (4 : ℚ_[3])).Monic :=
      Polynomial.monic_X_pow_sub_C 4 (by omega)
    have hmp_eq : minpoly ℚ_[3] r₀ = Polynomial.X ^ 3 - Polynomial.C (4 : ℚ_[3]) := by
      refine (minpoly.eq_of_irreducible_of_monic hirr ?_ hmonic).symm
      simp [hr₀_cube, map_ofNat]
    let K : IntermediateField ℚ_[3] (PadicAlgCl 3) := IntermediateField.adjoin ℚ_[3] {r₀}
    have hK_le_L : K ≤ L := IntermediateField.adjoin_le_iff.mpr (by simpa using hr₀_mem)
    have hfin_K : Module.finrank ℚ_[3] K = 3 := by
      have hr₀_int : IsIntegral ℚ_[3] r₀ := Algebra.IsIntegral.isIntegral r₀
      have hdim : Module.finrank ℚ_[3] K = (minpoly ℚ_[3] r₀).natDegree := by
        rw [show K = IntermediateField.adjoin ℚ_[3] {r₀} from rfl,
          (IntermediateField.adjoin.powerBasis hr₀_int).finrank,
          IntermediateField.adjoin.powerBasis_dim]
      rw [hdim, hmp_eq]
      compute_degree!
    have : FiniteDimensional ℚ_[3] L := IntermediateField.adjoin.finiteDimensional hζ_int
    have hle : Module.finrank ℚ_[3] K ≤ Module.finrank ℚ_[3] L :=
      Submodule.finrank_mono (show K.toSubmodule ≤ L.toSubmodule from hK_le_L)
    omega
  -- Construct `g : Gp 3` fixing `L` (hence `ζ₃`) and sending `r₀ ↦ ζ₃ * r₀` via `PowerBasis.equivOfMinpoly` + `AlgEquiv.liftNormal`.
  have hr₀_ne : r₀ ≠ 0 := fun h0 => by rw [h0] at hr₀_cube; norm_num at hr₀_cube
  have hζ₃_mem_L : ζ₃ ∈ L := IntermediateField.subset_adjoin ℚ_[3] {ζ₃} rfl
  have hmp_L : minpoly L r₀ = Polynomial.X ^ 3 - Polynomial.C (4 : L) := by
    have hdvd : minpoly L r₀ ∣ Polynomial.X ^ 3 - Polynomial.C (4 : L) := by
      refine minpoly.dvd L r₀ ?_
      simp [hr₀_cube, map_ofNat]
    have hmonic : (Polynomial.X ^ 3 - Polynomial.C (4 : L)).Monic :=
      Polynomial.monic_X_pow_sub_C (4 : L) (by omega)
    have hirr : Irreducible (Polynomial.X ^ 3 - Polynomial.C (4 : L)) := by
      set P : Polynomial L := Polynomial.X ^ 3 - Polynomial.C (4 : L)
      have hdeg3 : P.natDegree = 3 := by dsimp [P]; compute_degree!
      have hP_ne : P ≠ 0 := fun h0 => by rw [h0] at hdeg3; norm_num at hdeg3
      refine ⟨fun hu => by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, fun A B hAB => ?_⟩
      have hA_ne : A ≠ 0 := fun h0 => hP_ne (by rw [hAB, h0, zero_mul])
      have hB_ne : B ≠ 0 := fun h0 => hP_ne (by rw [hAB, h0, mul_zero])
      have hsum : A.natDegree + B.natDegree = 3 := by
        rw [← Polynomial.natDegree_mul hA_ne hB_ne, ← hAB, hdeg3]
      by_cases hA0 : A.natDegree = 0
      · left
        rw [Polynomial.eq_C_of_natDegree_eq_zero hA0]
        refine Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun hc => hA_ne ?_)
        rw [Polynomial.eq_C_of_natDegree_eq_zero hA0, hc, map_zero]
      · by_cases hB0 : B.natDegree = 0
        · right
          rw [Polynomial.eq_C_of_natDegree_eq_zero hB0]
          refine Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun hc => hB_ne ?_)
          rw [Polynomial.eq_C_of_natDegree_eq_zero hB0, hc, map_zero]
        · exfalso
          have hlin : ∃ Q : Polynomial L, Q.natDegree = 1 ∧ Q ∣ P := by
            by_cases hA1 : A.natDegree = 1
            · exact ⟨A, hA1, ⟨B, hAB⟩⟩
            · exact ⟨B, by omega, ⟨A, by rw [hAB, mul_comm]⟩⟩
          obtain ⟨Q, hQ1, ⟨R, hQR⟩⟩ := hlin
          have hQ_eq : Q = Polynomial.C (Q.coeff 1) * Polynomial.X + Polynomial.C (Q.coeff 0) := by
            ext i
            match i with
            | 0 => simp
            | 1 => simp
            | i + 2 =>
              simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
              have h0 : Q.coeff (i + 2) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
              simp [h0]
          have hlc : Q.coeff 1 ≠ 0 := by
            rw [← hQ1]; exact Polynomial.leadingCoeff_ne_zero.mpr (fun h0 => by rw [h0] at hQ1; norm_num at hQ1)
          let t : L := -(Q.coeff 0) / Q.coeff 1
          have hQt : Q.eval t = 0 := by
            rw [hQ_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_C]
            dsimp [t]; field_simp; ring
          have hPt : P.eval t = 0 := by rw [hQR, Polynomial.eval_mul, hQt, zero_mul]
          have ht3 : (t : PadicAlgCl 3) ^ 3 = 4 := by
            have h1 : t ^ 3 = 4 := by simpa [P, sub_eq_zero] using hPt
            have h2 := congrArg Subtype.val h1
            change (t : PadicAlgCl 3) ^ 3 = (4 : PadicAlgCl 3) at h2
            exact h2
          -- Since `t ^ 3 = r₀ ^ 3`, `t` is `r₀`, `ζ₃ * r₀`, or `ζ₃^2 * r₀`; in all cases `r₀ ∈ L`.
          have hfac : ((t : PadicAlgCl 3) - r₀) * ((t : PadicAlgCl 3) - ζ₃ * r₀) * ((t : PadicAlgCl 3) - ζ₃ ^ 2 * r₀) = 0 := by
            linear_combination ht3 - hr₀_cube - (t : PadicAlgCl 3) ^ 2 * r₀ * hζ₃_eq +
              (t : PadicAlgCl 3) * r₀ ^ 2 * ζ₃ * hζ₃_eq - r₀ ^ 3 * hζ₃_cube
          rcases mul_eq_zero.mp hfac with h12 | h3
          · rcases mul_eq_zero.mp h12 with h1 | h2
            · exact hr₀_not_mem (sub_eq_zero.mp h1 ▸ t.2)
            · have : r₀ = ζ₃ ^ 2 * (t : PadicAlgCl 3) := by
                have h2' := sub_eq_zero.mp h2
                rw [h2']; linear_combination -r₀ * hζ₃_cube
              have hζsq : ζ₃ ^ 2 ∈ L := by rw [sq]; exact L.mul_mem hζ₃_mem_L hζ₃_mem_L
              exact hr₀_not_mem (this ▸ L.mul_mem hζsq t.2)
          · have : r₀ = ζ₃ * (t : PadicAlgCl 3) := by
              have h3' := sub_eq_zero.mp h3
              rw [h3']; linear_combination -r₀ * hζ₃_cube
            exact hr₀_not_mem (this ▸ L.mul_mem hζ₃_mem_L t.2)
    exact (minpoly.eq_of_irreducible_of_monic hirr (by simp [hr₀_cube, map_ofNat]) hmonic).symm
  have hmp_L2 : minpoly L (ζ₃ * r₀) = minpoly L r₀ := by
    rw [hmp_L]
    have hmonic : (Polynomial.X ^ 3 - Polynomial.C (4 : L)).Monic :=
      Polynomial.monic_X_pow_sub_C (4 : L) (by omega)
    have hirr : Irreducible (Polynomial.X ^ 3 - Polynomial.C (4 : L)) := by
      rw [← hmp_L]; exact minpoly.irreducible (Algebra.IsIntegral.isIntegral r₀)
    have hroot : Polynomial.aeval (ζ₃ * r₀) (Polynomial.X ^ 3 - Polynomial.C (4 : L)) = 0 := by
      simp [mul_pow, hζ₃_cube, hr₀_cube, map_ofNat]
    exact (minpoly.eq_of_irreducible_of_monic hirr hroot hmonic).symm
  have hr₀_intL : IsIntegral L r₀ := Algebra.IsIntegral.isIntegral r₀
  have hζr₀_intL : IsIntegral L (ζ₃ * r₀) := Algebra.IsIntegral.isIntegral (ζ₃ * r₀)
  have hmin_gen : minpoly L (IntermediateField.AdjoinSimple.gen L r₀) =
      minpoly L (IntermediateField.AdjoinSimple.gen L (ζ₃ * r₀)) := by
    have h1 : minpoly L (IntermediateField.AdjoinSimple.gen L r₀) = minpoly L r₀ :=
      (minpoly.algHom_eq (IntermediateField.val _) Subtype.val_injective
        (IntermediateField.AdjoinSimple.gen L r₀)).symm
    have h2 : minpoly L (IntermediateField.AdjoinSimple.gen L (ζ₃ * r₀)) = minpoly L (ζ₃ * r₀) :=
      (minpoly.algHom_eq (IntermediateField.val _) Subtype.val_injective
        (IntermediateField.AdjoinSimple.gen L (ζ₃ * r₀))).symm
    rw [h1, h2, hmp_L2]
  let eM : IntermediateField.adjoin L {r₀} ≃ₐ[L] IntermediateField.adjoin L {ζ₃ * r₀} :=
    (IntermediateField.adjoin.powerBasis hr₀_intL).equivOfMinpoly
      (IntermediateField.adjoin.powerBasis hζr₀_intL) (by
        simpa [IntermediateField.adjoin.powerBasis_gen] using hmin_gen)
  let σL : PadicAlgCl 3 ≃ₐ[L] PadicAlgCl 3 :=
    AlgEquiv.liftNormal eM (PadicAlgCl 3)
  let g : Gp 3 := σL.restrictScalars ℚ_[3]
  have hg_ζ : g ζ₃ = ζ₃ := σL.commutes ⟨ζ₃, hζ₃_mem_L⟩
  have hg_r₀ : g r₀ ≠ r₀ := by
    have hval : g r₀ = ζ₃ * r₀ := by
      have h1 := AlgEquiv.liftNormal_commutes eM (PadicAlgCl 3) (IntermediateField.AdjoinSimple.gen L r₀)
      have h2 : eM (IntermediateField.AdjoinSimple.gen L r₀) = IntermediateField.AdjoinSimple.gen L (ζ₃ * r₀) := by
        simpa [eM, IntermediateField.adjoin.powerBasis_gen] using
          (IntermediateField.adjoin.powerBasis hr₀_intL).equivOfMinpoly_gen
            (IntermediateField.adjoin.powerBasis hζr₀_intL) (by
              simpa [IntermediateField.adjoin.powerBasis_gen] using hmin_gen)
      simpa [g, h2] using h1
    rw [hval]
    intro hEq
    exact hζ₃_ne1 (mul_right_cancel₀ hr₀_ne (hEq.trans (one_mul r₀).symm))
  refine ⟨g, ?_, hg_r₀⟩
  -- From `g ζ₃ = ζ₃`, deduce `(3 : ℤ_[3]) ∣ (cyclotomicGp (p := 3) g : ℤ_[3]) - 1`.
  have hact : g ζ₃ = ζ₃ ^ ((cyclotomicCharMod (PadicAlgCl 3) 3 g : ZMod 3).val) :=
    smul_eq_pow_cyclotomicCharMod g hζ₃_cube
  rw [hg_ζ] at hact
  set cmod : ZMod 3 := (cyclotomicCharMod (PadicAlgCl 3) 3 g : ZMod 3)
  have hcmod_eq1 : cmod = 1 := by
    have hlt : cmod.val < 3 := ZMod.val_lt cmod
    have hne0 : cmod.val ≠ 0 := by
      intro h0; rw [h0, pow_zero] at hact; exact hζ₃_ne1 hact
    have hne2 : cmod.val ≠ 2 := by
      intro h2; rw [h2] at hact
      have h1 : ζ₃ * (ζ₃ - 1) = 0 := by linear_combination hact.symm
      rcases mul_eq_zero.mp h1 with h0 | h1'
      · rw [h0] at hζ₃_cube; norm_num at hζ₃_cube
      · exact hζ₃_ne1 (sub_eq_zero.mp h1')
    have hv1 : cmod.val = 1 := by omega
    exact (ZMod.val_injective 3) (by rw [hv1]; rfl)
  have hpow : ((3 : ℕ) : ℤ_[3]) ^ 1 ∣ (cyclotomicGp (p := 3) g).val - ((1 : ℕ) : ℤ_[3]) := by
    rw [cyclotomicGp, pow_dvd_cyclotomicChar_sub_iff 1]
    simpa [cmod] using hcmod_eq1
  simpa [pow_one] using hpow

/-- Helper for `p = 3`: if `r₀ : PadicAlgCl 3` satisfies `r₀ ^ 3 = 4`, `(r₀ : ℂ_[3]) = (rOC : ℂ_[3])`,
and `g : Gp 3` satisfies `g r₀ ≠ r₀`, then `(3 : OC) ∤ ((g • rOC)^2 - g • rOC) - (rOC^2 - rOC)`. -/
private lemma not_three_dvd_kummer_diff_of_move_cbrt4 [ThePrime 3]
    (rOC : OC (p := 3)) (r₀ : PadicAlgCl 3) (hr₀_coe : (r₀ : ℂ_[3]) = (rOC : ℂ_[3]))
    (hr₀_cube : r₀ ^ 3 = 4) (g : Gp 3) (hg_r₀ : g r₀ ≠ r₀)
    (h3_dvd_oc : (3 : OC (p := 3)) ∣ ((g • rOC) ^ 2 - g • rOC) - (rOC ^ 2 - rOC)) : False := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  set rCp : ℂ_[3] := (rOC : ℂ_[3])
  have hrCp_cube : rCp ^ 3 = 4 := by
    rw [← hr₀_coe]
    change (algebraMap (PadicAlgCl 3) ℂ_[3] r₀) ^ 3 = 4
    rw [← map_pow, hr₀_cube, map_ofNat]
  have hnorm_le : ‖(g • rCp) ^ 2 - g • rCp - (rCp ^ 2 - rCp)‖ ≤ ‖(3 : ℂ_[3])‖ := by
    rcases h3_dvd_oc with ⟨w, hw⟩
    have hcast : (g • rCp) ^ 2 - g • rCp - (rCp ^ 2 - rCp) = (3 : ℂ_[3]) * ((w : OC (p := 3)) : ℂ_[3]) := by
      have h1 := congrArg Subtype.val hw
      have h3c : ((3 : OC (p := 3)) : ℂ_[3]) = 3 := map_ofNat (valRingCp (p := 3)).subtype 3
      simpa [rCp, h3c] using h1
    rw [hcast, norm_mul]
    calc ‖(3 : ℂ_[3])‖ * ‖((w : OC (p := 3)) : ℂ_[3])‖
        ≤ ‖(3 : ℂ_[3])‖ * 1 := mul_le_mul_of_nonneg_left (mem_valRingCp.mp w.2) (norm_nonneg _)
      _ = ‖(3 : ℂ_[3])‖ := mul_one _
  have hr₀_ne : r₀ ≠ 0 := fun h0 => by rw [h0] at hr₀_cube; norm_num at hr₀_cube
  set ζ : ℂ_[3] := ((g r₀ / r₀ : PadicAlgCl 3) : ℂ_[3])
  have hζ_ne1 : ζ ≠ 1 := by
    intro h1
    have h2 : g r₀ / r₀ = 1 :=
      UniformSpace.Completion.coe_injective (PadicAlgCl 3) (by simpa [ζ] using h1)
    exact hg_r₀ ((div_eq_one_iff_eq hr₀_ne).mp h2)
  have hζ_cube : ζ ^ 3 = 1 := by
    have h1 : (g r₀ / r₀) ^ 3 = 1 := by
      rw [div_pow, ← map_pow, hr₀_cube, map_ofNat, div_self (by norm_num)]
    change (algebraMap (PadicAlgCl 3) ℂ_[3] (g r₀ / r₀)) ^ 3 = 1
    rw [← map_pow, h1, map_one]
  have hζ_eq : ζ ^ 2 + ζ + 1 = 0 := by
    have hfac : (ζ - 1) * (ζ ^ 2 + ζ + 1) = 0 := by linear_combination hζ_cube
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hζ_ne1)
  have hgrCp : g • rCp = ζ * rCp := by
    rw [← hr₀_coe, smul_coe_Cp]
    have h1 : g r₀ = (g r₀ / r₀) * r₀ := (div_mul_cancel₀ _ hr₀_ne).symm
    change algebraMap (PadicAlgCl 3) ℂ_[3] (g r₀) =
      algebraMap (PadicAlgCl 3) ℂ_[3] (g r₀ / r₀) * algebraMap (PadicAlgCl 3) ℂ_[3] r₀
    rw [← map_mul, ← h1]
  have hnorm3 : ‖(3 : ℂ_[3])‖ = (3 : ℝ)⁻¹ := by
    have h1 : ‖(algebraMap ℚ_[3] ℂ_[3]) ((3 : ℕ) : ℚ_[3])‖ = ‖((3 : ℕ) : ℚ_[3])‖ :=
      norm_algebraMap' ℂ_[3] ((3 : ℕ) : ℚ_[3])
    rw [map_natCast] at h1
    rw [show (3 : ℂ_[3]) = ((3 : ℕ) : ℂ_[3]) by norm_num, h1, Padic.norm_p]
    norm_num
  have hζ_norm : ‖ζ‖ = 1 := by
    have hpow : ‖ζ‖ ^ 3 = 1 := by rw [← norm_pow, hζ_cube, norm_one]
    nlinarith [norm_nonneg ζ, sq_nonneg (‖ζ‖ - 1)]
  have hζ_sub_sq : ‖ζ - 1‖ ^ 2 = (3 : ℝ)⁻¹ := by
    rw [← norm_pow]
    have hsq : (ζ - 1) ^ 2 = -(3 : ℂ_[3]) * ζ := by linear_combination hζ_eq
    rw [hsq, norm_mul, norm_neg, hnorm3, hζ_norm, mul_one]
  have hζ_sub_lt : ‖ζ - 1‖ < 1 := by
    have h1 : ‖ζ - 1‖ ^ 2 < 1 ^ 2 := by rw [hζ_sub_sq]; norm_num
    nlinarith [norm_nonneg (ζ - 1)]
  have hnorm_nat : ∀ n : ℕ, ¬ 3 ∣ n → ‖(n : ℂ_[3])‖ = 1 := by
    intro n hn
    have hne : (n : ℚ_[3]) ≠ 0 := Nat.cast_ne_zero.mpr (fun h0 => hn (h0 ▸ dvd_zero 3))
    have h1 : ‖(n : ℚ_[3])‖ = ‖(n : ℂ_[3])‖ := by
      simpa using (norm_algebraMap' ℂ_[3] (n : ℚ_[3])).symm
    rw [← h1, Padic.norm_eq_zpow_neg_valuation hne, Padic.valuation_natCast,
      padicValNat.eq_zero_of_not_dvd hn]
    simp
  have hr_norm : ‖rCp‖ = 1 := by
    have h4 : ‖(4 : ℂ_[3])‖ = 1 := by simpa using hnorm_nat 4 (by decide)
    have hpow : ‖rCp‖ ^ 3 = 1 := by rw [← norm_pow, hrCp_cube, h4]
    nlinarith [norm_nonneg rCp, sq_nonneg (‖rCp‖ - 1)]
  have hr_sub_lt : ‖rCp - 1‖ < 1 := by
    have hcube : (rCp - 1) ^ 3 = (3 : ℂ_[3]) * (1 - rCp ^ 2 + rCp) := by linear_combination hrCp_cube
    have hle1 : ‖1 - rCp ^ 2 + rCp‖ ≤ 1 := by
      have h1 : ‖(1 : ℂ_[3]) - rCp ^ 2‖ ≤ 1 := by
        rw [sub_eq_add_neg]
        exact le_trans (IsUltrametricDist.norm_add_le_max _ _) (by rw [norm_one, norm_neg, norm_pow, hr_norm]; norm_num)
      exact le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le h1 hr_norm.le)
    have hpow_le : ‖rCp - 1‖ ^ 3 ≤ (3 : ℝ)⁻¹ := by
      rw [← norm_pow, hcube, norm_mul, hnorm3]
      calc (3 : ℝ)⁻¹ * ‖1 - rCp ^ 2 + rCp‖ ≤ (3 : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left hle1 (by positivity)
        _ = (3 : ℝ)⁻¹ := mul_one _
    by_contra hge
    push Not at hge
    have : (1 : ℝ) ≤ ‖rCp - 1‖ ^ 3 := one_le_pow₀ hge
    linarith
  have hmid_norm : ‖(ζ + 1) * rCp - 1‖ = 1 := by
    have hsplit : (ζ + 1) * rCp - 1 = 1 + ((ζ - 1) * rCp + 2 * (rCp - 1)) := by ring
    have hsmall : ‖(ζ - 1) * rCp + 2 * (rCp - 1)‖ < 1 := by
      have h1 : ‖(ζ - 1) * rCp‖ < 1 := by rw [norm_mul, hr_norm, mul_one]; exact hζ_sub_lt
      have h2 : ‖(2 : ℂ_[3]) * (rCp - 1)‖ < 1 := by
        rw [norm_mul]
        have h2n : ‖(2 : ℂ_[3])‖ = 1 := by simpa using hnorm_nat 2 (by decide)
        rw [h2n, one_mul]; exact hr_sub_lt
      exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h1 h2)
    rw [hsplit]
    set y : ℂ_[3] := (ζ - 1) * rCp + 2 * (rCp - 1)
    apply le_antisymm
    · exact le_trans (IsUltrametricDist.norm_add_le_max 1 y) (by rw [norm_one]; exact max_le le_rfl hsmall.le)
    · have h1 : (1 : ℂ_[3]) = (1 + y) + (-y) := by abel
      have h2 := IsUltrametricDist.norm_add_le_max (1 + y) (-y)
      rw [← h1, norm_one, norm_neg] at h2
      exact (le_max_iff.mp h2).resolve_right (not_le.mpr hsmall)
  have hfac : (g • rCp) ^ 2 - g • rCp - (rCp ^ 2 - rCp) = (ζ - 1) * rCp * ((ζ + 1) * rCp - 1) := by
    rw [hgrCp]; ring
  rw [hfac, norm_mul, norm_mul, hr_norm, mul_one, hmid_norm, mul_one, hnorm3] at hnorm_le
  have hsq_le : ‖ζ - 1‖ ^ 2 ≤ ((3 : ℝ)⁻¹) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  rw [hζ_sub_sq] at hsq_le
  norm_num at hsq_le

set_option maxHeartbeats 600000 in
/-- Helper for `p = 3`: construct the explicit Kummer element `x₁ ∈ Acris.pdFil 1` with
`divFrob 1 x₁ - x₁ ≡ 2 (mod 3)` and `x₁ = ofAinf ((a - 3) + (a - 3)^2) + z₁` (`z₁ ∈ pdFil 3`). -/
private lemma exists_kummer_elem_p3 [hp : ThePrime 3] :
    ∃ (uFlat : OFlat (p := 3)) (a : Ainf (p := 3)) (x₁ z₁ : Acris (p := 3))
      (hx₁ : x₁ ∈ Acris.pdFil (p := 3) 1),
      uFlat.untilt = (4 : OC (p := 3)) ∧
      a = WittVector.teichmuller 3 uFlat - 1 ∧
      z₁ ∈ Acris.pdFil (p := 3) 3 ∧
      x₁ = Acris.ofAinf ((a - 3) + (a - 3) ^ 2) + z₁ ∧
      (3 : Acris (p := 3)) ∣ Acris.divFrob 1 (by omega) ⟨x₁, hx₁⟩ - x₁ - 2 := by
  have : Fact (Nat.Prime 3) := ⟨hp.out⟩
  obtain ⟨uFlat, huFlat⟩ : ∃ u : OFlat (p := 3), u.untilt = (4 : OC (p := 3)) :=
    Variety.untilt_surjective_of_isAbsIntegrallyClosed (4 : OC (p := 3))
  let a : Ainf (p := 3) := WittVector.teichmuller 3 uFlat - 1
  have htheta_a3 : theta (a - 3) = 0 := by
    simp only [a, map_sub, theta_teichmuller, huFlat, map_one, map_ofNat]
    norm_num
  obtain ⟨q, hq⟩ : xi (p := 3) ∣ a - 3 := theta_eq_zero_iff_xi_dvd.mp htheta_a3
  have ha3_pd1 : Acris.ofAinf (a - 3) ∈ Acris.pdFil (p := 3) 1 := by
    rw [hq, map_mul]
    have hxi1 : Acris.ofAinf (xi (p := 3)) ∈ Acris.pdFil (p := 3) 1 := by
      have := Acris.factorial_mul_pd 1 (Acris.ofAinf (xi (p := 3))) Acris.ofAinf_xi_mem_pdIdeal
      simp only [Nat.factorial_one, Nat.cast_one, one_mul, pow_one] at this
      rw [← this]; exact Acris.pd_xi_mem_pdFil 1
    exact Ideal.mul_mem_right _ _ hxi1
  have ha3_sq_pd2 : Acris.ofAinf ((a - 3) ^ 2) ∈ Acris.pdFil (p := 3) 2 := by
    rw [hq, mul_pow, map_mul, map_pow]
    have hxi2 : (Acris.ofAinf (xi (p := 3))) ^ 2 ∈ Acris.pdFil (p := 3) 2 := by
      have := Acris.factorial_mul_pd 2 (Acris.ofAinf (xi (p := 3))) Acris.ofAinf_xi_mem_pdIdeal
      rw [← this]; exact Ideal.mul_mem_left _ _ (Acris.pd_xi_mem_pdFil 2)
    exact Ideal.mul_mem_right _ _ hxi2
  set pd3xi : Acris (p := 3) := Acris.pd 3 (Acris.ofAinf (xi (p := 3))) Acris.ofAinf_xi_mem_pdIdeal
  set z₁ : Acris (p := 3) := 2 * Acris.ofAinf (q ^ 3) * pd3xi
  have hz₁_mem : z₁ ∈ Acris.pdFil (p := 3) 3 :=
    Ideal.mul_mem_left _ _ (Acris.pd_xi_mem_pdFil 3)
  set x₁ : Acris (p := 3) := Acris.ofAinf (a - 3) + Acris.ofAinf ((a - 3) ^ 2) + z₁
  have hx₁_pd1 : x₁ ∈ Acris.pdFil (p := 3) 1 :=
    Submodule.add_mem _ (Submodule.add_mem _ ha3_pd1 (Acris.pdFil_antitone (by omega) ha3_sq_pd2))
      (Acris.pdFil_antitone (by omega) hz₁_mem)
  have hdiv_a3 : Acris.divFrob 1 (by omega) ⟨Acris.ofAinf (a - 3), ha3_pd1⟩ =
      z₁ + 4 * Acris.ofAinf ((a - 3) ^ 2) + 16 * Acris.ofAinf (a - 3) + 20 := by
    apply Acris.p_regular (p := 3)
    change ((3 : ℕ) : Acris (p := 3)) * Acris.divFrob 1 (by omega) ⟨Acris.ofAinf (a - 3), ha3_pd1⟩ =
      ((3 : ℕ) : Acris (p := 3)) * (z₁ + 4 * Acris.ofAinf ((a - 3) ^ 2) + 16 * Acris.ofAinf (a - 3) + 20)
    have hp1 := Acris.p_pow_mul_divFrob 1 (by omega) ⟨Acris.ofAinf (a - 3), ha3_pd1⟩
    rw [pow_one] at hp1
    rw [hp1]
    change Acris.frob (Acris.ofAinf (a - 3)) = _
    have hfrob_a3 : Acris.frob (Acris.ofAinf (a - 3)) = Acris.ofAinf ((a - 3) ^ 3 + 12 * (a - 3) ^ 2 + 48 * (a - 3) + 60) := by
      rw [Acris.frob, Acris.act_ofAinf]
      change Acris.ofAinf (frobEnd (a - 3)) = _
      congr 1
      have hfe : frobEnd (a - 3) = (a + 1) ^ 3 - 4 := by
        simp only [a, map_sub, map_one, map_ofNat, frobEnd_teichmuller]
        ring
      rw [hfe]; ring
    have hcube : Acris.ofAinf ((a - 3) ^ 3) = 3 * z₁ := by
      rw [hq, mul_pow, map_mul, map_pow]
      have hfac := Acris.factorial_mul_pd 3 (Acris.ofAinf (xi (p := 3))) Acris.ofAinf_xi_mem_pdIdeal
      change ((3! : ℕ) : Acris (p := 3)) * pd3xi = (Acris.ofAinf (xi (p := 3))) ^ 3 at hfac
      rw [← hfac]; simp only [z₁]; norm_num [Nat.factorial]; ring
    rw [hfrob_a3, map_add, map_add, map_add, map_mul, map_mul, map_ofNat, map_ofNat, map_ofNat, hcube]
    norm_num; ring
  have hdiv_sq : (3 : Acris (p := 3)) ∣
      Acris.divFrob 1 (by omega) ⟨Acris.ofAinf ((a - 3) ^ 2), Acris.pdFil_antitone (by omega) ha3_sq_pd2⟩ := by
    refine ⟨Acris.divFrob 2 (by omega) ⟨Acris.ofAinf ((a - 3) ^ 2), ha3_sq_pd2⟩, ?_⟩
    exact Acris.divFrob_succ (r := 1) (by omega) ⟨Acris.ofAinf ((a - 3) ^ 2), ha3_sq_pd2⟩
  have hdiv_pd3 : (3 : Acris (p := 3)) ∣
      Acris.divFrob 1 (by omega) ⟨z₁, Acris.pdFil_antitone (by omega) hz₁_mem⟩ :=
    Acris.p_dvd_divFrob_of_mem_pdFil_p (r := 1) (by omega) hz₁_mem
  have hdiv_x₁ : (3 : Acris (p := 3)) ∣ Acris.divFrob 1 (by omega) ⟨x₁, hx₁_pd1⟩ - x₁ - 2 := by
    have hsplit : (⟨x₁, hx₁_pd1⟩ : Acris.pdFil (p := 3) 1) =
        ⟨Acris.ofAinf (a - 3), ha3_pd1⟩ +
        ⟨Acris.ofAinf ((a - 3) ^ 2), Acris.pdFil_antitone (by omega) ha3_sq_pd2⟩ +
        ⟨z₁, Acris.pdFil_antitone (by omega) hz₁_mem⟩ := Subtype.ext rfl
    rcases hdiv_sq with ⟨wsq, hwsq⟩
    rcases hdiv_pd3 with ⟨wpd3, hwpd3⟩
    refine ⟨Acris.ofAinf ((a - 3) ^ 2) + 5 * Acris.ofAinf (a - 3) + 6 + wsq + wpd3, ?_⟩
    rw [hsplit, (Acris.divFrob 1 (by omega)).map_add, (Acris.divFrob 1 (by omega)).map_add,
      hdiv_a3, hwsq, hwpd3]
    simp only [x₁]; ring
  exact ⟨uFlat, a, x₁, z₁, hx₁_pd1, huFlat, rfl, hz₁_mem, by rw [map_add], hdiv_x₁⟩

set_option maxHeartbeats 2000000 in
/-- **Key `r = 0` impossibility for `p = 3` (`k = 1`):**
There is no `x ∈ Acris.pdFil 1` (at `p = 3`) with `φ_1(x) - x ≡ 1 (mod 3)` and
`g • x ≡ x (mod 3)` for all `g : Gp 3`. -/
private lemma Acris.not_exists_divFrob_sub_self_eq_one_of_eq_three
    (hp3 : p = 3) {k : ℕ} (hk1 : 1 ≤ k) (hk : k < p - 1)
    {x : Acris (p := p)} (hx : x ∈ Acris.pdFil (p := p) k)
    (hfrob : (p : Acris (p := p)) ∣ Acris.divFrob k (Nat.le_of_lt hk) ⟨x, hx⟩ - x - 1)
    (hgal : ∀ g : Gp p, (p : Acris (p := p)) ∣ Acris.galAct g x - x) : False := by
  subst hp3
  have hk_eq : k = 1 := by omega
  subst hk_eq
  have : Fact (Nat.Prime 3) := ⟨hp.out⟩
  obtain ⟨uFlat, a, x₁, z₁, hx₁_pd1, huFlat, ha_def, hz₁_mem, hx₁_eq, hdiv_x₁⟩ := exists_kummer_elem_p3
  -- Compare `x` and `2 * x₁` via `AcrisMod.ker_divFrob_sub_id_tPrim 1`: `x - 2 * x₁ ≡ b • tPrim (mod 3)`.
  have hdiff_pd1 : x - 2 * x₁ ∈ Acris.pdFil (p := 3) 1 :=
    Submodule.sub_mem _ hx (Ideal.mul_mem_left _ _ hx₁_pd1)
  have hdiff_fix : AcrisMod.divFrob (p := 3) 1 1 (by omega)
      ⟨AcrisMod.mk 1 (x - 2 * x₁), Ideal.mem_map_of_mem (AcrisMod.mk (p := 3) 1).toRingHom hdiff_pd1⟩ =
      AcrisMod.mk 1 (x - 2 * x₁) := by
    rw [AcrisMod.divFrob_mk 1 1 (by omega) ⟨x - 2 * x₁, hdiff_pd1⟩]
    change Ideal.Quotient.mk (Ideal.span {((3 : Acris (p := 3)) ^ 1)}) _ =
      Ideal.Quotient.mk (Ideal.span {((3 : Acris (p := 3)) ^ 1)}) _
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, pow_one]
    have hsub_div : Acris.divFrob 1 (by omega) ⟨x - 2 * x₁, hdiff_pd1⟩ =
        Acris.divFrob 1 (by omega) ⟨x, hx⟩ - 2 * Acris.divFrob 1 (by omega) ⟨x₁, hx₁_pd1⟩ := by
      have h1 : (⟨x - 2 * x₁, hdiff_pd1⟩ : Acris.pdFil (p := 3) 1) =
          ⟨x, hx⟩ - (2 : ℤ_[3]) • ⟨x₁, hx₁_pd1⟩ := Subtype.ext (by
        change x - 2 * x₁ = x - (2 : ℤ_[3]) • x₁
        rw [Algebra.smul_def, map_ofNat])
      rw [h1, map_sub, map_smul, Algebra.smul_def, map_ofNat]
    rcases hfrob with ⟨wf, hwf⟩
    rcases hdiv_x₁ with ⟨w1, hw1⟩
    refine ⟨wf - 2 * w1 - 1, ?_⟩
    rw [hsub_div]
    linear_combination hwf - 2 * hw1
  obtain ⟨b_t, hb_t⟩ := AcrisMod.ker_divFrob_sub_id_tPrim (p := 3) 1 (r := 1) (by omega)
    (AcrisMod.mk 1 (x - 2 * x₁)) (Ideal.mem_map_of_mem (AcrisMod.mk (p := 3) 1).toRingHom hdiff_pd1) hdiff_fix
  have hx_sub_2x₁ : (3 : Acris (p := 3)) ∣ x - 2 * x₁ - b_t • Acris.tPrim (p := 3) := by
    have h0 : AcrisMod.mk (p := 3) 1 (x - 2 * x₁ - b_t • Acris.tPrim (p := 3)) = 0 := by
      have hsub : AcrisMod.mk (p := 3) 1 (x - 2 * x₁ - b_t • Acris.tPrim (p := 3)) =
          AcrisMod.mk (p := 3) 1 (x - 2 * x₁) - AcrisMod.mk (p := 3) 1 (b_t • Acris.tPrim (p := 3)) :=
        RingHom.map_sub (AcrisMod.mk (p := 3) 1).toRingHom _ _
      rw [hsub, map_smul, hb_t, pow_one (Acris.tPrim (p := 3)), sub_self]
    change Ideal.Quotient.mk (Ideal.span {((3 : Acris (p := 3)) ^ 1)}) _ = 0 at h0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, pow_one] at h0
    exact h0
  -- Step 5: Pick `g ∈ Gp 3` with `3 ∣ cyclotomicGp g - 1` and moving `uFlat.untiltRoot 1`.
  set rCp : ℂ_[3] := ((uFlat.untiltRoot 1 : OC (p := 3)) : ℂ_[3])
  have hrCp_cube : rCp ^ 3 = 4 := by
    have h1 := congrArg Subtype.val (untiltRoot_one_pow uFlat)
    rw [huFlat] at h1
    change rCp ^ 3 = ((4 : OC (p := 3)) : ℂ_[3]) at h1
    have h4 : ((4 : OC (p := 3)) : ℂ_[3]) = 4 := map_ofNat (valRingCp (p := 3)).subtype 4
    exact h1.trans h4
  -- Find a cube root `r₀ : PadicAlgCl 3` of `4` whose image in `ℂ_[3]` equals `rCp`.
  have hr₀_ex : ∃ r₀ : PadicAlgCl 3, (r₀ : ℂ_[3]) = rCp ∧ r₀ ^ 3 = 4 := by
    have hP_deg : (Polynomial.X ^ 3 - Polynomial.C (4 : PadicAlgCl 3)).degree ≠ 0 := by
      rw [Polynomial.degree_X_pow_sub_C (by omega : 0 < 3)]; decide
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_root _ hP_deg
    have hα3 : α ^ 3 = 4 := by simpa [Polynomial.IsRoot, sub_eq_zero] using hα
    have hQ_deg : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (PadicAlgCl 3)).degree ≠ 0 := by
      have hnat : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (PadicAlgCl 3)).natDegree = 2 := by
        compute_degree!
      rw [Polynomial.degree_eq_natDegree (by intro h0; rw [h0] at hnat; norm_num at hnat), hnat]
      decide
    obtain ⟨ω, hω⟩ := IsAlgClosed.exists_root _ hQ_deg
    have hω_eq : ω ^ 2 + ω + 1 = 0 := by simpa [Polynomial.IsRoot] using hω
    have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω_eq
    have hfac : (rCp - (α : ℂ_[3])) * (rCp - ((ω * α : PadicAlgCl 3) : ℂ_[3])) *
        (rCp - ((ω ^ 2 * α : PadicAlgCl 3) : ℂ_[3])) = 0 := by
      have hαc : (α : ℂ_[3]) ^ 3 = 4 := by
        change (algebraMap (PadicAlgCl 3) ℂ_[3] α) ^ 3 = 4
        rw [← map_pow, hα3, map_ofNat]
      have hωc : (ω : ℂ_[3]) ^ 2 + (ω : ℂ_[3]) + 1 = 0 := by
        change (algebraMap (PadicAlgCl 3) ℂ_[3] ω) ^ 2 + algebraMap (PadicAlgCl 3) ℂ_[3] ω + 1 = 0
        rw [← map_pow, ← map_add, ← map_one (algebraMap (PadicAlgCl 3) ℂ_[3]), ← map_add, hω_eq, map_zero]
      have hωc3 : (ω : ℂ_[3]) ^ 3 = 1 := by linear_combination ((ω : ℂ_[3]) - 1) * hωc
      have hcast1 : ((ω * α : PadicAlgCl 3) : ℂ_[3]) = (ω : ℂ_[3]) * (α : ℂ_[3]) :=
        map_mul (algebraMap (PadicAlgCl 3) ℂ_[3]) ω α
      have hcast2 : ((ω ^ 2 * α : PadicAlgCl 3) : ℂ_[3]) = (ω : ℂ_[3]) ^ 2 * (α : ℂ_[3]) := by
        change algebraMap (PadicAlgCl 3) ℂ_[3] (ω ^ 2 * α) = _
        rw [map_mul, map_pow]; rfl
      rw [hcast1, hcast2]
      linear_combination hrCp_cube - hαc - rCp ^ 2 * (α : ℂ_[3]) * hωc +
        rCp * (α : ℂ_[3]) ^ 2 * (ω : ℂ_[3]) * hωc - (α : ℂ_[3]) ^ 3 * hωc3
    rcases mul_eq_zero.mp hfac with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact ⟨α, (sub_eq_zero.mp h1).symm, hα3⟩
      · exact ⟨ω * α, (sub_eq_zero.mp h2).symm, by rw [mul_pow, hω3, one_mul, hα3]⟩
    · exact ⟨ω ^ 2 * α, (sub_eq_zero.mp h3).symm, by rw [mul_pow, ← pow_mul, mul_comm 2 3, pow_mul, hω3, one_pow, one_mul, hα3]⟩
  obtain ⟨r₀, hr₀_coe, hr₀_cube⟩ := hr₀_ex
  obtain ⟨g, hg_chi, hg_r₀⟩ := exists_gp3_chi_eq_one_mod_3_and_move_cbrt4 r₀ hr₀_cube
  -- Step 6: Deduce `(3 : Acris) ∣ Acris.galAct g x₁ - x₁`.
  have hgal_t : (3 : Acris (p := 3)) ∣ Acris.galAct g (Acris.tPrim (p := 3)) - Acris.tPrim (p := 3) := by
    rw [Acris.galAct_tPrim]
    rcases hg_chi with ⟨wχ, hwχ⟩
    refine ⟨wχ • Acris.tPrim (p := 3), ?_⟩
    have h1 : ((cyclotomicGp g : ℤ_[3]) - 1) • Acris.tPrim (p := 3) =
        (cyclotomicGp g : ℤ_[3]) • Acris.tPrim (p := 3) - Acris.tPrim (p := 3) := by
      rw [sub_smul, one_smul]
    rw [← h1, hwχ, mul_smul, Algebra.smul_def, Algebra.smul_def]
    simp [map_ofNat]
  have hgal_2x₁ : (3 : Acris (p := 3)) ∣ Acris.galAct g (2 * x₁) - 2 * x₁ := by
    rcases hgal g with ⟨wg, hwg⟩
    rcases hx_sub_2x₁ with ⟨wd, hwd⟩
    rcases hgal_t with ⟨wt, hwt⟩
    refine ⟨wg - Acris.galAct g wd + wd - b_t • wt, ?_⟩
    have hgx_sub : Acris.galAct g (x - 2 * x₁ - b_t • Acris.tPrim (p := 3)) =
        Acris.galAct g x - Acris.galAct g (2 * x₁) - b_t • Acris.galAct g (Acris.tPrim (p := 3)) := by
      rw [map_sub (Acris.galAct (p := 3) g), map_sub (Acris.galAct (p := 3) g),
        map_smul (Acris.galAct (p := 3) g)]
    have hgx_d : Acris.galAct g (x - 2 * x₁ - b_t • Acris.tPrim (p := 3)) = (3 : Acris (p := 3)) * Acris.galAct g wd := by
      rw [hwd, map_mul, map_ofNat]
    rw [hgx_sub] at hgx_d
    have hbt' : b_t • Acris.galAct g (Acris.tPrim (p := 3)) - b_t • Acris.tPrim (p := 3) =
        (3 : Acris (p := 3)) * (b_t • wt) := by
      rw [← smul_sub, hwt, Algebra.smul_def, Algebra.smul_def]; ring
    linear_combination hwg - hgx_d + hwd - hbt'
  have hgal_x₁ : (3 : Acris (p := 3)) ∣ Acris.galAct g x₁ - x₁ := by
    rcases hgal_2x₁ with ⟨w, hw⟩
    refine ⟨-(Acris.galAct g x₁ - x₁) + 2 * w, ?_⟩
    have h2 : Acris.galAct g (2 * x₁) = 2 * Acris.galAct g x₁ := by
      rw [map_mul (Acris.galAct (p := 3) g), map_ofNat]
    rw [h2] at hw
    linear_combination 2 * hw
  -- Apply the bridge lemma to `hgal_x₁`, then `OFlat.coeff 1`, and get a norm contradiction in `ℂ_[3]`.
  have hdvd_oflat : (WittVector.constantCoeff (xi (p := 3))) ^ 3 ∣
      g • ((uFlat - 1) + (uFlat - 1) ^ 2) - ((uFlat - 1) + (uFlat - 1) ^ 2) := by
    have hz₁_gal : Acris.galAct g z₁ - z₁ ∈ Acris.pdFil (p := 3) 3 :=
      Submodule.sub_mem _ (Acris.galAct_mem_pdFil g 3 hz₁_mem) hz₁_mem
    have hgal_split : (3 : Acris (p := 3)) ∣
        Acris.ofAinf (g • ((a - 3) + (a - 3) ^ 2) - ((a - 3) + (a - 3) ^ 2)) + (Acris.galAct g z₁ - z₁) := by
      rcases hgal_x₁ with ⟨w, hw⟩
      refine ⟨w, ?_⟩
      have hmap : Acris.ofAinf (g • ((a - 3) + (a - 3) ^ 2) - ((a - 3) + (a - 3) ^ 2)) =
          Acris.galAct g (Acris.ofAinf ((a - 3) + (a - 3) ^ 2)) - Acris.ofAinf ((a - 3) + (a - 3) ^ 2) := by
        rw [map_sub]; congr 1; exact (Acris.act_ofAinf (1, g) _).symm
      rw [hmap]
      rw [hx₁_eq, map_add (Acris.galAct (p := 3) g)] at hw
      linear_combination hw
    have hdvd := Acris.xi_pow_p_dvd_constantCoeff_of_mem_p_add_pdFil_p hz₁_gal hgal_split
    have hcc_a3 : WittVector.constantCoeff (a - 3) = uFlat - 1 := by
      have h1 : WittVector.constantCoeff a = uFlat - 1 := by
        rw [ha_def, map_sub, map_one,
          WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]
      have h30 : WittVector.constantCoeff (3 : Ainf (p := 3)) = 0 := by
        rw [show (3 : Ainf (p := 3)) = ((3 : ℕ) : Ainf (p := 3)) by norm_num, map_natCast, CharP.cast_eq_zero]
      rw [map_sub, h1, h30, sub_zero]
    have hcc_expr : WittVector.constantCoeff ((a - 3) + (a - 3) ^ 2) = (uFlat - 1) + (uFlat - 1) ^ 2 := by
      rw [map_add, map_pow, hcc_a3]
    have hcc_gexpr : WittVector.constantCoeff (g • ((a - 3) + (a - 3) ^ 2)) =
        g • ((uFlat - 1) + (uFlat - 1) ^ 2) := by
      change g • WittVector.constantCoeff ((a - 3) + (a - 3) ^ 2) = _
      rw [hcc_expr]
    rw [map_sub, hcc_gexpr, hcc_expr] at hdvd
    exact hdvd
  -- Apply `OFlat.coeff 1`.
  have hcoeff_eq : (g • ((uFlat - 1) + (uFlat - 1) ^ 2)).coeff 1 = ((uFlat - 1) + (uFlat - 1) ^ 2).coeff 1 := by
    rcases hdvd_oflat with ⟨q₀, hq₀⟩
    have h1 := congrArg (fun v : OFlat (p := 3) => v.coeff 1) hq₀
    rw [map_sub, map_mul, (xi_constantCoeff_untilt_props (p := 3)).2, zero_mul] at h1
    exact sub_eq_zero.mp h1
  -- Compute in `OC / (3)`: `(3 : OC) ∣ (g • rOC)^2 - g • rOC - (rOC^2 - rOC)`.
  set rOC : OC (p := 3) := uFlat.untiltRoot 1
  have h3_dvd_oc : (3 : OC (p := 3)) ∣ ((g • rOC) ^ 2 - g • rOC) - (rOC ^ 2 - rOC) := by
    have halg : (uFlat - 1) + (uFlat - 1) ^ 2 = uFlat ^ 2 - uFlat := by ring
    rw [halg, smul_sub, smul_pow', map_sub, map_pow, map_sub, map_pow,
      coeff_one_smul_oflat g uFlat, ← OFlat.mk_untiltRoot 1 uFlat] at hcoeff_eq
    have hqeq : Ideal.Quotient.mk (Ideal.span {((3 : ℕ) : OC (p := 3))}) ((g • rOC) ^ 2 - g • rOC) =
        Ideal.Quotient.mk (Ideal.span {((3 : ℕ) : OC (p := 3))}) (rOC ^ 2 - rOC) := by
      have h1 : ∀ {R : Type} [CommRing R] (I : Ideal R) (y : R),
          Ideal.Quotient.mk I (y ^ 2 - y) = (Ideal.Quotient.mk I y) ^ 2 - Ideal.Quotient.mk I y :=
        fun _ _ => by rw [map_sub, map_pow]
      rw [h1 _ (g • rOC), h1 _ rOC]
      exact hcoeff_eq
    have hmem := Ideal.Quotient.eq.mp hqeq
    exact Ideal.mem_span_singleton.mp hmem
  exact not_three_dvd_kummer_diff_of_move_cbrt4 rOC r₀ hr₀_coe hr₀_cube g hg_r₀ h3_dvd_oc

set_option maxHeartbeats 2000000 in
/-- **`r < s` case of the `A_cris` key lemma (all primes `p`):** -/
theorem Acris.p_dvd_of_divFrob_sub_self_mod_p_lt
    {r s : ℕ} (hrs : r < s) (hs : s < p - 1)
    {x : Acris (p := p)} (hx : x ∈ Acris.pdFil (p := p) s) {c : ℤ_[p]}
    (hfrob : (p : Acris (p := p)) ∣
      Acris.divFrob s (Nat.le_of_lt hs) ⟨x, hx⟩ - x - c • Acris.tPrim (p := p) ^ r)
    (hgal : ∀ g : Gp p, (p : Acris (p := p)) ∣
      Acris.galAct g x - ((cyclotomicGp g : ℤ_[p]) ^ r) • x) :
    (p : ℤ_[p]) ∣ c := by
  have : Fact p.Prime := ⟨hp.out⟩
  by_contra hnot_dvd
  -- `c` is a unit in `ℤ_[p]`.
  have hc_unit : IsUnit c := by
    by_contra hnu
    have hlt : ‖c‖ < 1 := lt_of_le_of_ne (PadicInt.norm_le_one c)
      (fun h1 => hnu (PadicInt.isUnit_iff.mpr h1))
    by_cases hc0 : c = 0
    · subst hc0; exact hnot_dvd (dvd_zero _)
    · have hval_pos : 1 ≤ PadicInt.valuation c := by
        have hval_eq : ‖(c : ℚ_[p])‖ = (p : ℝ) ^ (-(PadicInt.valuation c : ℤ)) := by
          rw [← PadicInt.norm_def, PadicInt.norm_eq_zpow_neg_valuation hc0]
        rw [PadicInt.norm_def, hval_eq] at hlt
        by_contra hlt1
        push Not at hlt1
        have hv0 : PadicInt.valuation c = 0 := by omega
        rw [hv0] at hlt; simp at hlt
      have hnorm_le : ‖(c : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(1 : ℤ)) := by
        rw [← PadicInt.norm_def, PadicInt.norm_eq_zpow_neg_valuation hc0]
        exact zpow_le_zpow_right₀ (Nat.one_le_cast.mpr hp.out.one_lt.le) (by omega)
      have hmem := (PadicInt.norm_le_pow_iff_mem_span_pow c 1).mp (by simpa using hnorm_le)
      exact hnot_dvd (by simpa [pow_one, Ideal.mem_span_singleton] using hmem)
  rcases hc_unit.exists_left_inv with ⟨cinv, hcinv⟩
  set k : ℕ := s - r
  have hk1 : 1 ≤ k := by omega
  have hk : k < p - 1 := by omega
  have hkr : k + r = s := by omega
  -- Step 1: Pick `x_k ∈ pdFil k` with `divFrob k x_k - x_k = 1` (exact in `Acris`).
  obtain ⟨⟨x_k, hx_k⟩, hx_k_eq⟩ := Acris.divFrob_sub_id_surjective (p := p) hk (1 : Acris (p := p))
  -- Show `x_k * tPrim ^ r ∈ pdFil s` and `divFrob s (x_k * tPrim ^ r) = divFrob k x_k * tPrim ^ r`.
  have hmul_pd : x_k * Acris.tPrim (p := p) ^ r ∈ Acris.pdFil (p := p) s := by
    obtain ⟨a, y, hy_pd, hx_k_decomp⟩ := Acris.exists_ofAinf_add_mem_pdFil x_k
    have hy_k : y ∈ Acris.pdFil (p := p) k := Acris.pdFil_antitone (by omega) hy_pd
    have ha_pd : Acris.ofAinf a ∈ Acris.pdFil (p := p) k := by
      have := Submodule.sub_mem _ hx_k hy_k
      rwa [hx_k_decomp, add_sub_cancel_right] at this
    have hdvd_bdr : (algebraMap Ainf BdRPlus (xi (p := p))) ^ k ∣ algebraMap Ainf BdRPlus a := by
      simpa [Acris.fil, Ideal.mem_comap, Ideal.mem_span_singleton, Acris.toBdRPlus_ofAinf] using
        Acris.pdFil_le_fil k ha_pd
    have hdvd_bplus : (algebraMap Ainf BPlus (xi (p := p))) ^ k ∣ algebraMap Ainf BPlus a := by
      rw [IsScalarTower.algebraMap_apply Ainf BPlus BdRPlus] at hdvd_bdr
      exact BdRPlus.xi_pow_dvd_iff.mp hdvd_bdr
    obtain ⟨b, rfl⟩ : xi (p := p) ^ k ∣ a := xi_pow_dvd_of_algebraMap_BPlus_dvd hdvd_bplus
    obtain ⟨u_t, hu_t⟩ := Acris.associated_mu_tPrim (p := p)
    rw [hx_k_decomp, add_mul]
    refine Submodule.add_mem _ ?_ (Ideal.mul_mem_right _ _ (Acris.pdFil_antitone (by omega) hy_pd))
    have ht_eq : Acris.tPrim (p := p) ^ r =
        (Acris.ofAinf (xi (p := p))) ^ r * (Acris.ofAinf (tau (p := p) ^ r) * (u_t : Acris (p := p)) ^ r) := by
      rw [← hu_t, mul_pow, ← xi_mul_tau, map_mul, mul_pow, map_pow, mul_assoc]
    rw [ht_eq, map_mul, map_pow]
    have hxi_s : (Acris.ofAinf (xi (p := p))) ^ s ∈ Acris.pdFil (p := p) s := by
      rw [← Acris.factorial_mul_pd s (Acris.ofAinf (xi (p := p))) Acris.ofAinf_xi_mem_pdIdeal]
      exact Ideal.mul_mem_left _ _ (Acris.pd_xi_mem_pdFil s)
    have hrearr : (Acris.ofAinf (xi (p := p))) ^ k * Acris.ofAinf b *
        ((Acris.ofAinf (xi (p := p))) ^ r * (Acris.ofAinf (tau (p := p) ^ r) * (u_t : Acris (p := p)) ^ r)) =
        (Acris.ofAinf (xi (p := p))) ^ s * (Acris.ofAinf b * (Acris.ofAinf (tau (p := p) ^ r) * (u_t : Acris (p := p)) ^ r)) := by
      rw [← hkr, pow_add]; ring
    rw [hrearr]
    exact Ideal.mul_mem_right _ _ hxi_s
  have hdiv_mul : Acris.divFrob s (Nat.le_of_lt hs) ⟨x_k * Acris.tPrim (p := p) ^ r, hmul_pd⟩ =
      Acris.divFrob k (Nat.le_of_lt hk) ⟨x_k, hx_k⟩ * Acris.tPrim (p := p) ^ r := by
    apply Acris.p_pow_regular (p := p) s
    change (p : Acris (p := p)) ^ s * Acris.divFrob s (Nat.le_of_lt hs) ⟨x_k * Acris.tPrim (p := p) ^ r, hmul_pd⟩ = _
    rw [Acris.p_pow_mul_divFrob]
    change Acris.frob (x_k * Acris.tPrim (p := p) ^ r) = _
    rw [map_mul, map_pow, Acris.frob_tPrim, mul_pow, ← hkr, pow_add]
    have hfk := Acris.p_pow_mul_divFrob k (Nat.le_of_lt hk) ⟨x_k, hx_k⟩
    change (p : Acris (p := p)) ^ k * Acris.divFrob k (Nat.le_of_lt hk) ⟨x_k, hx_k⟩ = Acris.frob x_k at hfk
    rw [← hfk]; ring
  -- Step 2: Compare `cinv • x` with `x_k * tPrim ^ r` via `AcrisMod.ker_divFrob_sub_id_tPrim 1 s hs`.
  set y : Acris (p := p) := cinv • x - x_k * Acris.tPrim (p := p) ^ r
  have hy_pd : y ∈ Acris.pdFil (p := p) s :=
    Submodule.sub_mem _ (by rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ hx) hmul_pd
  have hy_fix : AcrisMod.divFrob (p := p) 1 s (Nat.le_of_lt hs)
      ⟨AcrisMod.mk 1 y, Ideal.mem_map_of_mem (AcrisMod.mk (p := p) 1).toRingHom hy_pd⟩ = AcrisMod.mk 1 y := by
    rw [AcrisMod.divFrob_mk 1 s (Nat.le_of_lt hs) ⟨y, hy_pd⟩, ← sub_eq_zero, ← map_sub (AcrisMod.mk (p := p) 1)]
    change Ideal.Quotient.mk (Ideal.span {((p : Acris (p := p)) ^ 1)}) _ = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, pow_one]
    have hdiv_y : Acris.divFrob s (Nat.le_of_lt hs) ⟨y, hy_pd⟩ =
        cinv • Acris.divFrob s (Nat.le_of_lt hs) ⟨x, hx⟩ -
          Acris.divFrob k (Nat.le_of_lt hk) ⟨x_k, hx_k⟩ * Acris.tPrim (p := p) ^ r := by
      have h1 : (⟨y, hy_pd⟩ : Acris.pdFil (p := p) s) =
          cinv • ⟨x, hx⟩ - ⟨x_k * Acris.tPrim (p := p) ^ r, hmul_pd⟩ := Subtype.ext rfl
      rw [h1, map_sub, map_smul, hdiv_mul]
    rcases hfrob with ⟨wf, hwf⟩
    refine ⟨cinv • wf, ?_⟩
    have hwf' : cinv • (Acris.divFrob s (Nat.le_of_lt hs) ⟨x, hx⟩ - x - c • Acris.tPrim (p := p) ^ r) =
        (p : Acris (p := p)) * (cinv • wf) := by
      rw [hwf, Algebra.smul_def, Algebra.smul_def]; ring
    rw [smul_sub, smul_sub, smul_smul, hcinv, one_smul] at hwf'
    rw [hdiv_y]
    have hx_k_t : (Acris.divFrob k (Nat.le_of_lt hk) ⟨x_k, hx_k⟩ - x_k) * Acris.tPrim (p := p) ^ r =
        Acris.tPrim (p := p) ^ r := by rw [hx_k_eq, one_mul]
    linear_combination hwf' - hx_k_t
  obtain ⟨b_t, hb_t⟩ := AcrisMod.ker_divFrob_sub_id_tPrim (p := p) 1 hs
    (AcrisMod.mk 1 y) (Ideal.mem_map_of_mem (AcrisMod.mk (p := p) 1).toRingHom hy_pd) hy_fix
  -- Step 3: Set `x₀ := x_k + b_t • tPrim ^ k ∈ pdFil k`.
  set x₀ : Acris (p := p) := x_k + b_t • Acris.tPrim (p := p) ^ k
  have hx₀_pd : x₀ ∈ Acris.pdFil (p := p) k :=
    Submodule.add_mem _ hx_k (by rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ (Acris.tPrim_pow_mem_pdFil k))
  have hx₀_frob : Acris.divFrob k (Nat.le_of_lt hk) ⟨x₀, hx₀_pd⟩ - x₀ = 1 := by
    have h1 : (⟨x₀, hx₀_pd⟩ : Acris.pdFil (p := p) k) =
        ⟨x_k, hx_k⟩ + b_t • ⟨Acris.tPrim (p := p) ^ k, Acris.tPrim_pow_mem_pdFil k⟩ := Subtype.ext rfl
    rw [h1, map_add, map_smul, Acris.divFrob_tPrim_pow k (Nat.le_of_lt hk)]
    change Acris.divFrob k (Nat.le_of_lt hk) ⟨x_k, hx_k⟩ + b_t • Acris.tPrim (p := p) ^ k -
      (x_k + b_t • Acris.tPrim (p := p) ^ k) = 1
    linear_combination hx_k_eq
  -- Step 4: Show `∀ g : Gp p, (p : Acris) ∣ Acris.galAct g x₀ - x₀` using `Acris.ker_divFrob_sub_id_tPrim`.
  have hx₀_mul_eq : (p : Acris (p := p)) ∣ cinv • x - x₀ * Acris.tPrim (p := p) ^ r := by
    have h0 : AcrisMod.mk (p := p) 1 (y - b_t • Acris.tPrim (p := p) ^ s) = 0 := by
      rw [map_sub, map_smul, hb_t, sub_self]
    change Ideal.Quotient.mk (Ideal.span {((p : Acris (p := p)) ^ 1)}) _ = 0 at h0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, pow_one] at h0
    have heq : y - b_t • Acris.tPrim (p := p) ^ s = cinv • x - x₀ * Acris.tPrim (p := p) ^ r := by
      simp only [y, x₀, add_mul, smul_mul_assoc, ← pow_add, hkr]; ring
    rwa [heq] at h0
  have hx₀_gal : ∀ g : Gp p, (p : Acris (p := p)) ∣ Acris.galAct g x₀ - x₀ := by
    intro g
    have hgx₀_pd : Acris.galAct g x₀ - x₀ ∈ Acris.pdFil (p := p) k :=
      Submodule.sub_mem _ (Acris.galAct_mem_pdFil g k hx₀_pd) hx₀_pd
    have hgx₀_fix : Acris.divFrob k (Nat.le_of_lt hk) ⟨Acris.galAct g x₀ - x₀, hgx₀_pd⟩ =
        Acris.galAct g x₀ - x₀ := by
      have h1 : (⟨Acris.galAct g x₀ - x₀, hgx₀_pd⟩ : Acris.pdFil (p := p) k) =
          ⟨Acris.galAct g x₀, Acris.galAct_mem_pdFil g k hx₀_pd⟩ - ⟨x₀, hx₀_pd⟩ := Subtype.ext rfl
      rw [h1, map_sub]
      have hcomm := Acris.galAct_divFrob g k (Nat.le_of_lt hk) ⟨x₀, hx₀_pd⟩
      rw [← hcomm]
      have hgx : Acris.galAct g (Acris.divFrob k (Nat.le_of_lt hk) ⟨x₀, hx₀_pd⟩ - x₀) = 1 := by
        rw [hx₀_frob, map_one]
      rw [map_sub] at hgx
      linear_combination hgx - hx₀_frob
    obtain ⟨lam_g, hlam_g⟩ := Acris.ker_divFrob_sub_id_tPrim hk hgx₀_pd hgx₀_fix
    -- Multiply by `tPrim ^ r`: `(p : Acris) ∣ lam_g • tPrim ^ s`, hence `(p : ℤ_[p]) ∣ lam_g`.
    have hmul_dvd : (p : Acris (p := p)) ∣ lam_g • Acris.tPrim (p := p) ^ s := by
      have hprod : lam_g • Acris.tPrim (p := p) ^ s = (Acris.galAct g x₀ - x₀) * Acris.tPrim (p := p) ^ r := by
        rw [hlam_g, smul_mul_assoc, ← pow_add, hkr]
      rw [hprod]
      rcases hx₀_mul_eq with ⟨w1, hw1⟩
      rcases hgal g with ⟨w2, hw2⟩
      set χr : ℤ_[p] := (cyclotomicGp g : ℤ_[p]) ^ r
      have hχr_unit : IsUnit χr := (cyclotomicGp g).isUnit.pow r
      rcases hχr_unit.exists_left_inv with ⟨χinv, hχinv⟩
      refine ⟨χinv • (cinv • w2 - Acris.galAct g w1 + χr • w1), ?_⟩
      have hact1 : Acris.galAct g (cinv • x - x₀ * Acris.tPrim (p := p) ^ r) =
          (p : Acris (p := p)) * Acris.galAct g w1 := by
        rw [hw1, map_mul, map_natCast]
      rw [map_sub, map_smul, map_mul, Acris.galAct_tPrim_pow r g, mul_smul_comm] at hact1
      have hkey : χr • ((Acris.galAct g x₀ - x₀) * Acris.tPrim (p := p) ^ r) =
          (p : Acris (p := p)) * (cinv • w2 - Acris.galAct g w1 + χr • w1) := by
        have h2' : cinv • (Acris.galAct g x - χr • x) = (p : Acris (p := p)) * (cinv • w2) := by
          rw [hw2, Algebra.smul_def, Algebra.smul_def]; ring
        have h1' : χr • (cinv • x - x₀ * Acris.tPrim (p := p) ^ r) = (p : Acris (p := p)) * (χr • w1) := by
          rw [hw1, Algebra.smul_def, Algebra.smul_def]; ring
        rw [smul_sub, smul_comm cinv χr x] at h2'
        rw [smul_sub] at h1'
        rw [sub_mul, smul_sub]
        linear_combination h2' - hact1 + h1'
      have hcancel := congrArg (χinv • ·) hkey
      rw [smul_smul, hχinv, one_smul] at hcancel
      rw [hcancel, mul_smul_comm]
    have hp_dvd_lam : (p : ℤ_[p]) ∣ lam_g := by
      have hmk0 : lam_g • AcrisMod.mk (p := p) 1 (Acris.tPrim (p := p) ^ s) = 0 := by
        rw [← map_smul (AcrisMod.mk (p := p) 1)]
        change Ideal.Quotient.mk (Ideal.span {((p : Acris (p := p)) ^ 1)}) _ = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, pow_one]
        exact hmul_dvd
      simpa [pow_one] using (AcrisMod.smul_tPrim_pow_eq_zero_iff 1 hs lam_g).mp hmk0
    rcases hp_dvd_lam with ⟨q_lam, hq_lam⟩
    refine ⟨q_lam • Acris.tPrim (p := p) ^ k, ?_⟩
    rw [hlam_g, hq_lam, mul_smul, Algebra.smul_def, Algebra.smul_def]; simp
  -- Step 5: Split `p = 3` vs `5 ≤ p` (since `1 ≤ k < p - 1` implies `p ≥ 3` and `p` is prime).
  have hp3_le : 3 ≤ p := by omega
  by_cases hp3 : p = 3
  · exact Acris.not_exists_divFrob_sub_self_eq_one_of_eq_three hp3 hk1 hk hx₀_pd
      (by rw [hx₀_frob, sub_self]; exact dvd_zero _) hx₀_gal
  · have hp5 : 5 ≤ p := by
      by_contra hlt5
      have hp4 : p = 4 := by omega
      have : ¬ Nat.Prime 4 := by decide
      exact this (hp4 ▸ hp.out)
    exact Acris.not_exists_divFrob_sub_self_eq_one_of_five_le hp5 hk1 hk hx₀_pd
      (by rw [hx₀_frob, sub_self]; exact dvd_zero _) hx₀_gal

/-- **Unified `r ≤ s < p - 1` `A_cris` key lemma (all primes `p`):**
If `0 ≤ r ≤ s < p - 1`, `x ∈ Acris.pdFil s`, `φ_s(x) - x ≡ c • tPrim ^ r (mod p)`,
and `g • x ≡ χ(g)^r • x (mod p)` for all `g : Gp p`, then `p ∣ c` in `ℤ_[p]`. -/
theorem Acris.p_dvd_of_divFrob_sub_self_mod_p_le
    {r s : ℕ} (hrs : r ≤ s) (hs : s < p - 1)
    {x : Acris (p := p)} (hx : x ∈ Acris.pdFil (p := p) s) {c : ℤ_[p]}
    (hfrob : (p : Acris (p := p)) ∣
      Acris.divFrob s (Nat.le_of_lt hs) ⟨x, hx⟩ - x - c • Acris.tPrim (p := p) ^ r)
    (hgal : ∀ g : Gp p, (p : Acris (p := p)) ∣
      Acris.galAct g x - ((cyclotomicGp g : ℤ_[p]) ^ r) • x) :
    (p : ℤ_[p]) ∣ c := by
  rcases eq_or_lt_of_le hrs with rfl | hlt
  · exact Acris.p_dvd_of_divFrob_sub_self_mod_p_eq hs hx hfrob hgal
  · exact Acris.p_dvd_of_divFrob_sub_self_mod_p_lt hlt hs hx hfrob hgal

end AcrisLtCase

/-! ### Section 3d: `Ext^1` Injectivity on `p`-Torsion Rank-1 FL Modules (`0 ≤ r, s < p - 1`) -/

section RankOneExt1Injective

variable {p : ℕ} [hp : ThePrime p]

private def flIsoRefl (M : FLModule.{0, 0} ℤ_[p] (RingHom.id ℤ_[p]) p) : FLModule.Iso M M :=
  ⟨FLModule.Hom.id M, FLModule.Hom.id M, FLModule.Hom.ext (fun _ => rfl), FLModule.Hom.ext (fun _ => rfl)⟩

private lemma zpMod_one_nsmul_p (a : ZpMod p 1) : p • a = 0 := by
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {(p : ℤ_[p]) ^ 1}) a
  rw [← Nat.cast_smul_eq_nsmul ℤ_[p]]
  change Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ 1}) (p : ℤ_[p]) *
    Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ 1}) c = 0
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, pow_one]
  exact ⟨c, rfl⟩

private lemma zpMod_one_mk_eq_smul_one (c : ℤ_[p]) :
    Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ 1}) c = c • (1 : ZpMod p 1) := by
  change Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ 1}) c =
    Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ 1}) c * 1
  rw [mul_one]

set_option maxHeartbeats 1200000 in
/-- **Base `Ext^1` injectivity on `p`-torsion rank-1 FL modules (`m₁ = m₂ = 1`, all `0 ≤ r, s < p - 1`):**
At any torsion level `n ≥ 1`, every `p^n`-torsion strict short exact sequence
`0 → k(r) → E → k(s) → 0` whose Galois realization splits must split in `FLModule`. -/
theorem TcrisHom.ext1Injective_rankOneMod_one {n r s : ℕ} (hn : 1 ≤ n)
    (hr : r < p - 1) (hs : s < p - 1) :
    TcrisHom.Ext1Injective (p := p) n
      (FLModule.rankOneMod (p := p) 1 s hs)
      (FLModule.rankOneMod (p := p) 1 r hr) := by
  classical
  intro E hE S ⟨τ, hτ_gal, hτ_sec⟩
  let P := AcrisModPeriodTarget (p := p) n
  let R := FLModule.rankOneMod (p := p) 1 r hr
  let Q := FLModule.rankOneMod (p := p) 1 s hs
  have hQ_dev : FLModule.HasTorsionRankOneDevissage (p := p) n Q :=
    FLModule.HasTorsionRankOneDevissage.rankOneMod 1 s hn hs Q (flIsoRefl Q)
  obtain ⟨_, hSE_exact, hSE_surj⟩ :=
    TcrisHom.shortExact_acrisMod_of_torsionDevissage n hE S hQ_dev
  -- Helper: any `h : TcrisHom E P` killed by both `T(S.ι)` and `τ` is `0`.
  have hkill : ∀ h : TcrisHom E P, TcrisHom.map P S.ι h = 0 → τ h = 0 → h = 0 := by
    intro h hι hτ
    have hmem : h ∈ Set.range (TcrisHom.map P S.π) := by
      rw [hSE_exact]; exact hι
    rcases hmem with ⟨f, rfl⟩
    have hf0 : f = 0 := by rw [← hτ_sec f, hτ]
    rw [hf0, map_zero]
  -- Step 1: Lift `rankOneModGen n 1 r` to `g ∈ T(E)` with `T(S.ι) g = genR` and `τ g = 0`.
  let genR : TcrisHom R P := TcrisHom.rankOneModGen (p := p) n 1 r hn hr
  obtain ⟨g₀, hg₀⟩ := hSE_surj genR
  let g : TcrisHom E P := g₀ - TcrisHom.map P S.π (τ g₀)
  have hg_ι : TcrisHom.map P S.ι g = genR := by
    change TcrisHom.map P S.ι (g₀ - TcrisHom.map P S.π (τ g₀)) = genR
    rw [map_sub, hg₀]
    have hπ0 : TcrisHom.map P S.ι (TcrisHom.map P S.π (τ g₀)) = 0 := by
      have hmem : TcrisHom.map P S.π (τ g₀) ∈ Set.range (TcrisHom.map P S.π) := ⟨τ g₀, rfl⟩
      rw [hSE_exact] at hmem
      exact hmem
    rw [hπ0, sub_zero]
  have hg_τ : τ g = 0 := by
    change τ (g₀ - TcrisHom.map P S.π (τ g₀)) = 0
    rw [map_sub, hτ_sec, sub_self]
  -- Helper: `(k • h).toLinearMap x = k • h.toLinearMap x`.
  have hnsmul_apply : ∀ {M : FLModule.{0, 0} ℤ_[p] (RingHom.id ℤ_[p]) p}
      (k : ℕ) (h : TcrisHom M P) (x : M.Carrier), (k • h).toLinearMap x = k • h.toLinearMap x := by
    intro M k h x
    induction k with
    | zero => rw [zero_smul, zero_smul]; rfl
    | succ k ih =>
      rw [succ_nsmul, succ_nsmul]
      exact congrArg (· + h.toLinearMap x) ih
  -- Step 2: Deduce `p • g = 0` and `∀ γ, galAction E P γ g = χ(γ)^r • g`.
  have hp_g : p • g = 0 := by
    apply hkill
    · rw [map_nsmul, hg_ι]
      ext a
      rw [hnsmul_apply p genR a, ← map_nsmul, zpMod_one_nsmul_p a, map_zero]; rfl
    · rw [map_nsmul, hg_τ, smul_zero]
  have hgal_g : ∀ γ : Gp p, TcrisHom.galAction E P γ g = ((cyclotomicGp γ : ℤ_[p]) ^ r) • g := by
    intro γ
    apply sub_eq_zero.mp
    apply hkill
    · rw [map_sub, TcrisHom.map_galAction, hg_ι]
      change TcrisHom.galAction R P γ genR - TcrisHom.mapLinearZp P S.ι (((cyclotomicGp γ : ℤ_[p]) ^ r) • g) = 0
      rw [map_smul]
      change TcrisHom.galAction R P γ genR - ((cyclotomicGp γ : ℤ_[p]) ^ r) • TcrisHom.map P S.ι g = 0
      rw [hg_ι, TcrisHom.galAction_rankOneModGen n 1 r hn hr γ, sub_self]
    · rw [map_sub, hτ_gal γ g, map_smul, hg_τ, smul_zero, sub_zero]
      ext x; change P.galAct γ 0 = 0; exact map_zero _
  -- Step 3: Pick a filtered lift `e₀ ∈ E.fil s` of `1 ∈ Fil^s Q` and deduce `∀ e : E.Carrier, p • e = 0`.
  have h1_mem : (1 : ZpMod p 1) ∈ Submodule.map S.π.toLinearMap (E.fil s) := by
    rw [S.strict_π s]; simp [FLModule.rankOneMod]
  rcases h1_mem with ⟨e₀, he₀_fil, he₀_π⟩
  -- Helper: `genR.toLinearMap a = 0 → a = 0` for `a : ZpMod p 1`.
  have hgenR_inj : ∀ a : ZpMod p 1, genR.toLinearMap a = 0 → a = 0 := by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {(p : ℤ_[p]) ^ 1}) a
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, pow_one]
    have hval : genR.toLinearMap (Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ 1}) c) =
        (c * (p : ℤ_[p]) ^ (n - 1)) • AcrisMod.mk (p := p) n (Acris.tPrim (p := p) ^ r) := by
      rw [zpMod_one_mk_eq_smul_one c, map_smul, TcrisHom.rankOneModGen_apply_one]
      change c • ((p : ℤ_[p]) ^ (n - 1) • AcrisMod.mk (p := p) n (Acris.tPrim (p := p) ^ r)) = _
      rw [smul_smul]
    rw [hval] at ha
    have hdvd_n : (p : ℤ_[p]) ^ n ∣ c * (p : ℤ_[p]) ^ (n - 1) :=
      (AcrisMod.smul_tPrim_pow_eq_zero_iff n hr (c * (p : ℤ_[p]) ^ (n - 1))).mp ha
    rcases hdvd_n with ⟨d, hd⟩
    refine ⟨d, ?_⟩
    have hpn : (p : ℤ_[p]) ^ n = (p : ℤ_[p]) * (p : ℤ_[p]) ^ (n - 1) := by
      rw [← _root_.pow_succ', Nat.sub_add_cancel hn]
    rw [hpn] at hd
    have hp_ne : (p : ℤ_[p]) ^ (n - 1) ≠ 0 :=
      pow_ne_zero (n - 1) (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    exact mul_right_cancel₀ hp_ne (by linear_combination hd)
  have hpe₀ : p • e₀ = 0 := by
    have hker : p • e₀ ∈ LinearMap.ker S.π.toLinearMap := by
      rw [LinearMap.mem_ker, map_nsmul, he₀_π]
      exact zpMod_one_nsmul_p (1 : ZpMod p 1)
    rw [← S.exact] at hker
    rcases hker with ⟨ap, hap⟩
    have hgap : genR.toLinearMap ap = 0 := by
      have h1 := congrArg (fun h : TcrisHom R P => h.toLinearMap ap) hg_ι
      change g.toLinearMap (S.ι.toLinearMap ap) = genR.toLinearMap ap at h1
      rw [← h1, hap, map_nsmul, ← hnsmul_apply p g e₀]
      exact congrArg (fun h : TcrisHom E P => h.toLinearMap e₀) hp_g
    rw [← hap, hgenR_inj ap hgap, map_zero]
  have hE_p : ∀ e : E.Carrier, p • e = 0 := by
    intro e
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {(p : ℤ_[p]) ^ 1}) (S.π.toLinearMap e)
    have hker : e - b • e₀ ∈ LinearMap.ker S.π.toLinearMap := by
      rw [LinearMap.mem_ker, map_sub, map_smul, he₀_π, ← hb, zpMod_one_mk_eq_smul_one b, sub_self]
    rw [← S.exact] at hker
    rcases hker with ⟨a, ha⟩
    have he_eq : e = S.ι.toLinearMap a + b • e₀ := eq_add_of_sub_eq ha.symm
    rw [he_eq, smul_add, ← map_nsmul, smul_comm p b e₀, hpe₀, smul_zero, add_zero,
      zpMod_one_nsmul_p a, map_zero]
  -- Step 4: Split into `s < r` (by `FLModule.strictShortExact_splits_of_lt`) vs `r ≤ s` (use `Acris.p_dvd_of_divFrob_sub_self_mod_p_le`).
  by_cases hsr : s < r
  · exact FLModule.strictShortExact_splits_of_lt hsr hr hE_p S
  · have hrs : r ≤ s := by omega
    -- Extract `a₀ : ZpMod p 1` with `S.ι a₀ = E.divFrob s ⟨e₀, he₀_fil⟩ - e₀`.
    have hdiff_ker : E.divFrob s ⟨e₀, he₀_fil⟩ - e₀ ∈ LinearMap.ker S.π.toLinearMap := by
      rw [LinearMap.mem_ker, map_sub, S.π.comm_divFrob s ⟨e₀, he₀_fil⟩]
      have hsub : (⟨S.π.toLinearMap e₀, S.π.map_fil s ⟨e₀, he₀_fil, rfl⟩⟩ : Q.fil s) =
          ⟨(1 : ZpMod p 1), by simp [Q, FLModule.rankOneMod]⟩ := Subtype.ext he₀_π
      rw [hsub]
      simp [Q, FLModule.rankOneMod, he₀_π]
    rw [← S.exact] at hdiff_ker
    rcases hdiff_ker with ⟨a₀, ha₀⟩
    obtain ⟨c, hc_eq⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {(p : ℤ_[p]) ^ 1}) a₀
    -- Show `(p : ℤ_[p]) ∣ c` via `Acris.p_dvd_of_divFrob_sub_self_mod_p_le`.
    have hp_dvd_c : (p : ℤ_[p]) ∣ c := by
      let y₀ : AcrisMod (p := p) n := g.toLinearMap e₀
      have hy₀_fil : y₀ ∈ AcrisMod.fil (p := p) n s :=
        g.map_fil s (Nat.le_of_lt hs) ⟨e₀, he₀_fil, rfl⟩
      obtain ⟨x_lift, hx_lift_pd, hx_lift_mk⟩ := (AcrisMod.mem_fil_iff n s y₀).mp hy₀_fil
      -- Since `p • g e₀ = 0` in `AcrisMod n`, `(p : Acris)^n ∣ p * x_lift`, so `x_lift = p^(n-1) * x` with `x ∈ pdFil s`.
      have hpx_lift0 : AcrisMod.mk (p := p) n ((p : Acris (p := p)) * x_lift) = 0 := by
        have h1 : p • y₀ = 0 := by
          change p • g.toLinearMap e₀ = 0
          rw [← hnsmul_apply p g e₀]
          exact congrArg (fun h : TcrisHom E P => h.toLinearMap e₀) hp_g
        have h1' : p • AcrisMod.mk (p := p) n x_lift = 0 := by rw [hx_lift_mk]; exact h1
        rw [← Nat.cast_smul_eq_nsmul ℤ_[p]] at h1'
        have h2 : AcrisMod.mk (p := p) n ((p : Acris (p := p)) * x_lift) =
            (p : ℤ_[p]) • AcrisMod.mk (p := p) n x_lift := by
          rw [← map_smul, Algebra.smul_def, map_natCast]
        exact h2.trans h1'
      have hpn_dvd : (p : Acris (p := p)) ^ n ∣ (p : Acris (p := p)) * x_lift := by
        change Ideal.Quotient.mk (Ideal.span {((p : Acris (p := p)) ^ n)}) _ = 0 at hpx_lift0
        exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hpx_lift0)
      rcases hpn_dvd with ⟨x, hx_eq⟩
      have hx_lift_eq : x_lift = (p : Acris (p := p)) ^ (n - 1) * x := by
        apply Acris.p_regular (p := p)
        change (p : Acris (p := p)) * x_lift = (p : Acris (p := p)) * ((p : Acris (p := p)) ^ (n - 1) * x)
        rw [hx_eq, ← mul_assoc, ← _root_.pow_succ', Nat.sub_add_cancel hn]
      have hx_pd : x ∈ Acris.pdFil (p := p) s :=
        Acris.pdFil_p_pow_saturated (by omega) (n - 1) (hx_lift_eq ▸ hx_lift_pd)
      -- Frobenius congruence: `(p : Acris) ∣ divFrob s x - x - c • tPrim^r`.
      have hfrob_x : (p : Acris (p := p)) ∣
          Acris.divFrob s (Nat.le_of_lt hs) ⟨x, hx_pd⟩ - x - c • Acris.tPrim (p := p) ^ r := by
        have hdiv_g : AcrisMod.divFrob (p := p) n s (Nat.le_of_lt hs) ⟨y₀, hy₀_fil⟩ - y₀ =
            (c * (p : ℤ_[p]) ^ (n - 1)) • AcrisMod.mk (p := p) n (Acris.tPrim (p := p) ^ r) := by
          have h1 := g.comm_divFrob s (Nat.le_of_lt hs) ⟨e₀, he₀_fil⟩
          have h2 : (g.toLinearMap (E.divFrob s ⟨e₀, he₀_fil⟩ - e₀) : AcrisMod (p := p) n) =
              AcrisMod.divFrob (p := p) n s (Nat.le_of_lt hs) ⟨y₀, hy₀_fil⟩ - y₀ := by
            rw [map_sub, h1]; rfl
          rw [← h2, ← ha₀]
          have h3 : g.toLinearMap (S.ι.toLinearMap a₀) = genR.toLinearMap a₀ :=
            congrArg (fun h : TcrisHom R P => h.toLinearMap a₀) hg_ι
          rw [h3, ← hc_eq, zpMod_one_mk_eq_smul_one c, map_smul, TcrisHom.rankOneModGen_apply_one]
          change c • ((p : ℤ_[p]) ^ (n - 1) • AcrisMod.mk (p := p) n (Acris.tPrim (p := p) ^ r)) = _
          rw [smul_smul]
        have hmk_div : AcrisMod.divFrob (p := p) n s (Nat.le_of_lt hs) ⟨y₀, hy₀_fil⟩ =
            AcrisMod.mk (p := p) n ((p : Acris (p := p)) ^ (n - 1) *
              Acris.divFrob s (Nat.le_of_lt hs) ⟨x, hx_pd⟩) := by
          have hsub : (⟨y₀, hy₀_fil⟩ : (AcrisMod.fil (p := p) n s).restrictScalars ℤ_[p]) =
              ⟨AcrisMod.mk n x_lift, Ideal.mem_map_of_mem (AcrisMod.mk (p := p) n).toRingHom hx_lift_pd⟩ :=
            Subtype.ext hx_lift_mk.symm
          rw [hsub, AcrisMod.divFrob_mk n s (Nat.le_of_lt hs) ⟨x_lift, hx_lift_pd⟩]
          congr 1
          have hsubx : (⟨x_lift, hx_lift_pd⟩ : Acris.pdFil (p := p) s) =
              ((p : ℤ_[p]) ^ (n - 1)) • ⟨x, hx_pd⟩ := Subtype.ext (by
            change x_lift = ((p : ℤ_[p]) ^ (n - 1)) • x
            rw [hx_lift_eq, Algebra.smul_def, map_pow, map_natCast])
          rw [hsubx, map_smul, Algebra.smul_def, map_pow, map_natCast]
        have hmk0 : AcrisMod.mk (p := p) n ((p : Acris (p := p)) ^ (n - 1) *
            (Acris.divFrob s (Nat.le_of_lt hs) ⟨x, hx_pd⟩ - x - c • Acris.tPrim (p := p) ^ r)) = 0 := by
          have h1 : (p : Acris (p := p)) ^ (n - 1) *
              (Acris.divFrob s (Nat.le_of_lt hs) ⟨x, hx_pd⟩ - x - c • Acris.tPrim (p := p) ^ r) =
              (p : Acris (p := p)) ^ (n - 1) * Acris.divFrob s (Nat.le_of_lt hs) ⟨x, hx_pd⟩ -
                x_lift - (c * (p : ℤ_[p]) ^ (n - 1)) • Acris.tPrim (p := p) ^ r := by
            rw [mul_sub, mul_sub, ← hx_lift_eq, mul_comm c ((p : ℤ_[p]) ^ (n - 1)), mul_smul]
            congr 1
            rw [Algebra.smul_def ((p : ℤ_[p]) ^ (n - 1)), map_pow, map_natCast]
          rw [h1]
          have hsub1 := RingHom.map_sub (AcrisMod.mk (p := p) n).toRingHom
            ((p : Acris (p := p)) ^ (n - 1) * Acris.divFrob s (Nat.le_of_lt hs) ⟨x, hx_pd⟩ - x_lift)
            ((c * (p : ℤ_[p]) ^ (n - 1)) • Acris.tPrim (p := p) ^ r)
          have hsub2 := RingHom.map_sub (AcrisMod.mk (p := p) n).toRingHom
            ((p : Acris (p := p)) ^ (n - 1) * Acris.divFrob s (Nat.le_of_lt hs) ⟨x, hx_pd⟩) x_lift
          change (AcrisMod.mk (p := p) n).toRingHom _ = 0
          rw [hsub1, hsub2]
          change AcrisMod.mk n _ - AcrisMod.mk n x_lift - AcrisMod.mk n _ = 0
          rw [← hmk_div, hx_lift_mk, map_smul, hdiv_g, sub_self]
        have hdvd_n : (p : Acris (p := p)) ^ n ∣ (p : Acris (p := p)) ^ (n - 1) *
            (Acris.divFrob s (Nat.le_of_lt hs) ⟨x, hx_pd⟩ - x - c • Acris.tPrim (p := p) ^ r) := by
          change Ideal.Quotient.mk (Ideal.span {((p : Acris (p := p)) ^ n)}) _ = 0 at hmk0
          exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hmk0)
        rcases hdvd_n with ⟨w, hw⟩
        refine ⟨w, ?_⟩
        apply Acris.p_pow_regular (p := p) (n - 1)
        change (p : Acris (p := p)) ^ (n - 1) * _ = (p : Acris (p := p)) ^ (n - 1) * ((p : Acris (p := p)) * w)
        rw [hw, ← mul_assoc, ← _root_.pow_succ, Nat.sub_add_cancel hn]
      -- Galois congruence: `∀ γ, (p : Acris) ∣ galAct γ x - χ(γ)^r • x`.
      have hgal_x : ∀ γ : Gp p, (p : Acris (p := p)) ∣
          Acris.galAct γ x - ((cyclotomicGp γ : ℤ_[p]) ^ r) • x := by
        intro γ
        have hgal_e₀ : P.galAct γ (g.toLinearMap e₀) = ((cyclotomicGp γ : ℤ_[p]) ^ r) • g.toLinearMap e₀ :=
          congrArg (fun h : TcrisHom E P => h.toLinearMap e₀) (hgal_g γ)
        have hmk0 : AcrisMod.mk (p := p) n ((p : Acris (p := p)) ^ (n - 1) *
            (Acris.galAct γ x - ((cyclotomicGp γ : ℤ_[p]) ^ r) • x)) = 0 := by
          have h1 : (p : Acris (p := p)) ^ (n - 1) * (Acris.galAct γ x - ((cyclotomicGp γ : ℤ_[p]) ^ r) • x) =
              Acris.galAct γ x_lift - ((cyclotomicGp γ : ℤ_[p]) ^ r) • x_lift := by
            rw [hx_lift_eq, map_mul (Acris.galAct (p := p) γ), map_pow, map_natCast, mul_sub, mul_smul_comm]
          rw [h1]
          have hsub := RingHom.map_sub (AcrisMod.mk (p := p) n).toRingHom
            (Acris.galAct γ x_lift) (((cyclotomicGp γ : ℤ_[p]) ^ r) • x_lift)
          change (AcrisMod.mk (p := p) n).toRingHom _ = 0
          rw [hsub]
          change AcrisMod.mk n (Acris.galAct γ x_lift) - AcrisMod.mk n (((cyclotomicGp γ : ℤ_[p]) ^ r) • x_lift) = 0
          rw [← AcrisMod.galAct_mk n γ x_lift, map_smul, hx_lift_mk]
          change P.galAct γ (g.toLinearMap e₀) - ((cyclotomicGp γ : ℤ_[p]) ^ r) • g.toLinearMap e₀ = 0
          rw [hgal_e₀, sub_self]
        have hdvd_n : (p : Acris (p := p)) ^ n ∣ (p : Acris (p := p)) ^ (n - 1) *
            (Acris.galAct γ x - ((cyclotomicGp γ : ℤ_[p]) ^ r) • x) := by
          change Ideal.Quotient.mk (Ideal.span {((p : Acris (p := p)) ^ n)}) _ = 0 at hmk0
          exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hmk0)
        rcases hdvd_n with ⟨w, hw⟩
        refine ⟨w, ?_⟩
        apply Acris.p_pow_regular (p := p) (n - 1)
        change (p : Acris (p := p)) ^ (n - 1) * _ = (p : Acris (p := p)) ^ (n - 1) * ((p : Acris (p := p)) * w)
        rw [hw, ← mul_assoc, ← _root_.pow_succ, Nat.sub_add_cancel hn]
      exact Acris.p_dvd_of_divFrob_sub_self_mod_p_le hrs hs hx_pd hfrob_x hgal_x
    -- Therefore `a₀ = 0`, so `E.divFrob s ⟨e₀, he₀_fil⟩ = e₀`.
    have ha₀_zero : a₀ = 0 := by
      rw [← hc_eq, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, pow_one]
      exact hp_dvd_c
    have he₀_fix : E.divFrob s ⟨e₀, he₀_fil⟩ = e₀ := by
      rw [ha₀_zero, map_zero] at ha₀
      exact sub_eq_zero.mp ha₀.symm
    -- Construct the splitting morphism `σ : FLModule.Hom Q E` sending `1 ↦ e₀`.
    let σLin : ZpMod p 1 →ₗ[ℤ_[p]] E.Carrier :=
      Submodule.liftQ (Ideal.span {(p : ℤ_[p]) ^ 1})
        { toFun := fun a => a • e₀
          map_add' := fun a b => add_smul a b e₀
          map_smul' := fun d a => mul_smul d a e₀ }
        (by
          intro a ha
          rw [LinearMap.mem_ker]
          rcases Ideal.mem_span_singleton.mp ha with ⟨d, rfl⟩
          change ((p : ℤ_[p]) ^ 1 * d) • e₀ = 0
          rw [pow_one, mul_comm, mul_smul, Nat.cast_smul_eq_nsmul, hE_p e₀, smul_zero])
    have hσ_divFrob : ∀ (k j : ℕ) (hjk : j + k = s),
        E.divFrob j ⟨e₀, E.fil_antitone (by omega) he₀_fil⟩ = p ^ k • e₀ := by
      intro k
      induction k with
      | zero =>
        intro j hjk
        have hjs : j = s := by omega
        subst hjs
        simpa using he₀_fix
      | succ k ih =>
        intro j hjk
        rw [E.divFrob_succ j ⟨e₀, E.fil_antitone (by omega) he₀_fil⟩,
          ih (j + 1) (by omega), ← mul_nsmul', ← _root_.pow_succ']
    refine ⟨{
      toLinearMap := σLin
      map_fil := fun j => by
        rintro _ ⟨x, hx, rfl⟩
        by_cases hj : j ≤ s
        · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {(p : ℤ_[p]) ^ 1}) x
          change a • e₀ ∈ E.fil j
          exact Submodule.smul_mem _ a (E.fil_antitone hj he₀_fil)
        · simp only [FLModule.rankOneMod, hj, ↓reduceIte] at hx
          rw [(Submodule.mem_bot ℤ_[p]).mp hx, map_zero]; exact Submodule.zero_mem _
      comm_divFrob := fun j x => by
        by_cases hj : j ≤ s
        · obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {(p : ℤ_[p]) ^ 1}) x.1
          have hx_eq : x = ⟨Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ 1}) a, by
              simp [FLModule.rankOneMod, hj]⟩ := Subtype.ext ha.symm
          rw [hx_eq]
          simp only [FLModule.rankOneMod, hj, dite_true, LinearMap.coe_mk, AddHom.coe_mk]
          rw [map_nsmul]
          change p ^ (s - j) • (a • e₀) = E.divFrob j (a • ⟨e₀, E.fil_antitone hj he₀_fil⟩)
          rw [map_smul, hσ_divFrob (s - j) j (by omega), smul_comm]
        · have hx0 : x.1 = 0 := by
            have hx := x.2
            simp only [FLModule.rankOneMod, hj, ↓reduceIte] at hx
            exact (Submodule.mem_bot ℤ_[p]).mp hx
          have hx_sub : x = 0 := Subtype.ext hx0
          subst hx_sub
          simp only [FLModule.rankOneMod, hj, dite_false, map_zero]
          exact (map_zero (E.divFrob j)).symm.trans
            (congrArg (E.divFrob j) (Subtype.ext (map_zero σLin).symm))
    }, ?_⟩
    apply FLModule.Hom.ext
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {(p : ℤ_[p]) ^ 1}) x
    change S.π.toLinearMap (a • e₀) = Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ 1}) a
    rw [map_smul, he₀_π]
    exact (zpMod_one_mk_eq_smul_one a).symm

/-- Specialized `Ext^1` injectivity for `0 ≤ r ≤ s < p - 1` at level `n = 1`. -/
theorem TcrisHom.ext1Injective_rankOne_le {r s : ℕ} (_hrs : r ≤ s) (hs : s < p - 1) :
    TcrisHom.Ext1Injective (p := p) 1
      (FLModule.rankOneMod (p := p) 1 s hs)
      (FLModule.rankOneMod (p := p) 1 r (lt_of_le_of_lt _hrs hs)) :=
  TcrisHom.ext1Injective_rankOneMod_one le_rfl (lt_of_le_of_lt _hrs hs) hs

end RankOneExt1Injective

/-! ### Section 4: Fontaine–Laffaille Theorem 6.1 (Fullness & Faithfulness under Torsion Dévissage) -/

section GeneralFullFaithfulness

variable {p : ℕ} [hp : ThePrime p]

/-- `IsFullOn` for any pair of torsion rank-1 FL modules `rankOneMod m₁ s`, `rankOneMod m₂ r`. -/
private lemma TcrisHom.isFullOn_rankOneMod {n m₁ m₂ r s : ℕ}
    (hm₁ : m₁ ≤ n) (hm₂ : m₂ ≤ n) (hs : s < p - 1) (hr : r < p - 1) :
    TcrisHom.IsFullOn (p := p) n
      (FLModule.rankOneMod (p := p) m₁ s hs)
      (FLModule.rankOneMod (p := p) m₂ r hr) := by
  intro α hαG
  obtain ⟨u, hu, _⟩ := TcrisHom.full_faithful_rankOneMod (p := p) hm₁ hm₂ hs hr α hαG
  exact ⟨u, hu⟩

/-- `Ext1Injective` for `m₁ = 1` and any `m₂ ≤ n`. -/
private lemma TcrisHom.ext1Injective_rankOneMod_one_left {n m₂ r s : ℕ}
    (hn : 1 ≤ n) (hm₂ : m₂ ≤ n) (hs : s < p - 1) (hr : r < p - 1) :
    TcrisHom.Ext1Injective (p := p) n
      (FLModule.rankOneMod (p := p) 1 s hs)
      (FLModule.rankOneMod (p := p) m₂ r hr) := by
  induction m₂ with
  | zero =>
    apply TcrisHom.ext1Injective_of_subsingleton_right
    have hsub : Subsingleton (ZpMod p 0) := by
      refine ⟨fun x y => ?_⟩
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, pow_zero]
      exact one_dvd _
    exact hsub
  | succ k ih =>
    have hM_dev : FLModule.HasTorsionRankOneDevissage (p := p) n (FLModule.rankOneMod (p := p) 1 s hs) :=
      FLModule.HasTorsionRankOneDevissage.rankOneMod 1 s hn hs _ (flIsoRefl _)
    have hA₂_dev : FLModule.HasTorsionRankOneDevissage (p := p) n (FLModule.rankOneMod (p := p) 1 r hr) :=
      FLModule.HasTorsionRankOneDevissage.rankOneMod 1 r hn hr _ (flIsoRefl _)
    exact TcrisHom.ext1Injective_of_strictShortExact_right n
      (FLModule.rankOneMod_succ_strictShortExact k r hr) hM_dev hA₂_dev
      (TcrisHom.isFullOn_rankOneMod hn hn hs hr)
      (ih (by omega))
      (TcrisHom.ext1Injective_rankOneMod_one hn hr hs)

/-- `Ext1Injective` for any pair of torsion rank-1 FL modules `rankOneMod m₁ s`, `rankOneMod m₂ r`
with `m₁ ≤ n`, `m₂ ≤ n`, `0 ≤ r, s < p - 1`. -/
theorem TcrisHom.ext1Injective_rankOneMod {n m₁ m₂ r s : ℕ}
    (hm₁ : m₁ ≤ n) (hm₂ : m₂ ≤ n) (hs : s < p - 1) (hr : r < p - 1) :
    TcrisHom.Ext1Injective (p := p) n
      (FLModule.rankOneMod (p := p) m₁ s hs)
      (FLModule.rankOneMod (p := p) m₂ r hr) := by
  induction m₁ with
  | zero =>
    apply TcrisHom.ext1Injective_of_subsingleton_left
    have hsub : Subsingleton (ZpMod p 0) := by
      refine ⟨fun x y => ?_⟩
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, pow_zero]
      exact one_dvd _
    exact hsub
  | succ k ih =>
    have hn : 1 ≤ n := by omega
    have hM₁_dev : FLModule.HasTorsionRankOneDevissage (p := p) n (FLModule.rankOneMod (p := p) k s hs) :=
      FLModule.HasTorsionRankOneDevissage.rankOneMod k s (by omega) hs _ (flIsoRefl _)
    have hM₂_dev : FLModule.HasTorsionRankOneDevissage (p := p) n (FLModule.rankOneMod (p := p) 1 s hs) :=
      FLModule.HasTorsionRankOneDevissage.rankOneMod 1 s hn hs _ (flIsoRefl _)
    exact TcrisHom.ext1Injective_of_strictShortExact_left n
      (FLModule.rankOneMod_succ_strictShortExact k s hs) hM₁_dev hM₂_dev
      (TcrisHom.isFullOn_rankOneMod (by omega) hm₂ hs hr)
      (ih (by omega))
      (TcrisHom.ext1Injective_rankOneMod_one_left hn hm₂ hs hr)

/-- **Simultaneous Fullness and `Ext^1` Injectivity under Torsion Rank-1 Dévissage:**
For any `p^n`-torsion FL modules `M, N` admitting a torsion rank-1 dévissage (`HasTorsionRankOneDevissage n`),
`T_cris^*(-, A_cris / p^n)` is full on `(M, N)` and `Ext1Injective n M N` holds. -/
theorem TcrisHom.isFullOn_and_ext1Injective_of_torsionDevissage (n : ℕ)
    {M N : FLModule.{0, 0} ℤ_[p] (RingHom.id ℤ_[p]) p}
    (hM : FLModule.HasTorsionRankOneDevissage (p := p) n M)
    (hN : FLModule.HasTorsionRankOneDevissage (p := p) n N)
    (hM_tors : ∀ x : M.Carrier, p ^ n • x = 0)
    (hN_tors : ∀ y : N.Carrier, p ^ n • y = 0) :
    TcrisHom.IsFullOn (p := p) n M N ∧ TcrisHom.Ext1Injective (p := p) n M N := by
  induction hM generalizing N with
  | zero M hsub =>
    exact ⟨TcrisHom.isFullOn_of_subsingleton_left n hsub,
           TcrisHom.ext1Injective_of_subsingleton_left n hsub⟩
  | rankOneMod m₁ s hm₁ hs M eM =>
    have hM_dev : FLModule.HasTorsionRankOneDevissage (p := p) n M :=
      FLModule.HasTorsionRankOneDevissage.rankOneMod m₁ s hm₁ hs M eM
    induction hN with
    | zero N hsub =>
      exact ⟨TcrisHom.isFullOn_of_subsingleton_right n hsub,
             TcrisHom.ext1Injective_of_subsingleton_right n hsub⟩
    | rankOneMod m₂ r hm₂ hr N eN =>
      refine ⟨?_, ?_⟩
      · exact TcrisHom.isFullOn_of_iso n eM eN
          (TcrisHom.isFullOn_rankOneMod hm₁ hm₂ hs hr)
      · exact TcrisHom.ext1Injective_of_iso n eM eN
          (TcrisHom.ext1Injective_rankOneMod hm₁ hm₂ hs hr)
    | @ext N₁ N N₂ SN hN₁ hN₂ ih₁ ih₂ =>
      have hN₁_tors : ∀ y : N₁.Carrier, p ^ n • y = 0 := fun y => by
        apply SN.inj; rw [map_nsmul, map_zero, hN_tors]
      have hN₂_tors : ∀ y : N₂.Carrier, p ^ n • y = 0 := fun y => by
        obtain ⟨x, rfl⟩ := SN.surj y; rw [← map_nsmul, hN_tors x, map_zero]
      have h1 := ih₁ hN₁_tors
      have h2 := ih₂ hN₂_tors
      refine ⟨?_, ?_⟩
      · exact TcrisHom.full_of_strictShortExact_right n hM_tors hN_tors SN hN₂ h1.1 h2.1 h1.2
      · exact TcrisHom.ext1Injective_of_strictShortExact_right n SN hM_dev hN₂ h2.1 h1.2 h2.2
  | @ext M₁ M M₂ SM hM₁ hM₂ ih₁ ih₂ =>
    have hM₁_tors : ∀ x : M₁.Carrier, p ^ n • x = 0 := fun x => by
      apply SM.inj; rw [map_nsmul, map_zero, hM_tors]
    have hM₂_tors : ∀ x : M₂.Carrier, p ^ n • x = 0 := fun x => by
      obtain ⟨e, rfl⟩ := SM.surj x; rw [← map_nsmul, hM_tors e, map_zero]
    have h1 := ih₁ hN hM₁_tors hN_tors
    have h2 := ih₂ hN hM₂_tors hN_tors
    refine ⟨?_, ?_⟩
    · exact TcrisHom.full_of_strictShortExact_left n hM_tors hN_tors SM hM₂ h1.1 h2.1 h2.2
    · exact TcrisHom.ext1Injective_of_strictShortExact_left n SM hM₁ hM₂ h1.1 h1.2 h2.2

/-- **Faithfulness of `T_cris^*(-, A_cris / p^n)` under Torsion Rank-1 Dévissage:**
For any `p^n`-torsion FL modules `M, N` admitting a torsion rank-1 dévissage,
`u ↦ TcrisHom.map (AcrisModPeriodTarget n) u` is injective. -/
theorem TcrisHom.map_injective_of_torsionDevissage (n : ℕ)
    {M N : FLModule.{0, 0} ℤ_[p] (RingHom.id ℤ_[p]) p}
    (hM : FLModule.HasTorsionRankOneDevissage (p := p) n M)
    (hN : FLModule.HasTorsionRankOneDevissage (p := p) n N)
    (hM_tors : ∀ x : M.Carrier, p ^ n • x = 0)
    (hN_tors : ∀ y : N.Carrier, p ^ n • y = 0) :
    Function.Injective (fun u : FLModule.Hom M N =>
      TcrisHom.mapLinearZp (AcrisModPeriodTarget (p := p) n) u) := by
  let P := AcrisModPeriodTarget (p := p) n
  -- Suffices to show `T(u) = 0 → u = 0` for all `u : Hom M N`.
  suffices hzero : ∀ (M : FLModule.{0, 0} ℤ_[p] (RingHom.id ℤ_[p]) p),
      FLModule.HasTorsionRankOneDevissage (p := p) n M →
      ∀ (N : FLModule.{0, 0} ℤ_[p] (RingHom.id ℤ_[p]) p),
      FLModule.HasTorsionRankOneDevissage (p := p) n N →
      (∀ x : M.Carrier, p ^ n • x = 0) →
      (∀ y : N.Carrier, p ^ n • y = 0) →
      ∀ u : FLModule.Hom M N, TcrisHom.mapLinearZp P u = 0 → u = FLModule.Hom.zero M N by
    intro u₁ u₂ hu
    have hsub : TcrisHom.mapLinearZp P (FLModule.Hom.sub u₁ u₂) = 0 := by
      ext f x
      have h1 := congrArg (fun F : TcrisHom N P →ₗ[ℤ_[p]] TcrisHom M P => (F f).toLinearMap x) hu
      change f.toLinearMap (u₁.toLinearMap x - u₂.toLinearMap x) = 0
      rw [map_sub]
      exact sub_eq_zero.mpr h1
    have h0 := hzero M hM N hN hM_tors hN_tors (FLModule.Hom.sub u₁ u₂) hsub
    apply FLModule.Hom.ext
    intro x
    exact sub_eq_zero.mp (congrArg (fun u : FLModule.Hom M N => u.toLinearMap x) h0)
  intro M hM
  induction hM with
  | zero M hsub =>
    intro N _ _ _ u _
    apply FLModule.Hom.ext; intro x
    rw [hsub.elim x 0, map_zero]; rfl
  | rankOneMod m₁ s hm₁ hs M eM =>
    intro N hN hM_tors hN_tors
    induction hN with
    | zero N hsub =>
      intro u _
      apply FLModule.Hom.ext; intro x
      exact hsub.elim _ _
    | rankOneMod m₂ r hm₂ hr N eN =>
      intro u hu
      let u' : FLModule.Hom (FLModule.rankOneMod (p := p) m₁ s hs) (FLModule.rankOneMod (p := p) m₂ r hr) :=
        FLModule.Hom.comp eN.hom (FLModule.Hom.comp u eM.inv)
      have hu' : TcrisHom.mapLinearZp P u' = 0 := by
        ext f x
        have h1 : TcrisHom.map P u' f = TcrisHom.map P eM.inv (TcrisHom.map P u (TcrisHom.map P eN.hom f)) := by
          change TcrisHom.map P (FLModule.Hom.comp eN.hom (FLModule.Hom.comp u eM.inv)) f = _
          rw [TcrisHom.map_comp, TcrisHom.map_comp]
        have h2 : TcrisHom.map P u (TcrisHom.map P eN.hom f) = 0 :=
          congrArg (fun F : TcrisHom N P →ₗ[ℤ_[p]] TcrisHom M P => F (TcrisHom.map P eN.hom f)) hu
        change (TcrisHom.map P u' f).toLinearMap x = 0
        rw [h1, h2, map_zero]; rfl
      have hgal0 : TcrisHom.IsGaloisEquiv P (0 : TcrisHom (FLModule.rankOneMod (p := p) m₂ r hr) P →ₗ[ℤ_[p]]
          TcrisHom (FLModule.rankOneMod (p := p) m₁ s hs) P) := fun γ _ => by
        ext x; change (0 : P.Carrier) = P.galAct γ 0; exact (map_zero _).symm
      obtain ⟨u₀, _, huniq⟩ := TcrisHom.full_faithful_rankOneMod (p := p) hm₁ hm₂ hs hr 0 hgal0
      have h0_map : TcrisHom.mapLinearZp P (FLModule.Hom.zero (FLModule.rankOneMod (p := p) m₁ s hs)
          (FLModule.rankOneMod (p := p) m₂ r hr)) = 0 := by
        ext f x; change f.toLinearMap 0 = 0; exact map_zero _
      have hu'_eq : u' = FLModule.Hom.zero _ _ :=
        (huniq u' hu').trans (huniq _ h0_map).symm
      apply FLModule.Hom.ext; intro x
      have hx := congrArg (fun w : FLModule.Hom _ _ => eN.inv.toLinearMap (w.toLinearMap (eM.hom.toLinearMap x))) hu'_eq
      change eN.inv.toLinearMap (eN.hom.toLinearMap (u.toLinearMap (eM.inv.toLinearMap (eM.hom.toLinearMap x)))) =
        eN.inv.toLinearMap 0 at hx
      have heM : eM.inv.toLinearMap (eM.hom.toLinearMap x) = x :=
        congrArg (fun w : FLModule.Hom M M => w.toLinearMap x) eM.inv_hom
      have heN : eN.inv.toLinearMap (eN.hom.toLinearMap (u.toLinearMap x)) = u.toLinearMap x :=
        congrArg (fun w : FLModule.Hom N N => w.toLinearMap (u.toLinearMap x)) eN.inv_hom
      rw [heM, heN, map_zero] at hx
      exact hx
    | @ext N₁ N N₂ SN hN₁ hN₂ ih₁ ih₂ =>
      intro u hu
      have hN₁_tors : ∀ y : N₁.Carrier, p ^ n • y = 0 := fun y => by
        apply SN.inj; rw [map_nsmul, map_zero, hN_tors]
      have hN₂_tors : ∀ y : N₂.Carrier, p ^ n • y = 0 := fun y => by
        obtain ⟨x, rfl⟩ := SN.surj y; rw [← map_nsmul, hN_tors x, map_zero]
      -- First show `SN.π ∘ u = 0`.
      have hπu_map : TcrisHom.mapLinearZp P (FLModule.Hom.comp SN.π u) = 0 := by
        ext f x
        have h1 : TcrisHom.map P (FLModule.Hom.comp SN.π u) f = TcrisHom.map P u (TcrisHom.map P SN.π f) :=
          TcrisHom.map_comp P SN.π u f
        have h2 : TcrisHom.map P u (TcrisHom.map P SN.π f) = 0 :=
          congrArg (fun F => F (TcrisHom.map P SN.π f)) hu
        change (TcrisHom.map P (FLModule.Hom.comp SN.π u) f).toLinearMap x = 0
        rw [h1, h2]; rfl
      have hπu0 : FLModule.Hom.comp SN.π u = FLModule.Hom.zero M N₂ := ih₂ hN₂_tors _ hπu_map
      -- Factor `u = SN.ι ∘ u₁` via `SN.exact` and `SN.strict_ι`.
      have hmem_range : ∀ x : M.Carrier, u.toLinearMap x ∈ LinearMap.range SN.ι.toLinearMap := fun x => by
        rw [SN.exact, LinearMap.mem_ker]
        exact congrArg (fun w : FLModule.Hom M N₂ => w.toLinearMap x) hπu0
      let u₁Lin : M.Carrier →ₗ[ℤ_[p]] N₁.Carrier :=
        { toFun := fun x => (hmem_range x).choose
          map_add' := fun x y => by
            apply SN.inj
            rw [map_add SN.ι.toLinearMap, (hmem_range (x + y)).choose_spec,
              (hmem_range x).choose_spec, (hmem_range y).choose_spec, map_add]
          map_smul' := fun c x => by
            apply SN.inj; simp only [RingHom.id_apply]
            rw [map_smul SN.ι.toLinearMap, (hmem_range (c • x)).choose_spec,
              (hmem_range x).choose_spec, map_smul] }
      let u₁ : FLModule.Hom M N₁ :=
        { toLinearMap := u₁Lin
          map_fil := fun i => by
            rintro _ ⟨x, hx, rfl⟩
            have h1 : SN.ι.toLinearMap (u₁Lin x) ∈ N.fil i ⊓ LinearMap.range SN.ι.toLinearMap :=
              ⟨by change SN.ι.toLinearMap (hmem_range x).choose ∈ N.fil i
                  rw [(hmem_range x).choose_spec]; exact u.map_fil i ⟨x, hx, rfl⟩,
               ⟨u₁Lin x, rfl⟩⟩
            rw [← SN.strict_ι i] at h1
            rcases h1 with ⟨y, hy, hy_eq⟩
            rwa [← SN.inj hy_eq]
          comm_divFrob := fun i x => by
            apply SN.inj
            have hu₁_fil : u₁Lin x.1 ∈ N₁.fil i := by
              have h1 : SN.ι.toLinearMap (u₁Lin x.1) ∈ N.fil i ⊓ LinearMap.range SN.ι.toLinearMap :=
                ⟨by change SN.ι.toLinearMap (hmem_range x.1).choose ∈ N.fil i
                    rw [(hmem_range x.1).choose_spec]; exact u.map_fil i ⟨x.1, x.2, rfl⟩,
                 ⟨u₁Lin x.1, rfl⟩⟩
              rw [← SN.strict_ι i] at h1
              rcases h1 with ⟨y, hy, hy_eq⟩
              rwa [← SN.inj hy_eq]
            rw [SN.ι.comm_divFrob i ⟨u₁Lin x.1, hu₁_fil⟩]
            change SN.ι.toLinearMap (hmem_range (M.divFrob i x)).choose = N.divFrob i ⟨SN.ι.toLinearMap (u₁Lin x.1), _⟩
            rw [(hmem_range (M.divFrob i x)).choose_spec]
            exact (u.comm_divFrob i x).trans
              (congrArg (N.divFrob i) (Subtype.ext (hmem_range x.1).choose_spec.symm)) }
      have hu_eq : FLModule.Hom.comp SN.ι u₁ = u := by
        apply FLModule.Hom.ext; intro x; exact (hmem_range x).choose_spec
      -- Since `T(SN.ι)` is surjective and `T(u₁) ∘ T(SN.ι) = T(u) = 0`, we get `T(u₁) = 0`.
      have hsurj := TcrisHom.map_surjective_acrisMod_of_torsionDevissage n hN₂ hN_tors SN
      have hu₁_map : TcrisHom.mapLinearZp P u₁ = 0 := by
        ext f x
        obtain ⟨g, hg⟩ := hsurj f
        have h1 : TcrisHom.map P u₁ f = TcrisHom.map P u g := by
          rw [← hg, ← TcrisHom.map_comp P SN.ι u₁ g, hu_eq]
        have h2 : TcrisHom.map P u g = 0 := congrArg (fun F => F g) hu
        change (TcrisHom.map P u₁ f).toLinearMap x = 0
        rw [h1, h2]; rfl
      have hu₁0 : u₁ = FLModule.Hom.zero M N₁ := ih₁ hN₁_tors u₁ hu₁_map
      rw [← hu_eq, hu₁0]
      apply FLModule.Hom.ext; intro x; change SN.ι.toLinearMap 0 = 0; exact map_zero _
  | @ext M₁ M M₂ SM hM₁ hM₂ ih₁ ih₂ =>
    intro N hN hM_tors hN_tors u hu
    have hM₁_tors : ∀ x : M₁.Carrier, p ^ n • x = 0 := fun x => by
      apply SM.inj; rw [map_nsmul, map_zero, hM_tors]
    have hM₂_tors : ∀ x : M₂.Carrier, p ^ n • x = 0 := fun x => by
      obtain ⟨e, rfl⟩ := SM.surj x; rw [← map_nsmul, hM_tors e, map_zero]
    -- First show `u ∘ SM.ι = 0`.
    have huι_map : TcrisHom.mapLinearZp P (FLModule.Hom.comp u SM.ι) = 0 := by
      ext f x
      have h1 : TcrisHom.map P (FLModule.Hom.comp u SM.ι) f = TcrisHom.map P SM.ι (TcrisHom.map P u f) :=
        TcrisHom.map_comp P u SM.ι f
      have h2 : TcrisHom.map P u f = 0 := congrArg (fun F => F f) hu
      change (TcrisHom.map P (FLModule.Hom.comp u SM.ι) f).toLinearMap x = 0
      rw [h1, h2, map_zero]; rfl
    have huι0 : FLModule.Hom.comp u SM.ι = FLModule.Hom.zero M₁ N := ih₁ N hN hM₁_tors hN_tors _ huι_map
    -- Factor `u = u₂ ∘ SM.π` via `SM.surj`, `SM.exact`, and `SM.strict_π`.
    have hu_ker : ∀ e₁ e₂ : M.Carrier, SM.π.toLinearMap e₁ = SM.π.toLinearMap e₂ → u.toLinearMap e₁ = u.toLinearMap e₂ := by
      intro e₁ e₂ h12
      have hmem : e₁ - e₂ ∈ LinearMap.ker SM.π.toLinearMap := by
        rw [LinearMap.mem_ker, map_sub, h12, sub_self]
      rw [← SM.exact] at hmem
      rcases hmem with ⟨a, ha⟩
      have h0 : u.toLinearMap (SM.ι.toLinearMap a) = 0 :=
        congrArg (fun w : FLModule.Hom M₁ N => w.toLinearMap a) huι0
      rw [ha, map_sub] at h0
      exact sub_eq_zero.mp h0
    let u₂Lin : M₂.Carrier →ₗ[ℤ_[p]] N.Carrier :=
      { toFun := fun b => u.toLinearMap (SM.surj b).choose
        map_add' := fun b₁ b₂ => by
          rw [← map_add]
          apply hu_ker
          rw [map_add, (SM.surj (b₁ + b₂)).choose_spec, (SM.surj b₁).choose_spec, (SM.surj b₂).choose_spec]
        map_smul' := fun c b => by
          simp only [RingHom.id_apply]
          rw [← map_smul]
          apply hu_ker
          rw [map_smul, (SM.surj (c • b)).choose_spec, (SM.surj b).choose_spec] }
    have hu₂_π : ∀ e, u₂Lin (SM.π.toLinearMap e) = u.toLinearMap e := fun e =>
      hu_ker _ _ (SM.surj (SM.π.toLinearMap e)).choose_spec
    let u₂ : FLModule.Hom M₂ N :=
      { toLinearMap := u₂Lin
        map_fil := fun i => by
          rintro _ ⟨b, hb, rfl⟩
          rw [← SM.strict_π i] at hb
          rcases hb with ⟨e, he_fil, rfl⟩
          rw [hu₂_π e]
          exact u.map_fil i ⟨e, he_fil, rfl⟩
        comm_divFrob := fun i b => by
          have hb : b.1 ∈ Submodule.map SM.π.toLinearMap (M.fil i) := by
            rw [SM.strict_π i]; exact b.2
          rcases hb with ⟨e, he_fil, he_eq⟩
          have hb_sub : b = ⟨SM.π.toLinearMap e, SM.π.map_fil i ⟨e, he_fil, rfl⟩⟩ := Subtype.ext he_eq.symm
          rw [hb_sub, ← SM.π.comm_divFrob i ⟨e, he_fil⟩, hu₂_π]
          exact (u.comm_divFrob i ⟨e, he_fil⟩).trans
            (congrArg (N.divFrob i) (Subtype.ext (hu₂_π e).symm)) }
    have hu_eq : FLModule.Hom.comp u₂ SM.π = u := by
      apply FLModule.Hom.ext; intro e; exact hu₂_π e
    -- Since `T(SM.π)` is injective and `T(SM.π) ∘ T(u₂) = T(u) = 0`, we get `T(u₂) = 0`.
    obtain ⟨hinj, _, _⟩ := TcrisHom.shortExact_acrisMod_of_torsionDevissage n hM_tors SM hM₂
    have hu₂_map : TcrisHom.mapLinearZp P u₂ = 0 := by
      ext f x
      have h1 : TcrisHom.map P SM.π (TcrisHom.map P u₂ f) = TcrisHom.map P SM.π 0 := by
        rw [← TcrisHom.map_comp P u₂ SM.π f, hu_eq, map_zero]
        exact congrArg (fun F => F f) hu
      have h2 : TcrisHom.map P u₂ f = 0 := hinj h1
      change (TcrisHom.map P u₂ f).toLinearMap x = 0
      rw [h2]; rfl
    have hu₂0 : u₂ = FLModule.Hom.zero M₂ N := ih₂ N hN hM₂_tors hN_tors u₂ hu₂_map
    rw [← hu_eq, hu₂0]
    apply FLModule.Hom.ext; intro e; rfl

/-- **Fontaine–Laffaille Theorem 6.1 (Full Faithfulness under Torsion Rank-1 Dévissage):**
For any `p^n`-torsion Fontaine–Laffaille modules `M, N` over `(ℤ_[p], id, p)` admitting a finite
torsion rank-1 dévissage (`FLModule.HasTorsionRankOneDevissage n`), every `Gp p`-equivariant
`ℤ_[p]`-linear map `α : T_cris^*(N, A_cris / p^n) → T_cris^*(M, A_cris / p^n)` is realized by
a unique Fontaine–Laffaille morphism `u : FLModule.Hom M N`. -/
theorem TcrisHom.full_faithful_of_torsionDevissage (n : ℕ)
    {M N : FLModule.{0, 0} ℤ_[p] (RingHom.id ℤ_[p]) p}
    (hM : FLModule.HasTorsionRankOneDevissage (p := p) n M)
    (hN : FLModule.HasTorsionRankOneDevissage (p := p) n N)
    (hM_tors : ∀ x : M.Carrier, p ^ n • x = 0)
    (hN_tors : ∀ y : N.Carrier, p ^ n • y = 0)
    (α : TcrisHom N (AcrisModPeriodTarget (p := p) n) →ₗ[ℤ_[p]]
      TcrisHom M (AcrisModPeriodTarget (p := p) n))
    (hG : TcrisHom.IsGaloisEquiv (AcrisModPeriodTarget (p := p) n) α) :
    ∃! u : FLModule.Hom M N,
      TcrisHom.mapLinearZp (AcrisModPeriodTarget (p := p) n) u = α := by
  obtain ⟨u, hu⟩ := (TcrisHom.isFullOn_and_ext1Injective_of_torsionDevissage n hM hN hM_tors hN_tors).1 α hG
  refine ⟨u, hu, fun u' hu' => ?_⟩
  exact TcrisHom.map_injective_of_torsionDevissage n hM hN hM_tors hN_tors (hu'.trans hu.symm)

end GeneralFullFaithfulness

end New.Congruences.FontaineLaffaille
