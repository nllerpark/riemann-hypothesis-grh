/-
Copyright (c) 2026 Park Junhu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Park Junhu
-/
import New.Congruences.FontaineLaffaille.ThreeStepExtension

/-!
# Pullback of Strict Short Exact Sequences in `FLModule`

Formalizes the pullback step in `manuscript/sections/galois_local_derivation.tex`
(`local:fl-zero`, lines 151–155) and combines it with `ThreeStepExtension.lean`:

1. `FLModule.pullback S ψ`: Given a strict short exact sequence `S : StrictShortExact A E B`
   and a morphism `ψ : Hom Y B` of Fontaine–Laffaille modules, constructs the fiber product
   `E ×_B Y` as a `FLModule R σ p` (carrier `{(e, y) | π e = ψ y}`, induced filtration,
   componentwise divided Frobenius, and `span_range_divFrob` proved via `S.strict_π` and `S.exact`).
2. `FLModule.pullback_strictShortExact S ψ`: Proves `0 → A → E ×_B Y → Y → 0` is a
   `FLModule.StrictShortExact` sequence (using `S.strict_ι` and `S.strict_π`).
3. `FLModule.pullbackFst S ψ`: The canonical projection `E ×_B Y → E` making the pullback
   square commute.
4. `FLModule.Iso` and `twoStepFL_iso_ofFilteredSection`: Exhibits the canonical `FLModule`
   isomorphism `twoStepFL (SplitExtensionData.ofFilteredSection seq s ...) ≃ E`.
5. `exists_threeStepFL_of_pullback`: Combines `pullback_strictShortExact` and `threeStepFL`
   to produce a three-step Fontaine–Laffaille module `W` fitting into strict short exact
   sequences `0 → E₁ ×_B Y → W → C → 0` and `0 → A → W → E₂ → 0` whenever `gr Y` and `gr C`
   are projective over `R`.
-/

noncomputable section

namespace New.Congruences.FontaineLaffaille

open Submodule

variable {R : Type*} [CommRing R] {σ : R →+* R} {p : ℕ}

section Pullback

/-- The underlying `R`-submodule of `E.Carrier × Y.Carrier` defining the pullback `E ×_B Y`:
`{(e, y) | S.π e = ψ y}`. -/
def FLModule.pullbackSub {A E B Y : FLModule R σ p}
    (S : FLModule.StrictShortExact A E B) (ψ : FLModule.Hom Y B) :
    Submodule R (E.Carrier × Y.Carrier) where
  carrier := {z : E.Carrier × Y.Carrier | S.π.toLinearMap z.1 = ψ.toLinearMap z.2}
  add_mem' {x y} hx hy := by
    change S.π.toLinearMap (x.1 + y.1) = ψ.toLinearMap (x.2 + y.2)
    rw [map_add, map_add, hx, hy]
  zero_mem' := by
    change S.π.toLinearMap 0 = ψ.toLinearMap 0
    rw [map_zero, map_zero]
  smul_mem' r x hx := by
    change S.π.toLinearMap (r • x.1) = ψ.toLinearMap (r • x.2)
    rw [map_smul, map_smul, hx]

/-- **Pullback of a Fontaine–Laffaille strict short exact sequence (`galois_local_derivation.tex:151-155`):**
Given `S : StrictShortExact A E B` and `ψ : Hom Y B`, constructs `E ×_B Y` as an `FLModule R σ p`. -/
def FLModule.pullback {A E B Y : FLModule R σ p}
    (S : FLModule.StrictShortExact A E B) (ψ : FLModule.Hom Y B) : FLModule R σ p where
  Carrier := FLModule.pullbackSub S ψ
  fil i := ((E.fil i).prod (Y.fil i)).submoduleOf (FLModule.pullbackSub S ψ)
  fil_zero := by
    ext z
    change z.1 ∈ (E.fil 0).prod (Y.fil 0) ↔ True
    rw [E.fil_zero, Y.fil_zero, Submodule.prod_top]
    simp
  fil_top := by
    ext z
    change z.1 ∈ (E.fil (p - 1)).prod (Y.fil (p - 1)) ↔ z = 0
    rw [E.fil_top, Y.fil_top, Submodule.prod_bot, Submodule.mem_bot]
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  fil_antitone _ _ h _ hz := ⟨E.fil_antitone h hz.1, Y.fil_antitone h hz.2⟩
  divFrob i :=
    { toFun := fun x =>
        ⟨(E.divFrob i ⟨x.1.1.1, x.2.1⟩, Y.divFrob i ⟨x.1.1.2, x.2.2⟩), by
          change S.π.toLinearMap (E.divFrob i ⟨x.1.1.1, x.2.1⟩) =
            ψ.toLinearMap (Y.divFrob i ⟨x.1.1.2, x.2.2⟩)
          rw [S.π.comm_divFrob, ψ.comm_divFrob]
          congr 1
          exact Subtype.ext x.1.2⟩
      map_add' := fun x y => by
        apply Subtype.ext
        apply Prod.ext
        · change E.divFrob i (⟨x.1.1.1, x.2.1⟩ + ⟨y.1.1.1, y.2.1⟩) = _
          exact map_add (E.divFrob i) _ _
        · change Y.divFrob i (⟨x.1.1.2, x.2.2⟩ + ⟨y.1.1.2, y.2.2⟩) = _
          exact map_add (Y.divFrob i) _ _
      map_smul' := fun r x => by
        apply Subtype.ext
        apply Prod.ext
        · change E.divFrob i (r • ⟨x.1.1.1, x.2.1⟩) = _
          exact map_smulₛₗ (E.divFrob i) _ _
        · change Y.divFrob i (r • ⟨x.1.1.2, x.2.2⟩) = _
          exact map_smulₛₗ (Y.divFrob i) _ _ }
  divFrob_succ i x := by
    apply Subtype.ext
    apply Prod.ext
    · exact E.divFrob_succ i ⟨x.1.1.1, x.2.1⟩
    · exact Y.divFrob_succ i ⟨x.1.1.2, x.2.2⟩
  span_range_divFrob := by
    let P := FLModule.pullbackSub S ψ
    let divF (i : ℕ) : ↥(((E.fil i).prod (Y.fil i)).submoduleOf P) → P := fun x =>
      ⟨(E.divFrob i ⟨x.1.1.1, x.2.1⟩, Y.divFrob i ⟨x.1.1.2, x.2.2⟩), by
        change S.π.toLinearMap (E.divFrob i ⟨x.1.1.1, x.2.1⟩) =
          ψ.toLinearMap (Y.divFrob i ⟨x.1.1.2, x.2.2⟩)
        rw [S.π.comm_divFrob, ψ.comm_divFrob]
        congr 1
        exact Subtype.ext x.1.2⟩
    let Sp : Submodule R P := Submodule.span R (⋃ i : Fin (p - 1), Set.range (divF i.1))
    change Sp = ⊤
    have hπ_ι : ∀ a : A.Carrier, S.π.toLinearMap (S.ι.toLinearMap a) = ψ.toLinearMap 0 := by
      intro a
      rw [map_zero]
      have hmem : S.ι.toLinearMap a ∈ LinearMap.ker S.π.toLinearMap := by
        rw [← S.exact]; exact ⟨a, rfl⟩
      exact LinearMap.mem_ker.mp hmem
    -- Step 1: Every `(S.ι a, 0)` lies in `Sp`.
    have hA : ∀ a : A.Carrier, (⟨(S.ι.toLinearMap a, 0), hπ_ι a⟩ : P) ∈ Sp := by
      have hmem : ∀ a ∈ Submodule.span R (⋃ i : Fin (p - 1), Set.range (A.divFrob i.1)),
          (⟨(S.ι.toLinearMap a, 0), hπ_ι a⟩ : P) ∈ Sp := by
        intro a ha
        refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
        · rintro _ ⟨_, ⟨i, rfl⟩, ⟨a', rfl⟩⟩
          refine Submodule.subset_span ?_
          refine Set.mem_iUnion.mpr ⟨i, ⟨⟨⟨(S.ι.toLinearMap a'.1, 0), hπ_ι a'.1⟩,
            S.ι.map_fil i.1 ⟨a'.1, a'.2, rfl⟩, Submodule.zero_mem _⟩, ?_⟩⟩
          apply Subtype.ext
          apply Prod.ext
          · exact (S.ι.comm_divFrob i.1 a').symm
          · exact map_zero (Y.divFrob i.1)
        · convert Submodule.zero_mem Sp
          apply Subtype.ext
          apply Prod.ext
          · exact map_zero S.ι.toLinearMap
          · rfl
        · intro x y _ _ hx hy
          convert Submodule.add_mem Sp hx hy
          apply Subtype.ext
          apply Prod.ext
          · exact map_add S.ι.toLinearMap x y
          · exact (add_zero (0 : Y.Carrier)).symm
        · intro r x _ hx
          convert Submodule.smul_mem Sp r hx
          apply Subtype.ext
          apply Prod.ext
          · exact map_smul S.ι.toLinearMap r x
          · exact (smul_zero r).symm
      intro a
      exact hmem a (by rw [A.span_range_divFrob]; trivial)
    -- Step 2: Every `y : Y.Carrier` lifts to some `(e₀, y) ∈ Sp` using `S.strict_π`.
    have hY : ∀ y : Y.Carrier, ∃ (e₀ : E.Carrier) (h₀ : S.π.toLinearMap e₀ = ψ.toLinearMap y),
        (⟨(e₀, y), h₀⟩ : P) ∈ Sp := by
      have hmem : ∀ y ∈ Submodule.span R (⋃ i : Fin (p - 1), Set.range (Y.divFrob i.1)),
          ∃ (e₀ : E.Carrier) (h₀ : S.π.toLinearMap e₀ = ψ.toLinearMap y),
            (⟨(e₀, y), h₀⟩ : P) ∈ Sp := by
        intro y hy
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
        · rintro _ ⟨_, ⟨i, rfl⟩, ⟨y', rfl⟩⟩
          have hψy : ψ.toLinearMap y'.1 ∈ B.fil i.1 := ψ.map_fil i.1 ⟨y'.1, y'.2, rfl⟩
          rw [← S.strict_π i.1] at hψy
          rcases hψy with ⟨e', he', he'eq⟩
          let z : ↥(((E.fil i.1).prod (Y.fil i.1)).submoduleOf P) :=
            ⟨⟨(e', y'.1), he'eq⟩, he', y'.2⟩
          refine ⟨E.divFrob i.1 ⟨e', he'⟩, (divF i.1 z).2, ?_⟩
          exact Submodule.subset_span (Set.mem_iUnion.mpr ⟨i, ⟨z, rfl⟩⟩)
        · exact ⟨0, by rw [map_zero, map_zero], Submodule.zero_mem Sp⟩
        · rintro y₁ y₂ _ _ ⟨e₁, h₁, hm₁⟩ ⟨e₂, h₂, hm₂⟩
          refine ⟨e₁ + e₂, by rw [map_add, map_add, h₁, h₂], ?_⟩
          exact Submodule.add_mem Sp hm₁ hm₂
        · rintro r y₁ _ ⟨e₁, h₁, hm₁⟩
          refine ⟨r • e₁, by rw [map_smul, map_smul, h₁], ?_⟩
          exact Submodule.smul_mem Sp r hm₁
      intro y
      exact hmem y (by rw [Y.span_range_divFrob]; trivial)
    -- Step 3: Combine Step 1 and Step 2 to cover all of `P`.
    rw [eq_top_iff]
    rintro ⟨⟨e, y⟩, hey⟩ _
    obtain ⟨e₀, h₀, hm₀⟩ := hY y
    have hker : e - e₀ ∈ LinearMap.ker S.π.toLinearMap := by
      rw [LinearMap.mem_ker, map_sub, hey, h₀, sub_self]
    rw [← S.exact] at hker
    rcases hker with ⟨a, ha⟩
    have hmA := hA a
    have hsum := Submodule.add_mem Sp hmA hm₀
    convert hsum using 1
    apply Subtype.ext
    apply Prod.ext
    · change e = S.ι.toLinearMap a + e₀
      rw [ha, sub_add_cancel]
    · change y = 0 + y
      rw [zero_add]

/-- The canonical projection `E ×_B Y → E` from the pullback. -/
def FLModule.pullbackFst {A E B Y : FLModule R σ p}
    (S : FLModule.StrictShortExact A E B) (ψ : FLModule.Hom Y B) :
    FLModule.Hom (FLModule.pullback S ψ) E where
  toLinearMap :=
    { toFun := fun z => z.1.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_fil i := by
    rintro _ ⟨z, hz, rfl⟩
    exact hz.1
  comm_divFrob _ _ := rfl

/-- **Pullback preserves strict short exactness (`galois_local_derivation.tex:151-155`):**
`0 → A → E ×_B Y → Y → 0` is a `FLModule.StrictShortExact` sequence. -/
def FLModule.pullback_strictShortExact {A E B Y : FLModule R σ p}
    (S : FLModule.StrictShortExact A E B) (ψ : FLModule.Hom Y B) :
    FLModule.StrictShortExact A (FLModule.pullback S ψ) Y where
  ι :=
    { toLinearMap :=
        { toFun := fun a =>
            ⟨(S.ι.toLinearMap a, 0), by
              change S.π.toLinearMap (S.ι.toLinearMap a) = ψ.toLinearMap 0
              rw [map_zero]
              have hmem : S.ι.toLinearMap a ∈ LinearMap.ker S.π.toLinearMap := by
                rw [← S.exact]; exact ⟨a, rfl⟩
              exact LinearMap.mem_ker.mp hmem⟩
          map_add' := fun x y => by
            apply Subtype.ext
            apply Prod.ext
            · exact map_add S.ι.toLinearMap x y
            · exact (add_zero (0 : Y.Carrier)).symm
          map_smul' := fun r x => by
            apply Subtype.ext
            apply Prod.ext
            · exact map_smul S.ι.toLinearMap r x
            · exact (smul_zero r).symm }
      map_fil := fun i => by
        rintro _ ⟨a, ha, rfl⟩
        exact ⟨S.ι.map_fil i ⟨a, ha, rfl⟩, Submodule.zero_mem _⟩
      comm_divFrob := fun i a => by
        apply Subtype.ext
        apply Prod.ext
        · exact S.ι.comm_divFrob i a
        · exact (map_zero (Y.divFrob i)).symm }
  π :=
    { toLinearMap :=
        { toFun := fun z => z.1.2
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      map_fil := fun i => by
        rintro _ ⟨z, hz, rfl⟩
        exact hz.2
      comm_divFrob := fun _ _ => rfl }
  inj := by
    intro a₁ a₂ h
    exact S.inj (congrArg (fun z : FLModule.pullbackSub S ψ => z.1.1) h)
  surj := fun y => by
    obtain ⟨e, he⟩ := S.surj (ψ.toLinearMap y)
    exact ⟨⟨(e, y), he⟩, rfl⟩
  exact := by
    ext ⟨⟨e, y⟩, hey⟩
    constructor
    · rintro ⟨a, ha⟩
      exact (congrArg (fun z : FLModule.pullbackSub S ψ => z.1.2) ha).symm
    · intro hy
      change y = 0 at hy
      have hker : e ∈ LinearMap.ker S.π.toLinearMap := by
        rw [LinearMap.mem_ker, hey, hy, map_zero]
      rw [← S.exact] at hker
      rcases hker with ⟨a, ha⟩
      refine ⟨a, ?_⟩
      apply Subtype.ext
      apply Prod.ext
      · exact ha
      · exact hy.symm
  strict_ι := fun i => by
    ext ⟨⟨e, y⟩, hey⟩
    constructor
    · rintro ⟨a, ha, h⟩
      have he : S.ι.toLinearMap a = e := congrArg (fun z : FLModule.pullbackSub S ψ => z.1.1) h
      have hy : (0 : Y.Carrier) = y := congrArg (fun z : FLModule.pullbackSub S ψ => z.1.2) h
      refine ⟨⟨?_, ?_⟩, ⟨a, h⟩⟩
      · change e ∈ E.fil i
        rw [← he]; exact S.ι.map_fil i ⟨a, ha, rfl⟩
      · change y ∈ Y.fil i
        rw [← hy]; exact Submodule.zero_mem _
    · rintro ⟨⟨he, _⟩, ⟨a, h⟩⟩
      have he' : S.ι.toLinearMap a = e := congrArg (fun z : FLModule.pullbackSub S ψ => z.1.1) h
      have hy' : (0 : Y.Carrier) = y := congrArg (fun z : FLModule.pullbackSub S ψ => z.1.2) h
      have hmem : e ∈ E.fil i ⊓ LinearMap.range S.ι.toLinearMap := ⟨he, ⟨a, he'⟩⟩
      rw [← S.strict_ι i] at hmem
      rcases hmem with ⟨a', ha', ha'e⟩
      refine ⟨a', ha', ?_⟩
      apply Subtype.ext
      apply Prod.ext
      · exact ha'e
      · exact hy'
  strict_π := fun i => by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz.2
    · intro hy
      have hψy : ψ.toLinearMap y ∈ B.fil i := ψ.map_fil i ⟨y, hy, rfl⟩
      rw [← S.strict_π i] at hψy
      rcases hψy with ⟨e, he, heq⟩
      exact ⟨⟨(e, y), heq⟩, ⟨he, hy⟩, rfl⟩

/-- Extensionality for morphisms of Fontaine–Laffaille modules. -/
lemma FLModule.Hom.ext {M N : FLModule R σ p} {f g : FLModule.Hom M N}
    (h : ∀ x, f.toLinearMap x = g.toLinearMap x) : f = g := by
  cases f with | mk f' _ =>
  cases g with | mk g' _ =>
  cases f'; cases g'
  congr
  exact LinearMap.ext h

/-- Commutativity of the pullback square: `S.π ∘ pullbackFst = ψ ∘ (pullback_strictShortExact).π`. -/
lemma FLModule.pullback_comm {A E B Y : FLModule R σ p}
    (S : FLModule.StrictShortExact A E B) (ψ : FLModule.Hom Y B) :
    FLModule.Hom.comp S.π (FLModule.pullbackFst S ψ) =
      FLModule.Hom.comp ψ (FLModule.pullback_strictShortExact S ψ).π :=
  FLModule.Hom.ext fun z => z.2

end Pullback

section PullbackThreeStep

/-- An isomorphism of Fontaine–Laffaille modules (two mutually inverse `FLModule.Hom`s). -/
structure FLModule.Iso (M N : FLModule R σ p) where
  hom : FLModule.Hom M N
  inv : FLModule.Hom N M
  hom_inv : FLModule.Hom.comp hom inv = FLModule.Hom.id N
  inv_hom : FLModule.Hom.comp inv hom = FLModule.Hom.id M

lemma FLModule.Iso.hom_bijective {M N : FLModule R σ p} (e : FLModule.Iso M N) :
    Function.Bijective e.hom.toLinearMap := by
  refine ⟨fun x y h => ?_, fun y => ⟨e.inv.toLinearMap y, ?_⟩⟩
  · have hx := congrArg (fun f : FLModule.Hom M M => f.toLinearMap x) e.inv_hom
    have hy := congrArg (fun f : FLModule.Hom M M => f.toLinearMap y) e.inv_hom
    change e.inv.toLinearMap (e.hom.toLinearMap x) = x at hx
    change e.inv.toLinearMap (e.hom.toLinearMap y) = y at hy
    rw [← hx, ← hy, h]
  · exact congrArg (fun f : FLModule.Hom N N => f.toLinearMap y) e.hom_inv

lemma FLModule.Iso.map_fil_eq {M N : FLModule R σ p} (e : FLModule.Iso M N) (i : ℕ) :
    Submodule.map e.hom.toLinearMap (M.fil i) = N.fil i := by
  apply le_antisymm (e.hom.map_fil i)
  intro y hy
  refine ⟨e.inv.toLinearMap y, e.inv.map_fil i ⟨y, hy, rfl⟩, ?_⟩
  exact congrArg (fun f : FLModule.Hom N N => f.toLinearMap y) e.hom_inv

/-- Transfer a `StrictShortExact` sequence along an isomorphism on the left term. -/
def FLModule.StrictShortExact.compIsoLeft {A A' E B : FLModule R σ p}
    (seq : FLModule.StrictShortExact A E B) (e : FLModule.Iso A' A) :
    FLModule.StrictShortExact A' E B where
  ι := FLModule.Hom.comp seq.ι e.hom
  π := seq.π
  inj := seq.inj.comp e.hom_bijective.1
  surj := seq.surj
  exact := by
    rw [← seq.exact]
    ext x
    constructor
    · rintro ⟨a', rfl⟩; exact ⟨e.hom.toLinearMap a', rfl⟩
    · rintro ⟨a, rfl⟩
      rcases e.hom_bijective.2 a with ⟨a', rfl⟩
      exact ⟨a', rfl⟩
  strict_ι i := by
    change Submodule.map (seq.ι.toLinearMap.comp e.hom.toLinearMap) (A'.fil i) =
      E.fil i ⊓ LinearMap.range (seq.ι.toLinearMap.comp e.hom.toLinearMap)
    rw [Submodule.map_comp, e.map_fil_eq i, seq.strict_ι i]
    congr 1
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      rcases e.hom_bijective.2 a with ⟨a', rfl⟩
      exact ⟨a', rfl⟩
    · rintro ⟨a', rfl⟩; exact ⟨e.hom.toLinearMap a', rfl⟩
  strict_π := seq.strict_π

/-- Transfer a `StrictShortExact` sequence along an isomorphism on the right term. -/
def FLModule.StrictShortExact.compIsoRight {A E B B' : FLModule R σ p}
    (seq : FLModule.StrictShortExact A E B) (e : FLModule.Iso B B') :
    FLModule.StrictShortExact A E B' where
  ι := seq.ι
  π := FLModule.Hom.comp e.hom seq.π
  inj := seq.inj
  surj := e.hom_bijective.2.comp seq.surj
  exact := by
    rw [seq.exact]
    ext x
    change seq.π.toLinearMap x = 0 ↔ e.hom.toLinearMap (seq.π.toLinearMap x) = 0
    exact ⟨fun h => by rw [h, map_zero], fun h => e.hom_bijective.1 (h.trans (map_zero _).symm)⟩
  strict_ι := seq.strict_ι
  strict_π i := by
    change Submodule.map (e.hom.toLinearMap.comp seq.π.toLinearMap) (E.fil i) = B'.fil i
    rw [Submodule.map_comp, seq.strict_π i, e.map_fil_eq i]

/-- Given a strict short exact sequence `0 → A → E → B → 0` with a filtered section `s : B → E`,
`twoStepFL (SplitExtensionData.ofFilteredSection seq s hs_sec hs_fil)` is canonically isomorphic
to `E` in `FLModule R σ p`. -/
def twoStepFL_iso_ofFilteredSection {A E B : FLModule R σ p}
    (seq : FLModule.StrictShortExact A E B)
    (s : B.Carrier →ₗ[R] E.Carrier)
    (hs_sec : seq.π.toLinearMap.comp s = LinearMap.id)
    (hs_fil : ∀ i : ℕ, Submodule.map s (B.fil i) ≤ E.fil i) :
    FLModule.Iso (twoStepFL (SplitExtensionData.ofFilteredSection seq s hs_sec hs_fil)) E := by
  classical
  let eData := SplitExtensionData.ofFilteredSection seq s hs_sec hs_fil
  have hker : ∀ e : E.Carrier, e - s (seq.π.toLinearMap e) ∈ LinearMap.range seq.ι.toLinearMap := by
    intro e
    rw [seq.exact, LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply, hs_sec,
      LinearMap.id_apply, sub_self]
  let eA : A.Carrier ≃ₗ[R] LinearMap.range seq.ι.toLinearMap :=
    LinearEquiv.ofInjective seq.ι.toLinearMap seq.inj
  let r : E.Carrier →ₗ[R] A.Carrier :=
    { toFun := fun e => eA.symm ⟨e - s (seq.π.toLinearMap e), hker e⟩
      map_add' := fun x y => by
        apply seq.inj
        have h1 : seq.ι.toLinearMap (eA.symm ⟨x + y - s (seq.π.toLinearMap (x + y)), hker (x + y)⟩) =
            x + y - s (seq.π.toLinearMap (x + y)) :=
          congrArg Subtype.val (eA.apply_symm_apply _)
        have h2 : seq.ι.toLinearMap (eA.symm ⟨x - s (seq.π.toLinearMap x), hker x⟩) =
            x - s (seq.π.toLinearMap x) :=
          congrArg Subtype.val (eA.apply_symm_apply _)
        have h3 : seq.ι.toLinearMap (eA.symm ⟨y - s (seq.π.toLinearMap y), hker y⟩) =
            y - s (seq.π.toLinearMap y) :=
          congrArg Subtype.val (eA.apply_symm_apply _)
        rw [h1, map_add seq.ι.toLinearMap, h2, h3, map_add, map_add]
        abel
      map_smul' := fun c x => by
        apply seq.inj
        have h1 : seq.ι.toLinearMap (eA.symm ⟨c • x - s (seq.π.toLinearMap (c • x)), hker (c • x)⟩) =
            c • x - s (seq.π.toLinearMap (c • x)) :=
          congrArg Subtype.val (eA.apply_symm_apply _)
        have h2 : seq.ι.toLinearMap (eA.symm ⟨x - s (seq.π.toLinearMap x), hker x⟩) =
            x - s (seq.π.toLinearMap x) :=
          congrArg Subtype.val (eA.apply_symm_apply _)
        simp only [RingHom.id_apply]
        rw [h1, map_smul seq.ι.toLinearMap, h2, map_smul, map_smul, smul_sub] }
  have hι_r : ∀ e : E.Carrier, seq.ι.toLinearMap (r e) = e - s (seq.π.toLinearMap e) :=
    fun e => congrArg Subtype.val (eA.apply_symm_apply _)
  have hπ_ι : ∀ a : A.Carrier, seq.π.toLinearMap (seq.ι.toLinearMap a) = 0 := fun a =>
    LinearMap.mem_ker.mp (seq.exact ▸ ⟨a, rfl⟩)
  have hr_ι : ∀ a : A.Carrier, r (seq.ι.toLinearMap a) = a := fun a => by
    apply seq.inj
    rw [hι_r, hπ_ι, map_zero, sub_zero]
  have hπ_s : ∀ b : B.Carrier, seq.π.toLinearMap (s b) = b := fun b =>
    congrArg (fun f : B.Carrier →ₗ[R] B.Carrier => f b) hs_sec
  have hr_s : ∀ b : B.Carrier, r (s b) = 0 := fun b => by
    apply seq.inj
    rw [hι_r, hπ_s, sub_self, map_zero]
  have hoff : ∀ (i : ℕ) (b : B.fil i),
      seq.ι.toLinearMap (eData.offDiag i b) =
        E.divFrob i ⟨s b.1, hs_fil i ⟨b.1, b.2, rfl⟩⟩ - s (B.divFrob i b) := by
    intro i b
    have hEq : seq.ι.toLinearMap (eData.offDiag i b) =
        E.divFrob i ⟨s b.1, hs_fil i ⟨b.1, b.2, rfl⟩⟩ -
          s (seq.π.toLinearMap (E.divFrob i ⟨s b.1, hs_fil i ⟨b.1, b.2, rfl⟩⟩)) :=
      hι_r (E.divFrob i ⟨s b.1, hs_fil i ⟨b.1, b.2, rfl⟩⟩)
    rw [hEq, seq.π.comm_divFrob]
    have hsub : (⟨seq.π.toLinearMap (s b.1),
        seq.π.map_fil i ⟨s b.1, hs_fil i ⟨b.1, b.2, rfl⟩, rfl⟩⟩ : B.fil i) = b :=
      Subtype.ext (hπ_s b.1)
    rw [hsub]
  let homFL : FLModule.Hom (twoStepFL eData) E :=
    { toLinearMap :=
        { toFun := fun z => seq.ι.toLinearMap z.1 + s z.2
          map_add' := fun x y => by
            change seq.ι.toLinearMap (x.1 + y.1) + s (x.2 + y.2) =
              (seq.ι.toLinearMap x.1 + s x.2) + (seq.ι.toLinearMap y.1 + s y.2)
            rw [map_add, map_add]; abel
          map_smul' := fun c x => by
            change seq.ι.toLinearMap (c • x.1) + s (c • x.2) =
              c • (seq.ι.toLinearMap x.1 + s x.2)
            rw [map_smul, map_smul, smul_add] }
      map_fil := fun i => by
        rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
        exact Submodule.add_mem _ (seq.ι.map_fil i ⟨a, ha, rfl⟩) (hs_fil i ⟨b, hb, rfl⟩)
      comm_divFrob := fun i x => by
        change seq.ι.toLinearMap (A.divFrob i ⟨x.1.1, x.2.1⟩ + eData.offDiag i ⟨x.1.2, x.2.2⟩) +
            s (B.divFrob i ⟨x.1.2, x.2.2⟩) =
          E.divFrob i ⟨seq.ι.toLinearMap x.1.1 + s x.1.2, _⟩
        rw [map_add, seq.ι.comm_divFrob, hoff]
        have hsplit : (⟨seq.ι.toLinearMap x.1.1 + s x.1.2,
            Submodule.add_mem _ (seq.ι.map_fil i ⟨x.1.1, x.2.1, rfl⟩) (hs_fil i ⟨x.1.2, x.2.2, rfl⟩)⟩ :
              E.fil i) =
            ⟨seq.ι.toLinearMap x.1.1, seq.ι.map_fil i ⟨x.1.1, x.2.1, rfl⟩⟩ +
            ⟨s x.1.2, hs_fil i ⟨x.1.2, x.2.2, rfl⟩⟩ := rfl
        rw [hsplit, map_add]
        abel }
  let invFL : FLModule.Hom E (twoStepFL eData) :=
    { toLinearMap :=
        { toFun := fun e => (r e, seq.π.toLinearMap e)
          map_add' := fun x y => by apply Prod.ext <;> exact map_add _ x y
          map_smul' := fun c x => by apply Prod.ext <;> exact map_smul _ c x }
      map_fil := fun i => by
        rintro _ ⟨e, he, rfl⟩
        refine ⟨?_, seq.π.map_fil i ⟨e, he, rfl⟩⟩
        have hsub : e - s (seq.π.toLinearMap e) ∈ E.fil i ⊓ LinearMap.range seq.ι.toLinearMap :=
          ⟨Submodule.sub_mem _ he (hs_fil i ⟨seq.π.toLinearMap e, seq.π.map_fil i ⟨e, he, rfl⟩, rfl⟩),
           hker e⟩
        rw [← seq.strict_ι i] at hsub
        rcases hsub with ⟨a, ha, hae⟩
        have hra : r e = a := seq.inj ((hι_r e).trans hae.symm)
        change r e ∈ A.fil i
        rw [hra]
        exact ha
      comm_divFrob := fun i x => by
        have hhom_inv : ∀ e : E.Carrier, homFL.toLinearMap (r e, seq.π.toLinearMap e) = e := by
          intro e
          change seq.ι.toLinearMap (r e) + s (seq.π.toLinearMap e) = e
          rw [hι_r e, sub_add_cancel]
        have hhom_inj : Function.Injective homFL.toLinearMap := by
          intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
          have hb : b₁ = b₂ := by
            have := congrArg seq.π.toLinearMap h
            change seq.π.toLinearMap (seq.ι.toLinearMap a₁ + s b₁) =
              seq.π.toLinearMap (seq.ι.toLinearMap a₂ + s b₂) at this
            rw [map_add, map_add, hπ_ι, hπ_ι, zero_add, zero_add, hπ_s, hπ_s] at this
            exact this
          subst hb
          have ha : seq.ι.toLinearMap a₁ = seq.ι.toLinearMap a₂ := add_right_cancel h
          exact Prod.ext (seq.inj ha) rfl
        apply hhom_inj
        change homFL.toLinearMap (r (E.divFrob i x), seq.π.toLinearMap (E.divFrob i x)) =
          homFL.toLinearMap ((twoStepFL eData).divFrob i ⟨(r x.1, seq.π.toLinearMap x.1), _⟩)
        rw [hhom_inv (E.divFrob i x), homFL.comm_divFrob]
        congr 1
        exact Subtype.ext (hhom_inv x.1).symm }
  refine ⟨homFL, invFL, ?_, ?_⟩
  · apply FLModule.Hom.ext
    intro e
    change seq.ι.toLinearMap (r e) + s (seq.π.toLinearMap e) = e
    rw [hι_r e, sub_add_cancel]
  · apply FLModule.Hom.ext
    intro ⟨a, b⟩
    apply Prod.ext
    · change r (seq.ι.toLinearMap a + s b) = a
      rw [map_add, hr_ι, hr_s, add_zero]
    · change seq.π.toLinearMap (seq.ι.toLinearMap a + s b) = b
      rw [map_add, hπ_ι, zero_add, hπ_s]

/-- **Combined Pullback + Three-Step FL Extension Theorem (`galois_local_derivation.tex:151-177`):**
Given `S₁ : StrictShortExact A E₁ B`, `ψ : Hom Y B`, and `S₂ : StrictShortExact Y E₂ C`
such that the graded pieces `gr^i Y` and `gr^i C` are projective over `R` for all `i < p - 1`,
there exists a three-step Fontaine–Laffaille module `W` fitting into strict short exact
sequences `0 → E₁ ×_B Y → W → C → 0` and `0 → A → W → E₂ → 0`. -/
theorem exists_threeStepFL_of_pullback.{u, v}
    {R : Type u} [CommRing R] {σ : R →+* R} {p : ℕ}
    {A E₁ B Y E₂ C : FLModule.{u, v} R σ p}
    (S₁ : FLModule.StrictShortExact A E₁ B)
    (ψ : FLModule.Hom Y B)
    (S₂ : FLModule.StrictShortExact Y E₂ C)
    (hprojY : ∀ i : ℕ, i < p - 1 → Module.Projective R (Y.gr i))
    (hprojC : ∀ i : ℕ, i < p - 1 → Module.Projective R (C.gr i)) :
    ∃ W : FLModule.{u, v} R σ p,
      Nonempty (FLModule.StrictShortExact (FLModule.pullback S₁ ψ) W C) ∧
      Nonempty (FLModule.StrictShortExact A W E₂) := by
  let S₁' := FLModule.pullback_strictShortExact S₁ ψ
  let π₁' : FilteredModule.StrictSurj (FLModule.pullback S₁ ψ).toFilteredModule Y.toFilteredModule :=
    { toLinearMap := S₁'.π.toLinearMap
      map_fil := S₁'.π.map_fil
      strict_surj := S₁'.strict_π }
  let π₂ : FilteredModule.StrictSurj E₂.toFilteredModule C.toFilteredModule :=
    { toLinearMap := S₂.π.toLinearMap
      map_fil := S₂.π.map_fil
      strict_surj := S₂.strict_π }
  obtain ⟨s₁, hs₁_sec, hs₁_fil⟩ := exists_filtered_section_of_projective_gr π₁' hprojY
  obtain ⟨s₂, hs₂_sec, hs₂_fil⟩ := exists_filtered_section_of_projective_gr π₂ hprojC
  let e₁ := SplitExtensionData.ofFilteredSection S₁' s₁ hs₁_sec hs₁_fil
  let e₂ := SplitExtensionData.ofFilteredSection S₂ s₂ hs₂_sec hs₂_fil
  let iso₁ := twoStepFL_iso_ofFilteredSection S₁' s₁ hs₁_sec hs₁_fil
  let iso₂ := twoStepFL_iso_ofFilteredSection S₂ s₂ hs₂_sec hs₂_fil
  let iso₁Symm : FLModule.Iso (FLModule.pullback S₁ ψ) (twoStepFL e₁) :=
    ⟨iso₁.inv, iso₁.hom, iso₁.inv_hom, iso₁.hom_inv⟩
  exact ⟨threeStepFL e₁ e₂,
    ⟨(threeStep_lift_left e₁ e₂).compIsoLeft iso₁Symm⟩,
    ⟨(threeStep_quot_right e₁ e₂).compIsoRight iso₂⟩⟩

end PullbackThreeStep

end New.Congruences.FontaineLaffaille
