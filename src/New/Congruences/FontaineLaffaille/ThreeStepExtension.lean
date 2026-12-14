/-
Copyright (c) 2026 Park Junhu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Park Junhu
-/
import New.Congruences.FontaineLaffaille.StrictnessAndSplitting

/-!
# Three-Step Fontaine–Laffaille Extension Construction

Formalizes Park Junhu's three-step filtered Frobenius module construction in
`manuscript/sections/galois_local_derivation.tex` (`local:fl-zero`, lines 162–177):

Given two split-filtration extensions of Fontaine–Laffaille modules
`e₁ : SplitExtensionData A B` (off-diagonal divided Frobenius `α^i`) and
`e₂ : SplitExtensionData B C` (off-diagonal divided Frobenius `β^i`), we construct:

1. The two-step Fontaine–Laffaille modules `twoStepFL e₁` (on `A × B`) and
   `twoStepFL e₂` (on `B × C`).
2. The three-step Fontaine–Laffaille module `threeStepFL e₁ e₂` on `A × B × C` with
   direct-sum filtration and upper-triangular divided Frobenius having zero
   `C → A` block:
   `Φ^i(a, b, c) = (Φ^i_A(a) + α^i(b), Φ^i_B(b) + β^i(c), Φ^i_C(c))`.
3. Proofs of every Fontaine–Laffaille axiom:
   - `divFrob_succ` entry-by-entry;
   - `span_range_divFrob` by lifting generators successively from `C`, then `B`, then `A`.
4. Strict short exact sequences `0 → E₁ → W → C → 0` (`threeStep_lift_left`) and
   `0 → A → W → E₂ → 0` (`threeStep_quot_right`) showing that `W` lifts `E₂` along
   `E₁ → B`, forcing the Yoneda product of `E₁` and `E₂` to vanish in the
   Fontaine–Laffaille category.
-/

noncomputable section

namespace New.Congruences.FontaineLaffaille

open Submodule

variable {R : Type*} [CommRing R] {σ : R →+* R} {p : ℕ}

section TwoStep

/-- The two-step Fontaine–Laffaille module on `A × B` associated to `e : SplitExtensionData A B`,
with direct-sum filtration and upper-triangular divided Frobenius
`Φ^i(a, b) = (Φ^i_A(a) + e.offDiag i b, Φ^i_B(b))`. -/
def twoStepFL {A B : FLModule R σ p} (e : SplitExtensionData A B) : FLModule R σ p where
  Carrier := A.Carrier × B.Carrier
  fil i := (A.fil i).prod (B.fil i)
  fil_zero := by rw [A.fil_zero, B.fil_zero, Submodule.prod_top]
  fil_top := by rw [A.fil_top, B.fil_top, Submodule.prod_bot]
  fil_antitone _ _ h := Submodule.prod_mono (A.fil_antitone h) (B.fil_antitone h)
  divFrob i :=
    { toFun := fun x =>
        (A.divFrob i ⟨x.1.1, x.2.1⟩ + e.offDiag i ⟨x.1.2, x.2.2⟩,
         B.divFrob i ⟨x.1.2, x.2.2⟩)
      map_add' := fun x y => by
        apply Prod.ext
        · simp only [Prod.fst_add]
          change A.divFrob i (⟨x.1.1, x.2.1⟩ + ⟨y.1.1, y.2.1⟩) +
              e.offDiag i (⟨x.1.2, x.2.2⟩ + ⟨y.1.2, y.2.2⟩) = _
          rw [map_add, map_add]; abel
        · simp only [Prod.snd_add]
          change B.divFrob i (⟨x.1.2, x.2.2⟩ + ⟨y.1.2, y.2.2⟩) = _
          exact map_add (B.divFrob i) _ _
      map_smul' := fun r x => by
        apply Prod.ext
        · simp only [Prod.smul_fst]
          change A.divFrob i (r • ⟨x.1.1, x.2.1⟩) + e.offDiag i (r • ⟨x.1.2, x.2.2⟩) = _
          rw [map_smulₛₗ, map_smulₛₗ, ← smul_add]
        · simp only [Prod.smul_snd]
          change B.divFrob i (r • ⟨x.1.2, x.2.2⟩) = _
          exact map_smulₛₗ (B.divFrob i) _ _ }
  divFrob_succ i x := by
    apply Prod.ext
    · change A.divFrob i ⟨x.1.1, _⟩ + e.offDiag i ⟨x.1.2, _⟩ =
        p • (A.divFrob (i + 1) ⟨x.1.1, x.2.1⟩ + e.offDiag (i + 1) ⟨x.1.2, x.2.2⟩)
      rw [A.divFrob_succ i ⟨x.1.1, x.2.1⟩, e.offDiag_succ i ⟨x.1.2, x.2.2⟩, ← smul_add]
    · exact B.divFrob_succ i ⟨x.1.2, x.2.2⟩
  span_range_divFrob := by
    let S : Submodule R (A.Carrier × B.Carrier) :=
      Submodule.span R (⋃ i : Fin (p - 1), Set.range (fun x : ↥((A.fil i.1).prod (B.fil i.1)) =>
        (A.divFrob i.1 ⟨x.1.1, x.2.1⟩ + e.offDiag i.1 ⟨x.1.2, x.2.2⟩,
         B.divFrob i.1 ⟨x.1.2, x.2.2⟩)))
    change S = ⊤
    have hA : ∀ a : A.Carrier, (a, (0 : B.Carrier)) ∈ S := by
      have hmem : ∀ a ∈ Submodule.span R (⋃ i : Fin (p - 1), Set.range (A.divFrob i.1)),
          (a, (0 : B.Carrier)) ∈ S := by
        intro a ha
        refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
        · rintro _ ⟨_, ⟨i, rfl⟩, ⟨a', rfl⟩⟩
          refine Submodule.subset_span ?_
          refine Set.mem_iUnion.mpr ⟨i, ⟨⟨(a'.1, 0), a'.2, Submodule.zero_mem _⟩, ?_⟩⟩
          apply Prod.ext
          · change A.divFrob i.1 a' + e.offDiag i.1 0 = A.divFrob i.1 a'
            rw [map_zero, add_zero]
          · change B.divFrob i.1 0 = 0
            exact map_zero _
        · exact Submodule.zero_mem S
        · intro x y _ _ hx hy
          simpa using Submodule.add_mem S hx hy
        · intro r x _ hx
          simpa using Submodule.smul_mem S r hx
      intro a
      exact hmem a (by rw [A.span_range_divFrob]; trivial)
    have hB : ∀ b : B.Carrier, ∃ a : A.Carrier, (a, b) ∈ S := by
      have hmem : ∀ b ∈ Submodule.span R (⋃ i : Fin (p - 1), Set.range (B.divFrob i.1)),
          ∃ a : A.Carrier, (a, b) ∈ S := by
        intro b hb
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
        · rintro _ ⟨_, ⟨i, rfl⟩, ⟨b', rfl⟩⟩
          refine ⟨e.offDiag i.1 b', Submodule.subset_span ?_⟩
          refine Set.mem_iUnion.mpr ⟨i, ⟨⟨(0, b'.1), Submodule.zero_mem _, b'.2⟩, ?_⟩⟩
          apply Prod.ext
          · change A.divFrob i.1 0 + e.offDiag i.1 b' = e.offDiag i.1 b'
            rw [map_zero, zero_add]
          · rfl
        · exact ⟨0, Submodule.zero_mem S⟩
        · rintro x y _ _ ⟨ax, hx⟩ ⟨ay, hy⟩
          exact ⟨ax + ay, by simpa using Submodule.add_mem S hx hy⟩
        · rintro r x _ ⟨ax, hx⟩
          exact ⟨r • ax, by simpa using Submodule.smul_mem S r hx⟩
      intro b
      exact hmem b (by rw [B.span_range_divFrob]; trivial)
    rw [eq_top_iff]
    rintro ⟨a, b⟩ _
    obtain ⟨a₀, ha₀⟩ := hB b
    have hdiff : (a - a₀, (0 : B.Carrier)) ∈ S := hA (a - a₀)
    have hsum := Submodule.add_mem S hdiff ha₀
    simpa [sub_add_cancel] using hsum

end TwoStep

section ThreeStep

/-- **Park's Three-Step Fontaine–Laffaille Module (`galois_local_derivation.tex:165-173`):**
Given split extensions `e₁ : SplitExtensionData A B` (`α^i`) and `e₂ : SplitExtensionData B C`
(`β^i`), constructs the three-step Fontaine–Laffaille module on `A × B × C` with direct-sum
filtration and upper-triangular divided Frobenius having zero `C → A` block:
`Φ^i(a, b, c) = (Φ^i_A(a) + α^i(b), Φ^i_B(b) + β^i(c), Φ^i_C(c))`. -/
def threeStepFL {A B C : FLModule R σ p}
    (e₁ : SplitExtensionData A B) (e₂ : SplitExtensionData B C) : FLModule R σ p where
  Carrier := A.Carrier × B.Carrier × C.Carrier
  fil i := (A.fil i).prod ((B.fil i).prod (C.fil i))
  fil_zero := by rw [A.fil_zero, B.fil_zero, C.fil_zero, Submodule.prod_top, Submodule.prod_top]
  fil_top := by rw [A.fil_top, B.fil_top, C.fil_top, Submodule.prod_bot, Submodule.prod_bot]
  fil_antitone _ _ h :=
    Submodule.prod_mono (A.fil_antitone h) (Submodule.prod_mono (B.fil_antitone h) (C.fil_antitone h))
  divFrob i :=
    { toFun := fun x =>
        (A.divFrob i ⟨x.1.1, x.2.1⟩ + e₁.offDiag i ⟨x.1.2.1, x.2.2.1⟩,
         B.divFrob i ⟨x.1.2.1, x.2.2.1⟩ + e₂.offDiag i ⟨x.1.2.2, x.2.2.2⟩,
         C.divFrob i ⟨x.1.2.2, x.2.2.2⟩)
      map_add' := fun x y => by
        apply Prod.ext
        · simp only [Prod.fst_add]
          change A.divFrob i (⟨x.1.1, x.2.1⟩ + ⟨y.1.1, y.2.1⟩) +
              e₁.offDiag i (⟨x.1.2.1, x.2.2.1⟩ + ⟨y.1.2.1, y.2.2.1⟩) = _
          rw [map_add, map_add]; abel
        · apply Prod.ext
          · simp only [Prod.snd_add, Prod.fst_add]
            change B.divFrob i (⟨x.1.2.1, x.2.2.1⟩ + ⟨y.1.2.1, y.2.2.1⟩) +
                e₂.offDiag i (⟨x.1.2.2, x.2.2.2⟩ + ⟨y.1.2.2, y.2.2.2⟩) = _
            rw [map_add, map_add]; abel
          · simp only [Prod.snd_add]
            change C.divFrob i (⟨x.1.2.2, x.2.2.2⟩ + ⟨y.1.2.2, y.2.2.2⟩) = _
            exact map_add (C.divFrob i) _ _
      map_smul' := fun r x => by
        apply Prod.ext
        · simp only [Prod.smul_fst]
          change A.divFrob i (r • ⟨x.1.1, x.2.1⟩) + e₁.offDiag i (r • ⟨x.1.2.1, x.2.2.1⟩) = _
          rw [map_smulₛₗ, map_smulₛₗ, ← smul_add]
        · apply Prod.ext
          · simp only [Prod.smul_snd, Prod.smul_fst]
            change B.divFrob i (r • ⟨x.1.2.1, x.2.2.1⟩) + e₂.offDiag i (r • ⟨x.1.2.2, x.2.2.2⟩) = _
            rw [map_smulₛₗ, map_smulₛₗ, ← smul_add]
          · simp only [Prod.smul_snd]
            change C.divFrob i (r • ⟨x.1.2.2, x.2.2.2⟩) = _
            exact map_smulₛₗ (C.divFrob i) _ _ }
  divFrob_succ i x := by
    apply Prod.ext
    · change A.divFrob i ⟨x.1.1, _⟩ + e₁.offDiag i ⟨x.1.2.1, _⟩ =
        p • (A.divFrob (i + 1) ⟨x.1.1, x.2.1⟩ + e₁.offDiag (i + 1) ⟨x.1.2.1, x.2.2.1⟩)
      rw [A.divFrob_succ i ⟨x.1.1, x.2.1⟩, e₁.offDiag_succ i ⟨x.1.2.1, x.2.2.1⟩, ← smul_add]
    · apply Prod.ext
      · change B.divFrob i ⟨x.1.2.1, _⟩ + e₂.offDiag i ⟨x.1.2.2, _⟩ =
          p • (B.divFrob (i + 1) ⟨x.1.2.1, x.2.2.1⟩ + e₂.offDiag (i + 1) ⟨x.1.2.2, x.2.2.2⟩)
        rw [B.divFrob_succ i ⟨x.1.2.1, x.2.2.1⟩, e₂.offDiag_succ i ⟨x.1.2.2, x.2.2.2⟩, ← smul_add]
      · exact C.divFrob_succ i ⟨x.1.2.2, x.2.2.2⟩
  span_range_divFrob := by
    let S : Submodule R (A.Carrier × B.Carrier × C.Carrier) :=
      Submodule.span R (⋃ i : Fin (p - 1),
        Set.range (fun x : ↥((A.fil i.1).prod ((B.fil i.1).prod (C.fil i.1))) =>
          (A.divFrob i.1 ⟨x.1.1, x.2.1⟩ + e₁.offDiag i.1 ⟨x.1.2.1, x.2.2.1⟩,
           B.divFrob i.1 ⟨x.1.2.1, x.2.2.1⟩ + e₂.offDiag i.1 ⟨x.1.2.2, x.2.2.2⟩,
           C.divFrob i.1 ⟨x.1.2.2, x.2.2.2⟩)))
    change S = ⊤
    have hA : ∀ a : A.Carrier, (a, (0 : B.Carrier), (0 : C.Carrier)) ∈ S := by
      have hmem : ∀ a ∈ Submodule.span R (⋃ i : Fin (p - 1), Set.range (A.divFrob i.1)),
          (a, (0 : B.Carrier), (0 : C.Carrier)) ∈ S := by
        intro a ha
        refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
        · rintro _ ⟨_, ⟨i, rfl⟩, ⟨a', rfl⟩⟩
          refine Submodule.subset_span ?_
          refine Set.mem_iUnion.mpr ⟨i, ⟨⟨(a'.1, 0, 0), a'.2, Submodule.zero_mem _, Submodule.zero_mem _⟩, ?_⟩⟩
          apply Prod.ext
          · change A.divFrob i.1 a' + e₁.offDiag i.1 0 = A.divFrob i.1 a'
            rw [map_zero, add_zero]
          · apply Prod.ext
            · change B.divFrob i.1 0 + e₂.offDiag i.1 0 = 0
              rw [map_zero, map_zero, add_zero]
            · change C.divFrob i.1 0 = 0
              exact map_zero _
        · exact Submodule.zero_mem S
        · intro x y _ _ hx hy
          simpa using Submodule.add_mem S hx hy
        · intro r x _ hx
          simpa using Submodule.smul_mem S r hx
      intro a
      exact hmem a (by rw [A.span_range_divFrob]; trivial)
    have hB : ∀ b : B.Carrier, ∃ a : A.Carrier, (a, b, (0 : C.Carrier)) ∈ S := by
      have hmem : ∀ b ∈ Submodule.span R (⋃ i : Fin (p - 1), Set.range (B.divFrob i.1)),
          ∃ a : A.Carrier, (a, b, (0 : C.Carrier)) ∈ S := by
        intro b hb
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
        · rintro _ ⟨_, ⟨i, rfl⟩, ⟨b', rfl⟩⟩
          refine ⟨e₁.offDiag i.1 b', Submodule.subset_span ?_⟩
          refine Set.mem_iUnion.mpr ⟨i, ⟨⟨(0, b'.1, 0), Submodule.zero_mem _, b'.2, Submodule.zero_mem _⟩, ?_⟩⟩
          apply Prod.ext
          · change A.divFrob i.1 0 + e₁.offDiag i.1 b' = e₁.offDiag i.1 b'
            rw [map_zero, zero_add]
          · apply Prod.ext
            · change B.divFrob i.1 b' + e₂.offDiag i.1 0 = B.divFrob i.1 b'
              rw [map_zero, add_zero]
            · change C.divFrob i.1 0 = 0
              exact map_zero _
        · exact ⟨0, Submodule.zero_mem S⟩
        · rintro x y _ _ ⟨ax, hx⟩ ⟨ay, hy⟩
          exact ⟨ax + ay, by simpa using Submodule.add_mem S hx hy⟩
        · rintro r x _ ⟨ax, hx⟩
          exact ⟨r • ax, by simpa using Submodule.smul_mem S r hx⟩
      intro b
      exact hmem b (by rw [B.span_range_divFrob]; trivial)
    have hC : ∀ c : C.Carrier, ∃ (a : A.Carrier) (b : B.Carrier), (a, b, c) ∈ S := by
      have hmem : ∀ c ∈ Submodule.span R (⋃ i : Fin (p - 1), Set.range (C.divFrob i.1)),
          ∃ (a : A.Carrier) (b : B.Carrier), (a, b, c) ∈ S := by
        intro c hc
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hc
        · rintro _ ⟨_, ⟨i, rfl⟩, ⟨c', rfl⟩⟩
          refine ⟨0, e₂.offDiag i.1 c', Submodule.subset_span ?_⟩
          refine Set.mem_iUnion.mpr ⟨i, ⟨⟨(0, 0, c'.1), Submodule.zero_mem _, Submodule.zero_mem _, c'.2⟩, ?_⟩⟩
          apply Prod.ext
          · change A.divFrob i.1 0 + e₁.offDiag i.1 0 = 0
            rw [map_zero, map_zero, add_zero]
          · apply Prod.ext
            · change B.divFrob i.1 0 + e₂.offDiag i.1 c' = e₂.offDiag i.1 c'
              rw [map_zero, zero_add]
            · rfl
        · exact ⟨0, 0, Submodule.zero_mem S⟩
        · rintro x y _ _ ⟨ax, bx, hx⟩ ⟨ay, by_, hy⟩
          exact ⟨ax + ay, bx + by_, by simpa using Submodule.add_mem S hx hy⟩
        · rintro r x _ ⟨ax, bx, hx⟩
          exact ⟨r • ax, r • bx, by simpa using Submodule.smul_mem S r hx⟩
      intro c
      exact hmem c (by rw [C.span_range_divFrob]; trivial)
    rw [eq_top_iff]
    rintro ⟨a, b, c⟩ _
    obtain ⟨a₁, b₁, h₁⟩ := hC c
    obtain ⟨a₂, h₂⟩ := hB (b - b₁)
    have h₃ : (a - a₁ - a₂, (0 : B.Carrier), (0 : C.Carrier)) ∈ S := hA (a - a₁ - a₂)
    have hsum := Submodule.add_mem S (Submodule.add_mem S h₃ h₂) h₁
    convert hsum using 1
    apply Prod.ext
    · simp only [Prod.fst_add]; abel
    · apply Prod.ext
      · simp only [Prod.snd_add, Prod.fst_add]; abel
      · simp only [Prod.snd_add]; abel

/-- Strict short exact sequence `0 → twoStepFL e₁ → threeStepFL e₁ e₂ → C → 0`:
exhibits `threeStepFL e₁ e₂` as a Fontaine–Laffaille lift of `C` along `E₁ → B`. -/
def threeStep_lift_left {A B C : FLModule R σ p}
    (e₁ : SplitExtensionData A B) (e₂ : SplitExtensionData B C) :
    FLModule.StrictShortExact (twoStepFL e₁) (threeStepFL e₁ e₂) C where
  ι :=
    { toLinearMap :=
        { toFun := fun x => (x.1, x.2, 0)
          map_add' := fun _ _ => by
            apply Prod.ext; · rfl
            apply Prod.ext; · rfl
            exact (add_zero (0 : C.Carrier)).symm
          map_smul' := fun r _ => by
            apply Prod.ext; · rfl
            apply Prod.ext; · rfl
            exact (smul_zero r).symm }
      map_fil := fun i => by
        rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
        exact ⟨ha, hb, Submodule.zero_mem _⟩
      comm_divFrob := fun i x => by
        apply Prod.ext
        · rfl
        · apply Prod.ext
          · change B.divFrob i ⟨x.1.2, x.2.2⟩ = B.divFrob i ⟨x.1.2, x.2.2⟩ + e₂.offDiag i 0
            rw [map_zero, add_zero]
          · change (0 : C.Carrier) = C.divFrob i 0
            rw [map_zero] }
  π :=
    { toLinearMap :=
        { toFun := fun x => x.2.2
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      map_fil := fun i => by
        rintro _ ⟨⟨a, b, c⟩, ⟨_, _, hc⟩, rfl⟩
        exact hc
      comm_divFrob := fun _ _ => rfl }
  inj := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    injection h with ha hbc
    injection hbc with hb _
    exact Prod.ext ha hb
  surj := fun c => ⟨(0, 0, c), rfl⟩
  exact := by
    ext ⟨a, b, c⟩
    constructor
    · rintro ⟨⟨a', b'⟩, h⟩
      injection h with _ hbc
      injection hbc with _ hc
      exact hc.symm
    · intro hc
      exact ⟨(a, b), by
        apply Prod.ext; · rfl
        apply Prod.ext; · rfl
        exact hc.symm⟩
  strict_ι := fun i => by
    ext ⟨a, b, c⟩
    constructor
    · rintro ⟨⟨a', b'⟩, ⟨ha', hb'⟩, h⟩
      injection h with ha hbc
      injection hbc with hb hc
      subst ha; subst hb; subst hc
      exact ⟨⟨ha', hb', Submodule.zero_mem _⟩, ⟨(a', b'), rfl⟩⟩
    · rintro ⟨⟨ha, hb, _⟩, ⟨⟨a', b'⟩, h⟩⟩
      injection h with ha' hbc
      injection hbc with hb' hc
      subst ha'; subst hb'; subst hc
      exact ⟨(a', b'), ⟨ha, hb⟩, rfl⟩
  strict_π := fun i => by
    ext c
    constructor
    · rintro ⟨⟨_, _, c'⟩, ⟨_, _, hc'⟩, rfl⟩
      exact hc'
    · intro hc
      exact ⟨(0, 0, c), ⟨Submodule.zero_mem _, Submodule.zero_mem _, hc⟩, rfl⟩

/-- Strict short exact sequence `0 → A → threeStepFL e₁ e₂ → twoStepFL e₂ → 0`:
exhibits `threeStepFL e₁ e₂ / A ≃ twoStepFL e₂`. -/
def threeStep_quot_right {A B C : FLModule R σ p}
    (e₁ : SplitExtensionData A B) (e₂ : SplitExtensionData B C) :
    FLModule.StrictShortExact A (threeStepFL e₁ e₂) (twoStepFL e₂) where
  ι :=
    { toLinearMap :=
        { toFun := fun a => (a, 0, 0)
          map_add' := fun _ _ => by
            apply Prod.ext; · rfl
            apply Prod.ext
            · exact (add_zero (0 : B.Carrier)).symm
            · exact (add_zero (0 : C.Carrier)).symm
          map_smul' := fun r _ => by
            apply Prod.ext; · rfl
            apply Prod.ext
            · exact (smul_zero r).symm
            · exact (smul_zero r).symm }
      map_fil := fun i => by
        rintro _ ⟨a, ha, rfl⟩
        exact ⟨ha, Submodule.zero_mem _, Submodule.zero_mem _⟩
      comm_divFrob := fun i a => by
        apply Prod.ext
        · change A.divFrob i a = A.divFrob i a + e₁.offDiag i 0
          rw [map_zero, add_zero]
        · apply Prod.ext
          · change (0 : B.Carrier) = B.divFrob i 0 + e₂.offDiag i 0
            rw [map_zero, map_zero, add_zero]
          · change (0 : C.Carrier) = C.divFrob i 0
            rw [map_zero] }
  π :=
    { toLinearMap :=
        { toFun := fun x => (x.2.1, x.2.2)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      map_fil := fun i => by
        rintro _ ⟨⟨_, b, c⟩, ⟨_, hb, hc⟩, rfl⟩
        exact ⟨hb, hc⟩
      comm_divFrob := fun _ _ => rfl }
  inj := by
    intro a₁ a₂ h
    injection h
  surj := fun ⟨b, c⟩ => ⟨(0, b, c), rfl⟩
  exact := by
    ext ⟨a, b, c⟩
    constructor
    · rintro ⟨a', h⟩
      injection h with _ hbc
      exact hbc.symm
    · intro hbc
      have hb : b = 0 := congrArg Prod.fst hbc
      have hc : c = 0 := congrArg Prod.snd hbc
      exact ⟨a, by
        apply Prod.ext; · rfl
        apply Prod.ext
        · exact hb.symm
        · exact hc.symm⟩
  strict_ι := fun i => by
    ext ⟨a, b, c⟩
    constructor
    · rintro ⟨a', ha', h⟩
      injection h with ha hbc
      injection hbc with hb hc
      subst ha; subst hb; subst hc
      exact ⟨⟨ha', Submodule.zero_mem _, Submodule.zero_mem _⟩, ⟨a', rfl⟩⟩
    · rintro ⟨⟨ha, _, _⟩, ⟨a', h⟩⟩
      injection h with ha' hbc
      injection hbc with hb hc
      subst ha'; subst hb; subst hc
      exact ⟨a', ha, rfl⟩
  strict_π := fun i => by
    ext ⟨b, c⟩
    constructor
    · rintro ⟨⟨_, b', c'⟩, ⟨_, hb', hc'⟩, h⟩
      injection h with hb hc
      subst hb; subst hc
      exact ⟨hb', hc'⟩
    · rintro ⟨hb, hc⟩
      exact ⟨(0, b, c), ⟨Submodule.zero_mem _, hb, hc⟩, rfl⟩

end ThreeStep

end New.Congruences.FontaineLaffaille
