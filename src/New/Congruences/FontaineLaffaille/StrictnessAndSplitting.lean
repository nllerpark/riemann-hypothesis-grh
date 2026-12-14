/-
Copyright (c) 2026 Park Junhu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Park Junhu
-/
import New.Congruences.FontaineLaffaille.FilteredModules
import Mathlib.Algebra.Module.Projective

/-!
# Descending-Filtration Splitting & Upper-Triangular Divided Frobenius

Formalizes Park Junhu's filtration-splitting step in
`manuscript/sections/galois_local_derivation.tex` (`local:fl-zero`, lines 155–166):

1. `exists_filtered_section_of_projective_gr`: Given any strict surjection
   `π : E → B` of finitely filtered `R`-modules whose graded quotients
   `gr^i B = Fil^i B / Fil^{i+1} B` are projective over `R`, descending induction
   through the finite filtration produces an `R`-linear filtered section
   `s : B →ₗ[R] E` satisfying `π ∘ s = id` and `s(Fil^i B) ≤ Fil^i E` for all `i`.
2. `SplitExtensionData`: Packages the resulting filtered direct-sum splitting
   `E ≃ A ⊕ B` of a strict short exact sequence of Fontaine–Laffaille modules and
   extracts the upper-triangular divided Frobenius off-diagonal map
   `α^i : Fil^i B →ₛₗ[σ] A` satisfying `α^i|_{Fil^{i+1}} = p • α^{i+1}`.
-/

noncomputable section

namespace New.Congruences.FontaineLaffaille

open Submodule

section DescendingSplitting

variable {R : Type*} [CommRing R] {N : ℕ}

/-- One descending induction step: given a filtered section on `Fil^{i+1} B` and
projectivity of `gr^i B = Fil^i B / Fil^{i+1} B`, extend it to a filtered section
on `Fil^i B`. -/
theorem exists_filtered_section_step
    {E B : FilteredModule R N} (π : FilteredModule.StrictSurj E B)
    (i : ℕ) [hproj : Module.Projective R (B.gr i)]
    (s_next : B.fil (i + 1) →ₗ[R] E.Carrier)
    (hs_next_sec : ∀ b : B.fil (i + 1), π.toLinearMap (s_next b) = b.1)
    (hs_next_fil : ∀ j : ℕ, i + 1 ≤ j → ∀ b : B.fil (i + 1), b.1 ∈ B.fil j → s_next b ∈ E.fil j) :
    ∃ s_curr : B.fil i →ₗ[R] E.Carrier,
      (∀ b : B.fil i, π.toLinearMap (s_curr b) = b.1) ∧
      (∀ b : B.fil (i + 1), s_curr ⟨b.1, B.fil_antitone (Nat.le_succ i) b.2⟩ = s_next b) ∧
      (∀ j : ℕ, i ≤ j → ∀ b : B.fil i, b.1 ∈ B.fil j → s_curr b ∈ E.fil j) := by
  -- Step 1: Split the quotient map `q : Fil^i B → gr^i B` using projectivity of `gr^i B`.
  let subNext : Submodule R (B.fil i) := (B.fil (i + 1)).submoduleOf (B.fil i)
  let q : B.fil i →ₗ[R] B.gr i := subNext.mkQ
  obtain ⟨t, ht⟩ : ∃ t : B.gr i →ₗ[R] B.fil i, q.comp t = LinearMap.id :=
    Module.projective_lifting_property q LinearMap.id (Submodule.mkQ_surjective subNext)
  -- Step 2: Lift `t` along the strict surjection `π_i : Fil^i E → Fil^i B` using projectivity of `gr^i B`.
  let π_i : E.fil i →ₗ[R] B.fil i :=
    { toFun := fun e => ⟨π.toLinearMap e.1, π.map_fil i ⟨e.1, e.2, rfl⟩⟩
      map_add' := fun _ _ => by ext; simp
      map_smul' := fun _ _ => by ext; simp }
  have hπ_i_surj : Function.Surjective π_i := by
    intro ⟨b, hb⟩
    rw [← π.strict_surj i] at hb
    rcases hb with ⟨e, he, rfl⟩
    exact ⟨⟨e, he⟩, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : B.gr i →ₗ[R] E.fil i, π_i.comp u = t :=
    Module.projective_lifting_property π_i t hπ_i_surj
  -- Step 3: For `b ∈ Fil^i B`, `b - t(q b) ∈ Fil^{i+1} B`. Combine `u(q b)` with `s_next(b - t(q b))`.
  let rem : B.fil i →ₗ[R] B.fil (i + 1) :=
    { toFun := fun b =>
        ⟨b.1 - (t (q b)).1, by
          have hmem : b - t (q b) ∈ subNext := by
            rw [← Submodule.Quotient.mk_eq_zero]
            change q (b - t (q b)) = 0
            rw [map_sub, ← LinearMap.comp_apply, ht, LinearMap.id_apply, sub_self]
          exact hmem⟩
      map_add' := fun x y => by ext; simp; abel
      map_smul' := fun r x => by ext; simp [smul_sub] }
  let s_curr : B.fil i →ₗ[R] E.Carrier :=
    ((E.fil i).subtype.comp (u.comp q)) + (s_next.comp rem)
  refine ⟨s_curr, ?_, ?_, ?_⟩
  · intro b
    have h1 : π.toLinearMap (u (q b)).1 = (t (q b)).1 := by
      have := congrArg (fun f => (f (q b)).1) hu
      simpa [π_i] using this
    simp only [s_curr, rem, LinearMap.add_apply, LinearMap.comp_apply, Submodule.coe_subtype,
      map_add, h1, hs_next_sec, LinearMap.coe_mk, AddHom.coe_mk]
    abel
  · intro b
    have hq0 : q ⟨b.1, B.fil_antitone (Nat.le_succ i) b.2⟩ = 0 := by
      change Submodule.Quotient.mk _ = (0 : B.gr i)
      rw [Submodule.Quotient.mk_eq_zero]
      exact b.2
    have hrem : rem ⟨b.1, B.fil_antitone (Nat.le_succ i) b.2⟩ = b := by
      ext
      simp [rem, hq0]
    simp [s_curr, hq0, hrem]
  · intro j hj b hb
    rcases eq_or_lt_of_le hj with rfl | hlt
    · -- `j = i`: both `u(q b) ∈ Fil^i E` and `s_next(rem b) ∈ Fil^{i+1} E ≤ Fil^i E`.
      have h1 : (u (q b)).1 ∈ E.fil i := (u (q b)).2
      have h2 : s_next (rem b) ∈ E.fil i :=
        E.fil_antitone (Nat.le_succ i) (hs_next_fil (i + 1) le_rfl (rem b) (rem b).2)
      exact Submodule.add_mem _ h1 h2
    · -- `j ≥ i + 1`: `b ∈ Fil^{i+1} B`, so `q b = 0` and `s_curr b = s_next b ∈ Fil^j E`.
      have hb_next : b.1 ∈ B.fil (i + 1) := B.fil_antitone hlt hb
      have hq0 : q b = 0 := by
        change Submodule.Quotient.mk b = (0 : B.gr i)
        rw [Submodule.Quotient.mk_eq_zero]
        exact hb_next
      have hrem : rem b = ⟨b.1, hb_next⟩ := by ext; simp [rem, hq0]
      have hval : s_curr b = s_next ⟨b.1, hb_next⟩ := by simp [s_curr, hq0, hrem]
      rw [hval]
      exact hs_next_fil j hlt ⟨b.1, hb_next⟩ hb

/-- **Park's Descending-Filtration Splitting Lemma (`galois_local_derivation.tex:156-164`):**
If `π : E → B` is a strict surjection of finitely filtered `R`-modules and every graded
quotient `gr^i B` (`i < N`) is projective over `R`, then `π` admits a filtered `R`-linear
section `s : B →ₗ[R] E` with `π ∘ s = id_B` and `s(Fil^i B) ≤ Fil^i E` for all `i`. -/
theorem exists_filtered_section_of_projective_gr
    {E B : FilteredModule R N} (π : FilteredModule.StrictSurj E B)
    (hproj : ∀ i : ℕ, i < N → Module.Projective R (B.gr i)) :
    ∃ s : B.Carrier →ₗ[R] E.Carrier,
      π.toLinearMap.comp s = LinearMap.id ∧
      ∀ i : ℕ, Submodule.map s (B.fil i) ≤ E.fil i := by
  -- Prove by induction on `k ≤ N` that a filtered section exists on `Fil^{N - k} B`.
  have hdesc : ∀ k : ℕ, k ≤ N →
      ∃ s : B.fil (N - k) →ₗ[R] E.Carrier,
        (∀ b : B.fil (N - k), π.toLinearMap (s b) = b.1) ∧
        (∀ j : ℕ, N - k ≤ j → ∀ b : B.fil (N - k), b.1 ∈ B.fil j → s b ∈ E.fil j) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨0, ?_, ?_⟩
      · intro ⟨b, hb⟩
        simp only [Nat.sub_zero, B.fil_top, Submodule.mem_bot] at hb
        simp [hb]
      · intro j _ _ _
        exact Submodule.zero_mem (E.fil j)
    | succ k ih =>
      intro hk
      obtain ⟨s_next, hs_sec, hs_fil⟩ := ih (Nat.le_of_succ_le hk)
      have hidx : N - (k + 1) + 1 = N - k := by omega
      have hlt : N - (k + 1) < N := by omega
      let _ : Module.Projective R (B.gr (N - (k + 1))) := hproj (N - (k + 1)) hlt
      let s_next' : B.fil (N - (k + 1) + 1) →ₗ[R] E.Carrier :=
        s_next.comp (LinearEquiv.ofEq _ _ (congrArg B.fil hidx)).toLinearMap
      have hs_sec' : ∀ b, π.toLinearMap (s_next' b) = b.1 := fun b => hs_sec _
      have hs_fil' : ∀ j, N - (k + 1) + 1 ≤ j → ∀ b, b.1 ∈ B.fil j → s_next' b ∈ E.fil j := by
        intro j hj b hb
        exact hs_fil j (hidx ▸ hj) _ hb
      obtain ⟨s_curr, h1, _, h3⟩ :=
        exists_filtered_section_step π (N - (k + 1)) s_next' hs_sec' hs_fil'
      exact ⟨s_curr, h1, h3⟩
  obtain ⟨s0, hs0_sec, hs0_fil⟩ := hdesc N le_rfl
  have h0 : B.fil (N - N) = ⊤ := by simp [B.fil_zero]
  let s : B.Carrier →ₗ[R] E.Carrier :=
    { toFun := fun b => s0 ⟨b, h0.symm ▸ trivial⟩
      map_add' := fun x y => by
        simpa using (s0.map_add ⟨x, h0.symm ▸ trivial⟩ ⟨y, h0.symm ▸ trivial⟩)
      map_smul' := fun r x => by
        simpa using (s0.map_smul r ⟨x, h0.symm ▸ trivial⟩) }
  refine ⟨s, ?_, ?_⟩
  · ext b
    exact hs0_sec ⟨b, h0.symm ▸ trivial⟩
  · intro i
    rintro _ ⟨b, hb, rfl⟩
    exact hs0_fil i (by omega) ⟨b, h0.symm ▸ trivial⟩ hb

end DescendingSplitting

section UpperTriangularData

variable {R : Type*} [CommRing R] {σ : R →+* R} {p : ℕ}

/-- Algebraic data of a split-filtration Fontaine–Laffaille extension `0 → A → E → B → 0`:
the off-diagonal divided Frobenius maps `α^i : Fil^i B →ₛₗ[σ] A` satisfying
`α^i|_{Fil^{i+1}} = p • α^{i+1}`. -/
structure SplitExtensionData (A B : FLModule R σ p) where
  offDiag : ∀ i : ℕ, B.fil i →ₛₗ[σ] A.Carrier
  offDiag_succ : ∀ (i : ℕ) (b : B.fil (i + 1)),
    offDiag i ⟨b.1, B.fil_antitone (Nat.le_succ i) b.2⟩ = p • offDiag (i + 1) b

/-- Given a strict short exact sequence `0 → A → E → B → 0` of Fontaine–Laffaille modules
with a filtered `R`-linear section `s : B →ₗ[R] E`, extract the unique off-diagonal
divided Frobenius `α^i : Fil^i B →ₛₗ[σ] A` such that
`Φ^i_E(s b) = s(Φ^i_B(b)) + ι(α^i(b))`. -/
def SplitExtensionData.ofFilteredSection
    {A E B : FLModule R σ p} (seq : FLModule.StrictShortExact A E B)
    (s : B.Carrier →ₗ[R] E.Carrier)
    (hs_sec : seq.π.toLinearMap.comp s = LinearMap.id)
    (hs_fil : ∀ i : ℕ, Submodule.map s (B.fil i) ≤ E.fil i) :
    SplitExtensionData A B := by
  classical
  -- Construct the retraction `r : E →ₗ[R] A` with `r(ι a) = a` and `r(s b) = 0`.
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
  let liftB (i : ℕ) : B.fil i →ₗ[R] E.fil i :=
    { toFun := fun b => ⟨s b.1, hs_fil i ⟨b.1, b.2, rfl⟩⟩
      map_add' := fun _ _ => by ext; simp
      map_smul' := fun _ _ => by ext; simp }
  exact
    { offDiag := fun i => r.comp (E.divFrob i |>.comp (liftB i))
      offDiag_succ := fun i b => by
        change r (E.divFrob i ⟨s b.1, _⟩) = p • r (E.divFrob (i + 1) ⟨s b.1, _⟩)
        have hEq := E.divFrob_succ i ⟨s b.1, hs_fil (i + 1) ⟨b.1, b.2, rfl⟩⟩
        rw [hEq, map_nsmul] }

end UpperTriangularData

end New.Congruences.FontaineLaffaille
