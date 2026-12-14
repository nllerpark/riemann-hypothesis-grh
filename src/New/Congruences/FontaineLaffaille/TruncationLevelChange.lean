/-
Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
-/
import New.Congruences.FontaineLaffaille.FiniteStrictImage
import New.Congruences.FontaineLaffaille.O3UnramifiedRealization

/-!
# Change of truncation level for `p`-torsion Fontaine–Laffaille modules

Let `k` be a perfect field of characteristic `p`. A Fontaine–Laffaille module over
`W_{n+1}(k)` that is killed by `p` is the same thing as a Fontaine–Laffaille module over
`W_1(k)`, and its realization in `A_cris / p^{n+1}` is the realization of the level-one module
in `A_cris / p`, transported by multiplication by `p^n`.

Everything that mixes two coefficient rings is stated for an abstract surjection `f : R₀ →+* R`
and only instantiated at the reduction `W_{n+1}(k) → W_1(k)`. This is a constraint of the
formalization and not only a matter of taste: asking Lean to compare a term over `W_{n+1}(k)`
with a term over `W_1(k)` up to definitional unfolding makes it unfold Witt-vector arithmetic.

* `FLModule.descend` gives the module structure over the target of a surjection of coefficient
  rings whose kernel acts trivially, and `FLModule.descendIso` identifies the original module with
  the restriction of scalars of the descended one.
* `FLPeriodTarget.LevelEmbedding` is the structure carried by multiplication by `p^n` from
  `A_cris / p` to `A_cris / p^{n+1}`; `TcrisHom.pushRestrict` is the induced map on realizations.
  It is bijective (`TcrisHom.pushRestrict_bijective`), commutes with the Galois action and is
  natural.
* Fullness, splitting of extensions killed by the kernel of `f`, and the double-annihilator
  property pass from `R` to restrictions of scalars over `R₀`
  (`TcrisHom.unram_isFullOn_restrictScalars`, `TcrisHom.splits_of_ext1Injective_restrictScalars`,
  `TcrisHom.mem_of_doubleAnnihilator_restrictScalars`).
* `WittMod.projOne` is the reduction `W_{n+1}(k) → W_1(k)`; `FLModule.inflOne` is restriction of
  scalars along it, and `FLModule.exists_iso_inflOne_of_p_torsion` says that every module killed
  by `p` is an inflation. `AcrisModUnramTarget.levelEmbedding` is the level embedding given by
  `AcrisMod.mulPow`.

Two facts about `A_cris / p^{n+1}` are used: an element killed by `p` is a multiple of `p^n`
(`AcrisMod.exists_mulPow_eq_of_p_mul_eq_zero`), and an element of `Fil^r` killed by `p^n` is `p`
times an element of `Fil^r` (`AcrisMod.exists_mem_fil_p_mul_eq`).
-/

noncomputable section

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1200000

namespace New.Congruences.FontaineLaffaille

open New New.Period New.Variety Ideal Submodule Nat TensorProduct

universe u v

variable {p : ℕ} [hp : ThePrime p]

/-! ## Descent of scalars along a surjection -/

section Descend

variable {R₀ R : Type*} [CommRing R₀] [CommRing R]

/-- The action of `R` on an `R₀`-module through a set-theoretic section of a surjection
`f : R₀ →+* R`. -/
@[reducible] def descendSMul (f : R₀ →+* R) (hf_surj : Function.Surjective f)
    (X : Type*) [AddCommGroup X] [Module R₀ X] : SMul R X :=
  ⟨fun r x => Function.surjInv hf_surj r • x⟩

lemma descendSMul_map (f : R₀ →+* R) (hf_surj : Function.Surjective f)
    (X : Type*) [AddCommGroup X] [Module R₀ X]
    (hker : ∀ r : R₀, f r = 0 → ∀ x : X, r • x = 0) (c : R₀) (x : X) :
    (descendSMul f hf_surj X).smul (f c) x = c • x := by
  change Function.surjInv hf_surj (f c) • x = c • x
  have h0 : f (Function.surjInv hf_surj (f c) - c) = 0 := by
    rw [map_sub, Function.surjInv_eq hf_surj, sub_self]
  have h1 := hker _ h0 x
  rwa [sub_smul, sub_eq_zero] at h1

/-- The `R`-module structure on an `R₀`-module killed by the kernel of a surjection
`f : R₀ →+* R`. -/
@[reducible] def descendModule (f : R₀ →+* R) (hf_surj : Function.Surjective f)
    (X : Type*) [AddCommGroup X] [Module R₀ X]
    (hker : ∀ r : R₀, f r = 0 → ∀ x : X, r • x = 0) : Module R X :=
  letI := descendSMul f hf_surj X
  Function.Surjective.moduleLeft f hf_surj (descendSMul_map f hf_surj X hker)

lemma descendModule_smul (f : R₀ →+* R) (hf_surj : Function.Surjective f)
    (X : Type*) [AddCommGroup X] [Module R₀ X]
    (hker : ∀ r : R₀, f r = 0 → ∀ x : X, r • x = 0) (c : R₀) (x : X) :
    letI := descendModule f hf_surj X hker
    f c • x = c • x :=
  descendSMul_map f hf_surj X hker c x

/-- Finite length is preserved by descent of scalars. -/
lemma isFiniteLength_descendModule (f : R₀ →+* R) (hf_surj : Function.Surjective f)
    (X : Type*) [AddCommGroup X] [Module R₀ X]
    (hker : ∀ r : R₀, f r = 0 → ∀ x : X, r • x = 0) (h : IsFiniteLength R₀ X) :
    @IsFiniteLength R _ X _ (descendModule f hf_surj X hker) := by
  let _ : Module R X := descendModule f hf_surj X hker
  let _ : Algebra R₀ R := f.toAlgebra
  have : IsScalarTower R₀ R X := ⟨fun c r x => by
    change (f c * r) • x = c • (r • x)
    rw [mul_smul]
    exact descendModule_smul f hf_surj X hker c (r • x)⟩
  rw [isFiniteLength_iff_isNoetherian_isArtinian] at h ⊢
  exact ⟨isNoetherian_of_tower R₀ h.1, isArtinian_of_tower R₀ h.2⟩

variable {σ₀ : R₀ →+* R₀} {σ : R →+* R} {q : ℕ}

/-- Descent of a Fontaine–Laffaille module along a surjection `f : R₀ →+* R` of coefficient rings
whose kernel acts trivially. The underlying group, filtration and divided Frobenius operators are
unchanged. -/
def FLModule.descend (f : R₀ →+* R) (hf : ∀ r : R₀, f (σ₀ r) = σ (f r))
    (hf_surj : Function.Surjective f) (M : FLModule R₀ σ₀ q)
    (hker : ∀ r : R₀, f r = 0 → ∀ x : M.Carrier, r • x = 0) : FLModule R σ q :=
  letI : Module R M.Carrier := descendModule f hf_surj M.Carrier hker
  have hsm : ∀ (c : R₀) (x : M.Carrier), f c • x = c • x :=
    descendModule_smul f hf_surj M.Carrier hker
  { Carrier := M.Carrier
    addCommGroup := M.addCommGroup
    module := descendModule f hf_surj M.Carrier hker
    fil := fun i =>
      { carrier := (M.fil i : Set M.Carrier)
        add_mem' := fun ha hb => Submodule.add_mem _ ha hb
        zero_mem' := Submodule.zero_mem _
        smul_mem' := fun c x hx => by
          obtain ⟨c₀, rfl⟩ := hf_surj c
          have h1 : c₀ • x ∈ M.fil i := Submodule.smul_mem _ c₀ hx
          rw [← hsm c₀ x] at h1
          exact h1 }
    fil_zero := by
      ext x
      change x ∈ M.fil 0 ↔ True
      rw [M.fil_zero]
      simp
    fil_top := by
      ext x
      change x ∈ M.fil (q - 1) ↔ x = 0
      rw [M.fil_top, Submodule.mem_bot]
    fil_antitone := fun _ _ h _ hx => M.fil_antitone h hx
    divFrob := fun i =>
      { toFun := fun x => M.divFrob i ⟨x.1, x.2⟩
        map_add' := fun x y => (M.divFrob i).map_add' ⟨x.1, x.2⟩ ⟨y.1, y.2⟩
        map_smul' := fun c x => by
          obtain ⟨c₀, rfl⟩ := hf_surj c
          have h1 := (M.divFrob i).map_smul' c₀ ⟨x.1, x.2⟩
          have h2 : f c₀ • x.1 = c₀ • x.1 := hsm c₀ x.1
          have h3 : σ (f c₀) • M.divFrob i ⟨x.1, x.2⟩ = σ₀ c₀ • M.divFrob i ⟨x.1, x.2⟩ := by
            rw [← hf c₀]
            exact hsm (σ₀ c₀) _
          change M.divFrob i ⟨f c₀ • x.1, _⟩ = σ (f c₀) • M.divFrob i ⟨x.1, x.2⟩
          rw [h3]
          exact Eq.trans (congrArg (M.divFrob i) (Subtype.ext h2)) h1 }
    divFrob_succ := fun i x => M.divFrob_succ i ⟨x.1, x.2⟩
    span_range_divFrob := by
      rw [eq_top_iff]
      intro x _
      have hx : x ∈ Submodule.span R₀ (⋃ i : Fin (q - 1), Set.range (M.divFrob i.1)) := by
        rw [M.span_range_divFrob]
        trivial
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨_, ⟨i, rfl⟩, ⟨y, rfl⟩⟩
        exact Submodule.subset_span (Set.mem_iUnion.mpr ⟨i, ⟨⟨y.1, y.2⟩, rfl⟩⟩)
      · exact Submodule.zero_mem _
      · intro a b _ _ ha hb
        exact Submodule.add_mem _ ha hb
      · intro c a _ ha
        rw [← hsm c a]
        exact Submodule.smul_mem _ (f c) ha }

lemma FLModule.descend_smul (f : R₀ →+* R) (hf : ∀ r : R₀, f (σ₀ r) = σ (f r))
    (hf_surj : Function.Surjective f) (M : FLModule R₀ σ₀ q)
    (hker : ∀ r : R₀, f r = 0 → ∀ x : M.Carrier, r • x = 0)
    (c : R₀) (x : (M.descend f hf hf_surj hker).Carrier) :
    f c • x = @HSMul.hSMul R₀ M.Carrier M.Carrier instHSMul c x :=
  descendModule_smul f hf_surj M.Carrier hker c x

lemma FLModule.isFiniteLength_descend (f : R₀ →+* R) (hf : ∀ r : R₀, f (σ₀ r) = σ (f r))
    (hf_surj : Function.Surjective f) (M : FLModule R₀ σ₀ q)
    (hker : ∀ r : R₀, f r = 0 → ∀ x : M.Carrier, r • x = 0)
    (h : IsFiniteLength R₀ M.Carrier) :
    IsFiniteLength R (M.descend f hf hf_surj hker).Carrier :=
  isFiniteLength_descendModule f hf_surj M.Carrier hker h

/-- A module killed by the kernel of `f` is the restriction of scalars of its descent. -/
def FLModule.descendIso (f : R₀ →+* R) (hf : ∀ r : R₀, f (σ₀ r) = σ (f r))
    (hf_surj : Function.Surjective f) (hσ : Function.Surjective σ) (M : FLModule R₀ σ₀ q)
    (hker : ∀ r : R₀, f r = 0 → ∀ x : M.Carrier, r • x = 0) :
    FLModule.Iso M ((M.descend f hf hf_surj hker).restrictScalars f hf hσ) where
  hom :=
    { toLinearMap :=
        { toFun := id
          map_add' := fun _ _ => rfl
          map_smul' := fun r x => (descendModule_smul f hf_surj M.Carrier hker r x).symm }
      map_fil := fun i => by rintro _ ⟨x, hx, rfl⟩; exact hx
      comm_divFrob := fun i x => rfl }
  inv :=
    { toLinearMap :=
        { toFun := id
          map_add' := fun _ _ => rfl
          map_smul' := fun r x => descendModule_smul f hf_surj M.Carrier hker r x }
      map_fil := fun i => by rintro _ ⟨x, hx, rfl⟩; exact hx
      comm_divFrob := fun i x => rfl }
  hom_inv := FLModule.Hom.ext fun _ => rfl
  inv_hom := FLModule.Hom.ext fun _ => rfl

end Descend

/-! ## Realizations under restriction of scalars -/

section LevelEmbedding

universe u₀ u₁

variable {R₀ : Type u₀} {R : Type u₁} [CommRing R₀] [CommRing R]
  {σ₀ : R₀ →+* R₀} {σ : R →+* R} {q : ℕ}
  {Γ : Type*} [Group Γ]

lemma FLModule.restrictScalars_smul (f : R₀ →+* R) (hf : ∀ r : R₀, f (σ₀ r) = σ (f r))
    (hσ : Function.Surjective σ) (M : FLModule R σ q) (c : R₀)
    (x : (M.restrictScalars f hf hσ).Carrier) :
    c • x = @HSMul.hSMul R M.Carrier M.Carrier instHSMul (f c) x := rfl

lemma FLModule.mem_restrictScalars_fil (f : R₀ →+* R) (hf : ∀ r : R₀, f (σ₀ r) = σ (f r))
    (hσ : Function.Surjective σ) (M : FLModule R σ q) (i : ℕ) (x : M.Carrier) :
    x ∈ (M.restrictScalars f hf hσ).fil i ↔ x ∈ M.fil i := Iff.rfl

lemma FLModule.nontrivial_of_restrictScalars (f : R₀ →+* R)
    (hf : ∀ r : R₀, f (σ₀ r) = σ (f r)) (hσ : Function.Surjective σ) (M : FLModule R σ q)
    (h : Nontrivial (M.restrictScalars f hf hσ).Carrier) : Nontrivial M.Carrier := h

/-- Finite length passes to the restriction of scalars along a surjection: every submodule over
`R₀` is a submodule over `R`. -/
theorem FLModule.isFiniteLength_restrictScalars (f : R₀ →+* R)
    (hf : ∀ r : R₀, f (σ₀ r) = σ (f r)) (hσ : Function.Surjective σ)
    (hf_surj : Function.Surjective f) (M : FLModule R σ q)
    (h : IsFiniteLength R M.Carrier) :
    IsFiniteLength R₀ (M.restrictScalars f hf hσ).Carrier := by
  let up : Submodule R₀ (M.restrictScalars f hf hσ).Carrier → Submodule R M.Carrier := fun N =>
    { carrier := N.carrier
      add_mem' := fun ha hb => N.add_mem ha hb
      zero_mem' := N.zero_mem
      smul_mem' := fun c x hx => by
        obtain ⟨c₀, rfl⟩ := hf_surj c
        exact N.smul_mem c₀ hx }
  have hup : StrictMono up := fun N₁ N₂ hlt =>
    lt_of_le_of_ne (fun x hx => hlt.le hx)
      (fun heq => hlt.ne (SetLike.ext fun x => SetLike.ext_iff.mp heq x))
  obtain ⟨hN, hA⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp h
  have hN' : WellFoundedGT (Submodule R M.Carrier) := isNoetherian_iff.mp hN
  have hA' : WellFoundedLT (Submodule R M.Carrier) := hA
  exact isFiniteLength_iff_isNoetherian_isArtinian.mpr
    ⟨isNoetherian_iff.mpr hup.wellFoundedGT, hup.wellFoundedLT⟩

/-- A restriction of scalars along `f : R₀ →+* R` is killed by `q` when `q` vanishes in `R`. -/
lemma FLModule.restrictScalars_natCast_smul (f : R₀ →+* R)
    (hf : ∀ r : R₀, f (σ₀ r) = σ (f r)) (hσ : Function.Surjective σ) (hq : (q : R) = 0)
    (M : FLModule R σ q) (x : (M.restrictScalars f hf hσ).Carrier) :
    (q : R₀) • x = 0 := by
  rw [FLModule.restrictScalars_smul, map_natCast, hq]
  exact @zero_smul R M.Carrier _ _ _ x

/-- A level embedding of period targets along a map `f : R₀ →+* R` of coefficient rings: an
injective additive map from the target over `R` to the target over `R₀`, semilinear over `f`,
compatible with the filtrations (in both directions), the divided Frobenius operators and the
Galois action, whose image contains every element killed by `q`. The example is multiplication
by `p^n` from `A_cris / p` to `A_cris / p^{n+1}`. -/
structure FLPeriodTarget.LevelEmbedding (f : R₀ →+* R) (P₀ : FLPeriodTarget R₀ σ₀ q Γ)
    (P : FLPeriodTarget R σ q Γ) where
  toFun : P.Carrier →+ P₀.Carrier
  injective : Function.Injective toFun
  map_smul : ∀ (c : R₀) (y : P.Carrier), toFun (f c • y) = c • toFun y
  mem_range : ∀ z : P₀.Carrier, (q : R₀) • z = 0 → ∃ y, toFun y = z
  map_fil : ∀ (r : ℕ), r ≤ q - 1 → ∀ y : P.Carrier, y ∈ P.fil r → toFun y ∈ P₀.fil r
  fil_of_map : ∀ (r : ℕ), r ≤ q - 1 → ∀ y : P.Carrier, toFun y ∈ P₀.fil r → y ∈ P.fil r
  map_divFrob : ∀ (r : ℕ) (hr : r ≤ q - 1) (y : P.fil r),
    toFun (P.divFrob r hr y) = P₀.divFrob r hr ⟨toFun y.1, map_fil r hr y.1 y.2⟩
  map_galAct : ∀ (g : Γ) (y : P.Carrier), toFun (P.galAct g y) = P₀.galAct g (toFun y)

variable (f : R₀ →+* R) (hf : ∀ r : R₀, f (σ₀ r) = σ (f r)) (hσ : Function.Surjective σ)
  {P₀ : FLPeriodTarget R₀ σ₀ q Γ} {P : FLPeriodTarget R σ q Γ}
  (μ : FLPeriodTarget.LevelEmbedding f P₀ P)

/-- The map on realizations induced by a level embedding:
`T(M, P) → T(restriction of scalars of M, P₀)`. -/
def TcrisHom.pushRestrict (M : FLModule R σ q) :
    TcrisHom M P →+ TcrisHom (M.restrictScalars f hf hσ) P₀ where
  toFun t :=
    { toLinearMap :=
        { toFun := fun x => μ.toFun (t.toLinearMap x)
          map_add' := fun x y =>
            (congrArg μ.toFun (t.toLinearMap.map_add x y)).trans (map_add μ.toFun _ _)
          map_smul' := fun c x =>
            (congrArg μ.toFun (t.toLinearMap.map_smul (f c) x)).trans
              (μ.map_smul c (t.toLinearMap x)) }
      map_fil := fun r hr => by
        rintro _ ⟨x, hx, rfl⟩
        exact μ.map_fil r hr _ (t.map_fil r hr ⟨x, hx, rfl⟩)
      comm_divFrob := fun r hr x =>
        (congrArg μ.toFun (t.comm_divFrob r hr ⟨x.1, x.2⟩)).trans
          (μ.map_divFrob r hr ⟨t.toLinearMap x.1, t.map_fil r hr ⟨x.1, x.2, rfl⟩⟩) }
  map_zero' := by
    ext x
    exact map_zero μ.toFun
  map_add' := fun t₁ t₂ => by
    ext x
    exact map_add μ.toFun _ _

lemma TcrisHom.pushRestrict_apply (M : FLModule R σ q) (t : TcrisHom M P) (x : M.Carrier) :
    (TcrisHom.pushRestrict f hf hσ μ M t).toLinearMap x = μ.toFun (t.toLinearMap x) := rfl

lemma TcrisHom.pushRestrict_apply_eq_zero_iff (M : FLModule R σ q) (t : TcrisHom M P)
    (x : M.Carrier) :
    (TcrisHom.pushRestrict f hf hσ μ M t).toLinearMap x = 0 ↔ t.toLinearMap x = 0 := by
  rw [TcrisHom.pushRestrict_apply]
  constructor
  · intro h
    exact μ.injective (h.trans (map_zero μ.toFun).symm)
  · intro h
    rw [h, map_zero]

lemma TcrisHom.pushRestrict_galAction (M : FLModule R σ q) (g : Γ) (t : TcrisHom M P) :
    TcrisHom.pushRestrict f hf hσ μ M (TcrisHom.galAction M P g t) =
      TcrisHom.galAction (M.restrictScalars f hf hσ) P₀ g
        (TcrisHom.pushRestrict f hf hσ μ M t) := by
  ext x
  exact μ.map_galAct g _

lemma TcrisHom.pushRestrict_map {M N : FLModule R σ q} (u : FLModule.Hom M N)
    (t : TcrisHom N P) :
    TcrisHom.pushRestrict f hf hσ μ M (TcrisHom.map P u t) =
      TcrisHom.map P₀ (u.restrictScalars f hf hσ) (TcrisHom.pushRestrict f hf hσ μ N t) := by
  ext x
  rfl

/-- The map on realizations induced by a level embedding is bijective when `f` is surjective and
`q` vanishes in `R`: a realization of a restricted module takes values in the elements killed by
`q`, which lie in the image of the embedding. -/
theorem TcrisHom.pushRestrict_bijective (hf_surj : Function.Surjective f) (hq : (q : R) = 0)
    (M : FLModule R σ q) :
    Function.Bijective (TcrisHom.pushRestrict f hf hσ μ M) := by
  constructor
  · intro t₁ t₂ h
    ext x
    apply μ.injective
    exact congrArg (fun s : TcrisHom (M.restrictScalars f hf hσ) P₀ => s.toLinearMap x) h
  · intro s
    have hs₀ : ∀ x : (M.restrictScalars f hf hσ).Carrier,
        ∃ y : P.Carrier, μ.toFun y = s.toLinearMap x := by
      intro x
      apply μ.mem_range
      have h1 : s.toLinearMap ((q : R₀) • x) = (q : R₀) • s.toLinearMap x :=
        map_smul s.toLinearMap _ _
      rw [FLModule.restrictScalars_natCast_smul f hf hσ hq M x, map_zero] at h1
      exact h1.symm
    have hs : ∀ x : M.Carrier, ∃ y : P.Carrier, μ.toFun y = s.toLinearMap x := hs₀
    choose y hy using hs
    have hy_add : ∀ x₁ x₂ : M.Carrier, y (x₁ + x₂) = y x₁ + y x₂ := by
      intro x₁ x₂
      apply μ.injective
      rw [map_add, hy, hy, hy]
      exact map_add s.toLinearMap _ _
    have hy_smul : ∀ (c : R) (x : M.Carrier), y (c • x) = c • y x := by
      intro c x
      obtain ⟨c₀, rfl⟩ := hf_surj c
      apply μ.injective
      rw [μ.map_smul, hy, hy]
      exact s.toLinearMap.map_smul c₀ x
    have hy_fil : ∀ (r : ℕ), r ≤ q - 1 → ∀ x : M.Carrier, x ∈ M.fil r → y x ∈ P.fil r := by
      intro r hr x hx
      apply μ.fil_of_map r hr
      rw [hy]
      exact s.map_fil r hr ⟨x, hx, rfl⟩
    refine ⟨{ toLinearMap := { toFun := y, map_add' := hy_add, map_smul' := hy_smul }
              map_fil := fun r hr => by
                rintro _ ⟨x, hx, rfl⟩
                exact hy_fil r hr x hx
              comm_divFrob := fun r hr x => by
                apply μ.injective
                change μ.toFun (y (M.divFrob r x)) =
                  μ.toFun (P.divFrob r hr ⟨y x.1, hy_fil r hr x.1 x.2⟩)
                rw [hy, μ.map_divFrob r hr ⟨y x.1, hy_fil r hr x.1 x.2⟩]
                have h1 := s.comm_divFrob r hr ⟨x.1, x.2⟩
                refine h1.trans ?_
                exact congrArg (P₀.divFrob r hr) (Subtype.ext (hy x.1).symm) }, ?_⟩
    ext x
    exact hy x

/-- The map on realizations induced by a level embedding, as an additive equivalence. -/
def TcrisHom.pushRestrictEquiv (hf_surj : Function.Surjective f) (hq : (q : R) = 0)
    (M : FLModule R σ q) :
    TcrisHom M P ≃+ TcrisHom (M.restrictScalars f hf hσ) P₀ :=
  AddEquiv.ofBijective (TcrisHom.pushRestrict f hf hσ μ M)
    (TcrisHom.pushRestrict_bijective f hf hσ μ hf_surj hq M)

lemma TcrisHom.pushRestrictEquiv_apply (hf_surj : Function.Surjective f) (hq : (q : R) = 0)
    (M : FLModule R σ q) (t : TcrisHom M P) :
    TcrisHom.pushRestrictEquiv f hf hσ μ hf_surj hq M t = TcrisHom.pushRestrict f hf hσ μ M t :=
  rfl

lemma TcrisHom.pushRestrictEquiv_symm_galAction (hf_surj : Function.Surjective f)
    (hq : (q : R) = 0) (M : FLModule R σ q) (g : Γ)
    (s : TcrisHom (M.restrictScalars f hf hσ) P₀) :
    (TcrisHom.pushRestrictEquiv f hf hσ μ hf_surj hq M).symm
        (TcrisHom.galAction (M.restrictScalars f hf hσ) P₀ g s) =
      TcrisHom.galAction M P g ((TcrisHom.pushRestrictEquiv f hf hσ μ hf_surj hq M).symm s) := by
  apply (TcrisHom.pushRestrictEquiv f hf hσ μ hf_surj hq M).injective
  rw [AddEquiv.apply_symm_apply, TcrisHom.pushRestrictEquiv_apply,
    TcrisHom.pushRestrict_galAction, ← TcrisHom.pushRestrictEquiv_apply f hf hσ μ hf_surj hq,
    AddEquiv.apply_symm_apply]

include μ in
/-- Fullness passes from `R` to restrictions of scalars over `R₀`. -/
theorem TcrisHom.unram_isFullOn_restrictScalars (hf_surj : Function.Surjective f)
    (hq : (q : R) = 0) {M N : FLModule R σ q} (h : TcrisHom.UnramIsFullOn P M N) :
    TcrisHom.UnramIsFullOn P₀ (M.restrictScalars f hf hσ) (N.restrictScalars f hf hσ) := by
  intro α₀ hα₀
  let eM := TcrisHom.pushRestrictEquiv f hf hσ μ hf_surj hq M
  let eN := TcrisHom.pushRestrictEquiv f hf hσ μ hf_surj hq N
  let α : TcrisHom N P →+ TcrisHom M P :=
    (eM.symm.toAddMonoidHom.comp α₀).comp eN.toAddMonoidHom
  have hα : TcrisHom.UnramIsGaloisEquiv P α := by
    intro g t
    change eM.symm (α₀ (eN (TcrisHom.galAction N P g t))) =
      TcrisHom.galAction M P g (eM.symm (α₀ (eN t)))
    have h1 : eN (TcrisHom.galAction N P g t) =
        TcrisHom.galAction (N.restrictScalars f hf hσ) P₀ g (eN t) :=
      TcrisHom.pushRestrict_galAction f hf hσ μ N g t
    rw [h1, hα₀ g (eN t)]
    exact TcrisHom.pushRestrictEquiv_symm_galAction f hf hσ μ hf_surj hq M g _
  obtain ⟨u, hu⟩ := h α hα
  refine ⟨u.restrictScalars f hf hσ, AddMonoidHom.ext fun s => ?_⟩
  obtain ⟨t, rfl⟩ := eN.surjective s
  have h1 := TcrisHom.pushRestrict_map f hf hσ μ u t
  have h2 : TcrisHom.map P u t = eM.symm (α₀ (eN t)) := by
    rw [hu]
    rfl
  rw [h2] at h1
  exact h1.symm.trans (eM.apply_symm_apply _)

include μ in
/-- Splitting of extensions passes from `R` to restrictions of scalars over `R₀`, for extensions
whose middle term is killed by the kernel of `f`. -/
theorem TcrisHom.splits_of_ext1Injective_restrictScalars (hf_surj : Function.Surjective f)
    (hq : (q : R) = 0) {M N : FLModule.{u₁, v} R σ q} (h : TcrisHom.UnramExt1Injective P M N)
    {E₀ : FLModule.{u₀, v} R₀ σ₀ q}
    (S₀ : FLModule.StrictShortExact (N.restrictScalars f hf hσ) E₀ (M.restrictScalars f hf hσ))
    (hE₀ : ∀ r : R₀, f r = 0 → ∀ x : E₀.Carrier, r • x = 0)
    (hsplit : TcrisHom.UnramGaloisSplits P₀ S₀) : S₀.Splits := by
  obtain ⟨τ₀, hτ₀G, hτ₀sec⟩ := hsplit
  let E : FLModule R σ q := E₀.descend f hf hf_surj hE₀
  let eE : FLModule.Iso E₀ (E.restrictScalars f hf hσ) :=
    FLModule.descendIso f hf hf_surj hσ E₀ hE₀
  let homNE := FLModule.Hom.equivRestrictScalarsOfSurjective f hf hσ hf_surj N E
  let homEM := FLModule.Hom.equivRestrictScalarsOfSurjective f hf hσ hf_surj E M
  let ι₁ : FLModule.Hom N E := homNE.symm (FLModule.Hom.comp eE.hom S₀.ι)
  let π₁ : FLModule.Hom E M := homEM.symm (FLModule.Hom.comp S₀.π eE.inv)
  have hπ₁ : π₁.restrictScalars f hf hσ = FLModule.Hom.comp S₀.π eE.inv :=
    homEM.apply_symm_apply _
  let S : FLModule.StrictShortExact N E M :=
    { ι := ι₁
      π := π₁
      inj := fun a b hab => S₀.inj hab
      surj := fun y => S₀.surj y
      exact := by
        ext x
        exact SetLike.ext_iff.mp S₀.exact x
      strict_ι := fun i => by
        ext x
        exact SetLike.ext_iff.mp (S₀.strict_ι i) x
      strict_π := fun i => by
        ext x
        exact SetLike.ext_iff.mp (S₀.strict_π i) x }
  let eEpush := TcrisHom.pushRestrict f hf hσ μ E
  let eM := TcrisHom.pushRestrictEquiv f hf hσ μ hf_surj hq M
  let τ : TcrisHom E P →+ TcrisHom M P :=
    eM.symm.toAddMonoidHom.comp (τ₀.comp ((TcrisHom.map P₀ eE.hom).comp eEpush))
  have hτG : TcrisHom.UnramIsGaloisEquiv P τ := by
    intro g t
    change eM.symm (τ₀ (TcrisHom.map P₀ eE.hom (eEpush (TcrisHom.galAction E P g t)))) =
      TcrisHom.galAction M P g (eM.symm (τ₀ (TcrisHom.map P₀ eE.hom (eEpush t))))
    have h1 : eEpush (TcrisHom.galAction E P g t) =
        TcrisHom.galAction (E.restrictScalars f hf hσ) P₀ g (eEpush t) :=
      TcrisHom.pushRestrict_galAction f hf hσ μ E g t
    rw [h1, TcrisHom.map_galAction, hτ₀G]
    exact TcrisHom.pushRestrictEquiv_symm_galAction f hf hσ μ hf_surj hq M g _
  have hτsec : ∀ t : TcrisHom M P, τ (TcrisHom.map P S.π t) = t := by
    intro t
    change eM.symm (τ₀ (TcrisHom.map P₀ eE.hom (eEpush (TcrisHom.map P π₁ t)))) = t
    have h1 : eEpush (TcrisHom.map P π₁ t) =
        TcrisHom.map P₀ (π₁.restrictScalars f hf hσ) (eM t) :=
      TcrisHom.pushRestrict_map f hf hσ μ π₁ t
    have h2 : FLModule.Hom.comp (FLModule.Hom.comp S₀.π eE.inv) eE.hom = S₀.π :=
      FLModule.Hom.ext fun x => congrArg S₀.π.toLinearMap
        (congrArg (fun g : FLModule.Hom E₀ E₀ => g.toLinearMap x) eE.inv_hom)
    rw [h1, hπ₁, ← TcrisHom.map_comp, h2, hτ₀sec]
    exact eM.symm_apply_apply t
  obtain ⟨s, hs⟩ := h E S ⟨τ, hτG, hτsec⟩
  refine ⟨FLModule.Hom.comp eE.inv (s.restrictScalars f hf hσ), FLModule.Hom.ext fun x => ?_⟩
  have h3 := congrArg (fun g : FLModule.Hom M M => g.toLinearMap x) hs
  have h4 := congrArg (fun g : FLModule.Hom (E.restrictScalars f hf hσ)
    (M.restrictScalars f hf hσ) => g.toLinearMap (s.toLinearMap x)) hπ₁
  exact h4.symm.trans h3

include μ in
/-- The double-annihilator property passes from `R` to restrictions of scalars over `R₀`. -/
theorem TcrisHom.mem_of_doubleAnnihilator_restrictScalars (hf_surj : Function.Surjective f)
    (hq : (q : R) = 0) (M : FLModule R σ q)
    (hDA : ∀ W : AddSubgroup (TcrisHom M P),
      (∀ (g : Γ) (t : TcrisHom M P), t ∈ W → TcrisHom.galAction M P g t ∈ W) →
      ∀ t : TcrisHom M P,
        (∀ x : M.Carrier, (∀ w ∈ W, w.toLinearMap x = 0) → t.toLinearMap x = 0) → t ∈ W)
    (W₀ : AddSubgroup (TcrisHom (M.restrictScalars f hf hσ) P₀))
    (hW₀ : ∀ (g : Γ) (t : TcrisHom (M.restrictScalars f hf hσ) P₀), t ∈ W₀ →
      TcrisHom.galAction (M.restrictScalars f hf hσ) P₀ g t ∈ W₀)
    (t₀ : TcrisHom (M.restrictScalars f hf hσ) P₀)
    (ht₀ : ∀ x : (M.restrictScalars f hf hσ).Carrier,
      (∀ w ∈ W₀, w.toLinearMap x = 0) → t₀.toLinearMap x = 0) : t₀ ∈ W₀ := by
  let e := TcrisHom.pushRestrictEquiv f hf hσ μ hf_surj hq M
  let W : AddSubgroup (TcrisHom M P) := W₀.comap (TcrisHom.pushRestrict f hf hσ μ M)
  have hW : ∀ (g : Γ) (t : TcrisHom M P), t ∈ W → TcrisHom.galAction M P g t ∈ W := by
    intro g t ht
    change TcrisHom.pushRestrict f hf hσ μ M (TcrisHom.galAction M P g t) ∈ W₀
    rw [TcrisHom.pushRestrict_galAction]
    exact hW₀ g _ ht
  obtain ⟨t, rfl⟩ := e.surjective t₀
  have ht : t ∈ W := by
    refine hDA W hW t fun x hx => ?_
    have h1 : (TcrisHom.pushRestrict f hf hσ μ M t).toLinearMap x = 0 := by
      refine ht₀ x fun w₀ hw₀ => ?_
      obtain ⟨w, rfl⟩ := e.surjective w₀
      exact (TcrisHom.pushRestrict_apply_eq_zero_iff f hf hσ μ M w x).mpr (hx w hw₀)
    exact (TcrisHom.pushRestrict_apply_eq_zero_iff f hf hσ μ M t x).mp h1
  exact ht

end LevelEmbedding

/-! ## The reduction `W_{n+1}(k) → W_1(k)` -/

section WittProj

variable (k : Type*) [CommRing k]

/-- The reduction `W_{n+1}(k) → W_1(k)`. -/
def WittMod.projOne (n : ℕ) :
    @WittMod p ⟨hp.out⟩ k _ (n + 1) →+* @WittMod p ⟨hp.out⟩ k _ 1 :=
  haveI : Fact p.Prime := ⟨hp.out⟩
  Ideal.Quotient.lift (Ideal.span {(p : WittVector p k) ^ (n + 1)}) (WittMod.mk p k 1) (by
    intro a ha
    rcases Ideal.mem_span_singleton.mp ha with ⟨c, rfl⟩
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton.mpr
        ⟨(p : WittVector p k) ^ n * c, by rw [pow_one, _root_.pow_succ', mul_assoc]⟩))

lemma WittMod.projOne_mk (n : ℕ) (w : WittVector p k) :
    WittMod.projOne (p := p) k n (@WittMod.mk p ⟨hp.out⟩ k _ (n + 1) w) =
      @WittMod.mk p ⟨hp.out⟩ k _ 1 w := rfl

lemma WittMod.projOne_surjective (n : ℕ) :
    Function.Surjective (WittMod.projOne (p := p) k n) := by
  have : Fact p.Prime := ⟨hp.out⟩
  intro y
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨WittMod.mk p k (n + 1) w, WittMod.projOne_mk k n w⟩

lemma WittMod.projOne_frob [CharP k p] (n : ℕ) (c : @WittMod p ⟨hp.out⟩ k _ (n + 1)) :
    WittMod.projOne (p := p) k n (@WittMod.frob p ⟨hp.out⟩ k _ _ (n + 1) c) =
      @WittMod.frob p ⟨hp.out⟩ k _ _ 1 (WittMod.projOne (p := p) k n c) := by
  have : Fact p.Prime := ⟨hp.out⟩
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective c
  change WittMod.projOne (p := p) k n (WittMod.frob p k (n + 1) (WittMod.mk p k (n + 1) w)) =
    WittMod.frob p k 1 (WittMod.projOne (p := p) k n (WittMod.mk p k (n + 1) w))
  rw [WittMod.frob_mk, WittMod.projOne_mk, WittMod.projOne_mk, WittMod.frob_mk]

lemma WittMod.exists_eq_p_mul_of_projOne_eq_zero (n : ℕ)
    (c : @WittMod p ⟨hp.out⟩ k _ (n + 1)) (hc : WittMod.projOne (p := p) k n c = 0) :
    ∃ d : @WittMod p ⟨hp.out⟩ k _ (n + 1), c = (p : @WittMod p ⟨hp.out⟩ k _ (n + 1)) * d := by
  have : Fact p.Prime := ⟨hp.out⟩
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective c
  have hc' : WittMod.mk p k 1 w = 0 := (WittMod.projOne_mk k n w).symm.trans hc
  have hw : w ∈ Ideal.span {(p : WittVector p k) ^ 1} := Ideal.Quotient.eq_zero_iff_mem.mp hc'
  rcases Ideal.mem_span_singleton.mp hw with ⟨w', rfl⟩
  refine ⟨WittMod.mk p k (n + 1) w', ?_⟩
  rw [pow_one]
  change WittMod.mk p k (n + 1) ((p : WittVector p k) * w') = _
  rw [map_mul, map_natCast]

lemma WittMod.natCast_p_one_eq_zero : ((p : ℕ) : @WittMod p ⟨hp.out⟩ k _ 1) = 0 := by
  have : Fact p.Prime := ⟨hp.out⟩
  have h := WittMod.natCast_p_pow_eq_zero p k 1
  exact (congrArg (Nat.cast : ℕ → WittMod p k 1) (pow_one p)).symm.trans h

lemma WittMod.natCast_p_pow_succ_eq_zero (n : ℕ) :
    ((p : ℕ) : @WittMod p ⟨hp.out⟩ k _ (n + 1)) ^ (n + 1) = 0 := by
  have : Fact p.Prime := ⟨hp.out⟩
  have h := WittMod.natCast_p_pow_eq_zero p k (n + 1)
  exact (Nat.cast_pow p (n + 1)).symm.trans h

end WittProj

/-- Over a perfect field, every element of `W_{n+1}(k)` is a unit or a multiple of `p`. -/
lemma WittMod.isUnit_or_exists_eq_p_mul {k : Type*} [Field k] [CharP k p]
    (hperf : Function.Surjective (frobenius k p)) (n : ℕ)
    (c : @WittMod p ⟨hp.out⟩ k _ (n + 1)) :
    IsUnit c ∨
      ∃ d : @WittMod p ⟨hp.out⟩ k _ (n + 1), c = (p : @WittMod p ⟨hp.out⟩ k _ (n + 1)) * d := by
  have : Fact p.Prime := ⟨hp.out⟩
  by_cases h0 : WittMod.projOne (p := p) k n c = 0
  · exact Or.inr (WittMod.exists_eq_p_mul_of_projOne_eq_zero k n c h0)
  · left
    let e := WittMod.equivModOne p hperf
    have hk : IsUnit (e (WittMod.projOne (p := p) k n c)) :=
      isUnit_iff_ne_zero.mpr fun h => h0 (e.injective (h.trans (map_zero e).symm))
    obtain ⟨v, hv⟩ := hk.exists_right_inv
    obtain ⟨c', hc'⟩ := WittMod.projOne_surjective (p := p) k n (e.symm v)
    have h1 : WittMod.projOne (p := p) k n (c * c' - 1) = 0 := by
      rw [map_sub, map_mul, map_one, hc', sub_eq_zero]
      apply e.injective
      rw [map_mul, e.apply_symm_apply, hv, map_one]
    obtain ⟨d, hd⟩ := WittMod.exists_eq_p_mul_of_projOne_eq_zero k n _ h1
    have hnil : IsNilpotent ((p : WittMod p k (n + 1)) * d) :=
      ⟨n + 1, by rw [mul_pow, WittMod.natCast_p_pow_succ_eq_zero, zero_mul]⟩
    have hcc : c * c' = 1 + (p : WittMod p k (n + 1)) * d := by
      rw [← hd]
      ring
    have hu : IsUnit (c * c') := by
      rw [hcc]
      exact hnil.isUnit_one_add
    exact isUnit_of_mul_isUnit_left hu

/-! ## Two facts about `A_cris / p^{n+1}` -/

/-- An element of `A_cris / p^{n+1}` killed by `p` is a multiple of `p^n`. -/
lemma AcrisMod.exists_mulPow_eq_of_p_mul_eq_zero (n : ℕ) (z : AcrisMod (p := p) (n + 1))
    (hz : (p : AcrisMod (p := p) (n + 1)) * z = 0) :
    ∃ y : AcrisMod (p := p) 1, AcrisMod.mulPow (p := p) n y = z := by
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
  have h1 : AcrisMod.mk (p := p) (n + 1) ((p : Acris (p := p)) * b) = 0 := by
    rw [map_mul, map_natCast]
    exact hz
  rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h1) with ⟨c, hc⟩
  have hb : b = (p : Acris (p := p)) ^ n * c := by
    apply Acris.p_regular (p := p)
    show (p : Acris (p := p)) • b = (p : Acris (p := p)) • ((p : Acris (p := p)) ^ n * c)
    rw [smul_eq_mul, smul_eq_mul, hc, _root_.pow_succ', mul_assoc]
  refine ⟨AcrisMod.mk (p := p) 1 c, ?_⟩
  rw [AcrisMod.mulPow_mk, ← hb]
  rfl

/-- An element of `Fil^r (A_cris / p^{n+1})` killed by `p^n` is `p` times an element of
`Fil^r`, for `r ≤ p`. -/
lemma AcrisMod.exists_mem_fil_p_mul_eq (n r : ℕ) (hr : r ≤ p) {z : AcrisMod (p := p) (n + 1)}
    (hz : z ∈ AcrisMod.fil (p := p) (n + 1) r)
    (hpz : (p : AcrisMod (p := p) (n + 1)) ^ n * z = 0) :
    ∃ w ∈ AcrisMod.fil (p := p) (n + 1) r, (p : AcrisMod (p := p) (n + 1)) * w = z := by
  obtain ⟨a, ha, rfl⟩ := AcrisMod.exists_lift_mem_pdFil (n + 1) r hz
  have h1 : AcrisMod.mk (p := p) (n + 1) ((p : Acris (p := p)) ^ n * a) = 0 := by
    rw [map_mul, map_pow, map_natCast]
    exact hpz
  rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h1) with ⟨c, hc⟩
  have ha_eq : a = (p : Acris (p := p)) * c := by
    apply Acris.p_pow_regular (p := p) n
    show (p : Acris (p := p)) ^ n • a = (p : Acris (p := p)) ^ n • ((p : Acris (p := p)) * c)
    rw [smul_eq_mul, smul_eq_mul, hc, _root_.pow_succ, mul_assoc]
  have hc_mem : c ∈ Acris.pdFil (p := p) r := Acris.pdFil_p_saturated hr (ha_eq ▸ ha)
  refine ⟨AcrisMod.mk (p := p) (n + 1) c, Ideal.mem_map_of_mem _ hc_mem, ?_⟩
  rw [ha_eq, map_mul, map_natCast]

/-! ## Inflation from level one and its realization -/

section Inflate

variable {k : Type u} [Field k] [CharP k p]

/-- The scalar action of `W_m(k)` on the unramified period target, written out. -/
lemma AcrisModUnramTarget.smul_def (ι : k →+* OFlat (p := p)) (m : ℕ)
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p) (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (c : @WittMod p ⟨hp.out⟩ k _ m) (y : (AcrisModUnramTarget (p := p) ι m ψ hfix).Carrier) :
    c • y = @HMul.hMul (AcrisMod (p := p) m) (AcrisMod (p := p) m) (AcrisMod (p := p) m) instHMul
      (AcrisMod.ofWittMod (p := p) ι m c) y := rfl

/-- Inflation of a Fontaine–Laffaille module over `W_1(k)` to `W_{n+1}(k)`. -/
abbrev FLModule.inflOne (hperf : Function.Surjective (frobenius k p)) (n : ℕ)
    (X : FLModule.{u, v} (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p) :
    FLModule.{u, v} (@WittMod p ⟨hp.out⟩ k _ (n + 1)) (@WittMod.frob p ⟨hp.out⟩ k _ _ (n + 1)) p :=
  X.restrictScalars (WittMod.projOne (p := p) k n) (WittMod.projOne_frob (p := p) k n)
    (WittMod.frob_one_surjective (p := p) k hperf)

/-- An inflation is killed by `p`. -/
lemma FLModule.inflOne_p_smul (hperf : Function.Surjective (frobenius k p)) (n : ℕ)
    (X : FLModule.{u, v} (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p)
    (x : (X.inflOne hperf n).Carrier) :
    (p : @WittMod p ⟨hp.out⟩ k _ (n + 1)) • x = 0 := by
  have : Fact p.Prime := ⟨hp.out⟩
  exact FLModule.restrictScalars_natCast_smul (WittMod.projOne (p := p) k n)
    (WittMod.projOne_frob (p := p) k n) (WittMod.frob_one_surjective (p := p) k hperf)
    (WittMod.natCast_p_one_eq_zero k) X x

/-- An inflation of a finite-length module has finite length. -/
lemma FLModule.isFiniteLength_inflOne (hperf : Function.Surjective (frobenius k p)) (n : ℕ)
    (X : FLModule.{u, v} (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p)
    (hX : IsFiniteLength (@WittMod p ⟨hp.out⟩ k _ 1) X.Carrier) :
    IsFiniteLength (@WittMod p ⟨hp.out⟩ k _ (n + 1)) (X.inflOne hperf n).Carrier :=
  FLModule.isFiniteLength_restrictScalars (WittMod.projOne (p := p) k n)
    (WittMod.projOne_frob (p := p) k n) (WittMod.frob_one_surjective (p := p) k hperf)
    (WittMod.projOne_surjective (p := p) k n) X hX

/-- Every Fontaine–Laffaille module over `W_{n+1}(k)` killed by `p` is an inflation from
level one. -/
theorem FLModule.exists_iso_inflOne_of_p_torsion
    (hperf : Function.Surjective (frobenius k p)) (n : ℕ)
    (E : FLModule.{u, v} (@WittMod p ⟨hp.out⟩ k _ (n + 1))
      (@WittMod.frob p ⟨hp.out⟩ k _ _ (n + 1)) p)
    (hE : ∀ x : E.Carrier, (p : @WittMod p ⟨hp.out⟩ k _ (n + 1)) • x = 0) :
    ∃ X : FLModule.{u, v} (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p,
      Nonempty (FLModule.Iso E (X.inflOne hperf n)) ∧
      (IsFiniteLength (@WittMod p ⟨hp.out⟩ k _ (n + 1)) E.Carrier →
        IsFiniteLength (@WittMod p ⟨hp.out⟩ k _ 1) X.Carrier) := by
  have : Fact p.Prime := ⟨hp.out⟩
  have hker : ∀ r : WittMod p k (n + 1), WittMod.projOne (p := p) k n r = 0 →
      ∀ x : E.Carrier, r • x = 0 := by
    intro r hr x
    obtain ⟨d, rfl⟩ := WittMod.exists_eq_p_mul_of_projOne_eq_zero k n r hr
    rw [mul_comm, mul_smul, hE, smul_zero]
  refine ⟨E.descend (WittMod.projOne (p := p) k n) (WittMod.projOne_frob (p := p) k n)
    (WittMod.projOne_surjective (p := p) k n) hker,
    ⟨FLModule.descendIso _ _ _ (WittMod.frob_one_surjective (p := p) k hperf) E hker⟩, ?_⟩
  exact FLModule.isFiniteLength_descend _ _ _ E hker

variable (hperf : Function.Surjective (frobenius k p)) (ι : k →+* OFlat (p := p)) (n : ℕ)
  {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p) (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)

omit [CharP k p] in
/-- Multiplication by `p^n` commutes with the action of Witt vectors, in terms of the reduction
`W_{n+1}(k) → W_1(k)`. -/
lemma AcrisMod.mulPow_ofWittMod_projOne (c : @WittMod p ⟨hp.out⟩ k _ (n + 1))
    (x : AcrisMod (p := p) 1) :
    AcrisMod.mulPow (p := p) n
        (AcrisMod.ofWittMod (p := p) ι 1 (WittMod.projOne (p := p) k n c) * x) =
      AcrisMod.ofWittMod (p := p) ι (n + 1) c * AcrisMod.mulPow (p := p) n x := by
  have : Fact p.Prime := ⟨hp.out⟩
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective c
  exact AcrisMod.mulPow_ofWittMod ι n w x

/-- Multiplication by `p^n` is a level embedding of the unramified period target of level one
into the one of level `n + 1`, along the reduction `W_{n+1}(k) → W_1(k)`. -/
def AcrisModUnramTarget.levelEmbedding :
    FLPeriodTarget.LevelEmbedding (WittMod.projOne (p := p) k n)
      (AcrisModUnramTarget (p := p) ι (n + 1) ψ hfix)
      (AcrisModUnramTarget (p := p) ι 1 ψ hfix) where
  toFun := (AcrisMod.mulPow (p := p) n).toAddMonoidHom
  injective := AcrisMod.mulPow_injective n
  map_smul := fun c y => by
    rw [AcrisModUnramTarget.smul_def, AcrisModUnramTarget.smul_def]
    exact AcrisMod.mulPow_ofWittMod_projOne ι n c y
  mem_range := fun z hz => by
    rw [AcrisModUnramTarget.smul_def, map_natCast] at hz
    exact AcrisMod.exists_mulPow_eq_of_p_mul_eq_zero n z hz
  map_fil := fun r _ y hy => AcrisMod.mulPow_mem_fil n r hy
  fil_of_map := fun r hr y hy => AcrisMod.mem_fil_of_mulPow_mem_fil n r hr hy
  map_divFrob := fun r hr y => AcrisMod.mulPow_divFrob n r hr ⟨y.1, y.2⟩
  map_galAct := fun g y => AcrisMod.mulPow_galAct n (ψ g) y

end Inflate

end New.Congruences.FontaineLaffaille
