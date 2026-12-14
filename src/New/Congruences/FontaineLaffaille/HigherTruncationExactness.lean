/-
Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
-/
import New.Congruences.FontaineLaffaille.TruncationLevelChange

/-!
# Exactness of the unramified realization at every truncation level

Let `k` be a perfect field of characteristic `p`. For a strict short exact sequence
`0 → A → E → B → 0` of Fontaine–Laffaille modules over `W_m(k)`, `m ≥ 1`, with `B` of finite
length, every realization of `A` in `A_cris / p^m` extends to `E`
(`TcrisHom.map_surjective_unram_level`).

The level-one statement is not enough for this: an extension of a module killed by `p` by a
module that is not killed by `p` is not an extension of level-one objects, and the extension
problem for a realization has an obstruction that is an arbitrary family of semilinear maps into
`A_cris / p`. The proof here is the following.

* `exists_filtered_linear_extension`: a filtered linear map defined on a submodule with
  `p`-torsion quotient extends to a filtered linear map, when the target satisfies the divisibility
  property of `AcrisMod.exists_mem_fil_p_mul_eq`. No basis is chosen: the extension is built one
  element at a time, always adding an element of the deepest filtration step not yet contained in
  the domain.
* `TcrisHom.map_surjective_of_levelEmbedding`: when the quotient is a restriction of scalars along
  a level embedding, the failure of a filtered extension to commute with the divided Frobenius
  operators is a family of semilinear maps from the quotient to the image of the embedding. If
  every such family is a coboundary (`FLPeriodTarget.ObsSurj`), the extension can be corrected.
  This is stated for abstract coefficient rings; see the header of `TruncationLevelChange`.
* `AcrisModUnramTarget.obsSurj_one`: the coboundary property at level one, from the lemma
  `modPObsSurj_field_of_finite`.
* The general case follows by induction on the exponent of `B`, using its `p`-torsion submodule
  (`FLModule.exists_strictSubmodule_p_torsion`).

Nonvanishing and faithfulness at every level follow
(`TcrisHom.nontrivial_unram_level`, `TcrisHom.map_injective_unram_level`).
-/

noncomputable section

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1200000

namespace New.Congruences.FontaineLaffaille

open New New.Period New.Variety Ideal Submodule Nat TensorProduct

open private modPObsSurj_field_of_finite
  from New.Congruences.FontaineLaffaille.O3UnramifiedRealization

open private module_finite_of_isFiniteLength_wittModOne
  from New.Congruences.FontaineLaffaille.O1UnconditionalExt1

universe u v w

variable {p : ℕ} [hp : ThePrime p]

/-! ## Filtered extension across a `p`-torsion quotient -/

/-- **Filtered extension across a torsion quotient.** Let `R` be a ring in which every element is
a unit or a multiple of `ϖ`, with `ϖ ^ (n + 1) = 0`. Let `E` and `Q` be filtered `R`-modules,
`A ≤ E` a submodule with `ϖ • E ≤ A` and Noetherian quotient, and suppose that every element of
`G i` killed by `ϖ ^ n` is `ϖ` times an element of `G i`. Then a linear map `A → Q` that respects
the filtrations extends to a linear map `E → Q` that respects the filtrations. -/
theorem exists_filtered_linear_extension
    {R : Type*} [CommRing R] {E Q : Type*} [AddCommGroup E] [Module R E]
    [AddCommGroup Q] [Module R Q]
    (ϖ : R) (n : ℕ) (hϖ : ϖ ^ (n + 1) = 0)
    (hloc : ∀ c : R, IsUnit c ∨ ∃ d : R, c = ϖ * d)
    (N : ℕ) (F : ℕ → Submodule R E) (hF_anti : Antitone F) (hF0 : F 0 = ⊤) (hFN : F N = ⊥)
    (G : ℕ → Submodule R Q) (hG_anti : Antitone G)
    (hdiv : ∀ i, i ≤ N → ∀ z ∈ G i, ϖ ^ n • z = 0 → ∃ w ∈ G i, ϖ • w = z)
    (A : Submodule R E) [IsNoetherian R (E ⧸ A)] (hA : ∀ e : E, ϖ • e ∈ A)
    (t : A →ₗ[R] Q) (ht : ∀ i, i ≤ N → ∀ a : A, a.1 ∈ F i → t a ∈ G i) :
    ∃ x : E →ₗ[R] Q, (∀ a : A, x a.1 = t a) ∧ ∀ i, i ≤ N → ∀ e ∈ F i, x e ∈ G i := by
  classical
  have key : ∀ (J : Submodule R (E ⧸ A)) (f : E →ₗ.[R] Q), A ≤ f.domain →
      f.domain.map A.mkQ = J →
      (∀ i, i ≤ N → ∀ z : f.domain, z.1 ∈ F i → f z ∈ G i) →
      ∃ x : E →ₗ[R] Q, (∀ z : f.domain, x z.1 = f z) ∧ ∀ i, i ≤ N → ∀ e ∈ F i, x e ∈ G i := by
    intro J
    refine IsNoetherian.induction (P := fun J => ∀ f : E →ₗ.[R] Q, A ≤ f.domain →
      f.domain.map A.mkQ = J → (∀ i, i ≤ N → ∀ z : f.domain, z.1 ∈ F i → f z ∈ G i) →
      ∃ x : E →ₗ[R] Q, (∀ z : f.domain, x z.1 = f z) ∧
        ∀ i, i ≤ N → ∀ e ∈ F i, x e ∈ G i) ?_ J
    intro J ih f hAf hfJ hfil
    by_cases htop : f.domain = ⊤
    · -- the partial map is total
      have hmem : ∀ e : E, e ∈ f.domain := fun e => by rw [htop]; trivial
      refine ⟨f.toFun.comp (LinearMap.codRestrict f.domain LinearMap.id hmem), ?_, ?_⟩
      · intro z
        exact congrArg f.toFun (Subtype.ext rfl)
      · intro i hi e he
        exact hfil i hi ⟨e, hmem e⟩ he
    · -- extend by one element of the deepest filtration step not contained in the domain
      have hex : ∃ j, F j ≤ f.domain := ⟨N, by rw [hFN]; exact bot_le⟩
      obtain ⟨j, hjN, hj, hjmin⟩ : ∃ j, j ≤ N ∧ F j ≤ f.domain ∧
          ∀ j' < j, ¬ F j' ≤ f.domain :=
        ⟨Nat.find hex, Nat.find_min' hex (by rw [hFN]; exact bot_le), Nat.find_spec hex,
          fun j' h => Nat.find_min hex h⟩
      rcases j with _ | r
      · exact absurd (eq_top_iff.mpr (hF0 ▸ hj)) htop
      obtain ⟨e, heF, heI⟩ := IsConcreteLE.not_le_iff_exists.mp (hjmin r (Nat.lt_succ_self r))
      have hrN : r ≤ N := Nat.le_of_succ_le hjN
      have hpe : ϖ • e ∈ f.domain := hAf (hA e)
      have hnonunit : ∀ c : R, c • e ∈ f.domain → ∃ d, c = ϖ * d := by
        intro c hc
        rcases hloc c with hu | hd
        · exfalso
          apply heI
          obtain ⟨u, rfl⟩ := hu
          have h1 := f.domain.smul_mem (↑u⁻¹ : R) hc
          rwa [smul_smul, Units.inv_mul, one_smul] at h1
        · exact hd
      have hz_fil : f ⟨ϖ • e, hpe⟩ ∈ G r :=
        hfil r hrN ⟨ϖ • e, hpe⟩ ((F r).smul_mem ϖ heF)
      have hz_tors : ϖ ^ n • f ⟨ϖ • e, hpe⟩ = 0 := by
        rw [← f.map_smul]
        have h0 : ϖ ^ n • (⟨ϖ • e, hpe⟩ : f.domain) = 0 := Subtype.ext (by
          change ϖ ^ n • ϖ • e = 0
          rw [smul_smul, ← _root_.pow_succ, hϖ, zero_smul])
        rw [h0, f.map_zero]
      obtain ⟨xe, hxeG, hxe⟩ := hdiv r hrN _ hz_fil hz_tors
      have hval : ∀ (d : R) (hmem : (ϖ * d) • e ∈ f.domain),
          f ⟨(ϖ * d) • e, hmem⟩ = (ϖ * d) • xe := by
        intro d hmem
        have h1 : (⟨(ϖ * d) • e, hmem⟩ : f.domain) = d • ⟨ϖ • e, hpe⟩ := Subtype.ext (by
          change (ϖ * d) • e = d • ϖ • e
          rw [smul_smul, mul_comm])
        rw [h1, f.map_smul, ← hxe, smul_smul, mul_comm]
      have H : ∀ c : R, c • e = 0 → (RingHom.id R) c • xe = 0 := by
        intro c hc
        have hmem : c • e ∈ f.domain := by rw [hc]; exact f.domain.zero_mem
        obtain ⟨d, rfl⟩ := hnonunit c hmem
        have h0 : (⟨(ϖ * d) • e, hmem⟩ : f.domain) = 0 := Subtype.ext hc
        change (ϖ * d) • xe = 0
        rw [← hval d hmem, h0, f.map_zero]
      let g : E →ₗ.[R] Q := LinearPMap.mkSpanSingleton' e xe H
      have hg_apply : ∀ (c : R) (h : c • e ∈ g.domain), g ⟨c • e, h⟩ = c • xe := fun c h =>
        LinearPMap.mkSpanSingleton'_apply e xe H c h
      have hcompat : ∀ (x : f.domain) (y : g.domain), (x : E) = y → f x = g y := by
        intro x y hxy
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp y.2
        have hmem : c • e ∈ f.domain := by rw [hc, ← hxy]; exact x.2
        obtain ⟨d, rfl⟩ := hnonunit c hmem
        have hx : x = ⟨(ϖ * d) • e, hmem⟩ := Subtype.ext (hxy.trans hc.symm)
        have hy : y = ⟨(ϖ * d) • e, Submodule.mem_span_singleton.mpr ⟨_, rfl⟩⟩ :=
          Subtype.ext hc.symm
        rw [hx, hy, hval d hmem]
        exact (hg_apply (ϖ * d) _).symm
      let f' : E →ₗ.[R] Q := f.sup g hcompat
      have hle : f ≤ f' := LinearPMap.left_le_sup f g hcompat
      have he_mem : e ∈ f'.domain :=
        Submodule.mem_sup_right (Submodule.mem_span_singleton_self e)
      have hJlt : J < f'.domain.map A.mkQ := by
        rw [← hfJ]
        refine lt_of_le_of_ne (Submodule.map_mono hle.1) ?_
        intro heq
        apply heI
        have h1 : A.mkQ e ∈ f.domain.map A.mkQ := by
          rw [heq]
          exact ⟨e, he_mem, rfl⟩
        obtain ⟨e₀, he₀, he₀e⟩ := h1
        have h2 : e₀ - e ∈ A := by
          rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero]
          exact he₀e
        have h3 : e = e₀ - (e₀ - e) := by abel
        rw [h3]
        exact f.domain.sub_mem he₀ (hAf h2)
      have hfil' : ∀ i, i ≤ N → ∀ z : f'.domain, z.1 ∈ F i → f' z ∈ G i := by
        intro i hi z hz
        by_cases hir : i ≤ r
        · obtain ⟨x, hx, y, hy, hxy⟩ :=
            Submodule.mem_sup.mp (show z.1 ∈ f.domain ⊔ g.domain from z.2)
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
          have hyF : c • e ∈ F i := (F i).smul_mem c (hF_anti hir heF)
          have hxF : x ∈ F i := by
            have h3 : x = z.1 - c • e := by rw [← hxy]; abel
            rw [h3]
            exact (F i).sub_mem hz hyF
          have h4 : f' z = f ⟨x, hx⟩ + g ⟨c • e, hy⟩ :=
            LinearPMap.sup_apply hcompat ⟨x, hx⟩ ⟨c • e, hy⟩ z hxy
          rw [h4, hg_apply]
          exact (G i).add_mem (hfil i hi ⟨x, hx⟩ hxF) ((G i).smul_mem c (hG_anti hir hxeG))
        · have hzdom : z.1 ∈ f.domain :=
            hj (hF_anti (Nat.succ_le_of_lt (Nat.lt_of_not_le hir)) hz)
          have h5 : f ⟨z.1, hzdom⟩ = f' z := hle.2 (x := ⟨z.1, hzdom⟩) (y := z) rfl
          rw [← h5]
          exact hfil i hi ⟨z.1, hzdom⟩ hz
      obtain ⟨x, hx, hxfil⟩ := ih _ hJlt f' (hAf.trans hle.1) rfl hfil'
      refine ⟨x, fun z => ?_, hxfil⟩
      rw [hx ⟨z.1, hle.1 z.2⟩]
      exact (hle.2 (x := z) (y := ⟨z.1, hle.1 z.2⟩) rfl).symm
  obtain ⟨x, hx, hxfil⟩ := key _ ⟨A, t⟩ le_rfl rfl (fun i hi z hz => ht i hi z hz)
  exact ⟨x, hx, hxfil⟩

/-! ## The short exact sequence on the preimage of a strict submodule -/

/-- For a strict short exact sequence `0 → M₁ → M → M₂ → 0` and a strict submodule `K₂` of `M₂`,
the sequence `0 → M₁ → π⁻¹(K₂) → K₂ → 0` is strict short exact. -/
def FLModule.StrictSubmodule.comapStrictShortExact {R : Type*} [CommRing R] {σ : R →+* R}
    {q : ℕ} {M₁ M M₂ : FLModule R σ q} (S : FLModule.StrictShortExact M₁ M M₂)
    (K₂ : FLModule.StrictSubmodule M₂) :
    FLModule.StrictShortExact M₁ (K₂.comapStrict S).toFLModule K₂.toFLModule :=
  have hι_mem : ∀ a : M₁.Carrier, S.ι.toLinearMap a ∈ (K₂.comapStrict S).carrier := fun a => by
    change S.π.toLinearMap (S.ι.toLinearMap a) ∈ K₂.carrier
    rw [LinearMap.mem_ker.mp (S.exact ▸ ⟨a, rfl⟩)]
    exact K₂.carrier.zero_mem
  { ι :=
      { toLinearMap :=
          { toFun := fun a => ⟨S.ι.toLinearMap a, hι_mem a⟩
            map_add' := fun a₁ a₂ => Subtype.ext (map_add S.ι.toLinearMap a₁ a₂)
            map_smul' := fun r a => Subtype.ext (map_smul S.ι.toLinearMap r a) }
        map_fil := fun i => by rintro _ ⟨a, ha, rfl⟩; exact S.ι.map_fil i ⟨a, ha, rfl⟩
        comm_divFrob := fun i x => Subtype.ext (S.ι.comm_divFrob i x) }
    π :=
      { toLinearMap :=
          { toFun := fun z => ⟨S.π.toLinearMap z.1, z.2⟩
            map_add' := fun z₁ z₂ => Subtype.ext (map_add S.π.toLinearMap z₁.1 z₂.1)
            map_smul' := fun r z => Subtype.ext (map_smul S.π.toLinearMap r z.1) }
        map_fil := fun i => by rintro _ ⟨z, hz, rfl⟩; exact S.π.map_fil i ⟨z.1, hz, rfl⟩
        comm_divFrob := fun i z => Subtype.ext (S.π.comm_divFrob i ⟨z.1.1, z.2⟩) }
    inj := fun a₁ a₂ h => S.inj (congrArg Subtype.val h)
    surj := fun ⟨y, hy⟩ => by
      obtain ⟨m, rfl⟩ := S.surj y
      exact ⟨⟨m, hy⟩, Subtype.ext rfl⟩
    exact := by
      ext ⟨m, hm⟩
      constructor
      · rintro ⟨a, ha⟩
        have h1 : S.ι.toLinearMap a = m := congrArg Subtype.val ha
        apply Subtype.ext
        change S.π.toLinearMap m = 0
        rw [← h1]
        exact LinearMap.mem_ker.mp (S.exact ▸ ⟨a, rfl⟩)
      · intro hker
        have h0 : S.π.toLinearMap m = 0 := congrArg Subtype.val hker
        rcases (S.exact.symm ▸ LinearMap.mem_ker.mpr h0 :
          m ∈ LinearMap.range S.ι.toLinearMap) with ⟨a, ha⟩
        exact ⟨a, Subtype.ext ha⟩
    strict_ι := fun i => by
      ext ⟨m, hm⟩
      constructor
      · rintro ⟨a, ha, hma⟩
        have hval : S.ι.toLinearMap a = m := congrArg Subtype.val hma
        refine ⟨?_, ⟨a, hma⟩⟩
        change m ∈ M.fil i
        rw [← hval]
        exact S.ι.map_fil i ⟨a, ha, rfl⟩
      · rintro ⟨hmF, ⟨a, hma⟩⟩
        have hval : S.ι.toLinearMap a = m := congrArg Subtype.val hma
        have h1 : S.ι.toLinearMap a ∈ M.fil i ⊓ LinearMap.range S.ι.toLinearMap :=
          ⟨by rw [hval]; exact hmF, ⟨a, rfl⟩⟩
        rw [← S.strict_ι i] at h1
        rcases h1 with ⟨a', ha'F, ha'eq⟩
        exact ⟨a, S.inj ha'eq ▸ ha'F, hma⟩
    strict_π := fun i => by
      ext ⟨y, hy⟩
      constructor
      · rintro ⟨⟨m, hm⟩, hmF, hmy⟩
        have hval : S.π.toLinearMap m = y := congrArg Subtype.val hmy
        change y ∈ M₂.fil i
        rw [← hval]
        exact S.π.map_fil i ⟨m, hmF, rfl⟩
      · intro hyF
        have hy' : y ∈ Submodule.map S.π.toLinearMap (M.fil i) := by
          rw [S.strict_π i]
          exact hyF
        rcases hy' with ⟨m, hmF, rfl⟩
        exact ⟨⟨m, hy⟩, hmF, Subtype.ext rfl⟩ }

/-! ## Exactness across a quotient that comes from a level embedding -/

section GenericExactness

universe u₀ u₁

variable {R₀ : Type u₀} {R : Type u₁} [CommRing R₀] [CommRing R]
  {σ₀ : R₀ →+* R₀} {σ : R →+* R} {q : ℕ} {Γ : Type*} [Group Γ]

/-- **Obstruction surjectivity.** Every family of semilinear maps `c_i : Fil^i B → P`,
`i < q - 1`, with `c_i` vanishing on `Fil^{i+1} B`, is of the form
`x ↦ φ_i (y x) - y (φ_i x)` for a filtered linear map `y : B → P`. -/
def FLPeriodTarget.ObsSurj (P : FLPeriodTarget R σ q Γ) (B : FLModule R σ q) : Prop :=
  ∀ (c : ∀ i : Fin (q - 1), B.fil i.1 →ₛₗ[σ] P.Carrier),
    (∀ (i : Fin (q - 1)) (x : B.Carrier) (hx : x ∈ B.fil (i.1 + 1)),
      c i ⟨x, B.fil_antitone (Nat.le_succ i.1) hx⟩ = 0) →
    ∃ y : B.Carrier →ₗ[R] P.Carrier,
      (∀ (i : ℕ), i ≤ q - 1 → ∀ x : B.Carrier, x ∈ B.fil i → y x ∈ P.fil i) ∧
      (∀ (i : Fin (q - 1)) (x : B.fil i.1) (hyx : y x.1 ∈ P.fil i.1),
        P.divFrob i.1 (Nat.le_of_lt i.2) ⟨y x.1, hyx⟩ - y (B.divFrob i.1 x) = c i x)

set_option maxHeartbeats 4000000 in
/-- **Exactness across a quotient of lower level.** Let `f : R₀ → R` be a surjection of
coefficient rings in which every element of `R₀` is a unit or a multiple of `q`, with
`q ^ (n + 1) = 0` in `R₀` and `q = 0` in `R`, and let `μ` be a level embedding of period targets
along `f`. For a strict short exact sequence `0 → A → E → B → 0` over `R₀` whose quotient is the
restriction of scalars of a module over `R` with the obstruction surjectivity property, every
realization of `A` extends to `E`. -/
theorem TcrisHom.map_surjective_of_levelEmbedding
    (f : R₀ →+* R) (hf : ∀ r : R₀, f (σ₀ r) = σ (f r)) (hσ : Function.Surjective σ)
    {P₀ : FLPeriodTarget R₀ σ₀ q Γ} {P : FLPeriodTarget R σ q Γ}
    (μ : FLPeriodTarget.LevelEmbedding f P₀ P)
    (hf_surj : Function.Surjective f) (hq : (q : R) = 0)
    (n : ℕ) (hqn : (q : R₀) ^ (n + 1) = 0)
    (hloc : ∀ c : R₀, IsUnit c ∨ ∃ d : R₀, c = (q : R₀) * d)
    (hdiv : ∀ i, i ≤ q - 1 → ∀ z ∈ P₀.fil i, (q : R₀) ^ n • z = 0 →
      ∃ w ∈ P₀.fil i, (q : R₀) • w = z)
    {A E : FLModule.{u₀, v} R₀ σ₀ q} {B : FLModule.{u₁, v} R σ q}
    (hB_noeth : IsNoetherian R₀ (B.restrictScalars f hf hσ).Carrier)
    (hobs : P.ObsSurj B)
    (S : FLModule.StrictShortExact A E (B.restrictScalars f hf hσ)) :
    Function.Surjective (TcrisHom.map P₀ S.ι) := by
  intro t
  -- Step (a): a filtered linear extension.
  have hπq : ∀ e : E.Carrier, S.π.toLinearMap ((q : R₀) • e) = 0 := by
    intro e
    rw [map_smul]
    exact FLModule.restrictScalars_natCast_smul f hf hσ hq B _
  have hqE : ∀ e : E.Carrier, (q : R₀) • e ∈ LinearMap.range S.ι.toLinearMap := by
    intro e
    rw [S.exact]
    exact LinearMap.mem_ker.mpr (hπq e)
  have hNoeth : IsNoetherian R₀ (E.Carrier ⧸ LinearMap.range S.ι.toLinearMap) := by
    rw [S.exact]
    exact isNoetherian_of_linearEquiv (S.π.toLinearMap.quotKerEquivOfSurjective S.surj).symm
  let eι := LinearEquiv.ofInjective S.ι.toLinearMap S.inj
  have heι : ∀ a : A.Carrier, eι.symm ⟨S.ι.toLinearMap a, ⟨a, rfl⟩⟩ = a :=
    fun a => eι.symm_apply_apply a
  let t' : LinearMap.range S.ι.toLinearMap →ₗ[R₀] P₀.Carrier :=
    t.toLinearMap.comp eι.symm.toLinearMap
  have ht'_apply : ∀ a : A.Carrier, t' ⟨S.ι.toLinearMap a, ⟨a, rfl⟩⟩ = t.toLinearMap a :=
    fun a => congrArg t.toLinearMap (heι a)
  have hmem_ι : ∀ (i : ℕ) (e : E.Carrier), e ∈ E.fil i → S.π.toLinearMap e = 0 →
      ∃ a : A.fil i, S.ι.toLinearMap a.1 = e := by
    intro i e he hπe
    have h1 : e ∈ E.fil i ⊓ LinearMap.range S.ι.toLinearMap :=
      ⟨he, by rw [S.exact]; exact LinearMap.mem_ker.mpr hπe⟩
    rw [← S.strict_ι i] at h1
    obtain ⟨a, ha, rfl⟩ := h1
    exact ⟨⟨a, ha⟩, rfl⟩
  have ht' : ∀ i, i ≤ q - 1 → ∀ a' : LinearMap.range S.ι.toLinearMap, a'.1 ∈ E.fil i →
      t' a' ∈ P₀.fil i := by
    intro i hi a' ha'
    have hπa' : S.π.toLinearMap a'.1 = 0 := LinearMap.mem_ker.mp (S.exact ▸ a'.2)
    obtain ⟨a, haa'⟩ := hmem_ι i a'.1 ha' hπa'
    have h2 : a' = ⟨S.ι.toLinearMap a.1, ⟨a.1, rfl⟩⟩ := Subtype.ext haa'.symm
    rw [h2, ht'_apply]
    exact t.map_fil i hi ⟨a.1, a.2, rfl⟩
  obtain ⟨x0, hx0A, hx0fil⟩ := exists_filtered_linear_extension
    (q : R₀) n hqn hloc (q - 1) E.fil E.fil_antitone E.fil_zero E.fil_top
    P₀.fil P₀.fil_antitone hdiv (LinearMap.range S.ι.toLinearMap) hqE t' ht'
  have hx0ι : ∀ a : A.Carrier, x0 (S.ι.toLinearMap a) = t.toLinearMap a := fun a =>
    (hx0A ⟨S.ι.toLinearMap a, ⟨a, rfl⟩⟩).trans (ht'_apply a)
  -- Step (b): the defect of the extension with respect to the divided Frobenius operators.
  let D : ∀ (i : ℕ) (hi : i ≤ q - 1), E.fil i →ₛₗ[σ₀] P₀.Carrier :=
    fun i hi => (P₀.divFrob i hi).comp (x0.restrict (hx0fil i hi)) - x0.comp (E.divFrob i)
  have hD_def : ∀ (i : ℕ) (hi : i ≤ q - 1) (e : E.fil i),
      D i hi e = P₀.divFrob i hi ⟨x0 e.1, hx0fil i hi e.1 e.2⟩ - x0 (E.divFrob i e) :=
    fun _ _ _ => rfl
  have hD_ι : ∀ (i : ℕ) (hi : i ≤ q - 1) (a : A.fil i),
      D i hi ⟨S.ι.toLinearMap a.1, S.ι.map_fil i ⟨a.1, a.2, rfl⟩⟩ = 0 := by
    intro i hi a
    have h1 := S.ι.comm_divFrob i a
    have h2 := t.comm_divFrob i hi a
    have h3 : x0 (E.divFrob i ⟨S.ι.toLinearMap a.1, S.ι.map_fil i ⟨a.1, a.2, rfl⟩⟩) =
        P₀.divFrob i hi ⟨t.toLinearMap a.1, t.map_fil i hi ⟨a.1, a.2, rfl⟩⟩ :=
      ((congrArg x0 h1.symm).trans (hx0ι _)).trans h2
    have h4 : (⟨x0 (S.ι.toLinearMap a.1),
          hx0fil i hi _ (S.ι.map_fil i ⟨a.1, a.2, rfl⟩)⟩ : P₀.fil i) =
        ⟨t.toLinearMap a.1, t.map_fil i hi ⟨a.1, a.2, rfl⟩⟩ := Subtype.ext (hx0ι a.1)
    exact (hD_def i hi _).trans
      (sub_eq_zero.mpr ((congrArg (P₀.divFrob i hi) h4).trans h3.symm))
  have hD_ker : ∀ (i : ℕ) (hi : i ≤ q - 1) (e : E.fil i), S.π.toLinearMap e.1 = 0 →
      D i hi e = 0 := by
    intro i hi e he
    obtain ⟨a, ha⟩ := hmem_ι i e.1 e.2 he
    have h1 : e = ⟨S.ι.toLinearMap a.1, S.ι.map_fil i ⟨a.1, a.2, rfl⟩⟩ := Subtype.ext ha.symm
    rw [h1]
    exact hD_ι i hi a
  have hD_q : ∀ (i : ℕ) (hi : i ≤ q - 1) (e : E.fil i), (q : R₀) • D i hi e = 0 := by
    intro i hi e
    have h1 : D i hi ((q : R₀) • e) = σ₀ (q : R₀) • D i hi e := (D i hi).map_smulₛₗ _ e
    rw [map_natCast] at h1
    have h2 : D i hi ((q : R₀) • e) = 0 := hD_ker i hi _ (hπq e.1)
    exact h1.symm.trans h2
  have hD_succ : ∀ (i : ℕ) (hi : i + 1 ≤ q - 1) (e : E.Carrier) (he : e ∈ E.fil (i + 1)),
      D i (Nat.le_of_succ_le hi) ⟨e, E.fil_antitone (Nat.le_succ i) he⟩ = 0 := by
    intro i hi e he
    have h1 : P₀.divFrob i (Nat.le_of_succ_le hi)
          ⟨x0 e, hx0fil i (Nat.le_of_succ_le hi) e (E.fil_antitone (Nat.le_succ i) he)⟩ =
        q • P₀.divFrob (i + 1) hi ⟨x0 e, hx0fil (i + 1) hi e he⟩ :=
      P₀.divFrob_succ i hi ⟨x0 e, hx0fil (i + 1) hi e he⟩
    have h2 : E.divFrob i ⟨e, E.fil_antitone (Nat.le_succ i) he⟩ =
        q • E.divFrob (i + 1) ⟨e, he⟩ := E.divFrob_succ i ⟨e, he⟩
    have h3 : D i (Nat.le_of_succ_le hi) ⟨e, E.fil_antitone (Nat.le_succ i) he⟩ =
        q • D (i + 1) hi ⟨e, he⟩ := by
      have e1 := hD_def i (Nat.le_of_succ_le hi) ⟨e, E.fil_antitone (Nat.le_succ i) he⟩
      have e2 := hD_def (i + 1) hi ⟨e, he⟩
      rw [e1, e2, nsmul_sub, ← map_nsmul x0, ← h2]
      exact congrArg (fun z => z - x0 (E.divFrob i ⟨e, E.fil_antitone (Nat.le_succ i) he⟩)) h1
    rw [h3, ← Nat.cast_smul_eq_nsmul R₀]
    exact hD_q (i + 1) hi ⟨e, he⟩
  -- Step (c): the defect as a family of semilinear maps on the quotient.
  have hlift : ∀ (i : ℕ) (b : B.Carrier), b ∈ B.fil i →
      ∃ e : E.fil i, S.π.toLinearMap e.1 = b := by
    intro i b hb
    have h1 : b ∈ Submodule.map S.π.toLinearMap (E.fil i) := by
      rw [S.strict_π i]
      exact hb
    obtain ⟨e, he, rfl⟩ := h1
    exact ⟨⟨e, he⟩, rfl⟩
  have hc_ex : ∀ (i : ℕ) (hi : i ≤ q - 1) (b : B.Carrier), b ∈ B.fil i →
      ∃ y : P.Carrier, ∀ e : E.fil i, S.π.toLinearMap e.1 = b → μ.toFun y = D i hi e := by
    intro i hi b hb
    obtain ⟨e₀, he₀⟩ := hlift i b hb
    obtain ⟨y, hy⟩ := μ.mem_range _ (hD_q i hi e₀)
    refine ⟨y, fun e he => ?_⟩
    have h0 : S.π.toLinearMap (e - e₀).1 = 0 :=
      (map_sub S.π.toLinearMap e.1 e₀.1).trans (sub_eq_zero.mpr (he.trans he₀.symm))
    have h1 : D i hi (e - e₀) = 0 := hD_ker i hi _ h0
    rw [map_sub, sub_eq_zero] at h1
    rw [hy, h1]
  choose cf hcf using hc_ex
  let c : ∀ i : Fin (q - 1), B.fil i.1 →ₛₗ[σ] P.Carrier := fun i =>
    { toFun := fun b => cf i.1 (Nat.le_of_lt i.2) b.1 b.2
      map_add' := fun b₁ b₂ => by
        obtain ⟨e₁, he₁⟩ := hlift i.1 b₁.1 b₁.2
        obtain ⟨e₂, he₂⟩ := hlift i.1 b₂.1 b₂.2
        have he₁₂ : S.π.toLinearMap (e₁ + e₂).1 = (b₁ + b₂).1 :=
          (map_add S.π.toLinearMap e₁.1 e₂.1).trans (congrArg₂ (· + ·) he₁ he₂)
        apply μ.injective
        change μ.toFun (cf i.1 (Nat.le_of_lt i.2) (b₁ + b₂).1 (b₁ + b₂).2) =
          μ.toFun (cf i.1 (Nat.le_of_lt i.2) b₁.1 b₁.2 + cf i.1 (Nat.le_of_lt i.2) b₂.1 b₂.2)
        rw [map_add, hcf i.1 _ b₁.1 b₁.2 e₁ he₁, hcf i.1 _ b₂.1 b₂.2 e₂ he₂,
          hcf i.1 _ (b₁ + b₂).1 (b₁ + b₂).2 (e₁ + e₂) he₁₂]
        exact map_add (D i.1 _) e₁ e₂
      map_smul' := fun r b => by
        obtain ⟨e, he⟩ := hlift i.1 b.1 b.2
        obtain ⟨w, rfl⟩ := hf_surj r
        have hwe : S.π.toLinearMap (w • e).1 = (f w • b).1 :=
          ((map_smul S.π.toLinearMap w e.1).trans
            (FLModule.restrictScalars_smul f hf hσ B w _)).trans
              (congrArg (fun z : B.Carrier => f w • z) he)
        apply μ.injective
        change μ.toFun (cf i.1 (Nat.le_of_lt i.2) (f w • b).1 (f w • b).2) =
          μ.toFun (σ (f w) • cf i.1 (Nat.le_of_lt i.2) b.1 b.2)
        rw [hcf i.1 _ (f w • b).1 (f w • b).2 (w • e) hwe, LinearMap.map_smulₛₗ,
          ← hcf i.1 _ b.1 b.2 e he, ← hf]
        exact (μ.map_smul (σ₀ w) _).symm }
  have hc_succ : ∀ (i : Fin (q - 1)) (x : B.Carrier) (hx : x ∈ B.fil (i.1 + 1)),
      c i ⟨x, B.fil_antitone (Nat.le_succ i.1) hx⟩ = 0 := by
    intro i x hx
    obtain ⟨e, he⟩ := hlift (i.1 + 1) x hx
    apply μ.injective
    have h1 := hcf i.1 (Nat.le_of_lt i.2) x (B.fil_antitone (Nat.le_succ i.1) hx)
      ⟨e.1, E.fil_antitone (Nat.le_succ i.1) e.2⟩ he
    exact (h1.trans (hD_succ i.1 (Nat.succ_le_of_lt i.2) e.1 e.2)).trans (map_zero μ.toFun).symm
  -- Step (d): solve for the correction, with values in the image of the embedding.
  obtain ⟨y, hy_fil, hy_eq⟩ := hobs c hc_succ
  let Y : E.Carrier →ₗ[R₀] P₀.Carrier :=
    { toFun := fun e => μ.toFun (y (S.π.toLinearMap e))
      map_add' := fun e₁ e₂ =>
        (congrArg (fun z : B.Carrier => μ.toFun (y z)) (map_add S.π.toLinearMap e₁ e₂)).trans
          ((congrArg μ.toFun (y.map_add _ _)).trans (map_add μ.toFun _ _))
      map_smul' := fun w e =>
        (congrArg (fun z : B.Carrier => μ.toFun (y z))
          ((map_smul S.π.toLinearMap w e).trans
            (FLModule.restrictScalars_smul f hf hσ B w _))).trans
          ((congrArg μ.toFun (y.map_smul (f w) _)).trans (μ.map_smul w _)) }
  have hY_def : ∀ e : E.Carrier, Y e = μ.toFun (y (S.π.toLinearMap e)) := fun _ => rfl
  have hπ_fil : ∀ (r : ℕ) (e : E.Carrier), e ∈ E.fil r → S.π.toLinearMap e ∈ B.fil r :=
    fun r e he => S.π.map_fil r ⟨e, he, rfl⟩
  have hYfil : ∀ (r : ℕ), r ≤ q - 1 → ∀ e : E.Carrier, e ∈ E.fil r → Y e ∈ P₀.fil r :=
    fun r hr e he => μ.map_fil r hr _ (hy_fil r hr _ (hπ_fil r e he))
  have hxYfil : ∀ (r : ℕ), r ≤ q - 1 → ∀ e : E.Carrier, e ∈ E.fil r → (x0 - Y) e ∈ P₀.fil r :=
    fun r hr e he => Submodule.sub_mem _ (hx0fil r hr e he) (hYfil r hr e he)
  refine ⟨{ toLinearMap := x0 - Y
            map_fil := fun r hr => by
              rintro _ ⟨e, he, rfl⟩
              exact hxYfil r hr e he
            comm_divFrob := fun r hr e => ?_ }, ?_⟩
  · by_cases hlt : r < q - 1
    · have hsub : (⟨(x0 - Y) e.1, hxYfil r hr e.1 e.2⟩ : P₀.fil r) =
          ⟨x0 e.1, hx0fil r hr e.1 e.2⟩ - ⟨Y e.1, hYfil r hr e.1 e.2⟩ := Subtype.ext rfl
      have hYdiv : P₀.divFrob r hr ⟨Y e.1, hYfil r hr e.1 e.2⟩ =
          μ.toFun (P.divFrob r hr
            ⟨y (S.π.toLinearMap e.1), hy_fil r hr _ (hπ_fil r e.1 e.2)⟩) :=
        (μ.map_divFrob r hr ⟨y (S.π.toLinearMap e.1), hy_fil r hr _ (hπ_fil r e.1 e.2)⟩).symm
      have hπdiv : S.π.toLinearMap (E.divFrob r e) =
          B.divFrob r ⟨S.π.toLinearMap e.1, hπ_fil r e.1 e.2⟩ := S.π.comm_divFrob r e
      have hsol := hy_eq ⟨r, hlt⟩ ⟨S.π.toLinearMap e.1, hπ_fil r e.1 e.2⟩
        (hy_fil r hr _ (hπ_fil r e.1 e.2))
      have hcD : μ.toFun (c ⟨r, hlt⟩ ⟨S.π.toLinearMap e.1, hπ_fil r e.1 e.2⟩) = D r hr e :=
        hcf r hr _ _ e rfl
      have hkey : μ.toFun (P.divFrob r hr
            ⟨y (S.π.toLinearMap e.1), hy_fil r hr _ (hπ_fil r e.1 e.2)⟩) -
          μ.toFun (y (B.divFrob r ⟨S.π.toLinearMap e.1, hπ_fil r e.1 e.2⟩)) =
          P₀.divFrob r hr ⟨x0 e.1, hx0fil r hr e.1 e.2⟩ - x0 (E.divFrob r e) := by
        rw [← map_sub, ← hD_def r hr e, ← hcD]
        exact congrArg μ.toFun hsol
      change x0 (E.divFrob r e) - Y (E.divFrob r e) =
        P₀.divFrob r hr ⟨(x0 - Y) e.1, hxYfil r hr e.1 e.2⟩
      rw [hsub, map_sub, hYdiv, hY_def, hπdiv, ← sub_eq_zero]
      have hab : ∀ U V W Z : P₀.Carrier, Z - V = W - U → U - V - (W - Z) = 0 := by
        intro U V W Z h
        have h1 : U - V - (W - Z) = (Z - V) - (W - U) := by abel
        rw [h1, h, sub_self]
      exact hab _ _ _ _ hkey
    · have he0 : e.1 = 0 := by
        have h1 : e.1 ∈ E.fil (q - 1) := E.fil_antitone (not_lt.mp hlt) e.2
        rw [E.fil_top] at h1
        exact (Submodule.mem_bot _).mp h1
      have he0' : e = 0 := Subtype.ext he0
      have h1 : E.divFrob r e = 0 := by rw [he0']; exact map_zero _
      have h2 : (⟨(x0 - Y) e.1, hxYfil r hr e.1 e.2⟩ : P₀.fil r) = 0 :=
        Subtype.ext (by
          change (x0 - Y) e.1 = 0
          rw [he0, map_zero])
      change (x0 - Y) (E.divFrob r e) = P₀.divFrob r hr ⟨(x0 - Y) e.1, hxYfil r hr e.1 e.2⟩
      rw [h1, map_zero, h2, map_zero]
  · ext a
    have hπι : S.π.toLinearMap (S.ι.toLinearMap a) = 0 :=
      LinearMap.mem_ker.mp (S.exact ▸ ⟨a, rfl⟩)
    have hY0 : Y (S.ι.toLinearMap a) = 0 := by
      rw [hY_def, hπι]
      exact (congrArg μ.toFun (map_zero y)).trans (map_zero μ.toFun)
    change x0 (S.ι.toLinearMap a) - Y (S.ι.toLinearMap a) = t.toLinearMap a
    rw [hY0, sub_zero, hx0ι]

end GenericExactness

/-! ## The `p`-torsion submodule -/

section Level

variable {k : Type u} [Field k] [CharP k p]

/-- The `p`-torsion of a finite-length Fontaine–Laffaille module over `W_{n+1}(k)` is a strict
submodule. -/
theorem FLModule.exists_strictSubmodule_p_torsion
    (hperf : Function.Surjective (frobenius k p)) (n : ℕ)
    {B : FLModule.{u, v} (@WittMod p ⟨hp.out⟩ k _ (n + 1))
      (@WittMod.frob p ⟨hp.out⟩ k _ _ (n + 1)) p}
    (hB_fl : IsFiniteLength (@WittMod p ⟨hp.out⟩ k _ (n + 1)) B.Carrier) :
    ∃ K : FLModule.StrictSubmodule B,
      ∀ b : B.Carrier, b ∈ K.carrier ↔ (p : @WittMod p ⟨hp.out⟩ k _ (n + 1)) • b = 0 := by
  have : Fact p.Prime := ⟨hp.out⟩
  let K₀ : Submodule (WittMod p k (n + 1)) B.Carrier :=
    LinearMap.ker ((p : WittMod p k (n + 1)) •
      (LinearMap.id : B.Carrier →ₗ[WittMod p k (n + 1)] B.Carrier))
  have hK₀ : ∀ b : B.Carrier, b ∈ K₀ ↔ (p : WittMod p k (n + 1)) • b = 0 := fun b => Iff.rfl
  have hstab : ∀ (i : ℕ) (x : B.fil i), x.1 ∈ K₀ → B.divFrob i x ∈ K₀ := by
    intro i x hx
    have hx' : (p : WittMod p k (n + 1)) • x.1 = 0 := (hK₀ x.1).mp hx
    refine (hK₀ _).mpr ?_
    have h1 : B.divFrob i ((p : WittMod p k (n + 1)) • x) =
        WittMod.frob p k (n + 1) (p : WittMod p k (n + 1)) • B.divFrob i x :=
      (B.divFrob i).map_smulₛₗ _ x
    rw [map_natCast] at h1
    have h0 : (p : WittMod p k (n + 1)) • x = 0 := Subtype.ext hx'
    rw [h0, map_zero] at h1
    exact h1.symm
  obtain ⟨K, hK⟩ := FLModule.StrictSubmodule.exists_of_stable hperf
    (Nat.succ_le_succ (Nat.zero_le n)) hB_fl K₀ hstab
  exact ⟨K, fun b => by rw [hK]; exact hK₀ b⟩

variable (hperf : Function.Surjective (frobenius k p)) (ι : k →+* OFlat (p := p)) (n : ℕ)
  {Γ : Type w} [Group Γ] (ψ : Γ →* Gp p) (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)

/-! ## The two inputs at the level of the period ring -/

/-- An element of `Fil^i (A_cris / p^{n+1})` killed by `p^n` is `p` times an element of `Fil^i`,
in terms of the action of `W_{n+1}(k)`. -/
lemma AcrisModUnramTarget.exists_mem_fil_p_smul_eq :
    ∀ i, i ≤ p - 1 → ∀ z ∈ (AcrisModUnramTarget (p := p) ι (n + 1) ψ hfix).fil i,
      ((p : ℕ) : @WittMod p ⟨hp.out⟩ k _ (n + 1)) ^ n • z = 0 →
      ∃ w ∈ (AcrisModUnramTarget (p := p) ι (n + 1) ψ hfix).fil i,
        ((p : ℕ) : @WittMod p ⟨hp.out⟩ k _ (n + 1)) • w = z := by
  intro i hi z hz hpz
  rw [AcrisModUnramTarget.smul_def, map_pow, map_natCast] at hpz
  obtain ⟨w, hw, hwz⟩ :=
    AcrisMod.exists_mem_fil_p_mul_eq n i (hi.trans (Nat.sub_le p 1)) hz hpz
  refine ⟨w, hw, ?_⟩
  have h1 := AcrisModUnramTarget.smul_def ι (n + 1) ψ hfix
    ((p : ℕ) : @WittMod p ⟨hp.out⟩ k _ (n + 1)) w
  rw [map_natCast] at h1
  exact h1.trans hwz

include hperf in
/-- **Obstruction surjectivity at level one**, for finite-length modules over `W_1(k)` and the
unramified period target `A_cris / p`. -/
theorem AcrisModUnramTarget.obsSurj_one
    {B₁ : FLModule.{u, v} (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p}
    (hB₁ : IsFiniteLength (@WittMod p ⟨hp.out⟩ k _ 1) B₁.Carrier) :
    (AcrisModUnramTarget (p := p) ι 1 ψ hfix).ObsSurj B₁ := by
  have : Fact p.Prime := ⟨hp.out⟩
  intro c hc
  let eq1 : WittMod p k 1 ≃+* k := WittMod.equivModOne p hperf
  have he_symm_frob : ∀ r : k, eq1.symm (frobenius k p r) = WittMod.frob p k 1 (eq1.symm r) :=
    WittMod.equivModOne_symm_frob (p := p) k hperf
  have hfrobW : Function.Surjective (WittMod.frob p k 1) :=
    WittMod.frob_one_surjective (p := p) k hperf
  let Bk : FLModule.{u, v} k (frobenius k p) p :=
    B₁.restrictScalars eq1.symm.toRingHom he_symm_frob hfrobW
  have hBk_fin : Module.Finite k Bk.Carrier :=
    module_finite_of_isFiniteLength_wittModOne hperf B₁ hB₁
  have hk_perf : PerfectRing k p := PerfectRing.ofSurjective k p hperf
  let modK : Module k (AcrisMod (p := p) 1) :=
    Module.compHom (AcrisMod (p := p) 1)
      ((AcrisMod.ofWittMod (p := p) ι 1).comp eq1.symm.toRingHom)
  let cK : ∀ i : Fin (p - 1), Bk.fil i.1 →ₛₗ[frobenius k p] AcrisMod (p := p) 1 := fun i =>
    { toFun := fun b => c i ⟨b.1, b.2⟩
      map_add' := fun b₁ b₂ => (c i).map_add ⟨b₁.1, b₁.2⟩ ⟨b₂.1, b₂.2⟩
      map_smul' := fun r b => by
        have h1 : c i (eq1.symm.toRingHom r • (⟨b.1, b.2⟩ : B₁.fil i.1)) =
            WittMod.frob p k 1 (eq1.symm.toRingHom r) • c i ⟨b.1, b.2⟩ :=
          (c i).map_smulₛₗ _ _
        have h2 : WittMod.frob p k 1 (eq1.symm.toRingHom r) =
            eq1.symm.toRingHom (frobenius k p r) := (he_symm_frob r).symm
        rw [h2] at h1
        exact h1 }
  have hcK_succ : ∀ (i : Fin (p - 1)) (x : Bk.Carrier) (hx : x ∈ Bk.fil (i.1 + 1)),
      cK i ⟨x, Bk.fil_antitone (Nat.le_succ i.1) hx⟩ = 0 := fun i x hx => hc i x hx
  obtain ⟨yK, hyK_fil, hyK_eq⟩ := modPObsSurj_field_of_finite (p := p) ι Bk cK hcK_succ
  let y : B₁.Carrier →ₗ[WittMod p k 1] (AcrisModUnramTarget (p := p) ι 1 ψ hfix).Carrier :=
    { toFun := fun b => yK b
      map_add' := fun b₁ b₂ => yK.map_add b₁ b₂
      map_smul' := fun r b => by
        have hr : eq1.symm.toRingHom (eq1 r) = r := eq1.symm_apply_apply r
        have h1 : yK (eq1.symm.toRingHom (eq1 r) • b) =
            AcrisMod.ofWittMod (p := p) ι 1 (eq1.symm.toRingHom (eq1 r)) * yK b :=
          yK.map_smul (eq1 r) b
        rw [hr] at h1
        exact h1 }
  exact ⟨y, fun i hi x hx => hyK_fil i hi x hx, fun i x hyx => hyK_eq i ⟨x.1, x.2⟩ hyx⟩

/-! ## Exactness when the quotient is killed by `p` -/

/-- **Exactness across a level-one quotient.** For a strict short exact sequence
`0 → A → E → B → 0` over `W_{n+1}(k)` whose quotient is the inflation of a finite-length module
over `W_1(k)`, every realization of `A` in `A_cris / p^{n+1}` extends to `E`. -/
theorem TcrisHom.map_surjective_unram_of_inflOne_quotient
    {A E : FLModule.{u, v} (@WittMod p ⟨hp.out⟩ k _ (n + 1))
      (@WittMod.frob p ⟨hp.out⟩ k _ _ (n + 1)) p}
    {B₁ : FLModule.{u, v} (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p}
    (hB₁ : IsFiniteLength (@WittMod p ⟨hp.out⟩ k _ 1) B₁.Carrier)
    (S : FLModule.StrictShortExact A E (B₁.inflOne hperf n)) :
    Function.Surjective (TcrisHom.map (AcrisModUnramTarget (p := p) ι (n + 1) ψ hfix) S.ι) :=
  TcrisHom.map_surjective_of_levelEmbedding (WittMod.projOne (p := p) k n)
    (WittMod.projOne_frob (p := p) k n) (WittMod.frob_one_surjective (p := p) k hperf)
    (AcrisModUnramTarget.levelEmbedding ι n ψ hfix) (WittMod.projOne_surjective (p := p) k n)
    (WittMod.natCast_p_one_eq_zero k) n (WittMod.natCast_p_pow_succ_eq_zero k n)
    (WittMod.isUnit_or_exists_eq_p_mul hperf n)
    (AcrisModUnramTarget.exists_mem_fil_p_smul_eq ι n ψ hfix)
    (B := B₁)
    (isFiniteLength_iff_isNoetherian_isArtinian.mp (FLModule.isFiniteLength_inflOne hperf n B₁ hB₁)).1
    (AcrisModUnramTarget.obsSurj_one hperf ι ψ hfix hB₁) S

include hperf in
/-- **Exactness across a `p`-torsion quotient.** -/
theorem TcrisHom.map_surjective_unram_of_p_torsion_quotient
    {A E B : FLModule.{u, v} (@WittMod p ⟨hp.out⟩ k _ (n + 1))
      (@WittMod.frob p ⟨hp.out⟩ k _ _ (n + 1)) p}
    (hB_fl : IsFiniteLength (@WittMod p ⟨hp.out⟩ k _ (n + 1)) B.Carrier)
    (hpB : ∀ b : B.Carrier, (p : @WittMod p ⟨hp.out⟩ k _ (n + 1)) • b = 0)
    (S : FLModule.StrictShortExact A E B) :
    Function.Surjective (TcrisHom.map (AcrisModUnramTarget (p := p) ι (n + 1) ψ hfix) S.ι) := by
  have : Fact p.Prime := ⟨hp.out⟩
  obtain ⟨B₁, ⟨eB⟩, hfin⟩ := FLModule.exists_iso_inflOne_of_p_torsion hperf n B hpB
  exact TcrisHom.map_surjective_unram_of_inflOne_quotient hperf ι n ψ hfix (hfin hB_fl)
    (S.compIsoRight eB)

/-! ## Exactness at every level -/

include hperf in
/-- **Exactness of the unramified realization over `W_{n+1}(k)`.** For any strict short exact
sequence `0 → A → E → B → 0` with `B` of finite length, every realization of `A` extends
to `E`. -/
theorem TcrisHom.map_surjective_unram_succ
    {A E B : FLModule.{u, v} (@WittMod p ⟨hp.out⟩ k _ (n + 1))
      (@WittMod.frob p ⟨hp.out⟩ k _ _ (n + 1)) p}
    (hB_fl : IsFiniteLength (@WittMod p ⟨hp.out⟩ k _ (n + 1)) B.Carrier)
    (S : FLModule.StrictShortExact A E B) :
    Function.Surjective (TcrisHom.map (AcrisModUnramTarget (p := p) ι (n + 1) ψ hfix) S.ι) := by
  have : Fact p.Prime := ⟨hp.out⟩
  have key : ∀ (e : ℕ) {A E B : FLModule.{u, v} (WittMod p k (n + 1))
      (WittMod.frob p k (n + 1)) p}
      (_ : IsFiniteLength (WittMod p k (n + 1)) B.Carrier)
      (S : FLModule.StrictShortExact A E B),
      (∀ b : B.Carrier, (p : WittMod p k (n + 1)) ^ e • b = 0) →
      Function.Surjective (TcrisHom.map (AcrisModUnramTarget (p := p) ι (n + 1) ψ hfix) S.ι) := by
    intro e
    induction e with
    | zero =>
      intro A E B hB S hB0
      refine TcrisHom.map_surjective_unram_of_p_torsion_quotient hperf ι n ψ hfix hB
        (fun b => ?_) S
      have h1 := hB0 b
      rw [_root_.pow_zero, one_smul] at h1
      rw [h1, smul_zero]
    | succ e ih =>
      intro A E B hB S hBe
      obtain ⟨K, hK⟩ := FLModule.exists_strictSubmodule_p_torsion hperf n hB
      let N : FLModule.StrictSubmodule E := K.comapStrict S
      let S₁ := K.comapStrictShortExact S
      let S₂ := N.strictShortExact
      have hK_fl : IsFiniteLength (WittMod p k (n + 1)) K.toFLModule.Carrier :=
        IsFiniteLength.of_injective hB (f := K.carrier.subtype) Subtype.val_injective
      have hK_p : ∀ b : K.toFLModule.Carrier, (p : WittMod p k (n + 1)) • b = 0 :=
        fun b => Subtype.ext ((hK b.1).mp b.2)
      have hker_le : LinearMap.ker S.π.toLinearMap ≤ N.carrier := by
        intro x hx
        change S.π.toLinearMap x ∈ K.carrier
        rw [LinearMap.mem_ker.mp hx]
        exact K.carrier.zero_mem
      have hQ_fl : IsFiniteLength (WittMod p k (n + 1)) N.quotientFL.Carrier := by
        have h1 : IsFiniteLength (WittMod p k (n + 1))
            (E.Carrier ⧸ LinearMap.ker S.π.toLinearMap) :=
          (S.π.toLinearMap.quotKerEquivOfSurjective S.surj).symm.isFiniteLength hB
        exact IsFiniteLength.of_surjective h1 (f := Submodule.factor hker_le)
          (Submodule.factor_surjective hker_le)
      have hQ_p : ∀ y : N.quotientFL.Carrier, (p : WittMod p k (n + 1)) ^ e • y = 0 := by
        intro y
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective N.carrier y
        have hmem : (p : WittMod p k (n + 1)) ^ e • x ∈ N.carrier := by
          change S.π.toLinearMap ((p : WittMod p k (n + 1)) ^ e • x) ∈ K.carrier
          rw [hK, map_smul, smul_smul, ← _root_.pow_succ']
          exact hBe _
        exact (map_smul N.carrier.mkQ _ x).symm.trans
          ((Submodule.Quotient.mk_eq_zero _).mpr hmem)
      intro t
      obtain ⟨t₁, ht₁⟩ := TcrisHom.map_surjective_unram_of_p_torsion_quotient hperf ι n ψ hfix
        hK_fl hK_p S₁ t
      obtain ⟨t₂, ht₂⟩ := ih hQ_fl S₂ hQ_p t₁
      refine ⟨t₂, ?_⟩
      ext a
      have h1 := congrArg (fun s : TcrisHom A (AcrisModUnramTarget (p := p) ι (n + 1) ψ hfix) =>
        s.toLinearMap a) ht₁
      have h2 := congrArg (fun s : TcrisHom N.toFLModule
        (AcrisModUnramTarget (p := p) ι (n + 1) ψ hfix) =>
          s.toLinearMap (S₁.ι.toLinearMap a)) ht₂
      exact h2.trans h1
  refine key (n + 1) hB_fl S (fun b => ?_)
  rw [WittMod.natCast_p_pow_succ_eq_zero, zero_smul]

/-- **Exactness of the unramified realization at every truncation level `m ≥ 1`.** -/
theorem TcrisHom.map_surjective_unram_level
    (hperf : Function.Surjective (frobenius k p)) (ι : k →+* OFlat (p := p))
    {m : ℕ} (hm : 1 ≤ m)
    {Γ : Type w} [Group Γ] (ψ : Γ →* Gp p) (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    {A E B : FLModule.{u, v} (@WittMod p ⟨hp.out⟩ k _ m) (@WittMod.frob p ⟨hp.out⟩ k _ _ m) p}
    (hB_fl : IsFiniteLength (@WittMod p ⟨hp.out⟩ k _ m) B.Carrier)
    (S : FLModule.StrictShortExact A E B) :
    Function.Surjective (TcrisHom.map (AcrisModUnramTarget (p := p) ι m ψ hfix) S.ι) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  exact TcrisHom.map_surjective_unram_succ hperf ι n ψ hfix hB_fl S

/-! ## Nonvanishing and faithfulness at every level -/

include hperf in
/-- A nonzero finite-length Fontaine–Laffaille module over `W_{n+1}(k)` has a nonzero
realization. -/
theorem TcrisHom.nontrivial_unram_succ
    {M : FLModule.{u, v} (@WittMod p ⟨hp.out⟩ k _ (n + 1))
      (@WittMod.frob p ⟨hp.out⟩ k _ _ (n + 1)) p}
    (hM_fl : IsFiniteLength (@WittMod p ⟨hp.out⟩ k _ (n + 1)) M.Carrier)
    (hnt : Nontrivial M.Carrier) :
    Nontrivial (TcrisHom M (AcrisModUnramTarget (p := p) ι (n + 1) ψ hfix)) := by
  have : Fact p.Prime := ⟨hp.out⟩
  obtain ⟨K, hK⟩ := FLModule.exists_strictSubmodule_p_torsion hperf n hM_fl
  -- a nonzero element killed by `p`
  have hex : ∀ (j : ℕ) (x : M.Carrier), x ≠ 0 → (p : WittMod p k (n + 1)) ^ j • x = 0 →
      ∃ y : M.Carrier, y ≠ 0 ∧ (p : WittMod p k (n + 1)) • y = 0 := by
    intro j
    induction j with
    | zero =>
      intro x hx h0
      rw [_root_.pow_zero, one_smul] at h0
      exact absurd h0 hx
    | succ j ih =>
      intro x hx hj
      by_cases h : (p : WittMod p k (n + 1)) ^ j • x = 0
      · exact ih x hx h
      · refine ⟨_, h, ?_⟩
        rw [smul_smul, ← _root_.pow_succ']
        exact hj
  obtain ⟨x, hx⟩ := exists_ne (0 : M.Carrier)
  obtain ⟨y, hy_ne, hy_p⟩ := hex (n + 1) x hx
    (by rw [WittMod.natCast_p_pow_succ_eq_zero, zero_smul])
  have hy_mem : y ∈ K.carrier := (hK y).mpr hy_p
  have hK_nt : Nontrivial K.toFLModule.Carrier :=
    ⟨⟨⟨y, hy_mem⟩, 0, fun h => hy_ne (congrArg Subtype.val h)⟩⟩
  have hK_fl : IsFiniteLength (WittMod p k (n + 1)) K.toFLModule.Carrier :=
    IsFiniteLength.of_injective hM_fl (f := K.carrier.subtype) Subtype.val_injective
  have hK_p : ∀ b : K.toFLModule.Carrier, (p : WittMod p k (n + 1)) • b = 0 :=
    fun b => Subtype.ext ((hK b.1).mp b.2)
  obtain ⟨X, ⟨eK⟩, hfin⟩ := FLModule.exists_iso_inflOne_of_p_torsion hperf n K.toFLModule hK_p
  have hIX_nt : Nontrivial (X.inflOne hperf n).Carrier :=
    eK.hom_bijective.1.nontrivial
  have hX_nt : Nontrivial X.Carrier :=
    FLModule.nontrivial_of_restrictScalars (WittMod.projOne (p := p) k n)
      (WittMod.projOne_frob (p := p) k n) (WittMod.frob_one_surjective (p := p) k hperf) X hIX_nt
  have hT₁ : Nontrivial (TcrisHom X (AcrisModUnramTarget (p := p) ι 1 ψ hfix)) :=
    TcrisHom.nontrivial_unram_unconditional hperf ι ψ hfix (hfin hK_fl) hX_nt
  have hT₂ : Nontrivial (TcrisHom (X.inflOne hperf n)
      (AcrisModUnramTarget (p := p) ι (n + 1) ψ hfix)) :=
    (TcrisHom.pushRestrict_bijective (WittMod.projOne (p := p) k n)
      (WittMod.projOne_frob (p := p) k n) (WittMod.frob_one_surjective (p := p) k hperf)
      (AcrisModUnramTarget.levelEmbedding ι n ψ hfix) (WittMod.projOne_surjective (p := p) k n)
      (WittMod.natCast_p_one_eq_zero k) X).1.nontrivial
  have hinj : Function.Injective
      (TcrisHom.map (AcrisModUnramTarget (p := p) ι (n + 1) ψ hfix) eK.hom) := by
    intro t₁ t₂ h
    ext y
    obtain ⟨z, rfl⟩ := eK.hom_bijective.2 y
    exact congrArg (fun s : TcrisHom K.toFLModule
      (AcrisModUnramTarget (p := p) ι (n + 1) ψ hfix) => s.toLinearMap z) h
  have hT₃ : Nontrivial (TcrisHom K.toFLModule
      (AcrisModUnramTarget (p := p) ι (n + 1) ψ hfix)) := hinj.nontrivial
  have hQ_fl : IsFiniteLength (WittMod p k (n + 1)) K.quotientFL.Carrier :=
    IsFiniteLength.of_surjective hM_fl (f := K.carrier.mkQ) (Submodule.mkQ_surjective _)
  exact (TcrisHom.map_surjective_unram_succ hperf ι n ψ hfix hQ_fl K.strictShortExact).nontrivial

/-- **Nonvanishing of the unramified realization at every truncation level `m ≥ 1`.** -/
theorem TcrisHom.nontrivial_unram_level
    (hperf : Function.Surjective (frobenius k p)) (ι : k →+* OFlat (p := p))
    {m : ℕ} (hm : 1 ≤ m)
    {Γ : Type w} [Group Γ] (ψ : Γ →* Gp p) (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    {M : FLModule.{u, v} (@WittMod p ⟨hp.out⟩ k _ m) (@WittMod.frob p ⟨hp.out⟩ k _ _ m) p}
    (hM_fl : IsFiniteLength (@WittMod p ⟨hp.out⟩ k _ m) M.Carrier)
    (hnt : Nontrivial M.Carrier) :
    Nontrivial (TcrisHom M (AcrisModUnramTarget (p := p) ι m ψ hfix)) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  exact TcrisHom.nontrivial_unram_succ hperf ι n ψ hfix hM_fl hnt

/-- **Faithfulness of the unramified realization at every truncation level `m ≥ 1`.** -/
theorem TcrisHom.map_injective_unram_level
    (hperf : Function.Surjective (frobenius k p)) (ι : k →+* OFlat (p := p))
    {m : ℕ} (hm : 1 ≤ m)
    {Γ : Type w} [Group Γ] (ψ : Γ →* Gp p) (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    {M N : FLModule.{u, v} (@WittMod p ⟨hp.out⟩ k _ m) (@WittMod.frob p ⟨hp.out⟩ k _ _ m) p}
    (hM_fl : IsFiniteLength (@WittMod p ⟨hp.out⟩ k _ m) M.Carrier)
    (hN_fl : IsFiniteLength (@WittMod p ⟨hp.out⟩ k _ m) N.Carrier) :
    Function.Injective
      (TcrisHom.map (AcrisModUnramTarget (p := p) ι m ψ hfix) (M := M) (N := N)) := by
  have : Fact p.Prime := ⟨hp.out⟩
  intro u₁ u₂ heq
  let u := FLModule.Hom.sub u₁ u₂
  let hStrict := FLModule.Hom.isStrict_wittMod (p := p) hperf hm hM_fl hN_fl u
  let S := FLModule.range_coker_strictShortExactGeneral (σ := WittMod.frobEquiv p hperf m) u hStrict
  let I := FLModule.rangeOfStrict (σ := WittMod.frobEquiv p hperf m) u hStrict
  let C := FLModule.cokerOfStrictGeneral (σ := WittMod.frobEquiv p hperf m) u hStrict
  have hlen := S.length_eq
  have hN_top : Module.length (WittMod p k m) N.Carrier ≠ ⊤ :=
    Module.length_ne_top_iff.mpr hN_fl
  have hI_fl : IsFiniteLength (WittMod p k m) I.Carrier :=
    Module.length_ne_top_iff.mp fun h => hN_top (by rw [hlen, h, top_add])
  have hC_fl : IsFiniteLength (WittMod p k m) C.Carrier :=
    Module.length_ne_top_iff.mp fun h => hN_top (by rw [hlen, h, add_top])
  exact TcrisHom.map_injective_unram hperf ι hm ψ hfix hM_fl hN_fl u₁ u₂
    (TcrisHom.map_surjective_unram_level hperf ι hm ψ hfix hC_fl S)
    (TcrisHom.nontrivial_unram_level hperf ι hm ψ hfix hI_fl) heq

end Level

end New.Congruences.FontaineLaffaille
