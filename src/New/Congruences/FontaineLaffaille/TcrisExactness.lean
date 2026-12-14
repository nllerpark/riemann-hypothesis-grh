/-
Copyright (c) 2026 Park Junhu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Park Junhu
-/
import New.Congruences.FontaineLaffaille.TorsionRealization
import New.Congruences.FontaineLaffaille.StrictnessAndSplitting
import Mathlib.RepresentationTheory.Basic

/-!
# Exactness of `T_cris^*` via Rank-1 Characterization and Dévissage

Formalizes the single-weight / rank-1 characterization of `T_cris^*(M) = TcrisHom M P`
and proves right-exactness (hence full short-exactness) of `T_cris^*` whenever the period
target `P` satisfies the fundamental exact sequence (`φ_r - 1` surjective on `Fil^r P → P`
for `0 ≤ r ≤ p - 2`):

1. **Pure-weight FL modules (`FLModule.IsPureWeight`)**: For any `M` concentrated in a single
   weight `r < p - 1` (`M.fil r = ⊤`, `M.fil (r + 1) = ⊥`), `TcrisHom.equivPureWeight`
   characterizes `TcrisHom M P` explicitly as the subgroup of `R`-linear maps `M → P`
   landing in `P.fil r` and intertwining `M.divFrob r` with `P.divFrob r`.
2. **Rank-1 unit FL module (`FLModule.rankOne R σ p r hr`)**: Constructs the rank-1
   Fontaine–Laffaille module of weight `r < p - 1` with `Φ^r(1) = 1`, and proves
   `TcrisHom.equivRankOne`: `TcrisHom (rankOne R σ p r hr) P ≃+ {x : P.fil r | φ_r(x) = x}`
   (Galois-equivariantly).
3. **Fundamental Exact Sequence (`FLPeriodTarget.FundExactSurj P`)**: States surjectivity of
   `φ_r - 1 : P.fil r → P.Carrier` for all `r < p - 1`.
4. **Right-exactness on rank-1 and split-free pure-weight extensions**:
   - `TcrisHom.map_surjective_of_rankOne`
   - `TcrisHom.map_surjective_of_freePureWeight`
5. **Dévissage (`FLModule.HasRankOneDevissage`)**: Proves `TcrisHom.map_surjective_of_devissage`
   and full short-exactness `TcrisHom.shortExact_of_devissage` for every strict short exact
   sequence `0 → A → E → B → 0` whose quotient `B` admits a rank-1 dévissage.
-/

noncomputable section

namespace New.Congruences.FontaineLaffaille

open Submodule

variable {R : Type*} [CommRing R] {σ : R →+* R} {p : ℕ} {G : Type*} [Group G]

section PureWeight

/-- A Fontaine–Laffaille module `M` is concentrated in pure weight `r` if
`M.fil r = ⊤` and `M.fil (r + 1) = ⊥`. -/
structure FLModule.IsPureWeight (M : FLModule R σ p) (r : ℕ) : Prop where
  hr : r < p - 1
  fil_r : M.fil r = ⊤
  fil_succ : M.fil (r + 1) = ⊥

lemma FLModule.IsPureWeight.fil_eq_top_of_le {M : FLModule R σ p} {r : ℕ}
    (h : M.IsPureWeight r) {j : ℕ} (hj : j ≤ r) : M.fil j = ⊤ :=
  top_le_iff.mp (h.fil_r.symm.le.trans (M.fil_antitone hj))

lemma FLModule.IsPureWeight.fil_eq_bot_of_gt {M : FLModule R σ p} {r : ℕ}
    (h : M.IsPureWeight r) {j : ℕ} (hj : r < j) : M.fil j = ⊥ :=
  le_bot_iff.mp ((M.fil_antitone hj).trans_eq h.fil_succ)

/-- The weight-`r` Frobenius endomorphism `φ_M : M →ₛₗ[σ] M` of a pure-weight-`r` FL module. -/
def FLModule.pureFrob {M : FLModule R σ p} {r : ℕ} (h : M.IsPureWeight r) :
    M.Carrier →ₛₗ[σ] M.Carrier where
  toFun x := M.divFrob r ⟨x, h.fil_r.symm ▸ trivial⟩
  map_add' x y := map_add (M.divFrob r) ⟨x, h.fil_r.symm ▸ trivial⟩ ⟨y, h.fil_r.symm ▸ trivial⟩
  map_smul' c x := map_smulₛₗ (M.divFrob r) c ⟨x, h.fil_r.symm ▸ trivial⟩

/-- The `AddSubgroup` of `R`-linear maps `M →ₗ[R] P` landing in `P.fil r` and intertwining
`M.pureFrob h` with `P.divFrob r`. -/
def TcrisHom.pureWeightTarget {M : FLModule R σ p} {r : ℕ} (h : M.IsPureWeight r)
    (P : FLPeriodTarget R σ p G) : AddSubgroup (M.Carrier →ₗ[R] P.Carrier) where
  carrier :=
    {f : M.Carrier →ₗ[R] P.Carrier |
      ∃ hf : ∀ x : M.Carrier, f x ∈ P.fil r,
        ∀ x : M.Carrier, f (M.pureFrob h x) = P.divFrob r (Nat.le_of_lt h.hr) ⟨f x, hf x⟩}
  add_mem' := by
    rintro f₁ f₂ ⟨hf₁, hc₁⟩ ⟨hf₂, hc₂⟩
    refine ⟨fun x => Submodule.add_mem _ (hf₁ x) (hf₂ x), fun x => ?_⟩
    change f₁ (M.pureFrob h x) + f₂ (M.pureFrob h x) =
      P.divFrob r (Nat.le_of_lt h.hr) (⟨f₁ x, hf₁ x⟩ + ⟨f₂ x, hf₂ x⟩)
    rw [map_add, hc₁ x, hc₂ x]
  zero_mem' := by
    refine ⟨fun _ => Submodule.zero_mem _, fun _ => ?_⟩
    change (0 : P.Carrier) = P.divFrob r (Nat.le_of_lt h.hr) 0
    exact (map_zero _).symm
  neg_mem' := by
    rintro f ⟨hf, hc⟩
    refine ⟨fun x => Submodule.neg_mem _ (hf x), fun x => ?_⟩
    change -(f (M.pureFrob h x)) = P.divFrob r (Nat.le_of_lt h.hr) (-⟨f x, hf x⟩)
    rw [map_neg, hc x]

/-- **Explicit characterization of `TcrisHom M P` for a pure-weight-`r` FL module `M`:**
`TcrisHom M P ≃+ {f : M →ₗ[R] P | (∀ x, f x ∈ P.fil r) ∧ ∀ x, f (Φ^r x) = φ_r(f x)}`. -/
def TcrisHom.equivPureWeight {M : FLModule R σ p} {r : ℕ} (h : M.IsPureWeight r)
    (P : FLPeriodTarget R σ p G) :
    TcrisHom M P ≃+ TcrisHom.pureWeightTarget h P where
  toFun f :=
    ⟨f.toLinearMap,
      ⟨fun x => f.map_fil r (Nat.le_of_lt h.hr) ⟨x, h.fil_r.symm ▸ trivial, rfl⟩,
       fun x => f.comm_divFrob r (Nat.le_of_lt h.hr) ⟨x, h.fil_r.symm ▸ trivial⟩⟩⟩
  invFun f :=
    { toLinearMap := f.1
      map_fil := fun j _ => by
        rintro _ ⟨x, hx, rfl⟩
        by_cases hj : j ≤ r
        · exact P.fil_antitone hj (f.2.1 x)
        · have hbot : M.fil j = ⊥ := h.fil_eq_bot_of_gt (by omega)
          have hx' : x ∈ (⊥ : Submodule R M.Carrier) := hbot ▸ hx
          rw [Submodule.mem_bot] at hx'
          rw [hx', map_zero]
          exact Submodule.zero_mem _
      comm_divFrob := fun j hj x => by
        have hr_lt := h.hr
        by_cases hjr : j ≤ r
        · -- Induction on `k` with `j + k = r` avoids all dependent-subtraction rewrites.
          have hdesc : ∀ (k j : ℕ) (hjk : j + k = r) (hj' : j ≤ p - 1) (y : M.fil j),
              f.1 (M.divFrob j y) =
                P.divFrob j hj' ⟨f.1 y.1, P.fil_antitone (by omega) (f.2.1 y.1)⟩ := by
            intro k
            induction k with
            | zero =>
              intro j hjk hj' y
              have hjr' : j = r := by omega
              subst hjr'
              exact f.2.2 y.1
            | succ k ih =>
              intro j hjk hj' y
              have hmem_succ : y.1 ∈ M.fil (j + 1) := by
                rw [h.fil_eq_top_of_le (by omega)]; trivial
              have hM_succ := M.divFrob_succ j ⟨y.1, hmem_succ⟩
              have hP_succ := P.divFrob_succ j (by omega)
                ⟨f.1 y.1, P.fil_antitone (by omega) (f.2.1 y.1)⟩
              have hy_eq : (⟨y.1, M.fil_antitone (Nat.le_succ j) hmem_succ⟩ : M.fil j) = y :=
                Subtype.ext rfl
              rw [hy_eq] at hM_succ
              rw [hM_succ, map_nsmul, hP_succ]
              congr 1
              exact ih (j + 1) (by omega) (by omega) ⟨y.1, hmem_succ⟩
          exact hdesc (r - j) j (by omega) hj x
        · have hbot : M.fil j = ⊥ := h.fil_eq_bot_of_gt (by omega)
          have hx' : x.1 ∈ (⊥ : Submodule R M.Carrier) := hbot ▸ x.2
          have hx0 : x = 0 := Subtype.ext ((Submodule.mem_bot R).mp hx')
          subst hx0
          simp only [map_zero]
          exact (map_zero (P.divFrob j hj)).symm.trans
            (congrArg (P.divFrob j hj) (Subtype.ext (map_zero f.1).symm)) }
  left_inv f := by ext x; rfl
  right_inv f := by ext x; rfl
  map_add' _ _ := rfl

/-- The rank-1 unit Fontaine–Laffaille module `R(r)` of pure weight `r < p - 1`,
with carrier `R`, filtration `Fil^j = ⊤` for `j ≤ r` and `⊥` for `j > r`, and
`divFrob j x = p ^ (r - j) • σ(x)` for `j ≤ r` (in particular `divFrob r 1 = 1`). -/
@[reducible]
def FLModule.rankOne (R : Type*) [CommRing R] (σ : R →+* R) (p : ℕ) (r : ℕ) (hr : r < p - 1) :
    FLModule R σ p where
  Carrier := R
  fil j := if j ≤ r then ⊤ else ⊥
  fil_zero := by simp
  fil_top := by
    have hnot : ¬ (p - 1 ≤ r) := by omega
    simp [hnot]
  fil_antitone a b hab := by
    by_cases ha : a ≤ r <;> by_cases hb : b ≤ r
    · simp [ha, hb]
    · simp [ha, hb]
    · omega
    · simp [ha, hb]
  divFrob j :=
    if hj : j ≤ r then
      { toFun := fun x => p ^ (r - j) • σ x.1
        map_add' := fun x y => by
          change p ^ (r - j) • σ (x.1 + y.1) = p ^ (r - j) • σ x.1 + p ^ (r - j) • σ y.1
          rw [map_add, smul_add]
        map_smul' := fun c x => by
          change p ^ (r - j) • σ (c * x.1) = σ c * (p ^ (r - j) • σ x.1)
          rw [map_mul, mul_smul_comm] }
    else 0
  divFrob_succ j x := by
    by_cases hj1 : j + 1 ≤ r
    · have hj : j ≤ r := by omega
      simp only [hj, hj1, dite_true, LinearMap.coe_mk, AddHom.coe_mk]
      have hexp : r - j = (r - (j + 1)) + 1 := by omega
      rw [hexp, pow_succ, mul_nsmul', smul_comm]
    · by_cases hj : j ≤ r
      · have hxbot : x.1 = 0 := by
          have hx := x.2
          simp only [hj1, ↓reduceIte, Submodule.mem_bot] at hx
          exact hx
        simp only [hj, hj1, dite_true, dite_false, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.zero_apply, smul_zero, hxbot, map_zero]
      · simp [hj, hj1]
  span_range_divFrob := by
    rw [eq_top_iff]
    intro x _
    have hx : x = x • (1 : R) := (mul_one x).symm.trans (smul_eq_mul x 1).symm
    rw [hx]
    refine Submodule.smul_mem _ x (Submodule.subset_span ?_)
    refine Set.mem_iUnion.mpr ⟨⟨r, hr⟩, ⟨⟨1, by simp⟩, ?_⟩⟩
    simp

lemma FLModule.rankOne_isPureWeight (r : ℕ) (hr : r < p - 1) :
    (FLModule.rankOne R σ p r hr).IsPureWeight r where
  hr := hr
  fil_r := by simp [FLModule.rankOne]
  fil_succ := by
    have hnot : ¬ (r + 1 ≤ r) := by omega
    simp [FLModule.rankOne, hnot]

/-- The `AddSubgroup` `{x : P.fil r | P.divFrob r x = x.1}` of Frobenius-fixed weight-`r`
elements of a period target `P`. -/
def FLPeriodTarget.fixedFil (P : FLPeriodTarget R σ p G) (r : ℕ) (hr : r < p - 1) :
    AddSubgroup (P.fil r) where
  carrier := {x : P.fil r | P.divFrob r (Nat.le_of_lt hr) x = x.1}
  add_mem' {x y} hx hy := by
    change P.divFrob r (Nat.le_of_lt hr) (x + y) = x.1 + y.1
    rw [map_add, hx, hy]
  zero_mem' := map_zero (P.divFrob r (Nat.le_of_lt hr))
  neg_mem' {x} hx := by
    change P.divFrob r (Nat.le_of_lt hr) (-x) = -x.1
    rw [map_neg, hx]

/-- **Rank-1 Characterization of `T_cris^*`:**
`TcrisHom (FLModule.rankOne R σ p r hr) P ≃+ {x : P.fil r | P.divFrob r x = x.1}`
via evaluation at `1 : R`. -/
def TcrisHom.equivRankOne (P : FLPeriodTarget R σ p G) (r : ℕ) (hr : r < p - 1) :
    TcrisHom (FLModule.rankOne R σ p r hr) P ≃+ P.fixedFil r hr where
  toFun f :=
    ⟨⟨f.toLinearMap 1,
      f.map_fil r (Nat.le_of_lt hr) ⟨1, by simp [FLModule.rankOne], rfl⟩⟩, by
      have hc := f.comm_divFrob r (Nat.le_of_lt hr) ⟨1, by simp [FLModule.rankOne]⟩
      have h1 : (FLModule.rankOne R σ p r hr).divFrob r ⟨1, by simp [FLModule.rankOne]⟩ = 1 := by
        simp [FLModule.rankOne]
      rw [h1] at hc
      exact hc.symm⟩
  invFun x :=
    (TcrisHom.equivPureWeight (FLModule.rankOne_isPureWeight (R := R) (σ := σ) (p := p) r hr) P).symm
      ⟨{ toFun := fun c => c • x.1.1
         map_add' := fun a b => add_smul a b x.1.1
         map_smul' := fun a b => mul_smul a b x.1.1 },
       ⟨fun c => Submodule.smul_mem _ c x.1.2,
        fun c => by
          have hpf : (FLModule.rankOne R σ p r hr).pureFrob
              (FLModule.rankOne_isPureWeight r hr) c = σ c := by
            simp [FLModule.pureFrob, FLModule.rankOne]
          change ((FLModule.rankOne R σ p r hr).pureFrob
              (FLModule.rankOne_isPureWeight r hr) c) • x.1.1 =
            P.divFrob r (Nat.le_of_lt hr) (c • x.1)
          rw [hpf, map_smulₛₗ, x.2]⟩⟩
  left_inv f := by
    ext c
    change c • f.toLinearMap 1 = f.toLinearMap c
    rw [← map_smul, smul_eq_mul, mul_one]
  right_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    change (1 : R) • x.1.1 = x.1.1
    exact one_smul R x.1.1
  map_add' _ _ := rfl

lemma TcrisHom.equivRankOne_galAction (P : FLPeriodTarget R σ p G) (r : ℕ) (hr : r < p - 1)
    (g : G) (f : TcrisHom (FLModule.rankOne R σ p r hr) P) :
    (TcrisHom.equivRankOne P r hr (TcrisHom.galAction _ P g f)).1.1 =
      P.galAct g (TcrisHom.equivRankOne P r hr f).1.1 := rfl

end PureWeight

section RightExactness

/-- **Fundamental Exact Sequence Surjectivity** for a crystalline period target `P`:
for every weight `0 ≤ r ≤ p - 2`, the operator `φ_r - 1 : Fil^r P → P` is surjective. -/
def FLPeriodTarget.FundExactSurj (P : FLPeriodTarget R σ p G) : Prop :=
  ∀ (r : ℕ) (hr : r < p - 1) (y : P.Carrier),
    ∃ x : P.fil r, P.divFrob r (Nat.le_of_lt hr) x - x.1 = y

/-- **Right-exactness of `T_cris^*` on extensions by a rank-1 unit FL module:**
If `P` satisfies `FundExactSurj`, then for every strict short exact sequence
`0 → A → E → R(r) → 0` (`r < p - 1`), `TcrisHom.map P S.ι : TcrisHom E P →+ TcrisHom A P`
is surjective. -/
theorem TcrisHom.map_surjective_of_rankOne {A E : FLModule R σ p} {r : ℕ} (hr : r < p - 1)
    (P : FLPeriodTarget R σ p G) (hP : P.FundExactSurj)
    (S : FLModule.StrictShortExact A E (FLModule.rankOne R σ p r hr)) :
    Function.Surjective (TcrisHom.map P S.ι) := by
  intro f
  -- Step 1: Pick a filtered lift `e₀ ∈ E.fil r` of `1 ∈ Fil^r R(r)` using `S.strict_π r`.
  have h1 : (1 : R) ∈ Submodule.map S.π.toLinearMap (E.fil r) := by
    rw [S.strict_π r]; simp [FLModule.rankOne]
  rcases h1 with ⟨e₀, he₀_fil, he₀_π⟩
  let s : (FLModule.rankOne R σ p r hr).Carrier →ₗ[R] E.Carrier :=
    { toFun := fun c => c • e₀
      map_add' := fun a b => add_smul a b e₀
      map_smul' := fun a b => mul_smul a b e₀ }
  have hs_sec : S.π.toLinearMap.comp s = LinearMap.id := by
    apply LinearMap.ext
    intro c
    change S.π.toLinearMap (c • e₀) = c
    rw [map_smul, he₀_π, smul_eq_mul, mul_one]
  have hs_fil : ∀ j : ℕ, Submodule.map s ((FLModule.rankOne R σ p r hr).fil j) ≤ E.fil j := by
    intro j
    rintro _ ⟨c, hc, rfl⟩
    by_cases hj : j ≤ r
    · exact Submodule.smul_mem _ c (E.fil_antitone hj he₀_fil)
    · simp only [FLModule.rankOne, hj, ↓reduceIte] at hc
      rw [(Submodule.mem_bot R).mp hc, map_zero]; exact Submodule.zero_mem _
  -- Step 2: Extract `a₀ ∈ A` such that `E.divFrob r e₀ - e₀ = S.ι a₀`.
  have hdiff_ker : E.divFrob r ⟨e₀, he₀_fil⟩ - e₀ ∈ LinearMap.ker S.π.toLinearMap := by
    rw [LinearMap.mem_ker, map_sub, S.π.comm_divFrob r ⟨e₀, he₀_fil⟩]
    have hsub : (⟨S.π.toLinearMap e₀, S.π.map_fil r ⟨e₀, he₀_fil, rfl⟩⟩ :
        (FLModule.rankOne R σ p r hr).fil r) = ⟨1, by simp [FLModule.rankOne]⟩ :=
      Subtype.ext he₀_π
    rw [hsub]
    have h1f : (FLModule.rankOne R σ p r hr).divFrob r ⟨1, by simp [FLModule.rankOne]⟩ = 1 := by
      simp [FLModule.rankOne]
    rw [h1f, he₀_π, sub_self]
  rw [← S.exact] at hdiff_ker
  rcases hdiff_ker with ⟨a₀, ha₀⟩
  -- Step 3: Solve `φ_r(x₀) - x₀ = f(a₀)` in `P.fil r` using `hP`.
  obtain ⟨x₀, hx₀⟩ := hP r hr (f.toLinearMap a₀)
  -- Step 4: Construct the retraction `rRet : E →ₗ[R] A` with `S.ι (rRet e) = e - s (S.π e)`.
  have hker : ∀ e : E.Carrier, e - s (S.π.toLinearMap e) ∈ LinearMap.range S.ι.toLinearMap := by
    intro e
    rw [S.exact, LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply, hs_sec,
      LinearMap.id_apply, sub_self]
  let eA : A.Carrier ≃ₗ[R] LinearMap.range S.ι.toLinearMap :=
    LinearEquiv.ofInjective S.ι.toLinearMap S.inj
  let rRet : E.Carrier →ₗ[R] A.Carrier :=
    { toFun := fun e => eA.symm ⟨e - s (S.π.toLinearMap e), hker e⟩
      map_add' := fun x y => by
        apply S.inj
        have h1 : S.ι.toLinearMap (eA.symm ⟨x + y - s (S.π.toLinearMap (x + y)), hker (x + y)⟩) =
            x + y - s (S.π.toLinearMap (x + y)) := congrArg Subtype.val (eA.apply_symm_apply _)
        have h2 : S.ι.toLinearMap (eA.symm ⟨x - s (S.π.toLinearMap x), hker x⟩) =
            x - s (S.π.toLinearMap x) := congrArg Subtype.val (eA.apply_symm_apply _)
        have h3 : S.ι.toLinearMap (eA.symm ⟨y - s (S.π.toLinearMap y), hker y⟩) =
            y - s (S.π.toLinearMap y) := congrArg Subtype.val (eA.apply_symm_apply _)
        rw [h1, map_add S.ι.toLinearMap, h2, h3, map_add, map_add]; abel
      map_smul' := fun c x => by
        apply S.inj
        have h1 : S.ι.toLinearMap (eA.symm ⟨c • x - s (S.π.toLinearMap (c • x)), hker (c • x)⟩) =
            c • x - s (S.π.toLinearMap (c • x)) := congrArg Subtype.val (eA.apply_symm_apply _)
        have h2 : S.ι.toLinearMap (eA.symm ⟨x - s (S.π.toLinearMap x), hker x⟩) =
            x - s (S.π.toLinearMap x) := congrArg Subtype.val (eA.apply_symm_apply _)
        simp only [RingHom.id_apply]
        rw [h1, map_smul S.ι.toLinearMap, h2, map_smul, map_smul, smul_sub] }
  have hι_rRet : ∀ e : E.Carrier, S.ι.toLinearMap (rRet e) = e - s (S.π.toLinearMap e) :=
    fun e => congrArg Subtype.val (eA.apply_symm_apply _)
  have hπ_ι : ∀ a : A.Carrier, S.π.toLinearMap (S.ι.toLinearMap a) = 0 := fun a =>
    LinearMap.mem_ker.mp (S.exact ▸ ⟨a, rfl⟩)
  have hrRet_ι : ∀ a : A.Carrier, rRet (S.ι.toLinearMap a) = a := fun a => by
    apply S.inj; rw [hι_rRet, hπ_ι, map_zero, sub_zero]
  have hrRet_fil : ∀ (j : ℕ) (e : E.Carrier), e ∈ E.fil j → rRet e ∈ A.fil j := by
    intro j e he
    have hsub : e - s (S.π.toLinearMap e) ∈ E.fil j ⊓ LinearMap.range S.ι.toLinearMap :=
      ⟨Submodule.sub_mem _ he (hs_fil j ⟨S.π.toLinearMap e, S.π.map_fil j ⟨e, he, rfl⟩, rfl⟩),
       hker e⟩
    rw [← S.strict_ι j] at hsub
    rcases hsub with ⟨a, ha, hae⟩
    have hra : rRet e = a := S.inj ((hι_rRet e).trans hae.symm)
    rwa [hra]
  -- Step 5: Define `g : E → P` by `g(e) = f(rRet e) + (S.π e) • x₀`.
  let gLin : E.Carrier →ₗ[R] P.Carrier :=
    { toFun := fun e => f.toLinearMap (rRet e) + S.π.toLinearMap e • x₀.1
      map_add' := fun x y => by rw [map_add, map_add, map_add, add_smul]; abel
      map_smul' := fun c x => by
        simp only [RingHom.id_apply, map_smul, smul_add, smul_eq_mul, mul_smul] }
  have hg_ι : ∀ a : A.Carrier, gLin (S.ι.toLinearMap a) = f.toLinearMap a := fun a => by
    change f.toLinearMap (rRet (S.ι.toLinearMap a)) + S.π.toLinearMap (S.ι.toLinearMap a) • x₀.1 = _
    rw [hrRet_ι, hπ_ι, zero_smul, add_zero]
  have hg_e0 : gLin e₀ = x₀.1 := by
    change f.toLinearMap (rRet e₀) + S.π.toLinearMap e₀ • x₀.1 = x₀.1
    have hr0 : rRet e₀ = 0 := by
      apply S.inj
      rw [hι_rRet, he₀_π, map_zero]
      change e₀ - (1 : R) • e₀ = 0
      rw [one_smul, sub_self]
    rw [hr0, map_zero, he₀_π, one_smul, zero_add]
  have hg_fil : ∀ (j : ℕ), j ≤ p - 1 → Submodule.map gLin (E.fil j) ≤ P.fil j := by
    intro j hj
    rintro _ ⟨e, he, rfl⟩
    have h1 : f.toLinearMap (rRet e) ∈ P.fil j :=
      f.map_fil j hj ⟨rRet e, hrRet_fil j e he, rfl⟩
    have h2 : S.π.toLinearMap e • x₀.1 ∈ P.fil j := by
      by_cases hjr : j ≤ r
      · exact Submodule.smul_mem _ (S.π.toLinearMap e) (P.fil_antitone hjr x₀.2)
      · have hπe : S.π.toLinearMap e ∈ (FLModule.rankOne R σ p r hr).fil j :=
          S.π.map_fil j ⟨e, he, rfl⟩
        simp only [FLModule.rankOne, hjr, ↓reduceIte, Submodule.mem_bot] at hπe
        rw [hπe, zero_smul]
        exact Submodule.zero_mem _
    exact Submodule.add_mem _ h1 h2
  -- Key check: `gLin (E.divFrob j e₀) = P.divFrob j ⟨x₀, _⟩` for all `j ≤ r`.
  have hg_divFrob_e0 : ∀ (k j : ℕ) (hjk : j + k = r) (hj : j ≤ p - 1),
      gLin (E.divFrob j ⟨e₀, E.fil_antitone (by omega) he₀_fil⟩) =
        P.divFrob j hj ⟨x₀.1, P.fil_antitone (by omega) x₀.2⟩ := by
    intro k
    induction k with
    | zero =>
      intro j hjk hj
      have hjr' : j = r := by omega
      subst hjr'
      have he_eq : E.divFrob j ⟨e₀, he₀_fil⟩ = S.ι.toLinearMap a₀ + e₀ := by
        rw [ha₀, sub_add_cancel]
      rw [he_eq, map_add, hg_ι, hg_e0, ← hx₀, sub_add_cancel]
    | succ k ih =>
      intro j hjk hj
      have hM_succ := E.divFrob_succ j ⟨e₀, E.fil_antitone (by omega) he₀_fil⟩
      have hP_succ := P.divFrob_succ j (by omega) ⟨x₀.1, P.fil_antitone (by omega) x₀.2⟩
      rw [hM_succ, map_nsmul, hP_succ]
      congr 1
      exact ih (j + 1) (by omega) (by omega)
  refine ⟨{
    toLinearMap := gLin
    map_fil := hg_fil
    comm_divFrob := fun j hj e => by
      -- Decompose `e = S.ι (rRet e) + (S.π e) • e₀`.
      have hdecomp : e.1 = S.ι.toLinearMap (rRet e.1) + S.π.toLinearMap e.1 • e₀ := by
        rw [hι_rRet]; change e.1 = (e.1 - S.π.toLinearMap e.1 • e₀) + S.π.toLinearMap e.1 • e₀
        rw [sub_add_cancel]
      have ha_fil : rRet e.1 ∈ A.fil j := hrRet_fil j e.1 e.2
      by_cases hjr : j ≤ r
      · have he_sub : e = ⟨S.ι.toLinearMap (rRet e.1), S.ι.map_fil j ⟨rRet e.1, ha_fil, rfl⟩⟩ +
            S.π.toLinearMap e.1 • ⟨e₀, E.fil_antitone hjr he₀_fil⟩ := Subtype.ext hdecomp
        rw [he_sub, map_add, map_smulₛₗ, map_add, map_smul, ← S.ι.comm_divFrob j ⟨rRet e.1, ha_fil⟩,
          hg_ι, f.comm_divFrob j hj ⟨rRet e.1, ha_fil⟩, hg_divFrob_e0 (r - j) j (by omega) hj]
        have hP_sub : (⟨gLin (S.ι.toLinearMap (rRet e.1) + S.π.toLinearMap e.1 • e₀),
            hg_fil j hj ⟨e.1, e.2, congrArg gLin hdecomp⟩⟩ : P.fil j) =
            ⟨f.toLinearMap (rRet e.1), f.map_fil j hj ⟨rRet e.1, ha_fil, rfl⟩⟩ +
            S.π.toLinearMap e.1 • ⟨x₀.1, P.fil_antitone hjr x₀.2⟩ := by
          apply Subtype.ext
          change gLin (S.ι.toLinearMap (rRet e.1) + S.π.toLinearMap e.1 • e₀) =
            f.toLinearMap (rRet e.1) + S.π.toLinearMap e.1 • x₀.1
          rw [map_add, map_smul, hg_ι, hg_e0]
        change P.divFrob j hj ⟨f.toLinearMap (rRet e.1), _⟩ +
            σ (S.π.toLinearMap e.1) • P.divFrob j hj ⟨x₀.1, _⟩ =
          P.divFrob j hj ⟨gLin (S.ι.toLinearMap (rRet e.1) + S.π.toLinearMap e.1 • e₀), _⟩
        rw [hP_sub, map_add, map_smulₛₗ]
      · -- `j > r`: `S.π e.1 = 0`, so `e = S.ι (rRet e.1)`.
        have hπ0 : S.π.toLinearMap e.1 = 0 := by
          have hmem := S.π.map_fil j ⟨e.1, e.2, rfl⟩
          simp only [FLModule.rankOne, hjr, ↓reduceIte] at hmem
          exact (Submodule.mem_bot R).mp hmem
        let a : A.Carrier := rRet e.1
        have ha_eq : e = ⟨S.ι.toLinearMap a, S.ι.map_fil j ⟨a, ha_fil, rfl⟩⟩ := by
          apply Subtype.ext
          change e.1 = S.ι.toLinearMap a
          rw [hdecomp, hπ0, zero_smul, add_zero]
        rw [ha_eq, ← S.ι.comm_divFrob j ⟨a, ha_fil⟩, hg_ι, f.comm_divFrob j hj ⟨a, ha_fil⟩]
        congr 1
        apply Subtype.ext
        exact (hg_ι a).symm
  }, ?_⟩
  ext a
  exact hg_ι a

/-- **Right-exactness of `T_cris^*` on extensions by any finite-rank free pure-weight-`r`
FL module with trivial Frobenius (`Φ^r(b_k) = b_k` on a basis):** -/
theorem TcrisHom.map_surjective_of_freePureWeight {A E B : FLModule R σ p} {r : ℕ}
    (hB : B.IsPureWeight r) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R B.Carrier)
    (hb_frob : ∀ k : ι, B.pureFrob hB (b k) = b k)
    (P : FLPeriodTarget R σ p G) (hP : P.FundExactSurj)
    (S : FLModule.StrictShortExact A E B) :
    Function.Surjective (TcrisHom.map P S.ι) := by
  intro f
  -- Step 1: Lift each basis vector `b k ∈ B.fil r` to `e₀ k ∈ E.fil r` via `S.strict_π r`.
  have hlift : ∀ k : ι, ∃ e : E.Carrier, e ∈ E.fil r ∧ S.π.toLinearMap e = b k := by
    intro k
    have hk : b k ∈ Submodule.map S.π.toLinearMap (E.fil r) := by
      rw [S.strict_π r, hB.fil_r]; trivial
    rcases hk with ⟨e, he, hpe⟩
    exact ⟨e, he, hpe⟩
  choose e₀ he₀_fil he₀_π using hlift
  let s : B.Carrier →ₗ[R] E.Carrier := b.constr R e₀
  have hs_sec : S.π.toLinearMap.comp s = LinearMap.id := by
    apply b.ext
    intro k
    change S.π.toLinearMap (b.constr R e₀ (b k)) = b k
    rw [Module.Basis.constr_basis, he₀_π k]
  have hs_fil : ∀ j : ℕ, Submodule.map s (B.fil j) ≤ E.fil j := by
    intro j
    rintro _ ⟨y, hy, rfl⟩
    by_cases hj : j ≤ r
    · rw [← b.sum_repr y, map_sum]
      refine Submodule.sum_mem _ fun k _ => ?_
      rw [map_smul]
      change (b.repr y k) • b.constr R e₀ (b k) ∈ E.fil j
      rw [Module.Basis.constr_basis]
      exact Submodule.smul_mem _ _ (E.fil_antitone hj (he₀_fil k))
    · have hbot : B.fil j = ⊥ := hB.fil_eq_bot_of_gt (by omega)
      have hy' : y ∈ (⊥ : Submodule R B.Carrier) := hbot ▸ hy
      rw [(Submodule.mem_bot R).mp hy', map_zero]; exact Submodule.zero_mem _
  -- Step 2: For each `k : ι`, extract `a₀ k ∈ A` with `E.divFrob r (e₀ k) - e₀ k = S.ι (a₀ k)`
  -- and solve `φ_r(x₀ k) - x₀ k = f (a₀ k)` in `P.fil r`.
  have hex_a : ∀ k : ι, ∃ a : A.Carrier, S.ι.toLinearMap a = E.divFrob r ⟨e₀ k, he₀_fil k⟩ - e₀ k := by
    intro k
    have hker : E.divFrob r ⟨e₀ k, he₀_fil k⟩ - e₀ k ∈ LinearMap.ker S.π.toLinearMap := by
      rw [LinearMap.mem_ker, map_sub, S.π.comm_divFrob r ⟨e₀ k, he₀_fil k⟩]
      have hsub : (⟨S.π.toLinearMap (e₀ k), S.π.map_fil r ⟨e₀ k, he₀_fil k, rfl⟩⟩ : B.fil r) =
          ⟨b k, hB.fil_r.symm ▸ trivial⟩ := Subtype.ext (he₀_π k)
      rw [hsub]
      change B.pureFrob hB (b k) - S.π.toLinearMap (e₀ k) = 0
      rw [hb_frob k, he₀_π k, sub_self]
    rw [← S.exact] at hker
    exact hker
  choose a₀ ha₀ using hex_a
  have hex_x : ∀ k : ι, ∃ x : P.fil r, P.divFrob r (Nat.le_of_lt hB.hr) x - x.1 = f.toLinearMap (a₀ k) :=
    fun k => hP r hB.hr (f.toLinearMap (a₀ k))
  choose x₀ hx₀ using hex_x
  -- Step 3: Build retraction `rRet : E →ₗ[R] A` and lift `gLin(e) = f(rRet e) + h(S.π e)`.
  have hker : ∀ e : E.Carrier, e - s (S.π.toLinearMap e) ∈ LinearMap.range S.ι.toLinearMap := by
    intro e
    rw [S.exact, LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply, hs_sec,
      LinearMap.id_apply, sub_self]
  let eA : A.Carrier ≃ₗ[R] LinearMap.range S.ι.toLinearMap :=
    LinearEquiv.ofInjective S.ι.toLinearMap S.inj
  let rRet : E.Carrier →ₗ[R] A.Carrier :=
    { toFun := fun e => eA.symm ⟨e - s (S.π.toLinearMap e), hker e⟩
      map_add' := fun x y => by
        apply S.inj
        have h1 : S.ι.toLinearMap (eA.symm ⟨x + y - s (S.π.toLinearMap (x + y)), hker (x + y)⟩) =
            x + y - s (S.π.toLinearMap (x + y)) := congrArg Subtype.val (eA.apply_symm_apply _)
        have h2 : S.ι.toLinearMap (eA.symm ⟨x - s (S.π.toLinearMap x), hker x⟩) =
            x - s (S.π.toLinearMap x) := congrArg Subtype.val (eA.apply_symm_apply _)
        have h3 : S.ι.toLinearMap (eA.symm ⟨y - s (S.π.toLinearMap y), hker y⟩) =
            y - s (S.π.toLinearMap y) := congrArg Subtype.val (eA.apply_symm_apply _)
        rw [h1, map_add S.ι.toLinearMap, h2, h3, map_add, map_add]; abel
      map_smul' := fun c x => by
        apply S.inj
        have h1 : S.ι.toLinearMap (eA.symm ⟨c • x - s (S.π.toLinearMap (c • x)), hker (c • x)⟩) =
            c • x - s (S.π.toLinearMap (c • x)) := congrArg Subtype.val (eA.apply_symm_apply _)
        have h2 : S.ι.toLinearMap (eA.symm ⟨x - s (S.π.toLinearMap x), hker x⟩) =
            x - s (S.π.toLinearMap x) := congrArg Subtype.val (eA.apply_symm_apply _)
        simp only [RingHom.id_apply]
        rw [h1, map_smul S.ι.toLinearMap, h2, map_smul, map_smul, smul_sub] }
  have hι_rRet : ∀ e : E.Carrier, S.ι.toLinearMap (rRet e) = e - s (S.π.toLinearMap e) :=
    fun e => congrArg Subtype.val (eA.apply_symm_apply _)
  have hπ_ι : ∀ a : A.Carrier, S.π.toLinearMap (S.ι.toLinearMap a) = 0 := fun a =>
    LinearMap.mem_ker.mp (S.exact ▸ ⟨a, rfl⟩)
  have hrRet_ι : ∀ a : A.Carrier, rRet (S.ι.toLinearMap a) = a := fun a => by
    apply S.inj; rw [hι_rRet, hπ_ι, map_zero, sub_zero]
  have hrRet_fil : ∀ (j : ℕ) (e : E.Carrier), e ∈ E.fil j → rRet e ∈ A.fil j := by
    intro j e he
    have hsub : e - s (S.π.toLinearMap e) ∈ E.fil j ⊓ LinearMap.range S.ι.toLinearMap :=
      ⟨Submodule.sub_mem _ he (hs_fil j ⟨S.π.toLinearMap e, S.π.map_fil j ⟨e, he, rfl⟩, rfl⟩),
       hker e⟩
    rw [← S.strict_ι j] at hsub
    rcases hsub with ⟨a, ha, hae⟩
    have hra : rRet e = a := S.inj ((hι_rRet e).trans hae.symm)
    rwa [hra]
  let hLin : B.Carrier →ₗ[R] P.Carrier := b.constr R (fun k => (x₀ k).1)
  let gLin : E.Carrier →ₗ[R] P.Carrier := f.toLinearMap.comp rRet + hLin.comp S.π.toLinearMap
  have hg_ι : ∀ a : A.Carrier, gLin (S.ι.toLinearMap a) = f.toLinearMap a := fun a => by
    simp only [gLin, LinearMap.add_apply, LinearMap.comp_apply, hrRet_ι, hπ_ι, map_zero, add_zero]
  have hg_e0 : ∀ k : ι, gLin (e₀ k) = (x₀ k).1 := fun k => by
    have hr0 : rRet (e₀ k) = 0 := by
      apply S.inj
      rw [hι_rRet, he₀_π k, map_zero]
      change e₀ k - b.constr R e₀ (b k) = 0
      rw [Module.Basis.constr_basis, sub_self]
    simp only [gLin, LinearMap.add_apply, LinearMap.comp_apply, hr0, map_zero, zero_add,
      he₀_π k, hLin, Module.Basis.constr_basis]
  have hg_fil : ∀ (j : ℕ), j ≤ p - 1 → Submodule.map gLin (E.fil j) ≤ P.fil j := by
    intro j hj
    rintro _ ⟨e, he, rfl⟩
    have h1 : f.toLinearMap (rRet e) ∈ P.fil j :=
      f.map_fil j hj ⟨rRet e, hrRet_fil j e he, rfl⟩
    have h2 : hLin (S.π.toLinearMap e) ∈ P.fil j := by
      by_cases hjr : j ≤ r
      · rw [← b.sum_repr (S.π.toLinearMap e), map_sum]
        refine Submodule.sum_mem _ fun k _ => ?_
        rw [map_smul]
        change (b.repr (S.π.toLinearMap e) k) • hLin (b k) ∈ P.fil j
        simp only [hLin, Module.Basis.constr_basis]
        exact Submodule.smul_mem _ _ (P.fil_antitone hjr (x₀ k).2)
      · have hbot : B.fil j = ⊥ := hB.fil_eq_bot_of_gt (by omega)
        have hπe := S.π.map_fil j ⟨e, he, rfl⟩
        rw [hbot, Submodule.mem_bot] at hπe
        rw [hπe, map_zero]; exact Submodule.zero_mem _
    exact Submodule.add_mem _ h1 h2
  have hg_divFrob_e0 : ∀ (k : ι) (m j : ℕ) (hjm : j + m = r) (hj : j ≤ p - 1),
      gLin (E.divFrob j ⟨e₀ k, E.fil_antitone (by omega) (he₀_fil k)⟩) =
        P.divFrob j hj ⟨(x₀ k).1, P.fil_antitone (by omega) (x₀ k).2⟩ := by
    intro k m
    induction m with
    | zero =>
      intro j hjm hj
      have hjr' : j = r := by omega
      subst hjr'
      have he_eq : E.divFrob j ⟨e₀ k, he₀_fil k⟩ = S.ι.toLinearMap (a₀ k) + e₀ k := by
        rw [ha₀ k, sub_add_cancel]
      rw [he_eq, map_add, hg_ι, hg_e0 k, ← hx₀ k, sub_add_cancel]
    | succ m ih =>
      intro j hjm hj
      have hr_lt := hB.hr
      have hM_succ := E.divFrob_succ j ⟨e₀ k, E.fil_antitone (by omega) (he₀_fil k)⟩
      have hP_succ := P.divFrob_succ j (by omega) ⟨(x₀ k).1, P.fil_antitone (by omega) (x₀ k).2⟩
      rw [hM_succ, map_nsmul, hP_succ]
      congr 1
      exact ih (j + 1) (by omega) (by omega)
  refine ⟨{
    toLinearMap := gLin
    map_fil := hg_fil
    comm_divFrob := fun j hj e => by
      have ha_fil : rRet e.1 ∈ A.fil j := hrRet_fil j e.1 e.2
      by_cases hjr : j ≤ r
      · have hdecomp : e.1 = S.ι.toLinearMap (rRet e.1) +
            ∑ k : ι, (b.repr (S.π.toLinearMap e.1) k) • e₀ k := by
          have hs_sum : s (S.π.toLinearMap e.1) = ∑ k : ι, (b.repr (S.π.toLinearMap e.1) k) • e₀ k := by
            conv_lhs => rw [← b.sum_repr (S.π.toLinearMap e.1)]
            rw [map_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [map_smul]
            simp [s]
          rw [hι_rRet, ← hs_sum, sub_add_cancel]
        have he_sub : e = ⟨S.ι.toLinearMap (rRet e.1), S.ι.map_fil j ⟨rRet e.1, ha_fil, rfl⟩⟩ +
            ∑ k : ι, (b.repr (S.π.toLinearMap e.1) k) • ⟨e₀ k, E.fil_antitone hjr (he₀_fil k)⟩ := by
          apply Subtype.ext
          rw [Submodule.coe_add, AddSubmonoidClass.coe_finsetSum]
          exact hdecomp
        rw [he_sub, map_add, map_sum, map_add, map_sum, ← S.ι.comm_divFrob j ⟨rRet e.1, ha_fil⟩,
          hg_ι, f.comm_divFrob j hj ⟨rRet e.1, ha_fil⟩]
        have hsum_eq : ∑ k : ι, gLin (E.divFrob j
            ((b.repr (S.π.toLinearMap e.1) k) • ⟨e₀ k, E.fil_antitone hjr (he₀_fil k)⟩)) =
            ∑ k : ι, P.divFrob j hj
              ((b.repr (S.π.toLinearMap e.1) k) • ⟨(x₀ k).1, P.fil_antitone hjr (x₀ k).2⟩) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [map_smulₛₗ, map_smul, map_smulₛₗ, hg_divFrob_e0 k (r - j) j (by omega) hj]
        rw [hsum_eq, ← map_sum, ← map_add]
        congr 1
        apply Subtype.ext
        rw [Submodule.coe_add, AddSubmonoidClass.coe_finsetSum]
        let lhsE : E.fil j := ⟨S.ι.toLinearMap (rRet e.1), S.ι.map_fil j ⟨rRet e.1, ha_fil, rfl⟩⟩ +
            ∑ k : ι, (b.repr (S.π.toLinearMap e.1) k) • ⟨e₀ k, E.fil_antitone hjr (he₀_fil k)⟩
        have hcoe : lhsE.1 =
            S.ι.toLinearMap (rRet e.1) + ∑ k : ι, (b.repr (S.π.toLinearMap e.1) k) • e₀ k := by
          change (⟨S.ι.toLinearMap (rRet e.1), _⟩ +
            ∑ k : ι, (b.repr (S.π.toLinearMap e.1) k) • (⟨e₀ k, _⟩ : E.fil j) : E.fil j).1 = _
          rw [Submodule.coe_add, AddSubmonoidClass.coe_finsetSum]
          rfl
        change f.toLinearMap (rRet e.1) + ∑ k : ι, (b.repr (S.π.toLinearMap e.1) k) • (x₀ k).1 =
          gLin lhsE.1
        rw [hcoe, map_add, map_sum, hg_ι]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_smul, hg_e0 k]
      · have hbot : B.fil j = ⊥ := hB.fil_eq_bot_of_gt (by omega)
        have hπ0 : S.π.toLinearMap e.1 = 0 := by
          have hmem : S.π.toLinearMap e.1 ∈ (⊥ : Submodule R B.Carrier) :=
            hbot ▸ S.π.map_fil j ⟨e.1, e.2, rfl⟩
          exact (Submodule.mem_bot R).mp hmem
        have he_eq : e = ⟨S.ι.toLinearMap (rRet e.1), S.ι.map_fil j ⟨rRet e.1, ha_fil, rfl⟩⟩ := by
          apply Subtype.ext
          change e.1 = S.ι.toLinearMap (rRet e.1)
          rw [hι_rRet, hπ0, map_zero, sub_zero]
        rw [he_eq, ← S.ι.comm_divFrob j ⟨rRet e.1, ha_fil⟩, hg_ι, f.comm_divFrob j hj ⟨rRet e.1, ha_fil⟩]
        congr 1
        apply Subtype.ext
        exact (hg_ι (rRet e.1)).symm
  }, ?_⟩
  ext a
  exact hg_ι a

end RightExactness

section Devissage

/-- Given a strict short exact sequence `S : StrictShortExact A E B` and a strict short exact
sequence `S_B : StrictShortExact B₁ B B₂`, the preimage `E₁ = π⁻¹(im ι_B)` is an `FLModule R σ p`
fitting into strict short exact sequences `0 → A → E₁ → B₁ → 0` and `0 → E₁ → E → B₂ → 0`. -/
def FLModule.preimageSub {A E B B₁ B₂ : FLModule R σ p}
    (S : FLModule.StrictShortExact A E B)
    (SB : FLModule.StrictShortExact B₁ B B₂) : Submodule R E.Carrier :=
  Submodule.comap S.π.toLinearMap (LinearMap.range SB.ι.toLinearMap)

/-- The preimage `π⁻¹(im ι_B)` as a `FLModule R σ p`. -/
def FLModule.preimageFL {A E B B₁ B₂ : FLModule R σ p}
    (S : FLModule.StrictShortExact A E B)
    (SB : FLModule.StrictShortExact B₁ B B₂) : FLModule R σ p where
  Carrier := FLModule.preimageSub S SB
  fil i := (E.fil i).submoduleOf (FLModule.preimageSub S SB)
  fil_zero := by ext x; change x.1 ∈ E.fil 0 ↔ True; rw [E.fil_zero]; simp
  fil_top := by
    ext x; change x.1 ∈ E.fil (p - 1) ↔ x = 0
    rw [E.fil_top, Submodule.mem_bot]
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  fil_antitone _ _ h _ hx := E.fil_antitone h hx
  divFrob i :=
    { toFun := fun x => ⟨E.divFrob i ⟨x.1.1, x.2⟩, by
        change S.π.toLinearMap (E.divFrob i ⟨x.1.1, x.2⟩) ∈ LinearMap.range SB.ι.toLinearMap
        rw [S.π.comm_divFrob]
        have hmem : S.π.toLinearMap x.1.1 ∈ B.fil i ⊓ LinearMap.range SB.ι.toLinearMap :=
          ⟨S.π.map_fil i ⟨x.1.1, x.2, rfl⟩, x.1.2⟩
        rw [← SB.strict_ι i] at hmem
        rcases hmem with ⟨b₁, hb₁, hbeq⟩
        refine ⟨B₁.divFrob i ⟨b₁, hb₁⟩, ?_⟩
        rw [SB.ι.comm_divFrob]
        congr 1
        exact Subtype.ext hbeq⟩
      map_add' := fun x y => Subtype.ext (map_add (E.divFrob i) ⟨x.1.1, x.2⟩ ⟨y.1.1, y.2⟩)
      map_smul' := fun c x => Subtype.ext (map_smulₛₗ (E.divFrob i) c ⟨x.1.1, x.2⟩) }
  divFrob_succ i x := Subtype.ext (E.divFrob_succ i ⟨x.1.1, x.2⟩)
  span_range_divFrob := by
    let P := FLModule.preimageSub S SB
    let Sp : Submodule R P := Submodule.span R
      (⋃ i : Fin (p - 1), Set.range (fun x : ↥((E.fil i.1).submoduleOf P) =>
        (⟨E.divFrob i.1 ⟨x.1.1, x.2⟩, by
          change S.π.toLinearMap (E.divFrob i.1 ⟨x.1.1, x.2⟩) ∈ LinearMap.range SB.ι.toLinearMap
          rw [S.π.comm_divFrob]
          have hmem : S.π.toLinearMap x.1.1 ∈ B.fil i.1 ⊓ LinearMap.range SB.ι.toLinearMap :=
            ⟨S.π.map_fil i.1 ⟨x.1.1, x.2, rfl⟩, x.1.2⟩
          rw [← SB.strict_ι i.1] at hmem
          rcases hmem with ⟨b₁, hb₁, hbeq⟩
          exact ⟨B₁.divFrob i.1 ⟨b₁, hb₁⟩, by rw [SB.ι.comm_divFrob]; congr 1; exact Subtype.ext hbeq⟩⟩ : P)))
    change Sp = ⊤
    have hA_mem : ∀ a : A.Carrier, S.ι.toLinearMap a ∈ P := fun a => by
      change S.π.toLinearMap (S.ι.toLinearMap a) ∈ LinearMap.range SB.ι.toLinearMap
      have h0 : S.π.toLinearMap (S.ι.toLinearMap a) = 0 :=
        LinearMap.mem_ker.mp (S.exact ▸ ⟨a, rfl⟩)
      rw [h0]; exact Submodule.zero_mem _
    have hA : ∀ a : A.Carrier, (⟨S.ι.toLinearMap a, hA_mem a⟩ : P) ∈ Sp := by
      have hmem : ∀ a ∈ Submodule.span R (⋃ i : Fin (p - 1), Set.range (A.divFrob i.1)),
          (⟨S.ι.toLinearMap a, hA_mem a⟩ : P) ∈ Sp := by
        intro a ha
        refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
        · rintro _ ⟨_, ⟨i, rfl⟩, ⟨a', rfl⟩⟩
          refine Submodule.subset_span ?_
          refine Set.mem_iUnion.mpr ⟨i, ⟨⟨⟨S.ι.toLinearMap a'.1, hA_mem a'.1⟩,
            S.ι.map_fil i.1 ⟨a'.1, a'.2, rfl⟩⟩, ?_⟩⟩
          exact Subtype.ext (S.ι.comm_divFrob i.1 a').symm
        · convert Submodule.zero_mem Sp using 1
          apply Subtype.ext; change S.ι.toLinearMap 0 = 0; exact map_zero S.ι.toLinearMap
        · intro x y _ _ hx hy
          convert Submodule.add_mem Sp hx hy using 1
          apply Subtype.ext; change S.ι.toLinearMap (x + y) = S.ι.toLinearMap x + S.ι.toLinearMap y
          exact map_add S.ι.toLinearMap x y
        · intro r x _ hx
          convert Submodule.smul_mem Sp r hx using 1
          apply Subtype.ext; change S.ι.toLinearMap (r • x) = r • S.ι.toLinearMap x
          exact map_smul S.ι.toLinearMap r x
      intro a
      exact hmem a (by rw [A.span_range_divFrob]; trivial)
    have hB₁ : ∀ b₁ : B₁.Carrier, ∃ (e₀ : E.Carrier) (h₀ : S.π.toLinearMap e₀ = SB.ι.toLinearMap b₁),
        (⟨e₀, ⟨b₁, h₀.symm⟩⟩ : P) ∈ Sp := by
      have hmem : ∀ b₁ ∈ Submodule.span R (⋃ i : Fin (p - 1), Set.range (B₁.divFrob i.1)),
          ∃ (e₀ : E.Carrier) (h₀ : S.π.toLinearMap e₀ = SB.ι.toLinearMap b₁),
            (⟨e₀, ⟨b₁, h₀.symm⟩⟩ : P) ∈ Sp := by
        intro b₁ hb₁
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hb₁
        · rintro _ ⟨_, ⟨i, rfl⟩, ⟨y, rfl⟩⟩
          have hyB : SB.ι.toLinearMap y.1 ∈ B.fil i.1 := SB.ι.map_fil i.1 ⟨y.1, y.2, rfl⟩
          rw [← S.strict_π i.1] at hyB
          rcases hyB with ⟨e', he', he'eq⟩
          have hdiv : S.π.toLinearMap (E.divFrob i.1 ⟨e', he'⟩) =
              SB.ι.toLinearMap (B₁.divFrob i.1 y) := by
            rw [S.π.comm_divFrob, SB.ι.comm_divFrob]
            congr 1; exact Subtype.ext he'eq
          refine ⟨E.divFrob i.1 ⟨e', he'⟩, hdiv, Submodule.subset_span ?_⟩
          refine Set.mem_iUnion.mpr ⟨i, ⟨⟨⟨e', ⟨y.1, he'eq.symm⟩⟩, he'⟩, rfl⟩⟩
        · exact ⟨0, by rw [map_zero, map_zero], Submodule.zero_mem Sp⟩
        · rintro x y _ _ ⟨ex, hx, hmx⟩ ⟨ey, hy, hmy⟩
          refine ⟨ex + ey, by rw [map_add, map_add, hx, hy], Submodule.add_mem Sp hmx hmy⟩
        · rintro r x _ ⟨ex, hx, hmx⟩
          refine ⟨r • ex, by rw [map_smul, map_smul, hx], Submodule.smul_mem Sp r hmx⟩
      intro b₁
      exact hmem b₁ (by rw [B₁.span_range_divFrob]; trivial)
    rw [eq_top_iff]
    rintro ⟨e, ⟨b₁, hb₁⟩⟩ _
    obtain ⟨e₀, h₀, hm₀⟩ := hB₁ b₁
    have hker : e - e₀ ∈ LinearMap.ker S.π.toLinearMap := by
      rw [LinearMap.mem_ker, map_sub, ← hb₁, h₀, sub_self]
    rw [← S.exact] at hker
    rcases hker with ⟨a, ha⟩
    have hsum := Submodule.add_mem Sp (hA a) hm₀
    convert hsum using 1
    apply Subtype.ext
    change e = S.ι.toLinearMap a + e₀
    rw [ha, sub_add_cancel]

/-- The strict short exact sequence `0 → A → π⁻¹(B₁) → B₁ → 0`. -/
def FLModule.preimage_sse_left {A E B B₁ B₂ : FLModule R σ p}
    (S : FLModule.StrictShortExact A E B)
    (SB : FLModule.StrictShortExact B₁ B B₂) :
    FLModule.StrictShortExact A (FLModule.preimageFL S SB) B₁ := by
  classical
  let eB₁ : B₁.Carrier ≃ₗ[R] LinearMap.range SB.ι.toLinearMap :=
    LinearEquiv.ofInjective SB.ι.toLinearMap SB.inj
  have hπ_ι : ∀ a : A.Carrier, S.ι.toLinearMap a ∈ FLModule.preimageSub S SB := fun a => by
    change S.π.toLinearMap (S.ι.toLinearMap a) ∈ LinearMap.range SB.ι.toLinearMap
    have h0 : S.π.toLinearMap (S.ι.toLinearMap a) = 0 := LinearMap.mem_ker.mp (S.exact ▸ ⟨a, rfl⟩)
    rw [h0]; exact Submodule.zero_mem _
  let π₁Lin : (FLModule.preimageFL S SB).Carrier →ₗ[R] B₁.Carrier :=
    { toFun := fun x => eB₁.symm ⟨S.π.toLinearMap x.1, x.2⟩
      map_add' := fun x y => by
        apply SB.inj
        have h1 : SB.ι.toLinearMap (eB₁.symm ⟨S.π.toLinearMap (x.1 + y.1), (x + y).2⟩) =
            S.π.toLinearMap (x.1 + y.1) := congrArg Subtype.val (eB₁.apply_symm_apply _)
        have h2 : SB.ι.toLinearMap (eB₁.symm ⟨S.π.toLinearMap x.1, x.2⟩) =
            S.π.toLinearMap x.1 := congrArg Subtype.val (eB₁.apply_symm_apply _)
        have h3 : SB.ι.toLinearMap (eB₁.symm ⟨S.π.toLinearMap y.1, y.2⟩) =
            S.π.toLinearMap y.1 := congrArg Subtype.val (eB₁.apply_symm_apply _)
        change SB.ι.toLinearMap (eB₁.symm ⟨S.π.toLinearMap (x.1 + y.1), (x + y).2⟩) = _
        rw [h1, map_add SB.ι.toLinearMap, h2, h3, map_add]
      map_smul' := fun c x => by
        apply SB.inj
        have h1 : SB.ι.toLinearMap (eB₁.symm ⟨S.π.toLinearMap (c • x.1), (c • x).2⟩) =
            S.π.toLinearMap (c • x.1) := congrArg Subtype.val (eB₁.apply_symm_apply _)
        have h2 : SB.ι.toLinearMap (eB₁.symm ⟨S.π.toLinearMap x.1, x.2⟩) =
            S.π.toLinearMap x.1 := congrArg Subtype.val (eB₁.apply_symm_apply _)
        change SB.ι.toLinearMap (eB₁.symm ⟨S.π.toLinearMap (c • x.1), (c • x).2⟩) =
          SB.ι.toLinearMap (c • eB₁.symm ⟨S.π.toLinearMap x.1, x.2⟩)
        rw [h1, map_smul SB.ι.toLinearMap, h2, map_smul] }
  have hSB_π₁ : ∀ x : (FLModule.preimageFL S SB).Carrier,
      SB.ι.toLinearMap (π₁Lin x) = S.π.toLinearMap x.1 :=
    fun x => congrArg Subtype.val (eB₁.apply_symm_apply ⟨S.π.toLinearMap x.1, x.2⟩)
  exact
    { ι :=
        { toLinearMap :=
            { toFun := fun a => ⟨S.ι.toLinearMap a, hπ_ι a⟩
              map_add' := fun x y => Subtype.ext (map_add S.ι.toLinearMap x y)
              map_smul' := fun c x => Subtype.ext (map_smul S.ι.toLinearMap c x) }
          map_fil := fun i => by rintro _ ⟨a, ha, rfl⟩; exact S.ι.map_fil i ⟨a, ha, rfl⟩
          comm_divFrob := fun i a => Subtype.ext (S.ι.comm_divFrob i a) }
      π :=
        { toLinearMap := π₁Lin
          map_fil := fun i => by
            rintro _ ⟨x, hx, rfl⟩
            have hmem : SB.ι.toLinearMap (π₁Lin x) ∈ B.fil i ⊓ LinearMap.range SB.ι.toLinearMap :=
              ⟨by rw [hSB_π₁]; exact S.π.map_fil i ⟨x.1, hx, rfl⟩, ⟨π₁Lin x, rfl⟩⟩
            rw [← SB.strict_ι i] at hmem
            rcases hmem with ⟨b₁, hb₁, hbeq⟩
            rwa [← SB.inj hbeq]
          comm_divFrob := fun i x => by
            apply SB.inj
            rw [hSB_π₁, SB.ι.comm_divFrob]
            change S.π.toLinearMap (E.divFrob i ⟨x.1.1, x.2⟩) = _
            rw [S.π.comm_divFrob]
            congr 1
            exact Subtype.ext (hSB_π₁ x.1).symm }
      inj := fun a₁ a₂ h => S.inj (congrArg Subtype.val h)
      surj := fun b₁ => by
        obtain ⟨e, he⟩ := S.surj (SB.ι.toLinearMap b₁)
        refine ⟨⟨e, ⟨b₁, he.symm⟩⟩, ?_⟩
        apply SB.inj
        exact (hSB_π₁ ⟨e, ⟨b₁, he.symm⟩⟩).trans he
      exact := by
        ext x
        constructor
        · rintro ⟨a, ha⟩
          rw [LinearMap.mem_ker]
          apply SB.inj
          rw [hSB_π₁, map_zero]
          have hx : x.1 = S.ι.toLinearMap a := (congrArg Subtype.val ha).symm
          rw [hx]
          exact LinearMap.mem_ker.mp (S.exact ▸ ⟨a, rfl⟩)
        · intro hx
          rw [LinearMap.mem_ker] at hx
          have hker : x.1 ∈ LinearMap.ker S.π.toLinearMap := by
            rw [LinearMap.mem_ker, ← hSB_π₁, hx, map_zero]
          rw [← S.exact] at hker
          rcases hker with ⟨a, ha⟩
          exact ⟨a, Subtype.ext ha⟩
      strict_ι := fun i => by
        ext x
        constructor
        · rintro ⟨a, ha, rfl⟩
          exact ⟨S.ι.map_fil i ⟨a, ha, rfl⟩, ⟨a, rfl⟩⟩
        · rintro ⟨hx, ⟨a, ha⟩⟩
          have hmem : x.1 ∈ E.fil i ⊓ LinearMap.range S.ι.toLinearMap :=
            ⟨hx, ⟨a, congrArg Subtype.val ha⟩⟩
          rw [← S.strict_ι i] at hmem
          rcases hmem with ⟨a', ha', ha'x⟩
          exact ⟨a', ha', Subtype.ext ha'x⟩
      strict_π := fun i => by
        ext b₁
        constructor
        · rintro ⟨x, hx, rfl⟩
          have hmem : SB.ι.toLinearMap (π₁Lin x) ∈ B.fil i ⊓ LinearMap.range SB.ι.toLinearMap :=
            ⟨by rw [hSB_π₁]; exact S.π.map_fil i ⟨x.1, hx, rfl⟩, ⟨π₁Lin x, rfl⟩⟩
          rw [← SB.strict_ι i] at hmem
          rcases hmem with ⟨b₁', hb₁', hbeq⟩
          rwa [← SB.inj hbeq]
        · intro hb₁
          have hB : SB.ι.toLinearMap b₁ ∈ Submodule.map S.π.toLinearMap (E.fil i) := by
            rw [S.strict_π i]; exact SB.ι.map_fil i ⟨b₁, hb₁, rfl⟩
          rcases hB with ⟨e, he, hpe⟩
          refine ⟨⟨e, ⟨b₁, hpe.symm⟩⟩, he, ?_⟩
          apply SB.inj
          exact (hSB_π₁ ⟨e, ⟨b₁, hpe.symm⟩⟩).trans hpe }

/-- The strict short exact sequence `0 → π⁻¹(B₁) → E → B₂ → 0`. -/
def FLModule.preimage_sse_right {A E B B₁ B₂ : FLModule R σ p}
    (S : FLModule.StrictShortExact A E B)
    (SB : FLModule.StrictShortExact B₁ B B₂) :
    FLModule.StrictShortExact (FLModule.preimageFL S SB) E B₂ where
  ι :=
    { toLinearMap := (FLModule.preimageSub S SB).subtype
      map_fil := fun i => by rintro _ ⟨x, hx, rfl⟩; exact hx
      comm_divFrob := fun _ _ => rfl }
  π := FLModule.Hom.comp SB.π S.π
  inj := (FLModule.preimageSub S SB).injective_subtype
  surj := SB.surj.comp S.surj
  exact := by
    ext e
    change (∃ x : FLModule.preimageSub S SB, x.1 = e) ↔ SB.π.toLinearMap (S.π.toLinearMap e) = 0
    constructor
    · rintro ⟨x, rfl⟩
      have hmem : S.π.toLinearMap x.1 ∈ LinearMap.ker SB.π.toLinearMap := by
        rw [← SB.exact]; exact x.2
      exact LinearMap.mem_ker.mp hmem
    · intro h0
      have hmem : S.π.toLinearMap e ∈ LinearMap.range SB.ι.toLinearMap := by
        rw [SB.exact]; exact LinearMap.mem_ker.mpr h0
      exact ⟨⟨e, hmem⟩, rfl⟩
  strict_ι := fun i => by
    ext e
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨hx, ⟨x, rfl⟩⟩
    · rintro ⟨he, ⟨x, rfl⟩⟩; exact ⟨x, he, rfl⟩
  strict_π := fun i => by
    change Submodule.map (SB.π.toLinearMap.comp S.π.toLinearMap) (E.fil i) = B₂.fil i
    rw [Submodule.map_comp, S.strict_π i, SB.strict_π i]

/-- Inductive predicate asserting that a Fontaine–Laffaille module `B` admits a finite
dévissage (successive strict short exact extensions) by rank-1 unit FL modules `R(r)`
(`0 ≤ r ≤ p - 2`) and zero modules. -/
inductive FLModule.HasRankOneDevissage.{u, v} {R : Type u} [CommRing R] {σ : R →+* R} {p : ℕ} :
    FLModule.{u, v} R σ p → Prop
  | zero (B : FLModule.{u, v} R σ p) (h : Subsingleton B.Carrier) :
      FLModule.HasRankOneDevissage B
  | rankOne (r : ℕ) (hr : r < p - 1) (B : FLModule.{u, v} R σ p)
      (f : FLModule.Hom B (FLModule.rankOne R σ p r hr))
      (g : FLModule.Hom (FLModule.rankOne R σ p r hr) B)
      (hfg : ∀ x, f.toLinearMap (g.toLinearMap x) = x)
      (hgf : ∀ y, g.toLinearMap (f.toLinearMap y) = y) :
      FLModule.HasRankOneDevissage B
  | ext {B₁ B B₂ : FLModule.{u, v} R σ p}
      (SB : FLModule.StrictShortExact B₁ B B₂)
      (h₁ : FLModule.HasRankOneDevissage B₁)
      (h₂ : FLModule.HasRankOneDevissage B₂) :
      FLModule.HasRankOneDevissage B

/-- **Dévissage Right-Exactness Theorem for `T_cris^*`:**
If `P` satisfies `FundExactSurj`, then for every strict short exact sequence
`0 → A → E → B → 0` where `B` admits a rank-1 dévissage,
`TcrisHom.map P S.ι : TcrisHom E P →+ TcrisHom A P` is surjective. -/
theorem TcrisHom.map_surjective_of_devissage.{u, v, w}
    {R : Type u} [CommRing R] {σ : R →+* R} {p : ℕ} {G : Type w} [Group G]
    (P : FLPeriodTarget R σ p G) (hP : P.FundExactSurj)
    {B : FLModule.{u, v} R σ p} (hB : FLModule.HasRankOneDevissage B) :
    ∀ {A E : FLModule.{u, v} R σ p} (S : FLModule.StrictShortExact A E B),
      Function.Surjective (TcrisHom.map P S.ι) := by
  induction hB with
  | zero B hsub =>
    intro A E S f
    -- `S.ι` is a bijection preserving `fil` and `divFrob` when `B` is subsingleton.
    have hsurj : Function.Surjective S.ι.toLinearMap := by
      intro e
      have hker : e ∈ LinearMap.ker S.π.toLinearMap := by
        rw [LinearMap.mem_ker]; exact Subsingleton.elim _ _
      rw [← S.exact] at hker
      exact hker
    let eEquiv := LinearEquiv.ofBijective S.ι.toLinearMap ⟨S.inj, hsurj⟩
    refine ⟨{
      toLinearMap := f.toLinearMap.comp eEquiv.symm.toLinearMap
      map_fil := fun r hr => by
        rintro _ ⟨e, he, rfl⟩
        have hmem : e ∈ E.fil r ⊓ LinearMap.range S.ι.toLinearMap := ⟨he, hsurj e⟩
        rw [← S.strict_ι r] at hmem
        rcases hmem with ⟨a, ha, hae⟩
        have heq : eEquiv.symm e = a := S.inj ((eEquiv.apply_symm_apply e).trans hae.symm)
        change f.toLinearMap (eEquiv.symm e) ∈ P.fil r
        rw [heq]
        exact f.map_fil r hr ⟨a, ha, rfl⟩
      comm_divFrob := fun r hr e => by
        have hmem : e.1 ∈ E.fil r ⊓ LinearMap.range S.ι.toLinearMap := ⟨e.2, hsurj e.1⟩
        rw [← S.strict_ι r] at hmem
        rcases hmem with ⟨a, ha, hae⟩
        have heq : eEquiv.symm e.1 = a := S.inj ((eEquiv.apply_symm_apply e.1).trans hae.symm)
        have hdiv : E.divFrob r e = S.ι.toLinearMap (A.divFrob r ⟨a, ha⟩) := by
          rw [S.ι.comm_divFrob]
          congr 1; exact Subtype.ext hae.symm
        change f.toLinearMap (eEquiv.symm (E.divFrob r e)) =
          P.divFrob r hr ⟨f.toLinearMap (eEquiv.symm e.1), _⟩
        rw [hdiv]
        have hsymm : eEquiv.symm (S.ι.toLinearMap (A.divFrob r ⟨a, ha⟩)) = A.divFrob r ⟨a, ha⟩ :=
          eEquiv.symm_apply_apply (A.divFrob r ⟨a, ha⟩)
        rw [hsymm, f.comm_divFrob r hr ⟨a, ha⟩]
        congr 1
        apply Subtype.ext
        change f.toLinearMap a = f.toLinearMap (eEquiv.symm e.1)
        rw [heq]
    }, ?_⟩
    ext a
    exact congrArg f.toLinearMap (eEquiv.symm_apply_apply a)
  | rankOne r hr B isoF isoG hfg hgf =>
    intro A E S
    -- Transfer `S` along the isomorphism `isoF : B ≃ R(r)` and apply `map_surjective_of_rankOne`.
    let S' : FLModule.StrictShortExact A E (FLModule.rankOne R σ p r hr) :=
      { ι := S.ι
        π := FLModule.Hom.comp isoF S.π
        inj := S.inj
        surj := fun y => by
          rcases S.surj (isoG.toLinearMap y) with ⟨e, he⟩
          exact ⟨e, by change isoF.toLinearMap (S.π.toLinearMap e) = y; rw [he, hfg]⟩
        exact := by
          rw [S.exact]
          ext e
          change S.π.toLinearMap e = 0 ↔ isoF.toLinearMap (S.π.toLinearMap e) = 0
          constructor
          · intro h; rw [h, map_zero]
          · intro h
            have := congrArg isoG.toLinearMap h
            rw [hgf, map_zero] at this
            exact this
        strict_ι := S.strict_ι
        strict_π := fun i => by
          change Submodule.map (isoF.toLinearMap.comp S.π.toLinearMap) (E.fil i) =
            (FLModule.rankOne R σ p r hr).fil i
          rw [Submodule.map_comp, S.strict_π i]
          apply le_antisymm (isoF.map_fil i)
          intro y hy
          exact ⟨isoG.toLinearMap y, isoG.map_fil i ⟨y, hy, rfl⟩, hfg y⟩ }
    exact TcrisHom.map_surjective_of_rankOne hr P hP S'
  | ext SB _ _ ih₁ ih₂ =>
    intro A E S f
    -- Step 1: Lift `f : TcrisHom A P` along `0 → A → π⁻¹(B₁) → B₁ → 0`.
    obtain ⟨f₁, hf₁⟩ := ih₁ (FLModule.preimage_sse_left S SB) f
    -- Step 2: Lift `f₁ : TcrisHom (π⁻¹(B₁)) P` along `0 → π⁻¹(B₁) → E → B₂ → 0`.
    obtain ⟨g, hg⟩ := ih₂ (FLModule.preimage_sse_right S SB) f₁
    refine ⟨g, ?_⟩
    ext a
    have h1 := congrArg (fun h : TcrisHom A P => h.toLinearMap a) hf₁
    have h2 := congrArg (fun h : TcrisHom (FLModule.preimageFL S SB) P =>
      h.toLinearMap ((FLModule.preimage_sse_left S SB).ι.toLinearMap a)) hg
    exact h2.trans h1

/-- **Full Short-Exactness of `T_cris^*` under Rank-1 Dévissage:**
If `P` satisfies `FundExactSurj` and `B` admits a rank-1 dévissage, then for every
strict short exact sequence `0 → A → E → B → 0`, the contravariant realization sequence
`0 → TcrisHom B P → TcrisHom E P → TcrisHom A P → 0` is short exact. -/
theorem TcrisHom.shortExact_of_devissage.{u, v, w}
    {R : Type u} [CommRing R] {σ : R →+* R} {p : ℕ} {G : Type w} [Group G]
    (P : FLPeriodTarget R σ p G) (hP : P.FundExactSurj)
    {A E B : FLModule.{u, v} R σ p}
    (S : FLModule.StrictShortExact A E B)
    (hB : FLModule.HasRankOneDevissage B) :
    Function.Injective (TcrisHom.map P S.π) ∧
    Set.range (TcrisHom.map P S.π) = {f : TcrisHom E P | TcrisHom.map P S.ι f = 0} ∧
    Function.Surjective (TcrisHom.map P S.ι) :=
  ⟨TcrisHom.map_injective_of_strictShortExact P S,
   TcrisHom.range_eq_ker_of_strictShortExact P S,
   TcrisHom.map_surjective_of_devissage P hP hB S⟩

end Devissage

section PeriodTargetFunctor

/-- Pull back a crystalline period target along a group homomorphism `φ : G →* G'`. -/
def FLPeriodTarget.compGroupHom {R : Type*} [CommRing R] {σ : R →+* R} {p : ℕ}
    {G G' : Type*} [Group G] [Group G']
    (P : FLPeriodTarget R σ p G') (φ : G →* G') :
    FLPeriodTarget R σ p G where
  Carrier := P.Carrier
  fil := P.fil
  fil_zero := P.fil_zero
  fil_antitone := P.fil_antitone
  divFrob := P.divFrob
  divFrob_succ := P.divFrob_succ
  galAct := P.galAct.comp φ
  galAct_fil g r _ hx := P.galAct_fil (φ g) r hx
  galAct_divFrob g r hr x := P.galAct_divFrob (φ g) r hr x

/-- `FundExactSurj` depends only on `(Carrier, fil, divFrob)`, hence is preserved by
`FLPeriodTarget.compGroupHom`. -/
lemma FLPeriodTarget.FundExactSurj.compGroupHom {R : Type*} [CommRing R] {σ : R →+* R} {p : ℕ}
    {G G' : Type*} [Group G] [Group G']
    {P : FLPeriodTarget R σ p G'} (hP : P.FundExactSurj) (φ : G →* G') :
    (P.compGroupHom φ).FundExactSurj :=
  hP

section LinearRep

variable {R : Type*} [CommRing R] {p : ℕ} {G : Type*} [Group G]

/-- `T_cris^*(M)` as an `R`-linear representation of `G` for any `FLModule` and
`FLPeriodTarget` over `(R, id, p)`. -/
def TcrisHom.rep (M : FLModule R (RingHom.id R) p)
    (P : FLPeriodTarget R (RingHom.id R) p G) :
    Representation R G (TcrisHom M P) where
  toFun g :=
    { toFun := TcrisHom.galAction M P g
      map_add' := fun _ _ => TcrisHom.ext fun _ => (P.galAct g).map_add' _ _
      map_smul' := fun c f => TcrisHom.ext fun x => (P.galAct g).map_smul' c (f.toLinearMap x) }
  map_one' := LinearMap.ext fun f => TcrisHom.galAction_one M P f
  map_mul' g₁ g₂ := LinearMap.ext fun f => TcrisHom.galAction_mul M P g₁ g₂ f

/-- Contravariant functoriality `T_cris^*(u) : TcrisHom N P →ₗ[R] TcrisHom M P` as an
`R`-linear map when `σ = id`. -/
def TcrisHom.mapLinear {M N : FLModule R (RingHom.id R) p}
    (P : FLPeriodTarget R (RingHom.id R) p G) (u : FLModule.Hom M N) :
    TcrisHom N P →ₗ[R] TcrisHom M P where
  toFun := TcrisHom.map P u
  map_add' _ _ := TcrisHom.ext fun _ => rfl
  map_smul' _ _ := TcrisHom.ext fun _ => rfl

lemma TcrisHom.mapLinear_apply {M N : FLModule R (RingHom.id R) p}
    (P : FLPeriodTarget R (RingHom.id R) p G) (u : FLModule.Hom M N) (f : TcrisHom N P) :
    TcrisHom.mapLinear P u f = TcrisHom.map P u f := rfl

lemma TcrisHom.mapLinear_comp {A B C : FLModule R (RingHom.id R) p}
    (P : FLPeriodTarget R (RingHom.id R) p G)
    (g : FLModule.Hom B C) (f : FLModule.Hom A B) (h : TcrisHom C P) :
    TcrisHom.mapLinear P (FLModule.Hom.comp g f) h =
      TcrisHom.mapLinear P f (TcrisHom.mapLinear P g h) :=
  TcrisHom.map_comp P g f h

lemma TcrisHom.mapLinear_rep {M N : FLModule R (RingHom.id R) p}
    (P : FLPeriodTarget R (RingHom.id R) p G) (u : FLModule.Hom M N)
    (g : G) (f : TcrisHom N P) :
    TcrisHom.mapLinear P u (TcrisHom.rep N P g f) =
      TcrisHom.rep M P g (TcrisHom.mapLinear P u f) :=
  TcrisHom.map_galAction P u g f

end LinearRep

end PeriodTargetFunctor

end New.Congruences.FontaineLaffaille
