/-
Copyright (c) 2026 Park Junhu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Park Junhu
-/
import New.Congruences.FontaineLaffaille.CrystallineEssentialImage
import New.Congruences.FontaineLaffaille.LubinTateColemanPeriod
import New.Congruences.FontaineLaffaille.TcrisExactness
import New.Congruences.FontaineLaffaille.StrictnessPn
import New.Congruences.FontaineLaffaille.ThreeStepExtension

/-!
# Strongly Divisible Lattices, Twisting, and Crystalline Extension Realization

This module treats three topics related to Fontaine–Laffaille Theorem 8.4 / Laffaille 1980:

1. **Twisting `FLModule` by Crystalline Characters (`FLModule.twist`)**:
   - Proves multiplicativity of the PD filtration and divided Frobenius on `A_cris` and `A_cris / p^n`
     (`Acris.pdFil_mul_mem`, `Acris.divFrob_mul`, `AcrisMod.fil_mul_mem`, `AcrisMod.divFrob_mul`).
   - Constructs the twisted FL module `M.twist r u hbound` (shifting filtration indices by `r`
     and scaling `divFrob` by `u : Rˣ` when `M.fil (p - 1 - r) = ⊥`), its functoriality
     `FLModule.Hom.twist`, exactness `FLModule.StrictShortExact.twist`, preservation of saturation
     and rank-1 dévissage, and identification `(rankOne s).twist r 1 ≃ rankOne (s + r)`.
   - Constructs the Galois-equivariant twisting realization map `T_cris^*(M) ⊗ χ → T_cris^*(M.twist r)`
     (both abstractly for any multiplicative period target with a crystalline period `π`, and
     concretely on `A_cris` and `A_cris / p^n` via `Acris.tFontaine ^ r`).
   - Proves via the Short Five Lemma and dévissage that `T_cris^*(M) ⊗ χ^r ≃ₗ[ℤ_[p]] T_cris^*(M.twist r 1 _)`
     (`Gp p`-equivariantly) for every `M` admitting a rank-1 dévissage (`TcrisHom.twistEquivAcris_of_devissage`
     and `TcrisHom.twistEquivAcrisMod_of_devissage`).

2. **Closure of Essential Image under Crystalline Extensions (`0 → T_1 → T_2 → T_3 → 0`)**:
   - Constructs the Galois extension representation `cocycleRep ρ₁ ρ₃ c` on `T₁ × T₃` from a
     1-cocycle `c : G → (T₃ →ₗ[R] T₁)`.
   - Proves `twoStepFL e` preserves saturation (`twoStepFL_isSaturated`), rank-1 dévissage
     (`twoStepFL_hasRankOneDevissage`), and commutes with mod-`p^n` reduction (`twoStepFL_modPow_iso`).
   - Proves the general extension realization lifting theorem (`TcrisHom.extensionEquiv_of_periodLift`):
     given realizations `T₁ ≃ T_cris^*(M₁)` and `T₃ ≃ T_cris^*(M₃)` and a period coboundary witness
     for `c`, `cocycleRep ρ₁ ρ₃ c ≃ T_cris^*(twoStepFL e)` `G`-equivariantly.
   - Bridges `SplitExtensionData (rankOne 0) (rankOne r)` and `New.Period.crysCocycles (cyclotomicRep r)`
     in both directions (`crysCocycle_of_rankOneExtension` and `flExtension_of_crysCocycleWitness`),
     including mod-`p^n` realization `T_cris^*(M₂ / p^n, A_cris / p^n) ≃ T₂ / p^n`.

3. **Strongly Divisible Lattices in `D_cris(L)` (`M ⊂ D_cris(L)`)**:
   - Equips `Dcris ρ` with its commuting `R`-module action (`Dcris.instModuleCoeff`), defines
     `IsStronglyDivisible (M : Submodule R (Dcris ρ))` (`∑_{i < p - 1} p^{-i} φ(M ∩ Fil^i) = M`),
     and constructs `IsStronglyDivisible.toFLModule`.
   - Proves saturation (`IsStronglyDivisible.isSaturated_zp`,
     `IsStronglyDivisible.isSaturated_of_isIntegral`) and projective graded pieces of the mod-`p^n`
     reduction `M / p^n M` over `O / p^n` (`IsStronglyDivisible.modPow_gr_projective`).
   - Constructs the canonical `Γ`-equivariant, `φ`-invariant comparison maps
     `T_cris^*(M) → Hom(T, B_max)` (via `Dcris.compEquiv_of_isCrystalline`),
     `T_cris^*(M) → Hom(T, B_cris)` (via `B_cris ⊗ M ≃ B_cris ⊗ T`), and
     `T_cris^*(M) → B_cris ⊗ L` for `M ⊂ D_cris(L^∨)`.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 80000

namespace New.Congruences.FontaineLaffaille

open New New.Period New.Lift New.Variety Submodule TensorProduct Nat

/-! ============================================================================================
## Section 1: Multiplicativity on `A_cris` / `A_cris / p^n` and Twisting `FLModule`
============================================================================================ -/

section AcrisMultiplicativity

variable {p : ℕ} [hp : ThePrime p]

/-- Divided power multiplication identity in `A_cris`:
`γ_a(x) * γ_b(x) = Nat.choose (a + b) a * γ_{a+b}(x)`. -/
lemma Acris.pd_mul_pd (a b : ℕ) (x : Acris (p := p)) (hx : x ∈ pdIdeal (Acris (p := p))) :
    Acris.pd a x hx * Acris.pd b x hx =
      ((Nat.choose (a + b) a : ℕ) : Acris (p := p)) * Acris.pd (a + b) x hx := by
  have hne : Nat.factorial a * Nat.factorial b ≠ 0 :=
    mul_ne_zero (Nat.factorial_ne_zero a) (Nat.factorial_ne_zero b)
  apply Acris.natCast_ne_zero_regular (p := p) hne
  change ((Nat.factorial a * Nat.factorial b : ℕ) : Acris (p := p)) * (Acris.pd a x hx * Acris.pd b x hx) =
    ((Nat.factorial a * Nat.factorial b : ℕ) : Acris (p := p)) *
      (((Nat.choose (a + b) a : ℕ) : Acris (p := p)) * Acris.pd (a + b) x hx)
  have hchoose : Nat.factorial a * Nat.factorial b * Nat.choose (a + b) a = Nat.factorial (a + b) := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
    rw [Nat.add_sub_cancel_left] at h
    linarith
  calc ((Nat.factorial a * Nat.factorial b : ℕ) : Acris (p := p)) * (Acris.pd a x hx * Acris.pd b x hx)
      = ((Nat.factorial a : Acris (p := p)) * Acris.pd a x hx) * ((Nat.factorial b : Acris (p := p)) * Acris.pd b x hx) := by
          push_cast; ring
    _ = x ^ a * x ^ b := by rw [Acris.factorial_mul_pd, Acris.factorial_mul_pd]
    _ = x ^ (a + b) := (pow_add x a b).symm
    _ = ((Nat.factorial (a + b) : ℕ) : Acris (p := p)) * Acris.pd (a + b) x hx :=
          (Acris.factorial_mul_pd (a + b) x hx).symm
    _ = ((Nat.factorial a * Nat.factorial b * Nat.choose (a + b) a : ℕ) : Acris (p := p)) * Acris.pd (a + b) x hx := by
          rw [hchoose]
    _ = ((Nat.factorial a * Nat.factorial b : ℕ) : Acris (p := p)) *
          (((Nat.choose (a + b) a : ℕ) : Acris (p := p)) * Acris.pd (a + b) x hx) := by
          push_cast; ring

lemma Acris.pdFilAlg_mul_mem {a b : ℕ} {x y : Acris (p := p)}
    (hx : x ∈ Acris.pdFilAlg (p := p) a) (hy : y ∈ Acris.pdFilAlg (p := p) b) :
    x * y ∈ Acris.pdFilAlg (p := p) (a + b) := by
  have hle : Acris.pdFilAlg (p := p) a * Acris.pdFilAlg (p := p) b ≤
      Acris.pdFilAlg (p := p) (a + b) := by
    rw [Acris.pdFilAlg, Acris.pdFilAlg, Ideal.span_mul_span, Ideal.span_le]
    rintro _ ⟨_, ⟨k₁, hk₁, rfl⟩, _, ⟨k₂, hk₂, rfl⟩, rfl⟩
    dsimp only
    rw [Acris.pd_mul_pd]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k₁ + k₂, Nat.add_le_add hk₁ hk₂, rfl⟩)
  exact hle (Ideal.mul_mem_mul hx hy)

/-- Multiplicativity of the PD filtration on `A_cris`: `Fil^a A_cris * Fil^b A_cris ⊆ Fil^{a+b} A_cris`. -/
lemma Acris.pdFil_mul_mem {a b : ℕ} {x y : Acris (p := p)}
    (hx : x ∈ Acris.pdFil (p := p) a) (hy : y ∈ Acris.pdFil (p := p) b) :
    x * y ∈ Acris.pdFil (p := p) (a + b) := by
  rw [Acris.pdFil, Ideal.mem_iInf] at hx hy ⊢
  intro m
  rcases Submodule.mem_sup.mp (hx m) with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
  rcases Submodule.mem_sup.mp (hy m) with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
  have hdecomp : (x₁ + x₂) * (y₁ + y₂) =
      x₁ * y₁ + (x₁ * y₂ + x₂ * y₁ + x₂ * y₂) := by ring
  rw [hdecomp]
  refine Ideal.add_mem _ (Ideal.mem_sup_left (Acris.pdFilAlg_mul_mem hx₁ hy₁)) ?_
  refine Ideal.mem_sup_right ?_
  exact Ideal.add_mem _
    (Ideal.add_mem _ (Ideal.mul_mem_left _ x₁ hy₂) (Ideal.mul_mem_right y₁ _ hx₂))
    (Ideal.mul_mem_left _ x₂ hy₂)

/-- Multiplicativity of the divided Frobenius on `A_cris`:
`φ_{a+b}(x * y) = φ_a(x) * φ_b(y)` for `a + b ≤ p - 1`. -/
lemma Acris.divFrob_mul {a b : ℕ} (hab : a + b ≤ p - 1)
    (x : Acris.pdFil (p := p) a) (y : Acris.pdFil (p := p) b) :
    Acris.divFrob (p := p) (a + b) hab ⟨x.1 * y.1, Acris.pdFil_mul_mem x.2 y.2⟩ =
      Acris.divFrob (p := p) a (by omega) x * Acris.divFrob (p := p) b (by omega) y := by
  apply Acris.p_pow_regular (p := p) (a + b)
  change (p : Acris (p := p)) ^ (a + b) *
      Acris.divFrob (a + b) hab ⟨x.1 * y.1, Acris.pdFil_mul_mem x.2 y.2⟩ =
    (p : Acris (p := p)) ^ (a + b) *
      (Acris.divFrob a (by omega) x * Acris.divFrob b (by omega) y)
  rw [Acris.p_pow_mul_divFrob, map_mul, pow_add]
  calc Acris.frob x.1 * Acris.frob y.1
      = ((p : Acris (p := p)) ^ a * Acris.divFrob a (by omega) x) *
          ((p : Acris (p := p)) ^ b * Acris.divFrob b (by omega) y) := by
          rw [Acris.p_pow_mul_divFrob, Acris.p_pow_mul_divFrob]
    _ = (p : Acris (p := p)) ^ a * (p : Acris (p := p)) ^ b *
          (Acris.divFrob a (by omega) x * Acris.divFrob b (by omega) y) := by ring

private lemma AcrisMod.mk_zero (n : ℕ) : AcrisMod.mk (p := p) n 0 = 0 :=
  RingHom.map_zero (AcrisMod.mk (p := p) n).toRingHom

private lemma AcrisMod.mk_add (n : ℕ) (a b : Acris (p := p)) :
    AcrisMod.mk (p := p) n (a + b) = AcrisMod.mk n a + AcrisMod.mk n b :=
  RingHom.map_add (AcrisMod.mk (p := p) n).toRingHom a b

private lemma AcrisMod.mk_mul (n : ℕ) (a b : Acris (p := p)) :
    AcrisMod.mk (p := p) n (a * b) = AcrisMod.mk n a * AcrisMod.mk n b :=
  RingHom.map_mul (AcrisMod.mk (p := p) n).toRingHom a b

/-- Lifting an element of `AcrisMod.fil n r` to `Acris.pdFil r`. -/
lemma AcrisMod.exists_lift_mem_pdFil (n r : ℕ) {x : AcrisMod (p := p) n}
    (hx : x ∈ AcrisMod.fil (p := p) n r) :
    ∃ x₀ : Acris (p := p), x₀ ∈ Acris.pdFil (p := p) r ∧ AcrisMod.mk n x₀ = x := by
  rw [AcrisMod.fil, Ideal.map] at hx
  refine Submodule.span_induction
    ?_ ⟨0, Submodule.zero_mem _, AcrisMod.mk_zero n⟩ ?_ ?_ hx
  · rintro _ ⟨a, ha, rfl⟩
    exact ⟨a, ha, rfl⟩
  · rintro _ _ _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, Ideal.add_mem _ ha hb, AcrisMod.mk_add n a b⟩
  · rintro c _ _ ⟨a, ha, rfl⟩
    obtain ⟨c₀, rfl⟩ := Ideal.Quotient.mk_surjective c
    exact ⟨c₀ * a, Ideal.mul_mem_left _ c₀ ha, AcrisMod.mk_mul n c₀ a⟩

/-- Multiplicativity of the filtration on `A_cris / p^n`. -/
lemma AcrisMod.fil_mul_mem {n a b : ℕ} {x y : AcrisMod (p := p) n}
    (hx : x ∈ AcrisMod.fil (p := p) n a) (hy : y ∈ AcrisMod.fil (p := p) n b) :
    x * y ∈ AcrisMod.fil (p := p) n (a + b) := by
  obtain ⟨x₀, hx₀_pd, rfl⟩ := AcrisMod.exists_lift_mem_pdFil n a hx
  obtain ⟨y₀, hy₀_pd, rfl⟩ := AcrisMod.exists_lift_mem_pdFil n b hy
  rw [← AcrisMod.mk_mul n x₀ y₀]
  exact Ideal.mem_map_of_mem _ (Acris.pdFil_mul_mem hx₀_pd hy₀_pd)

private lemma AcrisMod.divFrob_mul_of_mk {n a b : ℕ} (hab : a + b ≤ p - 1)
    {x y : AcrisMod (p := p) n}
    (hx : x ∈ AcrisMod.fil (p := p) n a) (hy : y ∈ AcrisMod.fil (p := p) n b)
    (hxy : x * y ∈ AcrisMod.fil (p := p) n (a + b))
    (x₀ : Acris.pdFil (p := p) a) (y₀ : Acris.pdFil (p := p) b)
    (hx_eq : AcrisMod.mk n x₀.1 = x) (hy_eq : AcrisMod.mk n y₀.1 = y) :
    AcrisMod.divFrob (p := p) n (a + b) hab ⟨x * y, hxy⟩ =
      AcrisMod.divFrob (p := p) n a (by omega) ⟨x, hx⟩ *
        AcrisMod.divFrob (p := p) n b (by omega) ⟨y, hy⟩ := by
  subst hx_eq; subst hy_eq
  have hxy₀ : x₀.1 * y₀.1 ∈ Acris.pdFil (p := p) (a + b) := Acris.pdFil_mul_mem x₀.2 y₀.2
  have hsub : (⟨AcrisMod.mk n x₀.1 * AcrisMod.mk n y₀.1, hxy⟩ :
      (AcrisMod.fil (p := p) n (a + b)).restrictScalars ℤ_[p]) =
      ⟨AcrisMod.mk n (x₀.1 * y₀.1), Ideal.mem_map_of_mem _ hxy₀⟩ :=
    Subtype.ext (AcrisMod.mk_mul n x₀.1 y₀.1).symm
  have h1 : AcrisMod.divFrob (p := p) n (a + b) hab
      ⟨AcrisMod.mk n x₀.1 * AcrisMod.mk n y₀.1, hxy⟩ =
      AcrisMod.mk n (Acris.divFrob (p := p) (a + b) hab ⟨x₀.1 * y₀.1, hxy₀⟩) :=
    (congrArg (AcrisMod.divFrob (p := p) n (a + b) hab) hsub).trans
      (AcrisMod.divFrob_mk n (a + b) hab ⟨x₀.1 * y₀.1, hxy₀⟩)
  have h2 := AcrisMod.divFrob_mk n a (by omega) x₀
  have h3 := AcrisMod.divFrob_mk n b (by omega) y₀
  exact h1.trans ((congrArg (AcrisMod.mk n) (Acris.divFrob_mul hab x₀ y₀)).trans
    ((AcrisMod.mk_mul n _ _).trans (congrArg₂ (· * ·) h2.symm h3.symm)))

/-- Multiplicativity of the divided Frobenius on `A_cris / p^n`:
`φ_{a+b}(x * y) = φ_a(x) * φ_b(y)` for `a + b ≤ p - 1`. -/
lemma AcrisMod.divFrob_mul {n a b : ℕ} (hab : a + b ≤ p - 1)
    {x y : AcrisMod (p := p) n}
    (hx : x ∈ AcrisMod.fil (p := p) n a) (hy : y ∈ AcrisMod.fil (p := p) n b)
    (hxy : x * y ∈ AcrisMod.fil (p := p) n (a + b)) :
    AcrisMod.divFrob (p := p) n (a + b) hab ⟨x * y, hxy⟩ =
      AcrisMod.divFrob (p := p) n a (by omega) ⟨x, hx⟩ *
        AcrisMod.divFrob (p := p) n b (by omega) ⟨y, hy⟩ :=
  let hx' := AcrisMod.exists_lift_mem_pdFil n a hx
  let hy' := AcrisMod.exists_lift_mem_pdFil n b hy
  AcrisMod.divFrob_mul_of_mk hab hx hy hxy
    ⟨hx'.choose, hx'.choose_spec.1⟩ ⟨hy'.choose, hy'.choose_spec.1⟩
    hx'.choose_spec.2 hy'.choose_spec.2

/-- `AcrisPeriodTarget` satisfies `FundExactSurj` (directly from `Acris.exists_divFrob_sub_self_eq`). -/
theorem AcrisPeriodTarget.fundExactSurj :
    (AcrisPeriodTarget (p := p)).FundExactSurj := by
  intro r hr y
  obtain ⟨x, hx⟩ := Acris.exists_divFrob_sub_self_eq (p := p) r hr y
  exact ⟨⟨x.1, x.2⟩, hx⟩

end AcrisMultiplicativity

/-! ### Twisting an `FLModule` by a Weight Shift `r` and Frobenius Unit `u : Rˣ` -/

section FLModuleTwist

variable {R : Type*} [CommRing R] {σ : R →+* R} {p : ℕ}

/-- Helper congruence for `FLModule.divFrob` across an equality of filtration indices. -/
lemma FLModule.divFrob_congr (M : FLModule R σ p) {i j : ℕ} (h : i = j)
    (x : M.fil i) (y : M.fil j) (hxy : x.1 = y.1) :
    M.divFrob i x = M.divFrob j y := by
  subst h
  exact congrArg (M.divFrob i) (Subtype.ext hxy)

/-- **Twisted Fontaine–Laffaille Module `M ⊗ L_{r, u}`**:
Given an `FLModule R σ p` `M` whose weights stay in `[0, p - 2 - r]` (i.e. `M.fil (p - 1 - r) = ⊥`),
shifts filtration indices by `r` (`Fil^j = M.fil (j - r)`) and scales divided Frobenius by `u : Rˣ`
(`Φ^j(x) = p ^ (r - j) • (u • M.divFrob (j - r) x)`). -/
@[reducible]
def FLModule.twist (M : FLModule R σ p) (r : ℕ) (u : Rˣ)
    (hbound : M.fil (p - 1 - r) = ⊥) : FLModule R σ p where
  Carrier := M.Carrier
  fil j := M.fil (j - r)
  fil_zero := by simpa using M.fil_zero
  fil_top := hbound
  fil_antitone _ _ hab := M.fil_antitone (Nat.sub_le_sub_right hab r)
  divFrob j :=
    { toFun := fun x => p ^ (r - j) • (u.val • M.divFrob (j - r) x)
      map_add' := fun x y => by
        rw [map_add, smul_add, smul_add]
      map_smul' := fun c x => by
        rw [map_smulₛₗ, smul_comm u.val (σ c), smul_comm (p ^ (r - j)) (σ c)] }
  divFrob_succ j x := by
    by_cases hj : j + 1 ≤ r
    · have hsub1 : j - r = 0 := Nat.sub_eq_zero_of_le (by omega)
      have hsub2 : j + 1 - r = 0 := Nat.sub_eq_zero_of_le hj
      have hexp : r - j = (r - (j + 1)) + 1 := by omega
      change p ^ (r - j) • (u.val • M.divFrob (j - r) ⟨x.1, _⟩) =
        p • (p ^ (r - (j + 1)) • (u.val • M.divFrob (j + 1 - r) x))
      have hdiv_eq : M.divFrob (j - r) ⟨x.1, M.fil_antitone (Nat.sub_le_sub_right (Nat.le_succ j) r) x.2⟩ =
          M.divFrob (j + 1 - r) x :=
        M.divFrob_congr (hsub1.trans hsub2.symm) _ _ rfl
      rw [hdiv_eq, hexp, pow_succ, mul_nsmul', smul_comm]
    · have hrj : r ≤ j := by omega
      have hrz1 : r - j = 0 := Nat.sub_eq_zero_of_le hrj
      have hrz2 : r - (j + 1) = 0 := Nat.sub_eq_zero_of_le (by omega)
      have hstep : j + 1 - r = (j - r) + 1 := by omega
      change p ^ (r - j) • (u.val • M.divFrob (j - r) ⟨x.1, _⟩) =
        p • (p ^ (r - (j + 1)) • (u.val • M.divFrob (j + 1 - r) x))
      rw [hrz1, hrz2, pow_zero, one_smul, one_smul]
      have hx' : x.1 ∈ M.fil ((j - r) + 1) := hstep ▸ x.2
      have hM := M.divFrob_succ (j - r) ⟨x.1, hx'⟩
      have hM' : M.divFrob (j - r) ⟨x.1, M.fil_antitone (Nat.sub_le_sub_right (Nat.le_succ j) r) x.2⟩ =
          p • M.divFrob (j + 1 - r) x := by
        have h1 : M.divFrob ((j - r) + 1) ⟨x.1, hx'⟩ = M.divFrob (j + 1 - r) x :=
          M.divFrob_congr hstep.symm _ _ rfl
        rw [← h1]
        exact hM
      rw [hM', smul_comm]
  span_range_divFrob := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ Submodule.span R (⋃ k : Fin (p - 1), Set.range (M.divFrob k.1)) :=
      M.span_range_divFrob.ge Submodule.mem_top
    refine Submodule.span_induction
      (p := fun y _ => y ∈ Submodule.span R (⋃ i : Fin (p - 1),
        Set.range (fun z : M.fil (i.1 - r) => p ^ (r - i.1) • (u.val • M.divFrob (i.1 - r) z))))
      ?_ (Submodule.zero_mem _) (fun _ _ _ _ h₁ h₂ => Submodule.add_mem _ h₁ h₂)
      (fun c _ _ hy => Submodule.smul_mem _ c hy) hx
    rintro _ ⟨_, ⟨k, rfl⟩, ⟨z, rfl⟩⟩
    by_cases hk : k.1 + r < p - 1
    · have hmem : u.val • M.divFrob k.1 z ∈ Submodule.span R (⋃ i : Fin (p - 1),
          Set.range (fun z : M.fil (i.1 - r) => p ^ (r - i.1) • (u.val • M.divFrob (i.1 - r) z))) := by
        refine Submodule.subset_span ?_
        refine Set.mem_iUnion.mpr ⟨⟨k.1 + r, hk⟩, ?_⟩
        have hsub : k.1 + r - r = k.1 := Nat.add_sub_cancel k.1 r
        have hzero : r - (k.1 + r) = 0 := Nat.sub_eq_zero_of_le (Nat.le_add_left r k.1)
        refine ⟨⟨z.1, hsub.symm ▸ z.2⟩, ?_⟩
        simp only [hzero, pow_zero, one_smul]
        exact congrArg (u.val • ·) (M.divFrob_congr hsub _ _ rfl)
      have hinv := Submodule.smul_mem _ (u.inv : R) hmem
      simpa [smul_smul] using hinv
    · have hge : p - 1 - r ≤ k.1 := by omega
      have hbot : M.fil k.1 = ⊥ := le_bot_iff.mp ((M.fil_antitone hge).trans_eq hbound)
      have hz0 : z = 0 := Subtype.ext ((Submodule.mem_bot R).mp (hbot ▸ z.2))
      rw [hz0, map_zero]
      exact Submodule.zero_mem _

/-- Functoriality of `FLModule.twist` on morphisms. -/
def FLModule.Hom.twist {A B : FLModule R σ p} (f : FLModule.Hom A B) (r : ℕ) (u : Rˣ)
    (hA : A.fil (p - 1 - r) = ⊥) (hB : B.fil (p - 1 - r) = ⊥) :
    FLModule.Hom (A.twist r u hA) (B.twist r u hB) where
  toLinearMap := f.toLinearMap
  map_fil j := f.map_fil (j - r)
  comm_divFrob j x := by
    change f.toLinearMap (p ^ (r - j) • (u.val • A.divFrob (j - r) x)) =
      p ^ (r - j) • (u.val • B.divFrob (j - r) ⟨f.toLinearMap x.1, f.map_fil (j - r) ⟨x.1, x.2, rfl⟩⟩)
    rw [map_nsmul, map_smul, f.comm_divFrob (j - r) x]

/-- Exactness of `FLModule.twist`: twisting preserves `StrictShortExact` sequences. -/
def FLModule.StrictShortExact.twist {A E B : FLModule R σ p} (S : FLModule.StrictShortExact A E B)
    (r : ℕ) (u : Rˣ) (hE : E.fil (p - 1 - r) = ⊥) :
    FLModule.StrictShortExact
      (A.twist r u (by
        rw [eq_bot_iff]
        intro a ha
        have hmem : S.ι.toLinearMap a ∈ E.fil (p - 1 - r) := S.ι.map_fil (p - 1 - r) ⟨a, ha, rfl⟩
        rw [hE, Submodule.mem_bot] at hmem
        exact (Submodule.mem_bot R).mpr (S.inj (hmem.trans (map_zero S.ι.toLinearMap).symm))))
      (E.twist r u hE)
      (B.twist r u (by
        rw [← S.strict_π (p - 1 - r), hE, Submodule.map_bot])) where
  ι := S.ι.twist r u _ hE
  π := S.π.twist r u hE _
  inj := S.inj
  surj := S.surj
  exact := S.exact
  strict_ι j := S.strict_ι (j - r)
  strict_π j := S.strict_π (j - r)

/-- Twisting preserves `FilteredModule.IsSaturated`. -/
lemma FLModule.twist_isSaturated {M : FLModule R σ p} {r : ℕ} {u : Rˣ}
    {hbound : M.fil (p - 1 - r) = ⊥}
    (hsat : M.toFilteredModule.IsSaturated) :
    (M.twist r u hbound).toFilteredModule.IsSaturated :=
  fun i a x ha hax => hsat (i - r) a x ha hax

/-- Twisting `FLModule.rankOne R σ p s hs` by `(r, 1)` is isomorphic to `FLModule.rankOne R σ p (s + r) hsr`. -/
def FLModule.rankOne_twist_iso (s r : ℕ) (hsr : s + r < p - 1) :
    FLModule.Hom
      ((FLModule.rankOne R σ p s (by omega)).twist r 1 (by
        have hnot : ¬ (p - 1 - r ≤ s) := by omega
        simp [FLModule.rankOne, hnot]))
      (FLModule.rankOne R σ p (s + r) hsr) where
  toLinearMap := LinearMap.id
  map_fil j := by
    rintro _ ⟨x, hx, rfl⟩
    change x ∈ (if j ≤ s + r then (⊤ : Submodule R R) else ⊥)
    change x ∈ (if j - r ≤ s then (⊤ : Submodule R R) else ⊥) at hx
    by_cases hj : j ≤ s + r
    · simp only [hj, ↓reduceIte]; exact Submodule.mem_top
    · have hnot : ¬ (j - r ≤ s) := by omega
      simp only [hj, hnot, ↓reduceIte] at hx ⊢
      exact hx
  comm_divFrob j x := by
    change p ^ (r - j) • ((1 : R) • (FLModule.rankOne R σ p s (by omega)).divFrob (j - r) x) =
      (FLModule.rankOne R σ p (s + r) hsr).divFrob j ⟨x.1, _⟩
    rw [one_smul]
    by_cases hj : j ≤ s + r
    · have hjr : j - r ≤ s := by omega
      simp only [FLModule.rankOne, hj, hjr, dite_true, LinearMap.coe_mk, AddHom.coe_mk]
      rw [← mul_nsmul', ← pow_add]
      have hexp : r - j + (s - (j - r)) = s + r - j := by omega
      rw [hexp]
    · have hjr : ¬ (j - r ≤ s) := by omega
      simp only [FLModule.rankOne, hj, hjr, dite_false]
      change p ^ (r - j) • (0 : R) = 0
      exact smul_zero _

/-- Inverse of `FLModule.rankOne_twist_iso`. -/
def FLModule.rankOne_twist_iso_symm (s r : ℕ) (hsr : s + r < p - 1) :
    FLModule.Hom
      (FLModule.rankOne R σ p (s + r) hsr)
      ((FLModule.rankOne R σ p s (by omega)).twist r 1 (by
        have hnot : ¬ (p - 1 - r ≤ s) := by omega
        simp [FLModule.rankOne, hnot])) where
  toLinearMap := LinearMap.id
  map_fil j := by
    rintro _ ⟨x, hx, rfl⟩
    change x ∈ (if j - r ≤ s then (⊤ : Submodule R R) else ⊥)
    change x ∈ (if j ≤ s + r then (⊤ : Submodule R R) else ⊥) at hx
    by_cases hj : j ≤ s + r
    · have hjr : j - r ≤ s := by omega
      simp only [hjr, ↓reduceIte]; exact Submodule.mem_top
    · have hjr : ¬ (j - r ≤ s) := by omega
      simp only [hj, hjr, ↓reduceIte] at hx ⊢
      exact hx
  comm_divFrob j x := by
    change (FLModule.rankOne R σ p (s + r) hsr).divFrob j x =
      p ^ (r - j) • ((1 : R) • (FLModule.rankOne R σ p s (by omega)).divFrob (j - r) ⟨x.1, _⟩)
    rw [one_smul]
    by_cases hj : j ≤ s + r
    · have hjr : j - r ≤ s := by omega
      simp only [FLModule.rankOne, hj, hjr, dite_true, LinearMap.coe_mk, AddHom.coe_mk]
      rw [← mul_nsmul', ← pow_add]
      have hexp : r - j + (s - (j - r)) = s + r - j := by omega
      rw [hexp]
    · have hjr : ¬ (j - r ≤ s) := by omega
      simp only [FLModule.rankOne, hj, hjr, dite_false]
      change (0 : R) = p ^ (r - j) • (0 : R)
      exact (smul_zero _).symm

/-- Twisting by `(r, 1)` preserves `FLModule.HasRankOneDevissage` when `M.fil (p - 1 - r) = ⊥`
and `R` is nontrivial (or via `Subsingleton` when `R` is trivial). -/
lemma FLModule.HasRankOneDevissage.twist {M : FLModule R σ p} (hM : FLModule.HasRankOneDevissage M)
    {r : ℕ} (hbound : M.fil (p - 1 - r) = ⊥) :
    FLModule.HasRankOneDevissage (M.twist r 1 hbound) := by
  induction hM with
  | zero B hsub =>
    exact FLModule.HasRankOneDevissage.zero _ hsub
  | rankOne s hs B f g hfg hgf =>
    by_cases hsub : Subsingleton B.Carrier
    · exact FLModule.HasRankOneDevissage.zero _ hsub
    · have hsr : s + r < p - 1 := by
        by_contra hge
        have hle : p - 1 - r ≤ s := by omega
        have htop : (FLModule.rankOne R σ p s hs).fil (p - 1 - r) = ⊤ := by
          simp [FLModule.rankOne, hle]
        have h1 : g.toLinearMap 1 ∈ B.fil (p - 1 - r) :=
          g.map_fil (p - 1 - r) ⟨1, htop.symm ▸ trivial, rfl⟩
        rw [hbound, Submodule.mem_bot] at h1
        have h10 : (1 : R) = 0 := by
          have := congrArg f.toLinearMap h1
          rw [hfg 1, map_zero] at this
          exact this
        apply hsub
        refine ⟨fun x y => ?_⟩
        have hx : x = (1 : R) • x := (one_smul R x).symm
        have hy : y = (1 : R) • y := (one_smul R y).symm
        rw [hx, hy, h10, zero_smul, zero_smul]
      have hRbound : (FLModule.rankOne R σ p s hs).fil (p - 1 - r) = ⊥ := by
        have hnot : ¬ (p - 1 - r ≤ s) := by omega
        simp [FLModule.rankOne, hnot]
      exact FLModule.HasRankOneDevissage.rankOne (s + r) hsr (B.twist r 1 hbound)
        (FLModule.Hom.comp (FLModule.rankOne_twist_iso s r hsr) (f.twist r 1 hbound hRbound))
        (FLModule.Hom.comp (g.twist r 1 hRbound hbound) (FLModule.rankOne_twist_iso_symm s r hsr))
        hfg hgf
  | ext SB _ _ ih₁ ih₂ =>
    have hE1 : _ := (SB.twist r 1 hbound)
    exact FLModule.HasRankOneDevissage.ext hE1 (ih₁ _) (ih₂ _)

end FLModuleTwist

/-! ### Short Five Lemma and Twisting Realization Isomorphism `T_cris^*(M ⊗ χ^r) ≃ T_cris^*(M) ⊗ χ^r` -/

section TwistRealization

/-- Short Five Lemma for `AddCommGroup`s (used to propagate bijectivity along rank-1 dévissage). -/
lemma short_five_lemma_bijective {A₁ B₁ C₁ A₂ B₂ C₂ : Type*}
    [AddCommGroup A₁] [AddCommGroup B₁] [AddCommGroup C₁]
    [AddCommGroup A₂] [AddCommGroup B₂] [AddCommGroup C₂]
    (i₁ : A₁ →+ B₁) (p₁ : B₁ →+ C₁)
    (i₂ : A₂ →+ B₂) (p₂ : B₂ →+ C₂)
    (fA : A₁ →+ A₂) (fB : B₁ →+ B₂) (fC : C₁ →+ C₂)
    (_hi₁ : Function.Injective i₁) (hp₁ : Function.Surjective p₁)
    (hex₁ : Set.range i₁ = {b | p₁ b = 0})
    (hi₂ : Function.Injective i₂) (_hp₂ : Function.Surjective p₂)
    (hex₂ : Set.range i₂ = {b | p₂ b = 0})
    (hcomm₁ : ∀ a, fB (i₁ a) = i₂ (fA a))
    (hcomm₂ : ∀ b, p₂ (fB b) = fC (p₁ b))
    (hfA : Function.Bijective fA) (hfC : Function.Bijective fC) :
    Function.Bijective fB := by
  constructor
  · intro x y hxy
    have hsub : fB (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hp_zero : fC (p₁ (x - y)) = 0 := by rw [← hcomm₂, hsub, map_zero]
    have hp1_zero : p₁ (x - y) = 0 := hfC.1 (hp_zero.trans (map_zero fC).symm)
    have hmem : x - y ∈ Set.range i₁ := by rw [hex₁]; exact hp1_zero
    rcases hmem with ⟨a, ha⟩
    have hi2_zero : i₂ (fA a) = 0 := by rw [← hcomm₁, ha, hsub]
    have ha0 : a = 0 := hfA.1 (hi₂ (hi2_zero.trans (map_zero i₂).symm) |>.trans (map_zero fA).symm)
    have hxy0 : x - y = 0 := by rw [← ha, ha0, map_zero]
    exact sub_eq_zero.mp hxy0
  · intro b₂
    obtain ⟨c₁, hc₁⟩ := hfC.2 (p₂ b₂)
    obtain ⟨b₁, hb₁⟩ := hp₁ c₁
    have hp2_diff : p₂ (b₂ - fB b₁) = 0 := by
      rw [map_sub, hcomm₂, hb₁, hc₁, sub_self]
    have hmem : b₂ - fB b₁ ∈ Set.range i₂ := by rw [hex₂]; exact hp2_diff
    rcases hmem with ⟨a₂, ha₂⟩
    obtain ⟨a₁, ha₁⟩ := hfA.2 a₂
    refine ⟨b₁ + i₁ a₁, ?_⟩
    rw [map_add, hcomm₁, ha₁, ha₂, add_sub_cancel]

variable {p : ℕ} [hp : ThePrime p]

omit hp in
/-- Helper: descending `P.divFrob` from weight `r` down to weight `j ≤ r`. -/
lemma FLPeriodTarget.divFrob_le {R : Type*} [CommRing R] {σ : R →+* R} {G : Type*} [Group G]
    (P : FLPeriodTarget R σ p G) {r j : ℕ} (hr : r ≤ p - 1) (hjr : j ≤ r) (x : P.fil r) :
    P.divFrob j (by omega) ⟨x.1, P.fil_antitone hjr x.2⟩ =
      p ^ (r - j) • P.divFrob r hr x := by
  have hdesc : ∀ (k j : ℕ) (hjk : j + k = r),
      P.divFrob j (by omega) ⟨x.1, P.fil_antitone (by omega) x.2⟩ =
        p ^ k • P.divFrob r hr x := by
    intro k
    induction k with
    | zero =>
      intro j hjk
      have hjr' : j = r := by omega
      subst hjr'
      simp
    | succ k ih =>
      intro j hjk
      have h1 := P.divFrob_succ j (by omega) ⟨x.1, P.fil_antitone (by omega) x.2⟩
      rw [h1, ih (j + 1) (by omega), pow_succ, mul_nsmul', smul_comm]
  exact hdesc (r - j) j (by omega)

/-- Helper congruence for `Acris.divFrob` across an equality of filtration indices. -/
private lemma Acris.divFrob_congr {i j : ℕ} (hi : i ≤ p - 1) (hj : j ≤ p - 1) (h : i = j)
    (x : Acris.pdFil (p := p) i) (y : Acris.pdFil (p := p) j) (hxy : x.1 = y.1) :
    Acris.divFrob (p := p) i hi x = Acris.divFrob (p := p) j hj y := by
  subst h
  exact congrArg (Acris.divFrob (p := p) i hi) (Subtype.ext hxy)

/-- Helper congruence for `AcrisMod.divFrob` across an equality of filtration indices. -/
private lemma AcrisMod.divFrob_congr (n : ℕ) {i j : ℕ} (hi : i ≤ p - 1) (hj : j ≤ p - 1)
    (h : i = j)
    (x : (AcrisMod.fil (p := p) n i).restrictScalars ℤ_[p])
    (y : (AcrisMod.fil (p := p) n j).restrictScalars ℤ_[p]) (hxy : x.1 = y.1) :
    AcrisMod.divFrob (p := p) n i hi x = AcrisMod.divFrob (p := p) n j hj y := by
  subst h
  exact congrArg (AcrisMod.divFrob (p := p) n i hi) (Subtype.ext hxy)

/-- View an element of `(AcrisPeriodTarget).Carrier` directly with type `Acris`. -/
private def asAcris (x : (AcrisPeriodTarget (p := p)).Carrier) : Acris (p := p) := x

/-- View an element of `(AcrisModPeriodTarget n).Carrier` directly with type `AcrisMod n`. -/
private def asAcrisMod (n : ℕ) (x : (AcrisModPeriodTarget (p := p) n).Carrier) : AcrisMod (p := p) n := x

/-- **Twisting Realization Map on `A_cris`**:
For any `FLModule ℤ_[p] id p` `M` with `M.fil (p - 1 - r) = ⊥` and `r < p - 1`,
multiplication by `Acris.tFontaine ^ r` defines a `ℤ_[p]`-linear map
`TcrisHom M AcrisPeriodTarget →ₗ[ℤ_[p]] TcrisHom (M.twist r 1 hbound) AcrisPeriodTarget`. -/
def TcrisHom.twistMapAcris (M : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p)
    (r : ℕ) (hr : r < p - 1) (hbound : M.fil (p - 1 - r) = ⊥) :
    TcrisHom M (AcrisPeriodTarget (p := p)) →ₗ[ℤ_[p]]
      TcrisHom (M.twist r 1 hbound) (AcrisPeriodTarget (p := p)) where
  toFun f :=
    { toLinearMap :=
        { toFun := fun m => asAcris (f.toLinearMap m) * Acris.tFontaine (p := p) ^ r
          map_add' := fun m₁ m₂ => by
            change asAcris (f.toLinearMap (m₁ + m₂)) * Acris.tFontaine (p := p) ^ r =
              asAcris (f.toLinearMap m₁) * Acris.tFontaine (p := p) ^ r +
                asAcris (f.toLinearMap m₂) * Acris.tFontaine (p := p) ^ r
            rw [map_add]
            exact add_mul (asAcris (f.toLinearMap m₁)) (asAcris (f.toLinearMap m₂)) _
          map_smul' := fun c m => by
            change asAcris (f.toLinearMap (c • m)) * Acris.tFontaine (p := p) ^ r =
              c • (asAcris (f.toLinearMap m) * Acris.tFontaine (p := p) ^ r)
            rw [map_smul]
            change (c • asAcris (f.toLinearMap m)) * Acris.tFontaine (p := p) ^ r =
              c • (asAcris (f.toLinearMap m) * Acris.tFontaine (p := p) ^ r)
            rw [Algebra.smul_def, Algebra.smul_def, mul_assoc] }
      map_fil := fun j hj => by
        rintro _ ⟨m, hm, rfl⟩
        change asAcris (f.toLinearMap m) * Acris.tFontaine (p := p) ^ r ∈ Acris.pdFil (p := p) j
        by_cases hjr : r ≤ j
        · have h1 : asAcris (f.toLinearMap m) ∈ Acris.pdFil (p := p) (j - r) :=
            f.map_fil (j - r) (by omega) ⟨m, hm, rfl⟩
          have h2 : Acris.tFontaine (p := p) ^ r ∈ Acris.pdFil (p := p) r :=
            Acris.tFontaine_pow_mem_pdFil r
          have hmul := Acris.pdFil_mul_mem h1 h2
          rwa [Nat.sub_add_cancel hjr] at hmul
        · have h2 : Acris.tFontaine (p := p) ^ r ∈ Acris.pdFil (p := p) j :=
            Acris.pdFil_antitone (by omega) (Acris.tFontaine_pow_mem_pdFil r)
          exact Ideal.mul_mem_left _ (asAcris (f.toLinearMap m)) h2
      comm_divFrob := fun j hj m => by
        change asAcris (f.toLinearMap (p ^ (r - j) • ((1 : ℤ_[p]) • M.divFrob (j - r) m))) *
            Acris.tFontaine (p := p) ^ r =
          Acris.divFrob j hj ⟨asAcris (f.toLinearMap m.1) * Acris.tFontaine (p := p) ^ r, _⟩
        have hns : f.toLinearMap (p ^ (r - j) • ((1 : ℤ_[p]) • M.divFrob (j - r) m)) =
            p ^ (r - j) • f.toLinearMap (M.divFrob (j - r) m) := by
          rw [one_smul]
          exact f.toLinearMap.toAddMonoidHom.map_nsmul (p ^ (r - j)) (M.divFrob (j - r) m)
        refine (congrArg (fun z => asAcris z * Acris.tFontaine (p := p) ^ r) hns).trans ?_
        have hsmul_mul : (p ^ (r - j) • asAcris (f.toLinearMap (M.divFrob (j - r) m))) *
            Acris.tFontaine (p := p) ^ r =
            p ^ (r - j) • (asAcris (f.toLinearMap (M.divFrob (j - r) m)) *
              Acris.tFontaine (p := p) ^ r) := by
          rw [nsmul_eq_mul, nsmul_eq_mul, mul_assoc]
        refine hsmul_mul.trans ?_
        by_cases hjr : r ≤ j
        · have hrz : r - j = 0 := Nat.sub_eq_zero_of_le hjr
          have hpow1 : p ^ (r - j) • (asAcris (f.toLinearMap (M.divFrob (j - r) m)) *
              Acris.tFontaine (p := p) ^ r) =
              asAcris (f.toLinearMap (M.divFrob (j - r) m)) * Acris.tFontaine (p := p) ^ r := by
            rw [hrz, pow_zero, one_smul]
          refine hpow1.trans ?_
          have h1 : asAcris (f.toLinearMap m.1) ∈ Acris.pdFil (p := p) (j - r) :=
            f.map_fil (j - r) (by omega) ⟨m.1, m.2, rfl⟩
          have h2 : Acris.tFontaine (p := p) ^ r ∈ Acris.pdFil (p := p) r :=
            Acris.tFontaine_pow_mem_pdFil r
          have hcomm : asAcris (f.toLinearMap (M.divFrob (j - r) m)) =
              Acris.divFrob (j - r) (by omega) ⟨asAcris (f.toLinearMap m.1), h1⟩ :=
            f.comm_divFrob (j - r) (by omega) m
          have ht := Acris.divFrob_tFontaine_pow (p := p) r (Nat.le_of_lt hr)
          have hmul := Acris.divFrob_mul (a := j - r) (b := r) (by omega)
            ⟨asAcris (f.toLinearMap m.1), h1⟩ ⟨Acris.tFontaine (p := p) ^ r, h2⟩
          exact (congrArg (· * Acris.tFontaine (p := p) ^ r) hcomm).trans <|
            (congrArg (Acris.divFrob (j - r) (by omega) ⟨asAcris (f.toLinearMap m.1), h1⟩ * ·) ht.symm).trans <|
            hmul.symm.trans (Acris.divFrob_congr (by omega) hj (Nat.sub_add_cancel hjr) _ _ rfl)
        · have h0 : j - r = 0 := Nat.sub_eq_zero_of_le (by omega)
          have hcomm : asAcris (f.toLinearMap (M.divFrob (j - r) m)) =
              Acris.divFrob (j - r) (by omega)
                ⟨asAcris (f.toLinearMap m.1), f.map_fil (j - r) (by omega) ⟨m.1, m.2, rfl⟩⟩ :=
            f.comm_divFrob (j - r) (by omega) m
          have hdiv0 : Acris.divFrob 0 (Nat.zero_le _)
              ⟨asAcris (f.toLinearMap m.1), Acris.pdFil_zero.symm ▸ trivial⟩ =
              Acris.frob (asAcris (f.toLinearMap m.1)) := by
            have h := Acris.p_pow_mul_divFrob (p := p) 0 (Nat.zero_le _)
              ⟨asAcris (f.toLinearMap m.1), Acris.pdFil_zero.symm ▸ trivial⟩
            simpa using h
          have hcomm0 : asAcris (f.toLinearMap (M.divFrob (j - r) m)) =
              Acris.frob (asAcris (f.toLinearMap m.1)) := by
            rw [hcomm, ← hdiv0]
            exact Acris.divFrob_congr (by omega) (Nat.zero_le _) h0 _ _ rfl
          have ht_j : Acris.tFontaine (p := p) ^ r ∈ Acris.pdFil (p := p) j :=
            Acris.pdFil_antitone (by omega) (Acris.tFontaine_pow_mem_pdFil r)
          have hmul_r := Acris.divFrob_mul_right (p := p) j hj
            ⟨Acris.tFontaine (p := p) ^ r, ht_j⟩ (asAcris (f.toLinearMap m.1))
          have hsub_comm : (⟨asAcris (f.toLinearMap m.1) * Acris.tFontaine (p := p) ^ r,
              Ideal.mul_mem_left _ _ ht_j⟩ : Acris.pdFil (p := p) j) =
              ⟨Acris.tFontaine (p := p) ^ r * asAcris (f.toLinearMap m.1),
                Ideal.mul_mem_right _ _ ht_j⟩ :=
            Subtype.ext (mul_comm _ _)
          have ht_desc : Acris.divFrob j hj ⟨Acris.tFontaine (p := p) ^ r, ht_j⟩ =
              p ^ (r - j) • Acris.divFrob r (Nat.le_of_lt hr)
                ⟨Acris.tFontaine (p := p) ^ r, Acris.tFontaine_pow_mem_pdFil r⟩ :=
            (AcrisPeriodTarget (p := p)).divFrob_le (r := r) (j := j) (Nat.le_of_lt hr) (by omega)
              ⟨Acris.tFontaine (p := p) ^ r, Acris.tFontaine_pow_mem_pdFil r⟩
          have ht_fix : Acris.divFrob r (Nat.le_of_lt hr)
              ⟨Acris.tFontaine (p := p) ^ r, Acris.tFontaine_pow_mem_pdFil r⟩ =
              Acris.tFontaine (p := p) ^ r := Acris.divFrob_tFontaine_pow r (Nat.le_of_lt hr)
          have hlhs : p ^ (r - j) • (asAcris (f.toLinearMap (M.divFrob (j - r) m)) *
              Acris.tFontaine (p := p) ^ r) =
              p ^ (r - j) • (Acris.frob (asAcris (f.toLinearMap m.1)) *
                Acris.tFontaine (p := p) ^ r) :=
            congrArg (fun z => p ^ (r - j) • (z * Acris.tFontaine (p := p) ^ r)) hcomm0
          have hrhs : Acris.divFrob j hj
              ⟨asAcris (f.toLinearMap m.1) * Acris.tFontaine (p := p) ^ r,
                Ideal.mul_mem_left _ _ ht_j⟩ =
              (p ^ (r - j) • Acris.tFontaine (p := p) ^ r) *
                Acris.frob (asAcris (f.toLinearMap m.1)) := by
            refine (congrArg (Acris.divFrob j hj) hsub_comm).trans ?_
            refine hmul_r.trans ?_
            exact congrArg (· * Acris.frob (asAcris (f.toLinearMap m.1))) (ht_desc.trans (congrArg (p ^ (r - j) • ·) ht_fix))
          have hmid : p ^ (r - j) • (Acris.frob (asAcris (f.toLinearMap m.1)) *
              Acris.tFontaine (p := p) ^ r) =
              (p ^ (r - j) • Acris.tFontaine (p := p) ^ r) *
                Acris.frob (asAcris (f.toLinearMap m.1)) := by
            rw [nsmul_eq_mul, nsmul_eq_mul]
            ring
          exact hlhs.trans (hmid.trans (hrhs.symm.trans (Acris.divFrob_congr hj hj rfl _ _ rfl))) }
  map_add' f₁ f₂ := TcrisHom.ext fun m =>
    add_mul (asAcris (f₁.toLinearMap m)) (asAcris (f₂.toLinearMap m)) _
  map_smul' c f := TcrisHom.ext fun m => by
    change (c • asAcris (f.toLinearMap m)) * Acris.tFontaine (p := p) ^ r =
      c • (asAcris (f.toLinearMap m) * Acris.tFontaine (p := p) ^ r)
    rw [Algebra.smul_def, Algebra.smul_def, mul_assoc]

/-- `Gp p`-equivariance of `TcrisHom.twistMapAcris`:
`g • (twistMap f) = χ(g)^r • twistMap (g • f)` (i.e. `T_cris^*(M) ⊗ χ^r → T_cris^*(M.twist r)`). -/
lemma TcrisHom.twistMapAcris_galAct (M : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p)
    (r : ℕ) (hr : r < p - 1) (hbound : M.fil (p - 1 - r) = ⊥)
    (g : Gp p) (f : TcrisHom M (AcrisPeriodTarget (p := p))) :
    TcrisHom.galAction (M.twist r 1 hbound) (AcrisPeriodTarget (p := p)) g
        (TcrisHom.twistMapAcris M r hr hbound f) =
      ((cyclotomicGp g : ℤ_[p]) ^ r) •
        TcrisHom.twistMapAcris M r hr hbound
          (TcrisHom.galAction M (AcrisPeriodTarget (p := p)) g f) := by
  ext m
  change Acris.galAct g (asAcris (f.toLinearMap m) * Acris.tFontaine (p := p) ^ r) =
    ((cyclotomicGp g : ℤ_[p]) ^ r) •
      (Acris.galAct g (asAcris (f.toLinearMap m)) * Acris.tFontaine (p := p) ^ r)
  rw [map_mul, Acris.galAct_tFontaine_pow, mul_smul_comm]

/-- Naturality of `TcrisHom.twistMapAcris` with respect to `FLModule.Hom`. -/
lemma TcrisHom.twistMapAcris_natural {A B : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p}
    (u : FLModule.Hom A B) (r : ℕ) (hr : r < p - 1)
    (hA : A.fil (p - 1 - r) = ⊥) (hB : B.fil (p - 1 - r) = ⊥)
    (f : TcrisHom B (AcrisPeriodTarget (p := p))) :
    TcrisHom.map (AcrisPeriodTarget (p := p)) (u.twist r 1 hA hB)
        (TcrisHom.twistMapAcris B r hr hB f) =
      TcrisHom.twistMapAcris A r hr hA (TcrisHom.map (AcrisPeriodTarget (p := p)) u f) := by
  ext a
  rfl

/-- **Integral Twisting Realization Theorem**:
For every `FLModule ℤ_[p] id p` `M` admitting a rank-1 dévissage with `M.fil (p - 1 - r) = ⊥`
and `r < p - 1`, `TcrisHom.twistMapAcris` is a `Gp p`-equivariant isomorphism
`T_cris^*(M, A_cris) ⊗ χ^r ≃ₗ[ℤ_[p]] T_cris^*(M.twist r 1 hbound, A_cris)`. -/
theorem TcrisHom.twistMapAcris_bijective_of_devissage
    {M : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p} (hM : FLModule.HasRankOneDevissage M)
    (r : ℕ) (hr : r < p - 1) (hbound : M.fil (p - 1 - r) = ⊥) :
    Function.Bijective (TcrisHom.twistMapAcris M r hr hbound) := by
  induction hM with
  | zero B hsub =>
    constructor
    · intro f₁ f₂ _
      ext b
      have hb0 : b = 0 := Subsingleton.elim b 0
      rw [hb0, map_zero, map_zero]
    · intro g
      refine ⟨0, ?_⟩
      ext b
      have hb0 : b = 0 := hsub.elim b 0
      rw [hb0, map_zero, map_zero]
  | rankOne s hs B isoF isoG hfg hgf =>
    have hsr : s + r < p - 1 := by
      by_contra hge
      have hle : p - 1 - r ≤ s := by omega
      have htop : (FLModule.rankOne ℤ_[p] (RingHom.id ℤ_[p]) p s hs).fil (p - 1 - r) = ⊤ := by
        simp [FLModule.rankOne, hle]
      have h1 : isoG.toLinearMap 1 ∈ B.fil (p - 1 - r) :=
        isoG.map_fil (p - 1 - r) ⟨1, htop.symm ▸ trivial, rfl⟩
      rw [hbound, Submodule.mem_bot] at h1
      have h10 : (1 : ℤ_[p]) = 0 := by
        have := congrArg isoF.toLinearMap h1
        rw [hfg 1, map_zero] at this
        exact this
      exact one_ne_zero h10
    have hRbound : (FLModule.rankOne ℤ_[p] (RingHom.id ℤ_[p]) p s hs).fil (p - 1 - r) = ⊥ := by
      have hnot : ¬ (p - 1 - r ≤ s) := by omega
      simp [FLModule.rankOne, hnot]
    -- Reduce from `B` to `rankOne s` via the isomorphism `isoF` / `isoG`.
    have hbij_rankOne : Function.Bijective
        (TcrisHom.twistMapAcris (FLModule.rankOne ℤ_[p] (RingHom.id ℤ_[p]) p s hs) r hr hRbound) := by
      -- Compose with `equivCyclotomicAcris s` and `equivCyclotomicAcris (s + r)`.
      let e1 := TcrisHom.equivCyclotomicAcris (p := p) s hs
      let e2 := TcrisHom.equivCyclotomicAcris (p := p) (s + r) hsr
      let isoR := FLModule.rankOne_twist_iso (R := ℤ_[p]) (σ := RingHom.id ℤ_[p]) (p := p) s r hsr
      let isoR_symm := FLModule.rankOne_twist_iso_symm (R := ℤ_[p]) (σ := RingHom.id ℤ_[p]) (p := p) s r hsr
      have hcomp_eq : ∀ b : ℤ_[p],
          TcrisHom.map (AcrisPeriodTarget (p := p)) isoR_symm
            (TcrisHom.twistMapAcris (FLModule.rankOne ℤ_[p] (RingHom.id ℤ_[p]) p s hs) r hr hRbound
              (e1.symm b)) = e2.symm b := by
        intro b
        ext a
        change asAcris ((e1.symm b).toLinearMap a) * Acris.tFontaine (p := p) ^ r =
          asAcris ((e2.symm b).toLinearMap a)
        rw [show asAcris ((e1.symm b).toLinearMap a) = a • (b • Acris.tFontaine (p := p) ^ s) from
              TcrisHom.equivCyclotomicAcris_symm_apply s hs b a,
            show asAcris ((e2.symm b).toLinearMap a) = a • (b • Acris.tFontaine (p := p) ^ (s + r)) from
              TcrisHom.equivCyclotomicAcris_symm_apply (s + r) hsr b a,
            smul_mul_assoc, smul_mul_assoc, pow_add]
      have hmap_bij : Function.Bijective (TcrisHom.map (AcrisPeriodTarget (p := p)) isoR_symm) := by
        refine Function.bijective_iff_has_inverse.mpr
          ⟨TcrisHom.map (AcrisPeriodTarget (p := p)) isoR,
           fun f => TcrisHom.ext fun _ => rfl,
           fun f => TcrisHom.ext fun _ => rfl⟩
      have hcomp_bij : Function.Bijective
          ((TcrisHom.map (AcrisPeriodTarget (p := p)) isoR_symm) ∘
            (TcrisHom.twistMapAcris (FLModule.rankOne ℤ_[p] (RingHom.id ℤ_[p]) p s hs) r hr hRbound)) := by
        have hfun : ((TcrisHom.map (AcrisPeriodTarget (p := p)) isoR_symm) ∘
            (TcrisHom.twistMapAcris (FLModule.rankOne ℤ_[p] (RingHom.id ℤ_[p]) p s hs) r hr hRbound)) =
            e2.symm ∘ e1 := by
          funext f
          have h := hcomp_eq (e1 f)
          simpa [Function.comp] using h
        rw [hfun]
        exact e2.symm.bijective.comp e1.bijective
      exact (Function.Bijective.of_comp_iff' hmap_bij _).mp hcomp_bij
    have hmapF_bij : Function.Bijective (TcrisHom.map (AcrisPeriodTarget (p := p)) isoF) :=
      Function.bijective_iff_has_inverse.mpr
        ⟨TcrisHom.map (AcrisPeriodTarget (p := p)) isoG,
         fun f => TcrisHom.ext fun x => congrArg f.toLinearMap (hfg x),
         fun f => TcrisHom.ext fun y => congrArg f.toLinearMap (hgf y)⟩
    have hmapFt_bij : Function.Bijective
        (TcrisHom.map (AcrisPeriodTarget (p := p)) (isoF.twist r 1 hbound hRbound)) :=
      Function.bijective_iff_has_inverse.mpr
        ⟨TcrisHom.map (AcrisPeriodTarget (p := p)) (isoG.twist r 1 hRbound hbound),
         fun f => TcrisHom.ext fun x => congrArg f.toLinearMap (hfg x),
         fun f => TcrisHom.ext fun y => congrArg f.toLinearMap (hgf y)⟩
    have hnat : (TcrisHom.twistMapAcris B r hr hbound) ∘
        (TcrisHom.map (AcrisPeriodTarget (p := p)) isoF) =
        (TcrisHom.map (AcrisPeriodTarget (p := p)) (isoF.twist r 1 hbound hRbound)) ∘
        (TcrisHom.twistMapAcris (FLModule.rankOne ℤ_[p] (RingHom.id ℤ_[p]) p s hs) r hr hRbound) := by
      funext f
      exact (TcrisHom.twistMapAcris_natural isoF r hr hbound hRbound f).symm
    have hcomp_bij : Function.Bijective
        ((TcrisHom.twistMapAcris B r hr hbound) ∘
          (TcrisHom.map (AcrisPeriodTarget (p := p)) isoF)) := by
      rw [hnat]
      exact hmapFt_bij.comp hbij_rankOne
    exact (Function.Bijective.of_comp_iff _ hmapF_bij).mp hcomp_bij
  | ext SB h₁ h₂ ih₁ ih₂ =>
    let hST := SB.twist r 1 hbound
    have hEX₁ := TcrisHom.shortExact_of_devissage (AcrisPeriodTarget (p := p))
      (AcrisPeriodTarget.fundExactSurj (p := p)) SB h₂
    have hEX₂ := TcrisHom.shortExact_of_devissage (AcrisPeriodTarget (p := p))
      (AcrisPeriodTarget.fundExactSurj (p := p)) hST (h₂.twist _)
    exact short_five_lemma_bijective
      (TcrisHom.map (AcrisPeriodTarget (p := p)) SB.π)
      (TcrisHom.map (AcrisPeriodTarget (p := p)) SB.ι)
      (TcrisHom.map (AcrisPeriodTarget (p := p)) hST.π)
      (TcrisHom.map (AcrisPeriodTarget (p := p)) hST.ι)
      (TcrisHom.twistMapAcris _ r hr _).toAddMonoidHom
      (TcrisHom.twistMapAcris _ r hr hbound).toAddMonoidHom
      (TcrisHom.twistMapAcris _ r hr _).toAddMonoidHom
      hEX₁.1 hEX₁.2.2 hEX₁.2.1
      hEX₂.1 hEX₂.2.2 hEX₂.2.1
      (fun f => (TcrisHom.twistMapAcris_natural SB.π r hr hbound _ f).symm)
      (fun f => TcrisHom.twistMapAcris_natural SB.ι r hr _ hbound f)
      (ih₂ _) (ih₁ _)

/-- **Integral Twisting Realization `LinearEquiv`**:
`T_cris^*(M, A_cris) ≃ₗ[ℤ_[p]] T_cris^*(M.twist r 1 hbound, A_cris)` (`Gp p`-equivariantly
with a twist by `χ^r`). -/
noncomputable def TcrisHom.twistEquivAcris_of_devissage
    {M : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p} (hM : FLModule.HasRankOneDevissage M)
    (r : ℕ) (hr : r < p - 1) (hbound : M.fil (p - 1 - r) = ⊥) :
    TcrisHom M (AcrisPeriodTarget (p := p)) ≃ₗ[ℤ_[p]]
      TcrisHom (M.twist r 1 hbound) (AcrisPeriodTarget (p := p)) :=
  LinearEquiv.ofBijective (TcrisHom.twistMapAcris M r hr hbound)
    (TcrisHom.twistMapAcris_bijective_of_devissage hM r hr hbound)

set_option maxHeartbeats 400000 in
/-- **Twisting Realization Map on `A_cris / p^n`**:
multiplication by `AcrisMod.mk n (Acris.tFontaine ^ r)` defines a `ℤ_[p]`-linear map
`TcrisHom M (AcrisModPeriodTarget n) →ₗ[ℤ_[p]] TcrisHom (M.twist r 1 hbound) (AcrisModPeriodTarget n)`. -/
def TcrisHom.twistMapAcrisMod (n : ℕ) (M : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p)
    (r : ℕ) (hr : r < p - 1) (hbound : M.fil (p - 1 - r) = ⊥) :
    TcrisHom M (AcrisModPeriodTarget (p := p) n) →ₗ[ℤ_[p]]
      TcrisHom (M.twist r 1 hbound) (AcrisModPeriodTarget (p := p) n) where
  toFun f :=
    { toLinearMap :=
        { toFun := fun m => asAcrisMod n (f.toLinearMap m) *
            AcrisMod.mk n (Acris.tFontaine (p := p) ^ r)
          map_add' := fun m₁ m₂ => by
            change asAcrisMod n (f.toLinearMap (m₁ + m₂)) *
                AcrisMod.mk n (Acris.tFontaine (p := p) ^ r) =
              asAcrisMod n (f.toLinearMap m₁) * AcrisMod.mk n (Acris.tFontaine (p := p) ^ r) +
                asAcrisMod n (f.toLinearMap m₂) * AcrisMod.mk n (Acris.tFontaine (p := p) ^ r)
            rw [map_add]
            exact add_mul (asAcrisMod n (f.toLinearMap m₁)) (asAcrisMod n (f.toLinearMap m₂)) _
          map_smul' := fun c m => by
            change asAcrisMod n (f.toLinearMap (c • m)) *
                AcrisMod.mk n (Acris.tFontaine (p := p) ^ r) =
              c • (asAcrisMod n (f.toLinearMap m) * AcrisMod.mk n (Acris.tFontaine (p := p) ^ r))
            rw [map_smul]
            change (c • asAcrisMod n (f.toLinearMap m)) *
                AcrisMod.mk n (Acris.tFontaine (p := p) ^ r) =
              c • (asAcrisMod n (f.toLinearMap m) * AcrisMod.mk n (Acris.tFontaine (p := p) ^ r))
            rw [Algebra.smul_def, Algebra.smul_def, mul_assoc] }
      map_fil := fun j hj => by
        rintro _ ⟨m, hm, rfl⟩
        change asAcrisMod n (f.toLinearMap m) * AcrisMod.mk n (Acris.tFontaine (p := p) ^ r) ∈
          AcrisMod.fil (p := p) n j
        by_cases hjr : r ≤ j
        · have h1 : asAcrisMod n (f.toLinearMap m) ∈ AcrisMod.fil (p := p) n (j - r) :=
            f.map_fil (j - r) (by omega) ⟨m, hm, rfl⟩
          have h2 : AcrisMod.mk n (Acris.tFontaine (p := p) ^ r) ∈ AcrisMod.fil (p := p) n r :=
            Ideal.mem_map_of_mem _ (Acris.tFontaine_pow_mem_pdFil r)
          have hmul := AcrisMod.fil_mul_mem h1 h2
          rwa [Nat.sub_add_cancel hjr] at hmul
        · have h2 : AcrisMod.mk n (Acris.tFontaine (p := p) ^ r) ∈ AcrisMod.fil (p := p) n j :=
            Ideal.mem_map_of_mem _ (Acris.pdFil_antitone (by omega)
              (Acris.tFontaine_pow_mem_pdFil r))
          exact Ideal.mul_mem_left _ (asAcrisMod n (f.toLinearMap m)) h2
      comm_divFrob := fun j hj m => by
        change asAcrisMod n (f.toLinearMap (p ^ (r - j) • ((1 : ℤ_[p]) • M.divFrob (j - r) m))) *
            AcrisMod.mk n (Acris.tFontaine (p := p) ^ r) =
          AcrisMod.divFrob n j hj
            ⟨asAcrisMod n (f.toLinearMap m.1) * AcrisMod.mk n (Acris.tFontaine (p := p) ^ r), _⟩
        have hns : f.toLinearMap (p ^ (r - j) • ((1 : ℤ_[p]) • M.divFrob (j - r) m)) =
            p ^ (r - j) • f.toLinearMap (M.divFrob (j - r) m) := by
          rw [one_smul]
          exact f.toLinearMap.toAddMonoidHom.map_nsmul (p ^ (r - j)) (M.divFrob (j - r) m)
        refine (congrArg (fun z => asAcrisMod n z * AcrisMod.mk n (Acris.tFontaine (p := p) ^ r)) hns).trans ?_
        have hsmul_mul : (p ^ (r - j) • asAcrisMod n (f.toLinearMap (M.divFrob (j - r) m))) *
            AcrisMod.mk n (Acris.tFontaine (p := p) ^ r) =
            p ^ (r - j) • (asAcrisMod n (f.toLinearMap (M.divFrob (j - r) m)) *
              AcrisMod.mk n (Acris.tFontaine (p := p) ^ r)) := by
          rw [nsmul_eq_mul, nsmul_eq_mul, mul_assoc]
        refine hsmul_mul.trans ?_
        have ht_pd : Acris.tFontaine (p := p) ^ r ∈ Acris.pdFil (p := p) r :=
          Acris.tFontaine_pow_mem_pdFil r
        have ht_fil : AcrisMod.mk n (Acris.tFontaine (p := p) ^ r) ∈ AcrisMod.fil (p := p) n r :=
          Ideal.mem_map_of_mem _ ht_pd
        have ht_fix : AcrisMod.divFrob n r (Nat.le_of_lt hr)
            ⟨AcrisMod.mk n (Acris.tFontaine (p := p) ^ r), ht_fil⟩ =
            AcrisMod.mk n (Acris.tFontaine (p := p) ^ r) := by
          rw [AcrisMod.divFrob_mk n r (Nat.le_of_lt hr) ⟨Acris.tFontaine (p := p) ^ r, ht_pd⟩,
            Acris.divFrob_tFontaine_pow r (Nat.le_of_lt hr)]
        by_cases hjr : r ≤ j
        · have hrz : r - j = 0 := Nat.sub_eq_zero_of_le hjr
          have hpow1 : p ^ (r - j) • (asAcrisMod n (f.toLinearMap (M.divFrob (j - r) m)) *
              AcrisMod.mk n (Acris.tFontaine (p := p) ^ r)) =
              asAcrisMod n (f.toLinearMap (M.divFrob (j - r) m)) *
                AcrisMod.mk n (Acris.tFontaine (p := p) ^ r) := by
            rw [hrz, pow_zero, one_smul]
          refine hpow1.trans ?_
          have h1 : asAcrisMod n (f.toLinearMap m.1) ∈ AcrisMod.fil (p := p) n (j - r) :=
            f.map_fil (j - r) (by omega) ⟨m.1, m.2, rfl⟩
          have hcomm : asAcrisMod n (f.toLinearMap (M.divFrob (j - r) m)) =
              AcrisMod.divFrob n (j - r) (by omega) ⟨asAcrisMod n (f.toLinearMap m.1), h1⟩ :=
            f.comm_divFrob (j - r) (by omega) m
          have hmul := AcrisMod.divFrob_mul (n := n) (a := j - r) (b := r) (by omega) h1 ht_fil
            (AcrisMod.fil_mul_mem h1 ht_fil)
          exact (congrArg (· * AcrisMod.mk n (Acris.tFontaine (p := p) ^ r)) hcomm).trans <|
            (congrArg (AcrisMod.divFrob n (j - r) (by omega) ⟨asAcrisMod n (f.toLinearMap m.1), h1⟩ * ·) ht_fix.symm).trans <|
            hmul.symm.trans (AcrisMod.divFrob_congr n (by omega) hj (Nat.sub_add_cancel hjr) _ _ rfl)
        · have h0 : j - r = 0 := Nat.sub_eq_zero_of_le (by omega)
          have hcomm : asAcrisMod n (f.toLinearMap (M.divFrob (j - r) m)) =
              AcrisMod.divFrob n (j - r) (by omega)
                ⟨asAcrisMod n (f.toLinearMap m.1), f.map_fil (j - r) (by omega) ⟨m.1, m.2, rfl⟩⟩ :=
            f.comm_divFrob (j - r) (by omega) m
          have hfm_0 : asAcrisMod n (f.toLinearMap m.1) ∈ AcrisMod.fil (p := p) n 0 := by
            obtain ⟨a₀, ha₀⟩ := Ideal.Quotient.mk_surjective (asAcrisMod n (f.toLinearMap m.1))
            have ha₀' : AcrisMod.mk n a₀ = asAcrisMod n (f.toLinearMap m.1) := ha₀
            rw [← ha₀']
            exact Ideal.mem_map_of_mem _ (Acris.pdFil_zero.symm ▸ trivial)
          have hcomm0 : asAcrisMod n (f.toLinearMap (M.divFrob (j - r) m)) =
              AcrisMod.divFrob n 0 (Nat.zero_le _) ⟨asAcrisMod n (f.toLinearMap m.1), hfm_0⟩ :=
            hcomm.trans (AcrisMod.divFrob_congr n (by omega) (Nat.zero_le _) h0 _ _ rfl)
          have ht_j : AcrisMod.mk n (Acris.tFontaine (p := p) ^ r) ∈ AcrisMod.fil (p := p) n j :=
            (AcrisModPeriodTarget (p := p) n).fil_antitone (by omega) ht_fil
          have hmul := AcrisMod.divFrob_mul (n := n) (a := 0) (b := j) (by omega) hfm_0 ht_j
            (AcrisMod.fil_mul_mem hfm_0 ht_j)
          have ht_desc : AcrisMod.divFrob n j hj
              ⟨AcrisMod.mk n (Acris.tFontaine (p := p) ^ r), ht_j⟩ =
              p ^ (r - j) • AcrisMod.divFrob n r (Nat.le_of_lt hr)
                ⟨AcrisMod.mk n (Acris.tFontaine (p := p) ^ r), ht_fil⟩ :=
            (AcrisModPeriodTarget (p := p) n).divFrob_le (r := r) (j := j) (Nat.le_of_lt hr) (by omega)
              ⟨AcrisMod.mk n (Acris.tFontaine (p := p) ^ r), ht_fil⟩
          have hlhs : p ^ (r - j) • (asAcrisMod n (f.toLinearMap (M.divFrob (j - r) m)) *
              AcrisMod.mk n (Acris.tFontaine (p := p) ^ r)) =
              p ^ (r - j) • (AcrisMod.divFrob n 0 (Nat.zero_le _)
                ⟨asAcrisMod n (f.toLinearMap m.1), hfm_0⟩ *
                AcrisMod.mk n (Acris.tFontaine (p := p) ^ r)) :=
            congrArg (fun z => p ^ (r - j) • (z * AcrisMod.mk n (Acris.tFontaine (p := p) ^ r))) hcomm0
          have hrhs : AcrisMod.divFrob n j hj
              ⟨asAcrisMod n (f.toLinearMap m.1) * AcrisMod.mk n (Acris.tFontaine (p := p) ^ r),
                Ideal.mul_mem_left _ _ ht_j⟩ =
              AcrisMod.divFrob n 0 (Nat.zero_le _) ⟨asAcrisMod n (f.toLinearMap m.1), hfm_0⟩ *
                (p ^ (r - j) • AcrisMod.mk n (Acris.tFontaine (p := p) ^ r)) := by
            have h0j : AcrisMod.divFrob n j hj
                ⟨asAcrisMod n (f.toLinearMap m.1) * AcrisMod.mk n (Acris.tFontaine (p := p) ^ r),
                  Ideal.mul_mem_left _ _ ht_j⟩ =
                AcrisMod.divFrob n (0 + j) (by omega)
                  ⟨asAcrisMod n (f.toLinearMap m.1) * AcrisMod.mk n (Acris.tFontaine (p := p) ^ r),
                    AcrisMod.fil_mul_mem hfm_0 ht_j⟩ :=
              AcrisMod.divFrob_congr n hj (by omega) (Nat.zero_add j).symm _ _ rfl
            refine h0j.trans (hmul.trans ?_)
            exact congrArg (AcrisMod.divFrob n 0 (Nat.zero_le _) ⟨asAcrisMod n (f.toLinearMap m.1), hfm_0⟩ * ·)
              (ht_desc.trans (congrArg (p ^ (r - j) • ·) ht_fix))
          have hmid : p ^ (r - j) • (AcrisMod.divFrob n 0 (Nat.zero_le _)
              ⟨asAcrisMod n (f.toLinearMap m.1), hfm_0⟩ *
              AcrisMod.mk n (Acris.tFontaine (p := p) ^ r)) =
              AcrisMod.divFrob n 0 (Nat.zero_le _) ⟨asAcrisMod n (f.toLinearMap m.1), hfm_0⟩ *
                (p ^ (r - j) • AcrisMod.mk n (Acris.tFontaine (p := p) ^ r)) := by
            rw [nsmul_eq_mul, nsmul_eq_mul]
            ring
          exact hlhs.trans (hmid.trans (hrhs.symm.trans (AcrisMod.divFrob_congr n hj hj rfl _ _ rfl))) }
  map_add' f₁ f₂ := TcrisHom.ext fun m =>
    add_mul (asAcrisMod n (f₁.toLinearMap m)) (asAcrisMod n (f₂.toLinearMap m)) _
  map_smul' c f := TcrisHom.ext fun m => by
    change (c • asAcrisMod n (f.toLinearMap m)) * AcrisMod.mk n (Acris.tFontaine (p := p) ^ r) =
      c • (asAcrisMod n (f.toLinearMap m) * AcrisMod.mk n (Acris.tFontaine (p := p) ^ r))
    rw [Algebra.smul_def, Algebra.smul_def, mul_assoc]

lemma TcrisHom.twistMapAcrisMod_galAct (n : ℕ) (M : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p)
    (r : ℕ) (hr : r < p - 1) (hbound : M.fil (p - 1 - r) = ⊥)
    (g : Gp p) (f : TcrisHom M (AcrisModPeriodTarget (p := p) n)) :
    TcrisHom.galAction (M.twist r 1 hbound) (AcrisModPeriodTarget (p := p) n) g
        (TcrisHom.twistMapAcrisMod n M r hr hbound f) =
      ((cyclotomicGp g : ℤ_[p]) ^ r) •
        TcrisHom.twistMapAcrisMod n M r hr hbound
          (TcrisHom.galAction M (AcrisModPeriodTarget (p := p) n) g f) := by
  ext m
  change AcrisMod.galAct n g (asAcrisMod n (f.toLinearMap m) *
      AcrisMod.mk n (Acris.tFontaine (p := p) ^ r)) =
    ((cyclotomicGp g : ℤ_[p]) ^ r) •
      (AcrisMod.galAct n g (asAcrisMod n (f.toLinearMap m)) *
        AcrisMod.mk n (Acris.tFontaine (p := p) ^ r))
  have hmk_smul : AcrisMod.mk (p := p) n (((cyclotomicGp g : ℤ_[p]) ^ r) • Acris.tFontaine (p := p) ^ r) =
      ((cyclotomicGp g : ℤ_[p]) ^ r) • AcrisMod.mk (p := p) n (Acris.tFontaine (p := p) ^ r) :=
    (AcrisMod.mk (p := p) n).toLinearMap.map_smul ((cyclotomicGp g : ℤ_[p]) ^ r) (Acris.tFontaine (p := p) ^ r)
  rw [map_mul, AcrisMod.galAct_mk, Acris.galAct_tFontaine_pow, hmk_smul,
    Algebra.smul_def, Algebra.smul_def, mul_left_comm]

lemma TcrisHom.twistMapAcrisMod_natural (n : ℕ) {A B : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p}
    (u : FLModule.Hom A B) (r : ℕ) (hr : r < p - 1)
    (hA : A.fil (p - 1 - r) = ⊥) (hB : B.fil (p - 1 - r) = ⊥)
    (f : TcrisHom B (AcrisModPeriodTarget (p := p) n)) :
    TcrisHom.map (AcrisModPeriodTarget (p := p) n) (u.twist r 1 hA hB)
        (TcrisHom.twistMapAcrisMod n B r hr hB f) =
      TcrisHom.twistMapAcrisMod n A r hr hA (TcrisHom.map (AcrisModPeriodTarget (p := p) n) u f) := by
  ext a
  rfl

/-- **Torsion Twisting Realization Theorem (`A_cris / p^n`)**:
For every `FLModule ℤ_[p] id p` `M` admitting a rank-1 dévissage with `M.fil (p - 1 - r) = ⊥`
and `r < p - 1`, `TcrisHom.twistMapAcrisMod n` is a `Gp p`-equivariant isomorphism
`T_cris^*(M, A_cris / p^n) ⊗ χ^r ≃ₗ[ℤ_[p]] T_cris^*(M.twist r 1 hbound, A_cris / p^n)`. -/
theorem TcrisHom.twistMapAcrisMod_bijective_of_devissage (n : ℕ)
    {M : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p} (hM : FLModule.HasRankOneDevissage M)
    (r : ℕ) (hr : r < p - 1) (hbound : M.fil (p - 1 - r) = ⊥) :
    Function.Bijective (TcrisHom.twistMapAcrisMod n M r hr hbound) := by
  induction hM with
  | zero B hsub =>
    constructor
    · intro f₁ f₂ _
      ext b
      have hb0 : b = 0 := Subsingleton.elim b 0
      rw [hb0, map_zero, map_zero]
    · intro g
      refine ⟨0, ?_⟩
      ext b
      have hb0 : b = 0 := hsub.elim b 0
      rw [hb0, map_zero, map_zero]
  | rankOne s hs B isoF isoG hfg hgf =>
    have hsr : s + r < p - 1 := by
      by_contra hge
      have hle : p - 1 - r ≤ s := by omega
      have htop : (FLModule.rankOne ℤ_[p] (RingHom.id ℤ_[p]) p s hs).fil (p - 1 - r) = ⊤ := by
        simp [FLModule.rankOne, hle]
      have h1 : isoG.toLinearMap 1 ∈ B.fil (p - 1 - r) :=
        isoG.map_fil (p - 1 - r) ⟨1, htop.symm ▸ trivial, rfl⟩
      rw [hbound, Submodule.mem_bot] at h1
      have h10 : (1 : ℤ_[p]) = 0 := by
        have := congrArg isoF.toLinearMap h1
        rw [hfg 1, map_zero] at this
        exact this
      exact one_ne_zero h10
    have hRbound : (FLModule.rankOne ℤ_[p] (RingHom.id ℤ_[p]) p s hs).fil (p - 1 - r) = ⊥ := by
      have hnot : ¬ (p - 1 - r ≤ s) := by omega
      simp [FLModule.rankOne, hnot]
    have hbij_rankOne : Function.Bijective
        (TcrisHom.twistMapAcrisMod n (FLModule.rankOne ℤ_[p] (RingHom.id ℤ_[p]) p s hs) r hr hRbound) := by
      let e1 := TcrisHom.equivCyclotomicAcrisMod (p := p) n s hs
      let e2 := TcrisHom.equivCyclotomicAcrisMod (p := p) n (s + r) hsr
      let isoR := FLModule.rankOne_twist_iso (R := ℤ_[p]) (σ := RingHom.id ℤ_[p]) (p := p) s r hsr
      let isoR_symm := FLModule.rankOne_twist_iso_symm (R := ℤ_[p]) (σ := RingHom.id ℤ_[p]) (p := p) s r hsr
      have hcomp_eq : ∀ q : QuotSpan ((p : ℤ_[p]) ^ n),
          TcrisHom.map (AcrisModPeriodTarget (p := p) n) isoR_symm
            (TcrisHom.twistMapAcrisMod n (FLModule.rankOne ℤ_[p] (RingHom.id ℤ_[p]) p s hs) r hr hRbound
              (e1.symm q)) = e2.symm q := by
        intro q
        obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        ext a
        change asAcrisMod n ((e1.symm (Submodule.Quotient.mk b)).toLinearMap a) *
            AcrisMod.mk n (Acris.tFontaine (p := p) ^ r) =
          asAcrisMod n ((e2.symm (Submodule.Quotient.mk b)).toLinearMap a)
        rw [show asAcrisMod n ((e1.symm (Submodule.Quotient.mk b)).toLinearMap a) =
              a • (b • AcrisMod.mk n (Acris.tFontaine (p := p) ^ s)) from
              TcrisHom.equivCyclotomicAcrisMod_symm_mk_apply n s hs b a,
            show asAcrisMod n ((e2.symm (Submodule.Quotient.mk b)).toLinearMap a) =
              a • (b • AcrisMod.mk n (Acris.tFontaine (p := p) ^ (s + r))) from
              TcrisHom.equivCyclotomicAcrisMod_symm_mk_apply n (s + r) hsr b a,
            smul_mul_assoc, smul_mul_assoc,
            ← AcrisMod.mk_mul n, pow_add]
      have hmap_bij : Function.Bijective (TcrisHom.map (AcrisModPeriodTarget (p := p) n) isoR_symm) :=
        Function.bijective_iff_has_inverse.mpr
          ⟨TcrisHom.map (AcrisModPeriodTarget (p := p) n) isoR,
           fun f => TcrisHom.ext fun _ => rfl,
           fun f => TcrisHom.ext fun _ => rfl⟩
      have hcomp_bij : Function.Bijective
          ((TcrisHom.map (AcrisModPeriodTarget (p := p) n) isoR_symm) ∘
            (TcrisHom.twistMapAcrisMod n (FLModule.rankOne ℤ_[p] (RingHom.id ℤ_[p]) p s hs) r hr hRbound)) := by
        have hfun : ((TcrisHom.map (AcrisModPeriodTarget (p := p) n) isoR_symm) ∘
            (TcrisHom.twistMapAcrisMod n (FLModule.rankOne ℤ_[p] (RingHom.id ℤ_[p]) p s hs) r hr hRbound)) =
            e2.symm ∘ e1 := by
          funext f
          have h := hcomp_eq (e1 f)
          simpa [Function.comp] using h
        rw [hfun]
        exact e2.symm.bijective.comp e1.bijective
      exact (Function.Bijective.of_comp_iff' hmap_bij _).mp hcomp_bij
    have hmapF_bij : Function.Bijective (TcrisHom.map (AcrisModPeriodTarget (p := p) n) isoF) :=
      Function.bijective_iff_has_inverse.mpr
        ⟨TcrisHom.map (AcrisModPeriodTarget (p := p) n) isoG,
         fun f => TcrisHom.ext fun x => congrArg f.toLinearMap (hfg x),
         fun f => TcrisHom.ext fun y => congrArg f.toLinearMap (hgf y)⟩
    have hmapFt_bij : Function.Bijective
        (TcrisHom.map (AcrisModPeriodTarget (p := p) n) (isoF.twist r 1 hbound hRbound)) :=
      Function.bijective_iff_has_inverse.mpr
        ⟨TcrisHom.map (AcrisModPeriodTarget (p := p) n) (isoG.twist r 1 hRbound hbound),
         fun f => TcrisHom.ext fun x => congrArg f.toLinearMap (hfg x),
         fun f => TcrisHom.ext fun y => congrArg f.toLinearMap (hgf y)⟩
    have hnat : (TcrisHom.twistMapAcrisMod n B r hr hbound) ∘
        (TcrisHom.map (AcrisModPeriodTarget (p := p) n) isoF) =
        (TcrisHom.map (AcrisModPeriodTarget (p := p) n) (isoF.twist r 1 hbound hRbound)) ∘
        (TcrisHom.twistMapAcrisMod n (FLModule.rankOne ℤ_[p] (RingHom.id ℤ_[p]) p s hs) r hr hRbound) := by
      funext f
      exact (TcrisHom.twistMapAcrisMod_natural n isoF r hr hbound hRbound f).symm
    have hcomp_bij : Function.Bijective
        ((TcrisHom.twistMapAcrisMod n B r hr hbound) ∘
          (TcrisHom.map (AcrisModPeriodTarget (p := p) n) isoF)) := by
      rw [hnat]
      exact hmapFt_bij.comp hbij_rankOne
    exact (Function.Bijective.of_comp_iff _ hmapF_bij).mp hcomp_bij
  | ext SB h₁ h₂ ih₁ ih₂ =>
    let hST := SB.twist r 1 hbound
    have hEX₁ := TcrisHom.shortExact_of_devissage (AcrisModPeriodTarget (p := p) n)
      (AcrisModPeriodTarget.fundExactSurj (p := p) n) SB h₂
    have hEX₂ := TcrisHom.shortExact_of_devissage (AcrisModPeriodTarget (p := p) n)
      (AcrisModPeriodTarget.fundExactSurj (p := p) n) hST (h₂.twist _)
    exact short_five_lemma_bijective
      (TcrisHom.map (AcrisModPeriodTarget (p := p) n) SB.π)
      (TcrisHom.map (AcrisModPeriodTarget (p := p) n) SB.ι)
      (TcrisHom.map (AcrisModPeriodTarget (p := p) n) hST.π)
      (TcrisHom.map (AcrisModPeriodTarget (p := p) n) hST.ι)
      (TcrisHom.twistMapAcrisMod n _ r hr _).toAddMonoidHom
      (TcrisHom.twistMapAcrisMod n _ r hr hbound).toAddMonoidHom
      (TcrisHom.twistMapAcrisMod n _ r hr _).toAddMonoidHom
      hEX₁.1 hEX₁.2.2 hEX₁.2.1
      hEX₂.1 hEX₂.2.2 hEX₂.2.1
      (fun f => (TcrisHom.twistMapAcrisMod_natural n SB.π r hr hbound _ f).symm)
      (fun f => TcrisHom.twistMapAcrisMod_natural n SB.ι r hr _ hbound f)
      (ih₂ _) (ih₁ _)

/-- **Torsion Twisting Realization `LinearEquiv`**:
`T_cris^*(M, A_cris / p^n) ≃ₗ[ℤ_[p]] T_cris^*(M.twist r 1 hbound, A_cris / p^n)`. -/
noncomputable def TcrisHom.twistEquivAcrisMod_of_devissage (n : ℕ)
    {M : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p} (hM : FLModule.HasRankOneDevissage M)
    (r : ℕ) (hr : r < p - 1) (hbound : M.fil (p - 1 - r) = ⊥) :
    TcrisHom M (AcrisModPeriodTarget (p := p) n) ≃ₗ[ℤ_[p]]
      TcrisHom (M.twist r 1 hbound) (AcrisModPeriodTarget (p := p) n) :=
  LinearEquiv.ofBijective (TcrisHom.twistMapAcrisMod n M r hr hbound)
    (TcrisHom.twistMapAcrisMod_bijective_of_devissage n hM r hr hbound)

end TwistRealization

end New.Congruences.FontaineLaffaille

/-! ============================================================================================
## Section 2: Closure of Essential Image under Crystalline Extensions (`0 → T_1 → T_2 → T_3 → 0`)
============================================================================================ -/

namespace New.Congruences.FontaineLaffaille

open New New.Period New.Lift New.Variety Submodule TensorProduct

section ExtensionRealization

variable {R : Type*} [CommRing R] {G : Type*} [Group G]

/-- A 1-cocycle `c : G → (T₃ →ₗ[R] T₁)` defining a Galois extension `0 → T₁ → T₁ × T₃ → T₃ → 0`. -/
structure GalExtensionCocycle {T₁ T₃ : Type*} [AddCommGroup T₁] [Module R T₁]
    [AddCommGroup T₃] [Module R T₃]
    (ρ₁ : Representation R G T₁) (ρ₃ : Representation R G T₃) where
  toFun : G → (T₃ →ₗ[R] T₁)
  cocycle : ∀ (g₁ g₂ : G) (t₃ : T₃),
    toFun (g₁ * g₂) t₃ = ρ₁ g₁ (toFun g₂ t₃) + toFun g₁ (ρ₃ g₂ t₃)

lemma GalExtensionCocycle.map_one {T₁ T₃ : Type*} [AddCommGroup T₁] [Module R T₁]
    [AddCommGroup T₃] [Module R T₃]
    {ρ₁ : Representation R G T₁} {ρ₃ : Representation R G T₃}
    (c : GalExtensionCocycle ρ₁ ρ₃) (t₃ : T₃) : c.toFun 1 t₃ = 0 := by
  have h := c.cocycle 1 1 t₃
  rw [mul_one, ρ₁.map_one, ρ₃.map_one, Module.End.one_apply, Module.End.one_apply] at h
  have h' : c.toFun 1 t₃ + c.toFun 1 t₃ = c.toFun 1 t₃ + 0 := by
    rw [add_zero]; exact h.symm
  exact add_left_cancel h'

/-- The Galois extension representation `0 → T₁ → T₁ × T₃ → T₃ → 0` associated to a 1-cocycle `c`,
acting by `g • (t₁, t₃) = (ρ₁ g t₁ + c g t₃, ρ₃ g t₃)`. -/
def cocycleRep {T₁ T₃ : Type*} [AddCommGroup T₁] [Module R T₁]
    [AddCommGroup T₃] [Module R T₃]
    (ρ₁ : Representation R G T₁) (ρ₃ : Representation R G T₃)
    (c : GalExtensionCocycle ρ₁ ρ₃) : Representation R G (T₁ × T₃) where
  toFun g :=
    { toFun := fun x => (ρ₁ g x.1 + c.toFun g x.2, ρ₃ g x.2)
      map_add' := fun x y => by
        apply Prod.ext
        · change ρ₁ g (x.1 + y.1) + c.toFun g (x.2 + y.2) =
            (ρ₁ g x.1 + c.toFun g x.2) + (ρ₁ g y.1 + c.toFun g y.2)
          rw [map_add, map_add]; abel
        · exact map_add (ρ₃ g) x.2 y.2
      map_smul' := fun r x => by
        apply Prod.ext
        · change ρ₁ g (r • x.1) + c.toFun g (r • x.2) = r • (ρ₁ g x.1 + c.toFun g x.2)
          rw [map_smul, map_smul, smul_add]
        · exact map_smul (ρ₃ g) r x.2 }
  map_one' := LinearMap.ext fun x => Prod.ext
    (by simp [c.map_one x.2])
    (by simp)
  map_mul' g₁ g₂ := LinearMap.ext fun x => Prod.ext
    (by
      change ρ₁ (g₁ * g₂) x.1 + c.toFun (g₁ * g₂) x.2 =
        ρ₁ g₁ (ρ₁ g₂ x.1 + c.toFun g₂ x.2) + c.toFun g₁ (ρ₃ g₂ x.2)
      rw [map_mul, Module.End.mul_apply, map_add, c.cocycle g₁ g₂ x.2]
      abel)
    (by
      change ρ₃ (g₁ * g₂) x.2 = ρ₃ g₁ (ρ₃ g₂ x.2)
      rw [map_mul, Module.End.mul_apply])

variable {σ : R →+* R} {p : ℕ}

/-- The canonical strict short exact sequence `0 → A → twoStepFL e → B → 0`. -/
def twoStepFL.strictShortExact {A B : FLModule R σ p} (e : SplitExtensionData A B) :
    FLModule.StrictShortExact A (twoStepFL e) B where
  ι :=
    { toLinearMap := LinearMap.inl R A.Carrier B.Carrier
      map_fil := fun i => by
        rintro _ ⟨a, ha, rfl⟩
        exact ⟨ha, Submodule.zero_mem _⟩
      comm_divFrob := fun i a => by
        apply Prod.ext
        · change A.divFrob i a = A.divFrob i a + e.offDiag i 0
          rw [map_zero, add_zero]
        · change (0 : B.Carrier) = B.divFrob i 0
          exact (map_zero _).symm }
  π :=
    { toLinearMap := LinearMap.snd R A.Carrier B.Carrier
      map_fil := fun i => by
        rintro _ ⟨x, hx, rfl⟩
        exact hx.2
      comm_divFrob := fun _ _ => rfl }
  inj := fun _ _ h => congrArg Prod.fst h
  surj := fun b => ⟨(0, b), rfl⟩
  exact := by
    ext ⟨a, b⟩
    change (∃ a' : A.Carrier, (a', (0 : B.Carrier)) = (a, b)) ↔ b = 0
    constructor
    · rintro ⟨a', ha'⟩; exact (congrArg Prod.snd ha').symm
    · intro hb; exact ⟨a, Prod.ext rfl hb.symm⟩
  strict_ι := fun i => by
    ext ⟨a, b⟩
    change (∃ a' ∈ A.fil i, (a', (0 : B.Carrier)) = (a, b)) ↔
      (a ∈ A.fil i ∧ b ∈ B.fil i) ∧ ∃ a' : A.Carrier, (a', (0 : B.Carrier)) = (a, b)
    constructor
    · rintro ⟨a', ha', h⟩
      have ha : a' = a := congrArg Prod.fst h
      have hb : (0 : B.Carrier) = b := congrArg Prod.snd h
      subst ha; subst hb
      exact ⟨⟨ha', Submodule.zero_mem _⟩, ⟨a', rfl⟩⟩
    · rintro ⟨⟨ha, _⟩, ⟨a', h⟩⟩
      have ha' : a' = a := congrArg Prod.fst h
      have hb : (0 : B.Carrier) = b := congrArg Prod.snd h
      subst ha'; subst hb
      exact ⟨a', ha, rfl⟩
  strict_π := fun i => by
    ext b
    change (∃ x ∈ (A.fil i).prod (B.fil i), x.2 = b) ↔ b ∈ B.fil i
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx.2
    · intro hb; exact ⟨(0, b), ⟨Submodule.zero_mem _, hb⟩, rfl⟩

/-- `twoStepFL e` is saturated whenever `A` and `B` are saturated. -/
lemma twoStepFL_isSaturated {A B : FLModule R σ p} (e : SplitExtensionData A B)
    (hA : A.toFilteredModule.IsSaturated) (hB : B.toFilteredModule.IsSaturated) :
    (twoStepFL e).toFilteredModule.IsSaturated :=
  fun i a x ha hax => ⟨hA i a x.1 ha hax.1, hB i a x.2 ha hax.2⟩

/-- `twoStepFL e` inherits `FLModule.HasRankOneDevissage` from `A` and `B`. -/
lemma twoStepFL_hasRankOneDevissage.{u, v} {R : Type u} [CommRing R] {σ : R →+* R} {p : ℕ}
    {A B : FLModule.{u, v} R σ p} (e : SplitExtensionData A B)
    (hA : FLModule.HasRankOneDevissage A) (hB : FLModule.HasRankOneDevissage B) :
    FLModule.HasRankOneDevissage (twoStepFL e) :=
  FLModule.HasRankOneDevissage.ext (twoStepFL.strictShortExact e) hA hB

/-- **General Extension Realization Lifting Theorem**:
Given a Galois extension `0 → T₁ → T₁ ×_c T₃ → T₃ → 0`, FL realizations `ι₁ : T₁ ≃ T_cris^*(M₁)`
and `ι₃ : T₃ ≃ T_cris^*(M₃)` (with `M₁` admitting a rank-1 dévissage and `P.FundExactSurj`),
and a period coboundary witness `y : T₃ →ₗ[R] (M₁ →ₗ[R] P)` whose `(φ_i - Φ^i)`-image factors
through `e : SplitExtensionData M₃ M₁`, the map
`(t₁, t₃) ↦ ((m₃, m₁) ↦ (ι₃ t₃) m₃ + (ι₁ t₁) m₁ + y t₃ m₁)`
is a `G`-equivariant `R`-linear isomorphism `T₁ ×_c T₃ ≃ₗ[R] TcrisHom (twoStepFL e) P`. -/
def TcrisHom.extensionEquiv_of_periodLift.{u, v, w, x₁, x₃}
    {R : Type u} [CommRing R] {G : Type w} [Group G] {p : ℕ}
    {T₁ : Type x₁} {T₃ : Type x₃} [AddCommGroup T₁] [Module R T₁] [AddCommGroup T₃] [Module R T₃]
    {M₁ M₃ : FLModule.{u, v} R (RingHom.id R) p}
    (hM₁ : FLModule.HasRankOneDevissage M₁)
    (P : FLPeriodTarget R (RingHom.id R) p G) (hP : P.FundExactSurj)
    (ι₁ : T₁ ≃ₗ[R] TcrisHom M₁ P)
    (ι₃ : T₃ ≃ₗ[R] TcrisHom M₃ P)
    (e : SplitExtensionData M₃ M₁)
    (y : T₃ →ₗ[R] (M₁.Carrier →ₗ[R] P.Carrier))
    (hy_fil : ∀ (t₃ : T₃) (i : ℕ), i ≤ p - 1 → ∀ m₁ ∈ M₁.fil i, y t₃ m₁ ∈ P.fil i)
    (hy_divFrob : ∀ (t₃ : T₃) (i : ℕ) (hi : i ≤ p - 1) (m₁ : M₁.fil i),
      P.divFrob i hi ⟨y t₃ m₁.1, hy_fil t₃ i hi m₁.1 m₁.2⟩ =
        y t₃ (M₁.divFrob i m₁) + (ι₃ t₃).toLinearMap (e.offDiag i m₁)) :
    (T₁ × T₃) ≃ₗ[R] TcrisHom (twoStepFL e) P := by
  let Φ : (T₁ × T₃) →ₗ[R] TcrisHom (twoStepFL e) P :=
    { toFun := fun x =>
        { toLinearMap :=
            { toFun := fun m =>
                (ι₃ x.2).toLinearMap m.1 + (ι₁ x.1).toLinearMap m.2 + y x.2 m.2
              map_add' := fun m n => by
                change (ι₃ x.2).toLinearMap (m.1 + n.1) + (ι₁ x.1).toLinearMap (m.2 + n.2) +
                    y x.2 (m.2 + n.2) = _
                rw [map_add, map_add, map_add]; abel
              map_smul' := fun r m => by
                change (ι₃ x.2).toLinearMap (r • m.1) + (ι₁ x.1).toLinearMap (r • m.2) +
                    y x.2 (r • m.2) = r • _
                rw [map_smul, map_smul, map_smul, smul_add, smul_add] }
          map_fil := fun i hi => by
            rintro _ ⟨m, hm, rfl⟩
            exact Submodule.add_mem _
              (Submodule.add_mem _
                ((ι₃ x.2).map_fil i hi ⟨m.1, hm.1, rfl⟩)
                ((ι₁ x.1).map_fil i hi ⟨m.2, hm.2, rfl⟩))
              (hy_fil x.2 i hi m.2 hm.2)
          comm_divFrob := fun i hi m => by
            have h1 : (ι₃ x.2).toLinearMap m.1.1 ∈ P.fil i :=
              (ι₃ x.2).map_fil i hi ⟨m.1.1, m.2.1, rfl⟩
            have h2 : (ι₁ x.1).toLinearMap m.1.2 ∈ P.fil i :=
              (ι₁ x.1).map_fil i hi ⟨m.1.2, m.2.2, rfl⟩
            have h3 : y x.2 m.1.2 ∈ P.fil i := hy_fil x.2 i hi m.1.2 m.2.2
            have hsub : (⟨(ι₃ x.2).toLinearMap m.1.1 + (ι₁ x.1).toLinearMap m.1.2 + y x.2 m.1.2,
                Submodule.add_mem _ (Submodule.add_mem _ h1 h2) h3⟩ : P.fil i) =
                ⟨(ι₃ x.2).toLinearMap m.1.1, h1⟩ + ⟨(ι₁ x.1).toLinearMap m.1.2, h2⟩ +
                  ⟨y x.2 m.1.2, h3⟩ := Subtype.ext rfl
            change (ι₃ x.2).toLinearMap (M₃.divFrob i ⟨m.1.1, m.2.1⟩ + e.offDiag i ⟨m.1.2, m.2.2⟩) +
                (ι₁ x.1).toLinearMap (M₁.divFrob i ⟨m.1.2, m.2.2⟩) +
                y x.2 (M₁.divFrob i ⟨m.1.2, m.2.2⟩) =
              P.divFrob i hi ⟨(ι₃ x.2).toLinearMap m.1.1 + (ι₁ x.1).toLinearMap m.1.2 +
                y x.2 m.1.2, _⟩
            rw [hsub, map_add, map_add, map_add,
              (ι₃ x.2).comm_divFrob i hi ⟨m.1.1, m.2.1⟩,
              (ι₁ x.1).comm_divFrob i hi ⟨m.1.2, m.2.2⟩,
              hy_divFrob x.2 i hi ⟨m.1.2, m.2.2⟩]
            abel }
      map_add' := fun x₁ x₂ => TcrisHom.ext fun m => by
        change (ι₃ (x₁.2 + x₂.2)).toLinearMap m.1 + (ι₁ (x₁.1 + x₂.1)).toLinearMap m.2 +
            y (x₁.2 + x₂.2) m.2 =
          ((ι₃ x₁.2).toLinearMap m.1 + (ι₁ x₁.1).toLinearMap m.2 + y x₁.2 m.2) +
            ((ι₃ x₂.2).toLinearMap m.1 + (ι₁ x₂.1).toLinearMap m.2 + y x₂.2 m.2)
        rw [LinearEquiv.map_add ι₃, LinearEquiv.map_add ι₁, LinearMap.map_add y]
        change ((ι₃ x₁.2).toLinearMap m.1 + (ι₃ x₂.2).toLinearMap m.1) +
            ((ι₁ x₁.1).toLinearMap m.2 + (ι₁ x₂.1).toLinearMap m.2) +
            (y x₁.2 m.2 + y x₂.2 m.2) = _
        abel
      map_smul' := fun r x => TcrisHom.ext fun m => by
        change (ι₃ (r • x.2)).toLinearMap m.1 + (ι₁ (r • x.1)).toLinearMap m.2 +
            y (r • x.2) m.2 =
          r • ((ι₃ x.2).toLinearMap m.1 + (ι₁ x.1).toLinearMap m.2 + y x.2 m.2)
        rw [LinearEquiv.map_smul ι₃, LinearEquiv.map_smul ι₁, LinearMap.map_smul y]
        change r • (ι₃ x.2).toLinearMap m.1 + r • (ι₁ x.1).toLinearMap m.2 +
            r • y x.2 m.2 = _
        rw [smul_add, smul_add] }
  let S := twoStepFL.strictShortExact e
  have hEX := TcrisHom.shortExact_of_devissage P hP S hM₁
  have hbij : Function.Bijective Φ :=
    short_five_lemma_bijective
      (LinearMap.inl R T₁ T₃).toAddMonoidHom
      (LinearMap.snd R T₁ T₃).toAddMonoidHom
      (TcrisHom.map P S.π)
      (TcrisHom.map P S.ι)
      ι₁.toLinearMap.toAddMonoidHom
      Φ.toAddMonoidHom
      ι₃.toLinearMap.toAddMonoidHom
      (fun _ _ h => congrArg Prod.fst h)
      (fun t₃ => ⟨(0, t₃), rfl⟩)
      (by
        ext ⟨t₁, t₃⟩
        change (∃ a : T₁, (a, (0 : T₃)) = (t₁, t₃)) ↔ t₃ = 0
        constructor
        · rintro ⟨a, ha⟩; exact (congrArg Prod.snd ha).symm
        · intro ht₃; exact ⟨t₁, Prod.ext rfl ht₃.symm⟩)
      hEX.1 hEX.2.2 hEX.2.1
      (fun t₁ => TcrisHom.ext fun m => by
        change (ι₃ 0).toLinearMap m.1 + (ι₁ t₁).toLinearMap m.2 + y 0 m.2 = (ι₁ t₁).toLinearMap m.2
        rw [map_zero, map_zero]
        change (0 : P.Carrier) + (ι₁ t₁).toLinearMap m.2 + 0 = (ι₁ t₁).toLinearMap m.2
        rw [zero_add, add_zero])
      (fun x => TcrisHom.ext fun m₃ => by
        change (ι₃ x.2).toLinearMap m₃ + (ι₁ x.1).toLinearMap 0 + y x.2 0 = (ι₃ x.2).toLinearMap m₃
        rw [map_zero, map_zero, add_zero, add_zero])
      ι₁.bijective ι₃.bijective
  exact LinearEquiv.ofBijective Φ hbij

/-- Galois equivariance of `TcrisHom.extensionEquiv_of_periodLift`:
intertwines `cocycleRep ρ₁ ρ₃ c` with `TcrisHom.rep (twoStepFL e) P`. -/
lemma TcrisHom.extensionEquiv_of_periodLift_galAct.{u, v, w, x₁, x₃}
    {R : Type u} [CommRing R] {G : Type w} [Group G] {p : ℕ}
    {T₁ : Type x₁} {T₃ : Type x₃} [AddCommGroup T₁] [Module R T₁] [AddCommGroup T₃] [Module R T₃]
    {ρ₁ : Representation R G T₁} {ρ₃ : Representation R G T₃}
    (c : GalExtensionCocycle ρ₁ ρ₃)
    {M₁ M₃ : FLModule.{u, v} R (RingHom.id R) p}
    (hM₁ : FLModule.HasRankOneDevissage M₁)
    (P : FLPeriodTarget R (RingHom.id R) p G) (hP : P.FundExactSurj)
    (ι₁ : T₁ ≃ₗ[R] TcrisHom M₁ P) (hι₁_gal : ∀ g t₁, ι₁ (ρ₁ g t₁) = TcrisHom.galAction M₁ P g (ι₁ t₁))
    (ι₃ : T₃ ≃ₗ[R] TcrisHom M₃ P) (hι₃_gal : ∀ g t₃, ι₃ (ρ₃ g t₃) = TcrisHom.galAction M₃ P g (ι₃ t₃))
    (e : SplitExtensionData M₃ M₁)
    (y : T₃ →ₗ[R] (M₁.Carrier →ₗ[R] P.Carrier))
    (hy_fil : ∀ (t₃ : T₃) (i : ℕ), i ≤ p - 1 → ∀ m₁ ∈ M₁.fil i, y t₃ m₁ ∈ P.fil i)
    (hy_divFrob : ∀ (t₃ : T₃) (i : ℕ) (hi : i ≤ p - 1) (m₁ : M₁.fil i),
      P.divFrob i hi ⟨y t₃ m₁.1, hy_fil t₃ i hi m₁.1 m₁.2⟩ =
        y t₃ (M₁.divFrob i m₁) + (ι₃ t₃).toLinearMap (e.offDiag i m₁))
    (hy_gal : ∀ (g : G) (t₃ : T₃) (m₁ : M₁.Carrier),
      P.galAct g (y t₃ m₁) = y (ρ₃ g t₃) m₁ + (ι₁ (c.toFun g t₃)).toLinearMap m₁)
    (g : G) (x : T₁ × T₃) :
    TcrisHom.extensionEquiv_of_periodLift hM₁ P hP ι₁ ι₃ e y hy_fil hy_divFrob
        (cocycleRep ρ₁ ρ₃ c g x) =
      TcrisHom.rep (twoStepFL e) P g
        (TcrisHom.extensionEquiv_of_periodLift hM₁ P hP ι₁ ι₃ e y hy_fil hy_divFrob x) := by
  ext m
  change (ι₃ (ρ₃ g x.2)).toLinearMap m.1 + (ι₁ (ρ₁ g x.1 + c.toFun g x.2)).toLinearMap m.2 +
      y (ρ₃ g x.2) m.2 =
    P.galAct g ((ι₃ x.2).toLinearMap m.1 + (ι₁ x.1).toLinearMap m.2 + y x.2 m.2)
  rw [map_add, map_add, map_add, hι₃_gal g x.2, hι₁_gal g x.1, hy_gal g x.2 m.2]
  change P.galAct g ((ι₃ x.2).toLinearMap m.1) +
      (P.galAct g ((ι₁ x.1).toLinearMap m.2) + (ι₁ (c.toFun g x.2)).toLinearMap m.2) +
      y (ρ₃ g x.2) m.2 =
    P.galAct g ((ι₃ x.2).toLinearMap m.1) + P.galAct g ((ι₁ x.1).toLinearMap m.2) +
      (y (ρ₃ g x.2) m.2 + (ι₁ (c.toFun g x.2)).toLinearMap m.2)
  abel

end ExtensionRealization

/-! ### Rank-1 Extensions and `New.Period.crysCocycles` Bridge -/

section RankOneCrystallineExtensions

variable {p : ℕ} [hp : ThePrime p]

/-- Canonical `OverGp (Gp p) p` instance via the identity homomorphism on `Gp p`. -/
local instance instOverGpSelf : OverGp (Gp p) p where
  toGp := MonoidHom.id (Gp p)
  isOpen_range := ⟨by simp⟩

/-- Off-diagonal `SplitExtensionData` between `rankOne 0` and `rankOne r` determined by a single
scalar `α : R` (`offDiag j x = p ^ (r - j) • (α * x)` for `j ≤ r` and `0` for `j > r`). -/
def SplitExtensionData.rankOneScalar {R : Type*} [CommRing R] (r : ℕ) (hr : r < p - 1) (α : R) :
    SplitExtensionData
      (FLModule.rankOne R (RingHom.id R) p 0 (by omega))
      (FLModule.rankOne R (RingHom.id R) p r hr) where
  offDiag j :=
    if hj : j ≤ r then
      { toFun := fun x => p ^ (r - j) • (α * x.1)
        map_add' := fun x y => by
          change p ^ (r - j) • (α * (x.1 + y.1)) = p ^ (r - j) • (α * x.1) + p ^ (r - j) • (α * y.1)
          rw [mul_add, smul_add]
        map_smul' := fun c x => by
          change p ^ (r - j) • (α * (c * x.1)) = c * (p ^ (r - j) • (α * x.1))
          rw [nsmul_eq_mul, nsmul_eq_mul]
          ring }
    else 0
  offDiag_succ j x := by
    by_cases hj1 : j + 1 ≤ r
    · have hj : j ≤ r := by omega
      simp only [hj, hj1, dite_true, LinearMap.coe_mk, AddHom.coe_mk]
      have hexp : r - j = (r - (j + 1)) + 1 := by omega
      rw [hexp, pow_succ, mul_nsmul', smul_comm]
    · by_cases hj : j ≤ r
      · have hxbot : x.1 = 0 := by
          have hx := x.2
          simp only [FLModule.rankOne, hj1, ↓reduceIte, Submodule.mem_bot] at hx
          exact hx
        simp only [hj, hj1, dite_true, dite_false, LinearMap.coe_mk, AddHom.coe_mk,
          hxbot, mul_zero, smul_zero]
        change (0 : R) = p • (0 : R)
        exact (smul_zero p).symm
      · simp only [hj, hj1, dite_false]
        change (0 : R) = p • (0 : R)
        exact (smul_zero p).symm

/-- Canonical `ℤ_[p]`-algebra map `A_cris →ₐ[ℤ_[p]] B_max` (composing `Acris.toBPlus` with `BPlus → Bmax`). -/
def Acris.toBmax : Acris (p := p) →ₐ[ℤ_[p]] Bmax (p := p) :=
  (IsScalarTower.toAlgHom ℤ_[p] (BPlus (p := p)) (Bmax (p := p))).comp (Acris.toBPlus (p := p))

lemma Acris.toAmax_galAct (g : Gp p) (x : Acris (p := p)) :
    Acris.toAmax (Acris.galAct g x) = g • Acris.toAmax x := by
  let gAmax : Amax (p := p) →ₐ[ℤ_[p]] Amax (p := p) :=
    MulSemiringAction.toAlgHom ℤ_[p] (Amax (p := p)) g
  let h : Ainf (p := p) →ₐ[ℤ_[p]] (AmaxObj (p := p)).obj :=
    gAmax.comp (IsScalarTower.toAlgHom ℤ_[p] Ainf (Amax (p := p)))
  have hJ : ∀ z ∈ ({xi (p := p)} : Set (Ainf (p := p))), h z ∈ pdIdeal (AmaxObj (p := p)).obj := by
    rintro _ rfl
    have hxi : h (xi (p := p)) = g • ((p : Amax (p := p)) * Amax.xiDivP) := by
      change g • algebraMap Ainf Amax (xi (p := p)) = _
      rw [p_mul_X (p := p)]
    rw [hxi, smul_mul', show g • (p : Amax (p := p)) = (p : Amax (p := p)) by simp]
    exact Ideal.mul_mem_right _ _ (AmaxObj (p := p)).property.p_mem_pdIdeal
  have huniq :
      (⟨CommAlgCat.ofHom ((Acris.toAmax (p := p)).comp (Acris.galAct (p := p) g))⟩ :
        AcrisObj (p := p) ⟶ AmaxObj (p := p)) =
      ⟨CommAlgCat.ofHom (gAmax.comp (Acris.toAmax (p := p)))⟩ := by
    refine (Envelope.existsUnique_lift ℤ_[p] ({xi (p := p)} : Set (Ainf (p := p))) h hJ).unique ?_ ?_
    · exact AlgHom.ext fun a => by
        change Acris.toAmax (Acris.galAct g (Acris.ofAinf a)) = g • algebraMap Ainf Amax a
        rw [Acris.galAct, Acris.act_ofAinf, Acris.toAmax_ofAinf]
        exact smul_algebraMap_eq_algebraMap_smul g a |>.symm
    · exact AlgHom.ext fun a => by
        change g • Acris.toAmax (Acris.ofAinf a) = g • algebraMap Ainf Amax a
        rw [Acris.toAmax_ofAinf]
  exact AlgHom.congr_fun (congrArg (fun f => f.hom.hom) huniq) x

lemma Acris.toBmax_galAct (g : Gp p) (x : Acris (p := p)) :
    Acris.toBmax (Acris.galAct g x) = g • Acris.toBmax x := by
  change algebraMap (BPlus (p := p)) (Bmax (p := p))
      (algebraMap (Amax (p := p)) (BPlus (p := p)) (Acris.toAmax (Acris.galAct g x))) =
    g • algebraMap (BPlus (p := p)) (Bmax (p := p))
      (algebraMap (Amax (p := p)) (BPlus (p := p)) (Acris.toAmax x))
  rw [Acris.toAmax_galAct g x, smul_algebraMap_eq_algebraMap_smul,
    smul_algebraMap_eq_algebraMap_smul]

lemma Acris.isUnit_toBmax_tFontaine :
    IsUnit (Acris.toBmax (Acris.tFontaine (p := p))) := by
  have ht : IsUnit (Acris.toBmax (Acris.tPeriod (p := p))) := by
    have h1 : Acris.toBmax (Acris.tPeriod (p := p)) =
        Bcris.toBmax (algebraMap (Acris (p := p)) (Bcris (p := p)) (Acris.tPeriod (p := p))) :=
      (Bcris.toBmax_algebraMap (Acris.tPeriod (p := p))).symm
    rw [h1]
    exact (IsLocalization.Away.algebraMap_isUnit (Acris.tPeriod (p := p))).map (Bcris.toBmax (p := p))
  rw [← Acris.p_mul_tFontaine, map_mul] at ht
  exact isUnit_of_mul_isUnit_right ht

/-- **Crystalline Cocycle Extraction from a Period Witness in `Fil^r A_cris`**:
Any `c : Gp p → ℤ_[p]` admitting an `A_cris` coboundary witness `y ∈ Acris.pdFil r`
(`Acris.galAct g y - y = c g • Acris.tFontaine ^ r`) lies in
`New.Period.crysCocycles (cyclotomicRep r)`. -/
theorem mem_crysCocycles_of_acrisWitness {r : ℕ} {c : Gp p → ℤ_[p]}
    (y : Acris (p := p))
    (hy : ∀ g : Gp p, Acris.galAct g y - y = (c g) • Acris.tFontaine (p := p) ^ r) :
    c ∈ New.Period.crysCocycles (cyclotomicRep (p := p) r) := by
  let ut : (Bmax (p := p))ˣ := (Acris.isUnit_toBmax_tFontaine (p := p)).unit
  let w : Bmax (p := p) := Acris.toBmax y * (ut.inv : Bmax (p := p)) ^ r
  refine ⟨w ⊗ₜ[ℤ_[p]] (1 : ℤ_[p]), fun g => ?_⟩
  have hgt : g • (ut.val : Bmax (p := p)) = (cyclotomicGp g : ℤ_[p]) • (ut.val : Bmax (p := p)) := by
    change g • Acris.toBmax (Acris.tFontaine (p := p)) =
      (cyclotomicGp g : ℤ_[p]) • Acris.toBmax (Acris.tFontaine (p := p))
    rw [← Acris.toBmax_galAct g, Acris.galAct_tFontaine, map_smul]
  have hgt_inv : (cyclotomicGp g : ℤ_[p]) • (g • (ut.inv : Bmax (p := p))) = (ut.inv : Bmax (p := p)) := by
    have hmul : (g • (ut.val : Bmax (p := p))) * (g • (ut.inv : Bmax (p := p))) = 1 := by
      rw [← smul_mul', Units.val_inv, smul_one]
    rw [hgt, smul_mul_assoc, ← mul_smul_comm] at hmul
    have h2 := congrArg ((ut.inv : Bmax (p := p)) * ·) hmul
    simp only [mul_one, mul_smul_comm, ← mul_assoc, Units.inv_val, one_mul] at h2
    exact h2
  have hgt_inv_pow : ((cyclotomicGp g : ℤ_[p]) ^ r) • (g • (ut.inv : Bmax (p := p)) ^ r) =
      (ut.inv : Bmax (p := p)) ^ r := by
    rw [smul_pow', ← smul_pow, hgt_inv]
  have hgy : g • Acris.toBmax y - Acris.toBmax y =
      (c g) • (ut.val : Bmax (p := p)) ^ r := by
    have h := congrArg (Acris.toBmax (p := p)) (hy g)
    rw [map_sub, Acris.toBmax_galAct, map_smul, map_pow] at h
    exact h
  have hw_act : ((cyclotomicGp g : ℤ_[p]) ^ r) • (g • w) - w =
      algebraMap ℤ_[p] (Bmax (p := p)) (c g) := by
    have h1 : ((cyclotomicGp g : ℤ_[p]) ^ r) • (g • w) =
        (g • Acris.toBmax y) * (ut.inv : Bmax (p := p)) ^ r := by
      change ((cyclotomicGp g : ℤ_[p]) ^ r) •
          (g • (Acris.toBmax y * (ut.inv : Bmax (p := p)) ^ r)) = _
      rw [smul_mul', Algebra.smul_def, mul_left_comm, ← Algebra.smul_def, hgt_inv_pow]
    rw [h1]
    change (g • Acris.toBmax y) * (ut.inv : Bmax (p := p)) ^ r -
        Acris.toBmax y * (ut.inv : Bmax (p := p)) ^ r = _
    rw [← sub_mul, hgy, smul_mul_assoc, ← mul_pow, Units.val_inv, one_pow, Algebra.smul_def, mul_one]
  change (1 : Bmax (p := p)) ⊗ₜ[ℤ_[p]] c g =
    (g • w) ⊗ₜ[ℤ_[p]] (((cyclotomicGp g : ℤ_[p]) ^ r) • (1 : ℤ_[p])) - w ⊗ₜ[ℤ_[p]] (1 : ℤ_[p])
  rw [← TensorProduct.smul_tmul, ← sub_tmul, hw_act,
    show algebraMap ℤ_[p] (Bmax (p := p)) (c g) = (c g) • (1 : Bmax (p := p)) by
      rw [Algebra.algebraMap_eq_smul_one],
    TensorProduct.smul_tmul, smul_eq_mul, mul_one]

set_option maxHeartbeats 400000 in
/-- **Crystalline Extension Realization from an `A_cris` Coboundary Witness** (Integral + Mod-`p^n`):
Given `r < p - 1`, a cocycle `c : GalExtensionCocycle (cyclotomicRep r) (cyclotomicRep 0)`,
and a period witness `y ∈ Acris.pdFil r` with `g • y - y = c g 1 • t₀^r` and `φ_r(y) - y = α • 1`,
constructs the saturated two-step `FLModule` `M₂ = twoStepFL (rankOneScalar r hr α)` and proves:
1. `M₂` is saturated and admits a rank-1 dévissage;
2. `fun g => c.toFun g 1` lies in `New.Period.crysCocycles (cyclotomicRep r)`;
3. **Integral realization**: `cocycleRep (cyclotomicRep r) (cyclotomicRep 0) c ≃ₗ[ℤ_[p]] TcrisHom M₂ AcrisPeriodTarget`
   (`Gp p`-equivariantly);
4. **Mod-`p^n` realization**: for every `n : ℕ`,
   `cocycleRep (cyclotomicModRep n r) (cyclotomicModRep n 0) c_n ≃ₗ[ℤ_[p]] TcrisHom M₂ (AcrisModPeriodTarget n)`
   (`Gp p`-equivariantly). -/
theorem flExtension_of_crysCocycleWitness {r : ℕ} (hr : r < p - 1)
    (c : GalExtensionCocycle (cyclotomicRep (p := p) r) (cyclotomicRep (p := p) 0))
    (y : Acris.pdFil (p := p) r) (α : ℤ_[p])
    (hy_div : Acris.divFrob (p := p) r (Nat.le_of_lt hr) y =
      y.1 + algebraMap ℤ_[p] (Acris (p := p)) α)
    (hy_gal : ∀ g : Gp p, Acris.galAct g y.1 = y.1 + (c.toFun g 1) • Acris.tFontaine (p := p) ^ r) :
    let e := SplitExtensionData.rankOneScalar (R := ℤ_[p]) (p := p) r hr α
    let M₂ := twoStepFL e
    M₂.toFilteredModule.IsSaturated ∧
    FLModule.HasRankOneDevissage M₂ ∧
    (fun g : Gp p => c.toFun g 1) ∈ New.Period.crysCocycles (cyclotomicRep (p := p) r) ∧
    (∃ Φ : (ℤ_[p] × ℤ_[p]) ≃ₗ[ℤ_[p]] TcrisHom M₂ (AcrisPeriodTarget (p := p)),
      ∀ (g : Gp p) (x : ℤ_[p] × ℤ_[p]),
        Φ (cocycleRep (cyclotomicRep (p := p) r) (cyclotomicRep (p := p) 0) c g x) =
          TcrisHom.rep M₂ (AcrisPeriodTarget (p := p)) g (Φ x)) := by
  intro e M₂
  have hr0 : 0 < p - 1 := by omega
  have hsat_r : ∀ (k : ℕ) (hk : k < p - 1),
      (FLModule.rankOne ℤ_[p] (RingHom.id ℤ_[p]) p k hk).toFilteredModule.IsSaturated := by
    intro k hk i a x ha hax
    change x ∈ (if i ≤ k then (⊤ : Submodule ℤ_[p] ℤ_[p]) else ⊥)
    change a • x ∈ (if i ≤ k then (⊤ : Submodule ℤ_[p] ℤ_[p]) else ⊥) at hax
    by_cases hi : i ≤ k
    · simp only [hi, ↓reduceIte]; exact Submodule.mem_top
    · simp only [hi, ↓reduceIte, Submodule.mem_bot, smul_eq_mul] at hax ⊢
      exact (mul_eq_zero.mp hax).resolve_left ha
  have hsat : M₂.toFilteredModule.IsSaturated :=
    twoStepFL_isSaturated e (hsat_r 0 hr0) (hsat_r r hr)
  have hdev_r : ∀ (k : ℕ) (hk : k < p - 1),
      FLModule.HasRankOneDevissage (FLModule.rankOne ℤ_[p] (RingHom.id ℤ_[p]) p k hk) :=
    fun k hk => FLModule.HasRankOneDevissage.rankOne k hk _ (FLModule.Hom.id _) (FLModule.Hom.id _)
      (fun _ => rfl) (fun _ => rfl)
  have hdev : FLModule.HasRankOneDevissage M₂ :=
    twoStepFL_hasRankOneDevissage e (hdev_r 0 hr0) (hdev_r r hr)
  have hcrys : (fun g : Gp p => c.toFun g 1) ∈ New.Period.crysCocycles (cyclotomicRep (p := p) r) :=
    mem_crysCocycles_of_acrisWitness y.1 (fun g => by rw [hy_gal g, add_sub_cancel_left])
  -- Build the period lift `yLin : ℤ_[p] →ₗ[ℤ_[p]] (ℤ_[p] →ₗ[ℤ_[p]] Acris)` sending `t₃ ↦ (m₁ ↦ t₃ • m₁ • y.1)`.
  let yLin : ℤ_[p] →ₗ[ℤ_[p]]
      ((FLModule.rankOne ℤ_[p] (RingHom.id ℤ_[p]) p r hr).Carrier →ₗ[ℤ_[p]]
        (AcrisPeriodTarget (p := p)).Carrier) :=
    { toFun := fun t₃ =>
        { toFun := fun m₁ => (t₃ * m₁) • y.1
          map_add' := fun a b => by
            change (t₃ * (a + b)) • y.1 = (t₃ * a) • y.1 + (t₃ * b) • y.1
            rw [mul_add, add_smul]
          map_smul' := fun s a => by
            change (t₃ * (s * a)) • y.1 = s • ((t₃ * a) • y.1)
            rw [← mul_assoc, mul_comm t₃ s, mul_assoc, mul_smul] }
      map_add' := fun a b => LinearMap.ext fun m₁ => by
        change ((a + b) * m₁) • y.1 = (a * m₁) • y.1 + (b * m₁) • y.1
        rw [add_mul, add_smul]
      map_smul' := fun s a => LinearMap.ext fun m₁ => by
        change ((s * a) * m₁) • y.1 = s • ((a * m₁) • y.1)
        rw [mul_assoc, mul_smul] }
  let ι₁ := (TcrisHom.equivCyclotomicAcris (p := p) r hr).symm
  let ι₃ := (TcrisHom.equivCyclotomicAcris (p := p) 0 hr0).symm
  have hι₁_gal : ∀ g t₁, ι₁ (cyclotomicRep (p := p) r g t₁) =
      TcrisHom.galAction _ (AcrisPeriodTarget (p := p)) g (ι₁ t₁) := by
    intro g t₁
    apply (TcrisHom.equivCyclotomicAcris (p := p) r hr).injective
    rw [TcrisHom.equivCyclotomicAcris_galAct, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
    rfl
  have hι₃_gal : ∀ g t₃, ι₃ (cyclotomicRep (p := p) 0 g t₃) =
      TcrisHom.galAction _ (AcrisPeriodTarget (p := p)) g (ι₃ t₃) := by
    intro g t₃
    apply (TcrisHom.equivCyclotomicAcris (p := p) 0 hr0).injective
    rw [TcrisHom.equivCyclotomicAcris_galAct, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
    rfl
  have hy_fil : ∀ (t₃ : ℤ_[p]) (i : ℕ), i ≤ p - 1 →
      ∀ m₁ ∈ (FLModule.rankOne ℤ_[p] (RingHom.id ℤ_[p]) p r hr).fil i,
        yLin t₃ m₁ ∈ (AcrisPeriodTarget (p := p)).fil i := by
    intro t₃ i _ m₁ hm₁
    change (t₃ * m₁) • y.1 ∈ Acris.pdFil (p := p) i
    by_cases hir : i ≤ r
    · rw [Algebra.smul_def]
      exact Ideal.mul_mem_left _ _ (Acris.pdFil_antitone hir y.2)
    · simp only [FLModule.rankOne, hir, ↓reduceIte, Submodule.mem_bot] at hm₁
      rw [hm₁, mul_zero, zero_smul]
      exact Submodule.zero_mem _
  have hy_divFrob : ∀ (t₃ : ℤ_[p]) (i : ℕ) (hi : i ≤ p - 1)
      (m₁ : (FLModule.rankOne ℤ_[p] (RingHom.id ℤ_[p]) p r hr).fil i),
      (AcrisPeriodTarget (p := p)).divFrob i hi ⟨yLin t₃ m₁.1, hy_fil t₃ i hi m₁.1 m₁.2⟩ =
        yLin t₃ ((FLModule.rankOne ℤ_[p] (RingHom.id ℤ_[p]) p r hr).divFrob i m₁) +
          (ι₃ t₃).toLinearMap (e.offDiag i m₁) := by
    intro t₃ i hi m₁
    by_cases hir : i ≤ r
    · have hy_i : y.1 ∈ Acris.pdFil (p := p) i := Acris.pdFil_antitone hir y.2
      have hdesc : Acris.divFrob (p := p) i hi ⟨y.1, hy_i⟩ =
          p ^ (r - i) • Acris.divFrob (p := p) r (Nat.le_of_lt hr) y :=
        (AcrisPeriodTarget (p := p)).divFrob_le (r := r) (j := i) (Nat.le_of_lt hr) hir
          ⟨y.1, y.2⟩
      have hsmul_sub : (⟨(t₃ * m₁.1) • y.1, hy_fil t₃ i hi m₁.1 m₁.2⟩ : Acris.pdFil (p := p) i) =
          (t₃ * m₁.1) • ⟨y.1, hy_i⟩ := Subtype.ext rfl
      have hdiv_lhs : Acris.divFrob (p := p) i hi ⟨(t₃ * m₁.1) • y.1, hy_fil t₃ i hi m₁.1 m₁.2⟩ =
          (t₃ * m₁.1) • (p ^ (r - i) • y.1) +
            (t₃ * m₁.1) • (p ^ (r - i) • algebraMap ℤ_[p] (Acris (p := p)) α) := by
        refine (congrArg (Acris.divFrob (p := p) i hi) hsmul_sub).trans ?_
        rw [LinearMap.map_smul, hdesc, hy_div, smul_add, smul_add]
      have h1 : (t₃ * m₁.1) • (p ^ (r - i) • y.1) =
          asAcris (yLin t₃ ((FLModule.rankOne ℤ_[p] (RingHom.id ℤ_[p]) p r hr).divFrob i m₁)) := by
        have hdf : (FLModule.rankOne ℤ_[p] (RingHom.id ℤ_[p]) p r hr).divFrob i m₁ =
            p ^ (r - i) • m₁.1 := by
          simp [FLModule.rankOne, hir]
        change (t₃ * m₁.1) • (p ^ (r - i) • y.1) =
          (t₃ * ((FLModule.rankOne ℤ_[p] (RingHom.id ℤ_[p]) p r hr).divFrob i m₁)) • y.1
        rw [hdf]
        have hnat : algebraMap ℤ_[p] (Acris (p := p)) ((p ^ (r - i) : ℕ) : ℤ_[p]) =
            ((p ^ (r - i) : ℕ) : Acris (p := p)) :=
          map_natCast (algebraMap ℤ_[p] (Acris (p := p))) (p ^ (r - i))
        have hns1 : (p ^ (r - i) : ℕ) • m₁.1 = ((p ^ (r - i) : ℕ) : ℤ_[p]) * m₁.1 :=
          nsmul_eq_mul _ _
        have hns2 : (p ^ (r - i) : ℕ) • y.1 = ((p ^ (r - i) : ℕ) : Acris (p := p)) * y.1 :=
          nsmul_eq_mul _ _
        rw [hns1, hns2, Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, map_mul, hnat]
        ring
      have h2 : (t₃ * m₁.1) • (p ^ (r - i) • algebraMap ℤ_[p] (Acris (p := p)) α) =
          asAcris ((ι₃ t₃).toLinearMap (e.offDiag i m₁)) := by
        have hι3_val : asAcris ((ι₃ t₃).toLinearMap (e.offDiag i m₁)) =
            (e.offDiag i m₁ : ℤ_[p]) • (t₃ • Acris.tFontaine (p := p) ^ 0) :=
          TcrisHom.equivCyclotomicAcris_symm_apply 0 hr0 t₃ (e.offDiag i m₁)
        have he_val : (e.offDiag i m₁ : ℤ_[p]) = p ^ (r - i) • (α * m₁.1) := by
          simp [e, SplitExtensionData.rankOneScalar, hir]
        rw [hι3_val, he_val, pow_zero]
        change (t₃ * m₁.1) • (p ^ (r - i) • algebraMap ℤ_[p] (Acris (p := p)) α) =
          (p ^ (r - i) • (α * m₁.1)) • (t₃ • (1 : Acris (p := p)))
        have hnat : algebraMap ℤ_[p] (Acris (p := p)) ((p ^ (r - i) : ℕ) : ℤ_[p]) =
            ((p ^ (r - i) : ℕ) : Acris (p := p)) :=
          map_natCast (algebraMap ℤ_[p] (Acris (p := p))) (p ^ (r - i))
        have hns1 : (p ^ (r - i) : ℕ) • (α * m₁.1) = ((p ^ (r - i) : ℕ) : ℤ_[p]) * (α * m₁.1) :=
          nsmul_eq_mul _ _
        have hns2 : (p ^ (r - i) : ℕ) • algebraMap ℤ_[p] (Acris (p := p)) α =
            ((p ^ (r - i) : ℕ) : Acris (p := p)) * algebraMap ℤ_[p] (Acris (p := p)) α :=
          nsmul_eq_mul _ _
        rw [hns1, hns2, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def,
          mul_one, map_mul, map_mul, map_mul, hnat]
        ring
      exact hdiv_lhs.trans (congrArg₂ (· + ·) h1 h2)
    · have hm0 : m₁.1 = 0 := by
        have hm := m₁.2
        simp only [FLModule.rankOne, hir, ↓reduceIte, Submodule.mem_bot] at hm
        exact hm
      have hzero : (⟨asAcris (yLin t₃ m₁.1), hy_fil t₃ i hi m₁.1 m₁.2⟩ : Acris.pdFil (p := p) i) = 0 :=
        Subtype.ext (by
          change (t₃ * m₁.1) • y.1 = 0
          rw [hm0, mul_zero, Algebra.smul_def, map_zero, zero_mul])
      have hdiv0 : Acris.divFrob (p := p) i hi
          ⟨asAcris (yLin t₃ m₁.1), hy_fil t₃ i hi m₁.1 m₁.2⟩ = 0 :=
        (congrArg (Acris.divFrob (p := p) i hi) hzero).trans (map_zero _)
      have hd0 : (FLModule.rankOne ℤ_[p] (RingHom.id ℤ_[p]) p r hr).divFrob i m₁ = 0 := by
        simp [FLModule.rankOne, hir]
      have he0 : e.offDiag i m₁ = 0 := by
        simp [e, SplitExtensionData.rankOneScalar, hir]
      have h10 : asAcris (yLin t₃ ((FLModule.rankOne ℤ_[p] (RingHom.id ℤ_[p]) p r hr).divFrob i m₁)) = 0 := by
        rw [hd0]; exact congrArg asAcris (LinearMap.map_zero (yLin t₃))
      have h20 : asAcris ((ι₃ t₃).toLinearMap (e.offDiag i m₁)) = 0 := by
        rw [he0]; exact congrArg asAcris (LinearMap.map_zero (ι₃ t₃).toLinearMap)
      have hrhs0 : asAcris (yLin t₃ ((FLModule.rankOne ℤ_[p] (RingHom.id ℤ_[p]) p r hr).divFrob i m₁)) +
          asAcris ((ι₃ t₃).toLinearMap (e.offDiag i m₁)) = 0 := by
        rw [h10, h20, add_zero]
      exact hdiv0.trans hrhs0.symm
  have hy_gal' : ∀ (g : Gp p) (t₃ : ℤ_[p])
      (m₁ : (FLModule.rankOne ℤ_[p] (RingHom.id ℤ_[p]) p r hr).Carrier),
      (AcrisPeriodTarget (p := p)).galAct g (yLin t₃ m₁) =
        yLin (cyclotomicRep (p := p) 0 g t₃) m₁ + (ι₁ (c.toFun g t₃)).toLinearMap m₁ := by
    intro g t₃ m₁
    change Acris.galAct g ((t₃ * m₁) • y.1) =
      ((((cyclotomicGp g : ℤ_[p]) ^ 0) • t₃) * m₁) • y.1 +
        asAcris ((ι₁ (c.toFun g t₃)).toLinearMap m₁)
    have hsmul : Acris.galAct g ((t₃ * m₁) • y.1) = (t₃ * m₁) • Acris.galAct g y.1 :=
      (Acris.galAct (p := p) g).toLinearMap.map_smul (t₃ * m₁) y.1
    have hsmul_add : (t₃ * m₁) • (y.1 + (c.toFun g 1) • Acris.tFontaine (p := p) ^ r) =
        (t₃ * m₁) • y.1 + (t₃ * m₁) • ((c.toFun g 1) • Acris.tFontaine (p := p) ^ r) := by
      rw [Algebra.smul_def, mul_add, ← Algebra.smul_def, ← Algebra.smul_def]
    rw [hsmul, hy_gal g, hsmul_add, pow_zero, one_smul]
    congr 1
    have hc_t3 : c.toFun g t₃ = t₃ * c.toFun g 1 := by
      have h := (c.toFun g).map_smul t₃ (1 : ℤ_[p])
      simpa [smul_eq_mul, mul_one] using h
    have hι1_val : asAcris ((ι₁ (c.toFun g t₃)).toLinearMap m₁) =
        m₁ • ((c.toFun g t₃) • Acris.tFontaine (p := p) ^ r) :=
      TcrisHom.equivCyclotomicAcris_symm_apply r hr (c.toFun g t₃) m₁
    rw [hι1_val, hc_t3, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def,
      map_mul, map_mul]
    ring
  refine ⟨hsat, hdev, hcrys,
    TcrisHom.extensionEquiv_of_periodLift (hdev_r r hr) (AcrisPeriodTarget (p := p))
      (AcrisPeriodTarget.fundExactSurj (p := p)) ι₁ ι₃ e yLin hy_fil hy_divFrob,
    TcrisHom.extensionEquiv_of_periodLift_galAct c (hdev_r r hr) (AcrisPeriodTarget (p := p))
      (AcrisPeriodTarget.fundExactSurj (p := p)) ι₁ hι₁_gal ι₃ hι₃_gal e yLin hy_fil hy_divFrob hy_gal'⟩

/-- **Crystalline Cocycle & Realization from any Scalar Extension `e_α` of `rankOne 0` by `rankOne r`**:
For any `r < p - 1` and any `α : ℤ_[p]`, lifts `α` to a period `y ∈ Acris.pdFil r` (via
`Acris.exists_divFrob_sub_self_eq`), extracts the resulting crystalline cocycle
`c ∈ New.Period.crysCocycles (cyclotomicRep r)`, and realizes both the integral extension
`0 → ℤ_[p](r) → T₂ → ℤ_[p] → 0` and its mod-`p^n` reduction `T₂ / p^n` via `M₂ = twoStepFL e_α`. -/
theorem crysCocycle_of_rankOneExtension {r : ℕ} (hr : r < p - 1) (α : ℤ_[p]) :
    ∃ (c : GalExtensionCocycle (cyclotomicRep (p := p) r) (cyclotomicRep (p := p) 0)),
      (fun g : Gp p => c.toFun g 1) ∈ New.Period.crysCocycles (cyclotomicRep (p := p) r) ∧
      (∃ Φ : (ℤ_[p] × ℤ_[p]) ≃ₗ[ℤ_[p]]
          TcrisHom (twoStepFL (SplitExtensionData.rankOneScalar (R := ℤ_[p]) (p := p) r hr α))
            (AcrisPeriodTarget (p := p)),
        ∀ (g : Gp p) (x : ℤ_[p] × ℤ_[p]),
          Φ (cocycleRep (cyclotomicRep (p := p) r) (cyclotomicRep (p := p) 0) c g x) =
            TcrisHom.rep _ (AcrisPeriodTarget (p := p)) g (Φ x)) := by
  obtain ⟨y, hy_eq⟩ :=
    Acris.exists_divFrob_sub_self_eq (p := p) r hr (algebraMap ℤ_[p] (Acris (p := p)) α)
  have hy_div : Acris.divFrob (p := p) r (Nat.le_of_lt hr) y =
      y.1 + algebraMap ℤ_[p] (Acris (p := p)) α := by
    linear_combination hy_eq
  -- For every `g : Gp p`, `g • y - y ∈ ker (φ_r - 1)`, hence equals `b(g) • t₀^r`.
  have hker : ∀ g : Gp p, ∃ b : ℤ_[p],
      b • Acris.tFontaine (p := p) ^ r = Acris.galAct g y.1 - y.1 := by
    intro g
    have hmem : Acris.galAct g y.1 - y.1 ∈ Acris.pdFil (p := p) r :=
      Submodule.sub_mem _ (Acris.galAct_mem_pdFil g r y.2) y.2
    refine (Acris.ker_divFrob_sub_id (p := p) r hr ⟨Acris.galAct g y.1 - y.1, hmem⟩).mp ?_
    have hsub : (⟨Acris.galAct g y.1 - y.1, hmem⟩ : Acris.pdFil (p := p) r) =
        ⟨Acris.galAct g y.1, Acris.galAct_mem_pdFil g r y.2⟩ - y := Subtype.ext rfl
    have hdiv_sub : Acris.divFrob (p := p) r (Nat.le_of_lt hr) ⟨Acris.galAct g y.1 - y.1, hmem⟩ =
        Acris.divFrob (p := p) r (Nat.le_of_lt hr) ⟨Acris.galAct g y.1, Acris.galAct_mem_pdFil g r y.2⟩ -
          Acris.divFrob (p := p) r (Nat.le_of_lt hr) y :=
      (congrArg (Acris.divFrob (p := p) r (Nat.le_of_lt hr)) hsub).trans (map_sub _ _ _)
    rw [hdiv_sub, ← Acris.galAct_divFrob g r (Nat.le_of_lt hr) y, hy_div,
      map_add, AlgHom.commutes]
    ring
  choose b hb using hker
  -- Uniqueness of `b` from injectivity of `a ↦ a • t₀^r` (via `TcrisHom.equivCyclotomicAcris`).
  have hb_unique : ∀ {a₁ a₂ : ℤ_[p]},
      a₁ • Acris.tFontaine (p := p) ^ r = a₂ • Acris.tFontaine (p := p) ^ r → a₁ = a₂ := by
    intro a₁ a₂ h
    apply (TcrisHom.equivCyclotomicAcris (p := p) r hr).symm.injective
    ext s
    rw [TcrisHom.equivCyclotomicAcris_symm_apply, TcrisHom.equivCyclotomicAcris_symm_apply, h]
  let c : GalExtensionCocycle (cyclotomicRep (p := p) r) (cyclotomicRep (p := p) 0) :=
    { toFun := fun g => (b g) • LinearMap.id
      cocycle := fun g₁ g₂ t₃ => by
        change b (g₁ * g₂) * t₃ = ((cyclotomicGp g₁ : ℤ_[p]) ^ r * (b g₂ * t₃)) +
          b g₁ * ((cyclotomicGp g₂ : ℤ_[p]) ^ 0 * t₃)
        rw [pow_zero, one_mul]
        have hcoc : b (g₁ * g₂) = (cyclotomicGp g₁ : ℤ_[p]) ^ r * b g₂ + b g₁ := by
          apply hb_unique
          rw [add_smul, mul_smul, hb (g₁ * g₂), hb g₁]
          have hgal_mul : Acris.galAct (g₁ * g₂) y.1 = Acris.galAct g₁ (Acris.galAct g₂ y.1) := by
            change Acris.act (1, g₁ * g₂) y.1 = Acris.act (1, g₁) (Acris.act (1, g₂) y.1)
            rw [show ((1, g₁ * g₂) : FrobGal (p := p)) = (1, g₁) * (1, g₂) by ext <;> simp,
              Acris.act_mul]
            rfl
          have hgy2 : Acris.galAct g₂ y.1 = y.1 + b g₂ • Acris.tFontaine (p := p) ^ r :=
            eq_add_of_sub_eq' (hb g₂).symm
          have hsmul_g1 : Acris.galAct g₁ (b g₂ • Acris.tFontaine (p := p) ^ r) =
              b g₂ • Acris.galAct g₁ (Acris.tFontaine (p := p) ^ r) :=
            (Acris.galAct (p := p) g₁).toLinearMap.map_smul (b g₂) (Acris.tFontaine (p := p) ^ r)
          have hgal_add : Acris.galAct g₁ (y.1 + b g₂ • Acris.tFontaine (p := p) ^ r) =
              Acris.galAct g₁ y.1 + Acris.galAct g₁ (b g₂ • Acris.tFontaine (p := p) ^ r) :=
            RingHom.map_add (Acris.galAct (p := p) g₁).toRingHom _ _
          rw [hgal_mul, hgy2, hgal_add, hsmul_g1, Acris.galAct_tFontaine_pow,
            Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
          ring
        rw [hcoc]; ring }
  have hy_gal : ∀ g : Gp p, Acris.galAct g y.1 = y.1 + (c.toFun g 1) • Acris.tFontaine (p := p) ^ r := by
    intro g
    change Acris.galAct g y.1 = y.1 + (b g * 1) • Acris.tFontaine (p := p) ^ r
    rw [mul_one]
    exact eq_add_of_sub_eq' (hb g).symm
  obtain ⟨_, _, hcrys, Φ, hΦ⟩ := flExtension_of_crysCocycleWitness hr c y α hy_div hy_gal
  exact ⟨c, hcrys, Φ, hΦ⟩

end RankOneCrystallineExtensions

end New.Congruences.FontaineLaffaille

/-! ============================================================================================
## Section 3: Strongly Divisible Lattices in `D_cris(L)` (`M ⊂ D_cris(L)`)
============================================================================================ -/

namespace New.Congruences.FontaineLaffaille

open New New.Period New.Lift New.Variety Submodule TensorProduct

section StronglyDivisibleDcris

variable {p : ℕ} [hp : ThePrime p] {Γ : Type*} [Group Γ] [OverGp Γ p]
variable {R T : Type*} [CommRing R] [AddCommGroup T] [Module R T]
  [Algebra ℤ_[p] R] [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T]

/-- Commuting `R`-action on `Dcris ρ`, induced by `id ⊗ (a • ·)` on `B_max ⊗_{ℤ_p} T`. -/
def Dcris.coeffAction (ρ : Representation R Γ T) (a : R) :
    Dcris (p := p) ρ →ₗ[BmaxFixed (p := p) Γ] Dcris (p := p) ρ where
  toFun d :=
    ⟨TensorProduct.map (LinearMap.id : Bmax (p := p) →ₗ[ℤ_[p]] Bmax (p := p))
        (Algebra.lsmul ℤ_[p] ℤ_[p] T a) d.1, by
      rw [Dcris.mem_iff]
      intro g
      have hcomm : ∀ z : Bmax (p := p) ⊗[ℤ_[p]] T,
          TensorProduct.map (LinearMap.id : Bmax (p := p) →ₗ[ℤ_[p]] Bmax (p := p))
              (Algebra.lsmul ℤ_[p] ℤ_[p] T a)
              (tensorAction (Bmax (p := p)) (toGp g) (ρ g) z) =
            tensorAction (Bmax (p := p)) (toGp g) (ρ g)
              (TensorProduct.map (LinearMap.id : Bmax (p := p) →ₗ[ℤ_[p]] Bmax (p := p))
                (Algebra.lsmul ℤ_[p] ℤ_[p] T a) z) := by
        intro z
        induction z using TensorProduct.inductionOn with
        | tmul b t =>
          simp only [tensorAction, TensorProduct.map_tmul, LinearMap.id_coe, id_eq,
            DistribSMul.toLinearMap_apply, LinearMap.restrictScalars_apply, Algebra.lsmul_coe,
            map_smul]
        | add x y hx hy => simp only [map_add, hx, hy]
      rw [← hcomm d.1, (Dcris.mem_iff ρ).mp d.2 g]⟩
  map_add' d₁ d₂ := Subtype.ext (map_add _ d₁.1 d₂.1)
  map_smul' c d := Subtype.ext (by
    change TensorProduct.map (LinearMap.id : Bmax (p := p) →ₗ[ℤ_[p]] Bmax (p := p))
        (Algebra.lsmul ℤ_[p] ℤ_[p] T a) (c.1 • d.1) =
      c.1 • TensorProduct.map (LinearMap.id : Bmax (p := p) →ₗ[ℤ_[p]] Bmax (p := p))
        (Algebra.lsmul ℤ_[p] ℤ_[p] T a) d.1
    induction d.1 using TensorProduct.inductionOn with
    | tmul b t => simp [smul_tmul']
    | add x y hx hy => simp only [smul_add, map_add, hx, hy])

/-- `Module R (Dcris ρ)` induced by `Dcris.coeffAction`, commuting with `BmaxFixed Γ` and `Dcris.frob`. -/
@[instance_reducible]
def Dcris.moduleCoeff (ρ : Representation R Γ T) : Module R (Dcris (p := p) ρ) where
  smul a d := Dcris.coeffAction (p := p) ρ a d
  one_smul d := Subtype.ext (by
    change TensorProduct.map LinearMap.id (Algebra.lsmul ℤ_[p] ℤ_[p] T (1 : R)) d.1 = d.1
    induction d.1 using TensorProduct.inductionOn with
    | tmul b t => simp
    | add x y hx hy => simp only [map_add, hx, hy])
  mul_smul a b d := Subtype.ext (by
    change TensorProduct.map LinearMap.id (Algebra.lsmul ℤ_[p] ℤ_[p] T (a * b)) d.1 =
      TensorProduct.map LinearMap.id (Algebra.lsmul ℤ_[p] ℤ_[p] T a)
        (TensorProduct.map LinearMap.id (Algebra.lsmul ℤ_[p] ℤ_[p] T b) d.1)
    induction d.1 using TensorProduct.inductionOn with
    | tmul c t => simp
    | add x y hx hy => simp only [map_add, hx, hy])
  smul_zero a := map_zero (Dcris.coeffAction (p := p) ρ a)
  smul_add a d₁ d₂ := map_add (Dcris.coeffAction (p := p) ρ a) d₁ d₂
  add_smul a b d := Subtype.ext (by
    change TensorProduct.map LinearMap.id (Algebra.lsmul ℤ_[p] ℤ_[p] T (a + b)) d.1 =
      TensorProduct.map LinearMap.id (Algebra.lsmul ℤ_[p] ℤ_[p] T a) d.1 +
        TensorProduct.map LinearMap.id (Algebra.lsmul ℤ_[p] ℤ_[p] T b) d.1
    induction d.1 using TensorProduct.inductionOn with
    | tmul c t => simp [tmul_add]
    | add x y hx hy =>
      rw [LinearMap.map_add, LinearMap.map_add, LinearMap.map_add, hx, hy]
      abel)
  zero_smul d := Subtype.ext (by
    change TensorProduct.map LinearMap.id (Algebra.lsmul ℤ_[p] ℤ_[p] T (0 : R)) d.1 = 0
    induction d.1 using TensorProduct.inductionOn with
    | tmul c t => simp
    | add x y hx hy => simp only [map_add, hx, hy, add_zero])

lemma Dcris.coeffAction_comm_frob (ρ : Representation R Γ T) (a : R) (d : Dcris (p := p) ρ) :
    Dcris.coeffAction (p := p) ρ a (Dcris.frob (p := p) ρ d) =
      Dcris.frob (p := p) ρ (Dcris.coeffAction (p := p) ρ a d) := by
  apply Subtype.ext
  change TensorProduct.map LinearMap.id (Algebra.lsmul ℤ_[p] ℤ_[p] T a)
      (tensorAction (Bmax (p := p)) ((Multiplicative.ofAdd 1, 1) : FrobGal (p := p)) 1 d.1) =
    tensorAction (Bmax (p := p)) ((Multiplicative.ofAdd 1, 1) : FrobGal (p := p)) 1
      (TensorProduct.map LinearMap.id (Algebra.lsmul ℤ_[p] ℤ_[p] T a) d.1)
  induction d.1 using TensorProduct.inductionOn with
  | tmul b t => simp [tensorAction]
  | add x y hx hy => simp only [map_add, hx, hy]

lemma Dcris.coeffAction_comm_smul_Qp (ρ : Representation R Γ T) (a : R) (q : ℚ_[p])
    (d : Dcris (p := p) ρ) :
    Dcris.coeffAction (p := p) ρ a (q • d) = q • Dcris.coeffAction (p := p) ρ a d := by
  have h := (Dcris.coeffAction (p := p) ρ a).map_smul (algebraMap ℚ_[p] (BmaxFixed (p := p) Γ) q) d
  simpa only [algebraMap_smul] using h

lemma Dcris.coeffAction_algebraMap_zp (ρ : Representation R Γ T) (c : ℤ_[p])
    (d : Dcris (p := p) ρ) :
    Dcris.coeffAction (p := p) ρ (algebraMap ℤ_[p] R c) d =
      (algebraMap ℤ_[p] ℚ_[p] c) • d := by
  apply Subtype.ext
  change TensorProduct.map LinearMap.id (Algebra.lsmul ℤ_[p] ℤ_[p] T (algebraMap ℤ_[p] R c)) d.1 =
    (algebraMap ℤ_[p] ℚ_[p] c) • d.1
  induction d.1 using TensorProduct.inductionOn with
  | tmul b t =>
    simp only [TensorProduct.map_tmul, LinearMap.id_coe, id_eq, Algebra.lsmul_coe, algebraMap_smul]
    rw [TensorProduct.tmul_smul, ← algebraMap_smul (ℚ_[p]) c (b ⊗ₜ[ℤ_[p]] t)]
  | add x y hx hy => simp only [map_add, smul_add, hx, hy]

lemma Dcris.coeffAction_mem_hodgeFil (ρ : Representation R Γ T) (a : R) (r : ℤ)
    {d : Dcris (p := p) ρ} (hd : d ∈ Dcris.hodgeFil (p := p) ρ r) :
    Dcris.coeffAction (p := p) ρ a d ∈ Dcris.hodgeFil (p := p) ρ r := by
  rcases hd with ⟨y, -, hy⟩
  refine ⟨TensorProduct.map LinearMap.id (Algebra.lsmul ℤ_[p] ℤ_[p] T a) y, trivial, ?_⟩
  have hcomm_bdr : ∀ z : BdRPlus (p := p) ⊗[ℤ_[p]] T,
      periodTensorMap (BdRPlus (p := p)) (BdR (p := p)) LinearMap.id
        (TensorProduct.map LinearMap.id (Algebra.lsmul ℤ_[p] ℤ_[p] T a) z) =
      TensorProduct.map LinearMap.id (Algebra.lsmul ℤ_[p] ℤ_[p] T a)
        (periodTensorMap (BdRPlus (p := p)) (BdR (p := p)) LinearMap.id z) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul b x => simp [periodTensorMap]
    | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]
  have hcomm_bmax : ∀ z : Bmax (p := p) ⊗[ℤ_[p]] T,
      periodTensorMap (Bmax (p := p)) (BdR (p := p)) LinearMap.id
        (TensorProduct.map LinearMap.id (Algebra.lsmul ℤ_[p] ℤ_[p] T a) z) =
      TensorProduct.map LinearMap.id (Algebra.lsmul ℤ_[p] ℤ_[p] T a)
        (periodTensorMap (Bmax (p := p)) (BdR (p := p)) LinearMap.id z) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul b x => simp [periodTensorMap]
    | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]
  have hsmul_comm : ∀ (u : BdR (p := p)) (z : BdR (p := p) ⊗[ℤ_[p]] T),
      TensorProduct.map LinearMap.id (Algebra.lsmul ℤ_[p] ℤ_[p] T a) (u • z) =
        u • TensorProduct.map LinearMap.id (Algebra.lsmul ℤ_[p] ℤ_[p] T a) z := by
    intro u z
    induction z using TensorProduct.inductionOn with
    | tmul b x => simp [smul_tmul']
    | add z₁ z₂ hz₁ hz₂ => simp only [smul_add, map_add, hz₁, hz₂]
  change ((tUnit (p := p) ^ r : (BdR (p := p))ˣ) : BdR (p := p)) •
      periodTensorMap (BdRPlus (p := p)) (BdR (p := p)) LinearMap.id
        (TensorProduct.map LinearMap.id (Algebra.lsmul ℤ_[p] ℤ_[p] T a) y) =
    periodTensorMap (Bmax (p := p)) (BdR (p := p)) LinearMap.id
      (TensorProduct.map LinearMap.id (Algebra.lsmul ℤ_[p] ℤ_[p] T a) d.1)
  rw [hcomm_bdr, hcomm_bmax, ← hsmul_comm]
  exact congrArg _ hy

/-- **Strongly Divisible Lattice in `D_cris(ρ)` (Laffaille 1980)**:
An `R`-submodule `M ⊂ D_cris(ρ)` (under `Dcris.moduleCoeff ρ`) with weights in `[0, p - 2]`
such that `p^{-i} φ(M ∩ Fil^i D_cris(ρ)) ⊆ M` for all `i` and
`∑_{i < p - 1} p^{-i} φ(M ∩ Fil^i D_cris(ρ)) = M`. -/
structure IsStronglyDivisible (ρ : Representation R Γ T)
    (M : @Submodule R (Dcris (p := p) ρ) _ _ (Dcris.moduleCoeff (p := p) ρ)) : Prop where
  fil_zero : ∀ d ∈ M, d ∈ Dcris.hodgeFil (p := p) ρ 0
  fil_top : ∀ d ∈ M, d ∈ Dcris.hodgeFil (p := p) ρ ((p - 1 : ℕ) : ℤ) → d = 0
  divFrob_mem : ∀ (i : ℕ) (d : Dcris (p := p) ρ),
    d ∈ M → d ∈ Dcris.hodgeFil (p := p) ρ (i : ℤ) →
      ((p : ℚ_[p]) ^ i)⁻¹ • Dcris.frobQp (p := p) ρ d ∈ M
  span_divFrob :
    letI : Module R (Dcris (p := p) ρ) := Dcris.moduleCoeff (p := p) ρ
    Submodule.span R
      (⋃ i : Fin (p - 1),
        { y : Dcris (p := p) ρ |
          ∃ d ∈ M, d ∈ Dcris.hodgeFil (p := p) ρ (i.1 : ℤ) ∧
            y = ((p : ℚ_[p]) ^ i.1)⁻¹ • Dcris.frobQp (p := p) ρ d }) = M

/-- **Strongly Divisible Lattice ⟹ `FLModule R id p`**:
Every strongly divisible lattice `M ⊂ D_cris(ρ)` with weights in `[0, p - 2]` canonically
defines a Fontaine–Laffaille module over `(R, id, p)` with filtration `M ∩ Fil^i D_cris(ρ)`
and divided Frobenius `Φ^i(x) = p^{-i} φ(x)`. -/
@[reducible]
def IsStronglyDivisible.toFLModule {ρ : Representation R Γ T}
    {M : @Submodule R (Dcris (p := p) ρ) _ _ (Dcris.moduleCoeff (p := p) ρ)}
    (hM : IsStronglyDivisible (p := p) ρ M) :
    FLModule R (RingHom.id R) p :=
  letI : Module R (Dcris (p := p) ρ) := Dcris.moduleCoeff (p := p) ρ
  let filM : ℕ → Submodule R M := fun i =>
    { carrier := {x : M | x.1 ∈ Dcris.hodgeFil (p := p) ρ (i : ℤ)}
      add_mem' := fun hx hy => Submodule.add_mem (Dcris.hodgeFil (p := p) ρ (i : ℤ)) hx hy
      zero_mem' := Submodule.zero_mem (Dcris.hodgeFil (p := p) ρ (i : ℤ))
      smul_mem' := fun a _ hx => Dcris.coeffAction_mem_hodgeFil (p := p) ρ a (i : ℤ) hx }
  { Carrier := M
    addCommGroup := @Submodule.addCommGroup R (Dcris (p := p) ρ) _ _ (Dcris.moduleCoeff (p := p) ρ) M
    module := @Submodule.module R (Dcris (p := p) ρ) _ _ (Dcris.moduleCoeff (p := p) ρ) M
    fil := filM
    fil_zero := by
      ext x
      simp only [Submodule.mem_top, iff_true]
      exact hM.fil_zero x.1 x.2
    fil_top := by
      ext x
      simp only [Submodule.mem_bot]
      constructor
      · intro hx; exact Subtype.ext (hM.fil_top x.1 x.2 hx)
      · rintro rfl; exact Submodule.zero_mem _
    fil_antitone := fun i j hij x hx =>
      Dcris.hodgeFil_antitone (p := p) ρ (Int.ofNat_le.mpr hij) hx
    divFrob := fun i =>
      { toFun := fun x =>
          ⟨((p : ℚ_[p]) ^ i)⁻¹ • Dcris.frobQp (p := p) ρ x.1.1,
            hM.divFrob_mem i x.1.1 x.1.2 x.2⟩
        map_add' := fun x y => Subtype.ext (by
          change ((p : ℚ_[p]) ^ i)⁻¹ • Dcris.frobQp (p := p) ρ (x.1.1 + y.1.1) =
            ((p : ℚ_[p]) ^ i)⁻¹ • Dcris.frobQp (p := p) ρ x.1.1 +
              ((p : ℚ_[p]) ^ i)⁻¹ • Dcris.frobQp (p := p) ρ y.1.1
          rw [map_add, smul_add])
        map_smul' := fun a x => Subtype.ext (by
          change ((p : ℚ_[p]) ^ i)⁻¹ •
              Dcris.frobQp (p := p) ρ (Dcris.coeffAction (p := p) ρ a x.1.1) =
            Dcris.coeffAction (p := p) ρ a
              (((p : ℚ_[p]) ^ i)⁻¹ • Dcris.frobQp (p := p) ρ x.1.1)
          rw [Dcris.coeffAction_comm_smul_Qp]
          congr 1
          exact (Dcris.coeffAction_comm_frob (p := p) ρ a x.1.1).symm) }
    divFrob_succ := fun i x => Subtype.ext (by
      change ((p : ℚ_[p]) ^ i)⁻¹ • Dcris.frobQp (p := p) ρ x.1.1 =
        p • (((p : ℚ_[p]) ^ (i + 1))⁻¹ • Dcris.frobQp (p := p) ρ x.1.1)
      have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
      rw [← Nat.cast_smul_eq_nsmul ℚ_[p] p, smul_smul]
      congr 1
      rw [pow_succ', mul_inv, ← mul_assoc, mul_inv_cancel₀ hp0, one_mul])
    span_range_divFrob := by
      rw [eq_top_iff]
      intro x _
      have hx : x.1 ∈ Submodule.span R
          (⋃ i : Fin (p - 1),
            { y : Dcris (p := p) ρ |
              ∃ d ∈ M, d ∈ Dcris.hodgeFil (p := p) ρ (i.1 : ℤ) ∧
                y = ((p : ℚ_[p]) ^ i.1)⁻¹ • Dcris.frobQp (p := p) ρ d }) := by
        rw [hM.span_divFrob]; exact x.2
      have hmap : ∀ y ∈ Submodule.span R
          (⋃ i : Fin (p - 1),
            { y : Dcris (p := p) ρ |
              ∃ d ∈ M, d ∈ Dcris.hodgeFil (p := p) ρ (i.1 : ℤ) ∧
                y = ((p : ℚ_[p]) ^ i.1)⁻¹ • Dcris.frobQp (p := p) ρ d }),
          ∀ hy : y ∈ M,
            (⟨y, hy⟩ : M) ∈ Submodule.span R (⋃ i : Fin (p - 1), Set.range (fun z : filM i.1 =>
              (⟨((p : ℚ_[p]) ^ i.1)⁻¹ • Dcris.frobQp (p := p) ρ z.1.1,
                hM.divFrob_mem i.1 z.1.1 z.1.2 z.2⟩ : M))) := by
        intro y hy_span
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hy_span
        · rintro _ ⟨_, ⟨i, rfl⟩, ⟨d, hdM, hdFil, rfl⟩⟩ hy
          refine Submodule.subset_span ?_
          exact Set.mem_iUnion.mpr ⟨i, ⟨⟨⟨d, hdM⟩, hdFil⟩, Subtype.ext rfl⟩⟩
        · intro _; exact Submodule.zero_mem _
        · intro y₁ y₂ hy₁ hy₂ ih₁ ih₂ hy12
          have hm1 : y₁ ∈ M := hM.span_divFrob ▸ hy₁
          have hm2 : y₂ ∈ M := hM.span_divFrob ▸ hy₂
          have hadd : (⟨y₁ + y₂, hy12⟩ : M) = ⟨y₁, hm1⟩ + ⟨y₂, hm2⟩ := Subtype.ext rfl
          rw [hadd]
          exact Submodule.add_mem _ (ih₁ hm1) (ih₂ hm2)
        · intro a y₁ hy₁ ih₁ hay
          have hm1 : y₁ ∈ M := hM.span_divFrob ▸ hy₁
          have hsmul : (⟨a • y₁, hay⟩ : M) = a • ⟨y₁, hm1⟩ := Subtype.ext rfl
          rw [hsmul]
          exact Submodule.smul_mem _ a (ih₁ hm1)
      exact hmap x.1 hx x.2 }

/-- Helper: if `O` is an integral domain integral over `ℤ_[p]` (in particular any `O : CoeffRing p`),
then every nonzero `a : O` divides a nonzero element of `ℤ_[p]`. -/
lemma exists_mul_eq_algebraMap_zp_ne_zero {O : Type*} [CommRing O] [IsDomain O]
    [Algebra ℤ_[p] O] [NoZeroSMulDivisors ℤ_[p] O] [Algebra.IsIntegral ℤ_[p] O]
    {a : O} (ha : a ≠ 0) :
    ∃ (b : O) (c : ℤ_[p]), c ≠ 0 ∧ b * a = algebraMap ℤ_[p] O c := by
  have hne_pol : ∀ (P : Polynomial ℤ_[p]), P ≠ 0 → Polynomial.aeval a P = 0 →
      ∃ (b : O) (c : ℤ_[p]), c ≠ 0 ∧ b * a = algebraMap ℤ_[p] O c := by
    intro P
    induction hdeg : P.natDegree using Nat.strong_induction_on generalizing P with
    | h n ih =>
      intro hP_ne hPa
      by_cases hc0 : P.coeff 0 = 0
      · -- Factor out `X`: `P = X * Q` with `Q ≠ 0` and `Q.natDegree < P.natDegree`.
        let Q : Polynomial ℤ_[p] := P.divX
        have hPX : Polynomial.X * Q = P := by
          have h := Polynomial.X_mul_divX_add P
          rw [hc0, map_zero, add_zero] at h
          exact h
        have hQ_ne : Q ≠ 0 := by
          intro hQ0; apply hP_ne; rw [← hPX, hQ0, mul_zero]
        have hQa : Polynomial.aeval a Q = 0 := by
          have h1 : a * Polynomial.aeval a Q = 0 := by
            have := congrArg (Polynomial.aeval a) hPX
            simpa [map_mul, hPa] using this
          exact (mul_eq_zero.mp h1).resolve_left ha
        have hQ_lt : Q.natDegree < n := by
          have hpos : 0 < P.natDegree := by
            by_contra h0
            have hd0 : P.natDegree = 0 := by omega
            have hP_eq := Polynomial.eq_C_of_natDegree_eq_zero hd0
            rw [hP_eq, hc0, map_zero] at hP_ne
            exact hP_ne rfl
          have hdeg_mul : P.natDegree = 1 + Q.natDegree := by
            rw [← hPX, Polynomial.natDegree_X_mul hQ_ne]
            omega
          omega
        exact ih Q.natDegree hQ_lt Q rfl hQ_ne hQa
      · -- `P = C (P.coeff 0) + X * P.divX`, so `(-aeval a P.divX) * a = algebraMap (P.coeff 0)`.
        have hsplit := Polynomial.X_mul_divX_add P
        have heval := congrArg (Polynomial.aeval a) hsplit
        simp only [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, hPa] at heval
        refine ⟨-(Polynomial.aeval a P.divX), P.coeff 0, hc0, ?_⟩
        linear_combination -heval
  obtain ⟨P, hP_monic, hPa⟩ := Algebra.IsIntegral.isIntegral (R := ℤ_[p]) a
  exact hne_pol P hP_monic.ne_zero (by simpa [Polynomial.aeval_def] using hPa)

/-- **Saturation of Strongly Divisible Lattices**:
Every strongly divisible lattice `M ⊂ D_cris(ρ)` over an integral domain `O` integral over `ℤ_[p]`
(in particular over `ℤ_[p]` or any `O : CoeffRing p`) has a saturated filtration. -/
theorem IsStronglyDivisible.isSaturated_of_isIntegral
    {O : Type*} [CommRing O] [IsDomain O] [Algebra ℤ_[p] O] [NoZeroSMulDivisors ℤ_[p] O]
    [Algebra.IsIntegral ℤ_[p] O]
    [Module O T] [IsScalarTower ℤ_[p] O T]
    {ρ : Representation O Γ T}
    {M : @Submodule O (Dcris (p := p) ρ) _ _ (Dcris.moduleCoeff (p := p) ρ)}
    (hM : IsStronglyDivisible (p := p) ρ M) :
    (hM.toFLModule).toFilteredModule.IsSaturated := by
  intro i a x ha hax
  let xM : M := x
  obtain ⟨b, c, hc0, hba⟩ := exists_mul_eq_algebraMap_zp_ne_zero (p := p) ha
  have hbx : Dcris.coeffAction (p := p) ρ b (Dcris.coeffAction (p := p) ρ a xM.1) ∈
      Dcris.hodgeFil (p := p) ρ (i : ℤ) :=
    Dcris.coeffAction_mem_hodgeFil (p := p) ρ b (i : ℤ) hax
  have hcx : (algebraMap ℤ_[p] ℚ_[p] c) • xM.1 ∈ Dcris.hodgeFil (p := p) ρ (i : ℤ) := by
    have heq : Dcris.coeffAction (p := p) ρ b (Dcris.coeffAction (p := p) ρ a xM.1) =
        (algebraMap ℤ_[p] ℚ_[p] c) • xM.1 := by
      have hmul : Dcris.coeffAction (p := p) ρ b (Dcris.coeffAction (p := p) ρ a xM.1) =
          Dcris.coeffAction (p := p) ρ (b * a) xM.1 := by
        let _ : Module O (Dcris (p := p) ρ) := Dcris.moduleCoeff (p := p) ρ
        exact (mul_smul b a xM.1).symm
      rw [hmul, hba, Dcris.coeffAction_algebraMap_zp]
    rwa [← heq]
  have hc_qp : algebraMap ℤ_[p] ℚ_[p] c ≠ 0 := by
    intro h0
    exact hc0 (FaithfulSMul.algebraMap_injective ℤ_[p] ℚ_[p] (h0.trans (map_zero _).symm))
  have hinv := (Dcris.hodgeFil (p := p) ρ (i : ℤ)).smul_mem
    (algebraMap ℚ_[p] (BmaxFixed (p := p) Γ) (algebraMap ℤ_[p] ℚ_[p] c)⁻¹) hcx
  rw [algebraMap_smul, smul_smul, inv_mul_cancel₀ hc_qp, one_smul] at hinv
  exact hinv

/-- **Projective Graded Pieces of `M / p^n M` over `O / p^n` for Strongly Divisible Lattices**:
Every finite strongly divisible lattice `M ⊂ D_cris(ρ)` over a PID `O` integral over `ℤ_[p]`
(in particular `O = ℤ_[p]` or any `O : CoeffRing p`) has projective (in fact free) graded
pieces `gr^i (M / p^n M)` over `O / p^n`. -/
theorem IsStronglyDivisible.modPow_gr_projective
    {O : Type*} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O]
    [Algebra ℤ_[p] O] [NoZeroSMulDivisors ℤ_[p] O] [Algebra.IsIntegral ℤ_[p] O]
    [Module O T] [IsScalarTower ℤ_[p] O T]
    {ρ : Representation O Γ T}
    {M : @Submodule O (Dcris (p := p) ρ) _ _ (Dcris.moduleCoeff (p := p) ρ)}
    (hM : IsStronglyDivisible (p := p) ρ M)
    [Module.Finite O (hM.toFLModule).Carrier]
    (hp_ne : (p : O) ≠ 0) (n i : ℕ) :
    Module.Projective (O ⧸ Ideal.span {(p : O) ^ n})
      (((hM.toFLModule).modPow
        (fun j x hx => hM.isSaturated_of_isIntegral j (p : O) x hp_ne hx) n).gr i) := by
  have hfree : Module.Free (O ⧸ Ideal.span {(p : O) ^ n})
      (((hM.toFLModule).modPow
        (fun j x hx => hM.isSaturated_of_isIntegral j (p : O) x hp_ne hx) n).gr i) :=
    FLModule.modPow_gr_free_of_saturated hM.toFLModule hM.isSaturated_of_isIntegral hp_ne n i
  exact @Module.Projective.of_free _ _ _ _ _ hfree

/-! ### Comparison Maps `T_cris^*(M) → Hom(T, B_max)`, `Hom(T, B_cris)`, and `B_cris ⊗ L` -/

section ComparisonMaps

variable {ρ : Representation ℤ_[p] Γ T}

/-- Lift a `TcrisHom M Acris` to a `B_max`-linear map `B_max ⊗ M → B_max`. -/
private def liftToBmax {M : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p}
    (f : TcrisHom M ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ)))) :
    Bmax (p := p) ⊗[ℤ_[p]] M.Carrier →ₗ[Bmax (p := p)] Bmax (p := p) :=
  AlgebraTensorModule.lift
    { toFun := fun b =>
        { toFun := fun m => b * Acris.toBmax (asAcris (f.toLinearMap m))
          map_add' := fun m₁ m₂ => by
            rw [map_add]
            change b * Acris.toBmax (asAcris (f.toLinearMap m₁) + asAcris (f.toLinearMap m₂)) = _
            rw [map_add, mul_add]
          map_smul' := fun c m => by
            change b * Acris.toBmax (asAcris (f.toLinearMap (c • m))) =
              c • (b * Acris.toBmax (asAcris (f.toLinearMap m)))
            rw [map_smul]
            change b * Acris.toBmax (c • asAcris (f.toLinearMap m)) = _
            rw [map_smul, mul_smul_comm] }
      map_add' := fun b₁ b₂ => LinearMap.ext fun m => add_mul b₁ b₂ _
      map_smul' := fun c b => LinearMap.ext fun m => mul_assoc c b _ }

/-- Lift a `TcrisHom M Acris` to a `B_cris`-linear map `B_cris ⊗ M → B_cris`. -/
private def liftToBcris {M : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p}
    (f : TcrisHom M ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ)))) :
    Bcris (p := p) ⊗[ℤ_[p]] M.Carrier →ₗ[Bcris (p := p)] Bcris (p := p) :=
  AlgebraTensorModule.lift
    { toFun := fun b =>
        { toFun := fun m => b * algebraMap (Acris (p := p)) (Bcris (p := p)) (asAcris (f.toLinearMap m))
          map_add' := fun m₁ m₂ => by
            rw [map_add]
            change b * algebraMap (Acris (p := p)) (Bcris (p := p))
                (asAcris (f.toLinearMap m₁) + asAcris (f.toLinearMap m₂)) = _
            rw [map_add, mul_add]
          map_smul' := fun c m => by
            change b * algebraMap (Acris (p := p)) (Bcris (p := p)) (asAcris (f.toLinearMap (c • m))) =
              c • (b * algebraMap (Acris (p := p)) (Bcris (p := p)) (asAcris (f.toLinearMap m)))
            rw [map_smul]
            change b * algebraMap (Acris (p := p)) (Bcris (p := p)) (c • asAcris (f.toLinearMap m)) = _
            rw [Algebra.smul_def, map_mul,
              ← IsScalarTower.algebraMap_apply ℤ_[p] (Acris (p := p)) (Bcris (p := p)),
              Algebra.smul_def]
            ring }
      map_add' := fun b₁ b₂ => LinearMap.ext fun m => add_mul b₁ b₂ _
      map_smul' := fun c b => LinearMap.ext fun m => mul_assoc c b _ }

/-- **Comparison Map `T_cris^*(M) → Hom(T, B_max)` from `B_max ⊗ M ≃ B_max ⊗ T`**:
Given a strongly divisible `ℤ_[p]`-lattice `M ⊂ D_cris(ρ)` and a `B_max`-linear comparison
isomorphism `eComp : B_max ⊗ M ≃ B_max ⊗ T` (arising from `Dcris.compEquiv_of_isCrystalline`),
constructs the canonical `ℤ_[p]`-linear map
`TcrisHom hM.toFLModule ((AcrisPeriodTarget).compGroupHom toGp) →ₗ[ℤ_[p]] (T →ₗ[ℤ_[p]] B_max)`. -/
def IsStronglyDivisible.compToBmaxDual
    {M : @Submodule ℤ_[p] (Dcris (p := p) ρ) _ _ (Dcris.moduleCoeff (p := p) ρ)}
    (hM : IsStronglyDivisible (p := p) ρ M)
    (eComp : (Bmax (p := p) ⊗[ℤ_[p]] (hM.toFLModule).Carrier) ≃ₗ[Bmax (p := p)]
      (Bmax (p := p) ⊗[ℤ_[p]] T)) :
    TcrisHom hM.toFLModule ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))) →ₗ[ℤ_[p]]
      (T →ₗ[ℤ_[p]] Bmax (p := p)) where
  toFun f :=
    { toFun := fun t => liftToBmax f (eComp.symm ((1 : Bmax (p := p)) ⊗ₜ[ℤ_[p]] t))
      map_add' := fun t₁ t₂ => by rw [tmul_add, map_add, map_add]
      map_smul' := fun c t => by
        rw [tmul_smul, ← algebraMap_smul (Bmax (p := p)) c, map_smul, map_smul, algebraMap_smul]
        rfl }
  map_add' f₁ f₂ := LinearMap.ext fun t => by
    change liftToBmax (f₁ + f₂) (eComp.symm ((1 : Bmax (p := p)) ⊗ₜ[ℤ_[p]] t)) =
      liftToBmax f₁ (eComp.symm ((1 : Bmax (p := p)) ⊗ₜ[ℤ_[p]] t)) +
        liftToBmax f₂ (eComp.symm ((1 : Bmax (p := p)) ⊗ₜ[ℤ_[p]] t))
    generalize eComp.symm ((1 : Bmax (p := p)) ⊗ₜ[ℤ_[p]] t) = z
    induction z using TensorProduct.inductionOn with
    | tmul b m =>
      simp only [liftToBmax, AlgebraTensorModule.lift_tmul, LinearMap.coe_mk, AddHom.coe_mk]
      change b * Acris.toBmax (asAcris (f₁.toLinearMap m) + asAcris (f₂.toLinearMap m)) =
        b * Acris.toBmax (asAcris (f₁.toLinearMap m)) +
          b * Acris.toBmax (asAcris (f₂.toLinearMap m))
      rw [map_add, mul_add]
    | add z₁ z₂ hz₁ hz₂ =>
      simp only [map_add, hz₁, hz₂]
      abel
  map_smul' c f := LinearMap.ext fun t => by
    change liftToBmax (c • f) (eComp.symm ((1 : Bmax (p := p)) ⊗ₜ[ℤ_[p]] t)) =
      c • liftToBmax f (eComp.symm ((1 : Bmax (p := p)) ⊗ₜ[ℤ_[p]] t))
    generalize eComp.symm ((1 : Bmax (p := p)) ⊗ₜ[ℤ_[p]] t) = z
    induction z using TensorProduct.inductionOn with
    | tmul b m =>
      simp only [liftToBmax, AlgebraTensorModule.lift_tmul, LinearMap.coe_mk, AddHom.coe_mk]
      change b * Acris.toBmax (c • asAcris (f.toLinearMap m)) =
        c • (b * Acris.toBmax (asAcris (f.toLinearMap m)))
      rw [map_smul, mul_smul_comm]
    | add z₁ z₂ hz₁ hz₂ =>
      simp only [map_add, smul_add, hz₁, hz₂]

/-- **`Γ`-Equivariance of `compToBmaxDual`**:
whenever `eComp` sends `b ⊗ m ↦ b • m.1.1`, `compToBmaxDual (g • f) (ρ g t) = toGp g • compToBmaxDual f t`. -/
theorem IsStronglyDivisible.compToBmaxDual_galAct
    {M : @Submodule ℤ_[p] (Dcris (p := p) ρ) _ _ (Dcris.moduleCoeff (p := p) ρ)}
    (hM : IsStronglyDivisible (p := p) ρ M)
    (eComp : (Bmax (p := p) ⊗[ℤ_[p]] (hM.toFLModule).Carrier) ≃ₗ[Bmax (p := p)]
      (Bmax (p := p) ⊗[ℤ_[p]] T))
    (heComp_tmul : ∀ (b : Bmax (p := p)) (m : M),
      eComp (b ⊗ₜ[ℤ_[p]] m) = b • m.1.1)
    (g : Γ) (f : TcrisHom hM.toFLModule ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ)))) (t : T) :
    hM.compToBmaxDual eComp
        (TcrisHom.galAction hM.toFLModule ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))) g f)
        (ρ g t) =
      toGp g • hM.compToBmaxDual eComp f t := by
  let gAct : Bmax (p := p) ⊗[ℤ_[p]] (hM.toFLModule).Carrier →ₗ[ℤ_[p]]
      Bmax (p := p) ⊗[ℤ_[p]] (hM.toFLModule).Carrier :=
    TensorProduct.map (DistribSMul.toLinearMap ℤ_[p] (Bmax (p := p)) (toGp g)) LinearMap.id
  have heComp_gal : ∀ z : Bmax (p := p) ⊗[ℤ_[p]] (hM.toFLModule).Carrier,
      eComp (gAct z) = tensorAction (Bmax (p := p)) (toGp g) (ρ g) (eComp z) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul b m =>
      let mM : M := m
      change eComp ((toGp g • b) ⊗ₜ[ℤ_[p]] mM) =
        tensorAction (Bmax (p := p)) (toGp g) (ρ g) (eComp (b ⊗ₜ[ℤ_[p]] mM))
      rw [heComp_tmul, heComp_tmul, tensorAction_smul, (Dcris.mem_iff ρ).mp mM.1.2 g]
    | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]
  have hsymm : eComp.symm ((1 : Bmax (p := p)) ⊗ₜ[ℤ_[p]] ρ g t) =
      gAct (eComp.symm ((1 : Bmax (p := p)) ⊗ₜ[ℤ_[p]] t)) := by
    apply eComp.injective
    rw [LinearEquiv.apply_symm_apply, heComp_gal, LinearEquiv.apply_symm_apply]
    simp [tensorAction]
  change liftToBmax
      (TcrisHom.galAction hM.toFLModule ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))) g f)
      (eComp.symm ((1 : Bmax (p := p)) ⊗ₜ[ℤ_[p]] ρ g t)) =
    toGp g • liftToBmax f (eComp.symm ((1 : Bmax (p := p)) ⊗ₜ[ℤ_[p]] t))
  rw [hsymm]
  generalize eComp.symm ((1 : Bmax (p := p)) ⊗ₜ[ℤ_[p]] t) = z
  induction z using TensorProduct.inductionOn with
  | tmul b m =>
    simp only [gAct, TensorProduct.map_tmul, DistribSMul.toLinearMap_apply, LinearMap.id_coe,
      id_eq, liftToBmax, AlgebraTensorModule.lift_tmul, LinearMap.coe_mk, AddHom.coe_mk]
    change (toGp g • b) * Acris.toBmax (Acris.galAct (toGp g) (asAcris (f.toLinearMap m))) =
      toGp g • (b * Acris.toBmax (asAcris (f.toLinearMap m)))
    rw [Acris.toBmax_galAct, smul_mul']
  | add z₁ z₂ hz₁ hz₂ => simp only [map_add, smul_add, hz₁, hz₂]

/-- **Comparison Map `T_cris^*(M) → Hom(T, B_cris)` from `B_cris ⊗ M ≃ B_cris ⊗ T`**:
canonical `ℤ_[p]`-linear `Γ`-equivariant map sending `f ↦ (t ↦ f_{B_cris}(eComp⁻¹(1 ⊗ t)))`. -/
def IsStronglyDivisible.compToBcrisDual
    {M : @Submodule ℤ_[p] (Dcris (p := p) ρ) _ _ (Dcris.moduleCoeff (p := p) ρ)}
    (hM : IsStronglyDivisible (p := p) ρ M)
    (eComp : (Bcris (p := p) ⊗[ℤ_[p]] (hM.toFLModule).Carrier) ≃ₗ[Bcris (p := p)]
      (Bcris (p := p) ⊗[ℤ_[p]] T)) :
    TcrisHom hM.toFLModule ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))) →ₗ[ℤ_[p]]
      (T →ₗ[ℤ_[p]] Bcris (p := p)) where
  toFun f :=
    { toFun := fun t => liftToBcris f (eComp.symm ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] t))
      map_add' := fun t₁ t₂ => by rw [tmul_add, map_add, map_add]
      map_smul' := fun c t => by
        rw [tmul_smul, ← algebraMap_smul (Bcris (p := p)) c, map_smul, map_smul, algebraMap_smul]
        rfl }
  map_add' f₁ f₂ := LinearMap.ext fun t => by
    change liftToBcris (f₁ + f₂) (eComp.symm ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] t)) =
      liftToBcris f₁ (eComp.symm ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] t)) +
        liftToBcris f₂ (eComp.symm ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] t))
    generalize eComp.symm ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] t) = z
    induction z using TensorProduct.inductionOn with
    | tmul b m =>
      simp only [liftToBcris, AlgebraTensorModule.lift_tmul, LinearMap.coe_mk, AddHom.coe_mk]
      change b * algebraMap (Acris (p := p)) (Bcris (p := p))
          (asAcris (f₁.toLinearMap m) + asAcris (f₂.toLinearMap m)) =
        b * algebraMap (Acris (p := p)) (Bcris (p := p)) (asAcris (f₁.toLinearMap m)) +
          b * algebraMap (Acris (p := p)) (Bcris (p := p)) (asAcris (f₂.toLinearMap m))
      rw [map_add, mul_add]
    | add z₁ z₂ hz₁ hz₂ =>
      simp only [map_add, hz₁, hz₂]
      abel
  map_smul' c f := LinearMap.ext fun t => by
    change liftToBcris (c • f) (eComp.symm ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] t)) =
      c • liftToBcris f (eComp.symm ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] t))
    generalize eComp.symm ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] t) = z
    induction z using TensorProduct.inductionOn with
    | tmul b m =>
      simp only [liftToBcris, AlgebraTensorModule.lift_tmul, LinearMap.coe_mk, AddHom.coe_mk]
      change b * algebraMap (Acris (p := p)) (Bcris (p := p)) (c • asAcris (f.toLinearMap m)) =
        c • (b * algebraMap (Acris (p := p)) (Bcris (p := p)) (asAcris (f.toLinearMap m)))
      rw [Algebra.smul_def, map_mul,
        ← IsScalarTower.algebraMap_apply ℤ_[p] (Acris (p := p)) (Bcris (p := p)), Algebra.smul_def]
      ring
    | add z₁ z₂ hz₁ hz₂ =>
      simp only [map_add, smul_add, hz₁, hz₂]

/-- **Comparison Map `T_cris^*(M) → B_cris ⊗ L` for a Finite Free Lattice `L`**:
Given a finite free `ℤ_[p]`-lattice `L` (with basis `b : Module.Basis ι ℤ_[p] L`) and a
strongly divisible lattice `M ⊂ D_cris(L^∨)` equipped with `B_cris ⊗ M ≃ B_cris ⊗ L^∨`,
constructs the canonical `ℤ_[p]`-linear comparison map
`T_cris^*(M) →ₗ[ℤ_[p]] (B_cris ⊗[ℤ_[p]] L)`. -/
def IsStronglyDivisible.compToBcrisLattice
    {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ_[p] L)
    {ρDual : Representation ℤ_[p] Γ (Module.Dual ℤ_[p] L)}
    {M : @Submodule ℤ_[p] (Dcris (p := p) ρDual) _ _ (Dcris.moduleCoeff (p := p) ρDual)}
    (hM : IsStronglyDivisible (p := p) ρDual M)
    (eComp : (Bcris (p := p) ⊗[ℤ_[p]] (hM.toFLModule).Carrier) ≃ₗ[Bcris (p := p)]
      (Bcris (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] L)) :
    TcrisHom hM.toFLModule ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))) →ₗ[ℤ_[p]]
      (Bcris (p := p) ⊗[ℤ_[p]] L) where
  toFun f := ∑ i : ι, (hM.compToBcrisDual eComp f (b.dualBasis i)) ⊗ₜ[ℤ_[p]] b i
  map_add' f₁ f₂ := by
    simp only [map_add, LinearMap.add_apply, add_tmul, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [RingHom.id_apply, map_smul, LinearMap.smul_apply, smul_tmul', Finset.smul_sum]

end ComparisonMaps

end StronglyDivisibleDcris

end New.Congruences.FontaineLaffaille
