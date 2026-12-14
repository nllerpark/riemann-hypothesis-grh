/-
Copyright (c) 2026 Park Junhu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Park Junhu
-/
import New.Congruences.FontaineLaffaille.PrescribedLatticeRealization
import New.Congruences.FontaineLaffaille.GeneralUnramifiedFullFaithfulness

/-!
# Initial Integral Lattice Realization via Inverse Limits (Fontaine–Laffaille 1982, §8.3–8.4)

Constructs the initial integral crystalline lattice `L₀ = im(compToBcrisLattice) ⊂ V = ℚ_[p] ⊗ L`
via the inverse-limit system `T_n = T_cris^*(M₀ / p^n M₀, A_cris / p^n)` and combines it with
`PrescribedLatticeRealization.pulledBackLattice`:

1. **Finite-Level Inverse System & Exactness**:
   - Transition maps `AcrisMod.proj h : A_cris / p^n →ₐ[ℤ_[p]] A_cris / p^m` (`m ≤ n`),
     `TcrisHom.projAcrisMod`, and `TcrisHom.projModPow` with functoriality and `Γ`-equivariance.
   - Multiplication-by-`p^n` embeddings `AcrisMod.mulPow n : A_cris / p →ₗ[ℤ_[p]] A_cris / p^{n+1}`,
     `TcrisHom.mulPowAcrisMod`, and `TcrisHom.mulPowModPow`.
   - Left-exactness `0 → T_1 —(· p^n)→ T_{n+1} —π_{n+1,n}→ T_n`
     (`TcrisHom.mulPowAcrisMod_injective`, `TcrisHom.range_mulPowAcrisMod_eq_ker_proj`),
     surjectivity from right-exactness of `T_cris^*` on `0 → M/p^n → M/p^{n+1} → M/p → 0`,
     and finite-level cardinality `Nat.card T_n = p ^ (n * d)` (`TcrisHom.natCard_acrisMod_eq_pow`).

2. **Inverse-Limit Identification `T_cris^*(M, A_cris) ≃ varprojlim_n T_n` & Free Rank-`d` Structure**:
   - `Γ`-equivariant `ℤ_[p]`-linear isomorphism
     `TcrisHom.equivInvLim : T_cris^*(M, A_cris) ≃ₗ[ℤ_[p]] TcrisInvLim M` (and
     `TcrisHom.equivModPowInvLim : T_cris^*(M, A_cris) ≃ₗ[ℤ_[p]] TcrisModPowInvLim M hsat_p`)
     via `p`-adic completeness and separatedness of `A_cris`.
   - `ker (reduceAcrisToMod M n) = p^n • ⊤`, `IsAdicComplete (Ideal.span {p}) T`,
     and torsion-freeness `NoZeroSMulDivisors ℤ_[p] T`.
   - Explicit `Module.Basis (Fin d) ℤ_[p] T` (`TcrisHom.basisOfModOne` / `TcrisHom.free_of_rank_d`)
     deduced from surjectivity of `π_{n+1,n}` and `Nat.card T_1 = p^d`.

3. **Initial Integral Lattice `L₀ ⊂ V`, Explicit `AcrisIntegralLift`, and Bijectivity of `eval_{L₀}`**:
   - `IsStronglyDivisible.compToBcrisDual_frob_fixed_of_frob` (without assuming an integral lift).
   - `IsStronglyDivisible.compToV : T_cris^*(M₀, A_cris) →ₗ[ℤ_[p]] (ℚ_[p] ⊗[ℤ_[p]] L)`:
     injective and `Γ`-equivariant.
   - `IsStronglyDivisible.initialLattice`: `L₀ = im(compToV) ⊂ V`, proved `Γ`-stable, finite free
     of rank `d`, and full-rank in `V`.
   - `initialAcrisIntegralLift`: explicitly constructed `AcrisIntegralLift` on `M₀` relative to `L₀`
     (no integral comparison isomorphism is assumed), with bijective `eval_{L₀}` and
     `eval_{L₀, n}`.

4. **Combination with `PrescribedLatticeRealization.pulledBackLattice`**:
   - Combines `initialLattice` + `exists_rescaled_lattice_sandwich` + `pulledBackLattice` +
     `pulledBackAcrisIntegralLift_evalL_bijective` for prescribed-lattice recovery.

5. **Examples**:
   - Rank-1 inverse-limit identification, `Nat.card T_n = p^n`, completeness, and rank-1 basis.
   - Weight-0 rank-1 `initialLattice`, explicit `initialAcrisIntegralLift`, and bijective nonzero `eval_{L₀}`.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 400000

namespace New.Congruences.FontaineLaffaille

open New New.Period New.Lift New.Variety Submodule TensorProduct

/-! ============================================================================================
## Section 1: Finite-Level Inverse System `T_n` & Exactness `0 → T_1 → T_{n+1} → T_n → 0`
============================================================================================ -/

section FiniteLevelSystem

variable {p : ℕ} [hp : ThePrime p]

/-- View an element of `((AcrisPeriodTarget).compGroupHom toGp).Carrier` directly as `Acris`. -/
private abbrev asAcrisI {Γ : Type*} [Group Γ] [OverGp Γ p]
    (x : ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))).Carrier) : Acris (p := p) := x

/-- View an element of `((AcrisModPeriodTarget n).compGroupHom toGp).Carrier` directly as `AcrisMod n`. -/
private abbrev asAcrisModI {Γ : Type*} [Group Γ] [OverGp Γ p] (n : ℕ)
    (x : ((AcrisModPeriodTarget (p := p) n).compGroupHom (toGp (Γ := Γ))).Carrier) :
    AcrisMod (p := p) n := x

/-- `AcrisMod.mk n` is surjective. -/
private lemma AcrisMod.mk_surjective (n : ℕ) :
    Function.Surjective (AcrisMod.mk (p := p) n) :=
  Ideal.Quotient.mk_surjective

/-- Canonical `ℤ_[p]`-algebra transition projection `A_cris / p^n →ₐ[ℤ_[p]] A_cris / p^m`
for `m ≤ n`. -/
def AcrisMod.proj {m n : ℕ} (h : m ≤ n) :
    AcrisMod (p := p) n →ₐ[ℤ_[p]] AcrisMod (p := p) m :=
  Ideal.Quotient.liftₐ (Ideal.span {(p : Acris (p := p)) ^ n}) (AcrisMod.mk (p := p) m)
    (fun a ha => by
      rcases Ideal.mem_span_singleton.mp ha with ⟨c, rfl⟩
      change AcrisMod.mk (p := p) m ((p : Acris (p := p)) ^ n * c) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mem_span_singleton.mpr
          ⟨(p : Acris (p := p)) ^ (n - m) * c, by
            rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' h]⟩))

@[simp]
lemma AcrisMod.proj_mk {m n : ℕ} (h : m ≤ n) (a : Acris (p := p)) :
    AcrisMod.proj (p := p) h (AcrisMod.mk (p := p) n a) = AcrisMod.mk (p := p) m a :=
  Ideal.Quotient.lift_mk _ _ _

attribute [irreducible] AcrisMod.proj

lemma AcrisMod.proj_refl (n : ℕ) (x : AcrisMod (p := p) n) :
    AcrisMod.proj (p := p) (le_refl n) x = x := by
  obtain ⟨a, rfl⟩ := AcrisMod.mk_surjective n x
  exact AcrisMod.proj_mk (le_refl n) a

lemma AcrisMod.proj_comp {k m n : ℕ} (h₁ : k ≤ m) (h₂ : m ≤ n) (x : AcrisMod (p := p) n) :
    AcrisMod.proj (p := p) h₁ (AcrisMod.proj (p := p) h₂ x) =
      AcrisMod.proj (p := p) (h₁.trans h₂) x := by
  obtain ⟨a, rfl⟩ := AcrisMod.mk_surjective n x
  rw [AcrisMod.proj_mk, AcrisMod.proj_mk, AcrisMod.proj_mk]

lemma AcrisMod.proj_mem_fil {m n : ℕ} (h : m ≤ n) (r : ℕ) {x : AcrisMod (p := p) n}
    (hx : x ∈ AcrisMod.fil (p := p) n r) :
    AcrisMod.proj (p := p) h x ∈ AcrisMod.fil (p := p) m r := by
  obtain ⟨a, ha, rfl⟩ := AcrisMod.exists_lift_mem_pdFil n r hx
  rw [AcrisMod.proj_mk]
  exact Ideal.mem_map_of_mem _ ha

lemma AcrisMod.proj_divFrob {m n : ℕ} (h : m ≤ n) (r : ℕ) (hr : r ≤ p - 1)
    (x : (AcrisMod.fil (p := p) n r).restrictScalars ℤ_[p]) :
    AcrisMod.proj (p := p) h (AcrisMod.divFrob (p := p) n r hr x) =
      AcrisMod.divFrob (p := p) m r hr
        ⟨AcrisMod.proj (p := p) h x.1, AcrisMod.proj_mem_fil h r x.2⟩ := by
  obtain ⟨a, ha, hxa⟩ := AcrisMod.exists_lift_mem_pdFil n r x.2
  have hsub₁ : x = ⟨AcrisMod.mk (p := p) n a, Ideal.mem_map_of_mem _ ha⟩ := Subtype.ext hxa.symm
  have hsub₂ : (⟨AcrisMod.proj (p := p) h x.1, AcrisMod.proj_mem_fil h r x.2⟩ :
      (AcrisMod.fil (p := p) m r).restrictScalars ℤ_[p]) =
      ⟨AcrisMod.mk (p := p) m a, Ideal.mem_map_of_mem _ ha⟩ :=
    Subtype.ext (by dsimp only; rw [← hxa, AcrisMod.proj_mk])
  have h1 : AcrisMod.divFrob (p := p) n r hr x =
      AcrisMod.mk (p := p) n (Acris.divFrob (p := p) r hr ⟨a, ha⟩) :=
    (congrArg (AcrisMod.divFrob (p := p) n r hr) hsub₁).trans (AcrisMod.divFrob_mk n r hr ⟨a, ha⟩)
  have h2 : AcrisMod.divFrob (p := p) m r hr
        ⟨AcrisMod.proj (p := p) h x.1, AcrisMod.proj_mem_fil h r x.2⟩ =
      AcrisMod.mk (p := p) m (Acris.divFrob (p := p) r hr ⟨a, ha⟩) :=
    (congrArg (AcrisMod.divFrob (p := p) m r hr) hsub₂).trans (AcrisMod.divFrob_mk m r hr ⟨a, ha⟩)
  exact (congrArg (AcrisMod.proj (p := p) h) h1).trans
    ((AcrisMod.proj_mk h _).trans h2.symm)

lemma AcrisMod.proj_galAct {m n : ℕ} (h : m ≤ n) (g : Gp p) (x : AcrisMod (p := p) n) :
    AcrisMod.proj (p := p) h (AcrisMod.galAct (p := p) n g x) =
      AcrisMod.galAct (p := p) m g (AcrisMod.proj (p := p) h x) := by
  obtain ⟨a, rfl⟩ := AcrisMod.mk_surjective n x
  rw [AcrisMod.galAct_mk, AcrisMod.proj_mk, AcrisMod.proj_mk, AcrisMod.galAct_mk]

/-- Multiplication by `p^n` map `A_cris / p →ₗ[ℤ_[p]] A_cris / p^{n+1}`, sending
`mk 1 a ↦ mk (n + 1) (p^n * a)`. -/
def AcrisMod.mulPow (n : ℕ) : AcrisMod (p := p) 1 →ₗ[ℤ_[p]] AcrisMod (p := p) (n + 1) :=
  Submodule.liftQ (Ideal.span {(p : Acris (p := p)) ^ 1} |>.restrictScalars ℤ_[p])
    ((AcrisMod.mk (p := p) (n + 1)).toLinearMap.comp
      (Algebra.lsmul ℤ_[p] ℤ_[p] (Acris (p := p)) ((p : ℤ_[p]) ^ n)))
    (by
      intro a ha
      rcases Ideal.mem_span_singleton.mp ha with ⟨c, rfl⟩
      rw [LinearMap.mem_ker, LinearMap.comp_apply]
      change AcrisMod.mk (p := p) (n + 1) (((p : ℤ_[p]) ^ n) • ((p : Acris (p := p)) ^ 1 * c)) = 0
      rw [Algebra.smul_def, map_pow, map_natCast, pow_one]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mem_span_singleton.mpr ⟨c, by rw [pow_succ, mul_assoc]⟩))

@[simp]
lemma AcrisMod.mulPow_mk (n : ℕ) (a : Acris (p := p)) :
    AcrisMod.mulPow (p := p) n (AcrisMod.mk (p := p) 1 a) =
      AcrisMod.mk (p := p) (n + 1) ((p : Acris (p := p)) ^ n * a) := by
  change AcrisMod.mk (p := p) (n + 1) (((p : ℤ_[p]) ^ n) • a) = _
  rw [Algebra.smul_def, map_pow, map_natCast]

attribute [irreducible] AcrisMod.mulPow

lemma AcrisMod.mulPow_injective (n : ℕ) :
    Function.Injective (AcrisMod.mulPow (p := p) n) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨a, rfl⟩ := AcrisMod.mk_surjective 1 x
  have h1 : AcrisMod.mk (p := p) (n + 1) ((p : Acris (p := p)) ^ n * a) = 0 := by
    rwa [← AcrisMod.mulPow_mk]
  rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h1) with ⟨c, hc⟩
  have hmul : (p : Acris (p := p)) ^ n * a = (p : Acris (p := p)) ^ n * ((p : Acris (p := p)) * c) := by
    rw [hc, pow_succ, mul_assoc]
  have ha : a = (p : Acris (p := p)) * c := Acris.p_pow_regular (p := p) n hmul
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨c, by rw [pow_one, ha]⟩)

lemma AcrisMod.mem_range_mulPow_iff_proj_eq_zero (n : ℕ) (y : AcrisMod (p := p) (n + 1)) :
    (∃ x : AcrisMod (p := p) 1, AcrisMod.mulPow (p := p) n x = y) ↔
      AcrisMod.proj (p := p) (Nat.le_succ n) y = 0 := by
  obtain ⟨b, rfl⟩ := AcrisMod.mk_surjective (n + 1) y
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨a, rfl⟩ := AcrisMod.mk_surjective 1 x
    rw [← hx, AcrisMod.mulPow_mk, AcrisMod.proj_mk]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨a, rfl⟩)
  · intro hy
    rw [AcrisMod.proj_mk] at hy
    rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hy) with ⟨a, rfl⟩
    exact ⟨AcrisMod.mk (p := p) 1 a, AcrisMod.mulPow_mk n a⟩

lemma AcrisMod.mulPow_mem_fil (n r : ℕ) {x : AcrisMod (p := p) 1}
    (hx : x ∈ AcrisMod.fil (p := p) 1 r) :
    AcrisMod.mulPow (p := p) n x ∈ AcrisMod.fil (p := p) (n + 1) r := by
  obtain ⟨a, ha, rfl⟩ := AcrisMod.exists_lift_mem_pdFil 1 r hx
  rw [AcrisMod.mulPow_mk]
  exact Ideal.mem_map_of_mem _ (Ideal.mul_mem_left _ _ ha)

lemma AcrisMod.mulPow_divFrob (n r : ℕ) (hr : r ≤ p - 1)
    (x : (AcrisMod.fil (p := p) 1 r).restrictScalars ℤ_[p]) :
    AcrisMod.mulPow (p := p) n (AcrisMod.divFrob (p := p) 1 r hr x) =
      AcrisMod.divFrob (p := p) (n + 1) r hr
        ⟨AcrisMod.mulPow (p := p) n x.1, AcrisMod.mulPow_mem_fil n r x.2⟩ := by
  obtain ⟨a, ha, hxa⟩ := AcrisMod.exists_lift_mem_pdFil 1 r x.2
  have hsub₁ : x = ⟨AcrisMod.mk (p := p) 1 a, Ideal.mem_map_of_mem _ ha⟩ := Subtype.ext hxa.symm
  have hsub₂ : (⟨AcrisMod.mulPow (p := p) n x.1, AcrisMod.mulPow_mem_fil n r x.2⟩ :
      (AcrisMod.fil (p := p) (n + 1) r).restrictScalars ℤ_[p]) =
      ⟨AcrisMod.mk (p := p) (n + 1) ((p : Acris (p := p)) ^ n * a),
        Ideal.mem_map_of_mem _ (Ideal.mul_mem_left _ _ ha)⟩ :=
    Subtype.ext (by dsimp only; rw [← hxa, AcrisMod.mulPow_mk])
  have h1 : AcrisMod.divFrob (p := p) 1 r hr x =
      AcrisMod.mk (p := p) 1 (Acris.divFrob (p := p) r hr ⟨a, ha⟩) :=
    (congrArg (AcrisMod.divFrob (p := p) 1 r hr) hsub₁).trans (AcrisMod.divFrob_mk 1 r hr ⟨a, ha⟩)
  have h2 : AcrisMod.divFrob (p := p) (n + 1) r hr
        ⟨AcrisMod.mulPow (p := p) n x.1, AcrisMod.mulPow_mem_fil n r x.2⟩ =
      AcrisMod.mk (p := p) (n + 1)
        (Acris.divFrob (p := p) r hr ⟨(p : Acris (p := p)) ^ n * a, Ideal.mul_mem_left _ _ ha⟩) :=
    (congrArg (AcrisMod.divFrob (p := p) (n + 1) r hr) hsub₂).trans
      (AcrisMod.divFrob_mk (n + 1) r hr ⟨(p : Acris (p := p)) ^ n * a, Ideal.mul_mem_left _ _ ha⟩)
  have hsub_pa : (⟨(p : Acris (p := p)) ^ n * a, Ideal.mul_mem_left _ _ ha⟩ : Acris.pdFil (p := p) r) =
      ((p : ℤ_[p]) ^ n) • ⟨a, ha⟩ :=
    Subtype.ext (by
      change (p : Acris (p := p)) ^ n * a = ((p : ℤ_[p]) ^ n) • a
      rw [Algebra.smul_def, map_pow, map_natCast])
  have h3 : Acris.divFrob (p := p) r hr ⟨(p : Acris (p := p)) ^ n * a, Ideal.mul_mem_left _ _ ha⟩ =
      (p : Acris (p := p)) ^ n * Acris.divFrob (p := p) r hr ⟨a, ha⟩ := by
    rw [hsub_pa, map_smul, Algebra.smul_def, map_pow, map_natCast]
  exact (congrArg (AcrisMod.mulPow (p := p) n) h1).trans
    ((AcrisMod.mulPow_mk n _).trans ((congrArg (AcrisMod.mk (p := p) (n + 1)) h3.symm).trans h2.symm))

lemma AcrisMod.mulPow_galAct (n : ℕ) (g : Gp p) (x : AcrisMod (p := p) 1) :
    AcrisMod.mulPow (p := p) n (AcrisMod.galAct (p := p) 1 g x) =
      AcrisMod.galAct (p := p) (n + 1) g (AcrisMod.mulPow (p := p) n x) := by
  obtain ⟨a, rfl⟩ := AcrisMod.mk_surjective 1 x
  rw [AcrisMod.galAct_mk, AcrisMod.mulPow_mk, AcrisMod.mulPow_mk, AcrisMod.galAct_mk]
  congr 1
  rw [map_mul, map_pow, map_natCast]

/-- `AcrisMod.mulPow n` reflects membership in `AcrisMod.fil _ r` for `r ≤ p - 1`. -/
lemma AcrisMod.mem_fil_of_mulPow_mem_fil (n r : ℕ) (hr : r ≤ p - 1)
    {x : AcrisMod (p := p) 1} (hx : AcrisMod.mulPow (p := p) n x ∈ AcrisMod.fil (p := p) (n + 1) r) :
    x ∈ AcrisMod.fil (p := p) 1 r := by
  obtain ⟨a, rfl⟩ := AcrisMod.mk_surjective 1 x
  rw [AcrisMod.mulPow_mk] at hx
  obtain ⟨y, hy_pd, hy_eq⟩ := AcrisMod.exists_lift_mem_pdFil (n + 1) r hx
  have hdiff : y - (p : Acris (p := p)) ^ n * a ∈ Ideal.span {(p : Acris (p := p)) ^ (n + 1)} :=
    Ideal.Quotient.eq.mp hy_eq
  rcases Ideal.mem_span_singleton.mp hdiff with ⟨c, hc⟩
  have hy_factor : (p : Acris (p := p)) ^ n * (a + (p : Acris (p := p)) * c) = y := by
    calc (p : Acris (p := p)) ^ n * (a + (p : Acris (p := p)) * c)
        = (p : Acris (p := p)) ^ n * a + (p : Acris (p := p)) ^ (n + 1) * c := by
            rw [mul_add, pow_succ, mul_assoc]
      _ = y := by linear_combination -hc
  have hapc : a + (p : Acris (p := p)) * c ∈ Acris.pdFil (p := p) r :=
    Acris.pdFil_p_pow_saturated (by omega) n (hy_factor.symm ▸ hy_pd)
  have hmk : AcrisMod.mk (p := p) 1 a = AcrisMod.mk (p := p) 1 (a + (p : Acris (p := p)) * c) := by
    symm
    apply Ideal.Quotient.eq.mpr
    exact Ideal.mem_span_singleton.mpr ⟨c, by rw [pow_one]; ring⟩
  rw [hmk]
  exact Ideal.mem_map_of_mem _ hapc

variable {Γ : Type*} [Group Γ] [OverGp Γ p]

/-- Transition map `π_{n, m} : T_cris^*(M, A_cris / p^n) →ₗ[ℤ_[p]] T_cris^*(M, A_cris / p^m)`
for `m ≤ n`. -/
def TcrisHom.projAcrisMod (M : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p) {m n : ℕ} (h : m ≤ n) :
    TcrisHom M ((AcrisModPeriodTarget (p := p) n).compGroupHom (toGp (Γ := Γ))) →ₗ[ℤ_[p]]
      TcrisHom M ((AcrisModPeriodTarget (p := p) m).compGroupHom (toGp (Γ := Γ))) where
  toFun f :=
    { toLinearMap :=
        { toFun := fun x => AcrisMod.proj (p := p) h (asAcrisModI n (f.toLinearMap x))
          map_add' := fun x₁ x₂ => by
            change AcrisMod.proj (p := p) h (asAcrisModI n (f.toLinearMap (x₁ + x₂))) = _
            rw [LinearMap.map_add f.toLinearMap x₁ x₂]
            exact map_add (AcrisMod.proj (p := p) h) _ _
          map_smul' := fun c x => by
            change AcrisMod.proj (p := p) h (asAcrisModI n (f.toLinearMap (c • x))) = _
            rw [LinearMap.map_smul f.toLinearMap c x]
            exact (AcrisMod.proj (p := p) h).toLinearMap.map_smul c _ }
      map_fil := fun r hr => by
        rintro _ ⟨x, hx, rfl⟩
        exact AcrisMod.proj_mem_fil h r (f.map_fil r hr ⟨x, hx, rfl⟩)
      comm_divFrob := fun r hr x => by
        have hc : asAcrisModI n (f.toLinearMap (M.divFrob r x)) =
            AcrisMod.divFrob (p := p) n r hr
              ⟨asAcrisModI n (f.toLinearMap x.1), f.map_fil r hr ⟨x.1, x.2, rfl⟩⟩ :=
          f.comm_divFrob r hr x
        exact (congrArg (AcrisMod.proj (p := p) h) hc).trans
          (AcrisMod.proj_divFrob h r hr
            ⟨asAcrisModI n (f.toLinearMap x.1), f.map_fil r hr ⟨x.1, x.2, rfl⟩⟩) }
  map_add' _ _ := TcrisHom.ext fun x =>
    map_add (AcrisMod.proj (p := p) h) (asAcrisModI n _) (asAcrisModI n _)
  map_smul' c _ := TcrisHom.ext fun x =>
    (AcrisMod.proj (p := p) h).toLinearMap.map_smul c (asAcrisModI n _)

lemma TcrisHom.projAcrisMod_refl (M : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p) (n : ℕ)
    (f : TcrisHom M ((AcrisModPeriodTarget (p := p) n).compGroupHom (toGp (Γ := Γ)))) :
    TcrisHom.projAcrisMod (p := p) (Γ := Γ) M (le_refl n) f = f :=
  TcrisHom.ext fun m => AcrisMod.proj_refl n (asAcrisModI n (f.toLinearMap m))

lemma TcrisHom.projAcrisMod_comp (M : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p)
    {k m n : ℕ} (h₁ : k ≤ m) (h₂ : m ≤ n)
    (f : TcrisHom M ((AcrisModPeriodTarget (p := p) n).compGroupHom (toGp (Γ := Γ)))) :
    TcrisHom.projAcrisMod (p := p) (Γ := Γ) M h₁
        (TcrisHom.projAcrisMod (p := p) (Γ := Γ) M h₂ f) =
      TcrisHom.projAcrisMod (p := p) (Γ := Γ) M (h₁.trans h₂) f :=
  TcrisHom.ext fun x => AcrisMod.proj_comp h₁ h₂ (asAcrisModI n (f.toLinearMap x))

lemma TcrisHom.projAcrisMod_galAct (M : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p)
    {m n : ℕ} (h : m ≤ n) (g : Γ)
    (f : TcrisHom M ((AcrisModPeriodTarget (p := p) n).compGroupHom (toGp (Γ := Γ)))) :
    TcrisHom.projAcrisMod (p := p) (Γ := Γ) M h (TcrisHom.galAction _ _ g f) =
      TcrisHom.galAction _ _ g (TcrisHom.projAcrisMod (p := p) (Γ := Γ) M h f) :=
  TcrisHom.ext fun x => AcrisMod.proj_galAct h (toGp g) (asAcrisModI n (f.toLinearMap x))

lemma TcrisHom.projAcrisMod_reduceAcrisToMod (M : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p)
    {m n : ℕ} (h : m ≤ n)
    (f : TcrisHom M ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ)))) :
    TcrisHom.projAcrisMod (p := p) (Γ := Γ) M h
        (TcrisHom.reduceAcrisToMod (p := p) (Γ := Γ) M n f) =
      TcrisHom.reduceAcrisToMod (p := p) (Γ := Γ) M m f :=
  TcrisHom.ext fun x => AcrisMod.proj_mk h (asAcrisI (f.toLinearMap x))

/-- Transition map on finite-level quotients
`π_{n, m} : T_cris^*(M / p^n M, A_cris / p^n) →ₗ[ℤ_[p]] T_cris^*(M / p^m M, A_cris / p^m)`
for `m ≤ n`, transported via `TcrisHom.modPowEquiv`. -/
def TcrisHom.projModPow (M : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p)
    (hsat_p : ∀ (i : ℕ) (x : M.Carrier), (p : ℤ_[p]) • x ∈ M.fil i → x ∈ M.fil i)
    {m n : ℕ} (h : m ≤ n) :
    TcrisHom (M.modPow hsat_p n)
        ((AcrisModPeriodTargetQuot (p := p) n).compGroupHom (toGp (Γ := Γ))) →ₗ[ℤ_[p]]
      TcrisHom (M.modPow hsat_p m)
        ((AcrisModPeriodTargetQuot (p := p) m).compGroupHom (toGp (Γ := Γ))) :=
  ((TcrisHom.modPowEquiv (p := p) (Γ := Γ) M hsat_p m).symm.toLinearMap.comp
    (TcrisHom.projAcrisMod (p := p) (Γ := Γ) M h)).comp
    (TcrisHom.modPowEquiv (p := p) (Γ := Γ) M hsat_p n).toLinearMap

lemma TcrisHom.projModPow_refl (M : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p)
    (hsat_p : ∀ (i : ℕ) (x : M.Carrier), (p : ℤ_[p]) • x ∈ M.fil i → x ∈ M.fil i) (n : ℕ)
    (f : TcrisHom (M.modPow hsat_p n)
      ((AcrisModPeriodTargetQuot (p := p) n).compGroupHom (toGp (Γ := Γ)))) :
    TcrisHom.projModPow (p := p) (Γ := Γ) M hsat_p (le_refl n) f = f := by
  simp [TcrisHom.projModPow, TcrisHom.projAcrisMod_refl]

lemma TcrisHom.projModPow_comp (M : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p)
    (hsat_p : ∀ (i : ℕ) (x : M.Carrier), (p : ℤ_[p]) • x ∈ M.fil i → x ∈ M.fil i)
    {k m n : ℕ} (h₁ : k ≤ m) (h₂ : m ≤ n)
    (f : TcrisHom (M.modPow hsat_p n)
      ((AcrisModPeriodTargetQuot (p := p) n).compGroupHom (toGp (Γ := Γ)))) :
    TcrisHom.projModPow (p := p) (Γ := Γ) M hsat_p h₁
        (TcrisHom.projModPow (p := p) (Γ := Γ) M hsat_p h₂ f) =
      TcrisHom.projModPow (p := p) (Γ := Γ) M hsat_p (h₁.trans h₂) f := by
  simp [TcrisHom.projModPow, TcrisHom.projAcrisMod_comp]

lemma TcrisHom.projModPow_galAct (M : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p)
    (hsat_p : ∀ (i : ℕ) (x : M.Carrier), (p : ℤ_[p]) • x ∈ M.fil i → x ∈ M.fil i)
    {m n : ℕ} (h : m ≤ n) (g : Γ)
    (f : TcrisHom (M.modPow hsat_p n)
      ((AcrisModPeriodTargetQuot (p := p) n).compGroupHom (toGp (Γ := Γ)))) :
    TcrisHom.projModPow (p := p) (Γ := Γ) M hsat_p h (TcrisHom.galAction _ _ g f) =
      TcrisHom.galAction _ _ g (TcrisHom.projModPow (p := p) (Γ := Γ) M hsat_p h f) := by
  apply (TcrisHom.modPowEquiv (p := p) (Γ := Γ) M hsat_p m).injective
  simp [TcrisHom.projModPow, TcrisHom.modPowEquiv_galAct, TcrisHom.projAcrisMod_galAct]

lemma TcrisHom.projModPow_reduceModPow (M : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p)
    (hsat_p : ∀ (i : ℕ) (x : M.Carrier), (p : ℤ_[p]) • x ∈ M.fil i → x ∈ M.fil i)
    {m n : ℕ} (h : m ≤ n)
    (f : TcrisHom M ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ)))) :
    TcrisHom.projModPow (p := p) (Γ := Γ) M hsat_p h
        (TcrisHom.reduceModPow (p := p) (Γ := Γ) M hsat_p n f) =
      TcrisHom.reduceModPow (p := p) (Γ := Γ) M hsat_p m f := by
  simp [TcrisHom.projModPow, TcrisHom.reduceModPow, TcrisHom.projAcrisMod_reduceAcrisToMod]

/-- Multiplication-by-`p^n` map
`T_cris^*(M, A_cris / p) →ₗ[ℤ_[p]] T_cris^*(M, A_cris / p^{n+1})`. -/
def TcrisHom.mulPowAcrisMod (M : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p) (n : ℕ) :
    TcrisHom M ((AcrisModPeriodTarget (p := p) 1).compGroupHom (toGp (Γ := Γ))) →ₗ[ℤ_[p]]
      TcrisHom M ((AcrisModPeriodTarget (p := p) (n + 1)).compGroupHom (toGp (Γ := Γ))) where
  toFun f :=
    { toLinearMap := (AcrisMod.mulPow (p := p) n).comp f.toLinearMap
      map_fil := fun r hr => by
        rintro _ ⟨x, hx, rfl⟩
        exact AcrisMod.mulPow_mem_fil n r (f.map_fil r hr ⟨x, hx, rfl⟩)
      comm_divFrob := fun r hr x => by
        have hc : asAcrisModI 1 (f.toLinearMap (M.divFrob r x)) =
            AcrisMod.divFrob (p := p) 1 r hr
              ⟨asAcrisModI 1 (f.toLinearMap x.1), f.map_fil r hr ⟨x.1, x.2, rfl⟩⟩ :=
          f.comm_divFrob r hr x
        exact (congrArg (AcrisMod.mulPow (p := p) n) hc).trans
          (AcrisMod.mulPow_divFrob n r hr
            ⟨asAcrisModI 1 (f.toLinearMap x.1), f.map_fil r hr ⟨x.1, x.2, rfl⟩⟩) }
  map_add' _ _ := TcrisHom.ext fun _ => map_add (AcrisMod.mulPow (p := p) n) _ _
  map_smul' c _ := TcrisHom.ext fun _ => map_smul (AcrisMod.mulPow (p := p) n) c _

/-- `Γ`-equivariance of `TcrisHom.mulPowAcrisMod`. -/
lemma TcrisHom.mulPowAcrisMod_galAct (M : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p) (n : ℕ) (g : Γ)
    (f : TcrisHom M ((AcrisModPeriodTarget (p := p) 1).compGroupHom (toGp (Γ := Γ)))) :
    TcrisHom.mulPowAcrisMod (p := p) (Γ := Γ) M n (TcrisHom.galAction _ _ g f) =
      TcrisHom.galAction _ _ g (TcrisHom.mulPowAcrisMod (p := p) (Γ := Γ) M n f) :=
  TcrisHom.ext fun x => AcrisMod.mulPow_galAct n (toGp g) (asAcrisModI 1 (f.toLinearMap x))

/-- **Injectivity of `T_1 —(· p^n)→ T_{n+1}`**. -/
theorem TcrisHom.mulPowAcrisMod_injective (M : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p) (n : ℕ) :
    Function.Injective (TcrisHom.mulPowAcrisMod (p := p) (Γ := Γ) M n) := by
  intro f₁ f₂ h
  ext m
  exact AcrisMod.mulPow_injective n (congrArg (fun f => asAcrisModI (n + 1) (f.toLinearMap m)) h)

/-- **Middle Exactness of `0 → T_1 —(· p^n)→ T_{n+1} —π_{n+1,n}→ T_n`**:
`im(mulPowAcrisMod M n) = ker(projAcrisMod M (Nat.le_succ n))`. -/
theorem TcrisHom.range_mulPowAcrisMod_eq_ker_proj (M : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p) (n : ℕ) :
    LinearMap.range (TcrisHom.mulPowAcrisMod (p := p) (Γ := Γ) M n) =
      LinearMap.ker (TcrisHom.projAcrisMod (p := p) (Γ := Γ) M (Nat.le_succ n)) := by
  ext f
  constructor
  · rintro ⟨g, rfl⟩
    rw [LinearMap.mem_ker]
    ext m
    exact (AcrisMod.mem_range_mulPow_iff_proj_eq_zero n _).mp ⟨_, rfl⟩
  · intro hf
    rw [LinearMap.mem_ker] at hf
    have hex : ∀ m : M.Carrier, ∃ y : AcrisMod (p := p) 1,
        AcrisMod.mulPow (p := p) n y = asAcrisModI (n + 1) (f.toLinearMap m) := by
      intro m
      exact (AcrisMod.mem_range_mulPow_iff_proj_eq_zero n _).mpr
        (congrArg (fun h => asAcrisModI n (h.toLinearMap m)) hf)
    choose gFun hgFun using hex
    let gLin : M.Carrier →ₗ[ℤ_[p]] AcrisMod (p := p) 1 :=
      { toFun := gFun
        map_add' := fun m₁ m₂ => AcrisMod.mulPow_injective n (by
          rw [map_add, hgFun, hgFun, hgFun]
          exact LinearMap.map_add f.toLinearMap m₁ m₂)
        map_smul' := fun c m => AcrisMod.mulPow_injective n (by
          rw [map_smul, hgFun, hgFun]
          exact LinearMap.map_smul f.toLinearMap c m) }
    have hg_fil : ∀ (r : ℕ) (hr : r ≤ p - 1),
        Submodule.map gLin (M.fil r) ≤ (AcrisMod.fil (p := p) 1 r).restrictScalars ℤ_[p] := by
      intro r hr
      rintro _ ⟨m, hm, rfl⟩
      apply AcrisMod.mem_fil_of_mulPow_mem_fil n r hr
      change AcrisMod.mulPow (p := p) n (gFun m) ∈ AcrisMod.fil (p := p) (n + 1) r
      rw [hgFun m]
      exact f.map_fil r hr ⟨m, hm, rfl⟩
    refine ⟨{ toLinearMap := gLin
              map_fil := hg_fil
              comm_divFrob := fun r hr m => AcrisMod.mulPow_injective n (by
                change AcrisMod.mulPow (p := p) n (gFun (M.divFrob r m)) =
                  AcrisMod.mulPow (p := p) n
                    (AcrisMod.divFrob 1 r hr ⟨gFun m.1, hg_fil r hr ⟨m.1, m.2, rfl⟩⟩)
                rw [hgFun (M.divFrob r m), AcrisMod.mulPow_divFrob]
                have hsub : (⟨AcrisMod.mulPow (p := p) n (gFun m.1),
                    AcrisMod.mulPow_mem_fil n r (hg_fil r hr ⟨m.1, m.2, rfl⟩)⟩ :
                    (AcrisMod.fil (p := p) (n + 1) r).restrictScalars ℤ_[p]) =
                    ⟨asAcrisModI (n + 1) (f.toLinearMap m.1), f.map_fil r hr ⟨m.1, m.2, rfl⟩⟩ :=
                  Subtype.ext (hgFun m.1)
                rw [hsub]
                exact f.comm_divFrob r hr m) },
      TcrisHom.ext fun m => hgFun m⟩

/-- Multiplication-by-`p^n` map on finite-level quotients
`T_cris^*(M / p M, A_cris / p) →ₗ[ℤ_[p]] T_cris^*(M / p^{n+1} M, A_cris / p^{n+1})`. -/
def TcrisHom.mulPowModPow (M : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p)
    (hsat_p : ∀ (i : ℕ) (x : M.Carrier), (p : ℤ_[p]) • x ∈ M.fil i → x ∈ M.fil i) (n : ℕ) :
    TcrisHom (M.modPow hsat_p 1)
        ((AcrisModPeriodTargetQuot (p := p) 1).compGroupHom (toGp (Γ := Γ))) →ₗ[ℤ_[p]]
      TcrisHom (M.modPow hsat_p (n + 1))
        ((AcrisModPeriodTargetQuot (p := p) (n + 1)).compGroupHom (toGp (Γ := Γ))) :=
  ((TcrisHom.modPowEquiv (p := p) (Γ := Γ) M hsat_p (n + 1)).symm.toLinearMap.comp
    (TcrisHom.mulPowAcrisMod (p := p) (Γ := Γ) M n)).comp
    (TcrisHom.modPowEquiv (p := p) (Γ := Γ) M hsat_p 1).toLinearMap

theorem TcrisHom.mulPowModPow_injective (M : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p)
    (hsat_p : ∀ (i : ℕ) (x : M.Carrier), (p : ℤ_[p]) • x ∈ M.fil i → x ∈ M.fil i) (n : ℕ) :
    Function.Injective (TcrisHom.mulPowModPow (p := p) (Γ := Γ) M hsat_p n) := by
  intro f₁ f₂ h
  apply (TcrisHom.modPowEquiv (p := p) (Γ := Γ) M hsat_p 1).injective
  apply TcrisHom.mulPowAcrisMod_injective M n
  exact (TcrisHom.modPowEquiv (p := p) (Γ := Γ) M hsat_p (n + 1)).symm.injective h

theorem TcrisHom.range_mulPowModPow_eq_ker_proj (M : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p)
    (hsat_p : ∀ (i : ℕ) (x : M.Carrier), (p : ℤ_[p]) • x ∈ M.fil i → x ∈ M.fil i) (n : ℕ) :
    LinearMap.range (TcrisHom.mulPowModPow (p := p) (Γ := Γ) M hsat_p n) =
      LinearMap.ker (TcrisHom.projModPow (p := p) (Γ := Γ) M hsat_p (Nat.le_succ n)) := by
  ext f
  simp only [LinearMap.mem_range, LinearMap.mem_ker, TcrisHom.mulPowModPow, TcrisHom.projModPow,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  constructor
  · rintro ⟨g, rfl⟩
    rw [LinearEquiv.apply_symm_apply]
    have hmem : TcrisHom.mulPowAcrisMod (p := p) (Γ := Γ) M n
        ((TcrisHom.modPowEquiv (p := p) (Γ := Γ) M hsat_p 1) g) ∈
        LinearMap.ker (TcrisHom.projAcrisMod (p := p) (Γ := Γ) M (Nat.le_succ n)) := by
      rw [← TcrisHom.range_mulPowAcrisMod_eq_ker_proj]
      exact ⟨_, rfl⟩
    rw [LinearMap.mem_ker.mp hmem, map_zero]
  · intro hf
    have h0 : TcrisHom.projAcrisMod (p := p) (Γ := Γ) M (Nat.le_succ n)
        ((TcrisHom.modPowEquiv (p := p) (Γ := Γ) M hsat_p (n + 1)) f) = 0 :=
      (TcrisHom.modPowEquiv (p := p) (Γ := Γ) M hsat_p n).symm.injective (hf.trans (map_zero _).symm)
    have hmem : (TcrisHom.modPowEquiv (p := p) (Γ := Γ) M hsat_p (n + 1)) f ∈
        LinearMap.range (TcrisHom.mulPowAcrisMod (p := p) (Γ := Γ) M n) := by
      rw [TcrisHom.range_mulPowAcrisMod_eq_ker_proj]
      exact h0
    rcases hmem with ⟨g, hg⟩
    refine ⟨(TcrisHom.modPowEquiv (p := p) (Γ := Γ) M hsat_p 1).symm g, ?_⟩
    rw [LinearEquiv.apply_symm_apply, hg, LinearEquiv.symm_apply_apply]

/-- **Subsingleton at Level 0**: `T_cris^*(M, A_cris / p^0)` is trivial (`Nat.card = 1`). -/
instance TcrisHom.subsingleton_acrisMod_zero (M : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p) :
    Subsingleton (TcrisHom M ((AcrisModPeriodTarget (p := p) 0).compGroupHom (toGp (Γ := Γ)))) := by
  refine ⟨fun f₁ f₂ => TcrisHom.ext fun m => ?_⟩
  have htop : Ideal.span {(p : Acris (p := p)) ^ 0} = ⊤ := by
    rw [pow_zero, Ideal.span_singleton_one]
  change asAcrisModI 0 (f₁.toLinearMap m) = asAcrisModI 0 (f₂.toLinearMap m)
  obtain ⟨a₁, ha₁⟩ := Ideal.Quotient.mk_surjective (asAcrisModI 0 (f₁.toLinearMap m))
  obtain ⟨a₂, ha₂⟩ := Ideal.Quotient.mk_surjective (asAcrisModI 0 (f₂.toLinearMap m))
  rw [← ha₁, ← ha₂]
  apply Ideal.Quotient.eq.mpr
  rw [htop]
  trivial

/-- Helper: cardinality multiplicativity in a short exact sequence of `AddCommGroup`s. -/
private lemma natCard_eq_mul_of_shortExact {A B C : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (i : A →+ B) (π : B →+ C)
    (hi : Function.Injective i) (hπ : Function.Surjective π)
    (hex : Set.range i = {b | π b = 0})
    [Finite A] [Finite C] :
    Finite B ∧ Nat.card B = Nat.card A * Nat.card C := by
  -- Choose a set-theoretic section `s : C → B` of `π` to build `e : A × C ≃ B`.
  choose s hs using hπ
  have hbij : Function.Bijective (fun p : A × C => i p.1 + s p.2) := by
    constructor
    · rintro ⟨a₁, c₁⟩ ⟨a₂, c₂⟩ h
      have hc : c₁ = c₂ := by
        have h1 := congrArg π h
        rw [map_add, map_add, hs, hs] at h1
        have hi1 : π (i a₁) = 0 := by
          have : i a₁ ∈ {b | π b = 0} := hex ▸ ⟨a₁, rfl⟩
          exact this
        have hi2 : π (i a₂) = 0 := by
          have : i a₂ ∈ {b | π b = 0} := hex ▸ ⟨a₂, rfl⟩
          exact this
        simpa [hi1, hi2] using h1
      subst hc
      have ha : a₁ = a₂ := hi (add_right_cancel h)
      exact Prod.ext ha rfl
    · intro b
      have h0 : π (b - s (π b)) = 0 := by rw [map_sub, hs, sub_self]
      have hmem : b - s (π b) ∈ Set.range i := by rw [hex]; exact h0
      rcases hmem with ⟨a, ha⟩
      exact ⟨(a, π b), by dsimp only; rw [ha, sub_add_cancel]⟩
  let e : (A × C) ≃ B := Equiv.ofBijective _ hbij
  have hfinB : Finite B := Finite.of_equiv (A × C) e
  refine ⟨hfinB, ?_⟩
  rw [← Nat.card_congr e, Nat.card_prod]

/-- **Finite-Level Cardinality Equality `|T_n| = p^{n * d}`** (Fontaine–Laffaille 1982, §8.3):
given surjectivity of all transition maps `π_{n+1, n} : T_{n+1} → T_n` and `|T_1| = p^d`,
every `T_n = T_cris^*(M, A_cris / p^n)` is finite of exact cardinality `p ^ (n * d)`. -/
theorem TcrisHom.natCard_acrisMod_eq_pow (M : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p) (d : ℕ)
    (hsurj : ∀ n : ℕ, Function.Surjective (TcrisHom.projAcrisMod (p := p) (Γ := Γ) M (Nat.le_succ n)))
    [hfin1 : Finite (TcrisHom M ((AcrisModPeriodTarget (p := p) 1).compGroupHom (toGp (Γ := Γ))))]
    (hcard1 : Nat.card (TcrisHom M ((AcrisModPeriodTarget (p := p) 1).compGroupHom (toGp (Γ := Γ)))) =
      p ^ d) :
    ∀ n : ℕ,
      Finite (TcrisHom M ((AcrisModPeriodTarget (p := p) n).compGroupHom (toGp (Γ := Γ)))) ∧
      Nat.card (TcrisHom M ((AcrisModPeriodTarget (p := p) n).compGroupHom (toGp (Γ := Γ)))) =
        p ^ (n * d) := by
  intro n
  induction n with
  | zero =>
    refine ⟨Finite.of_subsingleton, ?_⟩
    rw [zero_mul, pow_zero]
    exact Nat.card_unique
  | succ n ih =>
    rcases ih with ⟨hfin_n, hcard_n⟩
    have : Finite (TcrisHom M ((AcrisModPeriodTarget (p := p) n).compGroupHom (toGp (Γ := Γ)))) :=
      hfin_n
    have hex : Set.range (TcrisHom.mulPowAcrisMod (p := p) (Γ := Γ) M n).toAddMonoidHom =
        {f | (TcrisHom.projAcrisMod (p := p) (Γ := Γ) M (Nat.le_succ n)).toAddMonoidHom f = 0} := by
      ext f
      change f ∈ LinearMap.range (TcrisHom.mulPowAcrisMod (p := p) (Γ := Γ) M n) ↔
        f ∈ LinearMap.ker (TcrisHom.projAcrisMod (p := p) (Γ := Γ) M (Nat.le_succ n))
      rw [TcrisHom.range_mulPowAcrisMod_eq_ker_proj]
    obtain ⟨hfin_succ, hcard_succ⟩ := natCard_eq_mul_of_shortExact
      (TcrisHom.mulPowAcrisMod (p := p) (Γ := Γ) M n).toAddMonoidHom
      (TcrisHom.projAcrisMod (p := p) (Γ := Γ) M (Nat.le_succ n)).toAddMonoidHom
      (TcrisHom.mulPowAcrisMod_injective M n)
      (hsurj n)
      hex
    refine ⟨hfin_succ, ?_⟩
    rw [hcard_succ, hcard1, hcard_n, ← pow_add]
    congr 1
    ring

/-- **Finite-Level Cardinality Equality on Quotients `|T_cris^*(M / p^n M, A_cris / p^n)| = p^{n * d}`**. -/
theorem TcrisHom.natCard_modPow_eq_pow (M : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p)
    (hsat_p : ∀ (i : ℕ) (x : M.Carrier), (p : ℤ_[p]) • x ∈ M.fil i → x ∈ M.fil i) (d : ℕ)
    (hsurj : ∀ n : ℕ, Function.Surjective (TcrisHom.projAcrisMod (p := p) (Γ := Γ) M (Nat.le_succ n)))
    [hfin1 : Finite (TcrisHom M ((AcrisModPeriodTarget (p := p) 1).compGroupHom (toGp (Γ := Γ))))]
    (hcard1 : Nat.card (TcrisHom M ((AcrisModPeriodTarget (p := p) 1).compGroupHom (toGp (Γ := Γ)))) =
      p ^ d) (n : ℕ) :
    Finite (TcrisHom (M.modPow hsat_p n)
      ((AcrisModPeriodTargetQuot (p := p) n).compGroupHom (toGp (Γ := Γ)))) ∧
    Nat.card (TcrisHom (M.modPow hsat_p n)
      ((AcrisModPeriodTargetQuot (p := p) n).compGroupHom (toGp (Γ := Γ)))) = p ^ (n * d) := by
  obtain ⟨hfin, hcard⟩ := TcrisHom.natCard_acrisMod_eq_pow (p := p) (Γ := Γ) M d hsurj hcard1 n
  let e := TcrisHom.modPowEquiv (p := p) (Γ := Γ) M hsat_p n
  exact ⟨Finite.of_equiv _ e.symm.toEquiv, (Nat.card_congr e.toEquiv).trans hcard⟩

end FiniteLevelSystem

/-! ============================================================================================
## Section 2: Inverse-Limit Identification `T_cris^*(M, A_cris) ≃ varprojlim_n T_n` & Free Rank-`d`
============================================================================================ -/

section InverseLimitAndFreeness

variable {p : ℕ} [hp : ThePrime p] {Γ : Type*} [Group Γ] [OverGp Γ p]

/-- The inverse limit `varprojlim_n T_cris^*(M, A_cris / p^n)` as a `ℤ_[p]`-submodule of the
product over `n : ℕ`. -/
def TcrisInvLim (M : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p) :
    Submodule ℤ_[p]
      (∀ n : ℕ, TcrisHom M ((AcrisModPeriodTarget (p := p) n).compGroupHom (toGp (Γ := Γ)))) where
  carrier := { s | ∀ (m n : ℕ) (h : m ≤ n),
    TcrisHom.projAcrisMod (p := p) (Γ := Γ) M h (s n) = s m }
  add_mem' := fun {s₁ s₂} h₁ h₂ m n h => by
    change TcrisHom.projAcrisMod (p := p) (Γ := Γ) M h (s₁ n + s₂ n) = s₁ m + s₂ m
    rw [map_add, h₁ m n h, h₂ m n h]
  zero_mem' := fun m n h => by
    change TcrisHom.projAcrisMod (p := p) (Γ := Γ) M h 0 = 0
    exact map_zero _
  smul_mem' := fun c {s} hs m n h => by
    change TcrisHom.projAcrisMod (p := p) (Γ := Γ) M h (c • s n) = c • s m
    rw [map_smul, hs m n h]

/-- `Γ`-action on `TcrisInvLim M` (componentwise). -/
def TcrisInvLim.galAction (M : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p) (g : Γ) :
    TcrisInvLim (p := p) (Γ := Γ) M →ₗ[ℤ_[p]] TcrisInvLim (p := p) (Γ := Γ) M where
  toFun s :=
    ⟨fun n => TcrisHom.galAction M ((AcrisModPeriodTarget (p := p) n).compGroupHom (toGp (Γ := Γ))) g (s.1 n),
      fun m n h => by
        dsimp only
        rw [TcrisHom.projAcrisMod_galAct M h g (s.1 n), s.2 m n h]⟩
  map_add' _ _ := Subtype.ext (funext fun n => TcrisHom.ext fun _ =>
    map_add (AcrisMod.galAct (p := p) n (toGp g)) _ _)
  map_smul' c _ := Subtype.ext (funext fun n => TcrisHom.ext fun _ =>
    (AcrisMod.galAct (p := p) n (toGp g)).toLinearMap.map_smul c _)

/-- The inverse limit `varprojlim_n T_cris^*(M / p^n M, A_cris / p^n)` over the torsion quotients. -/
def TcrisModPowInvLim (M : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p)
    (hsat_p : ∀ (i : ℕ) (x : M.Carrier), (p : ℤ_[p]) • x ∈ M.fil i → x ∈ M.fil i) :
    Submodule ℤ_[p]
      (∀ n : ℕ, TcrisHom (M.modPow hsat_p n)
        ((AcrisModPeriodTargetQuot (p := p) n).compGroupHom (toGp (Γ := Γ)))) where
  carrier := { s | ∀ (m n : ℕ) (h : m ≤ n),
    TcrisHom.projModPow (p := p) (Γ := Γ) M hsat_p h (s n) = s m }
  add_mem' := fun {s₁ s₂} h₁ h₂ m n h => by
    change TcrisHom.projModPow (p := p) (Γ := Γ) M hsat_p h (s₁ n + s₂ n) = s₁ m + s₂ m
    rw [map_add, h₁ m n h, h₂ m n h]
  zero_mem' := fun m n h => by
    change TcrisHom.projModPow (p := p) (Γ := Γ) M hsat_p h 0 = 0
    exact map_zero _
  smul_mem' := fun c {s} hs m n h => by
    change TcrisHom.projModPow (p := p) (Γ := Γ) M hsat_p h (c • s n) = c • s m
    rw [map_smul, hs m n h]

/-- Canonical `ℤ_[p]`-linear isomorphism `TcrisModPowInvLim M hsat_p ≃ₗ[ℤ_[p]] TcrisInvLim M`. -/
def TcrisModPowInvLim.equivInvLim (M : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p)
    (hsat_p : ∀ (i : ℕ) (x : M.Carrier), (p : ℤ_[p]) • x ∈ M.fil i → x ∈ M.fil i) :
    TcrisModPowInvLim (p := p) (Γ := Γ) M hsat_p ≃ₗ[ℤ_[p]] TcrisInvLim (p := p) (Γ := Γ) M where
  toFun s :=
    ⟨fun n => TcrisHom.modPowEquiv (p := p) (Γ := Γ) M hsat_p n (s.1 n),
      fun m n h => by
        have h1 := congrArg (TcrisHom.modPowEquiv (p := p) (Γ := Γ) M hsat_p m) (s.2 m n h)
        simpa [TcrisHom.projModPow] using h1⟩
  invFun t :=
    ⟨fun n => (TcrisHom.modPowEquiv (p := p) (Γ := Γ) M hsat_p n).symm (t.1 n),
      fun m n h => by
        simp [TcrisHom.projModPow, t.2 m n h]⟩
  map_add' _ _ := Subtype.ext (funext fun n => map_add _ _ _)
  map_smul' c _ := Subtype.ext (funext fun n => map_smul _ c _)
  left_inv s := Subtype.ext (funext fun n => LinearEquiv.symm_apply_apply _ _)
  right_inv t := Subtype.ext (funext fun n => LinearEquiv.apply_symm_apply _ _)

/-- Canonical `ℤ_[p]`-linear map `T_cris^*(M, A_cris) →ₗ[ℤ_[p]] varprojlim_n T_cris^*(M, A_cris / p^n)`. -/
def TcrisHom.toInvLim (M : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p) :
    TcrisHom M ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))) →ₗ[ℤ_[p]]
      TcrisInvLim (p := p) (Γ := Γ) M where
  toFun f :=
    ⟨fun n => TcrisHom.reduceAcrisToMod (p := p) (Γ := Γ) M n f,
      fun _ _ h => TcrisHom.projAcrisMod_reduceAcrisToMod M h f⟩
  map_add' _ _ := Subtype.ext (funext fun n => map_add (TcrisHom.reduceAcrisToMod M n) _ _)
  map_smul' c _ := Subtype.ext (funext fun n => map_smul (TcrisHom.reduceAcrisToMod M n) c _)

lemma TcrisHom.toInvLim_galAct (M : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p) (g : Γ)
    (f : TcrisHom M ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ)))) :
    TcrisHom.toInvLim (p := p) (Γ := Γ) M (TcrisHom.galAction _ _ g f) =
      TcrisInvLim.galAction (p := p) (Γ := Γ) M g (TcrisHom.toInvLim (p := p) (Γ := Γ) M f) :=
  Subtype.ext (funext fun n => TcrisHom.ext fun m => by
    dsimp only [TcrisHom.toInvLim, TcrisInvLim.galAction, TcrisHom.reduceAcrisToMod,
      TcrisHom.galAction, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply]
    exact (AcrisMod.galAct_mk n (toGp g) (asAcrisI (f.toLinearMap m))).symm)

/-- Helper: `A_cris` is `p`-adically separated (`AcrisMod.mk n a = AcrisMod.mk n b` for all `n`
implies `a = b`). -/
lemma Acris.eq_of_mk_eq_forall {a b : Acris (p := p)}
    (h : ∀ n : ℕ, AcrisMod.mk (p := p) n a = AcrisMod.mk (p := p) n b) : a = b := by
  have hcomp : IsAdicComplete (Ideal.span {(p : Acris (p := p))}) (Acris (p := p)) :=
    (AcrisObj (p := p)).property.complete
  apply sub_eq_zero.mp
  apply hcomp.toIsHausdorff.haus'
  intro n
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow]
  exact Ideal.Quotient.eq.mp (h n)

/-- Helper: any compatible system `(x_n : AcrisMod n)` lifts uniquely to `A_cris` via
`IsAdicComplete` of `A_cris`. -/
lemma Acris.exists_of_compatible_mod (x : ∀ n : ℕ, AcrisMod (p := p) n)
    (hcompat : ∀ (m n : ℕ) (h : m ≤ n), AcrisMod.proj (p := p) h (x n) = x m) :
    ∃ a : Acris (p := p), ∀ n : ℕ, AcrisMod.mk (p := p) n a = x n := by
  have hcomp : IsAdicComplete (Ideal.span {(p : Acris (p := p))}) (Acris (p := p)) :=
    (AcrisObj (p := p)).property.complete
  choose lift hlift using fun n : ℕ => AcrisMod.mk_surjective (p := p) n (x n)
  have hcauchy : ∀ {m n : ℕ}, m ≤ n →
      lift m ≡ lift n [SMOD (Ideal.span {(p : Acris (p := p))}) ^ m • (⊤ : Submodule (Acris (p := p)) (Acris (p := p)))] := by
    intro m n hmn
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow]
    apply Ideal.Quotient.eq.mp
    have h1 : AcrisMod.mk (p := p) m (lift m) = x m := hlift m
    have h2 : AcrisMod.mk (p := p) m (lift n) = x m := by
      rw [← AcrisMod.proj_mk hmn, hlift n, hcompat m n hmn]
    exact h1.trans h2.symm
  obtain ⟨a, ha⟩ := hcomp.toIsPrecomplete.prec' lift hcauchy
  refine ⟨a, fun n => ?_⟩
  have hmem : a - lift n ∈ Ideal.span {(p : Acris (p := p)) ^ n} := by
    have h1 := ha n
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow] at h1
    have hneg : a - lift n = -(lift n - a) := by ring
    rw [hneg]
    exact Submodule.neg_mem _ h1
  exact (Ideal.Quotient.eq.mpr hmem).trans (hlift n)

/-- Helper: `Acris.pdFil r` is `p`-adically closed: if `AcrisMod.mk n a ∈ AcrisMod.fil n r` for
all `n`, then `a ∈ Acris.pdFil r`. -/
lemma Acris.mem_pdFil_of_mk_mem_fil_forall (r : ℕ) {a : Acris (p := p)}
    (h : ∀ n : ℕ, AcrisMod.mk (p := p) n a ∈ AcrisMod.fil (p := p) n r) :
    a ∈ Acris.pdFil (p := p) r := by
  rw [Acris.pdFil, Ideal.mem_iInf]
  intro n
  obtain ⟨x₀, hx₀_pd, hx₀_eq⟩ := AcrisMod.exists_lift_mem_pdFil n r (h n)
  have hdiff : a - x₀ ∈ Ideal.span {(p : Acris (p := p)) ^ n} :=
    Ideal.Quotient.eq.mp hx₀_eq.symm
  have hx₀_sup : x₀ ∈ Acris.pdFilAlg (p := p) r ⊔ Ideal.span {(p : Acris (p := p)) ^ n} :=
    (Ideal.mem_iInf.mp hx₀_pd) n
  have ha_eq : a = x₀ + (a - x₀) := by ring
  rw [ha_eq]
  exact Ideal.add_mem _ hx₀_sup (Ideal.mem_sup_right hdiff)

/-- **Inverse-Limit Identification** (Fontaine–Laffaille 1982, §8.3):
`TcrisHom.toInvLim M : T_cris^*(M, A_cris) → varprojlim_n T_cris^*(M, A_cris / p^n)`
is bijective (using `p`-adic completeness and separatedness of `A_cris`). -/
theorem TcrisHom.toInvLim_bijective (M : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p) :
    Function.Bijective (TcrisHom.toInvLim (p := p) (Γ := Γ) M) := by
  constructor
  · intro f₁ f₂ h
    ext m
    apply Acris.eq_of_mk_eq_forall
    intro n
    have hn := congrArg (fun s => asAcrisModI n ((s.1 n).toLinearMap m)) h
    exact hn
  · intro s
    have hex : ∀ m : M.Carrier, ∃ a : Acris (p := p),
        ∀ n : ℕ, AcrisMod.mk (p := p) n a = asAcrisModI n ((s.1 n).toLinearMap m) := by
      intro m
      refine Acris.exists_of_compatible_mod (fun n => asAcrisModI n ((s.1 n).toLinearMap m)) ?_
      intro k n hkn
      exact congrArg (fun f => asAcrisModI k (f.toLinearMap m)) (s.2 k n hkn)
    choose fFun hfFun using hex
    let fLin : M.Carrier →ₗ[ℤ_[p]] Acris (p := p) :=
      { toFun := fFun
        map_add' := fun m₁ m₂ => Acris.eq_of_mk_eq_forall fun n => by
          rw [hfFun (m₁ + m₂) n]
          change asAcrisModI n ((s.1 n).toLinearMap (m₁ + m₂)) =
            AcrisMod.mk (p := p) n (fFun m₁) + AcrisMod.mk (p := p) n (fFun m₂)
          rw [hfFun m₁ n, hfFun m₂ n]
          exact LinearMap.map_add (s.1 n).toLinearMap m₁ m₂
        map_smul' := fun c m => Acris.eq_of_mk_eq_forall fun n => by
          rw [hfFun (c • m) n]
          simp only [RingHom.id_apply]
          have hsm : AcrisMod.mk (p := p) n (c • fFun m) = c • AcrisMod.mk (p := p) n (fFun m) :=
            (AcrisMod.mk (p := p) n).toLinearMap.map_smul c (fFun m)
          rw [hsm, hfFun m n]
          exact LinearMap.map_smul (s.1 n).toLinearMap c m }
    have hf_fil : ∀ (r : ℕ) (hr : r ≤ p - 1),
        Submodule.map fLin (M.fil r) ≤ (Acris.pdFil (p := p) r).restrictScalars ℤ_[p] := by
      intro r hr
      rintro _ ⟨m, hm, rfl⟩
      apply Acris.mem_pdFil_of_mk_mem_fil_forall r
      intro n
      change AcrisMod.mk (p := p) n (fFun m) ∈ AcrisMod.fil (p := p) n r
      rw [hfFun m n]
      exact (s.1 n).map_fil r hr ⟨m, hm, rfl⟩
    refine ⟨{ toLinearMap := fLin
              map_fil := hf_fil
              comm_divFrob := fun r hr m => Acris.eq_of_mk_eq_forall fun n => by
                change AcrisMod.mk (p := p) n (fFun (M.divFrob r m)) =
                  AcrisMod.mk (p := p) n
                    (Acris.divFrob r hr ⟨fFun m.1, hf_fil r hr ⟨m.1, m.2, rfl⟩⟩)
                rw [hfFun (M.divFrob r m) n, ← AcrisMod.divFrob_mk]
                have hsub : (⟨AcrisMod.mk (p := p) n (fFun m.1),
                    Ideal.mem_map_of_mem _ (hf_fil r hr ⟨m.1, m.2, rfl⟩)⟩ :
                    (AcrisMod.fil (p := p) n r).restrictScalars ℤ_[p]) =
                    ⟨asAcrisModI n ((s.1 n).toLinearMap m.1),
                      (s.1 n).map_fil r hr ⟨m.1, m.2, rfl⟩⟩ :=
                  Subtype.ext (hfFun m.1 n)
                rw [hsub]
                exact (s.1 n).comm_divFrob r hr m },
      Subtype.ext (funext fun n => TcrisHom.ext fun m => hfFun m n)⟩

/-- Canonical `Γ`-equivariant `ℤ_[p]`-linear isomorphism
`T_cris^*(M, A_cris) ≃ₗ[ℤ_[p]] varprojlim_n T_cris^*(M, A_cris / p^n)`. -/
def TcrisHom.equivInvLim (M : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p) :
    TcrisHom M ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))) ≃ₗ[ℤ_[p]]
      TcrisInvLim (p := p) (Γ := Γ) M :=
  LinearEquiv.ofBijective (TcrisHom.toInvLim (p := p) (Γ := Γ) M)
    (TcrisHom.toInvLim_bijective (p := p) (Γ := Γ) M)

/-- Canonical `ℤ_[p]`-linear isomorphism
`T_cris^*(M, A_cris) ≃ₗ[ℤ_[p]] varprojlim_n T_cris^*(M / p^n M, A_cris / p^n)`. -/
def TcrisHom.equivModPowInvLim (M : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p)
    (hsat_p : ∀ (i : ℕ) (x : M.Carrier), (p : ℤ_[p]) • x ∈ M.fil i → x ∈ M.fil i) :
    TcrisHom M ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))) ≃ₗ[ℤ_[p]]
      TcrisModPowInvLim (p := p) (Γ := Γ) M hsat_p :=
  (TcrisHom.equivInvLim (p := p) (Γ := Γ) M).trans
    (TcrisModPowInvLim.equivInvLim (p := p) (Γ := Γ) M hsat_p).symm

/-- **Kernel of Mod-`p^n` Reduction**:
`ker (reduceAcrisToMod M n) = (p^n) • ⊤` for any `M : FLModule ℤ_[p] id p`. -/
theorem TcrisHom.ker_reduceAcrisToMod (M : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p) (n : ℕ) :
    LinearMap.ker (TcrisHom.reduceAcrisToMod (p := p) (Γ := Γ) M n) =
      Ideal.span {(p : ℤ_[p]) ^ n} •
        (⊤ : Submodule ℤ_[p]
          (TcrisHom M ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))))) := by
  apply le_antisymm
  · intro f hf
    rw [LinearMap.mem_ker] at hf
    have hdvd : ∀ m : M.Carrier, (p : Acris (p := p)) ^ n ∣ asAcrisI (f.toLinearMap m) := fun m =>
      Ideal.mem_span_singleton.mp
        (Ideal.Quotient.eq_zero_iff_mem.mp (congrArg (fun g => asAcrisModI n (g.toLinearMap m)) hf))
    choose q hq using hdvd
    let qLin : M.Carrier →ₗ[ℤ_[p]] Acris (p := p) :=
      { toFun := q
        map_add' := fun m₁ m₂ => Acris.p_pow_regular (p := p) n (by
          change (p : Acris (p := p)) ^ n * q (m₁ + m₂) = (p : Acris (p := p)) ^ n * (q m₁ + q m₂)
          rw [mul_add, ← hq m₁, ← hq m₂, ← hq (m₁ + m₂)]
          exact LinearMap.map_add f.toLinearMap m₁ m₂)
        map_smul' := fun c m => Acris.p_pow_regular (p := p) n (by
          change (p : Acris (p := p)) ^ n * q (c • m) = (p : Acris (p := p)) ^ n * (c • q m)
          rw [← hq (c • m), LinearMap.map_smul f.toLinearMap c m]
          change c • asAcrisI (f.toLinearMap m) = _
          rw [hq m, Algebra.smul_def, Algebra.smul_def]
          ring) }
    have hq_fil : ∀ (r : ℕ) (hr : r ≤ p - 1),
        Submodule.map qLin (M.fil r) ≤ (Acris.pdFil (p := p) r).restrictScalars ℤ_[p] := by
      intro r hr
      rintro _ ⟨m, hm, rfl⟩
      apply Acris.pdFil_p_pow_saturated (by omega) n
      change (p : Acris (p := p)) ^ n * q m ∈ Acris.pdFil (p := p) r
      rw [← hq m]
      exact f.map_fil r hr ⟨m, hm, rfl⟩
    let g : TcrisHom M ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))) :=
      { toLinearMap := qLin
        map_fil := hq_fil
        comm_divFrob := fun r hr m => Acris.p_pow_regular (p := p) n (by
          change (p : Acris (p := p)) ^ n * q (M.divFrob r m) =
            (p : Acris (p := p)) ^ n * Acris.divFrob r hr ⟨q m.1, hq_fil r hr ⟨m.1, m.2, rfl⟩⟩
          have hm_fil : asAcrisI (f.toLinearMap m.1) ∈ Acris.pdFil (p := p) r :=
            f.map_fil r hr (Submodule.mem_map_of_mem m.2)
          have hc : asAcrisI (f.toLinearMap (M.divFrob r m)) =
              Acris.divFrob (p := p) r hr ⟨asAcrisI (f.toLinearMap m.1), hm_fil⟩ :=
            f.comm_divFrob r hr m
          rw [← hq (M.divFrob r m), hc]
          have hsub : (⟨asAcrisI (f.toLinearMap m.1), hm_fil⟩ : Acris.pdFil (p := p) r) =
              ((p : ℤ_[p]) ^ n) • ⟨q m.1, hq_fil r hr ⟨m.1, m.2, rfl⟩⟩ :=
            Subtype.ext (by
              change asAcrisI (f.toLinearMap m.1) = ((p : ℤ_[p]) ^ n) • q m.1
              rw [Algebra.smul_def, map_pow, map_natCast, ← hq m.1])
          rw [hsub, map_smul, Algebra.smul_def, map_pow, map_natCast]) }
    have hfg : ((p : ℤ_[p]) ^ n) • g = f := TcrisHom.ext fun m => by
      change ((p : ℤ_[p]) ^ n) • q m = asAcrisI (f.toLinearMap m)
      rw [Algebra.smul_def, map_pow, map_natCast, ← hq m]
    rw [← hfg]
    exact Submodule.smul_mem_smul (Ideal.subset_span rfl) trivial
  · rw [Submodule.smul_le]
    intro a ha f _
    rcases Ideal.mem_span_singleton.mp ha with ⟨c, rfl⟩
    rw [LinearMap.mem_ker]
    ext m
    change AcrisMod.mk (p := p) n (((p : ℤ_[p]) ^ n * c) • asAcrisI (f.toLinearMap m)) = 0
    rw [mul_smul, Algebra.smul_def, map_pow, map_natCast, map_mul]
    have h0 : AcrisMod.mk (p := p) n ((p : Acris (p := p)) ^ n) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [h0, zero_mul]

/-- **Surjectivity of Mod-`p^n` Reduction from Surjectivity of Transition Maps**
(Mittag–Leffler / surjective inverse system). -/
theorem TcrisHom.reduceAcrisToMod_surjective_of_proj_surj
    (M : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p)
    (hsurj : ∀ k : ℕ, Function.Surjective (TcrisHom.projAcrisMod (p := p) (Γ := Γ) M (Nat.le_succ k)))
    (n : ℕ) :
    Function.Surjective (TcrisHom.reduceAcrisToMod (p := p) (Γ := Γ) M n) := by
  intro x
  -- Recursively lift `x` upwards for `k ≥ n` using `hsurj`.
  let liftUp : ∀ t : ℕ,
      TcrisHom M ((AcrisModPeriodTarget (p := p) (n + t)).compGroupHom (toGp (Γ := Γ))) :=
    Nat.rec x (fun t prev => (hsurj (n + t) prev).choose)
  have hliftUp_succ : ∀ t : ℕ,
      TcrisHom.projAcrisMod (p := p) (Γ := Γ) M (Nat.le_succ (n + t)) (liftUp (t + 1)) =
        liftUp t := fun t => (hsurj (n + t) (liftUp t)).choose_spec
  have hliftUp_le : ∀ {t₁ t₂ : ℕ} (h : t₁ ≤ t₂),
      TcrisHom.projAcrisMod (p := p) (Γ := Γ) M (Nat.add_le_add_left h n) (liftUp t₂) =
        liftUp t₁ := by
    intro t₁ t₂ h
    induction h with
    | refl => exact TcrisHom.projAcrisMod_refl M _ _
    | @step t h₁ ih =>
      rw [← ih, ← hliftUp_succ t, TcrisHom.projAcrisMod_comp]
  let seq : ∀ k : ℕ, TcrisHom M ((AcrisModPeriodTarget (p := p) k).compGroupHom (toGp (Γ := Γ))) :=
    fun k =>
      if hk : k ≤ n then TcrisHom.projAcrisMod (p := p) (Γ := Γ) M hk x
      else
        have hlt : n ≤ k := Nat.le_of_not_ge hk
        (Nat.add_sub_cancel' hlt).symm ▸ liftUp (k - n)
  have hseq_eq : ∀ (k : ℕ) (hk : n ≤ k),
      seq k = (Nat.add_sub_cancel' hk).symm ▸ liftUp (k - n) := by
    intro k hk
    by_cases hkn : k ≤ n
    · have heq : k = n := le_antisymm hkn hk
      cases heq
      simp only [seq, le_refl, ↓reduceDIte, TcrisHom.projAcrisMod_refl]
      have hcast : ∀ (t : ℕ) (ht : n + t = n), t = 0 → x = ht.symm ▸ liftUp t := by
        rintro _ ht rfl; rfl
      exact hcast (n - n) (Nat.add_sub_cancel' hk) (Nat.sub_self n)
    · simp [seq, hkn]
  have hcompat : ∀ (m k : ℕ) (h : m ≤ k),
      TcrisHom.projAcrisMod (p := p) (Γ := Γ) M h (seq k) = seq m := by
    intro m k hmk
    by_cases hkn : k ≤ n
    · have hmn : m ≤ n := hmk.trans hkn
      simp only [seq, hkn, hmn, ↓reduceDIte]
      exact TcrisHom.projAcrisMod_comp M hmk hkn x
    · have hnk : n ≤ k := Nat.le_of_not_ge hkn
      rw [hseq_eq k hnk]
      by_cases hmn : m ≤ n
      · simp only [seq, hmn, ↓reduceDIte]
        have h1 : TcrisHom.projAcrisMod (p := p) (Γ := Γ) M hnk
            ((Nat.add_sub_cancel' hnk).symm ▸ liftUp (k - n)) = x := by
          have hcast : ∀ (k' : ℕ) (hk' : n + (k - n) = k'),
              TcrisHom.projAcrisMod (p := p) (Γ := Γ) M (hk' ▸ Nat.le_add_right n (k - n))
                (hk' ▸ liftUp (k - n)) = liftUp 0 := by
            rintro _ rfl
            exact hliftUp_le (Nat.zero_le (k - n))
          exact hcast k (Nat.add_sub_cancel' hnk)
        rw [← TcrisHom.projAcrisMod_comp M hmn hnk, h1]
      · have hnm : n ≤ m := Nat.le_of_not_ge hmn
        rw [hseq_eq m hnm]
        have hcast : ∀ (m' k' : ℕ) (hm' : n + (m - n) = m') (hk' : n + (k - n) = k')
            (hmk' : m' ≤ k'),
            TcrisHom.projAcrisMod (p := p) (Γ := Γ) M hmk' (hk' ▸ liftUp (k - n)) =
              hm' ▸ liftUp (m - n) := by
          rintro _ _ rfl rfl hmk'
          exact hliftUp_le (Nat.sub_le_sub_right hmk n)
        exact hcast m k (Nat.add_sub_cancel' hnm) (Nat.add_sub_cancel' hnk) hmk
  obtain ⟨f, hf⟩ := (TcrisHom.toInvLim_bijective (p := p) (Γ := Γ) M).2 ⟨seq, hcompat⟩
  refine ⟨f, ?_⟩
  have hfn := congrArg (fun s => s.1 n) hf
  simpa [TcrisHom.toInvLim, seq, TcrisHom.projAcrisMod_refl] using hfn

/-- **`p`-Adic Completeness and Separatedness of `T_cris^*(M, A_cris)`**. -/
theorem TcrisHom.isAdicComplete (M : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p) :
    IsAdicComplete (Ideal.span {(p : ℤ_[p])})
      (TcrisHom M ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ)))) where
  haus' f hf := by
    apply (TcrisHom.toInvLim_bijective (p := p) (Γ := Γ) M).1
    rw [map_zero]
    apply Subtype.ext
    funext n
    have hfn := hf n
    rw [SModEq.zero, Ideal.span_singleton_pow, ← TcrisHom.ker_reduceAcrisToMod] at hfn
    exact hfn
  prec' seq hcauchy := by
    have hcompat : ∀ (m n : ℕ) (h : m ≤ n),
        TcrisHom.projAcrisMod (p := p) (Γ := Γ) M h
          (TcrisHom.reduceAcrisToMod (p := p) (Γ := Γ) M n (seq n)) =
        TcrisHom.reduceAcrisToMod (p := p) (Γ := Γ) M m (seq m) := by
      intro m n hmn
      rw [TcrisHom.projAcrisMod_reduceAcrisToMod]
      apply sub_eq_zero.mp
      rw [← map_sub]
      have hc := hcauchy hmn
      rw [SModEq.sub_mem, Ideal.span_singleton_pow, ← TcrisHom.ker_reduceAcrisToMod] at hc
      have hneg : seq n - seq m = -(seq m - seq n) := by abel
      rw [hneg, map_neg, LinearMap.mem_ker.mp hc, neg_zero]
    obtain ⟨f, hf⟩ := (TcrisHom.toInvLim_bijective (p := p) (Γ := Γ) M).2
      ⟨fun n => TcrisHom.reduceAcrisToMod (p := p) (Γ := Γ) M n (seq n), hcompat⟩
    refine ⟨f, fun n => ?_⟩
    rw [SModEq.sub_mem, Ideal.span_singleton_pow, ← TcrisHom.ker_reduceAcrisToMod,
      LinearMap.mem_ker, map_sub]
    have hfn : TcrisHom.reduceAcrisToMod (p := p) (Γ := Γ) M n f =
        TcrisHom.reduceAcrisToMod (p := p) (Γ := Γ) M n (seq n) :=
      congrArg (fun s => s.1 n) hf
    rw [hfn, sub_self]

/-- **`p`-Torsion-Freeness of `T_cris^*(M, A_cris)`**. -/
lemma TcrisHom.p_torsion_free (M : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p)
    {f : TcrisHom M ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ)))}
    (hf : (p : ℤ_[p]) • f = 0) : f = 0 := by
  ext m
  apply Acris.p_regular (p := p)
  have hm : (p : ℤ_[p]) • asAcrisI (f.toLinearMap m) = 0 :=
    congrArg (fun g => asAcrisI (g.toLinearMap m)) hf
  change (p : Acris (p := p)) * asAcrisI (f.toLinearMap m) = (p : Acris (p := p)) * 0
  rw [mul_zero]
  simpa [Algebra.smul_def, map_natCast] using hm

/-- **Torsion-Freeness over `ℤ_[p]`** (`NoZeroSMulDivisors ℤ_[p] (TcrisHom M Acris)`). -/
instance TcrisHom.noZeroSMulDivisors_zp (M : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p) :
    NoZeroSMulDivisors ℤ_[p]
      (TcrisHom M ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ)))) where
  eq_zero_or_eq_zero_of_smul_eq_zero := by
    intro c f hcf
    by_cases hc : c = 0
    · exact Or.inl hc
    · right
      have : Fact p.Prime := ⟨hp.out⟩
      have hu := PadicInt.unitCoeff_spec hc
      have hpu : ((p : ℤ_[p]) ^ c.valuation) • ((PadicInt.unitCoeff hc : ℤ_[p]) • f) = 0 := by
        rw [← mul_smul, mul_comm, ← hu, hcf]
      have huf : (PadicInt.unitCoeff hc : ℤ_[p]) • f = 0 := by
        have hpow : ∀ (k : ℕ)
            (g : TcrisHom M ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ)))),
            ((p : ℤ_[p]) ^ k) • g = 0 → g = 0 := by
          intro k
          induction k with
          | zero => intro g hg; simpa using hg
          | succ k ih =>
            intro g hg
            apply ih
            apply TcrisHom.p_torsion_free M
            rwa [← mul_smul, ← pow_succ']
        exact hpow _ _ hpu
      have hinv := congrArg (((PadicInt.unitCoeff hc)⁻¹ : ℤ_[p]ˣ).1 • ·) huf
      simpa [smul_smul] using hinv

/-- Helper: `p • x = 0` for every `x ∈ T_cris^*(M, A_cris / p)`. -/
private lemma TcrisHom.p_smul_acrisMod_one_eq_zero (M : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p)
    (x : TcrisHom M ((AcrisModPeriodTarget (p := p) 1).compGroupHom (toGp (Γ := Γ)))) :
    (p : ℤ_[p]) • x = 0 := by
  ext m
  change (p : ℤ_[p]) • asAcrisModI 1 (x.toLinearMap m) = 0
  rw [Algebra.smul_def, map_natCast]
  have hp0 : (p : AcrisMod (p := p) 1) = 0 := by
    have h1 : (p : AcrisMod (p := p) 1) = AcrisMod.mk (p := p) 1 (p : Acris (p := p)) :=
      (map_natCast (AcrisMod.mk (p := p) 1) p).symm
    rw [h1]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton.mpr ⟨1, by rw [pow_one, mul_one]⟩)
  rw [hp0, zero_mul]

/-- `ZMod p`-module structure on `T_cris^*(M, A_cris / p)` (via `ZMod.val`). -/
@[instance_reducible]
def TcrisHom.instModuleZModOne (M : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p) :
    Module (ZMod p)
      (TcrisHom M ((AcrisModPeriodTarget (p := p) 1).compGroupHom (toGp (Γ := Γ)))) where
  smul a x := (a.val : ℤ_[p]) • x
  one_smul x := by
    have : Fact p.Prime := ⟨hp.out⟩
    change ((1 : ZMod p).val : ℤ_[p]) • x = x
    rw [ZMod.val_one p, Nat.cast_one, one_smul]
  mul_smul a b x := by
    have : Fact p.Prime := ⟨hp.out⟩
    change ((a * b).val : ℤ_[p]) • x = (a.val : ℤ_[p]) • ((b.val : ℤ_[p]) • x)
    have hmod : (a * b).val = (a.val * b.val) % p := ZMod.val_mul a b
    have hdiv : a.val * b.val = p * ((a.val * b.val) / p) + (a * b).val := by
      rw [hmod]; exact (Nat.div_add_mod _ _).symm
    have hcast : ((a.val * b.val : ℕ) : ℤ_[p]) • x = ((a * b).val : ℤ_[p]) • x := by
      rw [hdiv, Nat.cast_add, Nat.cast_mul, add_smul, mul_smul,
        smul_comm (p : ℤ_[p]), TcrisHom.p_smul_acrisMod_one_eq_zero, smul_zero, zero_add]
    rw [← hcast, Nat.cast_mul, mul_smul]
  smul_zero a := by
    change (a.val : ℤ_[p]) • (0 : TcrisHom M _) = 0
    exact smul_zero _
  smul_add a x y := by
    change (a.val : ℤ_[p]) • (x + y) = (a.val : ℤ_[p]) • x + (a.val : ℤ_[p]) • y
    exact smul_add _ x y
  add_smul a b x := by
    have : Fact p.Prime := ⟨hp.out⟩
    change ((a + b).val : ℤ_[p]) • x = (a.val : ℤ_[p]) • x + (b.val : ℤ_[p]) • x
    have hmod : (a + b).val = (a.val + b.val) % p := ZMod.val_add a b
    have hdiv : a.val + b.val = p * ((a.val + b.val) / p) + (a + b).val := by
      rw [hmod]; exact (Nat.div_add_mod _ _).symm
    have hcast : ((a.val + b.val : ℕ) : ℤ_[p]) • x = ((a + b).val : ℤ_[p]) • x := by
      rw [hdiv, Nat.cast_add, Nat.cast_mul, add_smul, mul_smul,
        smul_comm (p : ℤ_[p]), TcrisHom.p_smul_acrisMod_one_eq_zero, smul_zero, zero_add]
    rw [← hcast, Nat.cast_add, add_smul]
  zero_smul x := by
    change ((0 : ZMod p).val : ℤ_[p]) • x = 0
    rw [ZMod.val_zero, Nat.cast_zero, zero_smul]

/-- Helper: `ℤ_[p]` is `p`-adically complete (every `p`-adic Cauchy sequence converges in `ℤ_[p]`). -/
private lemma PadicInt.exists_limit_of_cauchy_pow (S : ℕ → ℤ_[p])
    (hcauchy : ∀ {m n : ℕ}, m ≤ n → (p : ℤ_[p]) ^ m ∣ S n - S m) :
    ∃ c : ℤ_[p], ∀ k : ℕ, (p : ℤ_[p]) ^ k ∣ c - S k := by
  have : Fact p.Prime := ⟨hp.out⟩
  have hnorm_p : ‖(p : ℤ_[p])‖ = (p : ℝ)⁻¹ := by
    change ‖((p : ℤ_[p]) : ℚ_[p])‖ = (p : ℝ)⁻¹
    simp [Padic.norm_p]
  have hcauchySeq : CauchySeq S := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hp1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp.out.one_lt
    have hinv_lt : ((p : ℝ)⁻¹) < 1 := inv_lt_one_of_one_lt₀ hp1
    have hinv_nonneg : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hinv_lt
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    have hle : ‖S m - S n‖ ≤ ((p : ℝ)⁻¹) ^ N := by
      rcases le_total m n with hmn | hnm
      · rcases hcauchy (hm.trans hmn) with ⟨w₁, hw₁⟩
        rcases hcauchy hm with ⟨w₂, hw₂⟩
        have hdiff : S m - S n = (p : ℤ_[p]) ^ N * (w₂ - w₁) := by linear_combination hw₂ - hw₁
        rw [hdiff, norm_mul, norm_pow, hnorm_p]
        calc ((p : ℝ)⁻¹) ^ N * ‖w₂ - w₁‖ ≤ ((p : ℝ)⁻¹) ^ N * 1 :=
              mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (pow_nonneg hinv_nonneg N)
          _ = ((p : ℝ)⁻¹) ^ N := mul_one _
      · rcases hcauchy (hn.trans hnm) with ⟨w₁, hw₁⟩
        rcases hcauchy hn with ⟨w₂, hw₂⟩
        have hdiff : S m - S n = (p : ℤ_[p]) ^ N * (w₁ - w₂) := by linear_combination hw₁ - hw₂
        rw [hdiff, norm_mul, norm_pow, hnorm_p]
        calc ((p : ℝ)⁻¹) ^ N * ‖w₁ - w₂‖ ≤ ((p : ℝ)⁻¹) ^ N * 1 :=
              mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (pow_nonneg hinv_nonneg N)
          _ = ((p : ℝ)⁻¹) ^ N := mul_one _
    exact hle.trans_lt hN
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete hcauchySeq
  refine ⟨c, fun k => ?_⟩
  rw [Metric.tendsto_atTop] at hc
  have hpos : (0 : ℝ) < ((p : ℝ)⁻¹) ^ k := by
    have : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
    positivity
  obtain ⟨N, hN⟩ := hc (((p : ℝ)⁻¹) ^ k) hpos
  let n := max k N
  have hcn : ‖c - S n‖ < ((p : ℝ)⁻¹) ^ k := by
    rw [norm_sub_rev, ← dist_eq_norm]
    exact hN n (le_max_right k N)
  have hsn : ‖S n - S k‖ ≤ ((p : ℝ)⁻¹) ^ k := by
    rcases hcauchy (le_max_left k N) with ⟨w, hw⟩
    rw [hw, norm_mul, norm_pow, hnorm_p]
    calc ((p : ℝ)⁻¹) ^ k * ‖w‖ ≤ ((p : ℝ)⁻¹) ^ k * 1 :=
          mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (le_of_lt hpos)
      _ = ((p : ℝ)⁻¹) ^ k := mul_one _
  have hck : ‖c - S k‖ ≤ ((p : ℝ)⁻¹) ^ k := by
    have hsplit : c - S k = (c - S n) + (S n - S k) := by ring
    rw [hsplit]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (le_of_lt hcn) hsn)
  exact Ideal.mem_span_singleton.mp
    ((PadicInt.norm_le_pow_iff_mem_span_pow (c - S k) k).mp (by simpa using hck))

/-- Helper: `ℤ_[p]` is `p`-adically separated (`(∀ k, p^k ∣ c) → c = 0`). -/
private lemma PadicInt.eq_zero_of_p_pow_dvd_forall {c : ℤ_[p]}
    (h : ∀ k : ℕ, (p : ℤ_[p]) ^ k ∣ c) : c = 0 := by
  have : Fact p.Prime := ⟨hp.out⟩
  by_contra hc
  have hpos : (0 : ℝ) < ‖c‖ := norm_pos_iff.mpr hc
  have hp1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp.out.one_lt
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hpos (inv_lt_one_of_one_lt₀ hp1)
  have hle : ‖c‖ ≤ ((p : ℝ)⁻¹) ^ k := by
    simpa using (PadicInt.norm_le_pow_iff_mem_span_pow c k).mpr (Ideal.mem_span_singleton.mpr (h k))
  linarith

/-- **Explicit `ℤ_[p]`-Basis of `T_cris^*(M, A_cris)` of Rank `d`** (Fontaine–Laffaille 1982, §8.3):
given surjectivity of the transition maps `π_{n+1, n}` and a `ZMod p`-basis of `T_1` of size `d`,
lifting the basis elements to `T_cris^*(M, A_cris)` produces an explicit
`Module.Basis (Fin d) ℤ_[p] (T_cris^*(M, A_cris))`. -/
def TcrisHom.basisOfModOne (M : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p) (d : ℕ)
    (hsurj : ∀ k : ℕ, Function.Surjective (TcrisHom.projAcrisMod (p := p) (Γ := Γ) M (Nat.le_succ k)))
    (e1 : @Module.Basis (Fin d) (ZMod p)
      (TcrisHom M ((AcrisModPeriodTarget (p := p) 1).compGroupHom (toGp (Γ := Γ)))) _ _
      (TcrisHom.instModuleZModOne (p := p) (Γ := Γ) M)) :
    Module.Basis (Fin d) ℤ_[p]
      (TcrisHom M ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ)))) := by
  letI : Fact p.Prime := ⟨hp.out⟩
  letI : Module (ZMod p)
      (TcrisHom M ((AcrisModPeriodTarget (p := p) 1).compGroupHom (toGp (Γ := Γ)))) :=
    TcrisHom.instModuleZModOne (p := p) (Γ := Γ) M
  have hsurj1 := TcrisHom.reduceAcrisToMod_surjective_of_proj_surj (p := p) (Γ := Γ) M hsurj 1
  choose v hv using fun i : Fin d => hsurj1 (e1 i)
  let Φ : (Fin d → ℤ_[p]) →ₗ[ℤ_[p]]
      TcrisHom M ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))) :=
    { toFun := fun c => ∑ i : Fin d, c i • v i
      map_add' := fun c₁ c₂ => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  -- Helper: `PadicInt.toZMod a = 0 → (p : ℤ_[p]) ∣ a`.
  have hp_dvd_of_toZMod : ∀ a : ℤ_[p], PadicInt.toZMod a = 0 → (p : ℤ_[p]) ∣ a := by
    intro a ha
    by_cases ha0 : a = 0
    · rw [ha0]; exact dvd_zero _
    · have hnot_unit : ¬ IsUnit a := by
        intro hu
        have hmem : a ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
          rw [← PadicInt.ker_toZMod]; exact ha
        exact IsLocalRing.notMem_maximalIdeal.mpr hu hmem
      have hu := PadicInt.unitCoeff_spec ha0
      have hval_ne : a.valuation ≠ 0 := by
        intro hv0
        apply hnot_unit
        rw [hu, hv0, pow_zero, mul_one]
        exact Units.isUnit _
      have hdvd : (p : ℤ_[p]) ∣ (p : ℤ_[p]) ^ a.valuation := dvd_pow_self _ hval_ne
      rw [hu]
      exact dvd_mul_of_dvd_right hdvd _
  -- Helper: `ℤ_[p] → ZMod p` reduction via `PadicInt.toZMod`.
  have hred_smul : ∀ (a : ℤ_[p])
      (x : TcrisHom M ((AcrisModPeriodTarget (p := p) 1).compGroupHom (toGp (Γ := Γ)))),
      a • x = (PadicInt.toZMod a) • x := by
    intro a x
    change a • x = ((PadicInt.toZMod a).val : ℤ_[p]) • x
    have hdiff : (p : ℤ_[p]) ∣ a - ((PadicInt.toZMod a).val : ℤ_[p]) :=
      hp_dvd_of_toZMod _ (by rw [map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self])
    rcases hdiff with ⟨w, hw⟩
    have ha : a = ((PadicInt.toZMod a).val : ℤ_[p]) + (p : ℤ_[p]) * w := by linear_combination hw
    conv_lhs => rw [ha]
    rw [add_smul, mul_smul, smul_comm (p : ℤ_[p]),
      TcrisHom.p_smul_acrisMod_one_eq_zero, smul_zero, add_zero]
  have hbij : Function.Bijective Φ := by
    constructor
    · -- Injectivity via `p`-adic descent + `PadicInt.eq_zero_of_p_pow_dvd_forall`.
      rw [injective_iff_map_eq_zero]
      intro c hc
      have hstep : ∀ c' : Fin d → ℤ_[p], Φ c' = 0 →
          ∃ c'' : Fin d → ℤ_[p], c' = (p : ℤ_[p]) • c'' ∧ Φ c'' = 0 := by
        intro c' hc'
        have hmod : ∑ i : Fin d, (PadicInt.toZMod (c' i)) • e1 i = 0 := by
          have h1 := congrArg (TcrisHom.reduceAcrisToMod (p := p) (Γ := Γ) M 1) hc'
          change TcrisHom.reduceAcrisToMod (p := p) (Γ := Γ) M 1 (∑ i : Fin d, c' i • v i) =
            TcrisHom.reduceAcrisToMod (p := p) (Γ := Γ) M 1 0 at h1
          rw [map_zero, map_sum] at h1
          simpa [hv, hred_smul] using h1
        have h0_mod : ∀ i : Fin d, PadicInt.toZMod (c' i) = 0 := fun i => by
          have hlin := (Fintype.linearIndependent_iff.mp e1.linearIndependent)
            (fun j => PadicInt.toZMod (c' j)) hmod i
          exact hlin
        have hdvd : ∀ i : Fin d, (p : ℤ_[p]) ∣ c' i := fun i =>
          hp_dvd_of_toZMod (c' i) (h0_mod i)
        choose c'' hc'' using hdvd
        have hceq : c' = (p : ℤ_[p]) • c'' := funext fun i => hc'' i
        refine ⟨c'', hceq, ?_⟩
        apply TcrisHom.p_torsion_free M
        rw [← map_smul, ← hceq, hc']
      have hpow : ∀ k : ℕ, ∃ c' : Fin d → ℤ_[p], c = ((p : ℤ_[p]) ^ k) • c' ∧ Φ c' = 0 := by
        intro k
        induction k with
        | zero => exact ⟨c, by simp, hc⟩
        | succ k ih =>
          rcases ih with ⟨c', hc'_eq, hc'_0⟩
          rcases hstep c' hc'_0 with ⟨c'', hc''_eq, hc''_0⟩
          refine ⟨c'', ?_, hc''_0⟩
          rw [hc'_eq, hc''_eq, smul_smul, pow_succ]
      funext i
      apply PadicInt.eq_zero_of_p_pow_dvd_forall
      intro k
      rcases hpow k with ⟨c', hc'_eq, _⟩
      exact ⟨c' i, congrFun hc'_eq i⟩
    · -- Surjectivity via successive approximation mod `p^k` + `p`-adic completeness of `ℤ_[p]` and `T`.
      intro f
      have happrox : ∀ r : TcrisHom M ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))),
          ∃ (a : Fin d → ℤ_[p])
            (r' : TcrisHom M ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ)))),
            r - Φ a = (p : ℤ_[p]) • r' := by
        intro r
        let coeff : Fin d → ZMod p := fun i => e1.repr (TcrisHom.reduceAcrisToMod M 1 r) i
        let a : Fin d → ℤ_[p] := fun i => ((coeff i).val : ℤ_[p])
        have hdiff_ker : r - Φ a ∈ LinearMap.ker (TcrisHom.reduceAcrisToMod (p := p) (Γ := Γ) M 1) := by
          rw [LinearMap.mem_ker, map_sub]
          have hsum : TcrisHom.reduceAcrisToMod (p := p) (Γ := Γ) M 1 (Φ a) =
              TcrisHom.reduceAcrisToMod (p := p) (Γ := Γ) M 1 r := by
            change TcrisHom.reduceAcrisToMod (p := p) (Γ := Γ) M 1 (∑ i : Fin d, a i • v i) = _
            rw [map_sum]
            conv_rhs => rw [← e1.sum_repr (TcrisHom.reduceAcrisToMod (p := p) (Γ := Γ) M 1 r)]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_smul, hv i]
            rfl
          rw [hsum, sub_self]
        rw [TcrisHom.ker_reduceAcrisToMod, pow_one] at hdiff_ker
        have hex : ∃ r', (p : ℤ_[p]) • r' = r - Φ a := by
          refine Submodule.smul_induction_on hdiff_ker ?_ ?_
          · intro s hs y _
            rcases Ideal.mem_span_singleton.mp hs with ⟨w, rfl⟩
            exact ⟨w • y, by rw [mul_comm, mul_smul, smul_comm]⟩
          · rintro _ _ ⟨y₁, rfl⟩ ⟨y₂, rfl⟩
            exact ⟨y₁ + y₂, smul_add _ y₁ y₂⟩
        rcases hex with ⟨r', hr'⟩
        exact ⟨a, r', hr'.symm⟩
      -- Recursively build `(r_k, a_k)` with `r_0 = f` and `r_k - Φ a_k = p • r_{k+1}`.
      let rem : ℕ → TcrisHom M ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))) :=
        Nat.rec f (fun _ prev => (happrox prev).choose_spec.choose)
      let aSeq : ℕ → Fin d → ℤ_[p] := fun k => (happrox (rem k)).choose
      have hrem_step : ∀ k : ℕ, rem k - Φ (aSeq k) = (p : ℤ_[p]) • rem (k + 1) :=
        fun k => (happrox (rem k)).choose_spec.choose_spec
      let partialSum : ℕ → Fin d → ℤ_[p] := fun k i =>
        ∑ j ∈ Finset.range k, (p : ℤ_[p]) ^ j * aSeq j i
      have hrem_inv : ∀ k : ℕ, f - Φ (partialSum k) = ((p : ℤ_[p]) ^ k) • rem k := by
        intro k
        induction k with
        | zero =>
          have hz : partialSum 0 = 0 := funext fun _ => by simp [partialSum]
          rw [hz, map_zero, sub_zero, pow_zero, one_smul]
          rfl
        | succ k ih =>
          have hps : partialSum (k + 1) = partialSum k + ((p : ℤ_[p]) ^ k) • aSeq k := by
            ext i
            simp [partialSum, Finset.sum_range_succ]
          rw [hps, map_add, map_smul, sub_add_eq_sub_sub, ih, ← smul_sub, hrem_step k,
            smul_smul, pow_succ]
      -- Each coordinate `k ↦ partialSum k i` is `p`-adically Cauchy in `ℤ_[p]`.
      have hlim : ∀ i : Fin d, ∃ c_i : ℤ_[p], ∀ k : ℕ, (p : ℤ_[p]) ^ k ∣ c_i - partialSum k i := by
        intro i
        apply PadicInt.exists_limit_of_cauchy_pow (fun k => partialSum k i)
        intro m n hmn
        have hsum : partialSum n i - partialSum m i =
            ∑ j ∈ Finset.Ico m n, (p : ℤ_[p]) ^ j * aSeq j i := by
          simp only [partialSum]
          have hsplit := Finset.sum_range_add_sum_Ico (fun j => (p : ℤ_[p]) ^ j * aSeq j i) hmn
          linear_combination -hsplit
        rw [hsum]
        refine Finset.dvd_sum fun j hj => ?_
        have hmj : m ≤ j := (Finset.mem_Ico.mp hj).1
        exact dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ_[p]) hmj) _
      choose c hc using hlim
      refine ⟨c, ?_⟩
      -- Show `Φ c - f = 0` via `p`-adic Hausdorffness of `T`.
      apply sub_eq_zero.mp
      apply (TcrisHom.isAdicComplete (p := p) (Γ := Γ) M).toIsHausdorff.haus'
      intro k
      rw [SModEq.zero, Ideal.span_singleton_pow, ← TcrisHom.ker_reduceAcrisToMod,
        LinearMap.mem_ker]
      have hsplit : Φ c - f = Φ (c - partialSum k) - (f - Φ (partialSum k)) := by
        rw [map_sub]; abel
      rw [hsplit, map_sub, hrem_inv k]
      have h1 : TcrisHom.reduceAcrisToMod (p := p) (Γ := Γ) M k (Φ (c - partialSum k)) = 0 := by
        choose q hq using fun i => hc i k
        have hdiff_eq : c - partialSum k = ((p : ℤ_[p]) ^ k) • q := funext fun i => hq i
        rw [hdiff_eq, map_smul]
        have hmem : ((p : ℤ_[p]) ^ k) • Φ q ∈
            LinearMap.ker (TcrisHom.reduceAcrisToMod (p := p) (Γ := Γ) M k) := by
          rw [TcrisHom.ker_reduceAcrisToMod]
          exact Submodule.smul_mem_smul (Ideal.subset_span rfl) trivial
        exact hmem
      have h2 : TcrisHom.reduceAcrisToMod (p := p) (Γ := Γ) M k (((p : ℤ_[p]) ^ k) • rem k) = 0 := by
        have hmem : ((p : ℤ_[p]) ^ k) • rem k ∈
            LinearMap.ker (TcrisHom.reduceAcrisToMod (p := p) (Γ := Γ) M k) := by
          rw [TcrisHom.ker_reduceAcrisToMod]
          exact Submodule.smul_mem_smul (Ideal.subset_span rfl) trivial
        exact hmem
      rw [h1, h2, sub_self]
  exact Module.Basis.ofEquivFun (LinearEquiv.ofBijective Φ hbij).symm

/-- **Finite Free Rank-`d` Theorem from Cardinality `|T_1| = p^d`** (Fontaine–Laffaille 1982, §8.3):
given surjectivity of `π_{n+1, n}` and `|T_1| = p^d`, `T_cris^*(M, A_cris)` admits an explicit
`ℤ_[p]`-basis of size `d` (hence is finitely generated and free of exact rank `d`). -/
def TcrisHom.basisOfCardModOne (M : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p) (d : ℕ)
    (hsurj : ∀ k : ℕ, Function.Surjective (TcrisHom.projAcrisMod (p := p) (Γ := Γ) M (Nat.le_succ k)))
    [hfin1 : Finite (TcrisHom M ((AcrisModPeriodTarget (p := p) 1).compGroupHom (toGp (Γ := Γ))))]
    (hcard1 : Nat.card (TcrisHom M ((AcrisModPeriodTarget (p := p) 1).compGroupHom (toGp (Γ := Γ)))) =
      p ^ d) :
    Module.Basis (Fin d) ℤ_[p]
      (TcrisHom M ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ)))) := by
  letI : Fact p.Prime := ⟨hp.out⟩
  letI : Module (ZMod p)
      (TcrisHom M ((AcrisModPeriodTarget (p := p) 1).compGroupHom (toGp (Γ := Γ)))) :=
    TcrisHom.instModuleZModOne (p := p) (Γ := Γ) M
  haveI : Module.Finite (ZMod p)
      (TcrisHom M ((AcrisModPeriodTarget (p := p) 1).compGroupHom (toGp (Γ := Γ)))) :=
    Module.Finite.of_finite
  have hfinrank : Module.finrank (ZMod p)
      (TcrisHom M ((AcrisModPeriodTarget (p := p) 1).compGroupHom (toGp (Γ := Γ)))) = d := by
    have hcard_eq := Module.natCard_eq_pow_finrank (K := ZMod p)
      (V := TcrisHom M ((AcrisModPeriodTarget (p := p) 1).compGroupHom (toGp (Γ := Γ))))
    rw [hcard1, Nat.card_zmod] at hcard_eq
    exact (Nat.pow_right_injective hp.out.two_le hcard_eq).symm
  let e1 : Module.Basis (Fin d) (ZMod p)
      (TcrisHom M ((AcrisModPeriodTarget (p := p) 1).compGroupHom (toGp (Γ := Γ)))) :=
    (Module.finBasis (ZMod p) _).reindex (finCongr hfinrank)
  exact TcrisHom.basisOfModOne (p := p) (Γ := Γ) M d hsurj e1

/-- **Finite-Generated & Free Rank-`d` Summary** for `T_cris^*(M, A_cris)`. -/
theorem TcrisHom.finite_free_of_cardModOne (M : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p) (d : ℕ)
    (hsurj : ∀ k : ℕ, Function.Surjective (TcrisHom.projAcrisMod (p := p) (Γ := Γ) M (Nat.le_succ k)))
    [hfin1 : Finite (TcrisHom M ((AcrisModPeriodTarget (p := p) 1).compGroupHom (toGp (Γ := Γ))))]
    (hcard1 : Nat.card (TcrisHom M ((AcrisModPeriodTarget (p := p) 1).compGroupHom (toGp (Γ := Γ)))) =
      p ^ d) :
    Module.Finite ℤ_[p]
        (TcrisHom M ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ)))) ∧
      Module.Free ℤ_[p]
        (TcrisHom M ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ)))) ∧
      Module.finrank ℤ_[p]
        (TcrisHom M ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ)))) = d := by
  let b := TcrisHom.basisOfCardModOne (p := p) (Γ := Γ) M d hsurj hcard1
  refine ⟨Module.Finite.of_basis b, Module.Free.of_basis b, ?_⟩
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin]

end InverseLimitAndFreeness

/-! ============================================================================================
## Section 3: Initial Integral Lattice `L₀ ⊂ V`, Explicit `AcrisIntegralLift`, and `eval_{L₀}`
============================================================================================ -/

section InitialLatticeConstruction

variable {p : ℕ} [hp : ThePrime p] {Γ : Type*} [Group Γ] [OverGp Γ p]

/-- **`Bcris.frob`-Invariance of `compToBcrisDual` (without assuming `AcrisIntegralLift`)**:
whenever `eComp : B_cris ⊗ M ≃ B_cris ⊗ T` is `φ`-equivariant (`eComp (1 ⊗ Φ^0 m) = (φ ⊗ id)(eComp (1 ⊗ m))`),
every coordinate `compToBcrisDual eComp f t ∈ B_cris` satisfies `Bcris.frob c = c`. -/
theorem IsStronglyDivisible.compToBcrisDual_frob_fixed_of_frob
    {T : Type*} [AddCommGroup T] [Module ℤ_[p] T]
    {ρ : Representation ℤ_[p] Γ T}
    {M : @Submodule ℤ_[p] (Dcris (p := p) ρ) _ _ (Dcris.moduleCoeff (p := p) ρ)}
    (hM : IsStronglyDivisible (p := p) ρ M)
    (eComp : (Bcris (p := p) ⊗[ℤ_[p]] (hM.toFLModule).Carrier) ≃ₗ[Bcris (p := p)]
      (Bcris (p := p) ⊗[ℤ_[p]] T))
    (heComp_frob : ∀ m : M,
      eComp ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]]
          ((hM.toFLModule).divFrob 0 ⟨m, hM.fil_zero m.1 m.2⟩)) =
        TensorProduct.map (Bcris.frob (p := p)).toLinearMap LinearMap.id
          (eComp ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] m)))
    (f : TcrisHom hM.toFLModule ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))))
    (t : T) :
    Bcris.frob (p := p) (hM.compToBcrisDual eComp f t) = hM.compToBcrisDual eComp f t := by
  let phiM : (hM.toFLModule).Carrier →ₗ[ℤ_[p]] (hM.toFLModule).Carrier :=
    { toFun := fun m => (hM.toFLModule).divFrob 0 ⟨m, hM.fil_zero m.1 m.2⟩
      map_add' := fun m₁ m₂ => (hM.toFLModule).divFrob 0 |>.map_add ⟨m₁, hM.fil_zero m₁.1 m₁.2⟩
        ⟨m₂, hM.fil_zero m₂.1 m₂.2⟩
      map_smul' := fun c m => (hM.toFLModule).divFrob 0 |>.map_smul c ⟨m, hM.fil_zero m.1 m.2⟩ }
  let frobBM : (Bcris (p := p) ⊗[ℤ_[p]] (hM.toFLModule).Carrier) →ₗ[ℤ_[p]]
      (Bcris (p := p) ⊗[ℤ_[p]] (hM.toFLModule).Carrier) :=
    TensorProduct.map (Bcris.frob (p := p)).toLinearMap phiM
  let frobBT : (Bcris (p := p) ⊗[ℤ_[p]] T) →ₗ[ℤ_[p]] (Bcris (p := p) ⊗[ℤ_[p]] T) :=
    TensorProduct.map (Bcris.frob (p := p)).toLinearMap LinearMap.id
  have heComp_eq : ∀ z : Bcris (p := p) ⊗[ℤ_[p]] (hM.toFLModule).Carrier,
      eComp (frobBM z) = frobBT (eComp z) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul c m =>
      have hcm : c ⊗ₜ[ℤ_[p]] m = c • ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] m) := by
        rw [smul_tmul', smul_eq_mul, mul_one]
      have hfm : frobBM (c ⊗ₜ[ℤ_[p]] m) =
          (Bcris.frob (p := p) c) • ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] phiM m) := by
        simp [frobBM, smul_tmul']
      rw [hfm, map_smul, hcm, map_smul]
      have hf_smul : ∀ (a : Bcris (p := p)) (w : Bcris (p := p) ⊗[ℤ_[p]] T),
          frobBT (a • w) = (Bcris.frob (p := p) a) • frobBT w := by
        intro a w
        induction w using TensorProduct.inductionOn with
        | tmul b s =>
          simp only [frobBT, smul_tmul', TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
            LinearMap.id_coe, id_eq, smul_eq_mul, map_mul]
        | add w₁ w₂ hw₁ hw₂ => simp only [smul_add, map_add, hw₁, hw₂]
      rw [hf_smul]
      change Bcris.frob c • eComp ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]]
          ((hM.toFLModule).divFrob 0 ⟨m, hM.fil_zero m.1 m.2⟩)) = _
      rw [heComp_frob m]
    | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]
  have hfixed : frobBM (eComp.symm ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] t)) =
      eComp.symm ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] t) := by
    apply eComp.injective
    rw [heComp_eq, LinearEquiv.apply_symm_apply]
    simp [frobBT]
  dsimp only [IsStronglyDivisible.compToBcrisDual, LinearMap.coe_mk, AddHom.coe_mk]
  conv_rhs => rw [← hfixed]
  generalize eComp.symm ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] t) = z
  induction z using TensorProduct.inductionOn with
  | tmul c m =>
    simp only [frobBM, TensorProduct.map_tmul, AlgHom.toLinearMap_apply]
    change Bcris.frob (c * algebraMap (Acris (p := p)) (Bcris (p := p)) (asAcrisI (f.toLinearMap m))) =
      Bcris.frob c * algebraMap (Acris (p := p)) (Bcris (p := p)) (asAcrisI (f.toLinearMap (phiM m)))
    have hphi : asAcrisI (f.toLinearMap (phiM m)) = Acris.frob (asAcrisI (f.toLinearMap m)) :=
      TcrisHom.apply_divFrob_zero hM f m
    rw [map_mul, Bcris.frob_algebraMap, hphi]
  | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]

set_option maxHeartbeats 800000 in
/-- **`B_dR^+`-Membership (`hfil0`) from Filtered `eComp`**:
for any `f ∈ T_cris^*(M, A_cris)` and `t : T`, if `eComp.symm (1 ⊗ₜ t)` (base-changed to `B_dR ⊗ M`)
lies in `Fil^0(B_dR ⊗ M) = ∑_{i ≤ p - 1} t^{-i} B_dR^+ ⊗ Fil^i M`, then
`Bcris.toBmax (compToBcrisDual eComp f t)` lies in `B_dR^+` (because `f` sends
`Fil^i M → Fil^i A_cris ⊆ t^i B_dR^+`, cancelling `t^{-i}`). -/
theorem IsStronglyDivisible.compToBcrisDual_mem_BdRPlus_of_filtered
    {T : Type*} [AddCommGroup T] [Module ℤ_[p] T]
    {ρ : Representation ℤ_[p] Γ T}
    {M : @Submodule ℤ_[p] (Dcris (p := p) ρ) _ _ (Dcris.moduleCoeff (p := p) ρ)}
    (hM : IsStronglyDivisible (p := p) ρ M)
    (eComp : (Bcris (p := p) ⊗[ℤ_[p]] (hM.toFLModule).Carrier) ≃ₗ[Bcris (p := p)]
      (Bcris (p := p) ⊗[ℤ_[p]] T))
    (f : TcrisHom hM.toFLModule ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))))
    (t : T)
    (hfilt : ∃ (k : ℕ) (idx : Fin k → ℕ) (_ : ∀ j, idx j ≤ p - 1)
      (b : Fin k → BdRPlus (p := p)) (m : ∀ j, (hM.toFLModule).fil (idx j)),
      TensorProduct.map
          ((IsScalarTower.toAlgHom ℤ_[p] (Bmax (p := p)) (BdR (p := p))).comp
            (Bcris.toBmax (p := p))).toLinearMap
          (LinearMap.id : (hM.toFLModule).Carrier →ₗ[ℤ_[p]] (hM.toFLModule).Carrier)
          (eComp.symm ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] t)) =
        ∑ j : Fin k,
          ((((tUnit (p := p) ^ (-(idx j : ℤ)) : (BdR (p := p))ˣ) : BdR (p := p)) *
            algebraMap (BdRPlus (p := p)) (BdR (p := p)) (b j)) ⊗ₜ[ℤ_[p]] (m j).1)) :
    ∃ x : BdRPlus (p := p),
      algebraMap (BdRPlus (p := p)) (BdR (p := p)) x =
        algebraMap (Bmax (p := p)) (BdR (p := p))
          (Bcris.toBmax (p := p) (hM.compToBcrisDual eComp f t)) := by
  rcases hfilt with ⟨k, idx, hidx, b, m, hsum⟩
  -- For each `j`, `Acris.toBdRPlus (f (m j))` is divisible by `tPeriod ^ (idx j)` in `BdRPlus`.
  have hdvd_t : ∀ j : Fin k, ∃ q : BdRPlus (p := p),
      Acris.toBdRPlus (p := p) (asAcrisI (f.toLinearMap (m j).1)) =
        (tPeriod (p := p) : BdRPlus (p := p)) ^ (idx j) * q := by
    intro j
    have hpd : asAcrisI (f.toLinearMap (m j).1) ∈ Acris.pdFil (p := p) (idx j) :=
      f.map_fil (idx j) (hidx j) ⟨(m j).1, (m j).2, rfl⟩
    have hidx_j := hidx j
    rw [Acris.pdFil_eq_fil (by omega : idx j ≤ p)] at hpd
    have hxi : (algebraMap (Ainf (p := p)) (BdRPlus (p := p)) (xi (p := p))) ^ (idx j) ∣
        Acris.toBdRPlus (p := p) (asAcrisI (f.toLinearMap (m j).1)) :=
      Ideal.mem_span_singleton.mp hpd
    have ht_dvd_xi : (tPeriod (p := p) : BdRPlus (p := p)) ∣
        algebraMap (Ainf (p := p)) (BdRPlus (p := p)) (xi (p := p)) :=
      (BdRPlus.associated_xi_tPeriod (p := p)).symm.dvd
    exact dvd_trans (pow_dvd_pow_of_dvd ht_dvd_xi (idx j)) hxi
  choose q hq using hdvd_t
  refine ⟨∑ j : Fin k, b j * q j, ?_⟩
  -- Compare via `liftBdR : B_dR ⊗ M →ₗ[B_dR] B_dR` extending `f`.
  let liftBdR : (BdR (p := p) ⊗[ℤ_[p]] (hM.toFLModule).Carrier) →ₗ[ℤ_[p]] BdR (p := p) :=
    TensorProduct.lift
      { toFun := fun c =>
          { toFun := fun x => c * algebraMap (BdRPlus (p := p)) (BdR (p := p))
              (Acris.toBdRPlus (p := p) (asAcrisI (f.toLinearMap x)))
            map_add' := fun x₁ x₂ => by
              have hadd : asAcrisI (f.toLinearMap (x₁ + x₂)) =
                  asAcrisI (f.toLinearMap x₁) + asAcrisI (f.toLinearMap x₂) :=
                LinearMap.map_add f.toLinearMap x₁ x₂
              rw [hadd, map_add, map_add, mul_add]
            map_smul' := fun r x => by
              have hsm : asAcrisI (f.toLinearMap (r • x)) = r • asAcrisI (f.toLinearMap x) :=
                LinearMap.map_smul f.toLinearMap r x
              rw [hsm, map_smul, Algebra.smul_def, map_mul,
                ← IsScalarTower.algebraMap_apply ℤ_[p] (BdRPlus (p := p)) (BdR (p := p)),
                Algebra.smul_def]
              simp only [RingHom.id_apply]
              ring }
        map_add' := fun c₁ c₂ => LinearMap.ext fun _ => add_mul c₁ c₂ _
        map_smul' := fun r c => LinearMap.ext fun _ => by
          change (r • c) * _ = r • (c * _)
          rw [smul_mul_assoc] }
  let liftB : (Bcris (p := p) ⊗[ℤ_[p]] (hM.toFLModule).Carrier) →ₗ[Bcris (p := p)] Bcris (p := p) :=
    AlgebraTensorModule.lift
      { toFun := fun c =>
          { toFun := fun x => c * algebraMap (Acris (p := p)) (Bcris (p := p))
              (asAcrisI (f.toLinearMap x))
            map_add' := fun x₁ x₂ => by
              have hadd : asAcrisI (f.toLinearMap (x₁ + x₂)) =
                  asAcrisI (f.toLinearMap x₁) + asAcrisI (f.toLinearMap x₂) :=
                LinearMap.map_add f.toLinearMap x₁ x₂
              rw [hadd, map_add, mul_add]
            map_smul' := fun r x => by
              have hsm : asAcrisI (f.toLinearMap (r • x)) = r • asAcrisI (f.toLinearMap x) :=
                LinearMap.map_smul f.toLinearMap r x
              rw [hsm, Algebra.smul_def, map_mul,
                ← IsScalarTower.algebraMap_apply ℤ_[p] (Acris (p := p)) (Bcris (p := p)),
                Algebra.smul_def]
              simp only [RingHom.id_apply]
              ring }
        map_add' := fun c₁ c₂ => LinearMap.ext fun _ => add_mul c₁ c₂ _
        map_smul' := fun r c => LinearMap.ext fun _ => mul_assoc r c _ }
  have hcomm_toBdR : ∀ z : Bcris (p := p) ⊗[ℤ_[p]] (hM.toFLModule).Carrier,
      liftBdR (TensorProduct.map
          ((IsScalarTower.toAlgHom ℤ_[p] (Bmax (p := p)) (BdR (p := p))).comp
            (Bcris.toBmax (p := p))).toLinearMap
          (LinearMap.id : (hM.toFLModule).Carrier →ₗ[ℤ_[p]] (hM.toFLModule).Carrier) z) =
        algebraMap (Bmax (p := p)) (BdR (p := p)) (Bcris.toBmax (p := p) (liftB z)) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul c x =>
      simp only [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
        IsScalarTower.coe_toAlgHom', LinearMap.id_coe, id_eq, liftBdR, TensorProduct.lift.tmul,
        liftB, AlgebraTensorModule.lift_tmul, LinearMap.coe_mk, AddHom.coe_mk, map_mul]
      congr 1
      rw [Bcris.toBmax_algebraMap]
      change algebraMap (BdRPlus (p := p)) (BdR (p := p))
          (algebraMap (BPlus (p := p)) (BdRPlus (p := p)) (Acris.toBPlus _)) =
        algebraMap (Bmax (p := p)) (BdR (p := p))
          (algebraMap (BPlus (p := p)) (Bmax (p := p)) (Acris.toBPlus _))
      rw [← IsScalarTower.algebraMap_apply (BPlus (p := p)) (BdRPlus (p := p)) (BdR (p := p)),
        ← IsScalarTower.algebraMap_apply (BPlus (p := p)) (Bmax (p := p)) (BdR (p := p))]
    | add z₁ z₂ hz₁ hz₂ =>
      rw [map_add, map_add, map_add, map_add, map_add, hz₁, hz₂]
  have heval : liftBdR (∑ j : Fin k,
        ((((tUnit (p := p) ^ (-(idx j : ℤ)) : (BdR (p := p))ˣ) : BdR (p := p)) *
          algebraMap (BdRPlus (p := p)) (BdR (p := p)) (b j)) ⊗ₜ[ℤ_[p]] (m j).1)) =
      algebraMap (Bmax (p := p)) (BdR (p := p))
        (Bcris.toBmax (p := p) (hM.compToBcrisDual eComp f t)) := by
    rw [← hsum]
    exact hcomm_toBdR (eComp.symm ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] t))
  rw [map_sum] at heval
  rw [← heval, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [liftBdR, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk, hq j, map_mul,
    map_pow]
  have ht_cancel : (((tUnit (p := p) ^ (-(idx j : ℤ)) : (BdR (p := p))ˣ) : BdR (p := p))) *
      (algebraMap (BdRPlus (p := p)) (BdR (p := p)) (tPeriod (p := p))) ^ (idx j) = 1 := by
    have h1 : (algebraMap (BdRPlus (p := p)) (BdR (p := p)) (tPeriod (p := p))) ^ (idx j) =
        (((tUnit (p := p) ^ (idx j : ℤ) : (BdR (p := p))ˣ) : BdR (p := p))) := by
      simp [tUnit, zpow_natCast]
    rw [h1, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
  calc algebraMap (BdRPlus (p := p)) (BdR (p := p)) (b j) *
        algebraMap (BdRPlus (p := p)) (BdR (p := p)) (q j)
      = 1 * (algebraMap (BdRPlus (p := p)) (BdR (p := p)) (b j) *
          algebraMap (BdRPlus (p := p)) (BdR (p := p)) (q j)) := (one_mul _).symm
    _ = ((((tUnit (p := p) ^ (-(idx j : ℤ)) : (BdR (p := p))ˣ) : BdR (p := p))) *
          (algebraMap (BdRPlus (p := p)) (BdR (p := p)) (tPeriod (p := p))) ^ (idx j)) *
        (algebraMap (BdRPlus (p := p)) (BdR (p := p)) (b j) *
          algebraMap (BdRPlus (p := p)) (BdR (p := p)) (q j)) := by rw [ht_cancel]
    _ = (((tUnit (p := p) ^ (-(idx j : ℤ)) : (BdR (p := p))ˣ) : BdR (p := p)) *
          algebraMap (BdRPlus (p := p)) (BdR (p := p)) (b j)) *
        ((algebraMap (BdRPlus (p := p)) (BdR (p := p)) (tPeriod (p := p))) ^ (idx j) *
          algebraMap (BdRPlus (p := p)) (BdR (p := p)) (q j)) := by ring

/-- Rational representation `ρ_V` on `V = ℚ_[p] ⊗[ℤ_[p]] L` induced by `ρ` on `L`. -/
def rationalRep {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    (ρ : Representation ℤ_[p] Γ L) : Representation ℤ_[p] Γ (ℚ_[p] ⊗[ℤ_[p]] L) where
  toFun g := TensorProduct.map (LinearMap.id : ℚ_[p] →ₗ[ℤ_[p]] ℚ_[p]) (ρ g)
  map_one' := by
    ext q ℓ
    simp
  map_mul' g₁ g₂ := by
    ext q ℓ
    simp

/-- Helper: `ℚ_[p] ⊗[ℤ_[p]] L → B_max ⊗[ℤ_[p]] L` is injective for any finite free lattice `L`. -/
private lemma toBmaxTensor_Qp_injective {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ_[p] L) :
    Function.Injective
      (TensorProduct.map
        (IsScalarTower.toAlgHom ℤ_[p] ℚ_[p] (Bmax (p := p))).toLinearMap
        (LinearMap.id : L →ₗ[ℤ_[p]] L)) := by
  let f : (ℚ_[p] ⊗[ℤ_[p]] L) →ₗ[ℤ_[p]] (Bmax (p := p) ⊗[ℤ_[p]] L) :=
    TensorProduct.map
      (IsScalarTower.toAlgHom ℤ_[p] ℚ_[p] (Bmax (p := p))).toLinearMap LinearMap.id
  rw [injective_iff_map_eq_zero]
  intro v hv
  let bQ := b.baseChange ℚ_[p]
  let bB := b.baseChange (Bmax (p := p))
  apply bQ.ext_elem
  intro i
  rw [map_zero, Finsupp.zero_apply]
  apply (algebraMap ℚ_[p] (Bmax (p := p))).injective
  rw [map_zero]
  have hcoord : bB.repr (f v) i = algebraMap ℚ_[p] (Bmax (p := p)) (bQ.repr v i) := by
    conv_lhs => rw [← bQ.sum_repr v, map_sum, map_sum]
    rw [Finsupp.finsetSum_apply]
    have hterm : ∀ j : ι, bB.repr (f (bQ.repr v j • bQ j)) i =
        if j = i then algebraMap ℚ_[p] (Bmax (p := p)) (bQ.repr v j) else 0 := by
      intro j
      have hfj : f (bQ.repr v j • bQ j) =
          (algebraMap ℚ_[p] (Bmax (p := p)) (bQ.repr v j)) • bB j := by
        rw [Module.Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        simp [f, bB, Module.Basis.baseChange_apply, smul_tmul', Algebra.smul_def]
      rw [hfj, map_smul, Finsupp.smul_apply, smul_eq_mul, bB.repr_self, Finsupp.single_apply]
      split_ifs <;> simp
    simp_rw [hterm]
    simp
  rw [← hcoord, hv, map_zero, Finsupp.zero_apply]

/-- Helper: unique `ℚ_[p]`-coordinate of `compToBcrisDual eComp f (b.dualBasis i)` in `B_max`. -/
private def compToVCoord
    {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ_[p] L)
    {ρ : Representation ℤ_[p] Γ L}
    {M₀ : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ))}
    (hM₀ : IsStronglyDivisible (p := p) (dualRep ρ) M₀)
    (eComp : (Bcris (p := p) ⊗[ℤ_[p]] (hM₀.toFLModule).Carrier) ≃ₗ[Bcris (p := p)]
      (Bcris (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] L))
    (heComp_frob : ∀ m : M₀,
      eComp ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]]
          ((hM₀.toFLModule).divFrob 0 ⟨m, hM₀.fil_zero m.1 m.2⟩)) =
        TensorProduct.map (Bcris.frob (p := p)).toLinearMap LinearMap.id
          (eComp ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] m)))
    (hfil0 : ∀ (f : TcrisHom hM₀.toFLModule ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))))
      (i : ι), ∃ x : BdRPlus (p := p),
        algebraMap (BdRPlus (p := p)) (BdR (p := p)) x =
          algebraMap (Bmax (p := p)) (BdR (p := p))
            (Bcris.toBmax (p := p) (hM₀.compToBcrisDual eComp f (b.dualBasis i))))
    (f : TcrisHom hM₀.toFLModule ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))))
    (i : ι) : ℚ_[p] :=
  let hfrob : frobEnd (Bcris.toBmax (p := p) (hM₀.compToBcrisDual eComp f (b.dualBasis i))) =
      Bcris.toBmax (p := p) (hM₀.compToBcrisDual eComp f (b.dualBasis i)) := by
    rw [← Bcris.toBmax_frob,
      hM₀.compToBcrisDual_frob_fixed_of_frob eComp heComp_frob f (b.dualBasis i)]
  (Bmax.exists_padic_eq_of_frobEnd_fixed_chartFree hfrob (hfil0 f i).choose_spec.symm).choose

private lemma compToVCoord_spec
    {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ_[p] L)
    {ρ : Representation ℤ_[p] Γ L}
    {M₀ : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ))}
    (hM₀ : IsStronglyDivisible (p := p) (dualRep ρ) M₀)
    (eComp : (Bcris (p := p) ⊗[ℤ_[p]] (hM₀.toFLModule).Carrier) ≃ₗ[Bcris (p := p)]
      (Bcris (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] L))
    (heComp_frob : ∀ m : M₀,
      eComp ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]]
          ((hM₀.toFLModule).divFrob 0 ⟨m, hM₀.fil_zero m.1 m.2⟩)) =
        TensorProduct.map (Bcris.frob (p := p)).toLinearMap LinearMap.id
          (eComp ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] m)))
    (hfil0 : ∀ (f : TcrisHom hM₀.toFLModule ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))))
      (i : ι), ∃ x : BdRPlus (p := p),
        algebraMap (BdRPlus (p := p)) (BdR (p := p)) x =
          algebraMap (Bmax (p := p)) (BdR (p := p))
            (Bcris.toBmax (p := p) (hM₀.compToBcrisDual eComp f (b.dualBasis i))))
    (f : TcrisHom hM₀.toFLModule ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))))
    (i : ι) :
    algebraMap ℚ_[p] (Bmax (p := p)) (compToVCoord (p := p) b hM₀ eComp heComp_frob hfil0 f i) =
      Bcris.toBmax (p := p) (hM₀.compToBcrisDual eComp f (b.dualBasis i)) := by
  let hfrob : frobEnd (Bcris.toBmax (p := p) (hM₀.compToBcrisDual eComp f (b.dualBasis i))) =
      Bcris.toBmax (p := p) (hM₀.compToBcrisDual eComp f (b.dualBasis i)) := by
    rw [← Bcris.toBmax_frob,
      hM₀.compToBcrisDual_frob_fixed_of_frob eComp heComp_frob f (b.dualBasis i)]
  exact (Bmax.exists_padic_eq_of_frobEnd_fixed_chartFree hfrob (hfil0 f i).choose_spec.symm).choose_spec

/-- **Canonical Rational Comparison Map `compToV : T_cris^*(M₀, A_cris) →ₗ[ℤ_[p]] (ℚ_[p] ⊗[ℤ_[p]] L)`**:
extracts the unique `ℚ_[p] ⊗ L`-element corresponding to `compToBcrisLattice b eComp f` via
`B_max^{φ = 1} ∩ B_dR^+ = ℚ_[p]` (without assuming any integral comparison isomorphism). -/
def IsStronglyDivisible.compToV
    {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ_[p] L)
    {ρ : Representation ℤ_[p] Γ L}
    {M₀ : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ))}
    (hM₀ : IsStronglyDivisible (p := p) (dualRep ρ) M₀)
    (eComp : (Bcris (p := p) ⊗[ℤ_[p]] (hM₀.toFLModule).Carrier) ≃ₗ[Bcris (p := p)]
      (Bcris (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] L))
    (heComp_frob : ∀ m : M₀,
      eComp ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]]
          ((hM₀.toFLModule).divFrob 0 ⟨m, hM₀.fil_zero m.1 m.2⟩)) =
        TensorProduct.map (Bcris.frob (p := p)).toLinearMap LinearMap.id
          (eComp ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] m)))
    (hfil0 : ∀ (f : TcrisHom hM₀.toFLModule ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))))
      (i : ι), ∃ x : BdRPlus (p := p),
        algebraMap (BdRPlus (p := p)) (BdR (p := p)) x =
          algebraMap (Bmax (p := p)) (BdR (p := p))
            (Bcris.toBmax (p := p) (hM₀.compToBcrisDual eComp f (b.dualBasis i)))) :
    TcrisHom hM₀.toFLModule ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))) →ₗ[ℤ_[p]]
      (ℚ_[p] ⊗[ℤ_[p]] L) where
  toFun f := ∑ i : ι, (compToVCoord (p := p) b hM₀ eComp heComp_frob hfil0 f i) ⊗ₜ[ℤ_[p]] b i
  map_add' f₁ f₂ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← add_tmul]
    congr 1
    apply (algebraMap ℚ_[p] (Bmax (p := p))).injective
    rw [map_add, compToVCoord_spec, compToVCoord_spec, compToVCoord_spec, map_add,
      LinearMap.add_apply, map_add]
  map_smul' c f := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [TensorProduct.smul_tmul']
    congr 1
    apply (algebraMap ℚ_[p] (Bmax (p := p))).injective
    rw [compToVCoord_spec, Algebra.smul_def, map_mul,
      ← IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Bmax (p := p)),
      compToVCoord_spec, map_smul, LinearMap.smul_apply, map_smul, Algebra.smul_def]
    simp only [RingHom.id_apply]

/-- `compToV` agrees with `compToBcrisLattice` after base-changing to `B_max ⊗ L`. -/
lemma IsStronglyDivisible.compToV_toBmax
    {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ_[p] L)
    {ρ : Representation ℤ_[p] Γ L}
    {M₀ : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ))}
    (hM₀ : IsStronglyDivisible (p := p) (dualRep ρ) M₀)
    (eComp : (Bcris (p := p) ⊗[ℤ_[p]] (hM₀.toFLModule).Carrier) ≃ₗ[Bcris (p := p)]
      (Bcris (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] L))
    (heComp_frob : ∀ m : M₀,
      eComp ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]]
          ((hM₀.toFLModule).divFrob 0 ⟨m, hM₀.fil_zero m.1 m.2⟩)) =
        TensorProduct.map (Bcris.frob (p := p)).toLinearMap LinearMap.id
          (eComp ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] m)))
    (hfil0 : ∀ (f : TcrisHom hM₀.toFLModule ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))))
      (i : ι), ∃ x : BdRPlus (p := p),
        algebraMap (BdRPlus (p := p)) (BdR (p := p)) x =
          algebraMap (Bmax (p := p)) (BdR (p := p))
            (Bcris.toBmax (p := p) (hM₀.compToBcrisDual eComp f (b.dualBasis i))))
    (f : TcrisHom hM₀.toFLModule ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ)))) :
    TensorProduct.map
        (IsScalarTower.toAlgHom ℤ_[p] ℚ_[p] (Bmax (p := p))).toLinearMap
        (LinearMap.id : L →ₗ[ℤ_[p]] L)
        (hM₀.compToV b eComp heComp_frob hfil0 f) =
      TensorProduct.map (Bcris.toBmax (p := p)).toLinearMap (LinearMap.id : L →ₗ[ℤ_[p]] L)
        (hM₀.compToBcrisLattice b eComp f) := by
  change TensorProduct.map _ _ (∑ i : ι, _ ⊗ₜ[ℤ_[p]] b i) =
    TensorProduct.map _ _ (∑ i : ι, (hM₀.compToBcrisDual eComp f (b.dualBasis i)) ⊗ₜ[ℤ_[p]] b i)
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, IsScalarTower.coe_toAlgHom',
    LinearMap.id_coe, id_eq, compToVCoord_spec]

/-- **Injectivity of `compToV`**:
follows directly from `TcrisHom.eq_zero_of_toBdRPlus_eq_zero`. -/
theorem IsStronglyDivisible.compToV_injective
    {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ_[p] L)
    {ρ : Representation ℤ_[p] Γ L}
    {M₀ : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ))}
    (hM₀ : IsStronglyDivisible (p := p) (dualRep ρ) M₀)
    (eComp : (Bcris (p := p) ⊗[ℤ_[p]] (hM₀.toFLModule).Carrier) ≃ₗ[Bcris (p := p)]
      (Bcris (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] L))
    (heComp_frob : ∀ m : M₀,
      eComp ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]]
          ((hM₀.toFLModule).divFrob 0 ⟨m, hM₀.fil_zero m.1 m.2⟩)) =
        TensorProduct.map (Bcris.frob (p := p)).toLinearMap LinearMap.id
          (eComp ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] m)))
    (hfil0 : ∀ (f : TcrisHom hM₀.toFLModule ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))))
      (i : ι), ∃ x : BdRPlus (p := p),
        algebraMap (BdRPlus (p := p)) (BdR (p := p)) x =
          algebraMap (Bmax (p := p)) (BdR (p := p))
            (Bcris.toBmax (p := p) (hM₀.compToBcrisDual eComp f (b.dualBasis i)))) :
    Function.Injective (hM₀.compToV b eComp heComp_frob hfil0) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  -- Extract `Bcris.toBmax (compToBcrisDual eComp f (b.dualBasis i)) = 0` for all `i`.
  let bQ := b.baseChange ℚ_[p]
  have hcoord0 : ∀ i : ι,
      Bcris.toBmax (p := p) (hM₀.compToBcrisDual eComp f (b.dualBasis i)) = 0 := by
    intro i
    rw [← compToVCoord_spec b hM₀ eComp heComp_frob hfil0 f i]
    have hq0 : compToVCoord (p := p) b hM₀ eComp heComp_frob hfil0 f i = 0 := by
      have hrepr := congrArg (fun v => bQ.repr v i) hf
      rw [map_zero, Finsupp.zero_apply] at hrepr
      change bQ.repr (∑ j : ι, (compToVCoord (p := p) b hM₀ eComp heComp_frob hfil0 f j) ⊗ₜ[ℤ_[p]] b j) i = 0 at hrepr
      rw [map_sum, Finsupp.finsetSum_apply] at hrepr
      have hterm : ∀ j : ι,
          bQ.repr ((compToVCoord (p := p) b hM₀ eComp heComp_frob hfil0 f j) ⊗ₜ[ℤ_[p]] b j) i =
          if j = i then compToVCoord (p := p) b hM₀ eComp heComp_frob hfil0 f j else 0 := by
        intro j
        have h1 : (compToVCoord (p := p) b hM₀ eComp heComp_frob hfil0 f j) ⊗ₜ[ℤ_[p]] b j =
            (compToVCoord (p := p) b hM₀ eComp heComp_frob hfil0 f j) • bQ j := by
          rw [Module.Basis.baseChange_apply, smul_tmul', smul_eq_mul, mul_one]
        rw [h1, map_smul, Finsupp.smul_apply, smul_eq_mul, bQ.repr_self, Finsupp.single_apply]
        split_ifs <;> simp
      simp_rw [hterm] at hrepr
      simpa using hrepr
    rw [hq0, map_zero]
  have hdual0 : ∀ φ : Module.Dual ℤ_[p] L,
      Bcris.toBmax (p := p) (hM₀.compToBcrisDual eComp f φ) = 0 := by
    intro φ
    rw [← b.dualBasis.sum_repr φ, map_sum, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul, map_smul, hcoord0 i, smul_zero]
  -- Evaluate on `eComp (1 ⊗ m)` to get `Acris.toBmax (f m) = 0`, hence `Acris.toBdRPlus (f m) = 0`.
  let liftB : (Bcris (p := p) ⊗[ℤ_[p]] (hM₀.toFLModule).Carrier) →ₗ[Bcris (p := p)] Bcris (p := p) :=
    AlgebraTensorModule.lift
      { toFun := fun c =>
          { toFun := fun m => c * algebraMap (Acris (p := p)) (Bcris (p := p)) (asAcrisI (f.toLinearMap m))
            map_add' := fun m₁ m₂ => by
              have hadd : asAcrisI (f.toLinearMap (m₁ + m₂)) =
                  asAcrisI (f.toLinearMap m₁) + asAcrisI (f.toLinearMap m₂) :=
                LinearMap.map_add f.toLinearMap m₁ m₂
              rw [hadd, map_add, mul_add]
            map_smul' := fun r m => by
              have hsm : asAcrisI (f.toLinearMap (r • m)) = r • asAcrisI (f.toLinearMap m) :=
                LinearMap.map_smul f.toLinearMap r m
              rw [hsm, Algebra.smul_def, map_mul,
                ← IsScalarTower.algebraMap_apply ℤ_[p] (Acris (p := p)) (Bcris (p := p)),
                Algebra.smul_def]
              simp only [RingHom.id_apply]
              ring }
        map_add' := fun c₁ c₂ => LinearMap.ext fun _ => add_mul c₁ c₂ _
        map_smul' := fun r c => LinearMap.ext fun _ => mul_assoc r c _ }
  have hlift_bmax : ∀ z : Bcris (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] L,
      Bcris.toBmax (p := p) (liftB (eComp.symm z)) = 0 := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul c φ =>
      have h1 : c ⊗ₜ[ℤ_[p]] φ = c • ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] φ) := by
        rw [smul_tmul', smul_eq_mul, mul_one]
      rw [h1, map_smul, map_smul, smul_eq_mul, map_mul]
      have h2 : liftB (eComp.symm ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] φ)) =
          hM₀.compToBcrisDual eComp f φ := rfl
      rw [h2, hdual0 φ, mul_zero]
    | add z₁ z₂ hz₁ hz₂ => rw [map_add, map_add, map_add, hz₁, hz₂, add_zero]
  apply TcrisHom.eq_zero_of_toBdRPlus_eq_zero f
  intro m
  have hbmax : Acris.toBmax (p := p) (asAcrisI (f.toLinearMap m)) = 0 := by
    have hm := hlift_bmax (eComp ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] m))
    rw [LinearEquiv.symm_apply_apply] at hm
    simpa [liftB, Bcris.toBmax_algebraMap_eq_toBmax] using hm
  apply IsFractionRing.injective (BdRPlus (p := p)) (BdR (p := p))
  rw [map_zero]
  change algebraMap (BdRPlus (p := p)) (BdR (p := p))
      (algebraMap (BPlus (p := p)) (BdRPlus (p := p)) (Acris.toBPlus _)) = 0
  rw [← IsScalarTower.algebraMap_apply (BPlus (p := p)) (BdRPlus (p := p)) (BdR (p := p)),
    IsScalarTower.algebraMap_apply (BPlus (p := p)) (Bmax (p := p)) (BdR (p := p))]
  change algebraMap (Bmax (p := p)) (BdR (p := p)) (Acris.toBmax (p := p) _) = 0
  rw [hbmax, map_zero]

/-- **`Γ`-Equivariance of `compToV`**:
`compToV (g • f) = (id ⊗ ρ g) (compToV f)`. -/
theorem IsStronglyDivisible.compToV_galAct
    {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ_[p] L)
    {ρ : Representation ℤ_[p] Γ L}
    {M₀ : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ))}
    (hM₀ : IsStronglyDivisible (p := p) (dualRep ρ) M₀)
    (eComp : (Bcris (p := p) ⊗[ℤ_[p]] (hM₀.toFLModule).Carrier) ≃ₗ[Bcris (p := p)]
      (Bcris (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] L))
    (heComp_gal : ∀ (g : Γ) (m : M₀),
      TensorProduct.map (Bcris.galActHom (p := p) (toGp g)).toLinearMap (dualRep ρ g)
          (eComp ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] m)) =
        eComp ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] m))
    (heComp_frob : ∀ m : M₀,
      eComp ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]]
          ((hM₀.toFLModule).divFrob 0 ⟨m, hM₀.fil_zero m.1 m.2⟩)) =
        TensorProduct.map (Bcris.frob (p := p)).toLinearMap LinearMap.id
          (eComp ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] m)))
    (hfil0 : ∀ (f : TcrisHom hM₀.toFLModule ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))))
      (i : ι), ∃ x : BdRPlus (p := p),
        algebraMap (BdRPlus (p := p)) (BdR (p := p)) x =
          algebraMap (Bmax (p := p)) (BdR (p := p))
            (Bcris.toBmax (p := p) (hM₀.compToBcrisDual eComp f (b.dualBasis i))))
    (g : Γ)
    (f : TcrisHom hM₀.toFLModule ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ)))) :
    hM₀.compToV b eComp heComp_frob hfil0
        (TcrisHom.galAction hM₀.toFLModule
          ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))) g f) =
      rationalRep (p := p) ρ g (hM₀.compToV b eComp heComp_frob hfil0 f) := by
  apply toBmaxTensor_Qp_injective (p := p) b
  rw [hM₀.compToV_toBmax b eComp heComp_frob hfil0,
    hM₀.compToBcrisLattice_galAct b eComp heComp_gal g f]
  have hcomm_Bcris : ∀ z : Bcris (p := p) ⊗[ℤ_[p]] L,
      TensorProduct.map (Bcris.toBmax (p := p)).toLinearMap (LinearMap.id : L →ₗ[ℤ_[p]] L)
          (TensorProduct.map (Bcris.galActHom (p := p) (toGp g)).toLinearMap (ρ g) z) =
        tensorAction (Bmax (p := p)) (toGp g) (ρ g)
          (TensorProduct.map (Bcris.toBmax (p := p)).toLinearMap (LinearMap.id : L →ₗ[ℤ_[p]] L) z) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul c ℓ =>
      simp only [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, LinearMap.id_coe, id_eq,
        tensorAction, DistribSMul.toLinearMap_apply, LinearMap.restrictScalars_apply]
      congr 1
      -- `Bcris.toBmax (Bcris.galActHom (toGp g) c) = toGp g • Bcris.toBmax c`.
      have hring : ((Bcris.toBmax (p := p)).comp (Bcris.galActHom (p := p) (toGp g))).toRingHom =
          ((MulSemiringAction.toRingHom (Gp p) (Bmax (p := p)) (toGp g)).comp
            (Bcris.toBmax (p := p)).toRingHom) := by
        refine IsLocalization.ringHom_ext (Submonoid.powers (Acris.tPeriod (p := p)))
          (RingHom.ext fun a => ?_)
        change Bcris.toBmax (Bcris.galActHom (toGp g) (algebraMap (Acris (p := p)) (Bcris (p := p)) a)) =
          toGp g • Bcris.toBmax (algebraMap (Acris (p := p)) (Bcris (p := p)) a)
        rw [Bcris.galActHom_algebraMap, Bcris.toBmax_algebraMap_eq_toBmax,
          Bcris.toBmax_algebraMap_eq_toBmax, Acris.toBmax_galAct]
      exact DFunLike.congr_fun hring c
    | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]
  rw [hcomm_Bcris, ← hM₀.compToV_toBmax b eComp heComp_frob hfil0]
  generalize hM₀.compToV b eComp heComp_frob hfil0 f = v
  induction v using TensorProduct.inductionOn with
  | tmul q ℓ =>
    simp only [tensorAction, rationalRep, TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
      IsScalarTower.coe_toAlgHom', LinearMap.id_coe, id_eq, DistribSMul.toLinearMap_apply,
      LinearMap.restrictScalars_apply]
    congr 1
    -- `toGp g • algebraMap ℚ_[p] Bmax q = algebraMap ℚ_[p] Bmax q` (`ℚ_[p]` is Galois-invariant).
    have hfix : toGp g • algebraMap ℚ_[p] (Bmax (p := p)) q =
        algebraMap ℚ_[p] (Bmax (p := p)) q := by
      have h1 : algebraMap ℚ_[p] (Bmax (p := p)) q =
          (algebraMap ℚ_[p] (BmaxFixed (p := p) Γ) q).1 := rfl
      rw [h1]
      exact (algebraMap ℚ_[p] (BmaxFixed (p := p) Γ) q).2 g
    exact hfix
  | add v₁ v₂ hv₁ hv₂ => simp only [map_add, hv₁, hv₂]

/-- **The Initial Integral Lattice `L₀ := im(compToV) ⊂ V = ℚ_[p] ⊗[ℤ_[p]] L`**
(Fontaine–Laffaille 1982, §8.3). -/
def IsStronglyDivisible.initialLattice
    {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ_[p] L)
    {ρ : Representation ℤ_[p] Γ L}
    {M₀ : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ))}
    (hM₀ : IsStronglyDivisible (p := p) (dualRep ρ) M₀)
    (eComp : (Bcris (p := p) ⊗[ℤ_[p]] (hM₀.toFLModule).Carrier) ≃ₗ[Bcris (p := p)]
      (Bcris (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] L))
    (heComp_frob : ∀ m : M₀,
      eComp ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]]
          ((hM₀.toFLModule).divFrob 0 ⟨m, hM₀.fil_zero m.1 m.2⟩)) =
        TensorProduct.map (Bcris.frob (p := p)).toLinearMap LinearMap.id
          (eComp ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] m)))
    (hfil0 : ∀ (f : TcrisHom hM₀.toFLModule ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))))
      (i : ι), ∃ x : BdRPlus (p := p),
        algebraMap (BdRPlus (p := p)) (BdR (p := p)) x =
          algebraMap (Bmax (p := p)) (BdR (p := p))
            (Bcris.toBmax (p := p) (hM₀.compToBcrisDual eComp f (b.dualBasis i)))) :
    Submodule ℤ_[p] (ℚ_[p] ⊗[ℤ_[p]] L) :=
  LinearMap.range (hM₀.compToV b eComp heComp_frob hfil0)

/-- **`Γ`-Stability of the Initial Lattice `L₀ ⊂ V`**. -/
theorem IsStronglyDivisible.initialLattice_gal_stable
    {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ_[p] L)
    {ρ : Representation ℤ_[p] Γ L}
    {M₀ : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ))}
    (hM₀ : IsStronglyDivisible (p := p) (dualRep ρ) M₀)
    (eComp : (Bcris (p := p) ⊗[ℤ_[p]] (hM₀.toFLModule).Carrier) ≃ₗ[Bcris (p := p)]
      (Bcris (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] L))
    (heComp_gal : ∀ (g : Γ) (m : M₀),
      TensorProduct.map (Bcris.galActHom (p := p) (toGp g)).toLinearMap (dualRep ρ g)
          (eComp ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] m)) =
        eComp ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] m))
    (heComp_frob : ∀ m : M₀,
      eComp ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]]
          ((hM₀.toFLModule).divFrob 0 ⟨m, hM₀.fil_zero m.1 m.2⟩)) =
        TensorProduct.map (Bcris.frob (p := p)).toLinearMap LinearMap.id
          (eComp ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] m)))
    (hfil0 : ∀ (f : TcrisHom hM₀.toFLModule ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))))
      (i : ι), ∃ x : BdRPlus (p := p),
        algebraMap (BdRPlus (p := p)) (BdR (p := p)) x =
          algebraMap (Bmax (p := p)) (BdR (p := p))
            (Bcris.toBmax (p := p) (hM₀.compToBcrisDual eComp f (b.dualBasis i))))
    (g : Γ) (v : ℚ_[p] ⊗[ℤ_[p]] L)
    (hv : v ∈ hM₀.initialLattice b eComp heComp_frob hfil0) :
    rationalRep (p := p) ρ g v ∈ hM₀.initialLattice b eComp heComp_frob hfil0 := by
  rcases hv with ⟨f, rfl⟩
  exact ⟨TcrisHom.galAction _ _ g f, hM₀.compToV_galAct b eComp heComp_gal heComp_frob hfil0 g f⟩

/-- Canonical `Γ`-equivariant `ℤ_[p]`-linear isomorphism `T_cris^*(M₀, A_cris) ≃ₗ[ℤ_[p]] L₀`. -/
def IsStronglyDivisible.initialLatticeEquiv
    {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ_[p] L)
    {ρ : Representation ℤ_[p] Γ L}
    {M₀ : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ))}
    (hM₀ : IsStronglyDivisible (p := p) (dualRep ρ) M₀)
    (eComp : (Bcris (p := p) ⊗[ℤ_[p]] (hM₀.toFLModule).Carrier) ≃ₗ[Bcris (p := p)]
      (Bcris (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] L))
    (heComp_frob : ∀ m : M₀,
      eComp ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]]
          ((hM₀.toFLModule).divFrob 0 ⟨m, hM₀.fil_zero m.1 m.2⟩)) =
        TensorProduct.map (Bcris.frob (p := p)).toLinearMap LinearMap.id
          (eComp ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] m)))
    (hfil0 : ∀ (f : TcrisHom hM₀.toFLModule ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))))
      (i : ι), ∃ x : BdRPlus (p := p),
        algebraMap (BdRPlus (p := p)) (BdR (p := p)) x =
          algebraMap (Bmax (p := p)) (BdR (p := p))
            (Bcris.toBmax (p := p) (hM₀.compToBcrisDual eComp f (b.dualBasis i)))) :
    TcrisHom hM₀.toFLModule ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))) ≃ₗ[ℤ_[p]]
      hM₀.initialLattice b eComp heComp_frob hfil0 :=
  LinearEquiv.ofInjective (hM₀.compToV b eComp heComp_frob hfil0)
    (hM₀.compToV_injective b eComp heComp_frob hfil0)

/-- Helper: clearing denominators in `ℚ_[p]` (`∀ q : ℚ_[p], ∃ k : ℕ, ∃ z : ℤ_[p], p^k * q = z`). -/
private lemma Padic.exists_pow_p_mul_mem_zp (q : ℚ_[p]) :
    ∃ (k : ℕ) (z : ℤ_[p]), (p : ℚ_[p]) ^ k * q = (z : ℚ_[p]) := by
  have : Fact p.Prime := ⟨hp.out⟩
  by_cases hq : ‖q‖ ≤ 1
  · exact ⟨0, ⟨q, hq⟩, by simp⟩
  · have hpos : (0 : ℝ) < ‖q‖ := by linarith
    have hp1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp.out.one_lt
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hpos) (inv_lt_one_of_one_lt₀ hp1)
    have hle : ‖(p : ℚ_[p]) ^ k * q‖ ≤ 1 := by
      rw [norm_mul, norm_pow, Padic.norm_p]
      have h1 : ((p : ℝ)⁻¹) ^ k * ‖q‖ < ‖q‖⁻¹ * ‖q‖ :=
        mul_lt_mul_of_pos_right hk hpos
      rw [inv_mul_cancel₀ (ne_of_gt hpos)] at h1
      exact le_of_lt h1
    exact ⟨k, ⟨(p : ℚ_[p]) ^ k * q, hle⟩, rfl⟩

/-- **Full-Rank Property of any `ℤ_[p]`-Submodule of `V = ℚ_[p] ⊗ L` Having a `ℤ_[p]`-Basis of Size `|ι|`**:
every `v : ℚ_[p] ⊗ L` is sent into `L₀` by some power of `p`. -/
theorem full_lattice_of_basis_card_eq
    {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ_[p] L)
    (L₀ : Submodule ℤ_[p] (ℚ_[p] ⊗[ℤ_[p]] L))
    {d : ℕ} (hd : d = Fintype.card ι) (b₀ : Module.Basis (Fin d) ℤ_[p] L₀) :
    ∀ v : ℚ_[p] ⊗[ℤ_[p]] L, ∃ k : ℕ, ((p : ℚ_[p]) ^ k) • v ∈ L₀ := by
  by_cases hd0 : d = 0
  · subst hd0
    intro v
    have hcard0 : Fintype.card ι = 0 := hd.symm
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard0
    have hv0 : v = 0 := by
      apply (b.baseChange ℚ_[p]).ext_elem
      intro i
      exact IsEmpty.elim ‹IsEmpty ι› i
    exact ⟨0, by rw [hv0, smul_zero]; exact Submodule.zero_mem L₀⟩
  have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd0⟩⟩
  -- Step 1: `j ↦ (b₀ j).1` is `ℚ_[p]`-linearly independent in `ℚ_[p] ⊗ L`.
  have hli : LinearIndependent ℚ_[p] (fun j : Fin d => (b₀ j).1) := by
    rw [Fintype.linearIndependent_iff]
    intro q hq
    choose k z hkz using fun j : Fin d => Padic.exists_pow_p_mul_mem_zp (p := p) (q j)
    let K : ℕ := Finset.univ.sup k
    let z' : Fin d → ℤ_[p] := fun j => (p : ℤ_[p]) ^ (K - k j) * z j
    have hz'_eq : ∀ j : Fin d, (p : ℚ_[p]) ^ K * q j = (z' j : ℚ_[p]) := fun j => by
      have hle : k j ≤ K := Finset.le_sup (f := k) (Finset.mem_univ j)
      calc (p : ℚ_[p]) ^ K * q j
          = (p : ℚ_[p]) ^ (K - k j) * ((p : ℚ_[p]) ^ (k j) * q j) := by
              rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
        _ = (p : ℚ_[p]) ^ (K - k j) * (z j : ℚ_[p]) := by rw [hkz j]
        _ = (z' j : ℚ_[p]) := by simp [z']
    have hsum0 : ∑ j : Fin d, z' j • b₀ j = 0 := by
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum, ZeroMemClass.coe_zero]
      have hmul := congrArg (((p : ℚ_[p]) ^ K) • ·) hq
      rw [smul_zero, Finset.smul_sum] at hmul
      rw [← hmul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [SetLike.val_smul, smul_smul, hz'_eq j, ← algebraMap_smul ℚ_[p] (z' j)]
      rfl
    have hz0 : ∀ j : Fin d, z' j = 0 := (Fintype.linearIndependent_iff.mp b₀.linearIndependent) z' hsum0
    intro j
    have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    have h1 : (p : ℚ_[p]) ^ K * q j = 0 := by rw [hz'_eq j, hz0 j]; simp
    exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero K hp0)
  -- Step 2: `finrank ℚ_[p] (ℚ_[p] ⊗ L) = d`, so `b₀` forms a `ℚ_[p]`-basis `bV` of `ℚ_[p] ⊗ L`.
  have hfinrank : Module.finrank ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] L) = Fintype.card (Fin d) := by
    rw [Module.finrank_eq_card_basis (b.baseChange ℚ_[p]), Fintype.card_fin, hd]
  let bV : Module.Basis (Fin d) ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] L) :=
    basisOfLinearIndependentOfCardEqFinrank hli hfinrank.symm
  -- Step 3: Expand `v` in `bV` and clear denominators.
  intro v
  choose k z hkz using fun j : Fin d => Padic.exists_pow_p_mul_mem_zp (p := p) (bV.repr v j)
  let K : ℕ := Finset.univ.sup k
  refine ⟨K, ?_⟩
  have hrep : ((p : ℚ_[p]) ^ K) • v =
      ∑ j : Fin d, ((p : ℤ_[p]) ^ (K - k j) * z j) • (b₀ j).1 := by
    conv_lhs => rw [← bV.sum_repr v, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hle : k j ≤ K := Finset.le_sup (f := k) (Finset.mem_univ j)
    have hbv : bV j = (b₀ j).1 := by simp [bV]
    rw [hbv, smul_smul, ← algebraMap_smul ℚ_[p]]
    congr 1
    calc (p : ℚ_[p]) ^ K * bV.repr v j
        = (p : ℚ_[p]) ^ (K - k j) * ((p : ℚ_[p]) ^ (k j) * bV.repr v j) := by
            rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
      _ = (p : ℚ_[p]) ^ (K - k j) * (z j : ℚ_[p]) := by rw [hkz j]
      _ = algebraMap ℤ_[p] ℚ_[p] ((p : ℤ_[p]) ^ (K - k j) * z j) := by simp
  rw [hrep]
  exact Submodule.sum_mem L₀ fun j _ => Submodule.smul_mem L₀ _ (b₀ j).2

/-- Helper: canonical embedding `L →ₗ[ℤ_[p]] ℚ_[p] ⊗[ℤ_[p]] L` (`ℓ ↦ 1 ⊗ₜ ℓ`). -/
def latticeEmbedV {L : Type*} [AddCommGroup L] [Module ℤ_[p] L] :
    L →ₗ[ℤ_[p]] (ℚ_[p] ⊗[ℤ_[p]] L) where
  toFun ℓ := (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] ℓ
  map_add' _ _ := tmul_add _ _ _
  map_smul' c ℓ := by
    rw [TensorProduct.tmul_smul]; rfl

/-- Direct injectivity of `ℓ ↦ (1 : ℚ_[p]) ⊗ₜ ℓ` for finite free `L`. -/
lemma latticeEmbedV_inj {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ_[p] L) :
    Function.Injective (latticeEmbedV (p := p) (L := L)) := by
  intro ℓ₁ ℓ₂ h
  let bQ := b.baseChange ℚ_[p]
  apply b.ext_elem
  intro i
  apply FaithfulSMul.algebraMap_injective ℤ_[p] ℚ_[p]
  have hcoord : ∀ ℓ : L, bQ.repr ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] ℓ) i = algebraMap ℤ_[p] ℚ_[p] (b.repr ℓ i) := by
    intro ℓ
    conv_lhs => rw [← b.sum_repr ℓ, tmul_sum, map_sum]
    rw [Finsupp.finsetSum_apply]
    have hterm : ∀ j : ι,
        bQ.repr ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] (b.repr ℓ j • b j)) i =
        if j = i then algebraMap ℤ_[p] ℚ_[p] (b.repr ℓ j) else 0 := by
      intro j
      rw [TensorProduct.tmul_smul, ← algebraMap_smul ℚ_[p] (b.repr ℓ j), map_smul,
        Finsupp.smul_apply, smul_eq_mul]
      have hbj : (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] b j = bQ j := by simp [bQ, Module.Basis.baseChange_apply]
      rw [hbj, bQ.repr_self, Finsupp.single_apply]
      split_ifs <;> simp
    simp_rw [hterm]
    simp
  rw [← hcoord ℓ₁, ← hcoord ℓ₂]
  exact congrArg (fun v => bQ.repr v i) h

/-- **Explicit `D_cris` Isomorphism Between Two Comparable Full Lattices**:
given `Γ`-equivariant `ℤ_[p]`-linear maps `u₁ : L₀ → L` and `u₂ : L → L₀` satisfying
`u₁ ∘ u₂ = p^(a + b) • id` and `u₂ ∘ u₁ = p^(a + b) • id`, constructs the canonical
filtered `φ`-module isomorphism `eD : D_cris(L^∨) ≃ₗ[ℚ_[p]] D_cris(L₀^∨)` sending
`d ↦ (p^b)⁻¹ • D_cris(u₁^∨)(d)`. -/
def Dcris.latticeDualEquiv {L L₀ : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    [AddCommGroup L₀] [Module ℤ_[p] L₀]
    {ρ : Representation ℤ_[p] Γ L} {ρ₀ : Representation ℤ_[p] Γ L₀}
    (a b_pow : ℕ)
    (u₁ : L₀ →ₗ[ℤ_[p]] L) (hu₁ : ∀ (g : Γ) (x : L₀), u₁ (ρ₀ g x) = ρ g (u₁ x))
    (u₂ : L →ₗ[ℤ_[p]] L₀) (hu₂ : ∀ (g : Γ) (x : L), u₂ (ρ g x) = ρ₀ g (u₂ x))
    (h12 : ∀ x : L, u₁ (u₂ x) = ((p : ℤ_[p]) ^ (a + b_pow)) • x)
    (h21 : ∀ x : L₀, u₂ (u₁ x) = ((p : ℤ_[p]) ^ (a + b_pow)) • x) :
    Dcris (p := p) (dualRep ρ) ≃ₗ[ℚ_[p]] Dcris (p := p) (dualRep ρ₀) where
  toLinearMap := (((p : ℚ_[p]) ^ b_pow)⁻¹) •
    Dcris.map (p := p) u₁.dualMap (dualRep_dualMap_equivariant u₁ hu₁)
  invFun := (((p : ℚ_[p]) ^ a)⁻¹) •
    Dcris.map (p := p) u₂.dualMap (dualRep_dualMap_equivariant u₂ hu₂)
  left_inv d := by
    have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    have hcomp : u₂.dualMap.comp u₁.dualMap = ((p : ℤ_[p]) ^ (a + b_pow)) • LinearMap.id := by
      apply LinearMap.ext; intro φ; apply LinearMap.ext; intro x
      change φ (u₁ (u₂ x)) = ((p : ℤ_[p]) ^ (a + b_pow)) • φ x
      rw [h12 x, map_smul]
    change (((p : ℚ_[p]) ^ a)⁻¹) • Dcris.map (p := p) u₂.dualMap _
        ((((p : ℚ_[p]) ^ b_pow)⁻¹) • Dcris.map (p := p) u₁.dualMap _ d) = d
    rw [map_smul, smul_smul, Dcris.map_comp]
    have heq : Dcris.map (p := p) (u₂.dualMap.comp u₁.dualMap)
        (fun g t => by
          rw [LinearMap.comp_apply, dualRep_dualMap_equivariant u₁ hu₁,
            dualRep_dualMap_equivariant u₂ hu₂]; rfl) d =
        (algebraMap ℤ_[p] ℚ_[p] ((p : ℤ_[p]) ^ (a + b_pow))) • d := by
      have h1 : Dcris.map (p := p) (u₂.dualMap.comp u₁.dualMap)
          (fun g t => by
            rw [LinearMap.comp_apply, dualRep_dualMap_equivariant u₁ hu₁,
              dualRep_dualMap_equivariant u₂ hu₂]; rfl) d =
          Dcris.map (p := p) (ρ₁ := dualRep ρ) (ρ₂ := dualRep ρ)
            (((p : ℤ_[p]) ^ (a + b_pow)) • LinearMap.id) (fun g t => by simp [map_smul]) d := by
        apply Subtype.ext
        change TensorProduct.map LinearMap.id (u₂.dualMap.comp u₁.dualMap) d.1 =
          TensorProduct.map LinearMap.id (((p : ℤ_[p]) ^ (a + b_pow)) • LinearMap.id) d.1
        rw [hcomp]
      rw [h1, Dcris.map_smul_id]
    rw [heq, smul_smul, map_pow, map_natCast, pow_add]
    have hmul : ((p : ℚ_[p]) ^ a)⁻¹ * ((p : ℚ_[p]) ^ b_pow)⁻¹ *
        ((p : ℚ_[p]) ^ a * (p : ℚ_[p]) ^ b_pow) = 1 := by
      field_simp [pow_ne_zero a hp0, pow_ne_zero b_pow hp0]
    rw [hmul, one_smul]
  right_inv d := by
    have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    have hcomp : u₁.dualMap.comp u₂.dualMap = ((p : ℤ_[p]) ^ (a + b_pow)) • LinearMap.id := by
      apply LinearMap.ext; intro φ; apply LinearMap.ext; intro x
      change φ (u₂ (u₁ x)) = ((p : ℤ_[p]) ^ (a + b_pow)) • φ x
      rw [h21 x, map_smul]
    change (((p : ℚ_[p]) ^ b_pow)⁻¹) • Dcris.map (p := p) u₁.dualMap _
        ((((p : ℚ_[p]) ^ a)⁻¹) • Dcris.map (p := p) u₂.dualMap _ d) = d
    rw [map_smul, smul_smul, Dcris.map_comp]
    have heq : Dcris.map (p := p) (u₁.dualMap.comp u₂.dualMap)
        (fun g t => by
          rw [LinearMap.comp_apply, dualRep_dualMap_equivariant u₂ hu₂,
            dualRep_dualMap_equivariant u₁ hu₁]; rfl) d =
        (algebraMap ℤ_[p] ℚ_[p] ((p : ℤ_[p]) ^ (a + b_pow))) • d := by
      have h1 : Dcris.map (p := p) (u₁.dualMap.comp u₂.dualMap)
          (fun g t => by
            rw [LinearMap.comp_apply, dualRep_dualMap_equivariant u₂ hu₂,
              dualRep_dualMap_equivariant u₁ hu₁]; rfl) d =
          Dcris.map (p := p) (ρ₁ := dualRep ρ₀) (ρ₂ := dualRep ρ₀)
            (((p : ℤ_[p]) ^ (a + b_pow)) • LinearMap.id) (fun g t => by simp [map_smul]) d := by
        apply Subtype.ext
        change TensorProduct.map LinearMap.id (u₁.dualMap.comp u₂.dualMap) d.1 =
          TensorProduct.map LinearMap.id (((p : ℤ_[p]) ^ (a + b_pow)) • LinearMap.id) d.1
        rw [hcomp]
      rw [h1, Dcris.map_smul_id]
    rw [heq, smul_smul, map_pow, map_natCast, pow_add]
    have hmul : ((p : ℚ_[p]) ^ b_pow)⁻¹ * ((p : ℚ_[p]) ^ a)⁻¹ *
        ((p : ℚ_[p]) ^ a * (p : ℚ_[p]) ^ b_pow) = 1 := by
      field_simp [pow_ne_zero a hp0, pow_ne_zero b_pow hp0]
    rw [hmul, one_smul]

lemma Dcris.latticeDualEquiv_comm_frobQp {L L₀ : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    [AddCommGroup L₀] [Module ℤ_[p] L₀]
    {ρ : Representation ℤ_[p] Γ L} {ρ₀ : Representation ℤ_[p] Γ L₀}
    (a b_pow : ℕ)
    (u₁ : L₀ →ₗ[ℤ_[p]] L) (hu₁ : ∀ (g : Γ) (x : L₀), u₁ (ρ₀ g x) = ρ g (u₁ x))
    (u₂ : L →ₗ[ℤ_[p]] L₀) (hu₂ : ∀ (g : Γ) (x : L), u₂ (ρ g x) = ρ₀ g (u₂ x))
    (h12 : ∀ x : L, u₁ (u₂ x) = ((p : ℤ_[p]) ^ (a + b_pow)) • x)
    (h21 : ∀ x : L₀, u₂ (u₁ x) = ((p : ℤ_[p]) ^ (a + b_pow)) • x)
    (d : Dcris (p := p) (dualRep ρ)) :
    Dcris.latticeDualEquiv (p := p) a b_pow u₁ hu₁ u₂ hu₂ h12 h21
        (Dcris.frobQp (p := p) (dualRep ρ) d) =
      Dcris.frobQp (p := p) (dualRep ρ₀)
        (Dcris.latticeDualEquiv (p := p) a b_pow u₁ hu₁ u₂ hu₂ h12 h21 d) := by
  change (((p : ℚ_[p]) ^ b_pow)⁻¹) • Dcris.map (p := p) u₁.dualMap _ (Dcris.frobQp _ d) =
    Dcris.frobQp _ ((((p : ℚ_[p]) ^ b_pow)⁻¹) • Dcris.map (p := p) u₁.dualMap _ d)
  rw [Dcris.map_comm_frobQp, map_smul]

lemma Dcris.latticeDualEquiv_mem_hodgeFil_iff {L L₀ : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    [AddCommGroup L₀] [Module ℤ_[p] L₀]
    {ρ : Representation ℤ_[p] Γ L} {ρ₀ : Representation ℤ_[p] Γ L₀}
    (a b_pow : ℕ)
    (u₁ : L₀ →ₗ[ℤ_[p]] L) (hu₁ : ∀ (g : Γ) (x : L₀), u₁ (ρ₀ g x) = ρ g (u₁ x))
    (u₂ : L →ₗ[ℤ_[p]] L₀) (hu₂ : ∀ (g : Γ) (x : L), u₂ (ρ g x) = ρ₀ g (u₂ x))
    (h12 : ∀ x : L, u₁ (u₂ x) = ((p : ℤ_[p]) ^ (a + b_pow)) • x)
    (h21 : ∀ x : L₀, u₂ (u₁ x) = ((p : ℤ_[p]) ^ (a + b_pow)) • x)
    (r : ℤ) (d : Dcris (p := p) (dualRep ρ)) :
    Dcris.latticeDualEquiv (p := p) a b_pow u₁ hu₁ u₂ hu₂ h12 h21 d ∈
        Dcris.hodgeFil (p := p) (dualRep ρ₀) r ↔
      d ∈ Dcris.hodgeFil (p := p) (dualRep ρ) r := by
  constructor
  · intro hd
    have hinv := (Dcris.latticeDualEquiv (p := p) a b_pow u₁ hu₁ u₂ hu₂ h12 h21).symm_apply_apply d
    rw [← hinv]
    exact Dcris.smul_Qp_mem_hodgeFil (dualRep ρ) r _ (Dcris.map_mem_hodgeFil _ _ r hd)
  · intro hd
    exact Dcris.smul_Qp_mem_hodgeFil (dualRep ρ₀) r _ (Dcris.map_mem_hodgeFil _ _ r hd)

/-- Transport a strongly divisible lattice `M₀ ⊂ D_cris(L^∨)` along any filtered `φ`-module
isomorphism `eD : D_cris(L^∨) ≃ₗ[ℚ_[p]] D_cris(L₀^∨)`. -/
def transportStronglyDivisibleSubmodule {L L₀ : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    [AddCommGroup L₀] [Module ℤ_[p] L₀]
    {ρ : Representation ℤ_[p] Γ L} {ρ₀ : Representation ℤ_[p] Γ L₀}
    (eD : Dcris (p := p) (dualRep ρ) ≃ₗ[ℚ_[p]] Dcris (p := p) (dualRep ρ₀))
    (M₀ : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ))) :
    @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ₀)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ₀)) :=
  @Submodule.mk ℤ_[p] (Dcris (p := p) (dualRep ρ₀)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ₀))
    (toAddSubmonoid :=
      { carrier := { y | ∃ d ∈ M₀, eD d = y }
        add_mem' := by
          rintro _ _ ⟨d₁, h₁, rfl⟩ ⟨d₂, h₂, rfl⟩
          exact ⟨d₁ + d₂, Submodule.add_mem M₀ h₁ h₂, map_add eD d₁ d₂⟩
        zero_mem' := ⟨0, Submodule.zero_mem M₀, map_zero eD⟩ })
    (smul_mem' := by
      rintro c _ ⟨d, hd, rfl⟩
      refine ⟨Dcris.coeffAction (p := p) (dualRep ρ) c d, Submodule.smul_mem M₀ c hd, ?_⟩
      change eD (Dcris.coeffAction (p := p) (dualRep ρ) c d) =
        Dcris.coeffAction (p := p) (dualRep ρ₀) c (eD d)
      rw [Dcris.coeffAction_zp_eq_smul, Dcris.coeffAction_zp_eq_smul,
        ← algebraMap_smul ℚ_[p] c d, map_smul, algebraMap_smul])

theorem transportStronglyDivisible {L L₀ : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    [AddCommGroup L₀] [Module ℤ_[p] L₀]
    {ρ : Representation ℤ_[p] Γ L} {ρ₀ : Representation ℤ_[p] Γ L₀}
    (eD : Dcris (p := p) (dualRep ρ) ≃ₗ[ℚ_[p]] Dcris (p := p) (dualRep ρ₀))
    (heD_frob : ∀ d, eD (Dcris.frobQp (p := p) (dualRep ρ) d) =
      Dcris.frobQp (p := p) (dualRep ρ₀) (eD d))
    (heD_fil : ∀ (r : ℤ) (d : Dcris (p := p) (dualRep ρ)),
      eD d ∈ Dcris.hodgeFil (p := p) (dualRep ρ₀) r ↔ d ∈ Dcris.hodgeFil (p := p) (dualRep ρ) r)
    {M₀ : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ))}
    (hM₀ : IsStronglyDivisible (p := p) (dualRep ρ) M₀) :
    IsStronglyDivisible (p := p) (dualRep ρ₀) (transportStronglyDivisibleSubmodule (p := p) eD M₀) := by
  refine
    { fil_zero := by rintro _ ⟨d, hd, rfl⟩; exact (heD_fil 0 d).mpr (hM₀.fil_zero d hd)
      fil_top := by
        rintro _ ⟨d, hd, rfl⟩ hfil
        rw [hM₀.fil_top d hd ((heD_fil _ d).mp hfil), map_zero]
      divFrob_mem := by
        rintro i _ ⟨d, hd, rfl⟩ hfil
        refine ⟨((p : ℚ_[p]) ^ i)⁻¹ • Dcris.frobQp (p := p) (dualRep ρ) d,
          hM₀.divFrob_mem i d hd ((heD_fil _ d).mp hfil), ?_⟩
        rw [map_smul, heD_frob]
      span_divFrob := ?_ }
  let _ : Module ℤ_[p] (Dcris (p := p) (dualRep ρ₀)) := Dcris.moduleCoeff (p := p) (dualRep ρ₀)
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, ⟨_, ⟨d, hd, rfl⟩, hfil, rfl⟩⟩
    exact ⟨((p : ℚ_[p]) ^ i.1)⁻¹ • Dcris.frobQp (p := p) (dualRep ρ) d,
      hM₀.divFrob_mem i.1 d hd ((heD_fil _ d).mp hfil), by rw [map_smul, heD_frob]⟩
  · rintro _ ⟨d, hd, rfl⟩
    let _ : Module ℤ_[p] (Dcris (p := p) (dualRep ρ)) := Dcris.moduleCoeff (p := p) (dualRep ρ)
    have hd_span : d ∈ Submodule.span ℤ_[p]
        (⋃ i : Fin (p - 1),
          { y : Dcris (p := p) (dualRep ρ) |
            ∃ x ∈ M₀, x ∈ Dcris.hodgeFil (p := p) (dualRep ρ) (i.1 : ℤ) ∧
              y = ((p : ℚ_[p]) ^ i.1)⁻¹ • Dcris.frobQp (p := p) (dualRep ρ) x }) := by
      rw [hM₀.span_divFrob]; exact hd
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hd_span
    · rintro _ ⟨_, ⟨i, rfl⟩, ⟨x, hxM, hxFil, rfl⟩⟩
      refine Submodule.subset_span (Set.mem_iUnion.mpr ⟨i, ?_⟩)
      exact ⟨eD x, ⟨x, hxM, rfl⟩, (heD_fil _ x).mpr hxFil, by rw [map_smul, heD_frob]⟩
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro x y _ _ ihx ihy; rw [map_add]; exact Submodule.add_mem _ ihx ihy
    · intro c x _ ihx
      have hsm : eD (Dcris.coeffAction (p := p) (dualRep ρ) c x) =
          Dcris.coeffAction (p := p) (dualRep ρ₀) c (eD x) := by
        have h1 := Dcris.coeffAction_algebraMap_zp (R := ℤ_[p]) (dualRep ρ) c x
        have h2 := Dcris.coeffAction_algebraMap_zp (R := ℤ_[p]) (dualRep ρ₀) c (eD x)
        simp only [Algebra.algebraMap_self, RingHom.id_apply] at h1 h2
        rw [h1, h2, map_smul]
      change eD (Dcris.coeffAction (p := p) (dualRep ρ) c x) ∈ _
      rw [hsm]
      exact Submodule.smul_mem _ c ihx

/-- Helper: pairing identity relating `evalAt Bmax ℓ` with `Acris.toBmax (f m)` via `eComp`. -/
private lemma initialLattice_toBmax_key
    {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    {ρ : Representation ℤ_[p] Γ L}
    {M₀ : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ))}
    (hM₀ : IsStronglyDivisible (p := p) (dualRep ρ) M₀)
    (eComp : (Bcris (p := p) ⊗[ℤ_[p]] (hM₀.toFLModule).Carrier) ≃ₗ[Bcris (p := p)]
      (Bcris (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] L))
    (heComp_toBmax : ∀ m : M₀,
      TensorProduct.map (Bcris.toBmax (p := p)).toLinearMap
          (LinearMap.id : Module.Dual ℤ_[p] L →ₗ[ℤ_[p]] Module.Dual ℤ_[p] L)
          (eComp ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] m)) = m.1.1)
    (b_pow : ℕ) (ℓ : L)
    (f : TcrisHom hM₀.toFLModule ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))))
    (hdual_pair : ∀ φ : Module.Dual ℤ_[p] L,
      algebraMap ℤ_[p] (Bmax (p := p)) (φ ℓ) =
        ((p : ℚ_[p]) ^ b_pow) • Bcris.toBmax (p := p) (hM₀.compToBcrisDual eComp f φ))
    (m : M₀) :
    ((p : ℚ_[p]) ^ b_pow) • Acris.toBmax (p := p) (asAcrisI (f.toLinearMap m)) =
      evalAt (p := p) (Bmax (p := p)) ℓ m.1.1 := by
  rw [← heComp_toBmax m]
  let liftB : (Bcris (p := p) ⊗[ℤ_[p]] (hM₀.toFLModule).Carrier) →ₗ[Bcris (p := p)] Bcris (p := p) :=
    AlgebraTensorModule.lift
      { toFun := fun c =>
          { toFun := fun x => c * algebraMap (Acris (p := p)) (Bcris (p := p))
              (asAcrisI (f.toLinearMap x))
            map_add' := fun x₁ x₂ => by
              have hadd : asAcrisI (f.toLinearMap (x₁ + x₂)) =
                  asAcrisI (f.toLinearMap x₁) + asAcrisI (f.toLinearMap x₂) :=
                LinearMap.map_add f.toLinearMap x₁ x₂
              rw [hadd, map_add, mul_add]
            map_smul' := fun r x => by
              have hsm : asAcrisI (f.toLinearMap (r • x)) = r • asAcrisI (f.toLinearMap x) :=
                LinearMap.map_smul f.toLinearMap r x
              rw [hsm, Algebra.smul_def, map_mul,
                ← IsScalarTower.algebraMap_apply ℤ_[p] (Acris (p := p)) (Bcris (p := p)),
                Algebra.smul_def]
              simp only [RingHom.id_apply]
              ring }
        map_add' := fun c₁ c₂ => LinearMap.ext fun _ => add_mul c₁ c₂ _
        map_smul' := fun r c => LinearMap.ext fun _ => mul_assoc r c _ }
  have hkey : ∀ w : Bcris (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] L,
      ((p : ℚ_[p]) ^ b_pow) • Bcris.toBmax (p := p) (liftB (eComp.symm w)) =
        evalAt (p := p) (Bmax (p := p)) ℓ
          (TensorProduct.map (Bcris.toBmax (p := p)).toLinearMap LinearMap.id w) := by
    intro w
    induction w using TensorProduct.inductionOn with
    | tmul c φ =>
      have h1 : c ⊗ₜ[ℤ_[p]] φ = c • ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] φ) := by
        rw [smul_tmul', smul_eq_mul, mul_one]
      rw [h1, map_smul, map_smul, smul_eq_mul, map_mul]
      have h2 : liftB (eComp.symm ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] φ)) =
          hM₀.compToBcrisDual eComp f φ := rfl
      rw [h2, ← h1]
      simp only [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, LinearMap.id_coe, id_eq,
        evalAt_tmul, Algebra.smul_def]
      rw [hdual_pair φ, Algebra.smul_def]
      ring
    | add w₁ w₂ hw₁ hw₂ =>
      rw [eComp.symm.map_add, liftB.map_add, map_add (Bcris.toBmax (p := p)), smul_add,
        LinearMap.map_add (TensorProduct.map (Bcris.toBmax (p := p)).toLinearMap LinearMap.id) w₁ w₂,
        (evalAt (p := p) (Bmax (p := p)) ℓ).map_add, hw₁, hw₂]
  have hspec := hkey (eComp ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] m))
  rw [eComp.symm_apply_apply] at hspec
  have hlift1 : liftB ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] m) =
      algebraMap (Acris (p := p)) (Bcris (p := p)) (asAcrisI (f.toLinearMap m)) := by
    simp [liftB]
  rw [hlift1, Bcris.toBmax_algebraMap_eq_toBmax] at hspec
  exact hspec

/-- Helper: `Acris.frob (f m) = (p^i) • f (M.divFrob i m)` for any `f : TcrisHom M Acris` and `i ≤ p - 1`. -/
private lemma TcrisHom.frob_apply_eq_p_pow_smul_divFrob
    {M : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p}
    (f : TcrisHom M ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))))
    {i : ℕ} (hi : i ≤ p - 1) (m : M.fil i) :
    Acris.frob (p := p) (asAcrisI (f.toLinearMap m.1)) =
      ((p : ℤ_[p]) ^ i) • asAcrisI (f.toLinearMap (M.divFrob i m)) := by
  have hmem : asAcrisI (f.toLinearMap m.1) ∈ Acris.pdFil (p := p) i :=
    f.map_fil i hi (Submodule.mem_map_of_mem m.2)
  have hc : asAcrisI (f.toLinearMap (M.divFrob i m)) =
      Acris.divFrob (p := p) i hi ⟨asAcrisI (f.toLinearMap m.1), hmem⟩ :=
    f.comm_divFrob i hi m
  rw [Algebra.smul_def, map_pow, map_natCast, hc, Acris.p_pow_mul_divFrob]

set_option maxHeartbeats 2000000 in
/-- **Explicit Construction of `AcrisIntegralLift` on `M₀` relative to the Initial Lattice `L₀`**
(Fontaine–Laffaille 1982, §8.3; no integral comparison isomorphism is assumed):
given a `ℤ_[p]`-basis `bT : Fin d → T_cris^*(M₀, A_cris)` (from Section 2's inverse-limit basis),
the transported lattice `M₀_L₀ = eD(M₀) ⊂ D_cris(L₀^∨)` carries the explicit lift
`toAcrisTensor (eD m) := ∑ j, (bT j) m ⊗ₜ b₀^∨_j`, whose evaluation map
`eval_{L₀} : L₀ → T_cris^*(M₀_L₀, A_cris)` is bijective. -/
theorem initialLattice_acrisIntegralLift_and_evalL_bijective
    {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ_[p] L)
    {ρ : Representation ℤ_[p] Γ L}
    {M₀ : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ))}
    (hM₀ : IsStronglyDivisible (p := p) (dualRep ρ) M₀)
    (eComp : (Bcris (p := p) ⊗[ℤ_[p]] (hM₀.toFLModule).Carrier) ≃ₗ[Bcris (p := p)]
      (Bcris (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] L))
    (heComp_gal : ∀ (g : Γ) (m : M₀),
      TensorProduct.map (Bcris.galActHom (p := p) (toGp g)).toLinearMap (dualRep ρ g)
          (eComp ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] m)) =
        eComp ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] m))
    (heComp_frob : ∀ m : M₀,
      eComp ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]]
          ((hM₀.toFLModule).divFrob 0 ⟨m, hM₀.fil_zero m.1 m.2⟩)) =
        TensorProduct.map (Bcris.frob (p := p)).toLinearMap LinearMap.id
          (eComp ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] m)))
    (heComp_toBmax : ∀ m : M₀,
      TensorProduct.map (Bcris.toBmax (p := p)).toLinearMap
          (LinearMap.id : Module.Dual ℤ_[p] L →ₗ[ℤ_[p]] Module.Dual ℤ_[p] L)
          (eComp ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] m)) = m.1.1)
    (hfil0 : ∀ (f : TcrisHom hM₀.toFLModule ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))))
      (i : ι), ∃ x : BdRPlus (p := p),
        algebraMap (BdRPlus (p := p)) (BdR (p := p)) x =
          algebraMap (Bmax (p := p)) (BdR (p := p))
            (Bcris.toBmax (p := p) (hM₀.compToBcrisDual eComp f (b.dualBasis i))))
    {d : ℕ} (hd : d = Fintype.card ι)
    (bT : Module.Basis (Fin d) ℤ_[p]
      (TcrisHom hM₀.toFLModule ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))))) :
    let L₀ := hM₀.initialLattice b eComp heComp_frob hfil0
    let ρ₀ := sublatticeRep (rationalRep (p := p) ρ) L₀
      (hM₀.initialLattice_gal_stable b eComp heComp_gal heComp_frob hfil0)
    ∃ (M₀_L₀ : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ₀)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ₀)))
      (hM₀_L₀ : IsStronglyDivisible (p := p) (dualRep ρ₀) M₀_L₀)
      (lift₀ : AcrisIntegralLift (p := p) ρ₀ hM₀_L₀),
      Function.Bijective lift₀.evalL ∧
      (∀ (g : Γ) (ℓ₀ : L₀), lift₀.evalL (ρ₀ g ℓ₀) =
        TcrisHom.galAction hM₀_L₀.toFLModule
          ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))) g (lift₀.evalL ℓ₀)) ∧
      (∀ (v : ℚ_[p] ⊗[ℤ_[p]] L), ∃ k : ℕ, ((p : ℚ_[p]) ^ k) • v ∈ L₀) ∧
      (hM₀_L₀.toFLModule).toFilteredModule.IsSaturated := by
  intro L₀ ρ₀
  let eL₀ := hM₀.initialLatticeEquiv b eComp heComp_frob hfil0
  let b₀ : Module.Basis (Fin d) ℤ_[p] L₀ := bT.map eL₀
  have hfull₀ : ∀ v : ℚ_[p] ⊗[ℤ_[p]] L, ∃ k : ℕ, ((p : ℚ_[p]) ^ k) • v ∈ L₀ :=
    full_lattice_of_basis_card_eq (p := p) b L₀ hd b₀
  -- Also `L_in_V = range (1 ⊗ₜ ·)` is a full lattice in `ℚ_[p] ⊗ L`.
  let L_in_V : Submodule ℤ_[p] (ℚ_[p] ⊗[ℤ_[p]] L) := LinearMap.range (latticeEmbedV (p := p) (L := L))
  have hfg_L : L_in_V.FG := by
    have : L_in_V = Submodule.map (latticeEmbedV (p := p) (L := L)) ⊤ := LinearMap.range_eq_map _
    rw [this]
    exact (Module.Finite.of_basis b).fg_top.map (latticeEmbedV (p := p) (L := L))
  have hfg₀ : L₀.FG := by
    have : Module.Finite ℤ_[p] L₀ := Module.Finite.of_basis b₀
    simpa using (Module.Finite.fg_top (R := ℤ_[p]) (M := L₀)).map L₀.subtype
  have hspan_L : ∀ v : ℚ_[p] ⊗[ℤ_[p]] L, ∃ k : ℕ, ((p : ℚ_[p]) ^ k) • v ∈ L_in_V := by
    let bQ := b.baseChange ℚ_[p]
    intro v
    choose k z hkz using fun i : ι => Padic.exists_pow_p_mul_mem_zp (p := p) (bQ.repr v i)
    let K : ℕ := Finset.univ.sup k
    refine ⟨K, ∑ i : ι, ((p : ℤ_[p]) ^ (K - k i) * z i) • b i, ?_⟩
    change (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] (∑ i : ι, ((p : ℤ_[p]) ^ (K - k i) * z i) • b i) =
      ((p : ℚ_[p]) ^ K) • v
    conv_rhs => rw [← bQ.sum_repr v, Finset.smul_sum]
    rw [tmul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hle : k i ≤ K := Finset.le_sup (f := k) (Finset.mem_univ i)
    rw [TensorProduct.tmul_smul, ← algebraMap_smul ℚ_[p], Module.Basis.baseChange_apply,
      TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul, mul_one, mul_one]
    congr 1
    calc algebraMap ℤ_[p] ℚ_[p] ((p : ℤ_[p]) ^ (K - k i) * z i)
        = (p : ℚ_[p]) ^ (K - k i) * (z i : ℚ_[p]) := by simp
      _ = (p : ℚ_[p]) ^ (K - k i) * ((p : ℚ_[p]) ^ (k i) * bQ.repr v i) := by rw [← hkz i]
      _ = (p : ℚ_[p]) ^ K * bQ.repr v i := by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
  obtain ⟨a, b_pow, ha, hb⟩ :=
    exists_pow_p_le_lattice_le (p := p) L_in_V L₀ hfg_L hfg₀ hspan_L hfull₀
  -- Construct `u₁ : L₀ →ₗ[ℤ_[p]] L` (`1 ⊗ₜ u₁ ℓ₀ = p^{b_pow} • ℓ₀.1`) and `u₂ : L →ₗ[ℤ_[p]] L₀`.
  have hu₁_ex : ∀ ℓ₀ : L₀, ∃ ℓ : L, (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] ℓ = ((p : ℚ_[p]) ^ b_pow) • ℓ₀.1 :=
    fun ℓ₀ => hb ℓ₀.1 ℓ₀.2
  choose u₁Fun hu₁Fun using hu₁_ex
  let u₁ : L₀ →ₗ[ℤ_[p]] L :=
    { toFun := u₁Fun
      map_add' := fun x y => latticeEmbedV_inj (p := p) b (by
        change (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] u₁Fun (x + y) = (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] (u₁Fun x + u₁Fun y)
        rw [tmul_add, hu₁Fun, hu₁Fun, hu₁Fun, ← smul_add]; rfl)
      map_smul' := fun c x => latticeEmbedV_inj (p := p) b (by
        change (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] u₁Fun (c • x) = (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] (c • u₁Fun x)
        rw [TensorProduct.tmul_smul, hu₁Fun, hu₁Fun, smul_comm]; rfl) }
  have hu₁_gal : ∀ (g : Γ) (x : L₀), u₁ (ρ₀ g x) = ρ g (u₁ x) := fun g x =>
    latticeEmbedV_inj (p := p) b (by
      change (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] u₁Fun (ρ₀ g x) = (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] ρ g (u₁Fun x)
      rw [hu₁Fun (ρ₀ g x)]
      have hr : (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] ρ g (u₁Fun x) =
          rationalRep (p := p) ρ g ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] u₁Fun x) := by simp [rationalRep]
      rw [hr, hu₁Fun x]
      change ((p : ℚ_[p]) ^ b_pow) • rationalRep (p := p) ρ g x.1 =
        rationalRep (p := p) ρ g (((p : ℚ_[p]) ^ b_pow) • x.1)
      generalize x.1 = v
      induction v using TensorProduct.inductionOn with
      | tmul q ℓ => simp [rationalRep, smul_tmul']
      | add v₁ v₂ hv₁ hv₂ => simp only [map_add, smul_add, hv₁, hv₂])
  let u₂ : L →ₗ[ℤ_[p]] L₀ :=
    { toFun := fun ℓ => ⟨((p : ℚ_[p]) ^ a) • ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] ℓ), ha _ ⟨ℓ, rfl⟩⟩
      map_add' := fun ℓ₁ ℓ₂ => Subtype.ext (by dsimp only; rw [tmul_add, smul_add]; rfl)
      map_smul' := fun c ℓ => Subtype.ext (by
        change ((p : ℚ_[p]) ^ a) • ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] (c • ℓ)) =
          c • (((p : ℚ_[p]) ^ a) • ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] ℓ))
        rw [TensorProduct.tmul_smul, smul_comm]) }
  have hu₂_gal : ∀ (g : Γ) (ℓ : L), u₂ (ρ g ℓ) = ρ₀ g (u₂ ℓ) := fun g ℓ => Subtype.ext (by
    change ((p : ℚ_[p]) ^ a) • ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] ρ g ℓ) =
      rationalRep (p := p) ρ g (((p : ℚ_[p]) ^ a) • ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] ℓ))
    simp [rationalRep, smul_tmul'])
  have h12 : ∀ ℓ : L, u₁ (u₂ ℓ) = ((p : ℤ_[p]) ^ (a + b_pow)) • ℓ := fun ℓ =>
    latticeEmbedV_inj (p := p) b (by
      change (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] u₁Fun (u₂ ℓ) = (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] (((p : ℤ_[p]) ^ (a + b_pow)) • ℓ)
      rw [hu₁Fun (u₂ ℓ), TensorProduct.tmul_smul]
      change ((p : ℚ_[p]) ^ b_pow) • (((p : ℚ_[p]) ^ a) • ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] ℓ)) =
        ((p : ℤ_[p]) ^ (a + b_pow)) • ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] ℓ)
      rw [← algebraMap_smul ℚ_[p] ((p : ℤ_[p]) ^ (a + b_pow)), smul_smul, ← pow_add,
        add_comm b_pow a, map_pow, map_natCast])
  have h21 : ∀ x : L₀, u₂ (u₁ x) = ((p : ℤ_[p]) ^ (a + b_pow)) • x := fun x => Subtype.ext (by
    change ((p : ℚ_[p]) ^ a) • ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] u₁Fun x) = ((p : ℤ_[p]) ^ (a + b_pow)) • x.1
    rw [hu₁Fun x, smul_smul, ← pow_add, ← algebraMap_smul ℚ_[p] ((p : ℤ_[p]) ^ (a + b_pow)),
      map_pow, map_natCast])
  -- Canonical filtered `φ`-module isomorphism `eD : D_cris(L^∨) ≃ D_cris(L₀^∨)`.
  let eD := Dcris.latticeDualEquiv (p := p) a b_pow u₁ hu₁_gal u₂ hu₂_gal h12 h21
  let M₀_L₀ := transportStronglyDivisibleSubmodule (p := p) eD M₀
  have hM₀_L₀ : IsStronglyDivisible (p := p) (dualRep ρ₀) M₀_L₀ :=
    transportStronglyDivisible (p := p) eD
      (Dcris.latticeDualEquiv_comm_frobQp a b_pow u₁ hu₁_gal u₂ hu₂_gal h12 h21)
      (Dcris.latticeDualEquiv_mem_hodgeFil_iff a b_pow u₁ hu₁_gal u₂ hu₂_gal h12 h21)
      hM₀
  -- Inverse extractor `m' ∈ M₀_L₀ ↦ m ∈ M₀` with `eD m = m'`.
  let preM : (hM₀_L₀.toFLModule).Carrier →ₗ[ℤ_[p]] (hM₀.toFLModule).Carrier :=
    { toFun := fun m' => ⟨eD.symm m'.1, by
        rcases m'.2 with ⟨d, hd, hdeq⟩
        rw [← hdeq, LinearEquiv.symm_apply_apply]
        exact hd⟩
      map_add' := fun m₁ m₂ => Subtype.ext (map_add eD.symm m₁.1 m₂.1)
      map_smul' := fun c m' => Subtype.ext (by
        change eD.symm (Dcris.coeffAction (p := p) (dualRep ρ₀) c m'.1) =
          Dcris.coeffAction (p := p) (dualRep ρ) c (eD.symm m'.1)
        rw [Dcris.coeffAction_zp_eq_smul, Dcris.coeffAction_zp_eq_smul,
          ← algebraMap_smul ℚ_[p] c m'.1, map_smul, algebraMap_smul]) }
  -- Explicit `toAcrisTensor` on `M₀_L₀`: `m' ↦ ∑ j, (bT j) (preM m') ⊗ₜ b₀^∨_j`.
  let toAT : (hM₀_L₀.toFLModule).Carrier →ₗ[ℤ_[p]] (Acris (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] L₀) :=
    { toFun := fun m' =>
        ∑ j : Fin d, (asAcrisI ((bT j).toLinearMap (preM m'))) ⊗ₜ[ℤ_[p]] (b₀.dualBasis j)
      map_add' := fun m₁ m₂ => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← add_tmul, map_add]
        exact congrArg (· ⊗ₜ[ℤ_[p]] b₀.dualBasis j) (LinearMap.map_add (bT j).toLinearMap _ _)
      map_smul' := fun c m' => by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [TensorProduct.smul_tmul', map_smul]
        exact congrArg (· ⊗ₜ[ℤ_[p]] b₀.dualBasis j) (LinearMap.map_smul (bT j).toLinearMap c _) }
  -- Key evaluation identity: `evalAt Acris ℓ₀ (toAT m') = (eL₀.symm ℓ₀) (preM m')`.
  have heval_toAT : ∀ (ℓ₀ : L₀) (m' : (hM₀_L₀.toFLModule).Carrier),
      evalAt (p := p) (Acris (p := p)) ℓ₀ (toAT m') =
        asAcrisI ((eL₀.symm ℓ₀).toLinearMap (preM m')) := by
    intro ℓ₀ m'
    change evalAt (p := p) (Acris (p := p)) ℓ₀
        (∑ j : Fin d, (asAcrisI ((bT j).toLinearMap (preM m'))) ⊗ₜ[ℤ_[p]] b₀.dualBasis j) = _
    rw [map_sum]
    have hrep : eL₀.symm ℓ₀ = ∑ j : Fin d, (b₀.repr ℓ₀ j) • bT j := by
      conv_lhs => rw [← b₀.sum_repr ℓ₀, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul]
      congr 1
      change eL₀.symm (eL₀ (bT j)) = bT j
      exact eL₀.symm_apply_apply (bT j)
    have hrep_eval : asAcrisI ((eL₀.symm ℓ₀).toLinearMap (preM m')) =
        asAcrisI ((∑ j : Fin d, (b₀.repr ℓ₀ j) • bT j).toLinearMap (preM m')) :=
      congrArg (fun f => asAcrisI (f.toLinearMap (preM m'))) hrep
    rw [hrep_eval]
    have hsum_eval : asAcrisI ((∑ j : Fin d, (b₀.repr ℓ₀ j) • bT j).toLinearMap (preM m')) =
        ∑ j : Fin d, (b₀.repr ℓ₀ j) • asAcrisI ((bT j).toLinearMap (preM m')) := by
      -- Induct on finset sum.
      change (Finset.univ.sum fun j : Fin d => (b₀.repr ℓ₀ j) • bT j).toLinearMap (preM m') = _
      induction (Finset.univ : Finset (Fin d)) using Finset.cons_induction with
      | empty => simp; rfl
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        exact congrArg₂ (· + ·) rfl ih
    rw [hsum_eval]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [evalAt_tmul]
    congr 1
    -- `b₀.dualBasis j ℓ₀ = b₀.repr ℓ₀ j`.
    conv_lhs => rw [← b₀.sum_repr ℓ₀, map_sum]
    have hterm : ∀ k : Fin d, b₀.dualBasis j (b₀.repr ℓ₀ k • b₀ k) =
        if k = j then b₀.repr ℓ₀ k else 0 := by
      intro k
      rw [map_smul, b₀.dualBasis_apply_self, smul_eq_mul]
      split_ifs with hkj
      · rw [hkj, mul_one]
      · rw [mul_zero]
    simp_rw [hterm]
    simp
  -- Verify `toBmax_eq` for `toAT`:
  have htoBmax : ∀ m' : (hM₀_L₀.toFLModule).Carrier,
      TensorProduct.map (Acris.toBmax (p := p)).toLinearMap LinearMap.id (toAT m') = m'.1.1 := by
    intro m'
    rw [eq_sum_evalAt_tmul_dualBasis (p := p) (Bmax (p := p)) b₀
          (TensorProduct.map (Acris.toBmax (p := p)).toLinearMap LinearMap.id (toAT m')),
        eq_sum_evalAt_tmul_dualBasis (p := p) (Bmax (p := p)) b₀ m'.1.1]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rw [evalAt_map_left, heval_toAT (b₀ j) m']
    -- Compare `Acris.toBmax ((bT j) (preM m'))` with `evalAt Bmax (b₀ j) m'.1.1`.
    have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    have hf_eq : eL₀.symm (b₀ j) = bT j := eL₀.symm_apply_apply (bT j)
    rw [hf_eq]
    have hm'_eq : m'.1 = eD (preM m').1 := (eD.apply_symm_apply m'.1).symm
    have heval_rhs : evalAt (p := p) (Bmax (p := p)) (b₀ j) m'.1.1 =
        (((p : ℚ_[p]) ^ b_pow)⁻¹) • evalAt (p := p) (Bmax (p := p)) (u₁ (b₀ j)) (preM m').1.1 := by
      rw [hm'_eq]
      change evalAt (p := p) (Bmax (p := p)) (b₀ j)
          ((((p : ℚ_[p]) ^ b_pow)⁻¹) •
            TensorProduct.map (LinearMap.id : Bmax (p := p) →ₗ[ℤ_[p]] Bmax (p := p)) u₁.dualMap
              (preM m').1.1) = _
      have hsm : evalAt (p := p) (Bmax (p := p)) (b₀ j)
          ((((p : ℚ_[p]) ^ b_pow)⁻¹) •
            TensorProduct.map (LinearMap.id : Bmax (p := p) →ₗ[ℤ_[p]] Bmax (p := p)) u₁.dualMap
              (preM m').1.1) =
          (((p : ℚ_[p]) ^ b_pow)⁻¹) •
            evalAt (p := p) (Bmax (p := p)) (b₀ j)
              (TensorProduct.map (LinearMap.id : Bmax (p := p) →ₗ[ℤ_[p]] Bmax (p := p)) u₁.dualMap
                (preM m').1.1) := by
        rw [← algebraMap_smul (Bmax (p := p)) (((p : ℚ_[p]) ^ b_pow)⁻¹), map_smul, algebraMap_smul]
      rw [hsm, evalAt_map_dual]
    rw [heval_rhs]
    -- Show `p^{b_pow} • Acris.toBmax ((bT j) (preM m')) = evalAt Bmax (u₁ (b₀ j)) (preM m').1.1`.
    have hmul_eq : ((p : ℚ_[p]) ^ b_pow) •
        Acris.toBmax (p := p) (asAcrisI ((bT j).toLinearMap (preM m'))) =
        evalAt (p := p) (Bmax (p := p)) (u₁ (b₀ j)) (preM m').1.1 := by
      -- First show for all `φ : L^∨`, `algebraMap ℤ_[p] Bmax (φ (u₁ (b₀ j))) = p^{b_pow} • Bcris.toBmax (compToBcrisDual eComp (bT j) φ)`.
      have hdual_pair : ∀ φ : Module.Dual ℤ_[p] L,
          algebraMap ℤ_[p] (Bmax (p := p)) (φ (u₁ (b₀ j))) =
            ((p : ℚ_[p]) ^ b_pow) • Bcris.toBmax (p := p) (hM₀.compToBcrisDual eComp (bT j) φ) := by
        intro φ
        have hu1_bmax : (1 : Bmax (p := p)) ⊗ₜ[ℤ_[p]] (u₁ (b₀ j)) =
            ((p : ℚ_[p]) ^ b_pow) •
              TensorProduct.map (Bcris.toBmax (p := p)).toLinearMap LinearMap.id
                (hM₀.compToBcrisLattice b eComp (bT j)) := by
          have h1 := congrArg
            (TensorProduct.map (IsScalarTower.toAlgHom ℤ_[p] ℚ_[p] (Bmax (p := p))).toLinearMap
              (LinearMap.id : L →ₗ[ℤ_[p]] L)) (hu₁Fun (b₀ j))
          have h2 : (b₀ j).1 = hM₀.compToV b eComp heComp_frob hfil0 (bT j) := rfl
          rw [h2] at h1
          have hsm : TensorProduct.map
              (IsScalarTower.toAlgHom ℤ_[p] ℚ_[p] (Bmax (p := p))).toLinearMap
              (LinearMap.id : L →ₗ[ℤ_[p]] L)
              (((p : ℚ_[p]) ^ b_pow) • hM₀.compToV b eComp heComp_frob hfil0 (bT j)) =
            ((p : ℚ_[p]) ^ b_pow) •
              TensorProduct.map
                (IsScalarTower.toAlgHom ℤ_[p] ℚ_[p] (Bmax (p := p))).toLinearMap
                (LinearMap.id : L →ₗ[ℤ_[p]] L)
                (hM₀.compToV b eComp heComp_frob hfil0 (bT j)) := by
            generalize hM₀.compToV b eComp heComp_frob hfil0 (bT j) = v
            induction v using TensorProduct.inductionOn with
            | tmul q ℓ =>
              simp only [smul_tmul', TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
                IsScalarTower.coe_toAlgHom', LinearMap.id_coe, id_eq, smul_eq_mul, map_mul,
                map_pow, map_natCast, Algebra.smul_def]
            | add v₁ v₂ hv₁ hv₂ => simp only [smul_add, map_add, hv₁, hv₂]
          rw [hsm, hM₀.compToV_toBmax] at h1
          simpa [u₁] using h1
        -- Pair `hu1_bmax` with `φ` via `TensorProduct.lift (fun c ℓ => (φ ℓ) • c)`.
        let pairφ : (Bmax (p := p) ⊗[ℤ_[p]] L) →ₗ[Bmax (p := p)] Bmax (p := p) :=
          AlgebraTensorModule.lift
            { toFun := fun c =>
                { toFun := fun ℓ => (φ ℓ) • c
                  map_add' := fun ℓ₁ ℓ₂ => by rw [map_add, add_smul]
                  map_smul' := fun r ℓ => by simp [mul_smul] }
              map_add' := fun c₁ c₂ => LinearMap.ext fun _ => smul_add _ c₁ c₂
              map_smul' := fun r c => LinearMap.ext fun _ => by
                change (φ _) • (r * c) = r * ((φ _) • c)
                rw [Algebra.smul_def, Algebra.smul_def]; ring }
        have hp_eq := congrArg pairφ hu1_bmax
        have hlhs : pairφ ((1 : Bmax (p := p)) ⊗ₜ[ℤ_[p]] u₁ (b₀ j)) =
            algebraMap ℤ_[p] (Bmax (p := p)) (φ (u₁ (b₀ j))) := by
          simp [pairφ, Algebra.smul_def]
        have hrhs : pairφ (((p : ℚ_[p]) ^ b_pow) •
              TensorProduct.map (Bcris.toBmax (p := p)).toLinearMap LinearMap.id
                (hM₀.compToBcrisLattice b eComp (bT j))) =
            ((p : ℚ_[p]) ^ b_pow) •
              Bcris.toBmax (p := p) (hM₀.compToBcrisDual eComp (bT j) φ) := by
          rw [← algebraMap_smul (Bmax (p := p)) ((p : ℚ_[p]) ^ b_pow), map_smul, algebraMap_smul]
          congr 1
          change pairφ (TensorProduct.map (Bcris.toBmax (p := p)).toLinearMap LinearMap.id
            (∑ i : ι, (hM₀.compToBcrisDual eComp (bT j) (b.dualBasis i)) ⊗ₜ[ℤ_[p]] b i)) = _
          rw [map_sum, map_sum]
          conv_rhs => rw [← b.dualBasis.sum_repr φ, map_sum, map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, LinearMap.id_coe, id_eq,
            pairφ, AlgebraTensorModule.lift_tmul, LinearMap.coe_mk, AddHom.coe_mk, map_smul]
          congr 1
          -- `φ (b i) = b.dualBasis.repr φ i`.
          conv_lhs => rw [← b.dualBasis.sum_repr φ, LinearMap.coe_sum, Finset.sum_apply]
          have hterm : ∀ k : ι, (b.dualBasis.repr φ k • b.dualBasis k) (b i) =
              if k = i then b.dualBasis.repr φ k else 0 := by
            intro k
            rw [LinearMap.smul_apply, smul_eq_mul]
            by_cases hki : k = i
            · subst hki; simp
            · simp [hki]
          simp_rw [hterm]
          simp
        rw [← hlhs, hp_eq, hrhs]
      exact initialLattice_toBmax_key hM₀ eComp heComp_toBmax b_pow (u₁ (b₀ j)) (bT j)
        hdual_pair (preM m')
    rw [← hmul_eq, smul_smul, inv_mul_cancel₀ (pow_ne_zero b_pow hp0), one_smul]
  -- Verify `gal_inv` for `toAT`:
  have hgal_inv : ∀ (g : Γ) (m' : (hM₀_L₀.toFLModule).Carrier),
      tensorActionAcris (p := p) (toGp g) (dualRep ρ₀ g) (toAT m') = toAT m' := by
    intro g m'
    conv_lhs => rw [eq_sum_evalAt_tmul_dualBasis (p := p) (Acris (p := p)) b₀
      (tensorActionAcris (p := p) (toGp g) (dualRep ρ₀ g) (toAT m'))]
    conv_rhs => rw [eq_sum_evalAt_tmul_dualBasis (p := p) (Acris (p := p)) b₀ (toAT m')]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    have hinv : b₀ j = ρ₀ g (ρ₀ g⁻¹ (b₀ j)) := by
      change b₀ j = (ρ₀ g * ρ₀ g⁻¹) (b₀ j)
      rw [← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    conv_lhs => rw [hinv]
    rw [evalAt_tensorActionAcris, heval_toAT (ρ₀ g⁻¹ (b₀ j)) m', heval_toAT (b₀ j) m']
    -- `eL₀.symm (ρ₀ g⁻¹ (b₀ j)) = g⁻¹ • eL₀.symm (b₀ j)`.
    have hsymm_gal : eL₀.symm (ρ₀ g⁻¹ (b₀ j)) =
        TcrisHom.galAction _ _ g⁻¹ (eL₀.symm (b₀ j)) := by
      apply eL₀.injective
      rw [LinearEquiv.apply_symm_apply]
      apply Subtype.ext
      change (ρ₀ g⁻¹ (b₀ j)).1 = hM₀.compToV b eComp heComp_frob hfil0
        (TcrisHom.galAction _ _ g⁻¹ (eL₀.symm (b₀ j)))
      rw [hM₀.compToV_galAct b eComp heComp_gal heComp_frob hfil0]
      change rationalRep (p := p) ρ g⁻¹ (b₀ j).1 =
        rationalRep (p := p) ρ g⁻¹ (eL₀ (eL₀.symm (b₀ j))).1
      rw [LinearEquiv.apply_symm_apply]
    rw [hsymm_gal]
    change Acris.galAct (p := p) (toGp g)
        (Acris.galAct (p := p) (toGp g⁻¹) (asAcrisI ((eL₀.symm (b₀ j)).toLinearMap (preM m')))) = _
    have hmul_g : Acris.galAct (p := p) (toGp g) (Acris.galAct (p := p) (toGp g⁻¹)
        (asAcrisI ((eL₀.symm (b₀ j)).toLinearMap (preM m')))) =
        Acris.galAct (p := p) (toGp (g * g⁻¹)) (asAcrisI ((eL₀.symm (b₀ j)).toLinearMap (preM m'))) := by
      rw [map_mul]
      change Acris.act (1, toGp g) (Acris.act (1, toGp g⁻¹) _) = Acris.act (1, toGp g * toGp g⁻¹) _
      rw [show ((1, toGp g * toGp g⁻¹) : FrobGal (p := p)) = (1, toGp g) * (1, toGp g⁻¹) by ext <;> simp,
        Acris.act_mul]
      rfl
    rw [hmul_g, mul_inv_cancel, map_one]
    change Acris.act (1 : FrobGal (p := p)) _ = _
    rw [Acris.act_one]
    rfl
  -- Verify `frob_compat` for `toAT`:
  have hfrob_compat : ∀ (i : ℕ) (m' : (hM₀_L₀.toFLModule).fil i),
      frobTensorAcris (p := p) (toAT m'.1) =
        ((p : ℤ_[p]) ^ i) • toAT ((hM₀_L₀.toFLModule).divFrob i m') := by
    intro i m'
    conv_lhs => rw [eq_sum_evalAt_tmul_dualBasis (p := p) (Acris (p := p)) b₀
      (frobTensorAcris (p := p) (toAT m'.1))]
    conv_rhs => rw [eq_sum_evalAt_tmul_dualBasis (p := p) (Acris (p := p)) b₀
      (((p : ℤ_[p]) ^ i) • toAT ((hM₀_L₀.toFLModule).divFrob i m'))]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    have hsm : evalAt (p := p) (Acris (p := p)) (b₀ j)
        (((p : ℤ_[p]) ^ i) • toAT ((hM₀_L₀.toFLModule).divFrob i m')) =
        ((p : ℤ_[p]) ^ i) • evalAt (p := p) (Acris (p := p)) (b₀ j)
          (toAT ((hM₀_L₀.toFLModule).divFrob i m')) :=
      ((evalAt (p := p) (Acris (p := p)) (b₀ j)).restrictScalars ℤ_[p]).map_smul _ _
    rw [evalAt_frobTensorAcris, hsm,
      heval_toAT (b₀ j) m'.1, heval_toAT (b₀ j) ((hM₀_L₀.toFLModule).divFrob i m')]
    -- Note `preM (divFrob i m') = M₀.divFrob i ⟨preM m'.1, _⟩`.
    have hpre_fil : preM m'.1 ∈ (hM₀.toFLModule).fil i := by
      have hm'_eq : m'.1.1 = eD (preM m'.1).1 := (eD.apply_symm_apply m'.1.1).symm
      have hfil : m'.1.1 ∈ Dcris.hodgeFil (p := p) (dualRep ρ₀) (i : ℤ) := m'.2
      rw [hm'_eq] at hfil
      exact (Dcris.latticeDualEquiv_mem_hodgeFil_iff a b_pow u₁ hu₁_gal u₂ hu₂_gal h12 h21
        (i : ℤ) (preM m'.1).1).mp hfil
    have hpre_div : preM ((hM₀_L₀.toFLModule).divFrob i m') =
        (hM₀.toFLModule).divFrob i ⟨preM m'.1, hpre_fil⟩ := by
      apply Subtype.ext; apply eD.injective
      change eD (eD.symm _) = eD (((p : ℚ_[p]) ^ i)⁻¹ • Dcris.frobQp (p := p) (dualRep ρ) (preM m'.1).1)
      rw [LinearEquiv.apply_symm_apply, map_smul, Dcris.latticeDualEquiv_comm_frobQp]
      change ((p : ℚ_[p]) ^ i)⁻¹ • Dcris.frobQp (p := p) (dualRep ρ₀) m'.1.1 =
        ((p : ℚ_[p]) ^ i)⁻¹ • Dcris.frobQp (p := p) (dualRep ρ₀) (eD (eD.symm m'.1.1))
      rw [LinearEquiv.apply_symm_apply]
    rw [hpre_div]
    by_cases hi : i ≤ p - 1
    · exact TcrisHom.frob_apply_eq_p_pow_smul_divFrob (eL₀.symm (b₀ j)) hi ⟨preM m'.1, hpre_fil⟩
    · have hge : p - 1 ≤ i := by omega
      have h0 : preM m'.1 = 0 := Subtype.ext (hM₀.fil_top (preM m'.1).1 (preM m'.1).2
        (Dcris.hodgeFil_antitone (dualRep ρ) (Int.ofNat_le.mpr hge) hpre_fil))
      have hdiv0 : (hM₀.toFLModule).divFrob i ⟨preM m'.1, hpre_fil⟩ = 0 := by
        have hsub : (⟨preM m'.1, hpre_fil⟩ : (hM₀.toFLModule).fil i) = 0 := Subtype.ext h0
        rw [hsub, map_zero]
      rw [hdiv0, h0, LinearMap.map_zero]
      change Acris.frob (0 : Acris (p := p)) = ((p : ℤ_[p]) ^ i) • (0 : Acris (p := p))
      rw [map_zero, smul_zero]
  -- Assemble the explicit `AcrisIntegralLift` on `M₀_L₀`.
  let lift₀ : AcrisIntegralLift (p := p) ρ₀ hM₀_L₀ :=
    { toAcrisTensor := toAT
      toBmax_eq := htoBmax
      gal_inv := hgal_inv
      frob_compat := hfrob_compat }
  -- Prove `lift₀.evalL` is bijective.
  -- `lift₀.evalL ℓ₀` equals `TcrisHom.map _ preM_hom (eL₀.symm ℓ₀)`.
  have hpreM_hom_fil : ∀ (i : ℕ),
      Submodule.map preM ((hM₀_L₀.toFLModule).fil i) ≤ (hM₀.toFLModule).fil i := by
    intro i
    rintro _ ⟨m', hm', rfl⟩
    have hm'_eq : m'.1 = eD (preM m').1 := (eD.apply_symm_apply m'.1).symm
    have hfil : m'.1 ∈ Dcris.hodgeFil (p := p) (dualRep ρ₀) (i : ℤ) := hm'
    rw [hm'_eq] at hfil
    exact (Dcris.latticeDualEquiv_mem_hodgeFil_iff a b_pow u₁ hu₁_gal u₂ hu₂_gal h12 h21
      (i : ℤ) (preM m').1).mp hfil
  let preM_hom : FLModule.Hom hM₀_L₀.toFLModule hM₀.toFLModule :=
    { toLinearMap := preM
      map_fil := hpreM_hom_fil
      comm_divFrob := fun i m' => by
        apply Subtype.ext; apply eD.injective
        change eD (eD.symm _) = eD (((p : ℚ_[p]) ^ i)⁻¹ • Dcris.frobQp (p := p) (dualRep ρ) (preM m'.1).1)
        rw [LinearEquiv.apply_symm_apply, map_smul, Dcris.latticeDualEquiv_comm_frobQp]
        change ((p : ℚ_[p]) ^ i)⁻¹ • Dcris.frobQp (p := p) (dualRep ρ₀) m'.1.1 =
          ((p : ℚ_[p]) ^ i)⁻¹ • Dcris.frobQp (p := p) (dualRep ρ₀) (eD (eD.symm m'.1.1))
        rw [LinearEquiv.apply_symm_apply] }
  let fwdM_hom : FLModule.Hom hM₀.toFLModule hM₀_L₀.toFLModule :=
    { toLinearMap :=
        { toFun := fun m => ⟨eD m.1, ⟨m.1, m.2, rfl⟩⟩
          map_add' := fun m₁ m₂ => Subtype.ext (map_add eD m₁.1 m₂.1)
          map_smul' := fun c m => Subtype.ext (by
            change eD (Dcris.coeffAction (p := p) (dualRep ρ) c m.1) =
              Dcris.coeffAction (p := p) (dualRep ρ₀) c (eD m.1)
            have h1 := Dcris.coeffAction_algebraMap_zp (R := ℤ_[p]) (dualRep ρ) c m.1
            have h2 := Dcris.coeffAction_algebraMap_zp (R := ℤ_[p]) (dualRep ρ₀) c (eD m.1)
            simp only [Algebra.algebraMap_self, RingHom.id_apply] at h1 h2
            rw [h1, h2, map_smul]) }
      map_fil := fun i => by
        rintro _ ⟨m, hm, rfl⟩
        exact (Dcris.latticeDualEquiv_mem_hodgeFil_iff a b_pow u₁ hu₁_gal u₂ hu₂_gal h12 h21
          (i : ℤ) m.1).mpr hm
      comm_divFrob := fun i m => Subtype.ext (by
        change eD (((p : ℚ_[p]) ^ i)⁻¹ • Dcris.frobQp (p := p) (dualRep ρ) m.1.1) =
          ((p : ℚ_[p]) ^ i)⁻¹ • Dcris.frobQp (p := p) (dualRep ρ₀) (eD m.1.1)
        rw [map_smul, Dcris.latticeDualEquiv_comm_frobQp]) }
  have hbij : Function.Bijective lift₀.evalL := by
    have hcomp_eval : ∀ ℓ₀ : L₀,
        lift₀.evalL ℓ₀ =
          TcrisHom.map ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ)))
            preM_hom (eL₀.symm ℓ₀) := fun ℓ₀ => TcrisHom.ext fun m' => heval_toAT ℓ₀ m'
    constructor
    · intro ℓ₁ ℓ₂ h
      have h1 : TcrisHom.map ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ)))
          preM_hom (eL₀.symm ℓ₁) =
          TcrisHom.map ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ)))
          preM_hom (eL₀.symm ℓ₂) := by rw [← hcomp_eval, ← hcomp_eval, h]
      apply eL₀.symm.injective
      ext m
      have hm := congrArg (fun f => f.toLinearMap (fwdM_hom.toLinearMap m)) h1
      have hpf : preM_hom.toLinearMap (fwdM_hom.toLinearMap m) = m :=
        Subtype.ext (eD.symm_apply_apply m.1)
      simpa [TcrisHom.map, hpf] using hm
    · intro g
      refine ⟨eL₀ (TcrisHom.map ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ)))
        fwdM_hom g), ?_⟩
      rw [hcomp_eval, LinearEquiv.symm_apply_apply]
      ext m'
      have hfp : fwdM_hom.toLinearMap (preM_hom.toLinearMap m') = m' :=
        Subtype.ext (eD.apply_symm_apply m'.1)
      exact congrArg g.toLinearMap hfp
  exact ⟨M₀_L₀, hM₀_L₀, lift₀, hbij, lift₀.evalL_galAct, hfull₀, hM₀_L₀.isSaturated_of_isIntegral⟩

/-- **Mod-`p^n` Bijectivity of `eval_{L₀, n}` from Inverse-Limit Surjectivity** (no dévissage needed):
whenever `lift.evalL` is bijective and `TcrisHom.projAcrisMod` is surjective at all levels,
`lift.evalLMod n : L / p^n L → T_cris^*(M / p^n M, A_cris / p^n)` is bijective for every `n`. -/
theorem AcrisIntegralLift.evalLMod_bijective_of_evalL_bijective_and_proj_surj
    {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    {ρ : Representation ℤ_[p] Γ L}
    {M : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ))}
    {hM : IsStronglyDivisible (p := p) (dualRep ρ) M}
    (lift : AcrisIntegralLift (p := p) ρ hM)
    (hbij : Function.Bijective lift.evalL)
    (hsurj : ∀ k : ℕ,
      Function.Surjective (TcrisHom.projAcrisMod (p := p) (Γ := Γ) hM.toFLModule (Nat.le_succ k)))
    (n : ℕ) :
    Function.Bijective (lift.evalLMod n) := by
  have hsurj_n := TcrisHom.reduceAcrisToMod_surjective_of_proj_surj (p := p) (Γ := Γ)
    hM.toFLModule hsurj n
  have hker_n := TcrisHom.ker_reduceAcrisToMod (p := p) (Γ := Γ) hM.toFLModule n
  constructor
  · rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨ℓ, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have h0 : TcrisHom.reduceAcrisToMod (p := p) (Γ := Γ) hM.toFLModule n (lift.evalL ℓ) = 0 := by
      have h1 := congrArg (TcrisHom.modPowEquiv (p := p) (Γ := Γ) hM.toFLModule hM.sat_p_zp n) hq
      rw [map_zero] at h1
      simpa [AcrisIntegralLift.evalLMod_comm_reduce, TcrisHom.reduceModPow] using h1
    have hmem : lift.evalL ℓ ∈ Ideal.span {(p : ℤ_[p]) ^ n} • (⊤ : Submodule ℤ_[p] _) :=
      hker_n ▸ LinearMap.mem_ker.mpr h0
    have hex : ∃ g, ((p : ℤ_[p]) ^ n) • g = lift.evalL ℓ := by
      refine Submodule.smul_induction_on hmem ?_ ?_
      · intro a ha y _
        rcases Ideal.mem_span_singleton.mp ha with ⟨c, rfl⟩
        exact ⟨c • y, by rw [mul_comm, mul_smul, smul_comm]⟩
      · rintro _ _ ⟨y₁, rfl⟩ ⟨y₂, rfl⟩
        exact ⟨y₁ + y₂, smul_add _ y₁ y₂⟩
    rcases hex with ⟨g, hg⟩
    obtain ⟨ℓ', rfl⟩ := hbij.2 g
    have hℓ_eq : ((p : ℤ_[p]) ^ n) • ℓ' = ℓ := hbij.1 (by rw [map_smul, hg])
    rw [Submodule.Quotient.mk_eq_zero, ← hℓ_eq]
    exact Submodule.smul_mem_smul (Ideal.subset_span rfl) trivial
  · intro y
    obtain ⟨f, hf⟩ := hsurj_n (TcrisHom.modPowEquiv (p := p) (Γ := Γ) hM.toFLModule hM.sat_p_zp n y)
    obtain ⟨ℓ, rfl⟩ := hbij.2 f
    refine ⟨Submodule.Quotient.mk ℓ, ?_⟩
    apply (TcrisHom.modPowEquiv (p := p) (Γ := Γ) hM.toFLModule hM.sat_p_zp n).injective
    simpa [AcrisIntegralLift.evalLMod_comm_reduce, TcrisHom.reduceModPow] using hf

end InitialLatticeConstruction

/-! ============================================================================================
## Section 4: Combination with `PrescribedLatticeRealization.pulledBackLattice`
============================================================================================ -/

section PrescribedLatticeIntegration

variable {p : ℕ} [hp : ThePrime p] {Γ : Type*} [Group Γ] [OverGp Γ p]

set_option maxHeartbeats 800000 in
/-- **Rescaling Invariance of Realized Lattices**:
if `L₀ ⊂ V` is realized by `M₀` with `lift₀` (`lift₀.evalL` bijective), then for any `b : ℕ`,
the rescaled lattice `L₀' = p^{-b} • L₀ ⊂ V` is `Γ`-equivariantly isomorphic to `L₀` and is
realized by a strongly divisible lattice `M₀' ⊂ D_cris(L₀'^∨)` with explicit `AcrisIntegralLift`
`lift₀'` and bijective `lift₀'.evalL`. -/
theorem rescaled_initialLattice_realization
    {V : Type*} [AddCommGroup V] [Module ℚ_[p] V] [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V]
    (ρV : Representation ℤ_[p] Γ V)
    (hρV_Qp : ∀ (g : Γ) (q : ℚ_[p]) (v : V), ρV g (q • v) = q • ρV g v)
    (L₀ : Submodule ℤ_[p] V)
    (hL₀_gal : ∀ (g : Γ) (x : V), x ∈ L₀ → ρV g x ∈ L₀)
    {M₀ : @Submodule ℤ_[p] (Dcris (p := p) (dualRep (sublatticeRep ρV L₀ hL₀_gal))) _ _
      (Dcris.moduleCoeff (p := p) (dualRep (sublatticeRep ρV L₀ hL₀_gal)))}
    {hM₀ : IsStronglyDivisible (p := p) (dualRep (sublatticeRep ρV L₀ hL₀_gal)) M₀}
    (lift₀ : AcrisIntegralLift (p := p) (sublatticeRep ρV L₀ hL₀_gal) hM₀)
    (hbij₀ : Function.Bijective lift₀.evalL)
    (b_scale : ℕ) :
    let L₀' : Submodule ℤ_[p] V :=
      L₀.map ((LinearMap.lsmul ℚ_[p] V (((p : ℚ_[p]) ^ b_scale)⁻¹)).restrictScalars ℤ_[p])
    have hL₀'_gal : ∀ (g : Γ) (x : V), x ∈ L₀' → ρV g x ∈ L₀' := by
      rintro g _ ⟨x, hx, rfl⟩
      exact ⟨ρV g x, hL₀_gal g x hx, (hρV_Qp g _ x).symm⟩
    ∃ (M₀' : @Submodule ℤ_[p] (Dcris (p := p) (dualRep (sublatticeRep ρV L₀' hL₀'_gal))) _ _
        (Dcris.moduleCoeff (p := p) (dualRep (sublatticeRep ρV L₀' hL₀'_gal))))
      (hM₀' : IsStronglyDivisible (p := p) (dualRep (sublatticeRep ρV L₀' hL₀'_gal)) M₀')
      (lift₀' : AcrisIntegralLift (p := p) (sublatticeRep ρV L₀' hL₀'_gal) hM₀'),
      Function.Bijective lift₀'.evalL := by
  intro L₀' hL₀'_gal
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  -- `Γ`-equivariant `ℤ_[p]`-linear isomorphism `eScale : L₀ ≃ₗ[ℤ_[p]] L₀'` (`x ↦ p^{-b} • x`).
  let eScale : L₀ ≃ₗ[ℤ_[p]] L₀' :=
    { toFun := fun x => ⟨(((p : ℚ_[p]) ^ b_scale)⁻¹) • x.1, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y => ⟨((p : ℚ_[p]) ^ b_scale) • y.1, by
        rcases y.2 with ⟨x, hx, hxy⟩
        have hxy' : (((p : ℚ_[p]) ^ b_scale)⁻¹) • x = y.1 := hxy
        rw [← hxy', smul_smul, mul_inv_cancel₀ (pow_ne_zero b_scale hp0), one_smul]
        exact hx⟩
      map_add' := fun x y => Subtype.ext (smul_add _ x.1 y.1)
      map_smul' := fun c x => Subtype.ext (by
        change (((p : ℚ_[p]) ^ b_scale)⁻¹) • (c • x.1) = c • ((((p : ℚ_[p]) ^ b_scale)⁻¹) • x.1)
        rw [← algebraMap_smul ℚ_[p] c, smul_comm, algebraMap_smul])
      left_inv := fun x => Subtype.ext (by
        change ((p : ℚ_[p]) ^ b_scale) • ((((p : ℚ_[p]) ^ b_scale)⁻¹) • x.1) = x.1
        rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero b_scale hp0), one_smul])
      right_inv := fun y => Subtype.ext (by
        change (((p : ℚ_[p]) ^ b_scale)⁻¹) • (((p : ℚ_[p]) ^ b_scale) • y.1) = y.1
        rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero b_scale hp0), one_smul]) }
  have heScale_gal : ∀ (g : Γ) (x : L₀),
      eScale (sublatticeRep ρV L₀ hL₀_gal g x) = sublatticeRep ρV L₀' hL₀'_gal g (eScale x) :=
    fun g x => Subtype.ext (hρV_Qp g _ x.1).symm
  have heScale_symm_gal : ∀ (g : Γ) (y : L₀'),
      eScale.symm (sublatticeRep ρV L₀' hL₀'_gal g y) = sublatticeRep ρV L₀ hL₀_gal g (eScale.symm y) :=
    fun g y => Subtype.ext (hρV_Qp g _ y.1).symm
  let eD := Dcris.latticeDualEquiv (p := p) 0 0
    eScale.symm.toLinearMap heScale_symm_gal
    eScale.toLinearMap heScale_gal
    (fun x => by simp [eScale.symm_apply_apply])
    (fun y => by simp [eScale.apply_symm_apply])
  let M₀' := transportStronglyDivisibleSubmodule (p := p) eD M₀
  have hM₀' : IsStronglyDivisible (p := p) (dualRep (sublatticeRep ρV L₀' hL₀'_gal)) M₀' :=
    transportStronglyDivisible (p := p) eD
      (Dcris.latticeDualEquiv_comm_frobQp 0 0 _ heScale_symm_gal _ heScale_gal _ _)
      (Dcris.latticeDualEquiv_mem_hodgeFil_iff 0 0 _ heScale_symm_gal _ heScale_gal _ _)
      hM₀
  let preM : (hM₀'.toFLModule).Carrier →ₗ[ℤ_[p]] (hM₀.toFLModule).Carrier :=
    { toFun := fun m' => ⟨eD.symm m'.1, by
        rcases m'.2 with ⟨d, hd, hdeq⟩; rw [← hdeq, LinearEquiv.symm_apply_apply]; exact hd⟩
      map_add' := fun m₁ m₂ => Subtype.ext (map_add eD.symm m₁.1 m₂.1)
      map_smul' := fun c m' => Subtype.ext (by
        change eD.symm (Dcris.coeffAction (p := p) _ c m'.1) =
          Dcris.coeffAction (p := p) _ c (eD.symm m'.1)
        rw [Dcris.coeffAction_zp_eq_smul, Dcris.coeffAction_zp_eq_smul,
          ← algebraMap_smul ℚ_[p] c m'.1, map_smul, algebraMap_smul]) }
  let lift₀' : AcrisIntegralLift (p := p) (sublatticeRep ρV L₀' hL₀'_gal) hM₀' :=
    { toAcrisTensor :=
        (TensorProduct.map (LinearMap.id : Acris (p := p) →ₗ[ℤ_[p]] Acris (p := p))
          eScale.symm.toLinearMap.dualMap).comp (lift₀.toAcrisTensor.comp preM)
      toBmax_eq := fun m' => by
        change TensorProduct.map (Acris.toBmax (p := p)).toLinearMap LinearMap.id
          (TensorProduct.map LinearMap.id eScale.symm.toLinearMap.dualMap
            (lift₀.toAcrisTensor (preM m'))) = m'.1.1
        have hcomm : ∀ z : Acris (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] L₀,
            TensorProduct.map (Acris.toBmax (p := p)).toLinearMap LinearMap.id
              (TensorProduct.map LinearMap.id eScale.symm.toLinearMap.dualMap z) =
            TensorProduct.map LinearMap.id eScale.symm.toLinearMap.dualMap
              (TensorProduct.map (Acris.toBmax (p := p)).toLinearMap LinearMap.id z) := by
          intro z
          induction z using TensorProduct.inductionOn with
          | tmul a φ => simp
          | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]
        rw [hcomm, lift₀.toBmax_eq]
        have hm' := eD.apply_symm_apply m'.1
        conv_rhs => rw [← hm']
        change TensorProduct.map LinearMap.id eScale.symm.toLinearMap.dualMap (preM m').1.1 =
          ((((p : ℚ_[p]) ^ 0)⁻¹) • Dcris.map (p := p) eScale.symm.toLinearMap.dualMap _ (preM m').1).1
        simp [Dcris.map]
      gal_inv := fun g m' => by
        change tensorActionAcris (p := p) (toGp g) (dualRep (sublatticeRep ρV L₀' hL₀'_gal) g)
          (TensorProduct.map LinearMap.id eScale.symm.toLinearMap.dualMap
            (lift₀.toAcrisTensor (preM m'))) = _
        have hinter : ∀ z : Acris (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] L₀,
            tensorActionAcris (p := p) (toGp g) (dualRep (sublatticeRep ρV L₀' hL₀'_gal) g)
              (TensorProduct.map LinearMap.id eScale.symm.toLinearMap.dualMap z) =
            TensorProduct.map LinearMap.id eScale.symm.toLinearMap.dualMap
              (tensorActionAcris (p := p) (toGp g) (dualRep (sublatticeRep ρV L₀ hL₀_gal) g) z) := by
          intro z
          induction z using TensorProduct.inductionOn with
          | tmul a φ =>
            simp only [tensorActionAcris, TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
              LinearMap.id_coe, id_eq]
            congr 1
            exact (dualRep_dualMap_equivariant eScale.symm.toLinearMap heScale_symm_gal g φ).symm
          | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]
        rw [hinter, lift₀.gal_inv]
        rfl
      frob_compat := fun i m' => by
        change frobTensorAcris (p := p)
          (TensorProduct.map LinearMap.id eScale.symm.toLinearMap.dualMap
            (lift₀.toAcrisTensor (preM m'.1))) =
          ((p : ℤ_[p]) ^ i) •
            TensorProduct.map LinearMap.id eScale.symm.toLinearMap.dualMap
              (lift₀.toAcrisTensor (preM ((hM₀'.toFLModule).divFrob i m')))
        have hcomm : ∀ z : Acris (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] L₀,
            frobTensorAcris (p := p)
              (TensorProduct.map LinearMap.id eScale.symm.toLinearMap.dualMap z) =
            TensorProduct.map LinearMap.id eScale.symm.toLinearMap.dualMap
              (frobTensorAcris (p := p) z) := by
          intro z
          induction z using TensorProduct.inductionOn with
          | tmul a φ => simp [frobTensorAcris]
          | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]
        have hpre_fil : preM m'.1 ∈ (hM₀.toFLModule).fil i := by
          have hm'_eq : m'.1.1 = eD (preM m'.1).1 := (eD.apply_symm_apply m'.1.1).symm
          have hfil : m'.1.1 ∈ Dcris.hodgeFil (p := p) (dualRep (sublatticeRep ρV L₀' hL₀'_gal)) (i : ℤ) := m'.2
          rw [hm'_eq] at hfil
          exact (Dcris.latticeDualEquiv_mem_hodgeFil_iff 0 0 _ heScale_symm_gal _ heScale_gal _ _
            (i : ℤ) (preM m'.1).1).mp hfil
        have hpre_div : preM ((hM₀'.toFLModule).divFrob i m') =
            (hM₀.toFLModule).divFrob i ⟨preM m'.1, hpre_fil⟩ := by
          apply Subtype.ext; apply eD.injective
          change eD (eD.symm _) = eD (((p : ℚ_[p]) ^ i)⁻¹ • Dcris.frobQp _ (preM m'.1).1)
          rw [LinearEquiv.apply_symm_apply, map_smul, Dcris.latticeDualEquiv_comm_frobQp]
          change ((p : ℚ_[p]) ^ i)⁻¹ • Dcris.frobQp _ m'.1.1 =
            ((p : ℚ_[p]) ^ i)⁻¹ • Dcris.frobQp _ (eD (eD.symm m'.1.1))
          rw [LinearEquiv.apply_symm_apply]
        rw [hcomm, lift₀.frob_compat i ⟨preM m'.1, hpre_fil⟩, map_smul, hpre_div] }
  -- Bijectivity of `lift₀'.evalL` follows directly from `hbij₀` and `eScale`.
  let preM_hom : FLModule.Hom hM₀'.toFLModule hM₀.toFLModule :=
    { toLinearMap := preM
      map_fil := fun i => by
        rintro _ ⟨m', hm', rfl⟩
        have hm'_eq : m'.1 = eD (preM m').1 := (eD.apply_symm_apply m'.1).symm
        have hfil : m'.1 ∈ Dcris.hodgeFil (p := p) (dualRep (sublatticeRep ρV L₀' hL₀'_gal)) (i : ℤ) := hm'
        rw [hm'_eq] at hfil
        exact (Dcris.latticeDualEquiv_mem_hodgeFil_iff 0 0 _ heScale_symm_gal _ heScale_gal _ _
          (i : ℤ) (preM m').1).mp hfil
      comm_divFrob := fun i m' => by
        apply Subtype.ext; apply eD.injective
        change eD (eD.symm _) = eD (((p : ℚ_[p]) ^ i)⁻¹ • Dcris.frobQp _ (preM m'.1).1)
        rw [LinearEquiv.apply_symm_apply, map_smul, Dcris.latticeDualEquiv_comm_frobQp]
        change ((p : ℚ_[p]) ^ i)⁻¹ • Dcris.frobQp _ m'.1.1 =
          ((p : ℚ_[p]) ^ i)⁻¹ • Dcris.frobQp _ (eD (eD.symm m'.1.1))
        rw [LinearEquiv.apply_symm_apply] }
  let fwdM_hom : FLModule.Hom hM₀.toFLModule hM₀'.toFLModule :=
    { toLinearMap :=
        { toFun := fun m => ⟨eD m.1, ⟨m.1, m.2, rfl⟩⟩
          map_add' := fun m₁ m₂ => Subtype.ext (map_add eD m₁.1 m₂.1)
          map_smul' := fun c m => Subtype.ext (by
            change eD (Dcris.coeffAction (p := p) _ c m.1) = Dcris.coeffAction (p := p) _ c (eD m.1)
            rw [Dcris.coeffAction_zp_eq_smul, Dcris.coeffAction_zp_eq_smul,
              ← algebraMap_smul ℚ_[p] c m.1, map_smul, algebraMap_smul]) }
      map_fil := fun i => by
        rintro _ ⟨m, hm, rfl⟩
        exact (Dcris.latticeDualEquiv_mem_hodgeFil_iff 0 0 _ heScale_symm_gal _ heScale_gal _ _
          (i : ℤ) m.1).mpr hm
      comm_divFrob := fun i m => Subtype.ext (by
        change eD (((p : ℚ_[p]) ^ i)⁻¹ • Dcris.frobQp _ m.1.1) =
          ((p : ℚ_[p]) ^ i)⁻¹ • Dcris.frobQp _ (eD m.1.1)
        rw [map_smul, Dcris.latticeDualEquiv_comm_frobQp]) }
  have heval_eq : ∀ y : L₀',
      lift₀'.evalL y =
        TcrisHom.map ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ)))
          preM_hom (lift₀.evalL (eScale.symm y)) := fun y => TcrisHom.ext fun m' => by
    change evalAt (p := p) (Acris (p := p)) y
        (TensorProduct.map LinearMap.id eScale.symm.toLinearMap.dualMap
          (lift₀.toAcrisTensor (preM m'))) =
      evalAt (p := p) (Acris (p := p)) (eScale.symm y) (lift₀.toAcrisTensor (preM m'))
    exact evalAt_map_dual (Acris (p := p)) eScale.symm.toLinearMap y _
  have hbij₀' : Function.Bijective lift₀'.evalL := by
    constructor
    · intro y₁ y₂ h
      apply eScale.symm.injective
      apply hbij₀.1
      ext m
      have h1 := congrArg (fun f => f.toLinearMap (fwdM_hom.toLinearMap m))
        ((heval_eq y₁).symm.trans (h.trans (heval_eq y₂)))
      have hpf : preM_hom.toLinearMap (fwdM_hom.toLinearMap m) = m :=
        Subtype.ext (eD.symm_apply_apply m.1)
      simpa [TcrisHom.map, hpf] using h1
    · intro g
      obtain ⟨x, hx⟩ := hbij₀.2
        (TcrisHom.map ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))) fwdM_hom g)
      refine ⟨eScale x, ?_⟩
      rw [heval_eq, LinearEquiv.symm_apply_apply, hx]
      ext m'
      have hfp : fwdM_hom.toLinearMap (preM_hom.toLinearMap m') = m' :=
        Subtype.ext (eD.apply_symm_apply m'.1)
      exact congrArg g.toLinearMap hfp
  exact ⟨M₀', hM₀', lift₀', hbij₀'⟩

/-- **Prescribed-Lattice Recovery Theorem (Fontaine–Laffaille 1982, §8.3–8.4)**:
combines:
1. Initial lattice `L₀` (with explicit `lift₀` and bijective `eval_{L₀}` from Section 3),
2. Lattice comparability (`exists_rescaled_lattice_sandwich` giving `p^n • L₀' ≤ L_pres ≤ L₀'`),
3. Rescaled realization `L₀'` (`rescaled_initialLattice_realization`), and
4. Pulled-back lattice `M(L_pres)` (`pulledBackLattice`, `pulledBackLattice_isStronglyDivisible`,
   `pulledBackAcrisIntegralLift`, `pulledBackAcrisIntegralLift_evalL_bijective`, and
   saturation `isSaturated_of_isIntegral`). -/
theorem prescribed_lattice_realization_from_initial
    {L₀ : Type*} [AddCommGroup L₀] [Module ℤ_[p] L₀]
    (ρ₀ : Representation ℤ_[p] Γ L₀)
    (L_pres : Submodule ℤ_[p] L₀)
    (hL_gal : ∀ (g : Γ) (x : L₀), x ∈ L_pres → ρ₀ g x ∈ L_pres)
    {ιL : Type*} [Fintype ιL] [DecidableEq ιL] (bL : Module.Basis ιL ℤ_[p] L_pres)
    {M₀ : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ₀)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ₀))}
    {hM₀ : IsStronglyDivisible (p := p) (dualRep ρ₀) M₀}
    (lift₀ : AcrisIntegralLift (p := p) ρ₀ hM₀)
    (hbij₀ : Function.Bijective lift₀.evalL)
    {n : ℕ} (hpn : ∀ x : L₀, ((p : ℤ_[p]) ^ n) • x ∈ L_pres)
    (K : StrictFLSubmodule hM₀.toFLModule hM₀.sat_p_zp n)
    (hK_corr : ∀ ℓ : L₀, ℓ ∈ L_pres ↔
      ∀ (d : Dcris (p := p) (dualRep ρ₀)) (hd : d ∈ K.preimage),
        (p : Acris (p := p)) ^ n ∣
          evalAt (p := p) (Acris (p := p)) ℓ (lift₀.toAcrisTensor ⟨d, K.preimage_le hd⟩)) :
    let hML := pulledBackLattice_isStronglyDivisible (p := p) ρ₀ L_pres hL_gal hpn K
    let liftL := pulledBackAcrisIntegralLift (p := p) ρ₀ L_pres hL_gal bL lift₀ hpn K
      (fun ℓ d hd => (hK_corr ℓ.1).mp ℓ.2 d hd)
    Function.Bijective liftL.evalL ∧
      (∀ (g : Γ) (ℓ : L_pres), liftL.evalL (sublatticeRep ρ₀ L_pres hL_gal g ℓ) =
        TcrisHom.galAction hML.toFLModule
          ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ))) g (liftL.evalL ℓ)) ∧
      (hML.toFLModule).toFilteredModule.IsSaturated :=
  ⟨pulledBackAcrisIntegralLift_evalL_bijective (p := p) ρ₀ L_pres hL_gal bL lift₀ hpn K hK_corr hbij₀,
   fun g ℓ => (pulledBackAcrisIntegralLift (p := p) ρ₀ L_pres hL_gal bL lift₀ hpn K
      (fun ℓ d hd => (hK_corr ℓ.1).mp ℓ.2 d hd)).evalL_galAct g ℓ,
   (pulledBackLattice_isStronglyDivisible (p := p) ρ₀ L_pres hL_gal hpn K).isSaturated_of_isIntegral⟩

end PrescribedLatticeIntegration

/-! ============================================================================================
## Section 5: Examples
============================================================================================ -/

section ConcreteRegressions

variable {p : ℕ} [hp : ThePrime p]

/-- Canonical `OverGp (Gp p) p` instance via `MonoidHom.id (Gp p)`. -/
local instance instOverGpSelfInitial : OverGp (Gp p) p where
  toGp := MonoidHom.id (Gp p)
  isOpen_range := ⟨by simp⟩

/-- **Example 1 (Rank-1 Inverse Limit & Free Rank 1)**:
for `M = FLModule.rankOne ℤ_[p] id p r hr` (`0 ≤ r < p - 1`), the following hold:
1. Surjectivity of all transition maps `π_{n+1, n} : T_{n+1} → T_n`,
2. Exact finite-level cardinality `Nat.card T_n = p^n` for all `n`,
3. Bijective inverse-limit identification `T_cris^*(M, A_cris) ≃ TcrisInvLim M`,
4. `Module.Finite`, `Module.Free`, and `Module.finrank ℤ_[p] = 1`,
5. Nonvanishing of `T_cris^*(M, A_cris)`. -/
theorem rankOne_inverseLimit_and_free_regression (r : ℕ) (hr : r < p - 1) :
    let M := FLModule.rankOne ℤ_[p] (RingHom.id ℤ_[p]) p r hr
    (∀ n : ℕ, Function.Surjective (TcrisHom.projAcrisMod (p := p) (Γ := Gp p) M (Nat.le_succ n))) ∧
    (∀ n : ℕ, Nat.card (TcrisHom M ((AcrisModPeriodTarget (p := p) n).compGroupHom (toGp (Γ := Gp p)))) =
      p ^ n) ∧
    Function.Bijective (TcrisHom.toInvLim (p := p) (Γ := Gp p) M) ∧
    Module.finrank ℤ_[p]
      (TcrisHom M ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Gp p)))) = 1 ∧
    Nontrivial (TcrisHom M ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Gp p)))) := by
  intro M
  have hsurj_red : ∀ n : ℕ,
      Function.Surjective (TcrisHom.reduceAcrisToMod (p := p) (Γ := Gp p) M n) := fun n =>
    (TcrisHom.reduceAcrisToMod_surjective_and_ker_of_devissage (p := p) (Γ := Gp p)
      (FLModule.HasRankOneDevissage.rankOne r hr M (FLModule.Hom.id M) (FLModule.Hom.id M)
        (fun _ => rfl) (fun _ => rfl)) n).1
  have hsurj : ∀ n : ℕ,
      Function.Surjective (TcrisHom.projAcrisMod (p := p) (Γ := Gp p) M (Nat.le_succ n)) := by
    intro n x
    obtain ⟨f, hf⟩ := hsurj_red n x
    refine ⟨TcrisHom.reduceAcrisToMod (p := p) (Γ := Gp p) M (n + 1) f, ?_⟩
    rw [TcrisHom.projAcrisMod_reduceAcrisToMod, hf]
  -- Cardinality at level 1: `T_1 ≃ ℤ_[p] / (p) ≃ ZMod p` has `Nat.card = p^1`.
  have : Fact p.Prime := ⟨hp.out⟩
  let e1_quot : TcrisHom M ((AcrisModPeriodTarget (p := p) 1).compGroupHom (toGp (Γ := Gp p))) ≃ₗ[ℤ_[p]]
      (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ 1}) :=
    { toFun := fun f => TcrisHom.equivCyclotomicAcrisMod (p := p) 1 r hr ⟨f.toLinearMap, f.map_fil, f.comm_divFrob⟩
      invFun := fun q =>
        let g := (TcrisHom.equivCyclotomicAcrisMod (p := p) 1 r hr).symm q
        ⟨g.toLinearMap, g.map_fil, g.comm_divFrob⟩
      map_add' := fun _ _ => map_add _ _ _
      map_smul' := fun c f => by
        change TcrisHom.equivCyclotomicAcrisMod (p := p) 1 r hr
          (c • ⟨f.toLinearMap, f.map_fil, f.comm_divFrob⟩) = _
        rw [map_smul]; rfl
      left_inv := fun _ => TcrisHom.ext fun _ => by simp
      right_inv := fun _ => (TcrisHom.equivCyclotomicAcrisMod (p := p) 1 r hr).apply_symm_apply _ }
  let e1_zmod : (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ 1}) ≃ ZMod p :=
    { toFun := Ideal.Quotient.lift (Ideal.span {(p : ℤ_[p]) ^ 1}) (PadicInt.toZMod (p := p))
        (fun a ha => by
          rcases Ideal.mem_span_singleton.mp ha with ⟨c, rfl⟩
          rw [pow_one, map_mul, map_natCast, ZMod.natCast_self, zero_mul])
      invFun := fun z => Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ 1}) (z.val : ℤ_[p])
      left_inv := fun q => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
        apply Ideal.Quotient.eq.mpr
        change ((PadicInt.toZMod a).val : ℤ_[p]) - a ∈ Ideal.span {(p : ℤ_[p]) ^ 1}
        rw [pow_one]
        have hker : PadicInt.toZMod (((PadicInt.toZMod a).val : ℤ_[p]) - a) = 0 := by
          rw [map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
        by_cases hd0 : ((PadicInt.toZMod a).val : ℤ_[p]) - a = 0
        · rw [hd0]; exact Ideal.zero_mem _
        · have hnot_unit : ¬ IsUnit (((PadicInt.toZMod a).val : ℤ_[p]) - a) := by
            intro hu
            have hmem : ((PadicInt.toZMod a).val : ℤ_[p]) - a ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
              rw [← PadicInt.ker_toZMod]; exact hker
            exact IsLocalRing.notMem_maximalIdeal.mpr hu hmem
          have hu := PadicInt.unitCoeff_spec hd0
          have hval_ne : (((PadicInt.toZMod a).val : ℤ_[p]) - a).valuation ≠ 0 := by
            intro hv0; apply hnot_unit; rw [hu, hv0, pow_zero, mul_one]; exact Units.isUnit _
          exact Ideal.mem_span_singleton.mpr (by rw [hu]; exact dvd_mul_of_dvd_right (dvd_pow_self _ hval_ne) _)
      right_inv := fun z => by
        change PadicInt.toZMod (z.val : ℤ_[p]) = z
        rw [map_natCast, ZMod.natCast_zmod_val] }
  let e1 : TcrisHom M ((AcrisModPeriodTarget (p := p) 1).compGroupHom (toGp (Γ := Gp p))) ≃ ZMod p :=
    e1_quot.toEquiv.trans e1_zmod
  have hfin1 : Finite (TcrisHom M ((AcrisModPeriodTarget (p := p) 1).compGroupHom (toGp (Γ := Gp p)))) :=
    Finite.of_equiv (ZMod p) e1.symm
  have hcard1 : Nat.card (TcrisHom M ((AcrisModPeriodTarget (p := p) 1).compGroupHom (toGp (Γ := Gp p)))) =
      p ^ 1 := by
    rw [Nat.card_congr e1, Nat.card_zmod, pow_one]
  have hcard_all : ∀ n : ℕ,
      Nat.card (TcrisHom M ((AcrisModPeriodTarget (p := p) n).compGroupHom (toGp (Γ := Gp p)))) = p ^ n := by
    intro n
    have h := (TcrisHom.natCard_acrisMod_eq_pow (p := p) (Γ := Gp p) M 1 hsurj hcard1 n).2
    simpa [mul_one] using h
  have hrank := (TcrisHom.finite_free_of_cardModOne (p := p) (Γ := Gp p) M 1 hsurj hcard1).2.2
  have hnontriv : Nontrivial (TcrisHom M ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Gp p)))) := by
    let b1 := TcrisHom.basisOfCardModOne (p := p) (Γ := Gp p) M 1 hsurj hcard1
    refine ⟨⟨b1 0, 0, fun h => ?_⟩⟩
    have h1 := congrArg (fun f => b1.repr f 0) h
    simp at h1
  exact ⟨hsurj, hcard_all, TcrisHom.toInvLim_bijective M, hrank, hnontriv⟩

/-- **Example 2 (Weight-0 Rank-1 Initial Lattice `L₀` & Explicit `AcrisIntegralLift`)**:
constructs the initial integral lattice `L₀ ⊂ ℚ_[p] ⊗ ℤ_[p]` for `M₀ = rankOneStronglyDivisible 0`
without assuming any integral comparison isomorphism, constructs its explicit `AcrisIntegralLift`,
and shows that `eval_{L₀}` is bijective, `Gp p`-equivariant, and nonzero. -/
theorem rankZero_initialLattice_realization_regression :
    let ρ := cyclotomicRep (p := p) 0
    ∃ (L₀ : Submodule ℤ_[p] (ℚ_[p] ⊗[ℤ_[p]] ℤ_[p]))
      (hL₀_gal : ∀ (g : Gp p) (v : ℚ_[p] ⊗[ℤ_[p]] ℤ_[p]), v ∈ L₀ → rationalRep (p := p) ρ g v ∈ L₀)
      (M₀_L₀ : @Submodule ℤ_[p] (Dcris (p := p) (dualRep (sublatticeRep (rationalRep (p := p) ρ) L₀ hL₀_gal))) _ _
        (Dcris.moduleCoeff (p := p) (dualRep (sublatticeRep (rationalRep (p := p) ρ) L₀ hL₀_gal))))
      (hM₀_L₀ : IsStronglyDivisible (p := p) (dualRep (sublatticeRep (rationalRep (p := p) ρ) L₀ hL₀_gal)) M₀_L₀)
      (lift₀ : AcrisIntegralLift (p := p) (sublatticeRep (rationalRep (p := p) ρ) L₀ hL₀_gal) hM₀_L₀),
      Function.Bijective lift₀.evalL ∧
      Nontrivial L₀ ∧
      (∀ v : ℚ_[p] ⊗[ℤ_[p]] ℤ_[p], ∃ k : ℕ, ((p : ℚ_[p]) ^ k) • v ∈ L₀) := by
  intro ρ
  have h0 : 0 < p - 1 := by have := hp.out.two_le; omega
  let b := Module.Basis.singleton Unit ℤ_[p]
  let M₀ := rankOneStronglyDivisibleSubmodule (p := p) 0
  let hM₀ := rankOneStronglyDivisible (p := p) 0 h0
  -- Apply `initialLattice_acrisIntegralLift_and_evalL_bijective` to the comparison isomorphism
  -- `eComp` defined below (cf. `rankZeroBcrisCompEquiv`), with the weight-0
  -- `rankOneAcrisIntegralLift` as reference lift.
  have hdual_id : b.dualBasis () = (LinearMap.id : ℤ_[p] →ₗ[ℤ_[p]] ℤ_[p]) :=
    b.ext fun u => by cases u; simp [b]
  let lift_ref := rankOneAcrisIntegralLift (p := p) 0 h0
  let e0 : ℤ_[p] ≃ₗ[ℤ_[p]] (hM₀.toFLModule).Carrier :=
    { toFun := (rankOneStronglyDivisibleIso (p := p) 0 h0).toLinearMap
      invFun := (rankOneStronglyDivisibleIsoSymm (p := p) 0 h0).toLinearMap
      map_add' := map_add _
      map_smul' := map_smul _
      left_inv := fun a => rankOneDcrisGen_smul_inj 0
        (((mem_rankOneStronglyDivisibleSubmodule_iff 0 _).mp
          ((rankOneStronglyDivisibleIso (p := p) 0 h0).toLinearMap a).2).choose_spec)
      right_inv := fun x => Subtype.ext
        (((mem_rankOneStronglyDivisibleSubmodule_iff 0 x.1).mp x.2).choose_spec) }
  let eComp : (Bcris (p := p) ⊗[ℤ_[p]] (hM₀.toFLModule).Carrier) ≃ₗ[Bcris (p := p)]
      (Bcris (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] ℤ_[p]) :=
    (((Module.Basis.singleton Unit ℤ_[p]).map e0).baseChange (Bcris (p := p))).equiv
      (((Module.Basis.singleton Unit ℤ_[p]).dualBasis).baseChange (Bcris (p := p))) (Equiv.refl Unit)
  have heComp_lift : ∀ m : M₀,
      eComp ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] m) =
        TensorProduct.map
          (IsScalarTower.toAlgHom ℤ_[p] (Acris (p := p)) (Bcris (p := p))).toLinearMap
          LinearMap.id (lift_ref.toAcrisTensor m) := by
    intro m
    obtain ⟨c, hc⟩ := (mem_rankOneStronglyDivisibleSubmodule_iff 0 m.1).mp m.2
    have hcoord : ((mem_rankOneStronglyDivisibleSubmodule_iff 0 m.1).mp m.2).choose = c :=
      rankOneDcrisGen_smul_inj 0
        ((((mem_rankOneStronglyDivisibleSubmodule_iff 0 m.1).mp m.2).choose_spec).trans hc.symm)
    let gen : (hM₀.toFLModule).Carrier := e0 (1 : ℤ_[p])
    have hm : m = c • gen := by
      apply Subtype.ext
      change m.1 = Dcris.coeffAction (p := p) (dualRep (cyclotomicRep (p := p) 0)) c
        ((1 : ℤ_[p]) • rankOneDcrisGen (p := p) 0)
      rw [Dcris.coeffAction_zp_eq_smul, one_smul, hc]
    have htmul : (1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] m =
        (algebraMap ℤ_[p] (Bcris (p := p)) c) • ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] gen) := by
      rw [hm, TensorProduct.tmul_smul, ← algebraMap_smul (Bcris (p := p)) c,
        TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [htmul, map_smul]
    have hgen : eComp ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] gen) =
        (1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] (LinearMap.id : ℤ_[p] →ₗ[ℤ_[p]] ℤ_[p]) := by
      have h1 : (1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] gen =
          (((Module.Basis.singleton Unit ℤ_[p]).map e0).baseChange (Bcris (p := p))) () := by
        rw [Module.Basis.baseChange_apply, Module.Basis.map_apply, Module.Basis.singleton_apply]
      rw [h1]
      dsimp only [eComp]
      rw [Module.Basis.equiv_apply, Equiv.refl_apply, Module.Basis.baseChange_apply, hdual_id]
    rw [hgen, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    change (algebraMap ℤ_[p] (Bcris (p := p)) c) ⊗ₜ[ℤ_[p]] (LinearMap.id : ℤ_[p] →ₗ[ℤ_[p]] ℤ_[p]) =
      (algebraMap (Acris (p := p)) (Bcris (p := p))
        (((mem_rankOneStronglyDivisibleSubmodule_iff 0 m.1).mp m.2).choose •
          Acris.tFontaine (p := p) ^ 0)) ⊗ₜ[ℤ_[p]] (LinearMap.id : ℤ_[p] →ₗ[ℤ_[p]] ℤ_[p])
    rw [hcoord, pow_zero, Algebra.smul_def, mul_one,
      ← IsScalarTower.algebraMap_apply ℤ_[p] (Acris (p := p)) (Bcris (p := p))]
  have heComp_gal : ∀ (g : Gp p) (m : M₀),
      TensorProduct.map (Bcris.galActHom (p := p) (toGp g)).toLinearMap (dualRep ρ g)
          (eComp ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] m)) =
        eComp ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] m) := by
    intro g m
    rw [heComp_lift m]
    have hcomm : ∀ z : Acris (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] ℤ_[p],
        TensorProduct.map (Bcris.galActHom (p := p) (toGp g)).toLinearMap (dualRep ρ g)
          (TensorProduct.map (IsScalarTower.toAlgHom ℤ_[p] (Acris (p := p)) (Bcris (p := p))).toLinearMap
            LinearMap.id z) =
        TensorProduct.map (IsScalarTower.toAlgHom ℤ_[p] (Acris (p := p)) (Bcris (p := p))).toLinearMap
          LinearMap.id (tensorActionAcris (p := p) (toGp g) (dualRep ρ g) z) := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul a φ =>
        simp only [tensorActionAcris, TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
          IsScalarTower.coe_toAlgHom', LinearMap.id_coe, id_eq, Bcris.galActHom_algebraMap]
      | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]
    rw [hcomm, lift_ref.gal_inv g m]
  have heComp_frob : ∀ m : M₀,
      eComp ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]]
          ((hM₀.toFLModule).divFrob 0 ⟨m, hM₀.fil_zero m.1 m.2⟩)) =
        TensorProduct.map (Bcris.frob (p := p)).toLinearMap LinearMap.id
          (eComp ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] m)) := by
    intro m
    rw [heComp_lift, heComp_lift]
    have hfc : frobTensorAcris (p := p) (lift_ref.toAcrisTensor m) =
        lift_ref.toAcrisTensor ((hM₀.toFLModule).divFrob 0 ⟨m, hM₀.fil_zero m.1 m.2⟩) := by
      have h1 := lift_ref.frob_compat 0 ⟨m, hM₀.fil_zero m.1 m.2⟩
      simp only [pow_zero, one_smul] at h1
      exact h1
    rw [← hfc]
    generalize lift_ref.toAcrisTensor m = z
    induction z using TensorProduct.inductionOn with
    | tmul a φ =>
      simp only [frobTensorAcris, TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
        IsScalarTower.coe_toAlgHom', LinearMap.id_coe, id_eq, Bcris.frob_algebraMap]
    | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]
  have heComp_toBmax : ∀ m : M₀,
      TensorProduct.map (Bcris.toBmax (p := p)).toLinearMap
          (LinearMap.id : Module.Dual ℤ_[p] ℤ_[p] →ₗ[ℤ_[p]] Module.Dual ℤ_[p] ℤ_[p])
          (eComp ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] m)) = m.1.1 := by
    intro m
    rw [heComp_lift m, ← lift_ref.toBmax_eq m]
    generalize lift_ref.toAcrisTensor m = z
    induction z using TensorProduct.inductionOn with
    | tmul a φ =>
      simp only [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, IsScalarTower.coe_toAlgHom',
        LinearMap.id_coe, id_eq, Bcris.toBmax_algebraMap_eq_toBmax]
    | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]
  have hfil0 : ∀ (f : TcrisHom hM₀.toFLModule ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Gp p))))
      (i : Unit), ∃ x : BdRPlus (p := p),
        algebraMap (BdRPlus (p := p)) (BdR (p := p)) x =
          algebraMap (Bmax (p := p)) (BdR (p := p))
            (Bcris.toBmax (p := p) (hM₀.compToBcrisDual eComp f (b.dualBasis i))) := by
    intro f i
    cases i
    obtain ⟨ℓ, rfl⟩ := (rankZero_evalL_bijective_via_acrisEquiv (p := p)).2 f
    have hcomp := lift_ref.compToBcrisLattice_evalL b eComp heComp_lift ℓ
    -- Extract the single coordinate `compToBcrisDual eComp (lift_ref.evalL ℓ) (b.dualBasis ()) = algebraMap ℤ_[p] Bcris ℓ`.
    have hcoord : hM₀.compToBcrisDual eComp (lift_ref.evalL ℓ) (b.dualBasis ()) =
        algebraMap ℤ_[p] (Bcris (p := p)) ℓ := by
      let bB := b.baseChange (Bcris (p := p))
      have h1 := congrArg (fun z => bB.repr z ()) hcomp
      change bB.repr (∑ j : Unit, (hM₀.compToBcrisDual eComp (lift_ref.evalL ℓ) (b.dualBasis j)) ⊗ₜ[ℤ_[p]] b j) () =
        bB.repr ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] ℓ) () at h1
      simp only [Fintype.sum_unique, PUnit.default_eq_unit] at h1
      have hlhs : bB.repr ((hM₀.compToBcrisDual eComp (lift_ref.evalL ℓ) (b.dualBasis ())) ⊗ₜ[ℤ_[p]] b ()) () =
          hM₀.compToBcrisDual eComp (lift_ref.evalL ℓ) (b.dualBasis ()) := by
        have hsm : (hM₀.compToBcrisDual eComp (lift_ref.evalL ℓ) (b.dualBasis ())) ⊗ₜ[ℤ_[p]] b () =
            (hM₀.compToBcrisDual eComp (lift_ref.evalL ℓ) (b.dualBasis ())) • bB () := by
          rw [Module.Basis.baseChange_apply, smul_tmul', smul_eq_mul, mul_one]
        rw [hsm, LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul, bB.repr_self,
          Finsupp.single_eq_same, mul_one]
      have hrhs : bB.repr ((1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] ℓ) () =
          algebraMap ℤ_[p] (Bcris (p := p)) ℓ := by
        have hℓ : (1 : Bcris (p := p)) ⊗ₜ[ℤ_[p]] ℓ = (algebraMap ℤ_[p] (Bcris (p := p)) ℓ) • bB () := by
          have hℓ1 : ℓ = ℓ • (1 : ℤ_[p]) := (smul_eq_mul ℓ 1).symm ▸ (mul_one ℓ).symm
          conv_lhs => rw [hℓ1]
          rw [TensorProduct.tmul_smul, ← algebraMap_smul (Bcris (p := p)) ℓ,
            Module.Basis.baseChange_apply, Module.Basis.singleton_apply]
        rw [hℓ, LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul, bB.repr_self,
          Finsupp.single_eq_same, mul_one]
      rw [hlhs, hrhs] at h1
      exact h1
    refine ⟨algebraMap ℤ_[p] (BdRPlus (p := p)) ℓ, ?_⟩
    rw [hcoord, (Bcris.toBmax (p := p)).commutes ℓ]
    rw [← IsScalarTower.algebraMap_apply ℤ_[p] (BdRPlus (p := p)) (BdR (p := p)),
      ← IsScalarTower.algebraMap_apply ℤ_[p] (Bmax (p := p)) (BdR (p := p))]
  -- Construct a rank-1 basis `bT` of `T_cris^*(M₀, A_cris)` via `rankZero_evalL_bijective_via_acrisEquiv`.
  let eT : ℤ_[p] ≃ₗ[ℤ_[p]]
      TcrisHom hM₀.toFLModule ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Gp p))) :=
    LinearEquiv.ofBijective lift_ref.evalL (rankZero_evalL_bijective_via_acrisEquiv (p := p))
  let bT : Module.Basis (Fin 1) ℤ_[p]
      (TcrisHom hM₀.toFLModule ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Gp p)))) :=
    (Module.Basis.singleton (Fin 1) ℤ_[p]).map eT
  obtain ⟨M₀_L₀, hM₀_L₀, lift₀, hbij₀, _, hfull₀, _⟩ :=
    initialLattice_acrisIntegralLift_and_evalL_bijective (p := p) b hM₀ eComp
      heComp_gal heComp_frob heComp_toBmax hfil0 (by simp : 1 = Fintype.card Unit) bT
  have hnontriv : Nontrivial (hM₀.initialLattice b eComp heComp_frob hfil0) := by
    let eL₀ := hM₀.initialLatticeEquiv b eComp heComp_frob hfil0
    refine ⟨⟨eL₀ (bT 0), 0, fun h => ?_⟩⟩
    have h0 : bT 0 = 0 := eL₀.injective (h.trans (map_zero eL₀).symm)
    have h1 := congrArg (fun f => bT.repr f 0) h0
    simp at h1
  exact ⟨hM₀.initialLattice b eComp heComp_frob hfil0,
    hM₀.initialLattice_gal_stable b eComp heComp_gal heComp_frob hfil0,
    M₀_L₀, hM₀_L₀, lift₀, hbij₀, hnontriv, hfull₀⟩

end ConcreteRegressions

end New.Congruences.FontaineLaffaille
