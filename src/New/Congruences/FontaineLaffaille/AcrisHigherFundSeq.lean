/-
Copyright (c) 2026 Park Junhu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Park Junhu
-/
import New.Congruences.FontaineLaffaille.AcrisSaturation
import New.Congruences.FontaineLaffaille.AcrisFundamentalSeq
import New.Congruences.FontaineLaffaille.TcrisExactness

/-!
# Higher Fundamental Exact Sequences on `A_cris / p^n` and Exactness of `T_cris^*`

Builds on `AcrisSaturation.lean`, `AcrisFundamentalSeq.lean`, and `TcrisExactness.lean` to prove:
1. `Acris.pd_xi_mem_pdFil`: `γ_r(ξ) ∈ Acris.pdFil r`.
2. `Acris.isUnit_divFrob_pd_xi`: for `r ≤ p - 1`, `φ_r(γ_r(ξ))` is a unit in `A_cris`.
3. `Acris.divFrob_mul_right`: `φ_r(x · a) = φ_r(x) · φ(a)` for `x ∈ Acris.pdFil r` and `a ∈ A_cris`.
4. `Acris.p_dvd_divFrob_of_mem_pdFil_p`: for `r < p - 1` and `z ∈ Acris.pdFil p`, `p ∣ φ_r(z)`.
5. `Acris.exists_divFrob_sub_self_mod_p`: surjectivity of `φ_r - 1 : Fil^r A_cris → A_cris` modulo `p`
   for all `0 ≤ r < p - 1`, via `Acris.exists_ofAinf_add_mem_pdFil` and `Witt.artin_schreier_witt`.
6. `Acris.exists_divFrob_sub_self_mod_p_pow`: surjectivity modulo `p^n` for all `n : ℕ` by
   successive approximation.
7. `AcrisModPeriodTarget.fundExactSurj`: `FLPeriodTarget.FundExactSurj (AcrisModPeriodTarget n)`
   for every `n : ℕ`.
8. `TcrisHom.shortExact_acrisMod_of_devissage`: short-exactness of
   `T_cris^*(-, A_cris / p^n)` on every strict short exact sequence whose quotient admits a
   rank-1 dévissage.
-/

noncomputable section

namespace New.Congruences.FontaineLaffaille

open New New.Period New.Variety Ideal Submodule Nat

variable {p : ℕ} [hp : ThePrime p]

/-! ### Unit property of `φ_r(γ_r(ξ))` and basic `divFrob` identities -/

lemma Acris.pd_xi_mem_pdFil (r : ℕ) :
    Acris.pd r (Acris.ofAinf (xi (p := p))) Acris.ofAinf_xi_mem_pdIdeal ∈ Acris.pdFil (p := p) r := by
  rw [Acris.pdFil, Ideal.mem_iInf]
  intro m
  exact Ideal.mem_sup_left (Ideal.subset_span ⟨r, le_rfl, rfl⟩)

lemma Acris.isUnit_divFrob_pd_xi (r : ℕ) (hr : r ≤ p - 1) :
    IsUnit (Acris.divFrob (p := p) r hr
      ⟨Acris.pd r (Acris.ofAinf (xi (p := p))) Acris.ofAinf_xi_mem_pdIdeal,
        Acris.pd_xi_mem_pdFil r⟩) := by
  obtain ⟨u, hu⟩ : ∃ u : (Acris (p := p))ˣ,
      (p : Acris (p := p)) * (u : Acris (p := p)) = Acris.frob (Acris.ofAinf (xi (p := p))) :=
    Acris.associated_p_frob_ofAinf_xi
  set γ : Acris (p := p) := Acris.pd r (Acris.ofAinf (xi (p := p))) Acris.ofAinf_xi_mem_pdIdeal
  have hmul : (p : Acris (p := p)) ^ r *
      ((r ! : Acris (p := p)) * Acris.divFrob r hr ⟨γ, Acris.pd_xi_mem_pdFil r⟩) =
      (p : Acris (p := p)) ^ r * (u : Acris (p := p)) ^ r := by
    have hfac := congrArg (Acris.frob (p := p))
      (Acris.factorial_mul_pd r (Acris.ofAinf (xi (p := p))) Acris.ofAinf_xi_mem_pdIdeal)
    have hfrob_eq : (r ! : Acris (p := p)) * Acris.frob γ =
        (p : Acris (p := p)) ^ r * (u : Acris (p := p)) ^ r := by
      have h1 : (r ! : Acris (p := p)) * Acris.frob γ =
          (Acris.frob (Acris.ofAinf (xi (p := p)))) ^ r := by
        simpa [γ, map_mul, map_natCast, map_pow] using hfac
      rw [h1, ← hu, mul_pow]
    calc (p : Acris (p := p)) ^ r *
          ((r ! : Acris (p := p)) * Acris.divFrob r hr ⟨γ, Acris.pd_xi_mem_pdFil r⟩)
        = (r ! : Acris (p := p)) *
            ((p : Acris (p := p)) ^ r * Acris.divFrob r hr ⟨γ, Acris.pd_xi_mem_pdFil r⟩) := by
            ring
      _ = (r ! : Acris (p := p)) * Acris.frob γ := by rw [Acris.p_pow_mul_divFrob]
      _ = (p : Acris (p := p)) ^ r * (u : Acris (p := p)) ^ r := hfrob_eq
  have hcancel : (r ! : Acris (p := p)) * Acris.divFrob r hr ⟨γ, Acris.pd_xi_mem_pdFil r⟩ =
      (u : Acris (p := p)) ^ r :=
    Acris.p_pow_regular (p := p) r hmul
  exact isUnit_of_mul_isUnit_right (hcancel.symm ▸ u.isUnit.pow r)

lemma Acris.divFrob_mul_right (r : ℕ) (hr : r ≤ p - 1)
    (x : Acris.pdFil (p := p) r) (a : Acris (p := p)) :
    Acris.divFrob r hr ⟨x.1 * a, Ideal.mul_mem_right a _ x.2⟩ =
      Acris.divFrob r hr x * Acris.frob a := by
  apply Acris.p_pow_regular (p := p) r
  change (p : Acris (p := p)) ^ r * Acris.divFrob r hr ⟨x.1 * a, Ideal.mul_mem_right a _ x.2⟩ =
    (p : Acris (p := p)) ^ r * (Acris.divFrob r hr x * Acris.frob a)
  rw [Acris.p_pow_mul_divFrob]
  have hmul : Acris.frob (x.1 * a) = Acris.frob x.1 * Acris.frob a :=
    (Acris.frob (p := p)).map_mul' x.1 a
  rw [hmul, ← Acris.p_pow_mul_divFrob r hr x, mul_assoc]

lemma Acris.p_dvd_divFrob_of_mem_pdFil_p {r : ℕ} (hr : r < p - 1)
    {z : Acris (p := p)} (hz : z ∈ Acris.pdFil (p := p) p) :
    (p : Acris (p := p)) ∣
      Acris.divFrob r (Nat.le_of_lt hr)
        ⟨z, Acris.pdFil_antitone (by omega) hz⟩ := by
  have hr1 : r + 1 ≤ p - 1 := by omega
  have hz1 : z ∈ Acris.pdFil (p := p) (r + 1) := Acris.pdFil_antitone (by omega) hz
  refine ⟨Acris.divFrob (r + 1) hr1 ⟨z, hz1⟩, ?_⟩
  exact Acris.divFrob_succ hr1 ⟨z, hz1⟩

/-! ### Surjectivity of `φ_r - 1` modulo `p` and modulo `p^n` -/

/-- For `0 ≤ r < p - 1`, `φ_r - 1 : Fil^r A_cris → A_cris` is surjective modulo `p`. -/
lemma Acris.exists_divFrob_sub_self_mod_p (r : ℕ) (hr : r < p - 1) (y : Acris (p := p)) :
    ∃ (x : Acris.pdFil (p := p) r) (w : Acris (p := p)),
      Acris.divFrob r (Nat.le_of_lt hr) x - x.1 = y + (p : Acris (p := p)) * w := by
  set γ : Acris (p := p) := Acris.pd r (Acris.ofAinf (xi (p := p))) Acris.ofAinf_xi_mem_pdIdeal
  have hγ : γ ∈ Acris.pdFil (p := p) r := Acris.pd_xi_mem_pdFil r
  set u : Acris (p := p) := Acris.divFrob r (Nat.le_of_lt hr) ⟨γ, hγ⟩
  have hu_unit : IsUnit u := Acris.isUnit_divFrob_pd_xi r (Nat.le_of_lt hr)
  rcases hu_unit.exists_right_inv with ⟨uinv, huinv⟩
  -- Decompose `y`, `u⁻¹ * ofAinf a`, and `u⁻¹ * γ` into `A_inf + pdFil p`.
  obtain ⟨a, z₀, hz₀, hy⟩ := Acris.exists_ofAinf_add_mem_pdFil y
  obtain ⟨a', z₁, hz₁, ha'⟩ := Acris.exists_ofAinf_add_mem_pdFil (uinv * Acris.ofAinf a)
  obtain ⟨c, z₂, hz₂, hc⟩ := Acris.exists_ofAinf_add_mem_pdFil (uinv * γ)
  -- Solve `frobEnd b - c * b = a'` in `A_inf` by Artin–Schreier–Witt.
  have : IsAbsIntegrallyClosed (OFlat (p := p)) := OFlat.isAbsIntegrallyClosed
  obtain ⟨b, hb⟩ : ∃ b : Ainf (p := p), frobEnd b - c * b = a' := by
    simpa only [frobEnd_eq_frobenius] using Witt.artin_schreier_witt c a'
  -- Assemble the `pdFil p` correction term `z`.
  set z : Acris (p := p) := -(z₀ + u * (z₁ + z₂ * Acris.ofAinf b))
  have hz_pdp : z ∈ Acris.pdFil (p := p) p :=
    Submodule.neg_mem _ (Submodule.add_mem _ hz₀
      (Ideal.mul_mem_left _ u (Submodule.add_mem _ hz₁ (Ideal.mul_mem_right _ _ hz₂))))
  have hz_r : z ∈ Acris.pdFil (p := p) r := Acris.pdFil_antitone (by omega) hz_pdp
  obtain ⟨w, hw⟩ := Acris.p_dvd_divFrob_of_mem_pdFil_p hr hz_pdp
  -- Set `x = γ * ofAinf b + z ∈ pdFil r`.
  let x₁ : Acris.pdFil (p := p) r := ⟨γ * Acris.ofAinf b, Ideal.mul_mem_right _ _ hγ⟩
  let xz : Acris.pdFil (p := p) r := ⟨z, hz_r⟩
  refine ⟨x₁ + xz, w, ?_⟩
  have hdiv_x₁ : Acris.divFrob r (Nat.le_of_lt hr) x₁ = u * Acris.ofAinf (frobEnd b) := by
    rw [Acris.divFrob_mul_right r (Nat.le_of_lt hr) ⟨γ, hγ⟩ (Acris.ofAinf b)]
    congr 1
    exact Acris.act_ofAinf (Multiplicative.ofAdd 1, 1) b
  have hofAinf_a : Acris.ofAinf a = u * Acris.ofAinf a' + u * z₁ := by
    calc Acris.ofAinf a
        = (u * uinv) * Acris.ofAinf a := by rw [huinv, one_mul]
      _ = u * (uinv * Acris.ofAinf a) := by ring
      _ = u * (Acris.ofAinf a' + z₁) := by rw [ha']
      _ = u * Acris.ofAinf a' + u * z₁ := by ring
  have hγ_eq : γ = u * Acris.ofAinf c + u * z₂ := by
    calc γ
        = (u * uinv) * γ := by rw [huinv, one_mul]
      _ = u * (uinv * γ) := by ring
      _ = u * (Acris.ofAinf c + z₂) := by rw [hc]
      _ = u * Acris.ofAinf c + u * z₂ := by ring
  have hfb : Acris.ofAinf (frobEnd b) - Acris.ofAinf c * Acris.ofAinf b = Acris.ofAinf a' := by
    rw [← map_mul, ← map_sub, hb]
  change Acris.divFrob r (Nat.le_of_lt hr) (x₁ + xz) - (x₁.1 + xz.1) =
    y + (p : Acris (p := p)) * w
  rw [map_add, hdiv_x₁, hw]
  change u * Acris.ofAinf (frobEnd b) + (p : Acris (p := p)) * w -
      (γ * Acris.ofAinf b + -(z₀ + u * (z₁ + z₂ * Acris.ofAinf b))) =
    y + (p : Acris (p := p)) * w
  linear_combination -hy - hofAinf_a + u * hfb - hγ_eq * Acris.ofAinf b

/-- For `0 ≤ r < p - 1` and every `n : ℕ`, `φ_r - 1 : Fil^r A_cris → A_cris` is surjective
modulo `p^n`. -/
lemma Acris.exists_divFrob_sub_self_mod_p_pow (r : ℕ) (hr : r < p - 1) (n : ℕ)
    (y : Acris (p := p)) :
    ∃ (x : Acris.pdFil (p := p) r) (w : Acris (p := p)),
      Acris.divFrob r (Nat.le_of_lt hr) x - x.1 = y + (p : Acris (p := p)) ^ n * w := by
  induction n with
  | zero =>
    refine ⟨0, -y, ?_⟩
    simp
  | succ n ih =>
    obtain ⟨x, w, hx⟩ := ih
    obtain ⟨d, w', hd⟩ := Acris.exists_divFrob_sub_self_mod_p r hr (-w)
    refine ⟨x + ((p : ℤ_[p]) ^ n) • d, w', ?_⟩
    have hsmul_val : (((p : ℤ_[p]) ^ n) • d).1 = (p : Acris (p := p)) ^ n * d.1 := by
      change ((p : ℤ_[p]) ^ n) • d.1 = _
      rw [Algebra.smul_def, map_pow, map_natCast]
    have hsmul_frob : Acris.divFrob r (Nat.le_of_lt hr) (((p : ℤ_[p]) ^ n) • d) =
        (p : Acris (p := p)) ^ n * Acris.divFrob r (Nat.le_of_lt hr) d := by
      rw [map_smul, Algebra.smul_def, map_pow, map_natCast]
    change Acris.divFrob r (Nat.le_of_lt hr) (x + ((p : ℤ_[p]) ^ n) • d) -
        (x.1 + (((p : ℤ_[p]) ^ n) • d).1) =
      y + (p : Acris (p := p)) ^ (n + 1) * w'
    rw [map_add, hsmul_frob, hsmul_val, pow_succ]
    linear_combination hx + (p : Acris (p := p)) ^ n * hd

/-! ### Higher Fundamental Exact Sequence on `A_cris / p^n` and Exactness of `T_cris^*` -/

/-- Surjectivity of `φ_r - 1 : Fil^r (A_cris / p^n) → A_cris / p^n` for all `0 ≤ r < p - 1`
and all `n : ℕ`. -/
theorem AcrisMod.divFrob_sub_id_surjective (n r : ℕ) (hr : r < p - 1) :
    ∀ y : AcrisMod (p := p) n,
      ∃ x : (AcrisMod.fil (p := p) n r).restrictScalars ℤ_[p],
        AcrisMod.divFrob n r (Nat.le_of_lt hr) x - x.1 = y := by
  intro y
  refine (Ideal.Quotient.mk_surjective (I := Ideal.span {(p : Acris (p := p)) ^ n}) y).elim
    fun y₀ hy₀ => ?_
  refine (Acris.exists_divFrob_sub_self_mod_p_pow r hr n y₀).elim fun x₀ hx₀ => ?_
  refine hx₀.elim fun w hxw => ?_
  refine ⟨⟨AcrisMod.mk n x₀.1, Ideal.mem_map_of_mem _ x₀.2⟩, ?_⟩
  have hy₀' : AcrisMod.mk (p := p) n y₀ = y := hy₀
  rw [AcrisMod.divFrob_mk, ← hy₀']
  have hsub : AcrisMod.mk n (Acris.divFrob r (Nat.le_of_lt hr) x₀) - AcrisMod.mk n x₀.1 =
      AcrisMod.mk n (Acris.divFrob r (Nat.le_of_lt hr) x₀ - x₀.1) :=
    (RingHom.map_sub (AcrisMod.mk (p := p) n).toRingHom _ _).symm
  have hadd : AcrisMod.mk n (y₀ + (p : Acris (p := p)) ^ n * w) =
      AcrisMod.mk n y₀ + AcrisMod.mk n ((p : Acris (p := p)) ^ n) * AcrisMod.mk n w :=
    ((AcrisMod.mk (p := p) n).map_add' y₀ ((p : Acris (p := p)) ^ n * w)).trans
      (congrArg (AcrisMod.mk n y₀ + ·)
        ((AcrisMod.mk (p := p) n).map_mul' ((p : Acris (p := p)) ^ n) w))
  have hp0 : AcrisMod.mk n ((p : Acris (p := p)) ^ n) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  change AcrisMod.mk n (Acris.divFrob r (Nat.le_of_lt hr) x₀) - AcrisMod.mk n x₀.1 =
    AcrisMod.mk n y₀
  rw [hsub, hxw, hadd, hp0, zero_mul, add_zero]

/-- **Fundamental Exact Sequence Surjectivity** for the torsion crystalline period target
`AcrisModPeriodTarget n` (`A_cris / p^n`), for every `n : ℕ`. -/
theorem AcrisModPeriodTarget.fundExactSurj (n : ℕ) :
    (AcrisModPeriodTarget (p := p) n).FundExactSurj :=
  fun r hr y => AcrisMod.divFrob_sub_id_surjective n r hr y

/-- **Right-Exactness of `T_cris^*(-, A_cris / p^n)` under Rank-1 Dévissage:**
for every `n : ℕ` and every strict short exact sequence `0 → A → E → B → 0` of Fontaine–Laffaille
modules over `ℤ_[p]` whose quotient `B` admits a rank-1 dévissage,
`TcrisHom.map (AcrisModPeriodTarget n) S.ι` is surjective. -/
theorem TcrisHom.map_surjective_acrisMod_of_devissage.{v} (n : ℕ)
    {A E B : FLModule.{0, v} ℤ_[p] (RingHom.id ℤ_[p]) p}
    (S : FLModule.StrictShortExact A E B)
    (hB : FLModule.HasRankOneDevissage B) :
    Function.Surjective (TcrisHom.map (AcrisModPeriodTarget (p := p) n) S.ι) :=
  TcrisHom.map_surjective_of_devissage (AcrisModPeriodTarget (p := p) n)
    (AcrisModPeriodTarget.fundExactSurj n) hB S

/-- **Short-Exactness of `T_cris^*(-, A_cris / p^n)` under Rank-1 Dévissage:**
for every `n : ℕ` and every strict short exact sequence `0 → A → E → B → 0` of Fontaine–Laffaille
modules over `ℤ_[p]` whose quotient `B` admits a rank-1 dévissage, the contravariant realization
sequence `0 → T_cris^*(B) → T_cris^*(E) → T_cris^*(A) → 0` into `A_cris / p^n` is short exact. -/
theorem TcrisHom.shortExact_acrisMod_of_devissage.{v} (n : ℕ)
    {A E B : FLModule.{0, v} ℤ_[p] (RingHom.id ℤ_[p]) p}
    (S : FLModule.StrictShortExact A E B)
    (hB : FLModule.HasRankOneDevissage B) :
    Function.Injective (TcrisHom.map (AcrisModPeriodTarget (p := p) n) S.π) ∧
    Set.range (TcrisHom.map (AcrisModPeriodTarget (p := p) n) S.π) =
      {f : TcrisHom E (AcrisModPeriodTarget (p := p) n) |
        TcrisHom.map (AcrisModPeriodTarget (p := p) n) S.ι f = 0} ∧
    Function.Surjective (TcrisHom.map (AcrisModPeriodTarget (p := p) n) S.ι) :=
  TcrisHom.shortExact_of_devissage (AcrisModPeriodTarget (p := p) n)
    (AcrisModPeriodTarget.fundExactSurj n) S hB

end New.Congruences.FontaineLaffaille
