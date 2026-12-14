/-
Copyright (c) 2026 Park Junhu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Park Junhu
-/
import New.Congruences.FontaineLaffaille.InitialIntegralRealization
import New.Congruences.FontaineLaffaille.SimpleObjectClassification

/-!
# Finite-Level Integral Realization: Transition Surjectivity (`hsurj`) and `|T_1| = p^d`
(Fontaine–Laffaille 1982, §3 & §8.3)

This module proves the two finite-level statements (`hsurj` and `|T_1| = p^d`) that occur as
hypotheses in `InitialIntegralRealization.lean`:

1. **Section 1 — `OFlat` Algebraic Closure Embedding, `A_cris` Mod-`p` Divisibility, and
   Adapted `ℤ_[p]`-Bases:**
   - `exists_algClosure_zmod_embed_OFlat`: constructs a ring homomorphism
     `ῑ : AlgebraicClosure (ZMod p) →+* OFlat (p := p)` via `OFlat.isAbsIntegrallyClosed` and
     `ValuationRing (OFlat (p := p))`.
   - `Acris.xi_pow_p_dvd_of_ofAinf_mem_pdFil_p_add_p`: if `Acris.ofAinf a ∈ Acris.pdFil p + p * Acris`,
     then `(WittVector.constantCoeff xi)^p ∣ WittVector.constantCoeff a` in `OFlat`.
   - `FLModule.exists_adaptedBasis_zp`: every finite free `p`-saturated
     `M : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p` of rank `d` admits a filtration-adapted
     `ℤ_[p]`-basis `b : Module.Basis (Fin d) ℤ_[p] M.Carrier` with weights `w : Fin d → ℕ`,
     `w j < p - 1`.

2. **Section 2 — Mixed-Weight `cyclicSimple` Cardinality & `|T_1| = p^d`:**
   - Proves `TcrisHom.finite_and_natCard_cyclicSimple_modOne`: for any `d ≥ 1`, any weights
     `r : Fin d → ℕ` (`r j < p - 1`), and any unit `u : k̄ˣ`,
     `Finite (TcrisHom (cyclicSimpleWittModOne k̄ hperf d hd r hr u) P₁)` and
     `Nat.card (TcrisHom (cyclicSimpleWittModOne k̄ hperf d hd r hr u) P₁) = p ^ d`.
   - By induction on `FLModule.HasCyclicSimpleDevissage` + `FLModule.baseChange_algClosure_hasCyclicSimpleDevissage`
     + `TcrisHom.baseChangeEquiv` + `TcrisHom.modPowEquiv`, proves
     `TcrisHom.finite_and_natCard_modOne_eq_pow`: for any finite free rank-`d` `p`-saturated
     `M : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p`,
     `Finite (TcrisHom M (AcrisModPeriodTarget 1))` and `Nat.card = p ^ d`.

3. **Section 3 — Transition Surjectivity (`hsurj`):**
   - Defines basis-independent mod-`p` obstruction surjectivity `ModPObsSurj` for FL modules over
     `(WittMod p k 1, WittMod.frob p k 1, p)`, proves it for `HasCyclicSimpleDevissage` via
     `AcrisMod.cyclic_divFrob_surjective` and `AcrisModUnramTarget.fundExactSurjUnit`, transfers via
     base change to `AlgebraicClosure (ZMod p)`, and proves
     `TcrisHom.projAcrisMod_surjective`:
     `∀ n : ℕ, Function.Surjective (TcrisHom.projAcrisMod M (Nat.le_succ n))`.

4. **Section 4 — Integration with `InitialIntegralRealization.lean`:**
   - Versions without the hypotheses `hsurj` and `hcard1` / `bT` of `TcrisHom.natCard_acrisMod_eq_pow`,
     `TcrisHom.basisOfCardModOne`, `TcrisHom.finite_free_of_cardModOne`,
     `AcrisIntegralLift.evalLMod_bijective_of_evalL_bijective_and_proj_surj`, and
     `initialLattice_acrisIntegralLift_and_evalL_bijective`.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

namespace New.Congruences.FontaineLaffaille

open New New.Period New.Lift New.Variety Ideal Submodule Module Nat Polynomial TensorProduct

/-! ============================================================================================
## Section 1: `OFlat` Algebraic Closure Embedding, `A_cris` Mod-`p` Divisibility, & Adapted `ℤ_[p]`-Basis
============================================================================================ -/

section Section1Prelims

variable {p : ℕ} [hp : ThePrime p]

/-- Every element of `OFlat (p := p)` has a `p`-th root in `OFlat (p := p)`. -/
lemma OFlat.exists_pth_root (z : OFlat (p := p)) : ∃ r : OFlat (p := p), r ^ p = z := by
  have : IsAbsIntegrallyClosed (OFlat (p := p)) := OFlat.isAbsIntegrallyClosed
  let Q : Polynomial (OFlat (p := p)) := Polynomial.X ^ p - Polynomial.C z
  have hQm : Q.Monic :=
    (Polynomial.monic_X_pow p).sub_of_left
      (lt_of_le_of_lt Polynomial.degree_C_le (by simp; exact_mod_cast hp.out.pos))
  have hQnd : Q.natDegree = p := by
    refine Polynomial.natDegree_eq_of_degree_eq_some ?_
    rw [Polynomial.degree_sub_eq_left_of_degree_lt]
    · simp
    · exact lt_of_le_of_lt Polynomial.degree_C_le (by simp; exact_mod_cast hp.out.pos)
  obtain ⟨r, hr⟩ := IsAbsIntegrallyClosed.exists_root Q hQm (by rw [hQnd]; exact hp.out.pos)
  exact ⟨r, sub_eq_zero.mp (by simpa [Q, Polynomial.IsRoot.def] using hr)⟩

/-- `FractionRing (OFlat (p := p))` is algebraically closed (since `OFlat` is `IsAbsIntegrallyClosed`). -/
lemma isAlgClosed_fractionRing_OFlat :
    IsAlgClosed (FractionRing (OFlat (p := p))) := by
  classical
  have : IsAbsIntegrallyClosed (OFlat (p := p)) := OFlat.isAbsIntegrallyClosed
  let R := OFlat (p := p)
  let K := FractionRing R
  refine IsAlgClosed.of_exists_root _ fun f hf_monic hf_irred => ?_
  have hdeg_pos : 0 < f.natDegree := hf_irred.natDegree_pos
  -- Clear denominators: find `c : R`, `c ≠ 0`, and `a : ℕ → R` with `algebraMap R K (a k) = algebraMap R K c * f.coeff k`.
  obtain ⟨⟨c, hc_mem⟩, hc_eq⟩ :=
    IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors R)
      (Finset.image f.coeff (Finset.range (f.natDegree + 1)))
  have hc_ne : c ≠ 0 := nonZeroDivisors.ne_zero hc_mem
  have hcoeff : ∀ k : ℕ, ∃ a : R, algebraMap R K a = algebraMap R K c * f.coeff k := by
    intro k
    by_cases hk : k ≤ f.natDegree
    · obtain ⟨a, ha⟩ := hc_eq (f.coeff k) (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩)
      exact ⟨a, by simpa [Algebra.smul_def] using ha⟩
    · refine ⟨0, ?_⟩
      have hk_gt : f.natDegree < k := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk_gt, mul_zero, map_zero]
  choose a ha using hcoeff
  -- Build monic `Q : R[X]` of degree `n = f.natDegree` with `Q(c * X) = c^(n-1) * (c * f(X)) = c^n * f(X)`.
  let n := f.natDegree
  let Q : Polynomial R :=
    Polynomial.X ^ n + ∑ k ∈ Finset.range n, Polynomial.C (c ^ (n - 1 - k) * a k) * Polynomial.X ^ k
  have hsum_deg : (∑ k ∈ Finset.range n, Polynomial.C (c ^ (n - 1 - k) * a k) * Polynomial.X ^ k).degree <
      (Polynomial.X ^ n : Polynomial R).degree := by
    rw [Polynomial.degree_X_pow]
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr ?_
    intro k hk
    have hk_lt : k < n := Finset.mem_range.mp hk
    refine (Polynomial.degree_mul_le _ _).trans_lt ?_
    calc (Polynomial.C (c ^ (n - 1 - k) * a k)).degree + (Polynomial.X ^ k : Polynomial R).degree
        ≤ 0 + (k : WithBot ℕ) := by
          rw [Polynomial.degree_X_pow]
          exact add_le_add Polynomial.degree_C_le le_rfl
      _ = (k : WithBot ℕ) := zero_add _
      _ < (n : WithBot ℕ) := by exact_mod_cast hk_lt
  have hQ_monic : Q.Monic := (Polynomial.monic_X_pow n).add_of_left hsum_deg
  have hQ_nd : Q.natDegree = n := by
    refine Polynomial.natDegree_eq_of_degree_eq_some ?_
    rw [Polynomial.degree_add_eq_left_of_degree_lt hsum_deg, Polynomial.degree_X_pow]
  obtain ⟨r, hr⟩ := IsAbsIntegrallyClosed.exists_root Q hQ_monic (by rw [hQ_nd]; exact hdeg_pos)
  refine ⟨algebraMap R K r / algebraMap R K c, ?_⟩
  have hcK_ne : algebraMap R K c ≠ 0 := by
    intro h0
    exact hc_ne (IsFractionRing.injective R K (by rwa [map_zero]))
  -- Show `(algebraMap R K c)^n * f.eval (r / c) = algebraMap R K (Q.eval r) = 0`.
  have heval : (algebraMap R K c) ^ n * f.eval (algebraMap R K r / algebraMap R K c) =
      algebraMap R K (Q.eval r) := by
    rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
    have hsplit : Finset.range (n + 1) = insert n (Finset.range n) := by
      rw [Finset.range_add_one]
    rw [hsplit, Finset.sum_insert Finset.notMem_range_self]
    have hlead : (algebraMap R K c) ^ n * (f.coeff n * (algebraMap R K r / algebraMap R K c) ^ n) =
        (algebraMap R K r) ^ n := by
      have hfn : f.coeff n = 1 := hf_monic.leadingCoeff
      rw [hfn, one_mul, div_pow, mul_div_cancel₀ _ (pow_ne_zero n hcK_ne)]
    rw [hlead]
    have hQeval : algebraMap R K (Q.eval r) =
        (algebraMap R K r) ^ n +
        ∑ k ∈ Finset.range n,
          (algebraMap R K c) ^ (n - 1 - k) * algebraMap R K (a k) * (algebraMap R K r) ^ k := by
      simp only [Q, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        map_add, map_pow, map_sum, map_mul]
    rw [hQeval]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_lt : k < n := Finset.mem_range.mp hk
    rw [ha k, div_pow]
    have hpow : (algebraMap R K c) ^ n =
        (algebraMap R K c) ^ (n - 1 - k) * algebraMap R K c * (algebraMap R K c) ^ k := by
      rw [← pow_succ, ← pow_add]
      congr 1; omega
    have hkc : (algebraMap R K c) ^ k ≠ 0 := pow_ne_zero k hcK_ne
    calc (algebraMap R K c) ^ n * (f.coeff k * ((algebraMap R K r) ^ k / (algebraMap R K c) ^ k))
        = (algebraMap R K c) ^ (n - 1 - k) * (algebraMap R K c * f.coeff k) * (algebraMap R K r) ^ k *
            ((algebraMap R K c) ^ k / (algebraMap R K c) ^ k) := by rw [hpow]; ring
      _ = (algebraMap R K c) ^ (n - 1 - k) * (algebraMap R K c * f.coeff k) * (algebraMap R K r) ^ k := by
            rw [div_self hkc, mul_one]
  rw [Polynomial.IsRoot.def] at hr
  rw [hr, map_zero] at heval
  exact (mul_eq_zero.mp heval).resolve_left (pow_ne_zero n hcK_ne)

/-- **Canonical Embedding `AlgebraicClosure (ZMod p) →+* OFlat (p := p)`:**
lifts `ZMod p →+* FractionRing (OFlat (p := p))` via `IsAlgClosed.lift` and shows the image
lands in `OFlat (p := p)` since every element of `AlgebraicClosure (ZMod p)` is integral over
`ZMod p` and `OFlat` is a valuation ring (hence integrally closed). -/
lemma exists_algClosure_zmod_embed_OFlat :
    Nonempty (AlgebraicClosure (ZMod p) →+* OFlat (p := p)) := by
  have : Fact p.Prime := ⟨hp.out⟩
  let R := OFlat (p := p)
  let K := FractionRing R
  have : IsAlgClosed K := isAlgClosed_fractionRing_OFlat (p := p)
  have : CharP K p := charP_of_injective_algebraMap (IsFractionRing.injective R K) p
  let : Algebra (ZMod p) K := ZMod.algebra K p
  let φAlg : AlgebraicClosure (ZMod p) →ₐ[ZMod p] K :=
    IsAlgClosed.lift (R := ZMod p) (S := AlgebraicClosure (ZMod p)) (M := K)
  -- Every `x : AlgebraicClosure (ZMod p)` has `φAlg x ∈ range (algebraMap R K)`.
  have hmem : ∀ x : AlgebraicClosure (ZMod p), ∃ y : R, algebraMap R K y = φAlg x := by
    intro x
    have hint_zmod : IsIntegral (ZMod p) x :=
      Algebra.IsIntegral.isIntegral (R := ZMod p) x
    have hint_K : IsIntegral (ZMod p) (φAlg x) := by
      rcases hint_zmod with ⟨P, hP_monic, hP_eval⟩
      exact ⟨P, hP_monic, by
        rw [← Polynomial.aeval_def, Polynomial.aeval_algHom_apply, Polynomial.aeval_def, hP_eval,
          map_zero]⟩
    -- Lift the monic polynomial over `ZMod p` to a monic polynomial over `R`.
    rcases hint_K with ⟨P, hP_monic, hP_eval⟩
    let toR : ZMod p →+* R := ZMod.castHom dvd_rfl R
    have hcompat : (algebraMap R K).comp toR = algebraMap (ZMod p) K :=
      Subsingleton.elim _ _
    have hPR_eval : Polynomial.aeval (φAlg x) (P.map toR) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcompat]
      exact hP_eval
    have hint_R : IsIntegral R (φAlg x) := ⟨P.map toR, hP_monic.map toR, hPR_eval⟩
    exact IsIntegrallyClosed.isIntegral_iff.mp hint_R
  choose f hf using hmem
  have hinj := IsFractionRing.injective R K
  refine ⟨{
    toFun := f
    map_one' := hinj (by rw [hf, map_one, map_one])
    map_mul' := fun x y => hinj (by rw [hf, map_mul, map_mul, hf, hf])
    map_zero' := hinj (by rw [hf, map_zero, map_zero])
    map_add' := fun x y => hinj (by rw [hf, map_add, map_add, hf, hf]) }⟩

/-- **Mod-`p` Divisibility in `A_cris`:**
If `Acris.ofAinf a = z + p * w` with `z ∈ Acris.pdFil p`, then `(constantCoeff xi)^p ∣ constantCoeff a`
in `OFlat (p := p)`. -/
lemma Acris.xi_pow_p_dvd_of_ofAinf_mem_pdFil_p_add_p
    {a : Ainf (p := p)} {z w : Acris (p := p)}
    (hz : z ∈ Acris.pdFil (p := p) p)
    (h : Acris.ofAinf a = z + (p : Acris (p := p)) * w) :
    (WittVector.constantCoeff (xi (p := p))) ^ p ∣ WittVector.constantCoeff a := by
  obtain ⟨b, z', hz', rfl⟩ := Acris.exists_ofAinf_add_mem_pdFil w
  have hmem : Acris.ofAinf (a - (p : Ainf (p := p)) * b) ∈ Acris.pdFil (p := p) p := by
    have heq : Acris.ofAinf (a - (p : Ainf (p := p)) * b) = z + (p : Acris (p := p)) * z' := by
      rw [map_sub, map_mul, map_natCast, h]; ring
    rw [heq]
    exact Submodule.add_mem _ hz (Ideal.mul_mem_left _ _ hz')
  have hfil := Acris.pdFil_le_fil p hmem
  have hdvd_bdr : (algebraMap Ainf BdRPlus (xi (p := p))) ^ p ∣
      algebraMap Ainf BdRPlus (a - (p : Ainf (p := p)) * b) := by
    simpa [Acris.fil, Ideal.mem_comap, Ideal.mem_span_singleton, Acris.toBdRPlus_ofAinf] using hfil
  have hdvd_bplus : (algebraMap Ainf BPlus (xi (p := p))) ^ p ∣
      algebraMap Ainf BPlus (a - (p : Ainf (p := p)) * b) :=
    BdRPlus.xi_pow_dvd_iff.mp hdvd_bdr
  have hdvd_ainf : xi (p := p) ^ p ∣ a - (p : Ainf (p := p)) * b :=
    xi_pow_dvd_of_algebraMap_BPlus_dvd hdvd_bplus
  have h1 := map_dvd (WittVector.constantCoeff (p := p) (R := OFlat (p := p))) hdvd_ainf
  simpa [map_pow, map_sub, map_mul, map_natCast, CharP.cast_eq_zero] using h1

/-- Every element of `Acris.pdFil r` (for `r ≤ p`) decomposes as `ofAinf (xi ^ r * b) + z` with
`b : Ainf` and `z ∈ Acris.pdFil p`. -/
lemma Acris.exists_xi_pow_mul_ofAinf_add_mem_pdFil_p {r : ℕ} (hr : r ≤ p)
    {x : Acris (p := p)} (hx : x ∈ Acris.pdFil (p := p) r) :
    ∃ (b : Ainf (p := p)) (z : Acris (p := p)),
      z ∈ Acris.pdFil (p := p) p ∧ x = Acris.ofAinf (xi (p := p) ^ r * b) + z := by
  obtain ⟨a, z, hz, rfl⟩ := Acris.exists_ofAinf_add_mem_pdFil x
  have ha_pd : Acris.ofAinf a ∈ Acris.pdFil (p := p) r := by
    have hz_r : z ∈ Acris.pdFil (p := p) r := Acris.pdFil_antitone hr hz
    simpa using Submodule.sub_mem _ hx hz_r
  have ha_fil := Acris.pdFil_le_fil r ha_pd
  have hdvd_bdr : (algebraMap Ainf BdRPlus (xi (p := p))) ^ r ∣ algebraMap Ainf BdRPlus a := by
    simpa [Acris.fil, Ideal.mem_comap, Ideal.mem_span_singleton, Acris.toBdRPlus_ofAinf] using ha_fil
  have hdvd_bplus : (algebraMap Ainf BPlus (xi (p := p))) ^ r ∣ algebraMap Ainf BPlus a :=
    BdRPlus.xi_pow_dvd_iff.mp hdvd_bdr
  obtain ⟨b, rfl⟩ := xi_pow_dvd_of_algebraMap_BPlus_dvd hdvd_bplus
  exact ⟨b, z, hz, rfl⟩

/-- **Filtration-Adapted `ℤ_[p]`-Basis for Finite Free `p`-Saturated `FLModule`s:**
Every finite free `p`-saturated `M : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p` of rank `d` admits
a `ℤ_[p]`-basis `b : Module.Basis (Fin d) ℤ_[p] M.Carrier` and weights `w : Fin d → ℕ` with
`w j < p - 1` such that `x ∈ M.fil i ↔ ∀ j, w j < i → b.repr x j = 0`. -/
theorem FLModule.exists_adaptedBasis_zp
    (M : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p)
    [Module.Finite ℤ_[p] M.Carrier] [Module.Free ℤ_[p] M.Carrier]
    (hsat_p : ∀ (i : ℕ) (x : M.Carrier), (p : ℤ_[p]) • x ∈ M.fil i → x ∈ M.fil i) :
    ∃ (b : Module.Basis (Fin (Module.finrank ℤ_[p] M.Carrier)) ℤ_[p] M.Carrier)
      (w : Fin (Module.finrank ℤ_[p] M.Carrier) → ℕ),
      (∀ j, w j < p - 1) ∧
      (∀ (i : ℕ) (x : M.Carrier), x ∈ M.fil i ↔ ∀ j, w j < i → b.repr x j = 0) := by
  -- Helper: any `p`-saturated submodule `N ≤ M.Carrier` has torsion-free quotient `M / N`,
  -- hence for any `N₁ ≤ N₂` with `N₁` `p`-saturated, `N₂ / N₁` is finitely generated and
  -- torsion-free over the PID `ℤ_[p]`, hence free.
  have hfree_quot : ∀ (N₁ N₂ : Submodule ℤ_[p] M.Carrier),
      (∀ x : M.Carrier, (p : ℤ_[p]) • x ∈ N₁ → x ∈ N₁) →
      Module.Free ℤ_[p] (N₂ ⧸ N₁.comap N₂.subtype) := by
    intro N₁ N₂ hsat1
    have : Module.Finite ℤ_[p] (N₂ ⧸ N₁.comap N₂.subtype) := inferInstance
    have : NoZeroSMulDivisors ℤ_[p] (N₂ ⧸ N₁.comap N₂.subtype) := by
      refine ⟨fun {c q} hcq => ?_⟩
      by_cases hc : c = 0
      · exact Or.inl hc
      · right
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        have hmem : c • x.1 ∈ N₁ := by
          have h0 : Submodule.Quotient.mk (c • x) = (0 : N₂ ⧸ N₁.comap N₂.subtype) := hcq
          rw [Submodule.Quotient.mk_eq_zero] at h0
          exact h0
        have hu : (p : ℤ_[p]) ^ c.valuation * (PadicInt.unitCoeff hc : ℤ_[p]) = c := by
          rw [mul_comm]; exact (PadicInt.unitCoeff_spec hc).symm
        have hpow_sat : ∀ (k : ℕ) (y : M.Carrier), ((p : ℤ_[p]) ^ k) • y ∈ N₁ → y ∈ N₁ := by
          intro k
          induction k with
          | zero => intro y hy; simpa using hy
          | succ k ih =>
            intro y hy
            apply ih
            apply hsat1
            rwa [← mul_smul, ← _root_.pow_succ']
        have hux : (PadicInt.unitCoeff hc : ℤ_[p]) • x.1 ∈ N₁ := by
          apply hpow_sat c.valuation
          rw [← mul_smul, hu]
          exact hmem
        have hx : x.1 ∈ N₁ := by
          have h1 := N₁.smul_mem (PadicInt.unitCoeff hc)⁻¹.val hux
          rwa [← mul_smul, Units.inv_mul, one_smul] at h1
        exact (Submodule.Quotient.mk_eq_zero _).mpr hx
    exact Module.free_of_finite_type_torsion_free'
  -- Downward induction: for every `k ≤ p - 1`, `M.fil (p - 1 - k)` has an adapted `ℤ_[p]`-basis.
  have hind : ∀ k : ℕ, k ≤ p - 1 →
      ∃ (ι : Type) (_ : Fintype ι) (b : Module.Basis ι ℤ_[p] (M.fil (p - 1 - k)))
        (w : ι → ℕ),
        (∀ j, p - 1 - k ≤ w j ∧ w j < p - 1) ∧
        (∀ (i : ℕ) (x : M.fil (p - 1 - k)),
          x.1 ∈ M.fil i ↔ ∀ j, w j < i → b.repr x j = 0) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hbot : M.fil (p - 1 - 0) = ⊥ := by simpa using M.fil_top
      have hsub : Subsingleton (M.fil (p - 1 - 0)) := by
        refine ⟨fun a b => Subtype.ext ?_⟩
        have ha : a.1 = 0 := (Submodule.mem_bot ℤ_[p]).mp (hbot ▸ a.2)
        have hb : b.1 = 0 := (Submodule.mem_bot ℤ_[p]).mp (hbot ▸ b.2)
        exact ha.trans hb.symm
      refine ⟨PEmpty, inferInstance, Module.Basis.empty _, PEmpty.elim,
        fun j => j.elim, fun i x => ?_⟩
      have hx0 : x.1 = 0 := (Submodule.mem_bot ℤ_[p]).mp (hbot ▸ x.2)
      simp [hx0]
    | succ k ih =>
      intro hk
      obtain ⟨ι₁, hfin₁, b₁, w₁, hw₁, hfil₁⟩ := ih (by omega)
      let r : ℕ := p - 1 - (k + 1)
      have hr_succ : r + 1 = p - 1 - k := by omega
      have hle : M.fil (r + 1) ≤ M.fil r := M.fil_antitone (Nat.le_succ r)
      let Nsub : Submodule ℤ_[p] (M.fil r) := (M.fil (r + 1)).comap (M.fil r).subtype
      have : Module.Free ℤ_[p] (M.fil r ⧸ Nsub) := hfree_quot (M.fil (r + 1)) (M.fil r) (hsat_p (r + 1))
      have : Module.Finite ℤ_[p] (M.fil r ⧸ Nsub) := inferInstance
      let d₂ := Module.finrank ℤ_[p] (M.fil r ⧸ Nsub)
      let bQ : Module.Basis (Fin d₂) ℤ_[p] (M.fil r ⧸ Nsub) := Module.finBasis ℤ_[p] _
      -- Lift each `bQ j` to `lift j : M.fil r`.
      choose lift hlift using fun j : Fin d₂ => Submodule.Quotient.mk_surjective Nsub (bQ j)
      let sec : (M.fil r ⧸ Nsub) →ₗ[ℤ_[p]] M.fil r := bQ.constr ℤ_[p] lift
      have hsec_mkQ : ∀ q, Submodule.mkQ Nsub (sec q) = q := by
        intro q
        rw [← bQ.sum_repr q, map_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, map_smul, Module.Basis.constr_basis, Submodule.mkQ_apply, hlift j]
      -- Build basis of `M.fil r` indexed by `ι₁ ⊕ Fin d₂`.
      have hb1_mem_r1 : ∀ j : ι₁, (b₁ j).1 ∈ M.fil (r + 1) := fun j => hr_succ.symm ▸ (b₁ j).2
      let v : ι₁ ⊕ Fin d₂ → M.fil r :=
        Sum.elim (fun j => ⟨(b₁ j).1, hle (hb1_mem_r1 j)⟩) lift
      let w : ι₁ ⊕ Fin d₂ → ℕ := Sum.elim w₁ (fun _ => r)
      have hli : LinearIndependent ℤ_[p] v := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have hq0 : Submodule.mkQ Nsub (∑ j, g j • v j) = 0 := by rw [hg, map_zero]
        rw [map_sum, Fintype.sum_sum_type] at hq0
        have hleft0 : ∑ j : ι₁, Submodule.mkQ Nsub (g (Sum.inl j) • v (Sum.inl j)) = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [map_smul, Submodule.mkQ_apply]
          have h0 : (Submodule.Quotient.mk (v (Sum.inl j)) : M.fil r ⧸ Nsub) = 0 :=
            (Submodule.Quotient.mk_eq_zero Nsub).mpr (hb1_mem_r1 j)
          rw [h0, smul_zero]
        rw [hleft0, zero_add] at hq0
        have hright : ∑ j : Fin d₂, g (Sum.inr j) • bQ j = 0 := by
          simpa [v, map_smul, Submodule.mkQ_apply, hlift] using hq0
        have hg_inr : ∀ j : Fin d₂, g (Sum.inr j) = 0 :=
          Fintype.linearIndependent_iff.mp bQ.linearIndependent _ hright
        have hleft : ∑ j : ι₁, g (Sum.inl j) • (b₁ j) = 0 := by
          apply Subtype.ext
          have h1 : (∑ j : ι₁, g (Sum.inl j) • v (Sum.inl j)).1 = 0 := by
            have h2 := congrArg Subtype.val hg
            rw [Fintype.sum_sum_type] at h2
            simpa [hg_inr] using h2
          simpa [v] using h1
        have hg_inl : ∀ j : ι₁, g (Sum.inl j) = 0 :=
          Fintype.linearIndependent_iff.mp b₁.linearIndependent _ hleft
        rintro (j | j)
        · exact hg_inl j
        · exact hg_inr j
      have hspan : ⊤ ≤ Submodule.span ℤ_[p] (Set.range v) := by
        intro x _
        let q := Submodule.mkQ Nsub x
        let y : M.fil r := x - sec q
        have hy_mem : y.1 ∈ M.fil (p - 1 - k) := by
          have h0 : Submodule.mkQ Nsub y = 0 := by
            rw [map_sub, hsec_mkQ, sub_self]
          exact hr_succ ▸ (Submodule.Quotient.mk_eq_zero Nsub).mp h0
        let y' : M.fil (p - 1 - k) := ⟨y.1, hy_mem⟩
        have hy_span : y ∈ Submodule.span ℤ_[p] (Set.range v) := by
          have hy_eq : y = ∑ j : ι₁, b₁.repr y' j • v (Sum.inl j) := by
            apply Subtype.ext
            have h1 := congrArg Subtype.val (b₁.sum_repr y').symm
            rw [AddSubmonoidClass.coe_finsetSum] at h1 ⊢
            exact h1
          rw [hy_eq]
          exact Submodule.sum_mem _ fun j _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl j, rfl⟩)
        have hsec_span : sec q ∈ Submodule.span ℤ_[p] (Set.range v) := by
          have h1 : sec q = ∑ j : Fin d₂, bQ.repr q j • v (Sum.inr j) := by
            conv_lhs => rw [← bQ.sum_repr q]
            rw [map_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [map_smul, Module.Basis.constr_basis]; rfl
          rw [h1]
          exact Submodule.sum_mem _ fun j _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr j, rfl⟩)
        have hx_eq : x = y + sec q := (sub_add_cancel x (sec q)).symm
        rw [hx_eq]
        exact Submodule.add_mem _ hy_span hsec_span
      let b : Module.Basis (ι₁ ⊕ Fin d₂) ℤ_[p] (M.fil r) := Module.Basis.mk hli hspan
      refine ⟨ι₁ ⊕ Fin d₂, inferInstance, b, w, ?_, ?_⟩
      · rintro (j | j)
        · exact ⟨by have := (hw₁ j).1; dsimp [w]; omega, (hw₁ j).2⟩
        · exact ⟨by dsimp [w]; omega, by dsimp [w, r]; omega⟩
      · intro i x
        by_cases hi : i ≤ r
        · constructor
          · intro _ j hj
            exfalso
            rcases j with j | j
            · have := (hw₁ j).1; dsimp [w] at hj; omega
            · dsimp [w] at hj; omega
          · intro _
            exact M.fil_antitone hi x.2
        · have hi_ge : r + 1 ≤ i := by omega
          constructor
          · intro hx_i
            have hx_r1 : x.1 ∈ M.fil (p - 1 - k) := hr_succ ▸ M.fil_antitone hi_ge hx_i
            let x' : M.fil (p - 1 - k) := ⟨x.1, hx_r1⟩
            have hrepr : ∀ j : ι₁ ⊕ Fin d₂,
                b.repr x j = Sum.elim (b₁.repr x') (fun _ => 0) j := by
              have hsum : ∑ j : ι₁ ⊕ Fin d₂, Sum.elim (b₁.repr x') (fun _ => 0) j • b j = x := by
                rw [Fintype.sum_sum_type]
                simp only [Sum.elim_inl, Sum.elim_inr, zero_smul, Finset.sum_const_zero, add_zero]
                apply Subtype.ext
                have h1 := congrArg Subtype.val (b₁.sum_repr x')
                rw [AddSubmonoidClass.coe_finsetSum] at h1 ⊢
                simpa [b, v, x'] using h1
              intro j
              have h2 := congrArg (fun z => b.repr z j) hsum
              rw [map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single j] at h2
              · simpa [b.repr_self] using h2.symm
              · intro j' _ hj'
                simp [b.repr_self, hj']
              · intro h; exact absurd (Finset.mem_univ j) h
            intro j hj
            rw [hrepr j]
            rcases j with j | j
            · exact (hfil₁ i x').mp hx_i j hj
            · rfl
          · intro hzero
            have hzero_inr : ∀ j : Fin d₂, b.repr x (Sum.inr j) = 0 := fun j =>
              hzero (Sum.inr j) (by dsimp [w]; omega)
            have hx_sum : x = ∑ j : ι₁, b.repr x (Sum.inl j) • v (Sum.inl j) := by
              have h1 := (b.sum_repr x).symm
              rw [Fintype.sum_sum_type] at h1
              have h2 : ∑ j : Fin d₂, b.repr x (Sum.inr j) • b (Sum.inr j) = 0 :=
                Finset.sum_eq_zero fun j _ => by rw [hzero_inr j, zero_smul]
              rw [h2, add_zero] at h1
              simpa [b] using h1
            have hx_r1 : x.1 ∈ M.fil (p - 1 - k) := by
              rw [hx_sum, AddSubmonoidClass.coe_finsetSum]
              refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (b₁ j).2
            let x' : M.fil (p - 1 - k) := ⟨x.1, hx_r1⟩
            have hrepr_inl : ∀ j : ι₁, b₁.repr x' j = b.repr x (Sum.inl j) := by
              have hx'_eq : x' = ∑ j : ι₁, b.repr x (Sum.inl j) • b₁ j := by
                apply Subtype.ext
                have h1 := congrArg Subtype.val hx_sum
                rw [AddSubmonoidClass.coe_finsetSum] at h1 ⊢
                exact h1
              intro j
              rw [hx'_eq, map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single j]
              · simp [b₁.repr_self]
              · intro j' _ hj'
                simp [b₁.repr_self, hj']
              · intro h; exact absurd (Finset.mem_univ j) h
            exact (hfil₁ i x').mpr fun j hj => by rw [hrepr_inl j]; exact hzero (Sum.inl j) hj
  obtain ⟨ι, hfin, b₀, w₀, hw₀, hfil₀⟩ := hind (p - 1) le_rfl
  have htop : M.fil (p - 1 - (p - 1)) = ⊤ := by simp [M.fil_zero]
  let eTop : M.fil (p - 1 - (p - 1)) ≃ₗ[ℤ_[p]] M.Carrier :=
    (LinearEquiv.ofEq _ _ htop).trans Submodule.topEquiv
  let bM : Module.Basis ι ℤ_[p] M.Carrier := b₀.map eTop
  have hcard : Fintype.card ι = Module.finrank ℤ_[p] M.Carrier := by
    rw [Module.finrank_eq_card_basis bM]
  let eqFin : ι ≃ Fin (Module.finrank ℤ_[p] M.Carrier) := Fintype.equivFinOfCardEq hcard
  let b : Module.Basis (Fin (Module.finrank ℤ_[p] M.Carrier)) ℤ_[p] M.Carrier := bM.reindex eqFin
  let w : Fin (Module.finrank ℤ_[p] M.Carrier) → ℕ := fun j => w₀ (eqFin.symm j)
  refine ⟨b, w, fun j => (hw₀ (eqFin.symm j)).2, fun i x => ?_⟩
  have hx' := hfil₀ i (eTop.symm x)
  have hval : (eTop.symm x).1 = x := rfl
  rw [hval] at hx'
  rw [hx']
  constructor
  · intro h j hj
    have := h (eqFin.symm j) hj
    simpa [b, bM] using this
  · intro h j hj
    have := h (eqFin j) (by simpa [w] using hj)
    simpa [b, bM] using this

end Section1Prelims

/-! ============================================================================================
## Section 2: Mixed-Weight `cyclicSimple` Cardinality & `|T_1| = p^d`
============================================================================================ -/

section Section2ModPCardinality

variable {p : ℕ} [hp : ThePrime p]

/-- Helper: `ϖ := WittVector.constantCoeff (xi (p := p))` is nonzero and not a unit in `OFlat (p := p)`. -/
private lemma OFlat.varpi_ne_zero :
    WittVector.constantCoeff (p := p) (xi (p := p)) ≠ 0 := by
  intro h0
  have hmu : WittVector.constantCoeff (p := p) (mu (p := p)) =
      WittVector.constantCoeff (p := p) (xi (p := p)) *
      WittVector.constantCoeff (p := p) (tau (p := p)) := by
    rw [← map_mul, xi_mul_tau]
  rw [h0, zero_mul] at hmu
  exact constantCoeff_mu_ne_zero hmu

private lemma OFlat.varpi_not_isUnit :
    ¬ IsUnit (WittVector.constantCoeff (p := p) (xi (p := p))) := by
  intro hu
  have hmu_eq_tau_pow : WittVector.constantCoeff (p := p) (mu (p := p)) =
      (WittVector.constantCoeff (p := p) (tau (p := p))) ^ p := by
    rw [← frobEnd_tau, constantCoeff_frobEnd]
  have hmu_eq_xi_tau : WittVector.constantCoeff (p := p) (xi (p := p)) *
      WittVector.constantCoeff (p := p) (tau (p := p)) =
      WittVector.constantCoeff (p := p) (mu (p := p)) := by
    rw [← map_mul, xi_mul_tau]
  have htau_ne : WittVector.constantCoeff (p := p) (tau (p := p)) ≠ 0 := by
    intro h0
    have hmu0 : WittVector.constantCoeff (p := p) (mu (p := p)) = 0 := by
      rw [hmu_eq_tau_pow, h0, zero_pow hp.out.ne_zero]
    exact constantCoeff_mu_ne_zero hmu0
  have hxi_eq : WittVector.constantCoeff (p := p) (xi (p := p)) =
      (WittVector.constantCoeff (p := p) (tau (p := p))) ^ (p - 1) := by
    apply mul_right_cancel₀ htau_ne
    rw [hmu_eq_xi_tau, hmu_eq_tau_pow, ← pow_succ, Nat.sub_add_cancel hp.out.pos]
  rw [hxi_eq] at hu
  have htau_u : IsUnit (WittVector.constantCoeff (p := p) (tau (p := p))) :=
    isUnit_of_dvd_unit (dvd_pow_self _ (by have := hp.out.two_le; omega)) hu
  have hunit_tau : IsUnit (tau (p := p)) :=
    Ainf.isUnit_iff_isUnit_constantCoeff.mpr htau_u
  have hunit_zero : IsUnit (0 : WittVector p (IsLocalRing.ResidueField (OFlat (p := p)))) := by
    simpa [toWittResidue_tau] using hunit_tau.map (toWittResidue (p := p))
  exact not_isUnit_zero hunit_zero

/-- Helper: in `OFlat (p := p)`, if `ϖ ^ p ∣ a ^ p` then `ϖ ∣ a`. -/
private lemma OFlat.varpi_dvd_of_pow_p_dvd_pow_p {a : OFlat (p := p)}
    (h : (WittVector.constantCoeff (p := p) (xi (p := p))) ^ p ∣ a ^ p) :
    WittVector.constantCoeff (p := p) (xi (p := p)) ∣ a := by
  rcases h with ⟨q, hq⟩
  obtain ⟨s, rfl⟩ := OFlat.exists_pth_root (p := p) q
  have hpow : a ^ p = (WittVector.constantCoeff (p := p) (xi (p := p)) * s) ^ p := by
    rw [mul_pow, hq]
  exact ⟨s, frobenius_inj (OFlat (p := p)) p hpow⟩

/-- Helper: in `A_cris / p`, `ofAinf (frobEnd (teichmuller a))` depends only on `a mod ϖ`. -/
private lemma AcrisMod.ofAinf_frobEnd_teichmuller_eq_of_varpi_dvd {a b : OFlat (p := p)}
    (h : WittVector.constantCoeff (p := p) (xi (p := p)) ∣ a - b) :
    AcrisMod.mk (p := p) 1 (Acris.ofAinf (frobEnd (WittVector.teichmuller p a))) =
      AcrisMod.mk (p := p) 1 (Acris.ofAinf (frobEnd (WittVector.teichmuller p b))) := by
  have : Fact p.Prime := ⟨hp.out⟩
  rcases h with ⟨s, hs⟩
  -- `diff := teich a - teich b - xi * teich s` has `coeff 0 = 0`, hence `diff = p * w` in `Ainf`.
  let diff : Ainf (p := p) :=
    WittVector.teichmuller p a - WittVector.teichmuller p b - xi (p := p) * WittVector.teichmuller p s
  have hcc0 : diff.coeff 0 = 0 := by
    change WittVector.constantCoeff (p := p) diff = 0
    simp only [diff, map_sub, map_mul]
    change a - b - WittVector.constantCoeff (p := p) (xi (p := p)) * s = 0
    rw [hs, sub_self]
  let w' : Ainf (p := p) := WittVector.mk p (fun m => diff.coeff (m + 1))
  have hwV : WittVector.verschiebung w' = diff := by
    ext m; cases m with
    | zero => rw [WittVector.verschiebung_coeff_zero]; exact hcc0.symm
    | succ m => rw [WittVector.verschiebung_coeff_succ, WittVector.coeff_mk]
  have hperf_OFlat : Function.Surjective (frobenius (OFlat (p := p)) p) :=
    fun z => OFlat.exists_pth_root (p := p) z
  obtain ⟨qA, hqA⟩ := WittVector.frobenius_surjective_of_perfect p hperf_OFlat w'
  have hdiff_p : diff = (p : Ainf (p := p)) * qA := by
    rw [← hwV, ← hqA, WittVector.verschiebung_frobenius, mul_comm]
  have hteich_eq : WittVector.teichmuller p a - WittVector.teichmuller p b =
      xi (p := p) * WittVector.teichmuller p s + (p : Ainf (p := p)) * qA := by
    linear_combination hdiff_p
  -- Apply `frobEnd` and note `AcrisMod.mk 1 (Acris.ofAinf (frobEnd xi)) = 0`.
  have hfrob_xi : AcrisMod.mk (p := p) 1 (Acris.ofAinf (frobEnd (xi (p := p)))) = 0 := by
    -- `frobEnd xi - xi ^ p` has `coeff 0 = 0`, hence is `p * q₁` in `Ainf`.
    let dxi : Ainf (p := p) := frobEnd (xi (p := p)) - xi (p := p) ^ p
    have hdxi0 : dxi.coeff 0 = 0 := by
      change WittVector.constantCoeff (p := p) dxi = 0
      simp only [dxi, map_sub, map_pow, constantCoeff_frobEnd, sub_self]
    let dxi' : Ainf (p := p) := WittVector.mk p (fun m => dxi.coeff (m + 1))
    have hdxiV : WittVector.verschiebung dxi' = dxi := by
      ext m; cases m with
      | zero => rw [WittVector.verschiebung_coeff_zero]; exact hdxi0.symm
      | succ m => rw [WittVector.verschiebung_coeff_succ, WittVector.coeff_mk]
    obtain ⟨qxi, hqxi⟩ := WittVector.frobenius_surjective_of_perfect p hperf_OFlat dxi'
    have hdxi_p : frobEnd (xi (p := p)) = xi (p := p) ^ p + (p : Ainf (p := p)) * qxi := by
      have : dxi = (p : Ainf (p := p)) * qxi := by
        rw [← hdxiV, ← hqxi, WittVector.verschiebung_frobenius, mul_comm]
      linear_combination this
    rw [hdxi_p, map_add, map_pow, map_mul, map_natCast, map_add, map_mul]
    have hp0 : AcrisMod.mk (p := p) 1 (p : Acris (p := p)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [pow_one]; exact Ideal.subset_span rfl)
    have hxi_p0 : AcrisMod.mk (p := p) 1 ((Acris.ofAinf (xi (p := p))) ^ p) = 0 := by
      have hfac := Acris.factorial_mul_pd p (Acris.ofAinf (xi (p := p))) Acris.ofAinf_xi_mem_pdIdeal
      rw [← hfac, map_mul]
      have hpdvd : (p : Acris (p := p)) ∣ (p ! : Acris (p := p)) := by
        rcases Nat.dvd_factorial hp.out.pos le_rfl with ⟨c, hc⟩
        exact ⟨(c : Acris (p := p)), by rw [hc, Nat.cast_mul]⟩
      rcases hpdvd with ⟨c, hc⟩
      rw [hc, map_mul, hp0, zero_mul, zero_mul]
    rw [hxi_p0, hp0, zero_mul, add_zero]
  have hsub : AcrisMod.mk (p := p) 1 (Acris.ofAinf (frobEnd (WittVector.teichmuller p a))) -
      AcrisMod.mk (p := p) 1 (Acris.ofAinf (frobEnd (WittVector.teichmuller p b))) = 0 := by
    rw [← map_sub, ← map_sub, ← map_sub, hteich_eq, map_add, map_mul, map_mul, map_natCast,
      map_add, map_mul, map_mul, map_natCast, map_add, map_mul, map_mul, hfrob_xi, zero_mul, zero_add]
    have hp0 : AcrisMod.mk (p := p) 1 (p : Acris (p := p)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [pow_one]; exact Ideal.subset_span rfl)
    rw [hp0, zero_mul]
  exact sub_eq_zero.mp hsub

/-- Helper: in `A_cris / p`, `ofAinf a = ofAinf (teichmuller (a.coeff 0))`. -/
private lemma AcrisMod.ofAinf_eq_teichmuller (a : Ainf (p := p)) :
    AcrisMod.mk (p := p) 1 (Acris.ofAinf a) =
      AcrisMod.mk (p := p) 1 (Acris.ofAinf (WittVector.teichmuller p (WittVector.constantCoeff a))) := by
  have : Fact p.Prime := ⟨hp.out⟩
  let diff : Ainf (p := p) := a - WittVector.teichmuller p (WittVector.constantCoeff a)
  have hcc0 : diff.coeff 0 = 0 := by
    change WittVector.constantCoeff (p := p) diff = 0
    simp only [diff, map_sub]
    change a.coeff 0 - (WittVector.teichmuller p (a.coeff 0)).coeff 0 = 0
    rw [WittVector.teichmuller_coeff_zero, sub_self]
  let w' : Ainf (p := p) := WittVector.mk p (fun m => diff.coeff (m + 1))
  have hwV : WittVector.verschiebung w' = diff := by
    ext m; cases m with
    | zero => rw [WittVector.verschiebung_coeff_zero]; exact hcc0.symm
    | succ m => rw [WittVector.verschiebung_coeff_succ, WittVector.coeff_mk]
  have hperf_OFlat : Function.Surjective (frobenius (OFlat (p := p)) p) :=
    fun z => OFlat.exists_pth_root (p := p) z
  obtain ⟨qA, hqA⟩ := WittVector.frobenius_surjective_of_perfect p hperf_OFlat w'
  have hdiff_p : a - WittVector.teichmuller p (WittVector.constantCoeff a) = (p : Ainf (p := p)) * qA := by
    change diff = _
    rw [← hwV, ← hqA, WittVector.verschiebung_frobenius, mul_comm]
  apply sub_eq_zero.mp
  rw [← map_sub, ← map_sub, hdiff_p, map_mul, map_natCast, map_mul]
  have hp0 : AcrisMod.mk (p := p) 1 (p : Acris (p := p)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [pow_one]; exact Ideal.subset_span rfl)
  rw [hp0, zero_mul]

/-- Helper: `divFrob r (ofAinf (xi ^ r))` is a unit in `Acris` for `r < p`. -/
private lemma Acris.isUnit_divFrob_ofAinf_xi_pow (r : ℕ) (hr : r ≤ p - 1) :
    IsUnit (Acris.divFrob (p := p) r hr
      ⟨Acris.ofAinf (xi (p := p) ^ r), by
        rw [map_pow, ← Acris.factorial_mul_pd r (Acris.ofAinf (xi (p := p))) Acris.ofAinf_xi_mem_pdIdeal]
        exact Ideal.mul_mem_left _ _ (Acris.pd_xi_mem_pdFil r)⟩) := by
  have hfac := Acris.factorial_mul_pd r (Acris.ofAinf (xi (p := p))) Acris.ofAinf_xi_mem_pdIdeal
  have hsub : (⟨Acris.ofAinf (xi (p := p) ^ r), by
      rw [map_pow, ← hfac]
      exact Ideal.mul_mem_left _ _ (Acris.pd_xi_mem_pdFil r)⟩ : Acris.pdFil (p := p) r) =
      (r ! : ℤ_[p]) • ⟨Acris.pd r (Acris.ofAinf (xi (p := p))) Acris.ofAinf_xi_mem_pdIdeal,
        Acris.pd_xi_mem_pdFil r⟩ := by
    apply Subtype.ext
    change Acris.ofAinf (xi (p := p) ^ r) = (r ! : ℤ_[p]) • _
    rw [map_pow, Algebra.smul_def, map_natCast, hfac]
  rw [hsub, map_smul, Algebra.smul_def, map_natCast]
  have hfac_not_dvd : ¬ p ∣ r ! := by
    rw [hp.out.dvd_factorial]
    have := hp.out.two_le; omega
  have hfac_unit_zp : IsUnit (r ! : ℤ_[p]) := by
    have hne : (r ! : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    have hspec := PadicInt.unitCoeff_spec hne
    by_cases hv : (r ! : ℤ_[p]).valuation = 0
    · rw [hv, pow_zero, mul_one] at hspec
      rw [hspec]
      exact (PadicInt.unitCoeff hne).isUnit
    · exfalso
      have hdvd : (p : ℤ_[p]) ∣ (r ! : ℤ_[p]) := by
        rw [hspec]
        exact dvd_mul_of_dvd_right (dvd_pow_self _ hv) _
      rcases hdvd with ⟨q, hq⟩
      have hmod := congrArg (PadicInt.toZMod (p := p)) hq
      rw [map_natCast, map_mul, map_natCast, ZMod.natCast_self, zero_mul] at hmod
      exact hfac_not_dvd ((ZMod.natCast_eq_zero_iff (r !) p).mp hmod)
  have hfac_unit_acris : IsUnit (r ! : Acris (p := p)) := by
    simpa [map_natCast] using hfac_unit_zp.map (algebraMap ℤ_[p] (Acris (p := p)))
  exact hfac_unit_acris.mul (Acris.isUnit_divFrob_pd_xi r hr)

/-- Helper: the set `F_d = { c : OFlat (p := p) // c ^ (p ^ d) = c }` is finite of cardinality `p ^ d`
and every `a : OFlat` with `ϖ ∣ a ^ (p ^ d) - a` is congruent mod `ϖ` to some `ζ ∈ F_d`. -/
private lemma OFlat.frobeniusFixed_card_and_approx (d : ℕ) (hd : 0 < d) :
    Finite { c : OFlat (p := p) // c ^ (p ^ d) = c } ∧
    Nat.card { c : OFlat (p := p) // c ^ (p ^ d) = c } = p ^ d ∧
    ∀ a : OFlat (p := p),
      WittVector.constantCoeff (p := p) (xi (p := p)) ∣ a ^ (p ^ d) - a →
      ∃ c : { c : OFlat (p := p) // c ^ (p ^ d) = c },
        WittVector.constantCoeff (p := p) (xi (p := p)) ∣ a - c.1 := by
  classical
  have : Fact p.Prime := ⟨hp.out⟩
  have : IsAbsIntegrallyClosed (OFlat (p := p)) := OFlat.isAbsIntegrallyClosed
  let R := OFlat (p := p)
  let K := FractionRing R
  have : IsAlgClosed K := isAlgClosed_fractionRing_OFlat (p := p)
  have : CharP K p := charP_of_injective_algebraMap (IsFractionRing.injective R K) p
  -- Work with `P_K := X ^ (p ^ d) - X : K[X]`, which is separable and splits in `K`.
  let P_K : Polynomial K := Polynomial.X ^ (p ^ d) - Polynomial.X
  have hpd_gt1 : 1 < p ^ d := one_lt_pow₀ hp.out.one_lt (by omega)
  have hPK_deg : P_K.natDegree = p ^ d := by
    refine Polynomial.natDegree_eq_of_degree_eq_some ?_
    rw [Polynomial.degree_sub_eq_left_of_degree_lt]
    · simp
    · simp; exact_mod_cast hpd_gt1
  have hPK_monic : P_K.Monic :=
    (Polynomial.monic_X_pow (p ^ d)).sub_of_left (by simp; exact_mod_cast hpd_gt1)
  have hPK_sep : P_K.Separable := by
    refine ⟨0, -1, ?_⟩
    have hderiv : Polynomial.derivative P_K = -1 := by
      change Polynomial.derivative (Polynomial.X ^ (p ^ d) - Polynomial.X : Polynomial K) = -1
      rw [map_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X]
      have hcast : ((p ^ d : ℕ) : K) = 0 := by
        rw [Nat.cast_pow, CharP.cast_eq_zero K p, zero_pow (by omega)]
      rw [hcast, map_zero, zero_mul, zero_sub]
    rw [hderiv]; ring
  -- Every root of `P_K` in `K` lies in `R` (since `P_K` is monic over `R` and `R` is integrally closed).
  have hroot_in_R : ∀ r : K, r ^ (p ^ d) = r → ∃ c : R, algebraMap R K c = r := by
    intro r hr
    let P_R : Polynomial R := Polynomial.X ^ (p ^ d) - Polynomial.X
    have hPR_monic : P_R.Monic :=
      (Polynomial.monic_X_pow (p ^ d)).sub_of_left (by simp; exact_mod_cast hpd_gt1)
    have hPR_eval : Polynomial.aeval r P_R = 0 := by
      simp [P_R, hr]
    exact IsIntegrallyClosed.isIntegral_iff.mp ⟨P_R, hPR_monic, hPR_eval⟩
  -- Equivalence `{ c : R // c ^ (p^d) = c } ≃ P_K.roots.toFinset`.
  have hmem_roots : ∀ r : K, r ∈ P_K.roots ↔ r ^ (p ^ d) = r := fun r => by
    rw [Polynomial.mem_roots hPK_monic.ne_zero, Polynomial.IsRoot.def]
    simp [P_K, sub_eq_zero]
  let e : { c : R // c ^ (p ^ d) = c } ≃ P_K.roots.toFinset :=
    { toFun := fun c => ⟨algebraMap R K c.1, Multiset.mem_toFinset.mpr ((hmem_roots _).mpr (by
        rw [← map_pow, c.2]))⟩
      invFun := fun r =>
        let hr := (hmem_roots r.1).mp (Multiset.mem_toFinset.mp r.2)
        ⟨(hroot_in_R r.1 hr).choose, IsFractionRing.injective R K (by
          rw [map_pow, (hroot_in_R r.1 hr).choose_spec, hr])⟩
      left_inv := fun c => Subtype.ext (IsFractionRing.injective R K (by
        dsimp only
        exact (hroot_in_R (algebraMap R K c.1) (by rw [← map_pow, c.2])).choose_spec))
      right_inv := fun r => Subtype.ext (by
        dsimp only
        exact (hroot_in_R r.1 ((hmem_roots r.1).mp (Multiset.mem_toFinset.mp r.2))).choose_spec) }
  have hnodup : P_K.roots.Nodup := Polynomial.nodup_roots hPK_sep
  have hcard_roots : P_K.roots.toFinset.card = p ^ d := by
    rw [Multiset.toFinset_card_of_nodup hnodup, (IsAlgClosed.splits P_K).natDegree_eq_card_roots.symm, hPK_deg]
  have hfin : Finite { c : R // c ^ (p ^ d) = c } := Finite.of_equiv _ e.symm
  have hcard : Nat.card { c : R // c ^ (p ^ d) = c } = p ^ d := by
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, hcard_roots]
  refine ⟨hfin, hcard, ?_⟩
  -- For the third part: `a ^ (p^d) - a = ∏ c ∈ F_d, (a - c)` in `R`.
  intro a ha
  -- Over `K`, `P_K = ∏ r ∈ P_K.roots.toFinset, (X - C r)`, so `a^(p^d) - a = ∏ c, (a - c.1)`.
  have hprod_K : algebraMap R K (a ^ (p ^ d) - a) =
      ∏ r ∈ P_K.roots.toFinset, (algebraMap R K a - r) := by
    have h1 := (IsAlgClosed.splits P_K).eq_prod_roots
    rw [hPK_monic.leadingCoeff, map_one, one_mul] at h1
    have h2 := congrArg (Polynomial.eval (algebraMap R K a)) h1
    simp only [P_K, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_multiset_prod, Multiset.map_map, Function.comp_def,
      Polynomial.eval_C] at h2
    rw [map_sub, map_pow, h2]
    change (P_K.roots.map (fun x => algebraMap R K a - x)).prod =
      (P_K.roots.toFinset.val.map (fun x => algebraMap R K a - x)).prod
    rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup]
  let : Fintype { c : R // c ^ (p ^ d) = c } := Fintype.ofFinite _
  have hprod_R : a ^ (p ^ d) - a = ∏ c : { c : R // c ^ (p ^ d) = c }, (a - c.1) := by
    apply IsFractionRing.injective R K
    rw [hprod_K, map_prod]
    symm
    have h1 := Fintype.prod_equiv e (fun c => algebraMap R K (a - c.1))
      (fun r : P_K.roots.toFinset => algebraMap R K a - r.1) (fun c => by simp [e])
    rw [h1]
    exact Finset.prod_coe_sort P_K.roots.toFinset (fun r => algebraMap R K a - r)
  by_cases hex : ∃ c : { c : R // c ^ (p ^ d) = c }, ¬ IsUnit (a - c.1)
  · rcases hex with ⟨c₀, hc₀⟩
    refine ⟨c₀, ?_⟩
    have hother_unit : ∀ c : { c : R // c ^ (p ^ d) = c }, c ≠ c₀ → IsUnit (a - c.1) := by
      intro c hne
      have hdiff_ne : c₀.1 - c.1 ≠ 0 := sub_ne_zero.mpr (fun h => hne (Subtype.ext h.symm))
      have hdiff_fix : (c₀.1 - c.1) ^ (p ^ d) = c₀.1 - c.1 := by
        rw [sub_pow_char_pow, c₀.2, c.2]
      have hdiff_unit : IsUnit (c₀.1 - c.1) := by
        have h1 : (c₀.1 - c.1) * ((c₀.1 - c.1) ^ (p ^ d - 1) - 1) = 0 := by
          rw [mul_sub, mul_one, ← _root_.pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ p ^ d), hdiff_fix, sub_self]
        have h2 : (c₀.1 - c.1) ^ (p ^ d - 1) = 1 :=
          sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hdiff_ne)
        refine isUnit_iff_exists_inv.mpr ⟨(c₀.1 - c.1) ^ (p ^ d - 2), ?_⟩
        rw [← _root_.pow_succ', show (p ^ d - 2) + 1 = p ^ d - 1 by omega, h2]
      have hsum : a - c.1 = (a - c₀.1) + (c₀.1 - c.1) := by ring
      rw [hsum]
      by_contra hnu
      have hm1 : a - c₀.1 ∈ IsLocalRing.maximalIdeal R := (IsLocalRing.mem_maximalIdeal _).mpr hc₀
      have hm2 : (a - c₀.1) + (c₀.1 - c.1) ∈ IsLocalRing.maximalIdeal R :=
        (IsLocalRing.mem_maximalIdeal _).mpr hnu
      have hm3 : c₀.1 - c.1 ∈ IsLocalRing.maximalIdeal R := by
        have hsub : (a - c₀.1) + (c₀.1 - c.1) - (a - c₀.1) = c₀.1 - c.1 := by ring
        rw [← hsub]
        exact Submodule.sub_mem _ hm2 hm1
      exact ((IsLocalRing.mem_maximalIdeal _).mp hm3) hdiff_unit
    have hprod_split : a ^ (p ^ d) - a =
        (a - c₀.1) * ∏ c ∈ Finset.univ.erase c₀, (a - c.1) := by
      rw [hprod_R, ← Finset.mul_prod_erase Finset.univ (fun c => a - c.1) (Finset.mem_univ c₀)]
    have hrest_unit : IsUnit (∏ c ∈ Finset.univ.erase c₀, (a - c.1)) :=
      Finset.prod_induction _ (fun x : R => IsUnit x) (fun _ _ ha hb => ha.mul hb) isUnit_one
        (fun c hc => hother_unit c (Finset.ne_of_mem_erase hc))
    rw [hprod_split] at ha
    rcases hrest_unit.exists_right_inv with ⟨uinv, huinv⟩
    rcases ha with ⟨q, hq⟩
    refine ⟨q * uinv, ?_⟩
    set P := ∏ c ∈ Finset.univ.erase c₀, (a - c.1)
    calc a - c₀.1 = (a - c₀.1) * (P * uinv) := by rw [huinv, mul_one]
      _ = ((a - c₀.1) * P) * uinv := by ring
      _ = WittVector.constantCoeff (p := p) (xi (p := p)) * (q * uinv) := by rw [hq]; ring
  · push Not at hex
    have hprod_unit : IsUnit (a ^ (p ^ d) - a) := by
      rw [hprod_R]
      exact Finset.prod_induction _ (fun x : R => IsUnit x) (fun _ _ ha hb => ha.mul hb) isUnit_one
        (fun c _ => hex c)
    exact absurd (isUnit_of_dvd_unit ha hprod_unit) (OFlat.varpi_not_isUnit (p := p))

/-- Helper: cyclic scaling factors `α : Fin d → OFlat` satisfying
`(α j) ^ p = (w₀ j).val * ϖ ^ (r (finNext hd j)) * α (finNext hd j)` and `¬ (ϖ ∣ α j)` for all `j`. -/
private lemma OFlat.exists_cyclic_scaling (d : ℕ) (hd : 0 < d)
    (r : Fin d → ℕ) (hr : ∀ j : Fin d, r j < p - 1)
    (w₀ : Fin d → (OFlat (p := p))ˣ) :
    let ϖ := WittVector.constantCoeff (p := p) (xi (p := p))
    ∃ α : Fin d → OFlat (p := p),
      (∀ j : Fin d, (α j) ^ p = (w₀ j).val * ϖ ^ (r (finNext hd j)) * α (finNext hd j)) ∧
      (∀ j : Fin d, ¬ (ϖ ∣ α j)) := by
  have : Fact p.Prime := ⟨hp.out⟩
  have : IsAbsIntegrallyClosed (OFlat (p := p)) := OFlat.isAbsIntegrallyClosed
  let ϖ : OFlat (p := p) := WittVector.constantCoeff (p := p) (xi (p := p))
  let idx : ℕ → Fin d := fun m => ⟨m % d, Nat.mod_lt m hd⟩
  have hidx_next : ∀ m : ℕ, idx (m + 1) = finNext hd (idx m) := fun m => by
    ext; simp [idx, finNext, Nat.add_mod]
  let W : ℕ → (OFlat (p := p))ˣ := Nat.rec 1 (fun m prev => prev ^ p * w₀ (idx m))
  let E : ℕ → ℕ := Nat.rec 0 (fun m prev => p * prev + r (idx (m + 1)))
  -- Bound: `E m * (p - 1) ≤ (p - 2) * (p ^ m - 1)` for all `m`.
  have hE_bound : ∀ m : ℕ, E m * (p - 1) ≤ (p - 2) * (p ^ m - 1) := by
    intro m
    induction m with
    | zero => simp [E]
    | succ m ih =>
      have hrm : r (idx (m + 1)) ≤ p - 2 := by have := hr (idx (m + 1)); omega
      have hpm : 1 ≤ p ^ m := Nat.one_le_pow m p hp.out.pos
      have hstep : E (m + 1) * (p - 1) = p * (E m * (p - 1)) + r (idx (m + 1)) * (p - 1) := by
        dsimp [E]; ring
      rw [hstep]
      calc p * (E m * (p - 1)) + r (idx (m + 1)) * (p - 1)
          ≤ p * ((p - 2) * (p ^ m - 1)) + (p - 2) * (p - 1) :=
            Nat.add_le_add (Nat.mul_le_mul_left p ih) (Nat.mul_le_mul_right (p - 1) hrm)
        _ = (p - 2) * (p * (p ^ m - 1) + (p - 1)) := by ring
        _ = (p - 2) * (p ^ (m + 1) - 1) := by
            congr 1
            have hp1 : 1 ≤ p := hp.out.pos
            zify [hpm, hp1, Nat.one_le_pow (m + 1) p hp.out.pos]
            rw [_root_.pow_succ']
            ring
  have hEd_lt : E d < p ^ d - 1 := by
    have hb := hE_bound d
    have hp1 : 0 < p - 1 := by have := hp.out.two_le; omega
    have hp2 : p - 2 < p - 1 := by have := hp.out.two_le; omega
    have hpd : 0 < p ^ d - 1 := Nat.sub_pos_of_lt (one_lt_pow₀ hp.out.one_lt (by omega))
    nlinarith
  -- Solve `α₀ ^ (p ^ d - 1) = (W d).val * ϖ ^ (E d)` in `OFlat`.
  let N : ℕ := p ^ d - 1
  have hN_pos : 0 < N := Nat.sub_pos_of_lt (one_lt_pow₀ hp.out.one_lt (by omega))
  let Q : Polynomial (OFlat (p := p)) := Polynomial.X ^ N - Polynomial.C ((W d).val * ϖ ^ (E d))
  have hQ_monic : Q.Monic :=
    (Polynomial.monic_X_pow N).sub_of_left
      (lt_of_le_of_lt Polynomial.degree_C_le (by simp; exact_mod_cast hN_pos))
  have hQ_nd : Q.natDegree = N := by
    refine Polynomial.natDegree_eq_of_degree_eq_some ?_
    rw [Polynomial.degree_sub_eq_left_of_degree_lt]
    · simp
    · exact lt_of_le_of_lt Polynomial.degree_C_le (by simp; exact_mod_cast hN_pos)
  obtain ⟨α₀, hα₀_root⟩ := IsAbsIntegrallyClosed.exists_root Q hQ_monic (by rw [hQ_nd]; exact hN_pos)
  have hα₀_pow : α₀ ^ N = (W d).val * ϖ ^ (E d) :=
    sub_eq_zero.mp (by simpa [Q, Polynomial.IsRoot.def] using hα₀_root)
  have hα₀_pd : α₀ ^ (p ^ d) = (W d).val * ϖ ^ (E d) * α₀ := by
    have h1 : p ^ d = N + 1 := (Nat.sub_add_cancel (Nat.one_le_pow d p hp.out.pos)).symm
    rw [h1, pow_succ, hα₀_pow]
  -- Define `αBack k` walking backwards from `d`.
  let αBack : ℕ → OFlat (p := p) :=
    Nat.rec α₀ (fun k prev =>
      (OFlat.exists_pth_root (p := p)
        ((w₀ (idx (d - 1 - k))).val * ϖ ^ (r (idx (d - k))) * prev)).choose)
  have hαBack_succ : ∀ k : ℕ,
      (αBack (k + 1)) ^ p = (w₀ (idx (d - 1 - k))).val * ϖ ^ (r (idx (d - k))) * αBack k :=
    fun k => (OFlat.exists_pth_root (p := p)
      ((w₀ (idx (d - 1 - k))).val * ϖ ^ (r (idx (d - k))) * αBack k)).choose_spec
  -- Invariant: `((W (d - k)).val * ϖ ^ (E (d - k)) * αBack k) ^ (p ^ k) = α₀ ^ (p ^ d)` for `k ≤ d`.
  have hinv : ∀ k : ℕ, k ≤ d →
      ((W (d - k)).val * ϖ ^ (E (d - k)) * αBack k) ^ (p ^ k) = α₀ ^ (p ^ d) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Nat.sub_zero, pow_zero, pow_one, αBack]
      exact hα₀_pd.symm
    | succ k ih =>
      intro hk
      set m := d - (k + 1)
      have hm1 : m + 1 = d - k := by omega
      have hm_eq : d - 1 - k = m := by omega
      have hstep : ((W m).val * ϖ ^ (E m) * αBack (k + 1)) ^ p =
          (W (m + 1)).val * ϖ ^ (E (m + 1)) * αBack k := by
        rw [mul_pow, mul_pow, ← pow_mul, hαBack_succ k, hm_eq, show d - k = m + 1 from hm1.symm]
        change (W m).val ^ p * ϖ ^ (E m * p) * ((w₀ (idx m)).val * ϖ ^ (r (idx (m + 1))) * αBack k) =
          ((W m).val ^ p * (w₀ (idx m)).val) * ϖ ^ (p * E m + r (idx (m + 1))) * αBack k
        rw [mul_comm (E m) p, pow_add]
        ring
      rw [_root_.pow_succ', pow_mul, hstep, hm1]
      exact ih (by omega)
  have hαBack_d : αBack d = α₀ := by
    have hpow_inj : ∀ (m : ℕ) (x y : OFlat (p := p)), x ^ (p ^ m) = y ^ (p ^ m) → x = y := by
      intro m
      induction m with
      | zero => intro x y h; simpa using h
      | succ m ihm =>
        intro x y h
        rw [pow_succ, pow_mul, pow_mul] at h
        exact ihm x y (frobenius_inj (OFlat (p := p)) p h)
    apply hpow_inj d
    have h := hinv d le_rfl
    simpa [W, E] using h
  -- Define `α j = if j.val = 0 then α₀ else αBack (d - j.val)`.
  let α : Fin d → OFlat (p := p) := fun j => if j.val = 0 then α₀ else αBack (d - j.val)
  have hα_eq : ∀ j : Fin d, (α j) ^ p = (w₀ j).val * ϖ ^ (r (finNext hd j)) * α (finNext hd j) := by
    intro j
    by_cases hj0 : j.val = 0
    · have hj_eq : j = ⟨0, hd⟩ := Fin.ext hj0
      by_cases hd1 : d = 1
      · have hnext0 : finNext hd j = j := by ext; omega
        have hspec := hαBack_succ 0
        rw [zero_add] at hspec
        have hα0_eq : αBack 1 = α₀ := by simpa [hd1] using hαBack_d
        have hidx0 : idx (d - 1 - 0) = j := by ext; simp [idx, hj0, hd1]
        have hidx1 : idx (d - 0) = j := by ext; simp [idx, hj0]
        simp only [α, hj0, ↓reduceIte, hnext0]
        rw [← hα0_eq, hspec, hidx0, hidx1, hα0_eq]
        rfl
      · have hnext_val : (finNext hd j).val = 1 := by simp [finNext, hj0, Nat.mod_eq_of_lt (by omega : 1 < d)]
        have hspec := hαBack_succ (d - 1)
        have hstep1 : d - 1 + 1 = d := by omega
        have hidx0 : idx (d - 1 - (d - 1)) = j := by ext; simp [idx, hj0]
        have hidx1 : idx (d - (d - 1)) = finNext hd j := by
          ext; simp [idx, hnext_val, show d - (d - 1) = 1 by omega, Nat.mod_eq_of_lt (by omega : 1 < d)]
        rw [hstep1, hidx0, hidx1] at hspec
        simp only [α, hj0, ↓reduceIte, hnext_val, show (1 : ℕ) ≠ 0 by omega]
        rw [← hαBack_d]
        exact hspec
    · have hj_pos : 0 < j.val := Nat.pos_of_ne_zero hj0
      set k := d - 1 - j.val
      have hk1 : k + 1 = d - j.val := by omega
      have hspec := hαBack_succ k
      have hidx_j : idx (d - 1 - k) = j := by
        ext; simp [idx, show d - 1 - k = j.val by omega, Nat.mod_eq_of_lt j.isLt]
      have hidx_next_j : idx (d - k) = finNext hd j := by
        have hdk : d - k = j.val + 1 := by omega
        rw [hdk, hidx_next j.val]
        congr 1
        ext; simp [idx, Nat.mod_eq_of_lt j.isLt]
      by_cases hjlast : j.val + 1 = d
      · have hk0 : k = 0 := by omega
        have hnext0 : (finNext hd j).val = 0 := by simp [finNext, hjlast]
        simp only [α, hj0, ↓reduceIte, hnext0]
        rw [← hk1, hspec, hidx_j, hidx_next_j, hk0]
        rfl
      · have hnext_val : (finNext hd j).val = j.val + 1 := by
          simp [finNext, Nat.mod_eq_of_lt (by omega : j.val + 1 < d)]
        have hnext_ne : (finNext hd j).val ≠ 0 := by omega
        have hdk_eq : d - (finNext hd j).val = k := by omega
        simp only [α, hj0, ↓reduceIte, hnext_ne, hdk_eq]
        rw [← hk1, hspec, hidx_j, hidx_next_j]
  -- Show `∀ j, ¬ (ϖ ∣ α j)`.
  have hnot_dvd : ∀ j : Fin d, ¬ (ϖ ∣ α j) := by
    -- First show `¬ (ϖ ∣ α ⟨0, hd⟩)`.
    have hnot0 : ¬ (ϖ ∣ α ⟨0, hd⟩) := by
      intro hdvd0
      have hdvd0' : ϖ ∣ α₀ := by simpa [α] using hdvd0
      have hdvdN : ϖ ^ N ∣ α₀ ^ N := pow_dvd_pow_of_dvd hdvd0' N
      rw [hα₀_pow] at hdvdN
      rcases hdvdN with ⟨q, hq⟩
      have hsplit : ϖ ^ N = ϖ ^ (E d) * ϖ ^ (N - E d) := by
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt hEd_lt)]
      rw [hsplit, mul_assoc] at hq
      have hcancel : (W d).val = ϖ ^ (N - E d) * q := by
        apply mul_left_cancel₀ (pow_ne_zero (E d) (OFlat.varpi_ne_zero (p := p)))
        linear_combination hq
      have hvarpi_dvd_W : ϖ ∣ (W d).val :=
        (dvd_pow_self ϖ (by omega : N - E d ≠ 0)).trans ⟨q, hcancel⟩
      exact OFlat.varpi_not_isUnit (p := p) (isUnit_of_dvd_unit hvarpi_dvd_W (W d).isUnit)
    -- Step: `ϖ ∣ α j → ϖ ∣ α (finNext hd j)`.
    have hstep_dvd : ∀ j : Fin d, ϖ ∣ α j → ϖ ∣ α (finNext hd j) := by
      intro j hdvd
      have hdvd_p : ϖ ^ p ∣ (α j) ^ p := pow_dvd_pow_of_dvd hdvd p
      rw [hα_eq j] at hdvd_p
      have hle_p : r (finNext hd j) + 1 ≤ p := by have := hr (finNext hd j); omega
      have hdvd_r1 : ϖ ^ (r (finNext hd j) + 1) ∣ (w₀ j).val * ϖ ^ (r (finNext hd j)) * α (finNext hd j) :=
        (pow_dvd_pow ϖ hle_p).trans hdvd_p
      rcases hdvd_r1 with ⟨q, hq⟩
      have hcancel : (w₀ j).val * α (finNext hd j) = ϖ * q := by
        apply mul_left_cancel₀ (pow_ne_zero (r (finNext hd j)) (OFlat.varpi_ne_zero (p := p)))
        rw [pow_succ] at hq
        linear_combination hq
      refine ⟨(w₀ j).inv * q, ?_⟩
      calc α (finNext hd j) = (w₀ j).inv * ((w₀ j).val * α (finNext hd j)) := by
              rw [← mul_assoc, (w₀ j).inv_val, one_mul]
        _ = (w₀ j).inv * (ϖ * q) := by rw [hcancel]
        _ = ϖ * ((w₀ j).inv * q) := by ring
    -- Iterate `finNext` `d - j.val` times to reach `⟨0, hd⟩`.
    have hiter : ∀ (m : ℕ) (j : Fin d), ϖ ∣ α j → ϖ ∣ α ((finNext hd)^[m] j) := by
      intro m
      induction m with
      | zero => intro j hj; exact hj
      | succ m ihm =>
        intro j hj
        rw [Function.iterate_succ_apply']
        exact hstep_dvd _ (ihm j hj)
    intro j hj
    have hreach : (finNext hd)^[d - j.val] j = ⟨0, hd⟩ := by
      have hiter_val : ∀ m : ℕ, ((finNext hd)^[m] j).val = (j.val + m) % d := by
        intro m
        induction m with
        | zero => simp [Nat.mod_eq_of_lt j.isLt]
        | succ m ihm =>
          rw [Function.iterate_succ_apply']
          simp only [finNext, ihm, Nat.mod_add_mod, add_assoc]
      ext
      rw [hiter_val, Nat.add_sub_of_le (le_of_lt j.isLt), Nat.mod_self]
    exact hnot0 (hreach ▸ hiter (d - j.val) j hj)
  exact ⟨α, hα_eq, hnot_dvd⟩

/-- Helper: lifts a unit of `OFlat` to a unit of `AcrisMod 1` via Teichmüller lift.
Marked irreducible to prevent `whnf` from unfolding `Units.map` during rewriting. -/
private def acrisModUnitOfOFlat (u : (OFlat (p := p))ˣ) : (AcrisMod (p := p) 1)ˣ :=
  Units.map (AcrisMod.mk (p := p) 1).toMonoidHom
    (Units.map (Acris.ofAinf (p := p)).toMonoidHom
      (Units.map (WittVector.teichmuller p) u))

private lemma acrisModUnitOfOFlat_val (u : (OFlat (p := p))ˣ) :
    (acrisModUnitOfOFlat (p := p) u).val =
      AcrisMod.mk (p := p) 1 (Acris.ofAinf (WittVector.teichmuller p u.val)) := rfl

private lemma acrisModUnitOfOFlat_inv (u : (OFlat (p := p))ˣ) :
    (acrisModUnitOfOFlat (p := p) u).inv =
      AcrisMod.mk (p := p) 1 (Acris.ofAinf (WittVector.teichmuller p u.inv)) := rfl

attribute [irreducible] acrisModUnitOfOFlat

set_option maxHeartbeats 1600000 in
/-- Helper: constructs a `TcrisHom (cyclicSimpleWittModOne ...) P` from any cyclic solution `s`. -/
private lemma TcrisHom.exists_of_cyclicSol
    {k : Type*} [Field k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p))
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p) (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (d : ℕ) (hd : 0 < d) (r : Fin d → ℕ) (hr : ∀ j : Fin d, r j < p - 1) (u : kˣ)
    (s : ∀ j : Fin d, (AcrisMod.fil (p := p) 1 (r j)).restrictScalars ℤ_[p])
    (hs : ∀ j : Fin d, AcrisMod.divFrob (p := p) 1 (r j) (Nat.le_of_lt (hr j)) (s j) =
      (acrisModUnitOfOFlat (p := p)
        (if (finNext hd j).val = 0 then Units.map ι.toMonoidHom u else 1)).val * (s (finNext hd j)).1) :
    haveI : Fact p.Prime := ⟨hp.out⟩
    ∃ t : TcrisHom (FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r hr u)
      (AcrisModUnramTarget (p := p) ι 1 ψ hfix),
      ∀ j : Fin d, t.toLinearMap (Pi.single j (1 : k) : Fin d → k) = (s j).1 := by
  have : Fact p.Prime := ⟨hp.out⟩
  let eq1 : WittMod p k 1 ≃+* k := WittMod.equivModOne p hperf
  let M := FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r hr u
  let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
  let v₀ : Fin d → (OFlat (p := p))ˣ := fun j =>
    if (finNext hd j).val = 0 then Units.map ι.toMonoidHom u else 1
  let v : Fin d → (AcrisMod (p := p) 1)ˣ := fun j => acrisModUnitOfOFlat (p := p) (v₀ j)
  have hv_eq : ∀ j : Fin d, (v j).val =
      if (finNext hd j).val = 0 then AcrisMod.ofWittMod (p := p) ι 1 (eq1.symm u.val) else 1 := by
    intro j
    rw [show (v j).val = AcrisMod.mk (p := p) 1 (Acris.ofAinf (WittVector.teichmuller p (v₀ j).val)) from
      acrisModUnitOfOFlat_val (v₀ j)]
    by_cases hj : (finNext hd j).val = 0
    · simp only [hj, ↓reduceIte, v₀, Units.coe_map]
      have hu_eq : eq1.symm u.val = WittMod.mk p k 1 (WittVector.teichmuller p u.val) := by
        apply eq1.injective
        rw [RingEquiv.apply_symm_apply, WittMod.equivModOne_mk, WittVector.teichmuller_coeff_zero]
      rw [hu_eq, AcrisMod.ofWittMod_mk]
      change AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p (ι u.val))) =
        AcrisMod.mk 1 (Acris.ofAinf (WittVector.map ι (WittVector.teichmuller p u.val)))
      rw [WittVector.map_teichmuller]
    · simp only [hj, ↓reduceIte, v₀, Units.val_one, map_one]
  let fLin : M.Carrier →ₗ[WittMod p k 1] P.Carrier :=
    { toFun := fun (w : Fin d → k) =>
        ∑ j : Fin d, AcrisMod.ofWittMod (p := p) ι 1 (eq1.symm (w j)) * (s j).1
      map_add' := fun (w₁ w₂ : Fin d → k) => by
        change ∑ j : Fin d, AcrisMod.ofWittMod (p := p) ι 1 (eq1.symm (w₁ j + w₂ j)) * (s j).1 =
          (∑ j : Fin d, AcrisMod.ofWittMod (p := p) ι 1 (eq1.symm (w₁ j)) * (s j).1) +
          (∑ j : Fin d, AcrisMod.ofWittMod (p := p) ι 1 (eq1.symm (w₂ j)) * (s j).1)
        simp only [map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c (w : Fin d → k) => by
        simp only [RingHom.id_apply]
        change ∑ j : Fin d, AcrisMod.ofWittMod (p := p) ι 1 (eq1.symm (eq1 c * w j)) * (s j).1 =
          AcrisMod.ofWittMod (p := p) ι 1 c *
            ∑ j : Fin d, AcrisMod.ofWittMod (p := p) ι 1 (eq1.symm (w j)) * (s j).1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, RingEquiv.symm_apply_apply, map_mul, mul_assoc] }
  let t : TcrisHom M P :=
    { toLinearMap := fLin
      map_fil := fun i hi => by
        rintro _ ⟨w, hw, rfl⟩
        change ∑ j : Fin d, AcrisMod.ofWittMod (p := p) ι 1 (eq1.symm ((w : Fin d → k) j)) * (s j).1 ∈
          AcrisMod.fil (p := p) 1 i
        refine Submodule.sum_mem _ fun j _ => ?_
        by_cases hji : r j < i
        · rw [hw j hji, map_zero, map_zero, zero_mul]; exact Submodule.zero_mem _
        · exact Ideal.mul_mem_left _ _ (AcrisMod.fil_antitone 1 (by omega : i ≤ r j) (s j).2)
      comm_divFrob := fun i hi w => by
        let w' : Fin d → k := w.1
        have hw' : ∀ j, r j < i → w' j = 0 := w.2
        have hLHS : fLin (M.divFrob i w) =
            ∑ j : Fin d, if r j = i then
              AcrisMod.ofWittMod (p := p) ι 1 (eq1.symm ((w' j) ^ p)) *
                ((v j).val * (s (finNext hd j)).1)
            else 0 := by
          change ∑ l : Fin d,
            AcrisMod.ofWittMod (p := p) ι 1 (eq1.symm ((M.divFrob i w : Fin d → k) l)) * (s l).1 = _
          let eNext : Fin d ≃ Fin d :=
            { toFun := finNext hd, invFun := finPrev hd,
              left_inv := finPrev_finNext hd, right_inv := finNext_finPrev hd }
          rw [← Equiv.sum_comp eNext]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hval : (M.divFrob i w : Fin d → k) (finNext hd j) =
              if r j = i then (if (finNext hd j).val = 0 then u.val else 1) * (w' j) ^ p else 0 := by
            change (if r (finPrev hd (finNext hd j)) = i then
              (if (finNext hd j).val = 0 then u.val else 1) * (w' (finPrev hd (finNext hd j))) ^ p
              else 0) = _
            rw [finPrev_finNext]
          dsimp [eNext]
          rw [hval]
          by_cases hri : r j = i
          · simp only [hri, ↓reduceIte]
            have hmul_eq :
                AcrisMod.ofWittMod (p := p) ι 1
                  (eq1.symm ((if (finNext hd j).val = 0 then u.val else 1) * (w' j) ^ p)) =
                AcrisMod.ofWittMod (p := p) ι 1 (eq1.symm ((w' j) ^ p)) * (v j).val := by
              rw [hv_eq j]
              by_cases hj : (finNext hd j).val = 0
              · simp only [hj, ↓reduceIte, map_mul]
                exact mul_comm _ _
              · simp only [hj, ↓reduceIte, one_mul, mul_one]
            exact (congrArg (· * (s (finNext hd j)).1) hmul_eq).trans (mul_assoc _ _ _)
          · simp [hri]
        have hterm_mem : ∀ j : Fin d,
            AcrisMod.ofWittMod (p := p) ι 1 (eq1.symm (w' j)) * (s j).1 ∈ AcrisMod.fil (p := p) 1 i := fun j => by
          by_cases hji : r j < i
          · rw [hw' j hji, map_zero, map_zero, zero_mul]; exact Submodule.zero_mem _
          · exact Ideal.mul_mem_left _ _ (AcrisMod.fil_antitone 1 (by omega : i ≤ r j) (s j).2)
        have hfLin_mem : fLin w.1 ∈ P.fil i := by
          change ∑ j : Fin d, AcrisMod.ofWittMod (p := p) ι 1 (eq1.symm (w' j)) * (s j).1 ∈
            AcrisMod.fil (p := p) 1 i
          exact Submodule.sum_mem _ fun j _ => hterm_mem j
        have hRHS : P.divFrob i hi ⟨fLin w.1, hfLin_mem⟩ =
            ∑ j : Fin d, if r j = i then
              AcrisMod.ofWittMod (p := p) ι 1 (eq1.symm ((w' j) ^ p)) *
                AcrisMod.divFrob (p := p) 1 (r j) (Nat.le_of_lt (hr j)) (s j)
            else 0 := by
          have hsum_sub : (⟨fLin w.1, hfLin_mem⟩ : P.fil i) =
              ∑ j : Fin d, ⟨AcrisMod.ofWittMod (p := p) ι 1 (eq1.symm (w' j)) * (s j).1, hterm_mem j⟩ := by
            apply Subtype.ext
            rw [AddSubmonoidClass.coe_finsetSum]; rfl
          rw [hsum_sub, map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hri : r j = i
          · simp only [hri, ↓reduceIte]
            subst hri
            have hsm : (⟨AcrisMod.ofWittMod (p := p) ι 1 (eq1.symm (w' j)) * (s j).1, hterm_mem j⟩ :
                P.fil (r j)) =
                (eq1.symm (w' j)) • (⟨(s j).1, (s j).2⟩ : P.fil (r j)) := Subtype.ext rfl
            rw [hsm, map_smulₛₗ]
            have hfrob_eq : WittMod.frob p k 1 (eq1.symm (w' j)) = eq1.symm ((w' j) ^ p) := by
              apply eq1.injective
              rw [WittMod.equivModOne_frob, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, frobenius_def]
            rw [hfrob_eq]; rfl
          · simp only [hri, ↓reduceIte]
            by_cases hlt : r j < i
            · have h0 : (⟨AcrisMod.ofWittMod (p := p) ι 1 (eq1.symm (w' j)) * (s j).1, hterm_mem j⟩ :
                  P.fil i) = 0 := Subtype.ext (by
                change AcrisMod.ofWittMod (p := p) ι 1 (eq1.symm (w' j)) * (s j).1 = 0
                rw [hw' j hlt, eq1.symm.map_zero, (AcrisMod.ofWittMod (p := p) ι 1).map_zero, zero_mul])
              rw [h0, map_zero]; rfl
            · have hgt : i + 1 ≤ r j := by omega
              have hmem1 : AcrisMod.ofWittMod (p := p) ι 1 (eq1.symm (w' j)) * (s j).1 ∈
                  AcrisMod.fil (p := p) 1 (i + 1) :=
                Ideal.mul_mem_left _ _ (AcrisMod.fil_antitone 1 hgt (s j).2)
              have hsucc := P.divFrob_succ i (by have := hr j; omega) ⟨_, hmem1⟩
              have hp0 : ∀ z : AcrisMod (p := p) 1, p • z = 0 := fun z => by
                rw [nsmul_eq_mul, show (p : AcrisMod (p := p) 1) = 0 from by
                  simpa [pow_one] using AcrisMod.natCast_p_pow_eq_zero' (p := p) 1, zero_mul]
              exact hsucc.trans (hp0 _)
        rw [hLHS, hRHS]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hri : r j = i
        · simp only [hri, ↓reduceIte, hs j]; rfl
        · simp only [hri, ↓reduceIte]; rfl }
  refine ⟨t, fun j => ?_⟩
  change ∑ l : Fin d, AcrisMod.ofWittMod (p := p) ι 1 (eq1.symm ((Pi.single j (1 : k) : Fin d → k) l)) *
      (s l).1 = (s j).1
  rw [Finset.sum_eq_single j]
  · rw [Pi.single_eq_same, map_one, map_one, one_mul]
  · intro l _ hlj
    rw [Pi.single_eq_of_ne hlj, map_zero, map_zero, zero_mul]
  · intro h'; exact absurd (Finset.mem_univ j) h'

/-- Helper: identifies `TcrisHom (cyclicSimpleWittModOne k hperf d hd r hr u) P` with the
explicit cyclic solution space `Sol` in `A_cris / p`. -/
private theorem TcrisHom.nonempty_equivCyclicSol
    {k : Type*} [Field k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p))
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p) (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (d : ℕ) (hd : 0 < d) (r : Fin d → ℕ) (hr : ∀ j : Fin d, r j < p - 1) (u : kˣ) :
    haveI : Fact p.Prime := ⟨hp.out⟩
    let v₀ : Fin d → (OFlat (p := p))ˣ := fun j =>
      if (finNext hd j).val = 0 then Units.map ι.toMonoidHom u else 1
    let v : Fin d → (AcrisMod (p := p) 1)ˣ := fun j => acrisModUnitOfOFlat (p := p) (v₀ j)
    Nonempty (TcrisHom (FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r hr u)
      (AcrisModUnramTarget (p := p) ι 1 ψ hfix) ≃
    { x : ∀ j : Fin d, (AcrisMod.fil (p := p) 1 (r j)).restrictScalars ℤ_[p] //
      ∀ j : Fin d, AcrisMod.divFrob (p := p) 1 (r j) (Nat.le_of_lt (hr j)) (x j) =
        (v j).val * (x (finNext hd j)).1 }) := by
  have : Fact p.Prime := ⟨hp.out⟩
  let eq1 : WittMod p k 1 ≃+* k := WittMod.equivModOne p hperf
  let M := FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r hr u
  let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
  let v₀ : Fin d → (OFlat (p := p))ˣ := fun j =>
    if (finNext hd j).val = 0 then Units.map ι.toMonoidHom u else 1
  let v : Fin d → (AcrisMod (p := p) 1)ˣ := fun j => acrisModUnitOfOFlat (p := p) (v₀ j)
  have hv_eq : ∀ j : Fin d, (v j).val =
      if (finNext hd j).val = 0 then AcrisMod.ofWittMod (p := p) ι 1 (eq1.symm u.val) else 1 := by
    intro j
    rw [show (v j).val = AcrisMod.mk (p := p) 1 (Acris.ofAinf (WittVector.teichmuller p (v₀ j).val)) from
      acrisModUnitOfOFlat_val (v₀ j)]
    by_cases hj : (finNext hd j).val = 0
    · simp only [hj, ↓reduceIte, v₀, Units.coe_map]
      have hu_eq : eq1.symm u.val = WittMod.mk p k 1 (WittVector.teichmuller p u.val) := by
        apply eq1.injective
        rw [RingEquiv.apply_symm_apply, WittMod.equivModOne_mk, WittVector.teichmuller_coeff_zero]
      rw [hu_eq, AcrisMod.ofWittMod_mk]
      change AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p (ι u.val))) =
        AcrisMod.mk 1 (Acris.ofAinf (WittVector.map ι (WittVector.teichmuller p u.val)))
      rw [WittVector.map_teichmuller]
    · simp only [hj, ↓reduceIte, v₀, Units.val_one, map_one]
  have hsingle_mem : ∀ j : Fin d, (Pi.single j (1 : k) : Fin d → k) ∈ M.fil (r j) := fun j l hl => by
    by_cases hlj : l = j
    · subst hlj; omega
    · exact Pi.single_eq_of_ne hlj 1
  let toSol : TcrisHom M P →
      { x : ∀ j : Fin d, (AcrisMod.fil (p := p) 1 (r j)).restrictScalars ℤ_[p] //
        ∀ j : Fin d, AcrisMod.divFrob (p := p) 1 (r j) (Nat.le_of_lt (hr j)) (x j) =
          (v j).val * (x (finNext hd j)).1 } := fun t =>
    ⟨fun j => ⟨t.toLinearMap (Pi.single j (1 : k) : Fin d → k),
        t.map_fil (r j) (Nat.le_of_lt (hr j)) ⟨Pi.single j (1 : k), hsingle_mem j, rfl⟩⟩,
     fun j => by
       have hcomm : t.toLinearMap (M.divFrob (r j) ⟨Pi.single j (1 : k), hsingle_mem j⟩) =
           AcrisMod.divFrob (p := p) 1 (r j) (Nat.le_of_lt (hr j))
             ⟨t.toLinearMap (Pi.single j (1 : k) : Fin d → k),
               t.map_fil (r j) (Nat.le_of_lt (hr j)) ⟨Pi.single j (1 : k), hsingle_mem j, rfl⟩⟩ :=
         t.comm_divFrob (r j) (Nat.le_of_lt (hr j)) ⟨Pi.single j (1 : k), hsingle_mem j⟩
       have hdivM : (M.divFrob (r j) ⟨Pi.single j (1 : k), hsingle_mem j⟩ : Fin d → k) =
           (if (finNext hd j).val = 0 then u.val else 1) • (Pi.single (finNext hd j) (1 : k) : Fin d → k) := by
         funext l
         change (if r (finPrev hd l) = r j then
           (if l.val = 0 then u.val else 1) * ((Pi.single j (1 : k) : Fin d → k) (finPrev hd l)) ^ p
           else 0) = _
         by_cases hl : l = finNext hd j
         · subst hl
           rw [finPrev_finNext, ite_eq_left_iff.mpr (fun h => absurd rfl h), Pi.single_eq_same, one_pow, mul_one]
           simp [Pi.single_eq_same]
         · have hne : finPrev hd l ≠ j := fun h => hl (by rw [← h, finNext_finPrev])
           rw [Pi.single_eq_of_ne hne, zero_pow hp.out.ne_zero, mul_zero, ite_self]
           simp [Pi.single_eq_of_ne hl]
       rw [← hcomm, hv_eq j]
       have happly : t.toLinearMap (M.divFrob (r j) ⟨Pi.single j (1 : k), hsingle_mem j⟩) =
           t.toLinearMap ((if (finNext hd j).val = 0 then u.val else 1) •
             (Pi.single (finNext hd j) (1 : k) : Fin d → k)) :=
         congrArg t.toLinearMap hdivM
       rw [happly]
       by_cases hj : (finNext hd j).val = 0
       · simp only [hj, ↓reduceIte]
         let e_next : M.Carrier := (Pi.single (finNext hd j) (1 : k) : Fin d → k)
         have hsm : (u.val • (Pi.single (finNext hd j) (1 : k) : Fin d → k) : M.Carrier) =
             (eq1.symm u.val) • e_next := by
           change u.val • (Pi.single (finNext hd j) (1 : k) : Fin d → k) =
             (eq1 (eq1.symm u.val)) • (Pi.single (finNext hd j) (1 : k) : Fin d → k)
           rw [RingEquiv.apply_symm_apply]
         rw [hsm]
         exact LinearMap.map_smul t.toLinearMap (eq1.symm u.val) e_next
       · simp only [hj, ↓reduceIte, one_smul]
         exact (one_mul _).symm⟩
  have htoSol_inj : Function.Injective toSol := by
    intro t₁ t₂ h
    ext (w : Fin d → k)
    let e_bas : Fin d → M.Carrier := fun j => (Pi.single j (1 : k) : Fin d → k)
    have hsingle : ∀ j : Fin d, t₁.toLinearMap (e_bas j) = t₂.toLinearMap (e_bas j) := fun j =>
      congrArg (fun s => (s.1 j).1) h
    have hw : (w : M.Carrier) = ∑ j : Fin d, (eq1.symm (w j)) • e_bas j := by
      funext l
      change w l = (∑ j : Fin d, (eq1 (eq1.symm (w j))) • (Pi.single j (1 : k) : Fin d → k)) l
      rw [Finset.sum_apply, Finset.sum_eq_single l]
      · simp [RingEquiv.apply_symm_apply, Pi.single_eq_same]
      · intro j _ hjl
        simp [Pi.single_eq_of_ne (Ne.symm hjl)]
      · intro h'; exact absurd (Finset.mem_univ l) h'
    rw [hw, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [LinearMap.map_smul, LinearMap.map_smul, hsingle j]
  have htoSol_surj : Function.Surjective toSol := fun s => by
    obtain ⟨t, ht⟩ := TcrisHom.exists_of_cyclicSol (p := p) hperf ι ψ hfix d hd r hr u s.1 s.2
    exact ⟨t, Subtype.ext (funext fun j => Subtype.ext (ht j))⟩
  exact ⟨Equiv.ofBijective toSol ⟨htoSol_inj, htoSol_surj⟩⟩

/-- Helper: pure `OFlat` ValuationRing lemma — if `b : Fin d → OFlat` satisfies
`ϖ ^ p ∣ (b j) ^ p - w₀ j * ϖ ^ (r (next j)) * b (next j)` and `¬ (ϖ ∣ b j)` for all `j`,
then `∃ ζ : OFlat, ζ ^ (p ^ d) = ζ ∧ ∀ j, ϖ ∣ α j * ζ ^ (p ^ j.val) - b j`. -/
private lemma OFlat.cyclic_approx_of_varpi_pow_p_dvd
    (d : ℕ) (hd : 0 < d) (r : Fin d → ℕ) (hr : ∀ j : Fin d, r j < p - 1)
    (w₀ : Fin d → (OFlat (p := p))ˣ)
    (α : Fin d → OFlat (p := p))
    (hα_eq : ∀ j : Fin d, (α j) ^ p =
      (w₀ j).val * (WittVector.constantCoeff (p := p) (xi (p := p))) ^ (r (finNext hd j)) * α (finNext hd j))
    (hα_ndvd : ∀ j : Fin d, ¬ (WittVector.constantCoeff (p := p) (xi (p := p)) ∣ α j))
    (b : Fin d → OFlat (p := p))
    (hb_rel : ∀ j : Fin d, (WittVector.constantCoeff (p := p) (xi (p := p))) ^ p ∣
      (b j) ^ p - (w₀ j).val * (WittVector.constantCoeff (p := p) (xi (p := p))) ^ (r (finNext hd j)) * b (finNext hd j))
    (hb_ndvd : ∀ j : Fin d, ¬ (WittVector.constantCoeff (p := p) (xi (p := p)) ∣ b j)) :
    ∃ ζ : { c : OFlat (p := p) // c ^ (p ^ d) = c },
      ∀ j : Fin d, WittVector.constantCoeff (p := p) (xi (p := p)) ∣
        α j * ζ.1 ^ (p ^ j.val) - b j := by
  have : Fact p.Prime := ⟨hp.out⟩
  let ϖ : OFlat (p := p) := WittVector.constantCoeff (p := p) (xi (p := p))
  obtain ⟨_, _, hFd_approx⟩ := OFlat.frobeniusFixed_card_and_approx (p := p) d hd
  have hα_dvd_b : ∀ j : Fin d, α j ∣ b j := by
    have hstep_q : ∀ (j : Fin d) (q : OFlat (p := p)),
        α j = b j * q →
        ∃ u' : (OFlat (p := p))ˣ, α (finNext hd j) = b (finNext hd j) * (u'.val * q ^ p) := by
      intro j q hq
      have hb_dvd_ϖ : b j ∣ ϖ := (ValuationRing.dvd_total ϖ (b j)).resolve_left (hb_ndvd j)
      rcases hb_dvd_ϖ with ⟨t, ht⟩
      have ht_nu : ¬ IsUnit t := by
        intro htu
        rcases htu.exists_right_inv with ⟨ti, hti⟩
        exact hb_ndvd j ⟨ti, by calc b j = (b j * t) * ti := by rw [mul_assoc, hti, mul_one]
          _ = ϖ * ti := by rw [← ht]⟩
      rcases hb_rel j with ⟨s_j, hs_j⟩
      have hunit_fac : IsUnit (1 - t ^ p * s_j) := by
        by_contra hnu
        have hm1 : 1 - t ^ p * s_j ∈ IsLocalRing.maximalIdeal (OFlat (p := p)) :=
          (IsLocalRing.mem_maximalIdeal _).mpr hnu
        have hm2 : t ^ p * s_j ∈ IsLocalRing.maximalIdeal (OFlat (p := p)) :=
          Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ ((IsLocalRing.mem_maximalIdeal _).mpr ht_nu) p hp.out.pos)
        have hm3 : (1 : OFlat (p := p)) ∈ IsLocalRing.maximalIdeal (OFlat (p := p)) := by
          have := Submodule.add_mem _ hm1 hm2
          rwa [sub_add_cancel] at this
        exact ((IsLocalRing.mem_maximalIdeal _).mp hm3) isUnit_one
      let ufac : (OFlat (p := p))ˣ := hunit_fac.unit
      have hrel_b : (w₀ j).val * ϖ ^ (r (finNext hd j)) * b (finNext hd j) = (b j) ^ p * ufac.val := by
        have hϖp : ϖ ^ p = (b j) ^ p * t ^ p := by rw [ht, mul_pow]
        have huf : ufac.val = 1 - t ^ p * s_j := rfl
        rw [huf]
        linear_combination -hs_j - s_j * hϖp
      refine ⟨ufac⁻¹, ?_⟩
      have hcancel_ne : (w₀ j).val * ϖ ^ (r (finNext hd j)) ≠ 0 :=
        mul_ne_zero (w₀ j).ne_zero (pow_ne_zero _ (OFlat.varpi_ne_zero (p := p)))
      apply mul_left_cancel₀ hcancel_ne
      calc (w₀ j).val * ϖ ^ (r (finNext hd j)) * α (finNext hd j)
          = (α j) ^ p := (hα_eq j).symm
        _ = (b j) ^ p * q ^ p := by rw [hq, mul_pow]
        _ = ((b j) ^ p * ufac.val) * (ufac⁻¹.val * q ^ p) := by
              rw [mul_assoc, ← mul_assoc ufac.val, Units.mul_inv, one_mul]
        _ = ((w₀ j).val * ϖ ^ (r (finNext hd j)) * b (finNext hd j)) * (ufac⁻¹.val * q ^ p) := by
              rw [hrel_b]
        _ = (w₀ j).val * ϖ ^ (r (finNext hd j)) * (b (finNext hd j) * (ufac⁻¹.val * q ^ p)) := by ring
    have hiter_q : ∀ (m : ℕ) (j : Fin d) (q : OFlat (p := p)),
        α j = b j * q →
        ∃ U_m : (OFlat (p := p))ˣ,
          α ((finNext hd)^[m] j) = b ((finNext hd)^[m] j) * (U_m.val * q ^ (p ^ m)) := by
      intro m
      induction m with
      | zero => intro j q hq; exact ⟨1, by simpa using hq⟩
      | succ m ihm =>
        intro j q hq
        obtain ⟨U_m, hU_m⟩ := ihm j q hq
        obtain ⟨u', hu'⟩ := hstep_q ((finNext hd)^[m] j) (U_m.val * q ^ (p ^ m)) hU_m
        rw [Function.iterate_succ_apply']
        refine ⟨u' * U_m ^ p, ?_⟩
        rw [hu', mul_pow, ← pow_mul, ← pow_succ]
        simp only [Units.val_mul, Units.val_pow_eq_pow_val]
        ring
    intro j₀
    by_contra hndvd
    have hb_dvd : b j₀ ∣ α j₀ := (ValuationRing.dvd_total (α j₀) (b j₀)).resolve_left hndvd
    rcases hb_dvd with ⟨q, hq⟩
    have hq_nu : ¬ IsUnit q := by
      intro hqu
      rcases hqu.exists_right_inv with ⟨qi, hqi⟩
      exact hndvd ⟨qi, by rw [hq, mul_assoc, hqi, mul_one]⟩
    obtain ⟨U_d, hU_d⟩ := hiter_q d j₀ q hq
    have hloop : (finNext hd)^[d] j₀ = j₀ := by
      have hiter_val : ∀ m : ℕ, ((finNext hd)^[m] j₀).val = (j₀.val + m) % d := by
        intro m
        induction m with
        | zero => simp [Nat.mod_eq_of_lt j₀.isLt]
        | succ m ihm =>
          rw [Function.iterate_succ_apply']
          simp only [finNext, ihm, Nat.mod_add_mod, add_assoc]
      ext; rw [hiter_val, Nat.add_mod_right, Nat.mod_eq_of_lt j₀.isLt]
    rw [hloop] at hU_d
    have hb_ne : b j₀ ≠ 0 := fun h0 => hb_ndvd j₀ (by rw [h0]; exact dvd_zero ϖ)
    have hq_eq : q = U_d.val * q ^ (p ^ d) := mul_left_cancel₀ hb_ne (hq.symm.trans hU_d)
    have hpd_gt1 : 1 < p ^ d := one_lt_pow₀ hp.out.one_lt (by omega)
    have hq_fac : q * (1 - U_d.val * q ^ (p ^ d - 1)) = 0 := by
      have : q * (U_d.val * q ^ (p ^ d - 1)) = U_d.val * q ^ (p ^ d) := by
        calc q * (U_d.val * q ^ (p ^ d - 1)) = U_d.val * (q * q ^ (p ^ d - 1)) := by ring
          _ = U_d.val * q ^ (p ^ d) := by rw [← _root_.pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ p ^ d)]
      linear_combination hq_eq - this
    have h1_unit : IsUnit (1 - U_d.val * q ^ (p ^ d - 1)) := by
      by_contra hnu
      have hm1 : 1 - U_d.val * q ^ (p ^ d - 1) ∈ IsLocalRing.maximalIdeal (OFlat (p := p)) :=
        (IsLocalRing.mem_maximalIdeal _).mpr hnu
      have hm2 : U_d.val * q ^ (p ^ d - 1) ∈ IsLocalRing.maximalIdeal (OFlat (p := p)) :=
        Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ ((IsLocalRing.mem_maximalIdeal _).mpr hq_nu) _ (by omega))
      have hm3 : (1 : OFlat (p := p)) ∈ IsLocalRing.maximalIdeal (OFlat (p := p)) := by
        have := Submodule.add_mem _ hm1 hm2
        rwa [sub_add_cancel] at this
      exact ((IsLocalRing.mem_maximalIdeal _).mp hm3) isUnit_one
    have hq0 : q = 0 := (mul_eq_zero.mp hq_fac).resolve_right h1_unit.ne_zero
    rw [hq0, mul_zero] at hq
    exact hα_ndvd j₀ (by rw [hq]; exact dvd_zero ϖ)
  choose c hc using hα_dvd_b
  have hc_step : ∀ j : Fin d, ϖ ∣ (c j) ^ p - c (finNext hd j) := by
    intro j
    have hdvd := hb_rel j
    rw [hc j, hc (finNext hd j), mul_pow, hα_eq j] at hdvd
    have hfac : (w₀ j).val * ϖ ^ (r (finNext hd j)) * α (finNext hd j) * (c j) ^ p -
        (w₀ j).val * ϖ ^ (r (finNext hd j)) * (α (finNext hd j) * c (finNext hd j)) =
        (w₀ j).val * ϖ ^ (r (finNext hd j)) * α (finNext hd j) * ((c j) ^ p - c (finNext hd j)) := by ring
    rw [hfac] at hdvd
    have hle2 : r (finNext hd j) + 2 ≤ p := by have := hr (finNext hd j); omega
    have hdvd2 : ϖ ^ (r (finNext hd j) + 2) ∣
        (w₀ j).val * ϖ ^ (r (finNext hd j)) * α (finNext hd j) * ((c j) ^ p - c (finNext hd j)) :=
      (pow_dvd_pow ϖ hle2).trans hdvd
    rcases hdvd2 with ⟨q, hq⟩
    have hcancel1 : (w₀ j).val * α (finNext hd j) * ((c j) ^ p - c (finNext hd j)) = ϖ ^ 2 * q := by
      apply mul_left_cancel₀ (pow_ne_zero (r (finNext hd j)) (OFlat.varpi_ne_zero (p := p)))
      rw [pow_add] at hq
      linear_combination hq
    have hα_dvd_ϖ : α (finNext hd j) ∣ ϖ :=
      (ValuationRing.dvd_total ϖ (α (finNext hd j))).resolve_left (hα_ndvd (finNext hd j))
    rcases hα_dvd_ϖ with ⟨t', ht'⟩
    have hα_ne : α (finNext hd j) ≠ 0 := fun h0 => hα_ndvd (finNext hd j) (by rw [h0]; exact dvd_zero ϖ)
    have hcancel2 : (w₀ j).val * ((c j) ^ p - c (finNext hd j)) = t' * ϖ * q := by
      apply mul_left_cancel₀ hα_ne
      have hϖ2 : ϖ ^ 2 = α (finNext hd j) * (t' * ϖ) := by rw [sq, ht']; ring
      linear_combination hcancel1 + q * hϖ2
    refine ⟨(w₀ j).inv * t' * q, ?_⟩
    calc (c j) ^ p - c (finNext hd j)
        = (w₀ j).inv * ((w₀ j).val * ((c j) ^ p - c (finNext hd j))) := by
            rw [← mul_assoc, Units.inv_val, one_mul]
      _ = (w₀ j).inv * (t' * ϖ * q) := by rw [hcancel2]
      _ = ϖ * ((w₀ j).inv * t' * q) := by ring
  let j0 : Fin d := ⟨0, hd⟩
  have htele : ∀ m : ℕ, ϖ ∣ (c j0) ^ (p ^ m) - c ((finNext hd)^[m] j0) := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [pow_succ, pow_mul, Function.iterate_succ_apply']
      have h1 : ϖ ∣ ((c j0) ^ (p ^ m)) ^ p - (c ((finNext hd)^[m] j0)) ^ p := by
        rw [← sub_pow_char]
        exact (dvd_pow_self ϖ hp.out.ne_zero).trans (pow_dvd_pow_of_dvd ihm p)
      have h2 := hc_step ((finNext hd)^[m] j0)
      have hadd := dvd_add h1 h2
      simpa [sub_add_sub_cancel] using hadd
  have hloop0 : (finNext hd)^[d] j0 = j0 := by
    have hiter_val : ∀ m : ℕ, ((finNext hd)^[m] j0).val = m % d := by
      intro m
      induction m with
      | zero => simp [j0]
      | succ m ihm =>
        rw [Function.iterate_succ_apply']
        simp only [finNext, ihm, Nat.mod_add_mod]
    ext; rw [hiter_val, Nat.mod_self]
  have htele_d : ϖ ∣ (c j0) ^ (p ^ d) - c j0 := by
    have h := htele d
    rwa [hloop0] at h
  obtain ⟨ζ, hζ⟩ := hFd_approx (c j0) htele_d
  have hζ_all : ∀ j : Fin d, ϖ ∣ c j - ζ.1 ^ (p ^ j.val) := by
    have hind_val : ∀ (m : ℕ) (hm : m < d), ϖ ∣ c ⟨m, hm⟩ - ζ.1 ^ (p ^ m) := by
      intro m
      induction m with
      | zero => intro _; rw [pow_zero, pow_one]; exact hζ
      | succ m ihm =>
        intro hm
        have hprev := ihm (by omega)
        have hnext_eq : finNext hd ⟨m, by omega⟩ = ⟨m + 1, hm⟩ := by
          ext; simp [finNext, Nat.mod_eq_of_lt hm]
        have hstep := hc_step ⟨m, by omega⟩
        rw [hnext_eq] at hstep
        have hpow : ϖ ∣ (c ⟨m, by omega⟩) ^ p - (ζ.1 ^ (p ^ m)) ^ p := by
          rw [← sub_pow_char]
          exact (dvd_pow_self ϖ hp.out.ne_zero).trans (pow_dvd_pow_of_dvd hprev p)
        rw [← pow_mul, ← pow_succ] at hpow
        have hsub := dvd_sub hpow hstep
        simpa [sub_sub_sub_cancel_left] using hsub
    intro j
    exact hind_val j.val j.isLt
  refine ⟨ζ, fun j => ?_⟩
  rw [hc j, ← mul_sub]
  have hneg : ϖ ∣ -(c j - ζ.1 ^ (p ^ j.val)) := dvd_neg.mpr (hζ_all j)
  have hneg' : ϖ ∣ ζ.1 ^ (p ^ j.val) - c j := by simpa [neg_sub] using hneg
  exact dvd_mul_of_dvd_right hneg' _

set_option maxHeartbeats 3200000 in
/-- **Mixed-Weight Cyclic Solution Cardinality (`|Sol| = p^d`):**
For any `d ≥ 1`, any weights `r : Fin d → ℕ` (`r j < p - 1`), and any Teichmüller units
`v₀ : Fin d → OFlatˣ`, the solution space `{ x : ∀ j, AcrisMod.fil 1 (r j) // divFrob (x j) = v j * x (next j) }`
is finite of exact cardinality `p ^ d`. -/
private theorem AcrisMod.cyclicSol_finite_and_natCard
    (d : ℕ) (hd : 0 < d) (r : Fin d → ℕ) (hr : ∀ j : Fin d, r j < p - 1)
    (v₀ : Fin d → (OFlat (p := p))ˣ) :
    let v : Fin d → (AcrisMod (p := p) 1)ˣ := fun j => acrisModUnitOfOFlat (p := p) (v₀ j)
    let Sol := { x : ∀ j : Fin d, (AcrisMod.fil (p := p) 1 (r j)).restrictScalars ℤ_[p] //
      ∀ j : Fin d, AcrisMod.divFrob (p := p) 1 (r j) (Nat.le_of_lt (hr j)) (x j) =
        (v j).val * (x (finNext hd j)).1 }
    Finite Sol ∧ Nat.card Sol = p ^ d := by
  have : Fact p.Prime := ⟨hp.out⟩
  let ϖ : OFlat (p := p) := WittVector.constantCoeff (p := p) (xi (p := p))
  let vA : Fin d → (Acris (p := p))ˣ := fun j =>
    Units.map (Acris.ofAinf (p := p)).toMonoidHom (Units.map (WittVector.teichmuller p) (v₀ j))
  let v : Fin d → (AcrisMod (p := p) 1)ˣ := fun j => acrisModUnitOfOFlat (p := p) (v₀ j)
  have hv_val : ∀ j : Fin d, (v j).val = AcrisMod.mk (p := p) 1 (vA j).val := fun j =>
    acrisModUnitOfOFlat_val (v₀ j)
  have hv_inv : ∀ j : Fin d, (v j).inv = AcrisMod.mk (p := p) 1 (vA j).inv := fun j =>
    acrisModUnitOfOFlat_inv (v₀ j)
  let Sol := { x : ∀ j : Fin d, (AcrisMod.fil (p := p) 1 (r j)).restrictScalars ℤ_[p] //
    ∀ j : Fin d, AcrisMod.divFrob (p := p) 1 (r j) (Nat.le_of_lt (hr j)) (x j) =
      (v j).val * (x (finNext hd j)).1 }
  -- Step 1: Unit `U j := divFrob (r j) (ofAinf (xi ^ r j))` in `Acris`, and its mod-`(pdFil p + p)` coeff `u₀ j : OFlatˣ`.
  have hxi_pow_pd : ∀ j : Fin d, Acris.ofAinf (xi (p := p) ^ (r j)) ∈ Acris.pdFil (p := p) (r j) := fun j => by
    rw [map_pow, ← Acris.factorial_mul_pd (r j) (Acris.ofAinf (xi (p := p))) Acris.ofAinf_xi_mem_pdIdeal]
    exact Ideal.mul_mem_left _ _ (Acris.pd_xi_mem_pdFil (r j))
  let U : Fin d → (Acris (p := p))ˣ := fun j =>
    (Acris.isUnit_divFrob_ofAinf_xi_pow (r j) (Nat.le_of_lt (hr j))).unit
  have hU_val : ∀ j : Fin d, (U j).val =
      Acris.divFrob (p := p) (r j) (Nat.le_of_lt (hr j)) ⟨Acris.ofAinf (xi (p := p) ^ (r j)), hxi_pow_pd j⟩ :=
    fun j => rfl
  let decU := fun j => Acris.exists_ofAinf_add_mem_pdFil (U j).val
  let uA : Fin d → Ainf (p := p) := fun j => (decU j).choose
  let zU : Fin d → Acris (p := p) := fun j => (decU j).choose_spec.choose
  have hzU : ∀ j, zU j ∈ Acris.pdFil (p := p) p := fun j => (decU j).choose_spec.choose_spec.1
  have hU_dec : ∀ j, (U j).val = Acris.ofAinf (uA j) + zU j := fun j => (decU j).choose_spec.choose_spec.2
  have hu₀_unit : ∀ j : Fin d, IsUnit (WittVector.constantCoeff (p := p) (uA j)) := by
    intro j
    obtain ⟨uAinv, zUi, hzUi, hUi_dec⟩ := Acris.exists_ofAinf_add_mem_pdFil (U j).inv
    have hprod : Acris.ofAinf (uA j * uAinv - 1) =
        -(zU j * Acris.ofAinf uAinv + Acris.ofAinf (uA j) * zUi + zU j * zUi) + (p : Acris (p := p)) * 0 := by
      have h1 : (U j).val * (U j).inv = 1 := (U j).val_inv
      rw [hU_dec j, hUi_dec] at h1
      rw [map_sub, map_mul, map_one, mul_zero, add_zero]
      linear_combination h1
    have hz_mem : -(zU j * Acris.ofAinf uAinv + Acris.ofAinf (uA j) * zUi + zU j * zUi) ∈ Acris.pdFil (p := p) p :=
      Submodule.neg_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (Ideal.mul_mem_right _ _ (hzU j)) (Ideal.mul_mem_left _ _ hzUi))
        (Ideal.mul_mem_right _ _ (hzU j)))
    have hdvd := Acris.xi_pow_p_dvd_of_ofAinf_mem_pdFil_p_add_p hz_mem hprod
    rw [map_sub, map_mul, map_one] at hdvd
    have hϖ_dvd : ϖ ∣ WittVector.constantCoeff (uA j) * WittVector.constantCoeff uAinv - 1 :=
      (dvd_pow_self ϖ hp.out.ne_zero).trans hdvd
    by_contra hnu
    have hm1 : WittVector.constantCoeff (uA j) * WittVector.constantCoeff uAinv ∈
        IsLocalRing.maximalIdeal (OFlat (p := p)) :=
      Ideal.mul_mem_right _ _ ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
    have hm2 : WittVector.constantCoeff (uA j) * WittVector.constantCoeff uAinv - 1 ∈
        IsLocalRing.maximalIdeal (OFlat (p := p)) := by
      rcases hϖ_dvd with ⟨q, hq⟩
      rw [hq]
      exact Ideal.mul_mem_right q _ ((IsLocalRing.mem_maximalIdeal _).mpr (OFlat.varpi_not_isUnit (p := p)))
    have hm3 : (1 : OFlat (p := p)) ∈ IsLocalRing.maximalIdeal (OFlat (p := p)) := by
      have hsub : WittVector.constantCoeff (uA j) * WittVector.constantCoeff uAinv -
          (WittVector.constantCoeff (uA j) * WittVector.constantCoeff uAinv - 1) = 1 := by ring
      rw [← hsub]
      exact Submodule.sub_mem _ hm1 hm2
    exact ((IsLocalRing.mem_maximalIdeal _).mp hm3) isUnit_one
  let u₀ : Fin d → (OFlat (p := p))ˣ := fun j => (hu₀_unit j).unit
  let w₀ : Fin d → (OFlat (p := p))ˣ := fun j => (u₀ j)⁻¹ * v₀ j
  -- Step 2: Cyclic scaling factors `α : Fin d → OFlat` with `(α j)^p = w₀ j * ϖ^(r (next j)) * α (next j)`.
  obtain ⟨α, hα_eq, hα_ndvd⟩ := OFlat.exists_cyclic_scaling (p := p) d hd r hr w₀
  have hα_mul : ∀ j : Fin d, (u₀ j).val * (α j) ^ p =
      (v₀ j).val * ϖ ^ (r (finNext hd j)) * α (finNext hd j) := fun j => by
    rw [hα_eq j]
    change (u₀ j).val * (((u₀ j)⁻¹.val * (v₀ j).val) * ϖ ^ (r (finNext hd j)) * α (finNext hd j)) = _
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul]
  -- Step 3: Bijection `Φ : F_d ≃ Sol` where `F_d = { c : OFlat // c ^ (p ^ d) = c }`.
  let Fd := { c : OFlat (p := p) // c ^ (p ^ d) = c }
  obtain ⟨hFd_fin, hFd_card, hFd_approx⟩ := OFlat.frobeniusFixed_card_and_approx (p := p) d hd
  have hc_next : ∀ (c : Fd) (j : Fin d), (c.1 ^ (p ^ j.val)) ^ p = c.1 ^ (p ^ (finNext hd j).val) := by
    intro c j
    rw [← pow_mul, ← pow_succ]
    by_cases hj : j.val + 1 = d
    · have hnext0 : (finNext hd j).val = 0 := by simp [finNext, hj]
      rw [hj, hnext0, pow_zero, pow_one, c.2]
    · have hnext : (finNext hd j).val = j.val + 1 := by
        simp [finNext, Nat.mod_eq_of_lt (by omega : j.val + 1 < d)]
      rw [hnext]
  have hphi_cong : ∀ (c : Fd) (j : Fin d),
      ∃ z : Acris (p := p), z ∈ Acris.pdFil (p := p) p ∧
        AcrisMod.mk (p := p) 1 ((vA j).inv * (U j).val *
          Acris.ofAinf (frobEnd (WittVector.teichmuller p (α j * c.1 ^ (p ^ j.val))))) =
        AcrisMod.mk (p := p) 1 (Acris.ofAinf (xi (p := p) ^ (r (finNext hd j)) *
          WittVector.teichmuller p (α (finNext hd j) * c.1 ^ (p ^ (finNext hd j).val))) + z) := by
    intro c j
    let b_cur : OFlat (p := p) := α j * c.1 ^ (p ^ j.val)
    let b_nxt : OFlat (p := p) := α (finNext hd j) * c.1 ^ (p ^ (finNext hd j).val)
    have hb_rel : (v₀ j).inv * (u₀ j).val * b_cur ^ p = ϖ ^ (r (finNext hd j)) * b_nxt := by
      calc (v₀ j).inv * (u₀ j).val * (α j * c.1 ^ (p ^ j.val)) ^ p
          = (v₀ j).inv * ((u₀ j).val * (α j) ^ p) * (c.1 ^ (p ^ j.val)) ^ p := by rw [mul_pow]; ring
        _ = (v₀ j).inv * ((v₀ j).val * ϖ ^ (r (finNext hd j)) * α (finNext hd j)) *
              c.1 ^ (p ^ (finNext hd j).val) := by rw [hα_mul j, hc_next c j]
        _ = ((v₀ j).inv * (v₀ j).val) * ϖ ^ (r (finNext hd j)) * b_nxt := by ring
        _ = ϖ ^ (r (finNext hd j)) * b_nxt := by rw [Units.inv_val, one_mul]
    let z : Acris (p := p) := (vA j).inv * zU j *
      Acris.ofAinf (frobEnd (WittVector.teichmuller p b_cur))
    have hz : z ∈ Acris.pdFil (p := p) p :=
      Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (hzU j))
    refine ⟨z, hz, ?_⟩
    have hvA_inv : (vA j).inv = Acris.ofAinf (WittVector.teichmuller p (v₀ j).inv) := by
      simp [vA]
    have hsplit : (vA j).inv * (U j).val * Acris.ofAinf (frobEnd (WittVector.teichmuller p b_cur)) =
        Acris.ofAinf (WittVector.teichmuller p (v₀ j).inv * uA j * frobEnd (WittVector.teichmuller p b_cur)) + z := by
      have hm1 : Acris.ofAinf (WittVector.teichmuller p (v₀ j).inv * uA j * frobEnd (WittVector.teichmuller p b_cur)) =
          Acris.ofAinf (WittVector.teichmuller p (v₀ j).inv) * Acris.ofAinf (uA j) *
            Acris.ofAinf (frobEnd (WittVector.teichmuller p b_cur)) := by
        rw [map_mul, map_mul]
      rw [hm1, hU_dec j, hvA_inv]
      dsimp only [z]
      rw [hvA_inv]
      ring
    rw [hsplit, map_add, map_add]
    congr 1
    rw [AcrisMod.ofAinf_eq_teichmuller
        (WittVector.teichmuller p (v₀ j).inv * uA j * frobEnd (WittVector.teichmuller p b_cur)),
      AcrisMod.ofAinf_eq_teichmuller
        (xi (p := p) ^ (r (finNext hd j)) * WittVector.teichmuller p b_nxt)]
    apply congrArg (fun x => AcrisMod.mk (p := p) 1 (Acris.ofAinf (WittVector.teichmuller p x)))
    have hcc_teich : ∀ x : OFlat (p := p), WittVector.constantCoeff (p := p) (WittVector.teichmuller p x) = x :=
      fun x => WittVector.teichmuller_coeff_zero p x
    simp only [map_mul, map_pow, hcc_teich, constantCoeff_frobEnd]
    exact hb_rel
  let Φ : Fd → Sol := fun c =>
    ⟨fun j =>
      let j' := finPrev hd j
      ⟨AcrisMod.mk (p := p) 1 ((vA j').inv * (U j').val *
          Acris.ofAinf (frobEnd (WittVector.teichmuller p (α j' * c.1 ^ (p ^ j'.val))))), by
        obtain ⟨z, hz, heq⟩ := hphi_cong c j'
        rw [finNext_finPrev] at heq
        rw [heq]
        exact Ideal.mem_map_of_mem _ (Submodule.add_mem _
          (by rw [map_mul]; exact Ideal.mul_mem_right _ _ (hxi_pow_pd j))
          (Acris.pdFil_antitone (by have := hr j; omega) hz))⟩,
     fun j => by
      dsimp only
      obtain ⟨z, hz, heq⟩ := hphi_cong c (finPrev hd j)
      rw [finNext_finPrev] at heq
      have hmem_rhs : Acris.ofAinf (xi (p := p) ^ (r j) *
          WittVector.teichmuller p (α j * c.1 ^ (p ^ j.val))) + z ∈ Acris.pdFil (p := p) (r j) :=
        Submodule.add_mem _ (by rw [map_mul]; exact Ideal.mul_mem_right _ _ (hxi_pow_pd j))
          (Acris.pdFil_antitone (by have := hr j; omega) hz)
      have hmem_lhs : AcrisMod.mk (p := p) 1 ((vA (finPrev hd j)).inv * (U (finPrev hd j)).val *
          Acris.ofAinf (frobEnd (WittVector.teichmuller p (α (finPrev hd j) * c.1 ^ (p ^ (finPrev hd j).val))))) ∈
          (AcrisMod.fil (p := p) 1 (r j)).restrictScalars ℤ_[p] := by
        rw [heq]; exact Ideal.mem_map_of_mem _ hmem_rhs
      have hsub : (⟨AcrisMod.mk (p := p) 1 ((vA (finPrev hd j)).inv * (U (finPrev hd j)).val *
            Acris.ofAinf (frobEnd (WittVector.teichmuller p (α (finPrev hd j) * c.1 ^ (p ^ (finPrev hd j).val))))),
            hmem_lhs⟩ : (AcrisMod.fil (p := p) 1 (r j)).restrictScalars ℤ_[p]) =
          ⟨AcrisMod.mk (p := p) 1 (Acris.ofAinf (xi (p := p) ^ (r j) *
            WittVector.teichmuller p (α j * c.1 ^ (p ^ j.val))) + z),
            Ideal.mem_map_of_mem _ hmem_rhs⟩ := Subtype.ext heq
      have hstep := (congrArg (AcrisMod.divFrob (p := p) 1 (r j) (Nat.le_of_lt (hr j))) hsub).trans
        (AcrisMod.divFrob_mk 1 (r j) (Nat.le_of_lt (hr j)) ⟨_, hmem_rhs⟩)
      rw [hstep]
      have hdiv_add : Acris.divFrob (r j) (Nat.le_of_lt (hr j))
          ⟨Acris.ofAinf (xi (p := p) ^ (r j) * WittVector.teichmuller p (α j * c.1 ^ (p ^ j.val))) + z, hmem_rhs⟩ =
          (U j).val * Acris.ofAinf (frobEnd (WittVector.teichmuller p (α j * c.1 ^ (p ^ j.val)))) +
          Acris.divFrob (r j) (Nat.le_of_lt (hr j)) ⟨z, Acris.pdFil_antitone (by have := hr j; omega) hz⟩ := by
        let t1 : Acris.pdFil (p := p) (r j) :=
          ⟨Acris.ofAinf (xi (p := p) ^ (r j)) * Acris.ofAinf (WittVector.teichmuller p (α j * c.1 ^ (p ^ j.val))),
            Ideal.mul_mem_right _ _ (hxi_pow_pd j)⟩
        let t2 : Acris.pdFil (p := p) (r j) := ⟨z, Acris.pdFil_antitone (by have := hr j; omega) hz⟩
        have hsp : (⟨Acris.ofAinf (xi (p := p) ^ (r j) * WittVector.teichmuller p (α j * c.1 ^ (p ^ j.val))) + z, hmem_rhs⟩ :
            Acris.pdFil (p := p) (r j)) = t1 + t2 := Subtype.ext (by simp [t1, t2, map_mul])
        rw [hsp, map_add]
        congr 1
        have hfrob_ofAinf : ∀ a : Ainf (p := p), Acris.frob (Acris.ofAinf a) = Acris.ofAinf (frobEnd a) :=
          fun a => Acris.act_ofAinf (Multiplicative.ofAdd 1, 1) a
        rw [Acris.divFrob_mul_right (r j) (Nat.le_of_lt (hr j)) ⟨Acris.ofAinf (xi (p := p) ^ (r j)), hxi_pow_pd j⟩,
          ← hU_val j, hfrob_ofAinf]
      rw [hdiv_add, map_add]
      obtain ⟨wz, hwz⟩ := Acris.p_dvd_divFrob_of_mem_pdFil_p (hr j) hz
      rw [hwz]
      have hp0 : AcrisMod.mk (p := p) 1 (p : Acris (p := p)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [pow_one]; exact Ideal.subset_span rfl)
      rw [map_mul (AcrisMod.mk (p := p) 1) (p : Acris (p := p)) wz, hp0, zero_mul, add_zero,
        finPrev_finNext, hv_val j]
      rw [← map_mul]; congr 1
      calc (U j).val * Acris.ofAinf (frobEnd (WittVector.teichmuller p (α j * c.1 ^ (p ^ j.val))))
          = ((vA j).val * (vA j).inv) * (U j).val * Acris.ofAinf (frobEnd (WittVector.teichmuller p (α j * c.1 ^ (p ^ j.val)))) := by
              rw [Units.val_inv, one_mul]
        _ = (vA j).val * ((vA j).inv * (U j).val * Acris.ofAinf (frobEnd (WittVector.teichmuller p (α j * c.1 ^ (p ^ j.val))))) := by ring⟩
  have hΦ_bij : Function.Bijective Φ := by
    constructor
    · intro c₁ c₂ hEq
      let j0 : Fin d := ⟨0, hd⟩
      have h1 : (Φ c₁).1 (finNext hd j0) = (Φ c₂).1 (finNext hd j0) :=
        congrArg (fun s : Sol => s.1 (finNext hd j0)) hEq
      have h2 : AcrisMod.mk (p := p) 1 ((vA j0).inv * (U j0).val *
          Acris.ofAinf (frobEnd (WittVector.teichmuller p (α j0 * c₁.1)))) =
        AcrisMod.mk (p := p) 1 ((vA j0).inv * (U j0).val *
          Acris.ofAinf (frobEnd (WittVector.teichmuller p (α j0 * c₂.1)))) := by
        have hval := congrArg Subtype.val h1
        simpa [Φ, finPrev_finNext, j0] using hval
      have h3 : AcrisMod.mk (p := p) 1 (Acris.ofAinf
          (frobEnd (WittVector.teichmuller p (α j0 * c₁.1)) - frobEnd (WittVector.teichmuller p (α j0 * c₂.1)))) = 0 := by
        have hmul := congrArg (AcrisMod.mk (p := p) 1 ((U j0).inv * (vA j0).val) * ·) h2
        rw [← map_mul, ← map_mul] at hmul
        have hsimp : ∀ x : Acris (p := p), (U j0).inv * (vA j0).val * ((vA j0).inv * (U j0).val * x) = x := fun x => by
          calc (U j0).inv * (vA j0).val * ((vA j0).inv * (U j0).val * x)
              = ((U j0).inv * (U j0).val) * ((vA j0).val * (vA j0).inv) * x := by ring
            _ = x := by rw [Units.inv_val, Units.val_inv, one_mul, one_mul]
        rw [hsimp, hsimp] at hmul
        rw [map_sub, map_sub, sub_eq_zero]
        exact hmul
      rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h3) with ⟨w, hw⟩
      rw [pow_one] at hw
      have hcc_teich : ∀ x : OFlat (p := p), WittVector.constantCoeff (p := p) (WittVector.teichmuller p x) = x :=
        fun x => WittVector.teichmuller_coeff_zero p x
      have hdvd_p := Acris.xi_pow_p_dvd_of_ofAinf_mem_pdFil_p_add_p (Submodule.zero_mem _) (by rw [zero_add]; exact hw)
      rw [map_sub, constantCoeff_frobEnd, constantCoeff_frobEnd, hcc_teich, hcc_teich, ← sub_pow_char] at hdvd_p
      have hdvd := OFlat.varpi_dvd_of_pow_p_dvd_pow_p hdvd_p
      rw [← mul_sub] at hdvd
      by_contra hne
      have hdiff_ne : c₁.1 - c₂.1 ≠ 0 := sub_ne_zero.mpr (fun h => hne (Subtype.ext h))
      have hdiff_fix : (c₁.1 - c₂.1) ^ (p ^ d) = c₁.1 - c₂.1 := by rw [sub_pow_char_pow, c₁.2, c₂.2]
      have hpd_gt1 : 1 < p ^ d := one_lt_pow₀ hp.out.one_lt (by omega)
      have hdiff_unit : IsUnit (c₁.1 - c₂.1) := by
        have h1' : (c₁.1 - c₂.1) * ((c₁.1 - c₂.1) ^ (p ^ d - 1) - 1) = 0 := by
          rw [mul_sub, mul_one, ← _root_.pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ p ^ d), hdiff_fix, sub_self]
        have h2' : (c₁.1 - c₂.1) ^ (p ^ d - 1) = 1 :=
          sub_eq_zero.mp ((mul_eq_zero.mp h1').resolve_left hdiff_ne)
        refine isUnit_iff_exists_inv.mpr ⟨(c₁.1 - c₂.1) ^ (p ^ d - 2), ?_⟩
        rw [← _root_.pow_succ', show (p ^ d - 2) + 1 = p ^ d - 1 by omega, h2']
      rcases hdiff_unit.exists_right_inv with ⟨uinv, huinv⟩
      rcases hdvd with ⟨q, hq⟩
      exact hα_ndvd j0 ⟨q * uinv, by
        calc α j0 = α j0 * ((c₁.1 - c₂.1) * uinv) := by rw [huinv, mul_one]
          _ = (α j0 * (c₁.1 - c₂.1)) * uinv := by ring
          _ = ϖ * (q * uinv) := by rw [hq]; ring⟩
    · intro s
      choose xLift hxLift_pd hxLift_mk using fun j : Fin d =>
        AcrisMod.exists_lift_mem_pdFil (p := p) 1 (r j) (s.1 j).2
      choose bA zLift hzLift hxLift_dec using fun j : Fin d =>
        Acris.exists_xi_pow_mul_ofAinf_add_mem_pdFil_p (by have := hr j; omega) (hxLift_pd j)
      let b : Fin d → OFlat (p := p) := fun j => WittVector.constantCoeff (bA j)
      have hs_next : ∀ j : Fin d, (s.1 (finNext hd j)).1 =
          AcrisMod.mk (p := p) 1 ((vA j).inv * (U j).val *
            Acris.ofAinf (frobEnd (WittVector.teichmuller p (b j)))) := by
        intro j
        have hdiv : AcrisMod.divFrob (p := p) 1 (r j) (Nat.le_of_lt (hr j)) (s.1 j) =
            AcrisMod.mk (p := p) 1 ((U j).val * Acris.ofAinf (frobEnd (bA j))) := by
          have hsub : s.1 j = ⟨AcrisMod.mk 1 (xLift j), Ideal.mem_map_of_mem _ (hxLift_pd j)⟩ :=
            Subtype.ext (hxLift_mk j).symm
          have hstep := (congrArg (AcrisMod.divFrob (p := p) 1 (r j) (Nat.le_of_lt (hr j))) hsub).trans
            (AcrisMod.divFrob_mk 1 (r j) (Nat.le_of_lt (hr j)) ⟨xLift j, hxLift_pd j⟩)
          rw [hstep]
          let t1 : Acris.pdFil (p := p) (r j) :=
            ⟨Acris.ofAinf (xi (p := p) ^ (r j)) * Acris.ofAinf (bA j), Ideal.mul_mem_right _ _ (hxi_pow_pd j)⟩
          let t2 : Acris.pdFil (p := p) (r j) := ⟨zLift j, Acris.pdFil_antitone (by have := hr j; omega) (hzLift j)⟩
          have hsp : (⟨xLift j, hxLift_pd j⟩ : Acris.pdFil (p := p) (r j)) = t1 + t2 :=
            Subtype.ext (by
              change xLift j = Acris.ofAinf (xi (p := p) ^ (r j)) * Acris.ofAinf (bA j) + zLift j
              rw [← map_mul, hxLift_dec j])
          have hfrob_ofAinf : ∀ a : Ainf (p := p), Acris.frob (Acris.ofAinf a) = Acris.ofAinf (frobEnd a) :=
            fun a => Acris.act_ofAinf (Multiplicative.ofAdd 1, 1) a
          rw [hsp, map_add, Acris.divFrob_mul_right (r j) (Nat.le_of_lt (hr j)) ⟨_, hxi_pow_pd j⟩,
            ← hU_val j, hfrob_ofAinf, map_add]
          obtain ⟨wz, hwz⟩ := Acris.p_dvd_divFrob_of_mem_pdFil_p (hr j) (hzLift j)
          rw [hwz, map_mul]
          have hp0 : AcrisMod.mk (p := p) 1 (p : Acris (p := p)) = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [pow_one]; exact Ideal.subset_span rfl)
          rw [map_mul (AcrisMod.mk (p := p) 1) (p : Acris (p := p)) wz, hp0, zero_mul, add_zero]
        have heq := s.2 j
        rw [hdiv] at heq
        have hmul := congrArg ((v j).inv * ·) heq
        rw [← mul_assoc, (v j).inv_val, one_mul] at hmul
        rw [← hmul, hv_inv j]
        rw [map_mul, map_mul, ← mul_assoc, ← map_mul, AcrisMod.ofAinf_eq_teichmuller (frobEnd (bA j)),
          AcrisMod.ofAinf_eq_teichmuller (frobEnd (WittVector.teichmuller p (b j)))]
        apply congrArg (fun x => AcrisMod.mk (p := p) 1 ((vA j).inv * (U j).val) *
          AcrisMod.mk (p := p) 1 (Acris.ofAinf (WittVector.teichmuller p x)))
        have hcc_teich : ∀ x : OFlat (p := p), WittVector.constantCoeff (p := p) (WittVector.teichmuller p x) = x :=
          fun x => WittVector.teichmuller_coeff_zero p x
        simp only [constantCoeff_frobEnd, hcc_teich, b]
      have hb_rel : ∀ j : Fin d,
          ϖ ^ p ∣ (b j) ^ p - (w₀ j).val * ϖ ^ (r (finNext hd j)) * b (finNext hd j) := by
        intro j
        have hmk : AcrisMod.mk (p := p) 1
            ((U j).val * Acris.ofAinf (frobEnd (WittVector.teichmuller p (b j))) -
              (vA j).val * xLift (finNext hd j)) = 0 := by
          rw [map_sub, map_mul (AcrisMod.mk (p := p) 1) (vA j).val, hxLift_mk (finNext hd j), hs_next j]
          change AcrisMod.mk 1 ((U j).val * Acris.ofAinf (frobEnd (WittVector.teichmuller p (b j)))) -
              AcrisMod.mk 1 (vA j).val *
                AcrisMod.mk 1 ((vA j).inv * (U j).val * Acris.ofAinf (frobEnd (WittVector.teichmuller p (b j)))) = 0
          rw [← map_mul, ← map_sub]
          have h0 : (U j).val * Acris.ofAinf (frobEnd (WittVector.teichmuller p (b j))) -
              (vA j).val * ((vA j).inv * (U j).val * Acris.ofAinf (frobEnd (WittVector.teichmuller p (b j)))) = 0 := by
            calc _ = (1 - (vA j).val * (vA j).inv) * (U j).val *
                  Acris.ofAinf (frobEnd (WittVector.teichmuller p (b j))) := by ring
              _ = 0 := by rw [Units.val_inv, sub_self, zero_mul, zero_mul]
          rw [h0, map_zero]
        rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hmk) with ⟨w, hw⟩
        rw [pow_one] at hw
        rw [hU_dec j, hxLift_dec (finNext hd j)] at hw
        have hofAinf : Acris.ofAinf (uA j * frobEnd (WittVector.teichmuller p (b j)) -
            WittVector.teichmuller p (v₀ j).val * (xi (p := p) ^ (r (finNext hd j)) * bA (finNext hd j))) =
            ((vA j).val * zLift (finNext hd j) - zU j * Acris.ofAinf (frobEnd (WittVector.teichmuller p (b j)))) +
            (p : Acris (p := p)) * w := by
          rw [map_sub, map_mul, map_mul]
          change Acris.ofAinf (uA j) * Acris.ofAinf (frobEnd (WittVector.teichmuller p (b j))) -
              (vA j).val * Acris.ofAinf (xi (p := p) ^ (r (finNext hd j)) * bA (finNext hd j)) = _
          linear_combination hw
        have hz_pd : (vA j).val * zLift (finNext hd j) -
            zU j * Acris.ofAinf (frobEnd (WittVector.teichmuller p (b j))) ∈ Acris.pdFil (p := p) p :=
          Submodule.sub_mem _ (Ideal.mul_mem_left _ _ (hzLift (finNext hd j)))
            (Ideal.mul_mem_right _ _ (hzU j))
        have hdvd := Acris.xi_pow_p_dvd_of_ofAinf_mem_pdFil_p_add_p hz_pd hofAinf
        have hcc_teich : ∀ x : OFlat (p := p), WittVector.constantCoeff (p := p) (WittVector.teichmuller p x) = x :=
          fun x => WittVector.teichmuller_coeff_zero p x
        rw [map_sub, map_mul, map_mul, map_mul, map_pow, constantCoeff_frobEnd, hcc_teich, hcc_teich] at hdvd
        rcases hdvd with ⟨q, hq⟩
        refine ⟨(u₀ j)⁻¹.val * q, ?_⟩
        change (b j) ^ p - ((u₀ j)⁻¹.val * (v₀ j).val) * ϖ ^ (r (finNext hd j)) * b (finNext hd j) =
          ϖ ^ p * ((u₀ j)⁻¹.val * q)
        have hu0 : (u₀ j)⁻¹.val * (u₀ j).val = 1 := Units.inv_mul (u₀ j)
        have hq' : (u₀ j).val * (b j) ^ p - (v₀ j).val * (ϖ ^ (r (finNext hd j)) * b (finNext hd j)) =
            ϖ ^ p * q := hq
        calc (b j) ^ p - ((u₀ j)⁻¹.val * (v₀ j).val) * ϖ ^ (r (finNext hd j)) * b (finNext hd j)
            = ((u₀ j)⁻¹.val * (u₀ j).val) * (b j) ^ p -
                (u₀ j)⁻¹.val * ((v₀ j).val * (ϖ ^ (r (finNext hd j)) * b (finNext hd j))) := by rw [hu0]; ring
          _ = (u₀ j)⁻¹.val * ((u₀ j).val * (b j) ^ p -
                (v₀ j).val * (ϖ ^ (r (finNext hd j)) * b (finNext hd j))) := by ring
          _ = (u₀ j)⁻¹.val * (ϖ ^ p * q) := by rw [hq']
          _ = ϖ ^ p * ((u₀ j)⁻¹.val * q) := by ring
      by_cases hzero_case : ∃ j : Fin d, ϖ ∣ b j
      · rcases hzero_case with ⟨j₀, hj₀⟩
        refine ⟨⟨0, by rw [zero_pow (pow_ne_zero d hp.out.ne_zero)]⟩, ?_⟩
        have hs0_one : (s.1 (finNext hd j₀)).1 = 0 := by
          rw [hs_next j₀]
          have heq0 := AcrisMod.ofAinf_frobEnd_teichmuller_eq_of_varpi_dvd (p := p) (a := b j₀) (b := 0)
            (by rw [sub_zero]; exact hj₀)
          rw [map_mul, heq0, WittVector.teichmuller_zero, map_zero, map_zero, map_zero, mul_zero]
        have hs0_step : ∀ j : Fin d, (s.1 j).1 = 0 → (s.1 (finNext hd j)).1 = 0 := by
          intro j hj
          have hdiv0 : AcrisMod.divFrob (p := p) 1 (r j) (Nat.le_of_lt (hr j)) (s.1 j) = 0 := by
            have hz0 : s.1 j = (0 : (AcrisMod.fil (p := p) 1 (r j)).restrictScalars ℤ_[p]) :=
              Subtype.ext hj
            exact (congrArg (AcrisMod.divFrob (p := p) 1 (r j) (Nat.le_of_lt (hr j))) hz0).trans
              (AcrisMod.divFrob (p := p) 1 (r j) (Nat.le_of_lt (hr j))).map_zero
          have h1 : (v j).val * (s.1 (finNext hd j)).1 = 0 := (s.2 j).symm.trans hdiv0
          exact (v j).isUnit.mul_right_eq_zero.mp h1
        have hs0_iter : ∀ (m : ℕ) (j : Fin d), (s.1 j).1 = 0 → (s.1 ((finNext hd)^[m] j)).1 = 0 := by
          intro m
          induction m with
          | zero => intro j hj; exact hj
          | succ m ihm =>
            intro j hj
            rw [Function.iterate_succ_apply']
            exact hs0_step _ (ihm j hj)
        have hs0_all : ∀ j : Fin d, (s.1 j).1 = 0 := by
          intro j
          let j1 := finNext hd j₀
          have hreach : (finNext hd)^[(j.val + d - j1.val) % d] j1 = j := by
            have hiter_val : ∀ m : ℕ, ((finNext hd)^[m] j1).val = (j1.val + m) % d := by
              intro m
              induction m with
              | zero => simp [Nat.mod_eq_of_lt j1.isLt]
              | succ m ihm =>
                rw [Function.iterate_succ_apply']
                simp only [finNext, ihm, Nat.mod_add_mod, add_assoc]
            ext
            rw [hiter_val, Nat.add_mod_mod, show j1.val + (j.val + d - j1.val) = j.val + d by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
          exact hreach ▸ hs0_iter _ j1 hs0_one
        ext j
        rw [hs0_all j]
        simp [Φ, zero_pow (pow_ne_zero _ hp.out.ne_zero)]
      · push Not at hzero_case
        obtain ⟨ζ, hζ⟩ := OFlat.cyclic_approx_of_varpi_pow_p_dvd (p := p) d hd r hr w₀ α hα_eq hα_ndvd b hb_rel hzero_case
        refine ⟨ζ, ?_⟩
        ext j
        have hsj := hs_next (finPrev hd j)
        rw [finNext_finPrev] at hsj
        rw [hsj]
        change AcrisMod.mk (p := p) 1 ((vA (finPrev hd j)).inv * (U (finPrev hd j)).val *
            Acris.ofAinf (frobEnd (WittVector.teichmuller p (α (finPrev hd j) * ζ.1 ^ (p ^ (finPrev hd j).val))))) =
          AcrisMod.mk (p := p) 1 ((vA (finPrev hd j)).inv * (U (finPrev hd j)).val *
            Acris.ofAinf (frobEnd (WittVector.teichmuller p (b (finPrev hd j)))))
        rw [map_mul (AcrisMod.mk (p := p) 1) ((vA (finPrev hd j)).inv * (U (finPrev hd j)).val),
          map_mul (AcrisMod.mk (p := p) 1) ((vA (finPrev hd j)).inv * (U (finPrev hd j)).val)]
        congr 1
        exact AcrisMod.ofAinf_frobEnd_teichmuller_eq_of_varpi_dvd (hζ (finPrev hd j))
  let eSol := Equiv.ofBijective Φ hΦ_bij
  refine ⟨Finite.of_equiv Fd eSol, ?_⟩
  rw [← Nat.card_congr eSol, hFd_card]

/-- **Mixed-Weight `cyclicSimple` Cardinality Theorem (`|T_1| = p^d` for Arbitrary Weights):**
For any perfect field `k` of char `p`, any embedding `ι : k →+* OFlat`, any `d ≥ 1`, any weights
`r : Fin d → ℕ` with `r j < p - 1`, and any unit `u : kˣ`,
`T_cris^*(cyclicSimpleWittModOne k hperf d hd r hr u, AcrisModUnramTarget ι 1 ψ hfix)` is
finite of exact cardinality `p ^ d`. -/
theorem TcrisHom.finite_and_natCard_cyclicSimple_modOne
    {k : Type*} [Field k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p))
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p) (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (d : ℕ) (hd : 0 < d) (r : Fin d → ℕ) (hr : ∀ j : Fin d, r j < p - 1) (u : kˣ) :
    haveI : Fact p.Prime := ⟨hp.out⟩
    let M := FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r hr u
    let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
    Finite (TcrisHom M P) ∧ Nat.card (TcrisHom M P) = p ^ d := by
  have : Fact p.Prime := ⟨hp.out⟩
  let v₀ : Fin d → (OFlat (p := p))ˣ := fun j =>
    if (finNext hd j).val = 0 then Units.map ι.toMonoidHom u else 1
  obtain ⟨e⟩ := TcrisHom.nonempty_equivCyclicSol (p := p) hperf ι ψ hfix d hd r hr u
  obtain ⟨hfin, hcard⟩ := AcrisMod.cyclicSol_finite_and_natCard (p := p) d hd r hr v₀
  exact ⟨Finite.of_equiv _ e.symm, (Nat.card_congr e).trans hcard⟩

/-- Helper: cardinality multiplicativity in a short exact sequence of `AddCommGroup`s. -/
private lemma natCard_mul_of_shortExact_o3 {A B C : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (i : A →+ B) (π : B →+ C)
    (hi : Function.Injective i) (hπ : Function.Surjective π)
    (hex : ∀ b : B, π b = 0 ↔ ∃ a : A, i a = b)
    [Finite A] [Finite C] :
    Finite B ∧ Nat.card B = Nat.card A * Nat.card C := by
  choose s hs using hπ
  have hbij : Function.Bijective (fun q : A × C => i q.1 + s q.2) := by
    constructor
    · rintro ⟨a₁, c₁⟩ ⟨a₂, c₂⟩ h
      have hc : c₁ = c₂ := by
        have h1 := congrArg π h
        rw [map_add, map_add, hs, hs] at h1
        have hi1 : π (i a₁) = 0 := (hex (i a₁)).mpr ⟨a₁, rfl⟩
        have hi2 : π (i a₂) = 0 := (hex (i a₂)).mpr ⟨a₂, rfl⟩
        simpa [hi1, hi2] using h1
      subst hc
      exact Prod.ext (hi (add_right_cancel h)) rfl
    · intro b
      have h0 : π (b - s (π b)) = 0 := by rw [map_sub, hs, sub_self]
      rcases (hex (b - s (π b))).mp h0 with ⟨a, ha⟩
      exact ⟨(a, π b), by dsimp only; rw [ha, sub_add_cancel]⟩
  let e : (A × C) ≃ B := Equiv.ofBijective _ hbij
  exact ⟨Finite.of_equiv (A × C) e, by rw [← Nat.card_congr e, Nat.card_prod]⟩

/-- **Mod-`p` Cardinality for all `HasCyclicSimpleDevissage` Modules:**
For any perfect field `k` of char `p`, any `ι : k →+* OFlat`, and any `M` over
`(WittMod p k 1, WittMod.frob p k 1, p)` satisfying `HasCyclicSimpleDevissage`,
`T_cris^*(M, AcrisModUnramTarget ι 1 ψ hfix)` is finite of exact cardinality
`p ^ (Module.finrank k M_k)` (where `M_k` is `M.Carrier` viewed as a `k`-vector space via
`WittMod.equivModOne`). -/
theorem TcrisHom.finite_and_natCard_of_hasCyclicSimpleDevissage.{u, v, w}
    {k : Type u} [Field k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p))
    {Γ : Type w} [Group Γ] (ψ : Γ →* Gp p) (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    {M : FLModule.{u, v} (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p}
    (hM : FLModule.HasCyclicSimpleDevissage (p := p) hperf M) :
    haveI : Fact p.Prime := ⟨hp.out⟩
    let eq1 : WittMod p k 1 ≃+* k := WittMod.equivModOne p hperf
    letI : Module k M.Carrier := Module.compHom M.Carrier eq1.symm.toRingHom
    Finite (TcrisHom M (AcrisModUnramTarget (p := p) ι 1 ψ hfix)) ∧
    Nat.card (TcrisHom M (AcrisModUnramTarget (p := p) ι 1 ψ hfix)) =
      p ^ (Module.finrank k M.Carrier) := by
  have : Fact p.Prime := ⟨hp.out⟩
  let eq1 : WittMod p k 1 ≃+* k := WittMod.equivModOne p hperf
  let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
  induction hM with
  | zero N hsub =>
    let : Module k N.Carrier := Module.compHom N.Carrier eq1.symm.toRingHom
    have hsubT : Subsingleton (TcrisHom N P) :=
      ⟨fun f₁ f₂ => TcrisHom.ext fun x => by
        have hx0 : x = 0 := hsub.elim x 0
        rw [hx0, map_zero, map_zero]⟩
    have hfr0 : Module.finrank k N.Carrier = 0 := Module.finrank_zero_of_subsingleton
    refine ⟨Finite.of_subsingleton, ?_⟩
    rw [hfr0, pow_zero]
    exact Nat.card_unique
  | rankOneUnit N r hr u e =>
    let : Module k N.Carrier := Module.compHom N.Carrier eq1.symm.toRingHom
    let R1 := FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p r hr u
    let : Module k R1.Carrier := Module.compHom R1.Carrier eq1.symm.toRingHom
    -- `TcrisHom N P ≃ TcrisHom R1 P` via `e`.
    let eT : TcrisHom N P ≃ TcrisHom R1 P :=
      { toFun := TcrisHom.map P e.inv
        invFun := TcrisHom.map P e.hom
        left_inv := fun t => TcrisHom.ext fun x => by
          change t.toLinearMap (e.inv.toLinearMap (e.hom.toLinearMap x)) = t.toLinearMap x
          exact congrArg t.toLinearMap (congrArg (fun g : FLModule.Hom _ _ => g.toLinearMap x) e.inv_hom)
        right_inv := fun t => TcrisHom.ext fun x => by
          change t.toLinearMap (e.hom.toLinearMap (e.inv.toLinearMap x)) = t.toLinearMap x
          exact congrArg t.toLinearMap (congrArg (fun g : FLModule.Hom _ _ => g.toLinearMap x) e.hom_inv) }
    -- `N.Carrier ≃ₗ[k] k` via `eq1 ∘ e.hom`.
    let eK : N.Carrier ≃ₗ[k] k :=
      { toFun := fun x => eq1 (e.hom.toLinearMap x)
        invFun := fun c => e.inv.toLinearMap (eq1.symm c)
        left_inv := fun x => by
          simp only [RingEquiv.symm_apply_apply]
          exact congrArg (fun g : FLModule.Hom _ _ => g.toLinearMap x) e.inv_hom
        right_inv := fun c => by
          have h : e.hom.toLinearMap (e.inv.toLinearMap (eq1.symm c)) = eq1.symm c :=
            congrArg (fun g : FLModule.Hom _ _ => g.toLinearMap (eq1.symm c)) e.hom_inv
          change eq1 (e.hom.toLinearMap (e.inv.toLinearMap (eq1.symm c))) = c
          rw [h, RingEquiv.apply_symm_apply]
        map_add' := fun x y => by rw [map_add, map_add]
        map_smul' := fun c x => by
          change eq1 (e.hom.toLinearMap ((eq1.symm c) • x)) = c * eq1 (e.hom.toLinearMap x)
          rw [LinearMap.map_smul, smul_eq_mul, map_mul, RingEquiv.apply_symm_apply] }
    have hfr1 : Module.finrank k N.Carrier = 1 := by
      rw [eK.finrank_eq, Module.finrank_self]
    obtain ⟨_, _, ⟨eZp⟩, _⟩ := TcrisHom.exists_linearEquiv_rankOneUnit_zpModOne (p := p) hperf ι r hr u ψ hfix
    have hker : RingHom.ker (PadicInt.toZModPow (p := p) 1) = Ideal.span {(p : ℤ_[p]) ^ 1} :=
      PadicInt.ker_toZModPow 1
    have hsurj : Function.Surjective (PadicInt.toZModPow (p := p) 1) := fun c =>
      ⟨(c.val : ℤ_[p]), by rw [map_natCast, ZMod.natCast_zmod_val]⟩
    let qEquiv : ZpMod p 1 ≃+* ZMod (p ^ 1) :=
      (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
    have hfinR1 : Finite (TcrisHom R1 P) := Finite.of_equiv (ZMod (p ^ 1)) (eZp.toEquiv.trans qEquiv.toEquiv).symm
    refine ⟨Finite.of_equiv _ eT.symm, ?_⟩
    rw [hfr1, Nat.card_congr eT]
    exact (TcrisHom.length_rankOneUnit_modOne (p := p) hperf ι r hr u ψ hfix).trans (pow_one p).symm
  | cyclicSimple N d hd r hr u e =>
    let : Module k N.Carrier := Module.compHom N.Carrier eq1.symm.toRingHom
    let C := FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r hr u
    let eT : TcrisHom N P ≃ TcrisHom C P :=
      { toFun := TcrisHom.map P e.inv
        invFun := TcrisHom.map P e.hom
        left_inv := fun t => TcrisHom.ext fun x => by
          change t.toLinearMap (e.inv.toLinearMap (e.hom.toLinearMap x)) = t.toLinearMap x
          exact congrArg t.toLinearMap (congrArg (fun g : FLModule.Hom _ _ => g.toLinearMap x) e.inv_hom)
        right_inv := fun t => TcrisHom.ext fun x => by
          change t.toLinearMap (e.hom.toLinearMap (e.inv.toLinearMap x)) = t.toLinearMap x
          exact congrArg t.toLinearMap (congrArg (fun g : FLModule.Hom _ _ => g.toLinearMap x) e.hom_inv) }
    let eK : N.Carrier ≃ₗ[k] (Fin d → k) :=
      { toFun := fun x => e.hom.toLinearMap x
        invFun := fun v => e.inv.toLinearMap v
        left_inv := fun x => congrArg (fun g : FLModule.Hom _ _ => g.toLinearMap x) e.inv_hom
        right_inv := fun v => congrArg (fun g : FLModule.Hom _ _ => g.toLinearMap v) e.hom_inv
        map_add' := fun x y => map_add e.hom.toLinearMap x y
        map_smul' := fun c x => by
          have h := LinearMap.map_smul e.hom.toLinearMap (eq1.symm c) x
          let y : Fin d → k := e.hom.toLinearMap x
          change e.hom.toLinearMap ((eq1.symm c) • x) = (eq1 (eq1.symm c)) • y at h
          rwa [RingEquiv.apply_symm_apply] at h }
    have hfrd : Module.finrank k N.Carrier = d := by
      rw [eK.finrank_eq, Module.finrank_pi, Fintype.card_fin]
    obtain ⟨hfinC, hcardC⟩ := TcrisHom.finite_and_natCard_cyclicSimple_modOne (p := p) hperf ι ψ hfix d hd r hr u
    exact ⟨Finite.of_equiv _ eT.symm, by rw [hfrd, Nat.card_congr eT, hcardC]⟩
  | @ext A E B S hA hB ihA ihB =>
    let : Module k A.Carrier := Module.compHom A.Carrier eq1.symm.toRingHom
    let : Module k E.Carrier := Module.compHom E.Carrier eq1.symm.toRingHom
    let : Module k B.Carrier := Module.compHom B.Carrier eq1.symm.toRingHom
    obtain ⟨hfinA, hcardA⟩ := ihA
    obtain ⟨hfinB, hcardB⟩ := ihB
    obtain ⟨hinj, hex, hsurj⟩ := TcrisHom.shortExact_unram_of_cyclicSimpleDevissage (p := p) hperf ι ψ hfix S hB
    let iHom : TcrisHom B P →+ TcrisHom E P :=
      { toFun := TcrisHom.map P S.π
        map_zero' := TcrisHom.ext fun _ => rfl
        map_add' := fun _ _ => TcrisHom.ext fun _ => rfl }
    let πHom : TcrisHom E P →+ TcrisHom A P :=
      { toFun := TcrisHom.map P S.ι
        map_zero' := TcrisHom.ext fun _ => rfl
        map_add' := fun _ _ => TcrisHom.ext fun _ => rfl }
    obtain ⟨hfinE, hcardE⟩ := natCard_mul_of_shortExact_o3 iHom πHom hinj hsurj hex
    -- `finrank k E = finrank k A + finrank k B` from the short exact sequence `0 → A → E → B → 0` of `k`-vector spaces.
    let ιK : A.Carrier →ₗ[k] E.Carrier :=
      { toFun := S.ι.toLinearMap
        map_add' := S.ι.toLinearMap.map_add'
        map_smul' := fun c a => S.ι.toLinearMap.map_smul' (eq1.symm c) a }
    let πK : E.Carrier →ₗ[k] B.Carrier :=
      { toFun := S.π.toLinearMap
        map_add' := S.π.toLinearMap.map_add'
        map_smul' := fun c e => S.π.toLinearMap.map_smul' (eq1.symm c) e }
    have hkerπ : LinearMap.ker πK = LinearMap.range ιK := by
      ext e
      change e ∈ LinearMap.ker S.π.toLinearMap ↔ e ∈ LinearMap.range S.ι.toLinearMap
      exact S.exact.symm ▸ Iff.rfl
    have hfr_add : Module.finrank k E.Carrier = Module.finrank k A.Carrier + Module.finrank k B.Carrier := by
      -- `HasCyclicSimpleDevissage` implies `Module.Finite k`; then apply
      -- `LinearMap.finrank_range_add_finrank_ker`.
      have hfin_k : ∀ {X : FLModule.{u, v} (WittMod p k 1) (WittMod.frob p k 1) p},
          FLModule.HasCyclicSimpleDevissage (p := p) hperf X →
          @Module.Finite k X.Carrier _ _ (Module.compHom X.Carrier eq1.symm.toRingHom) := by
        intro X hX
        induction hX with
        | zero Y hsub =>
          let : Module k Y.Carrier := Module.compHom Y.Carrier eq1.symm.toRingHom
          have : Finite Y.Carrier := Finite.of_subsingleton
          exact Module.Finite.of_finite
        | rankOneUnit Y r hr u e =>
          let : Module k Y.Carrier := Module.compHom Y.Carrier eq1.symm.toRingHom
          let eK : Y.Carrier ≃ₗ[k] k :=
            { toFun := fun x => eq1 (e.hom.toLinearMap x)
              invFun := fun c => e.inv.toLinearMap (eq1.symm c)
              left_inv := fun x => by
                simp only [RingEquiv.symm_apply_apply]
                exact congrArg (fun g : FLModule.Hom _ _ => g.toLinearMap x) e.inv_hom
              right_inv := fun c => by
                have h : e.hom.toLinearMap (e.inv.toLinearMap (eq1.symm c)) = eq1.symm c :=
                  congrArg (fun g : FLModule.Hom _ _ => g.toLinearMap (eq1.symm c)) e.hom_inv
                change eq1 (e.hom.toLinearMap (e.inv.toLinearMap (eq1.symm c))) = c
                rw [h, RingEquiv.apply_symm_apply]
              map_add' := fun x y => by rw [map_add, map_add]
              map_smul' := fun c x => by
                change eq1 (e.hom.toLinearMap ((eq1.symm c) • x)) = c * eq1 (e.hom.toLinearMap x)
                rw [LinearMap.map_smul, smul_eq_mul, map_mul, RingEquiv.apply_symm_apply] }
          exact Module.Finite.equiv eK.symm
        | cyclicSimple Y d hd r hr u e =>
          let : Module k Y.Carrier := Module.compHom Y.Carrier eq1.symm.toRingHom
          let eK : Y.Carrier ≃ₗ[k] (Fin d → k) :=
            { toFun := fun x => e.hom.toLinearMap x
              invFun := fun v => e.inv.toLinearMap v
              left_inv := fun x => congrArg (fun g : FLModule.Hom _ _ => g.toLinearMap x) e.inv_hom
              right_inv := fun v => congrArg (fun g : FLModule.Hom _ _ => g.toLinearMap v) e.hom_inv
              map_add' := fun x y => map_add e.hom.toLinearMap x y
              map_smul' := fun c x => by
                have h := LinearMap.map_smul e.hom.toLinearMap (eq1.symm c) x
                let y : Fin d → k := e.hom.toLinearMap x
                change e.hom.toLinearMap ((eq1.symm c) • x) = (eq1 (eq1.symm c)) • y at h
                rwa [RingEquiv.apply_symm_apply] at h }
          exact Module.Finite.equiv eK.symm
        | @ext X₁ X₂ X₃ S' _ _ ih₁ ih₂ =>
          let : Module k X₁.Carrier := Module.compHom X₁.Carrier eq1.symm.toRingHom
          let : Module k X₂.Carrier := Module.compHom X₂.Carrier eq1.symm.toRingHom
          let : Module k X₃.Carrier := Module.compHom X₃.Carrier eq1.symm.toRingHom
          have : Module.Finite k X₁.Carrier := ih₁
          have : Module.Finite k X₃.Carrier := ih₂
          let f₁ : X₁.Carrier →ₗ[k] X₂.Carrier :=
            { toFun := S'.ι.toLinearMap, map_add' := S'.ι.toLinearMap.map_add',
              map_smul' := fun c x => S'.ι.toLinearMap.map_smul' (eq1.symm c) x }
          let f₂ : X₂.Carrier →ₗ[k] X₃.Carrier :=
            { toFun := S'.π.toLinearMap, map_add' := S'.π.toLinearMap.map_add',
              map_smul' := fun c x => S'.π.toLinearMap.map_smul' (eq1.symm c) x }
          have hker2 : LinearMap.ker f₂ = LinearMap.range f₁ := by
            ext x
            change x ∈ LinearMap.ker S'.π.toLinearMap ↔ x ∈ LinearMap.range S'.ι.toLinearMap
            rw [S'.exact]
          have : Module.Finite k (LinearMap.ker f₂) := by
            rw [hker2]; exact Module.Finite.range f₁
          have : Module.Finite k (X₂.Carrier ⧸ LinearMap.ker f₂) :=
            Module.Finite.equiv (LinearMap.quotKerEquivOfSurjective f₂ S'.surj).symm
          exact Module.Finite.of_submodule_quotient (LinearMap.ker f₂)
      have : Module.Finite k A.Carrier := hfin_k hA
      have : Module.Finite k B.Carrier := hfin_k hB
      have : Module.Finite k E.Carrier := hfin_k (FLModule.HasCyclicSimpleDevissage.ext S hA hB)
      have h1 := LinearMap.finrank_range_add_finrank_ker πK
      have hrng : LinearMap.range πK = ⊤ := LinearMap.range_eq_top.mpr S.surj
      rw [hrng, finrank_top, hkerπ, LinearMap.finrank_range_of_inj (f := ιK) S.inj] at h1
      omega
    refine ⟨hfinE, ?_⟩
    rw [hcardE, hcardB, hcardA, ← pow_add, hfr_add, add_comm]

/-- **Mod-`p` Cardinality `|T_1| = p^d` for any Finite Free `p`-Saturated `FLModule`:**
Proved without the hypotheses `[Finite T_1]` and `hcard1 : Nat.card T_1 = p ^ d` of `InitialIntegralRealization.lean`. -/
theorem TcrisHom.finite_and_natCard_modOne_eq_pow
    {Γ : Type*} [Group Γ] [OverGp Γ p]
    (M : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p)
    [Module.Finite ℤ_[p] M.Carrier] [Module.Free ℤ_[p] M.Carrier]
    (hsat_p : ∀ (i : ℕ) (x : M.Carrier), (p : ℤ_[p]) • x ∈ M.fil i → x ∈ M.fil i) :
    Finite (TcrisHom M ((AcrisModPeriodTarget (p := p) 1).compGroupHom (toGp (Γ := Γ)))) ∧
    Nat.card (TcrisHom M ((AcrisModPeriodTarget (p := p) 1).compGroupHom (toGp (Γ := Γ)))) =
      p ^ (Module.finrank ℤ_[p] M.Carrier) := by
  have : Fact p.Prime := ⟨hp.out⟩
  let d := Module.finrank ℤ_[p] M.Carrier
  -- Step 1: Pass from `M` to `M₁ = M.modPow hsat_p 1` over `ZpMod p 1 ≃+* ZMod p`.
  let M₁ := M.modPow hsat_p 1
  let eMod := TcrisHom.modPowEquiv (p := p) (Γ := Γ) M hsat_p 1
  -- Canonical ring iso `ZpMod p 1 ≃+* ZMod p`.
  have hker_zp : RingHom.ker (PadicInt.toZModPow (p := p) 1) = Ideal.span {(p : ℤ_[p]) ^ 1} :=
    PadicInt.ker_toZModPow 1
  have hsurj_zp : Function.Surjective (PadicInt.toZModPow (p := p) 1) := fun c =>
    ⟨(c.val : ℤ_[p]), by rw [map_natCast, ZMod.natCast_zmod_val]⟩
  let eZ : ZpMod p 1 ≃+* ZMod p :=
    ((Ideal.quotEquivOfEq hker_zp.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj_zp)).trans
      (ZMod.ringEquivCongr (pow_one p))
  have htoZMod_ker : RingHom.ker (PadicInt.toZMod (p := p)) = Ideal.span {(p : ℤ_[p]) ^ 1} := by
    rw [PadicInt.ker_toZMod (p := p), pow_one]
    ext x
    rw [IsLocalRing.mem_maximalIdeal, Ideal.mem_span_singleton]
    constructor
    · intro hnu
      by_cases hx : x = 0
      · rw [hx]; exact dvd_zero _
      · have hspec := PadicInt.unitCoeff_spec hx
        by_cases hv : x.valuation = 0
        · rw [hv, pow_zero, mul_one] at hspec
          exact absurd (hspec ▸ (PadicInt.unitCoeff hx).isUnit) hnu
        · rw [hspec]
          exact dvd_mul_of_dvd_right (dvd_pow_self _ hv) _
    · rintro ⟨q, rfl⟩ hu
      have hp_u : IsUnit (p : ℤ_[p]) := isUnit_of_dvd_unit ⟨q, rfl⟩ hu
      have h0 : PadicInt.toZMod (p : ℤ_[p]) = 0 := by rw [map_natCast, ZMod.natCast_self]
      have h1 : IsUnit (0 : ZMod p) := h0 ▸ hp_u.map (PadicInt.toZMod (p := p))
      exact not_isUnit_zero h1
  have hfrob_zmod : frobenius (ZMod p) p = RingHom.id (ZMod p) := by
    ext c; simp
  have hσ_eZ : ∀ c : ZMod p, eZ.symm (frobenius (ZMod p) p c) = RingHom.id (ZpMod p 1) (eZ.symm c) :=
    fun c => by rw [hfrob_zmod]; rfl
  let M_zmod : FLModule (ZMod p) (frobenius (ZMod p) p) p :=
    M₁.restrictScalars eZ.symm.toRingHom hσ_eZ Function.surjective_id
  let bM : Module.Basis (Fin d) ℤ_[p] M.Carrier := Module.finBasis ℤ_[p] M.Carrier
  let mkQ : M.Carrier →ₗ[ℤ_[p]] (M.Carrier ⧸ (Ideal.span {(p : ℤ_[p]) ^ 1} • (⊤ : Submodule ℤ_[p] M.Carrier))) :=
    Submodule.mkQ (Ideal.span {(p : ℤ_[p]) ^ 1} • (⊤ : Submodule ℤ_[p] M.Carrier))
  have : Module.Finite (ZMod p) M_zmod.Carrier := by
    refine Module.Finite.of_surjective
      ({ toFun := fun (v : Fin d → ZMod p) => mkQ (∑ j : Fin d, ((v j).val : ℤ_[p]) • bM j)
         map_add' := fun v w => by
           change mkQ (∑ j : Fin d, ((v j + w j).val : ℤ_[p]) • bM j) =
             mkQ (∑ j : Fin d, ((v j).val : ℤ_[p]) • bM j) + mkQ (∑ j : Fin d, ((w j).val : ℤ_[p]) • bM j)
           rw [map_sum, map_sum, map_sum, ← Finset.sum_add_distrib]
           refine Finset.sum_congr rfl fun j _ => ?_
           rw [← map_add, ← add_smul]
           rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, ← sub_smul]
           have hdiff : ((v j + w j).val : ℤ_[p]) - (((v j).val : ℤ_[p]) + ((w j).val : ℤ_[p])) ∈
               Ideal.span {(p : ℤ_[p]) ^ 1} := by
             rw [← htoZMod_ker, RingHom.mem_ker, map_sub, map_add, map_natCast, map_natCast, map_natCast,
               ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_self]
           exact Submodule.smul_mem_smul hdiff trivial
         map_smul' := fun c v => by
           simp only [RingHom.id_apply]
           change mkQ (∑ j : Fin d, (((c * v j).val : ℤ_[p])) • bM j) =
             (eZ.symm c) • mkQ (∑ j : Fin d, ((v j).val : ℤ_[p]) • bM j)
           have hc_eq : eZ.symm c = Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ 1}) (c.val : ℤ_[p]) := by
             apply eZ.injective
             rw [RingEquiv.apply_symm_apply]
             symm
             change (ZMod.ringEquivCongr (pow_one p)) (PadicInt.toZModPow 1 (c.val : ℤ_[p])) = c
             rw [map_natCast, map_natCast, ZMod.natCast_zmod_val]
           rw [hc_eq]
           change mkQ (∑ j : Fin d, ((c * v j).val : ℤ_[p]) • bM j) =
             mkQ ((c.val : ℤ_[p]) • ∑ j : Fin d, ((v j).val : ℤ_[p]) • bM j)
           rw [Finset.smul_sum, map_sum, map_sum]
           refine Finset.sum_congr rfl fun j _ => ?_
           rw [smul_smul, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, ← sub_smul]
           have hdiff : ((c * v j).val : ℤ_[p]) - (c.val : ℤ_[p]) * ((v j).val : ℤ_[p]) ∈
               Ideal.span {(p : ℤ_[p]) ^ 1} := by
             rw [← htoZMod_ker, RingHom.mem_ker, map_sub, map_mul, map_natCast, map_natCast, map_natCast,
               ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_self]
           exact Submodule.smul_mem_smul hdiff trivial } : (Fin d → ZMod p) →ₗ[ZMod p] M_zmod.Carrier) ?_
    intro q
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
    refine ⟨fun j => PadicInt.toZMod (bM.repr x j), ?_⟩
    change mkQ (∑ j : Fin d, (((PadicInt.toZMod (bM.repr x j)).val : ℤ_[p])) • bM j) = mkQ x
    conv_rhs => rw [← bM.sum_repr x]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, ← sub_smul]
    have hdiff : ((PadicInt.toZMod (bM.repr x j)).val : ℤ_[p]) - bM.repr x j ∈
        Ideal.span {(p : ℤ_[p]) ^ 1} := by
      rw [← htoZMod_ker, RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
    exact Submodule.smul_mem_smul hdiff trivial
  -- Construct an explicit `ZMod p`-linear equiv `(Fin d → ZMod p) ≃ₗ[ZMod p] M_zmod.Carrier`.
  have hfinrank_zmod : Module.finrank (ZMod p) M_zmod.Carrier = d := by
    let φZ : (Fin d → ZMod p) →ₗ[ZMod p] M_zmod.Carrier :=
      { toFun := fun v => mkQ (∑ j : Fin d, ((v j).val : ℤ_[p]) • bM j)
        map_add' := fun v w => by
          change mkQ (∑ j : Fin d, ((v j + w j).val : ℤ_[p]) • bM j) =
            mkQ (∑ j : Fin d, ((v j).val : ℤ_[p]) • bM j) + mkQ (∑ j : Fin d, ((w j).val : ℤ_[p]) • bM j)
          rw [map_sum, map_sum, map_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← map_add, ← add_smul, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, ← sub_smul]
          have hdiff : ((v j + w j).val : ℤ_[p]) - (((v j).val : ℤ_[p]) + ((w j).val : ℤ_[p])) ∈
              Ideal.span {(p : ℤ_[p]) ^ 1} := by
            rw [← htoZMod_ker, RingHom.mem_ker, map_sub, map_add, map_natCast, map_natCast, map_natCast,
              ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_self]
          exact Submodule.smul_mem_smul hdiff trivial
        map_smul' := fun c v => by
          simp only [RingHom.id_apply]
          change mkQ (∑ j : Fin d, (((c * v j).val : ℤ_[p])) • bM j) =
            (eZ.symm c) • mkQ (∑ j : Fin d, ((v j).val : ℤ_[p]) • bM j)
          have hc_eq : eZ.symm c = Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ 1}) (c.val : ℤ_[p]) := by
            apply eZ.injective
            rw [RingEquiv.apply_symm_apply]
            symm
            change (ZMod.ringEquivCongr (pow_one p)) (PadicInt.toZModPow 1 (c.val : ℤ_[p])) = c
            rw [map_natCast, map_natCast, ZMod.natCast_zmod_val]
          rw [hc_eq]
          change mkQ (∑ j : Fin d, ((c * v j).val : ℤ_[p]) • bM j) =
            mkQ ((c.val : ℤ_[p]) • ∑ j : Fin d, ((v j).val : ℤ_[p]) • bM j)
          rw [Finset.smul_sum, map_sum, map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [smul_smul, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, ← sub_smul]
          have hdiff : ((c * v j).val : ℤ_[p]) - (c.val : ℤ_[p]) * ((v j).val : ℤ_[p]) ∈
              Ideal.span {(p : ℤ_[p]) ^ 1} := by
            rw [← htoZMod_ker, RingHom.mem_ker, map_sub, map_mul, map_natCast, map_natCast, map_natCast,
              ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_self]
          exact Submodule.smul_mem_smul hdiff trivial }
    have hbij : Function.Bijective φZ := by
      constructor
      · rw [injective_iff_map_eq_zero]
        intro v hv
        have hmem : ∑ j : Fin d, ((v j).val : ℤ_[p]) • bM j ∈
            Ideal.span {(p : ℤ_[p]) ^ 1} • (⊤ : Submodule ℤ_[p] M.Carrier) :=
          (Submodule.Quotient.mk_eq_zero _).mp hv
        have hex : ∃ y : M.Carrier, ((p : ℤ_[p]) ^ 1) • y = ∑ j : Fin d, ((v j).val : ℤ_[p]) • bM j := by
          refine Submodule.smul_induction_on hmem ?_ ?_
          · intro a ha m _
            rcases Ideal.mem_span_singleton.mp ha with ⟨q, rfl⟩
            exact ⟨q • m, by rw [smul_smul]⟩
          · rintro _ _ ⟨y₁, rfl⟩ ⟨y₂, rfl⟩
            exact ⟨y₁ + y₂, smul_add _ y₁ y₂⟩
        rcases hex with ⟨y, hy⟩
        funext j
        have hj := congrArg (fun z => bM.repr z j) hy.symm
        rw [map_smul, map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single j] at hj
        · simp only [map_smul, bM.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
            smul_eq_mul, mul_one, pow_one] at hj
          have hmod := congrArg (PadicInt.toZMod (p := p)) hj
          rw [map_natCast, ZMod.natCast_zmod_val, map_mul, map_natCast, ZMod.natCast_self, zero_mul] at hmod
          exact hmod
        · intro l _ hlj
          simp [bM.repr_self, hlj]
        · intro h; exact absurd (Finset.mem_univ j) h
      · intro q
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
        refine ⟨fun j => PadicInt.toZMod (bM.repr x j), ?_⟩
        change mkQ (∑ j : Fin d, (((PadicInt.toZMod (bM.repr x j)).val : ℤ_[p])) • bM j) = mkQ x
        conv_rhs => rw [← bM.sum_repr x]
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, ← sub_smul]
        have hdiff : ((PadicInt.toZMod (bM.repr x j)).val : ℤ_[p]) - bM.repr x j ∈
            Ideal.span {(p : ℤ_[p]) ^ 1} := by
          rw [← htoZMod_ker, RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
        exact Submodule.smul_mem_smul hdiff trivial
    rw [← (LinearEquiv.ofBijective φZ hbij).finrank_eq, Module.finrank_pi, Fintype.card_fin]
  -- Step 2: Base change `M_zmod` to `kbar = AlgebraicClosure (ZMod p)` and apply `HasCyclicSimpleDevissage`.
  let kbar := AlgebraicClosure (ZMod p)
  have : CharP kbar p := charP_of_injective_algebraMap (algebraMap (ZMod p) kbar).injective p
  let hperf := frobenius_surjective_of_isAlgClosed (p := p) kbar
  let hσ : ∀ c : ZMod p, algebraMap (ZMod p) kbar (frobenius (ZMod p) p c) =
      frobenius kbar p (algebraMap (ZMod p) kbar c) :=
    fun c => by rw [frobenius_def, frobenius_def, map_pow]
  let Mbar := M_zmod.baseChange kbar (frobenius kbar p) hσ
  let eq1 : WittMod p kbar 1 ≃+* kbar := WittMod.equivModOne p hperf
  let MbarW := Mbar.restrictScalars eq1.toRingHom (WittMod.equivModOne_frob p hperf) hperf
  have hdev : FLModule.HasCyclicSimpleDevissage (p := p) hperf MbarW :=
    FLModule.baseChange_algClosure_hasCyclicSimpleDevissage (p := p) (ZMod p) M_zmod
  obtain ⟨ιbar⟩ := exists_algClosure_zmod_embed_OFlat (p := p)
  let hfix_unit : ∀ (g : Unit) (x : kbar), (1 : Unit →* Gp p) g • ιbar x = ιbar x :=
    fun _ _ => one_smul _ _
  let Pbar := AcrisModUnramTarget (p := p) ιbar 1 (1 : Unit →* Gp p) hfix_unit
  obtain ⟨hfin_bar, hcard_bar⟩ :=
    TcrisHom.finite_and_natCard_of_hasCyclicSimpleDevissage (p := p) hperf ιbar (1 : Unit →* Gp p) hfix_unit hdev
  -- Compute `finrank kbar MbarW.Carrier = finrank (ZMod p) M_zmod.Carrier = d`.
  have hfr_bar : @Module.finrank kbar MbarW.Carrier _ _ (Module.compHom MbarW.Carrier eq1.symm.toRingHom) = d := by
    let : Module kbar MbarW.Carrier := Module.compHom MbarW.Carrier eq1.symm.toRingHom
    let eSame : MbarW.Carrier ≃ₗ[kbar] Mbar.Carrier :=
      { toFun := fun x => x, invFun := fun x => x, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
        map_add' := fun _ _ => rfl,
        map_smul' := fun c x => by
          let x' : Mbar.Carrier := x
          change (eq1 (eq1.symm c)) • x' = c • x'
          rw [RingEquiv.apply_symm_apply] }
    rw [eSame.finrank_eq]
    change Module.finrank kbar (kbar ⊗[ZMod p] M_zmod.Carrier) = d
    rw [Module.finrank_tensorProduct, Module.finrank_self, one_mul, hfinrank_zmod]
  rw [hfr_bar] at hcard_bar
  -- Step 3: Chain equivalences `TcrisHom M (AcrisMod 1) ≃ TcrisHom M₁ ≃ TcrisHom M_zmod ≃ TcrisHom Mbar ≃ TcrisHom MbarW`.
  have hσ_eq1 : ∀ c : kbar, eq1.symm (frobenius kbar p c) = WittMod.frob p kbar 1 (eq1.symm c) := fun c => by
    apply eq1.injective
    rw [RingEquiv.apply_symm_apply, WittMod.equivModOne_frob, RingEquiv.apply_symm_apply]
  let Pkbar : FLPeriodTarget kbar (frobenius kbar p) p Unit := Pbar.restrictScalars eq1.symm.toRingHom hσ_eq1
  let Pzmod : FLPeriodTarget (ZMod p) (frobenius (ZMod p) p) p Unit :=
    Pkbar.restrictScalars (algebraMap (ZMod p) kbar) hσ
  -- `TcrisHom MbarW Pbar ≃ TcrisHom Mbar Pkbar`.
  let eW : TcrisHom MbarW Pbar ≃ TcrisHom Mbar Pkbar :=
    { toFun := fun t =>
        { toLinearMap :=
            { toFun := fun x => t.toLinearMap x
              map_add' := fun x y => map_add t.toLinearMap x y
              map_smul' := fun c x => by
                have h := t.toLinearMap.map_smul' (eq1.symm c) x
                change t.toLinearMap ((eq1 (eq1.symm c)) • x) = _ at h
                rwa [RingEquiv.apply_symm_apply] at h }
          map_fil := fun i hi => t.map_fil i hi
          comm_divFrob := fun i hi x => t.comm_divFrob i hi x }
      invFun := fun t =>
        { toLinearMap :=
            { toFun := fun x => t.toLinearMap x
              map_add' := fun x y => map_add t.toLinearMap x y
              map_smul' := fun c x => by
                let x' : Mbar.Carrier := x
                have h := t.toLinearMap.map_smul' (eq1 c) x'
                let y : Pbar.Carrier := t.toLinearMap x'
                change t.toLinearMap ((eq1 c) • x') = (eq1.symm (eq1 c)) • y at h
                rwa [RingEquiv.symm_apply_apply] at h }
          map_fil := fun i hi => t.map_fil i hi
          comm_divFrob := fun i hi x => t.comm_divFrob i hi x }
      left_inv := fun _ => TcrisHom.ext fun _ => rfl
      right_inv := fun _ => TcrisHom.ext fun _ => rfl }
  -- `TcrisHom Mbar Pkbar ≃ TcrisHom M_zmod Pzmod` via `TcrisHom.baseChangeEquiv`.
  let eBC := (TcrisHom.baseChangeEquiv hσ M_zmod Pkbar).toEquiv
  -- `TcrisHom M_zmod Pzmod ≃ TcrisHom M₁ ((AcrisModPeriodTargetQuot 1).compGroupHom toGp)`.
  -- Both have the same `Carrier = AcrisMod 1`, `fil`, `divFrob`, and scalar action
  -- (since `ZMod p →+* AcrisMod 1` is unique).
  let PQ := (AcrisModPeriodTargetQuot (p := p) 1).compGroupHom (toGp (Γ := Γ))
  have hsmul_compat : ∀ (c : ZpMod p 1) (y : AcrisMod (p := p) 1),
      AcrisMod.ofWittMod (p := p) ιbar 1 (eq1.symm (algebraMap (ZMod p) kbar (eZ c))) * y =
      c • (y : PQ.Carrier) := by
    intro c y
    let f1 : ZpMod p 1 →+* AcrisMod (p := p) 1 :=
      ((AcrisMod.ofWittMod (p := p) ιbar 1).comp eq1.symm.toRingHom).comp
        ((algebraMap (ZMod p) kbar).comp eZ.toRingHom)
    let f2 : ZpMod p 1 →+* AcrisMod (p := p) 1 := AcrisMod.quotRingHom (p := p) 1
    have hf12 : f1 = f2 := by
      have : f1.comp eZ.symm.toRingHom = f2.comp eZ.symm.toRingHom := Subsingleton.elim _ _
      ext x
      have h := RingHom.congr_fun this (eZ x)
      simpa using h
    exact congrArg (· * y) (RingHom.congr_fun hf12 c)
  let eZmod : TcrisHom M_zmod Pzmod ≃ TcrisHom M₁ PQ :=
    { toFun := fun t =>
        { toLinearMap :=
            { toFun := fun x => t.toLinearMap x
              map_add' := fun x y => map_add t.toLinearMap x y
              map_smul' := fun c x => by
                have h := t.toLinearMap.map_smul' (eZ c) x
                let y : AcrisMod (p := p) 1 := t.toLinearMap x
                change t.toLinearMap ((eZ.symm (eZ c)) • x) =
                  AcrisMod.ofWittMod (p := p) ιbar 1 (eq1.symm (algebraMap (ZMod p) kbar (eZ c))) * y at h
                rw [RingEquiv.symm_apply_apply] at h
                exact h.trans (hsmul_compat c y) }
          map_fil := fun i hi => t.map_fil i hi
          comm_divFrob := fun i hi x => t.comm_divFrob i hi x }
      invFun := fun t =>
        { toLinearMap :=
            { toFun := fun x => t.toLinearMap x
              map_add' := fun x y => map_add t.toLinearMap x y
              map_smul' := fun c x => by
                have h := t.toLinearMap.map_smul' (eZ.symm c) x
                let y : AcrisMod (p := p) 1 := t.toLinearMap x
                have hsm := hsmul_compat (eZ.symm c) y
                rw [RingEquiv.apply_symm_apply] at hsm
                exact h.trans hsm.symm }
          map_fil := fun i hi => t.map_fil i hi
          comm_divFrob := fun i hi x => t.comm_divFrob i hi x }
      left_inv := fun _ => TcrisHom.ext fun _ => rfl
      right_inv := fun _ => TcrisHom.ext fun _ => rfl }
  let eTotal := ((eW.trans eBC).trans eZmod).trans eMod.toEquiv
  exact ⟨Finite.of_equiv _ eTotal, (Nat.card_congr eTotal.symm).trans hcard_bar⟩

end Section2ModPCardinality

/-! ============================================================================================
## Section 3: Transition Surjectivity (`hsurj`)
============================================================================================ -/

section Section3TransitionSurjectivity

variable {p : ℕ} [hp : ThePrime p]

/-- On `AcrisMod 1`, multiplication by `p` is zero. -/
private lemma AcrisMod.p_mul_one_eq_zero (x : AcrisMod (p := p) 1) :
    (p : AcrisMod (p := p) 1) * x = 0 := by
  have hp0 : (p : AcrisMod (p := p) 1) = 0 := by
    change AcrisMod.mk (p := p) 1 (p : Acris (p := p)) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [pow_one]; exact Ideal.subset_span rfl)
  rw [hp0, zero_mul]

/-- On `AcrisMod 1`, `ℤ_[p]`-scalar multiplication by `p` is zero. -/
private lemma AcrisMod.p_smul_one_eq_zero (x : AcrisMod (p := p) 1) :
    (p : ℤ_[p]) • x = 0 := by
  rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
  exact AcrisMod.p_mul_one_eq_zero x

/-- On `AcrisMod 1`, `divFrob 1 i` vanishes on `AcrisMod.fil 1 (i + 1)` for `i + 1 ≤ p - 1`. -/
private lemma AcrisMod.divFrob_one_eq_zero_of_mem_succ {i : ℕ} (hi : i + 1 ≤ p - 1)
    (x : AcrisMod (p := p) 1) (hx : x ∈ AcrisMod.fil (p := p) 1 (i + 1)) :
    AcrisMod.divFrob (p := p) 1 i (Nat.le_of_succ_le hi)
      ⟨x, AcrisMod.fil_antitone (p := p) 1 (Nat.le_succ i) hx⟩ = 0 := by
  rw [AcrisMod.divFrob_succ (p := p) 1 hi ⟨x, hx⟩, nsmul_eq_mul]
  exact AcrisMod.p_mul_one_eq_zero _

/-- On `WittMod p k 1` (for a char-`p` ring `k`), `(p : WittMod p k 1) = 0`. -/
private lemma WittMod.natCast_p_eq_zero_one {k : Type*} [Field k] [CharP k p]
    (hperf : Function.Surjective (frobenius k p)) :
    (p : @WittMod p ⟨hp.out⟩ k _ 1) = 0 := by
  let eq1 : @WittMod p ⟨hp.out⟩ k _ 1 ≃+* k := WittMod.equivModOne p hperf
  apply eq1.injective
  rw [map_natCast, map_zero, CharP.cast_eq_zero]

/-- **Mod-`p` Obstruction Surjectivity** for a torsion Fontaine–Laffaille module `N` over
`WittMod p k 1`: every family of `σ`-semilinear obstructions `c_i : N.fil i →ₛₗ[σ] AcrisMod 1`
vanishing on `N.fil (i + 1)` is of the form `Φ^i_P(y(x)) - y(Φ^i_N(x))` for some
filtration-preserving `WittMod p k 1`-linear map `y : N → AcrisMod 1`. -/
def ModPObsSurj {k : Type*} [Field k] [CharP k p] (_hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p))
    (N : FLModule (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p) : Prop :=
  let hfix : ∀ (g : Unit) (x : k), (1 : Unit →* Gp p) g • ι x = ι x := fun _ _ => one_smul _ _
  let P := AcrisModUnramTarget (p := p) ι 1 (1 : Unit →* Gp p) hfix
  ∀ (c : ∀ i : Fin (p - 1), N.fil i.1 →ₛₗ[@WittMod.frob p ⟨hp.out⟩ k _ _ 1] P.Carrier),
    (∀ (i : Fin (p - 1)) (x : N.Carrier) (hx : x ∈ N.fil (i.1 + 1)),
      c i ⟨x, N.fil_antitone (Nat.le_succ i.1) hx⟩ = 0) →
    ∃ (y : N.Carrier →ₗ[@WittMod p ⟨hp.out⟩ k _ 1] P.Carrier),
      (∀ (i : ℕ), i ≤ p - 1 → Submodule.map y (N.fil i) ≤ P.fil i) ∧
      (∀ (i : Fin (p - 1)) (x : N.fil i.1)
        (hyx : y x.1 ∈ P.fil i.1),
        P.divFrob i.1 (Nat.le_of_lt i.2) ⟨y x.1, hyx⟩ - y (N.divFrob i.1 x) = c i x)

/-- Transport `ModPObsSurj` along an `FLModule.Iso`. -/
private lemma ModPObsSurj.of_iso {k : Type*} [Field k] [CharP k p]
    (hperf : Function.Surjective (frobenius k p)) (ι : k →+* OFlat (p := p))
    {N₁ N₂ : FLModule (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p}
    (e : FLModule.Iso N₁ N₂) (h₂ : ModPObsSurj (p := p) hperf ι N₂) :
    ModPObsSurj (p := p) hperf ι N₁ := by
  let hfix : ∀ (g : Unit) (x : k), (1 : Unit →* Gp p) g • ι x = ι x := fun _ _ => one_smul _ _
  let P := AcrisModUnramTarget (p := p) ι 1 (1 : Unit →* Gp p) hfix
  intro c hc
  let c₂ : ∀ i : Fin (p - 1), N₂.fil i.1 →ₛₗ[@WittMod.frob p ⟨hp.out⟩ k _ _ 1] P.Carrier :=
    fun i =>
      { toFun := fun x => c i ⟨e.inv.toLinearMap x.1, e.inv.map_fil i.1 (Submodule.mem_map_of_mem x.2)⟩
        map_add' := fun x y => by
          have : (⟨e.inv.toLinearMap (x + y).1, e.inv.map_fil i.1 (Submodule.mem_map_of_mem (x + y).2)⟩ : N₁.fil i.1) =
              ⟨e.inv.toLinearMap x.1, e.inv.map_fil i.1 (Submodule.mem_map_of_mem x.2)⟩ +
              ⟨e.inv.toLinearMap y.1, e.inv.map_fil i.1 (Submodule.mem_map_of_mem y.2)⟩ :=
            Subtype.ext (map_add e.inv.toLinearMap x.1 y.1)
          rw [this, map_add]
        map_smul' := fun r x => by
          have : (⟨e.inv.toLinearMap (r • x).1, e.inv.map_fil i.1 (Submodule.mem_map_of_mem (r • x).2)⟩ : N₁.fil i.1) =
              r • ⟨e.inv.toLinearMap x.1, e.inv.map_fil i.1 (Submodule.mem_map_of_mem x.2)⟩ :=
            Subtype.ext (map_smul e.inv.toLinearMap r x.1)
          rw [this, map_smulₛₗ] }
  have hc₂ : ∀ (i : Fin (p - 1)) (x : N₂.Carrier) (hx : x ∈ N₂.fil (i.1 + 1)),
      c₂ i ⟨x, N₂.fil_antitone (Nat.le_succ i.1) hx⟩ = 0 := fun i x hx =>
    hc i (e.inv.toLinearMap x) (e.inv.map_fil (i.1 + 1) (Submodule.mem_map_of_mem hx))
  obtain ⟨y₂, hy₂_fil, hy₂_eq⟩ := h₂ c₂ hc₂
  refine ⟨y₂.comp e.hom.toLinearMap, ?_, ?_⟩
  · intro i hi
    rintro _ ⟨x, hx, rfl⟩
    exact hy₂_fil i hi ⟨e.hom.toLinearMap x, e.hom.map_fil i (Submodule.mem_map_of_mem hx), rfl⟩
  · intro i x hyx
    let x₂ : N₂.fil i.1 := ⟨e.hom.toLinearMap x.1, e.hom.map_fil i.1 (Submodule.mem_map_of_mem x.2)⟩
    have hcomm : e.hom.toLinearMap (N₁.divFrob i.1 x) = N₂.divFrob i.1 x₂ :=
      e.hom.comm_divFrob i.1 x
    have heq := hy₂_eq i x₂ hyx
    have hcomp : y₂ (e.hom.toLinearMap (N₁.divFrob i.1 x)) = y₂ (N₂.divFrob i.1 x₂) :=
      congrArg y₂ hcomm
    have hc_eq : c₂ i x₂ = c i x := by
      change c i ⟨e.inv.toLinearMap (e.hom.toLinearMap x.1), _⟩ = c i x
      congr 1
      apply Subtype.ext
      exact congrArg (fun f : FLModule.Hom N₁ N₁ => f.toLinearMap x.1) e.inv_hom
    change P.divFrob i.1 (Nat.le_of_lt i.2) ⟨y₂ x₂.1, hyx⟩ - y₂ (e.hom.toLinearMap (N₁.divFrob i.1 x)) = c i x
    rw [hcomp, ← hc_eq]
    exact heq

/-- `ModPObsSurj` for any `Subsingleton` module. -/
private lemma ModPObsSurj.zero {k : Type*} [Field k] [CharP k p]
    (hperf : Function.Surjective (frobenius k p)) (ι : k →+* OFlat (p := p))
    (N : FLModule (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p)
    (hsub : Subsingleton N.Carrier) :
    ModPObsSurj (p := p) hperf ι N := by
  intro c _
  refine ⟨0, fun i _ => by simp, fun i x hyx => ?_⟩
  have hx0 : x = 0 := Subtype.ext (hsub.elim x.1 0)
  subst hx0
  simp only [LinearMap.zero_apply, map_zero, sub_zero]
  exact map_zero _

/-- `ModPObsSurj` for `FLModule.rankOneUnit` over `WittMod p k 1`. -/
private lemma ModPObsSurj.rankOneUnit {k : Type*} [Field k] [CharP k p]
    (hperf : Function.Surjective (frobenius k p)) (ι : k →+* OFlat (p := p))
    (r : ℕ) (hr : r < p - 1) (u : (@WittMod p ⟨hp.out⟩ k _ 1)ˣ) :
    ModPObsSurj (p := p) hperf ι
      (FLModule.rankOneUnit (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p r hr u) := by
  let hfix : ∀ (g : Unit) (x : k), (1 : Unit →* Gp p) g • ι x = ι x := fun _ _ => one_smul _ _
  let P := AcrisModUnramTarget (p := p) ι 1 (1 : Unit →* Gp p) hfix
  intro c hc
  let R := @WittMod p ⟨hp.out⟩ k _ 1
  let σ := @WittMod.frob p ⟨hp.out⟩ k _ _ 1
  let N := FLModule.rankOneUnit R σ p r hr u
  have h1_mem : (1 : R) ∈ N.fil r := by
    change (1 : R) ∈ (if r ≤ r then (⊤ : Submodule R R) else ⊥)
    simp
  obtain ⟨z, hz⟩ := AcrisModUnramTarget.fundExactSurjUnit (p := p) ι 1 (1 : Unit →* Gp p) hfix
    r hr u (c ⟨r, hr⟩ ⟨(1 : R), h1_mem⟩)
  let y : N.Carrier →ₗ[R] P.Carrier := LinearMap.toSpanSingleton R P.Carrier z.1
  have hy_fil : ∀ (i : ℕ), i ≤ p - 1 → Submodule.map y (N.fil i) ≤ P.fil i := by
    intro i _
    rintro _ ⟨a, ha, rfl⟩
    change a ∈ (if i ≤ r then (⊤ : Submodule R R) else ⊥) at ha
    by_cases hir : i ≤ r
    · exact Submodule.smul_mem (P.fil i) a (P.fil_antitone hir z.2)
    · simp only [hir, ↓reduceIte, Submodule.mem_bot] at ha
      subst ha
      simp
  refine ⟨y, hy_fil, fun i x hyx => ?_⟩
  rcases lt_trichotomy i.1 r with hlt | heq | hgt
  · -- `i < r`: `x ∈ N.fil (i + 1)`, so all three terms vanish.
    have hx_succ : x.1 ∈ N.fil (i.1 + 1) := by
      change x.1 ∈ (if i.1 + 1 ≤ r then (⊤ : Submodule R R) else ⊥)
      simp only [Nat.succ_le_of_lt hlt, ↓reduceIte, Submodule.mem_top]
    have hc0 : c i x = 0 := hc i x.1 hx_succ
    have hN0 : N.divFrob i.1 x = 0 := by
      rw [N.divFrob_succ i.1 ⟨x.1, hx_succ⟩, ← Nat.cast_smul_eq_nsmul R,
        WittMod.natCast_p_eq_zero_one (p := p) hperf, zero_smul]
    have hP0 : P.divFrob i.1 (Nat.le_of_lt i.2) ⟨y x.1, hyx⟩ = 0 :=
      AcrisMod.divFrob_one_eq_zero_of_mem_succ (p := p) (Nat.succ_le_of_lt i.2) (y x.1)
        (hy_fil (i.1 + 1) (Nat.succ_le_of_lt i.2) ⟨x.1, hx_succ, rfl⟩)
    rw [hP0, hN0, map_zero, sub_zero, hc0]
  · -- `i = r`: `x = x.1 • 1`
    have hi_eq : i = ⟨r, hr⟩ := Fin.ext heq
    subst hi_eq
    have hx_smul : x = x.1 • (⟨(1 : R), h1_mem⟩ : N.fil r) := Subtype.ext (by simp)
    have hLHS_smul : P.divFrob r (Nat.le_of_lt hr) ⟨y x.1, hyx⟩ =
        σ x.1 • P.divFrob r (Nat.le_of_lt hr) z := by
      have h1 : (⟨y x.1, hyx⟩ : P.fil r) = x.1 • z := Subtype.ext rfl
      rw [h1, map_smulₛₗ]
    have hN_eq : N.divFrob r x = σ x.1 * u.val := by
      dsimp only [N, FLModule.rankOneUnit]
      simp [mul_comm]
    have hRHS_smul : y (N.divFrob r x) = σ x.1 • (u.val • z.1) := by
      rw [hN_eq]
      change (σ x.1 * u.val) • z.1 = σ x.1 • (u.val • z.1)
      rw [mul_smul]
    rw [hLHS_smul, hRHS_smul, ← smul_sub, hz]
    conv_rhs => rw [hx_smul]
    rw [map_smulₛₗ]
  · -- `i > r`: `N.fil i = ⊥`, so `x = 0`.
    have hx_mem : x.1 ∈ (if i.1 ≤ r then (⊤ : Submodule R R) else ⊥) := x.2
    simp only [not_le_of_gt hgt, ↓reduceIte, Submodule.mem_bot] at hx_mem
    have hx0 : x = 0 := Subtype.ext hx_mem
    subst hx0
    simp only [map_zero, sub_zero]
    have h0 : (⟨y (0 : N.fil i.1).1, hyx⟩ : P.fil i.1) = 0 := Subtype.ext (map_zero y)
    rw [h0]
    exact map_zero (P.divFrob i.1 (Nat.le_of_lt i.2))

/-- `ModPObsSurj` for `FLModule.cyclicSimpleWittModOne`. -/
private lemma ModPObsSurj.cyclicSimple {k : Type*} [Field k] [CharP k p]
    (hperf : Function.Surjective (frobenius k p)) (ι : k →+* OFlat (p := p))
    (d : ℕ) (hd : 0 < d) (r : Fin d → ℕ) (hr : ∀ j : Fin d, r j < p - 1) (u : kˣ) :
    ModPObsSurj (p := p) hperf ι
      (FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r hr u) := by
  let hfix : ∀ (g : Unit) (x : k), (1 : Unit →* Gp p) g • ι x = ι x := fun _ _ => one_smul _ _
  let P := AcrisModUnramTarget (p := p) ι 1 (1 : Unit →* Gp p) hfix
  intro c hc
  let R := @WittMod p ⟨hp.out⟩ k _ 1
  let σ := @WittMod.frob p ⟨hp.out⟩ k _ _ 1
  let eq1 : R ≃+* k := WittMod.equivModOne p hperf
  let N := FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r hr u
  let ej : Fin d → N.Carrier := fun j => Pi.single (M := fun _ : Fin d => k) j (1 : k)
  have he_mem : ∀ j : Fin d, ej j ∈ N.fil (r j) := fun j l hl => by
    change Pi.single (M := fun _ : Fin d => k) j (1 : k) l = 0
    by_cases hlj : l = j
    · subst hlj; exact absurd hl (lt_irrefl _)
    · exact Pi.single_eq_of_ne hlj _
  let uFin : Fin d → kˣ := fun j => if (finNext hd j).val = 0 then u else 1
  let v : Fin d → (AcrisMod (p := p) 1)ˣ := fun j =>
    Units.map ((AcrisMod.ofWittMod (p := p) ι 1).comp eq1.symm.toRingHom).toMonoidHom (uFin j)
  obtain ⟨z, hz⟩ := AcrisMod.cyclic_divFrob_surjective (p := p) 1 d hd r hr v
    (fun j => c ⟨r j, hr j⟩ ⟨ej j, he_mem j⟩)
  let zP : Fin d → P.Carrier := fun j => (z j).1
  -- Define `y : N.Carrier →ₗ[R] P.Carrier` by `y a = ∑ j, eq1.symm (a j) • zP j`.
  let y : N.Carrier →ₗ[R] P.Carrier :=
    { toFun := fun a => ∑ j : Fin d, eq1.symm (a j) • zP j
      map_add' := fun a b => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        change eq1.symm (a j + b j) • zP j = _
        rw [map_add, add_smul]
      map_smul' := fun s a => by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        change eq1.symm (eq1 s * a j) • zP j = s • (eq1.symm (a j) • zP j)
        rw [map_mul, RingEquiv.symm_apply_apply, mul_smul] }
  have hy_single : ∀ j : Fin d, y (ej j) = zP j := fun j => by
    change ∑ l : Fin d, eq1.symm (Pi.single (M := fun _ : Fin d => k) j (1 : k) l) • zP l = zP j
    rw [Finset.sum_eq_single j]
    · rw [Pi.single_eq_same, map_one, one_smul]
    · intro l _ hlj
      rw [Pi.single_eq_of_ne hlj, map_zero, zero_smul]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hy_fil : ∀ (i : ℕ), i ≤ p - 1 → Submodule.map y (N.fil i) ≤ P.fil i := by
    intro i _
    rintro _ ⟨a, ha, rfl⟩
    change ∑ j : Fin d, eq1.symm (a j) • zP j ∈ P.fil i
    refine Submodule.sum_mem (P.fil i) fun j _ => ?_
    by_cases hir : i ≤ r j
    · exact Submodule.smul_mem (P.fil i) _ (P.fil_antitone hir (z j).2)
    · have haj : a j = 0 := ha j (lt_of_not_ge hir)
      rw [haj, map_zero, zero_smul]
      exact Submodule.zero_mem _
  refine ⟨y, hy_fil, fun i x hyx => ?_⟩
  -- Decompose `x` as `∑ j, eq1.symm (x.1 j) • ej j` inside `N.fil i.1`.
  have hterm_mem : ∀ j : Fin d, (eq1.symm (x.1 j) • ej j) ∈ N.fil i.1 := by
    intro j l hl
    change eq1 (eq1.symm (x.1 j)) * Pi.single (M := fun _ : Fin d => k) j (1 : k) l = 0
    rw [RingEquiv.apply_symm_apply]
    by_cases hlj : l = j
    · subst hlj
      rw [x.2 l hl, zero_mul]
    · rw [Pi.single_eq_of_ne hlj, mul_zero]
  have hx_decomp : x = ∑ j : Fin d, (⟨eq1.symm (x.1 j) • ej j, hterm_mem j⟩ : N.fil i.1) := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    funext l
    have hsum : (∑ j : Fin d, (eq1.symm (x.1 j) • ej j : Fin d → k)) l =
        ∑ j : Fin d, (eq1.symm (x.1 j) • ej j : Fin d → k) l :=
      Finset.sum_apply l Finset.univ (fun j => (eq1.symm (x.1 j) • ej j : Fin d → k))
    change (x.1 : Fin d → k) l = (∑ j : Fin d, (eq1.symm (x.1 j) • ej j : Fin d → k)) l
    rw [hsum, Finset.sum_eq_single l]
    · change x.1 l = eq1 (eq1.symm (x.1 l)) * Pi.single (M := fun _ : Fin d => k) l (1 : k) l
      rw [RingEquiv.apply_symm_apply, Pi.single_eq_same, mul_one]
    · intro j _ hjl
      change eq1 (eq1.symm (x.1 j)) * Pi.single (M := fun _ : Fin d => k) j (1 : k) l = 0
      rw [Pi.single_eq_of_ne (Ne.symm hjl), mul_zero]
    · intro h; exact absurd (Finset.mem_univ l) h
  -- Rewrite LHS and RHS as sums over `j : Fin d`.
  have hyx_decomp : (⟨y x.1, hyx⟩ : P.fil i.1) =
      ∑ j : Fin d, ⟨y (eq1.symm (x.1 j) • ej j),
        hy_fil i.1 (Nat.le_of_lt i.2) ⟨_, hterm_mem j, rfl⟩⟩ := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    change y x.1 = ∑ j : Fin d, y (eq1.symm (x.1 j) • ej j)
    rw [← map_sum]
    have hval := congrArg Subtype.val hx_decomp
    rw [Submodule.coe_sum] at hval
    exact congrArg y hval
  rw [hyx_decomp, map_sum]
  conv_lhs =>
    arg 2
    rw [hx_decomp, map_sum, map_sum]
  rw [← Finset.sum_sub_distrib]
  conv_rhs => rw [hx_decomp, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hir : i.1 ≤ r j
  · -- `i ≤ r j`: split into `i < r j` (both sides 0) and `i = r j` (use `hz j`).
    rcases lt_or_eq_of_le hir with hlt | heq
    · have hmem_succ : (eq1.symm (x.1 j) • ej j) ∈ N.fil (i.1 + 1) := by
        intro l hl
        change eq1 (eq1.symm (x.1 j)) * Pi.single (M := fun _ : Fin d => k) j (1 : k) l = 0
        by_cases hlj : l = j
        · subst hlj; exact absurd (Nat.succ_le_of_lt hlt) (not_le_of_gt hl)
        · rw [Pi.single_eq_of_ne hlj, mul_zero]
      have hc0 : c i ⟨eq1.symm (x.1 j) • ej j, hterm_mem j⟩ = 0 :=
        hc i _ hmem_succ
      have hN0 : N.divFrob i.1 ⟨eq1.symm (x.1 j) • ej j, hterm_mem j⟩ = 0 := by
        rw [N.divFrob_succ i.1 ⟨_, hmem_succ⟩, ← Nat.cast_smul_eq_nsmul R,
          WittMod.natCast_p_eq_zero_one (p := p) hperf, zero_smul]
      have hP0 : P.divFrob i.1 (Nat.le_of_lt i.2)
          ⟨y (eq1.symm (x.1 j) • ej j),
            hy_fil i.1 (Nat.le_of_lt i.2) ⟨_, hterm_mem j, rfl⟩⟩ = 0 :=
        AcrisMod.divFrob_one_eq_zero_of_mem_succ (p := p) (Nat.succ_le_of_lt i.2) _
          (hy_fil (i.1 + 1) (Nat.succ_le_of_lt i.2) ⟨_, hmem_succ, rfl⟩)
      rw [hP0, hN0, map_zero, sub_zero, hc0]
    · -- `i.1 = r j`
      have hi_eq : i = ⟨r j, hr j⟩ := Fin.ext heq
      subst hi_eq
      set s : R := eq1.symm (x.1 j)
      have hterm_eq : (⟨s • ej j, hterm_mem j⟩ : N.fil (r j)) =
          s • ⟨ej j, he_mem j⟩ := Subtype.ext rfl
      have hP_smul : P.divFrob (r j) (Nat.le_of_lt (hr j))
          ⟨y (s • ej j), hy_fil (r j) (Nat.le_of_lt (hr j)) ⟨_, hterm_mem j, rfl⟩⟩ =
          σ s • P.divFrob (r j) (Nat.le_of_lt (hr j)) ⟨zP j, (z j).2⟩ := by
        have hsub : (⟨y (s • ej j), hy_fil (r j) (Nat.le_of_lt (hr j)) ⟨_, hterm_mem j, rfl⟩⟩ : P.fil (r j)) =
            s • ⟨zP j, (z j).2⟩ := by
          apply Subtype.ext
          change y (s • ej j) = s • zP j
          rw [map_smul, hy_single j]
        rw [hsub, map_smulₛₗ]
      have hN_single : N.divFrob (r j) ⟨ej j, he_mem j⟩ =
          eq1.symm (uFin j).val • ej (finNext hd j) := by
        funext l
        change (FLModule.cyclicSimple (p := p) k d hd r hr u).divFrob (r j) ⟨ej j, he_mem j⟩ l =
          eq1 (eq1.symm (uFin j).val) * Pi.single (M := fun _ : Fin d => k) (finNext hd j) (1 : k) l
        rw [RingEquiv.apply_symm_apply]
        change (if r (finPrev hd l) = r j then
            (if l.val = 0 then u.val else 1) *
              (Pi.single (M := fun _ : Fin d => k) j (1 : k) (finPrev hd l)) ^ p
          else 0) = (uFin j).val * Pi.single (M := fun _ : Fin d => k) (finNext hd j) (1 : k) l
        by_cases hlj : l = finNext hd j
        · subst hlj
          rw [finPrev_finNext hd j, Pi.single_eq_same, Pi.single_eq_same, one_pow, mul_one, mul_one]
          simp only [↓reduceIte]
          by_cases h0 : (finNext hd j).val = 0 <;> simp [uFin, h0]
        · have hprev : finPrev hd l ≠ j := fun h => hlj (by rw [← h, finNext_finPrev])
          rw [Pi.single_eq_of_ne hprev, Pi.single_eq_of_ne hlj, zero_pow hp.out.ne_zero, mul_zero, mul_zero, ite_self]
      let vP : P.Carrier := (v j).val * (z (finNext hd j)).1
      have hN_smul : y (N.divFrob (r j) ⟨s • ej j, hterm_mem j⟩) = σ s • vP := by
        rw [hterm_eq, map_smulₛₗ, hN_single, map_smul, map_smul, hy_single (finNext hd j)]
        rfl
      have hsub_eq : P.divFrob (r j) (Nat.le_of_lt (hr j)) ⟨zP j, (z j).2⟩ - vP =
          c ⟨r j, hr j⟩ ⟨ej j, he_mem j⟩ := hz j
      rw [hP_smul, hN_smul, ← smul_sub, hsub_eq, hterm_eq, map_smulₛₗ]
  · -- `i > r j`: `x.1 j = 0`, so both sides are 0.
    have hxj : x.1 j = 0 := x.2 j (lt_of_not_ge hir)
    have h0 : (⟨eq1.symm (x.1 j) • ej j, hterm_mem j⟩ : N.fil i.1) = 0 := by
      apply Subtype.ext
      change eq1.symm (x.1 j) • ej j = 0
      rw [hxj, map_zero, zero_smul]
    have hP0 : (⟨y (eq1.symm (x.1 j) • ej j),
        hy_fil i.1 (Nat.le_of_lt i.2) ⟨_, hterm_mem j, rfl⟩⟩ : P.fil i.1) = 0 := by
      apply Subtype.ext
      change y (eq1.symm (x.1 j) • ej j) = 0
      rw [hxj, map_zero, zero_smul, map_zero]
    rw [h0, hP0, map_zero, map_zero, map_zero, map_zero, sub_zero]

/-- **Filtration-Preserving Extension over a Field**: given a strict short exact sequence
`S : FLModule.StrictShortExact A E B` over `R = WittMod p k 1` (which is a field isomorphic to `k`),
any filtration-preserving `R`-linear map `yA : A.Carrier →ₗ[R] P.Carrier` extends to a
filtration-preserving `R`-linear map `yTilde : E.Carrier →ₗ[R] P.Carrier` with `yTilde ∘ S.ι = yA`. -/
private lemma exists_filPreserving_extension_of_strictShortExact {k : Type*} [Field k] [CharP k p]
    (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p))
    {A E B : FLModule (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p}
    (S : FLModule.StrictShortExact A E B)
    (yA : A.Carrier →ₗ[@WittMod p ⟨hp.out⟩ k _ 1]
      (AcrisModUnramTarget (p := p) ι 1 (1 : Unit →* Gp p) (fun _ _ => one_smul _ _)).Carrier)
    (hyA_fil : ∀ (i : ℕ), i ≤ p - 1 → Submodule.map yA (A.fil i) ≤
      (AcrisModUnramTarget (p := p) ι 1 (1 : Unit →* Gp p) (fun _ _ => one_smul _ _)).fil i) :
    let P := AcrisModUnramTarget (p := p) ι 1 (1 : Unit →* Gp p) (fun _ _ => one_smul _ _)
    ∃ yTilde : E.Carrier →ₗ[@WittMod p ⟨hp.out⟩ k _ 1] P.Carrier,
      (∀ (i : ℕ), i ≤ p - 1 → Submodule.map yTilde (E.fil i) ≤ P.fil i) ∧
      (∀ a : A.Carrier, yTilde (S.ι.toLinearMap a) = yA a) := by
  intro P
  let R := @WittMod p ⟨hp.out⟩ k _ 1
  let eq1 : R ≃+* k := WittMod.equivModOne p hperf
  -- Downward induction on `t : ℕ` for `m = (p - 1) - t`:
  -- construct `g : E.fil m →ₗ[R] P.Carrier` agreeing with `yA` on `S.ι (A.fil m)` and preserving `fil i` for `m ≤ i ≤ p - 1`.
  suffices hstep : ∀ t : ℕ, t ≤ p - 1 →
      let m := (p - 1) - t
      ∃ g : E.fil m →ₗ[R] P.Carrier,
        (∀ (i : ℕ), (hmi : m ≤ i) → i ≤ p - 1 →
          ∀ (x : E.Carrier) (hx : x ∈ E.fil i),
            g ⟨x, E.fil_antitone hmi hx⟩ ∈ P.fil i) ∧
        (∀ (a : A.Carrier) (ha : a ∈ A.fil m),
          g ⟨S.ι.toLinearMap a, S.ι.map_fil m (Submodule.mem_map_of_mem ha)⟩ = yA a) by
    obtain ⟨g0, hg0_fil, hg0_A⟩ := hstep (p - 1) le_rfl
    have hm0 : (p - 1) - (p - 1) = 0 := Nat.sub_self _
    let e0 : E.Carrier ≃ₗ[R] E.fil ((p - 1) - (p - 1)) :=
      { toFun := fun x => ⟨x, by rw [hm0, E.fil_zero]; trivial⟩
        invFun := fun x => x.1
        left_inv := fun _ => rfl
        right_inv := fun _ => Subtype.ext rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    refine ⟨g0.comp e0.toLinearMap, ?_, ?_⟩
    · intro i hi
      rintro _ ⟨x, hx, rfl⟩
      exact hg0_fil i (by omega) hi x hx
    · intro a
      have ha0 : a ∈ A.fil ((p - 1) - (p - 1)) := by rw [hm0, A.fil_zero]; trivial
      exact hg0_A a ha0
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨0, fun i _ _ _ _ => Submodule.zero_mem _, fun a ha => ?_⟩
    simp only [Nat.sub_zero, LinearMap.zero_apply] at ha ⊢
    rw [A.fil_top, Submodule.mem_bot] at ha
    subst ha
    exact (map_zero yA).symm
  | succ t ih =>
    intro ht
    obtain ⟨g1, hg1_fil, hg1_A⟩ := ih (Nat.le_of_succ_le ht)
    set m : ℕ := (p - 1) - (t + 1)
    have hm_succ : m + 1 = (p - 1) - t := by omega
    -- Submodules `U₁ = E.fil (m + 1)` and `U₂ = S.ι (A.fil m)` inside `E.fil m`.
    let U₁ : Submodule R (E.fil m) :=
      Submodule.comap (E.fil m).subtype (E.fil (m + 1))
    let U₂ : Submodule R (E.fil m) :=
      Submodule.comap (E.fil m).subtype (Submodule.map S.ι.toLinearMap (A.fil m))
    -- Linear maps `f₁ : U₁ →ₗ[R] P.Carrier` and `f₂ : U₂ →ₗ[R] P.Carrier`.
    let f₁ : U₁ →ₗ[R] P.Carrier :=
      { toFun := fun u => g1 ⟨u.1.1, hm_succ ▸ u.2⟩
        map_add' := fun u v => map_add g1 ⟨u.1.1, hm_succ ▸ u.2⟩ ⟨v.1.1, hm_succ ▸ v.2⟩
        map_smul' := fun r u => map_smul g1 r ⟨u.1.1, hm_succ ▸ u.2⟩ }
    let eιA : A.fil m ≃ₗ[R] U₂ :=
      { toFun := fun a =>
          ⟨⟨S.ι.toLinearMap a.1, S.ι.map_fil m (Submodule.mem_map_of_mem a.2)⟩,
            Submodule.mem_map_of_mem a.2⟩
        invFun := fun u =>
          ⟨u.2.choose, u.2.choose_spec.1⟩
        left_inv := fun a => by
          apply Subtype.ext
          exact S.inj (Submodule.mem_map_of_mem a.2).choose_spec.2
        right_inv := fun u => by
          apply Subtype.ext; apply Subtype.ext
          exact u.2.choose_spec.2
        map_add' := fun a b => by
          apply Subtype.ext; apply Subtype.ext
          exact map_add S.ι.toLinearMap a.1 b.1
        map_smul' := fun r a => by
          apply Subtype.ext; apply Subtype.ext
          exact map_smul S.ι.toLinearMap r a.1 }
    let f₂ : U₂ →ₗ[R] P.Carrier := (yA.comp (A.fil m).subtype).comp eιA.symm.toLinearMap
    -- Agreement on `U₁ ⊓ U₂` by `S.strict_ι (m + 1)`:
    have hagree : ∀ (u₁ : U₁) (u₂ : U₂), (u₁ : E.fil m) = (u₂ : E.fil m) → f₁ u₁ = f₂ u₂ := by
      intro u₁ u₂ hu
      obtain ⟨a, ha_eq⟩ := eιA.surjective u₂
      subst ha_eq
      have hSia : S.ι.toLinearMap a.1 = u₁.1.1 := congrArg Subtype.val hu.symm
      have hmem : S.ι.toLinearMap a.1 ∈ E.fil (m + 1) ⊓ LinearMap.range S.ι.toLinearMap :=
        ⟨hSia.symm ▸ u₁.2, ⟨a.1, rfl⟩⟩
      rw [← S.strict_ι (m + 1)] at hmem
      rcases hmem with ⟨a', ha', ha'eq⟩
      have haa' : a' = a.1 := S.inj ha'eq
      rw [haa'] at ha'
      have h1 : f₁ u₁ = g1 ⟨S.ι.toLinearMap a.1, S.ι.map_fil ((p - 1) - t) (Submodule.mem_map_of_mem (hm_succ ▸ ha'))⟩ := by
        change g1 ⟨u₁.1.1, hm_succ ▸ u₁.2⟩ = _
        congr 1; exact Subtype.ext hSia.symm
      rw [h1, hg1_A a.1 (hm_succ ▸ ha')]
      change yA a.1 = yA (eιA.symm (eιA a)).1
      rw [eιA.symm_apply_apply]
    -- Glue `f₁` and `f₂` on `W = U₁ ⊔ U₂` via `Submodule.exists_isCompl` on `U₁ ⊓ U₂ ≤ U₂` (or `LinearMap.coprod` quotient).
    let W : Submodule R (E.fil m) := U₁ ⊔ U₂
    -- Direct quotient construction: `Φ : U₁ × U₂ →ₗ[R] W`, `(u₁, u₂) ↦ u₁ + u₂`, and `Ψ : U₁ × U₂ →ₗ[R] P.Carrier`, `(u₁, u₂) ↦ f₁ u₁ + f₂ u₂`.
    let Φ : (U₁ × U₂) →ₗ[R] W :=
      { toFun := fun p => ⟨p.1.1 + p.2.1, Submodule.add_mem_sup p.1.2 p.2.2⟩
        map_add' := fun p q => Subtype.ext (by simp [add_add_add_comm])
        map_smul' := fun r p => Subtype.ext (by simp [smul_add]) }
    have hΦ_surj : Function.Surjective Φ := fun w => by
      rcases Submodule.mem_sup.mp w.2 with ⟨u₁, hu₁, u₂, hu₂, hsum⟩
      exact ⟨(⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩), Subtype.ext hsum⟩
    let Ψ : (U₁ × U₂) →ₗ[R] P.Carrier := f₁.coprod f₂
    have hker : LinearMap.ker Φ ≤ LinearMap.ker Ψ := by
      intro p hp
      have h0 : p.1.1 + p.2.1 = 0 := congrArg Subtype.val hp
      have heq : ((-p.1 : U₁) : E.fil m) = (p.2 : E.fil m) := by
        change -p.1.1 = p.2.1
        exact eq_neg_of_add_eq_zero_right h0 |>.symm
      have hf := hagree (-p.1) p.2 heq
      rw [map_neg] at hf
      change f₁ p.1 + f₂ p.2 = 0
      rw [← hf, add_neg_cancel]
    -- Since `R` is a field, `W` has a complement `C` in `E.fil m`; define `gW : W →ₗ[R] P.Carrier` and extend by `0` on `C`.
    let eΦ := LinearMap.quotKerEquivOfSurjective Φ hΦ_surj
    let gW : W →ₗ[R] P.Carrier :=
      (Submodule.liftQ (LinearMap.ker Φ) Ψ hker).comp eΦ.symm.toLinearMap
    have hgW_u₁ : ∀ u₁ : U₁, gW ⟨u₁.1, Submodule.mem_sup_left u₁.2⟩ = f₁ u₁ := fun u₁ => by
      have h1 : (⟨u₁.1, Submodule.mem_sup_left u₁.2⟩ : W) = eΦ (Submodule.Quotient.mk (u₁, 0)) :=
        Subtype.ext (by simp [eΦ, Φ])
      rw [h1, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, eΦ.symm_apply_apply]
      simp [Ψ]
    have hgW_u₂ : ∀ u₂ : U₂, gW ⟨u₂.1, Submodule.mem_sup_right u₂.2⟩ = f₂ u₂ := fun u₂ => by
      have h1 : (⟨u₂.1, Submodule.mem_sup_right u₂.2⟩ : W) = eΦ (Submodule.Quotient.mk (0, u₂)) :=
        Subtype.ext (by simp [eΦ, Φ])
      rw [h1, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, eΦ.symm_apply_apply]
      simp [Ψ]
    -- Obtain an `R`-submodule complement `C` of `W` by transferring to the `k`-vector space via `eq1.symm`.
    have hexC : ∃ C : Submodule R (E.fil m), IsCompl W C := by
      let : Module k (E.fil m) := Module.compHom (E.fil m) eq1.symm.toRingHom
      let Wk : Submodule k (E.fil m) :=
        { carrier := W.carrier
          add_mem' := W.add_mem'
          zero_mem' := W.zero_mem'
          smul_mem' := fun c x hx => W.smul_mem (eq1.symm c) hx }
      obtain ⟨Ck, hWk⟩ := Submodule.exists_isCompl Wk
      let C : Submodule R (E.fil m) :=
        { carrier := Ck.carrier
          add_mem' := Ck.add_mem'
          zero_mem' := Ck.zero_mem'
          smul_mem' := fun r x hx => by
            have h := Ck.smul_mem (eq1 r) hx
            change (eq1.symm (eq1 r)) • x ∈ Ck at h
            rwa [RingEquiv.symm_apply_apply] at h }
      refine ⟨C, ?_, ?_⟩
      · rw [disjoint_iff, eq_bot_iff]
        intro x ⟨hxW, hxC⟩
        have hx : x ∈ Wk ⊓ Ck := ⟨hxW, hxC⟩
        rw [hWk.inf_eq_bot] at hx
        exact hx
      · rw [codisjoint_iff, eq_top_iff]
        intro x _
        have hx : x ∈ Wk ⊔ Ck := by rw [hWk.sup_eq_top]; trivial
        rcases Submodule.mem_sup.mp hx with ⟨w, hw, c, hc, rfl⟩
        exact Submodule.add_mem_sup hw hc
    obtain ⟨C, hWC⟩ := hexC
    let g : E.fil m →ₗ[R] P.Carrier := gW.comp (Submodule.projectionOnto W C hWC)
    refine ⟨g, ?_, ?_⟩
    · intro i hmi hip x hx
      by_cases hi_eq : i = m
      · subst hi_eq
        -- `g ⟨x, hx⟩ = gW (proj ⟨x, hx⟩) ∈ P.fil m` because `gW (W) ≤ P.fil m`.
        let w : W := Submodule.projectionOnto W C hWC ⟨x, hx⟩
        obtain ⟨⟨u₁, u₂⟩, hw⟩ := hΦ_surj w
        have hgw : g ⟨x, hx⟩ = f₁ u₁ + f₂ u₂ := by
          change gW w = f₁ u₁ + f₂ u₂
          rw [← hw]
          have h1 : Φ (u₁, u₂) = eΦ (Submodule.Quotient.mk (u₁, u₂)) := rfl
          rw [h1, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, eΦ.symm_apply_apply]
          rfl
        rw [hgw]
        refine Submodule.add_mem (P.fil m) ?_ ?_
        · exact P.fil_antitone (Nat.le_succ m)
            (hg1_fil (m + 1) (by omega) (by omega) u₁.1.1 u₁.2)
        · obtain ⟨a, rfl⟩ := eιA.surjective u₂
          change yA (eιA.symm (eιA a)).1 ∈ P.fil m
          rw [eιA.symm_apply_apply]
          exact hyA_fil m (by omega) (Submodule.mem_map_of_mem a.2)
      · have hmi1 : m + 1 ≤ i := by omega
        have hx1 : x ∈ E.fil (m + 1) := E.fil_antitone hmi1 hx
        let u₁ : U₁ := ⟨⟨x, E.fil_antitone (by omega) hx⟩, hx1⟩
        have hproj : Submodule.projectionOnto W C hWC u₁.1 = ⟨u₁.1, Submodule.mem_sup_left u₁.2⟩ :=
          Submodule.projectionOnto_apply_left hWC ⟨u₁.1, Submodule.mem_sup_left u₁.2⟩
        change gW (Submodule.projectionOnto W C hWC u₁.1) ∈ P.fil i
        rw [hproj, hgW_u₁ u₁]
        exact hg1_fil i (by omega) hip x hx
    · intro a ha
      let u₂ : U₂ := eιA ⟨a, ha⟩
      have hproj : Submodule.projectionOnto W C hWC u₂.1 = ⟨u₂.1, Submodule.mem_sup_right u₂.2⟩ :=
        Submodule.projectionOnto_apply_left hWC ⟨u₂.1, Submodule.mem_sup_right u₂.2⟩
      change gW (Submodule.projectionOnto W C hWC u₂.1) = yA a
      rw [hproj, hgW_u₂ u₂]
      change yA (eιA.symm (eιA ⟨a, ha⟩)).1 = yA a
      rw [eιA.symm_apply_apply]

/-- `ModPObsSurj` is closed under strict short exact sequences. -/
private lemma ModPObsSurj.ext {k : Type*} [Field k] [CharP k p]
    (hperf : Function.Surjective (frobenius k p)) (ι : k →+* OFlat (p := p))
    {A E B : FLModule (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p}
    (S : FLModule.StrictShortExact A E B)
    (hA : ModPObsSurj (p := p) hperf ι A) (hB : ModPObsSurj (p := p) hperf ι B) :
    ModPObsSurj (p := p) hperf ι E := by
  let hfix : ∀ (g : Unit) (x : k), (1 : Unit →* Gp p) g • ι x = ι x := fun _ _ => one_smul _ _
  let P := AcrisModUnramTarget (p := p) ι 1 (1 : Unit →* Gp p) hfix
  intro c hc
  let R := @WittMod p ⟨hp.out⟩ k _ 1
  let σ := @WittMod.frob p ⟨hp.out⟩ k _ _ 1
  -- Step 1: Restrict `c` to `A` and solve `yA`.
  let cA : ∀ i : Fin (p - 1), A.fil i.1 →ₛₗ[σ] P.Carrier := fun i =>
    { toFun := fun a => c i ⟨S.ι.toLinearMap a.1, S.ι.map_fil i.1 (Submodule.mem_map_of_mem a.2)⟩
      map_add' := fun a₁ a₂ => by
        have h : (⟨S.ι.toLinearMap (a₁ + a₂).1, S.ι.map_fil i.1 (Submodule.mem_map_of_mem (a₁ + a₂).2)⟩ : E.fil i.1) =
            ⟨S.ι.toLinearMap a₁.1, S.ι.map_fil i.1 (Submodule.mem_map_of_mem a₁.2)⟩ +
            ⟨S.ι.toLinearMap a₂.1, S.ι.map_fil i.1 (Submodule.mem_map_of_mem a₂.2)⟩ :=
          Subtype.ext (map_add S.ι.toLinearMap a₁.1 a₂.1)
        rw [h, map_add]
      map_smul' := fun r a => by
        have h : (⟨S.ι.toLinearMap (r • a).1, S.ι.map_fil i.1 (Submodule.mem_map_of_mem (r • a).2)⟩ : E.fil i.1) =
            r • ⟨S.ι.toLinearMap a.1, S.ι.map_fil i.1 (Submodule.mem_map_of_mem a.2)⟩ :=
          Subtype.ext (map_smul S.ι.toLinearMap r a.1)
        rw [h, map_smulₛₗ] }
  have hcA : ∀ (i : Fin (p - 1)) (a : A.Carrier) (ha : a ∈ A.fil (i.1 + 1)),
      cA i ⟨a, A.fil_antitone (Nat.le_succ i.1) ha⟩ = 0 := fun i a ha =>
    hc i (S.ι.toLinearMap a) (S.ι.map_fil (i.1 + 1) (Submodule.mem_map_of_mem ha))
  obtain ⟨yA, hyA_fil, hyA_eq⟩ := hA cA hcA
  -- Step 2: Extend `yA` to a filtration-preserving `yTilde : E →ₗ[R] P.Carrier` with `yTilde ∘ S.ι = yA`.
  obtain ⟨yTilde, hyTilde_fil, hyTilde_A⟩ := exists_filPreserving_extension_of_strictShortExact (p := p) hperf ι S yA hyA_fil
  -- Step 3: Residual obstruction `c' i x = c i x - (P.divFrob i (yTilde x) - yTilde (E.divFrob i x))`
  -- vanishes on `S.ι (A.fil i)` and on `E.fil (i + 1)`, hence descends to `B`.
  let c' : ∀ i : Fin (p - 1), E.fil i.1 →ₛₗ[σ] P.Carrier := fun i =>
    { toFun := fun x =>
        c i x - (P.divFrob i.1 (Nat.le_of_lt i.2) ⟨yTilde x.1, hyTilde_fil i.1 (Nat.le_of_lt i.2) (Submodule.mem_map_of_mem x.2)⟩ -
          yTilde (E.divFrob i.1 x))
      map_add' := fun x₁ x₂ => by
        have hsub : (⟨yTilde (x₁ + x₂).1, hyTilde_fil i.1 (Nat.le_of_lt i.2) (Submodule.mem_map_of_mem (x₁ + x₂).2)⟩ : P.fil i.1) =
            ⟨yTilde x₁.1, hyTilde_fil i.1 (Nat.le_of_lt i.2) (Submodule.mem_map_of_mem x₁.2)⟩ +
            ⟨yTilde x₂.1, hyTilde_fil i.1 (Nat.le_of_lt i.2) (Submodule.mem_map_of_mem x₂.2)⟩ :=
          Subtype.ext (map_add yTilde x₁.1 x₂.1)
        rw [hsub, map_add, map_add, map_add, map_add]
        abel
      map_smul' := fun r x => by
        have hsub : (⟨yTilde (r • x).1, hyTilde_fil i.1 (Nat.le_of_lt i.2) (Submodule.mem_map_of_mem (r • x).2)⟩ : P.fil i.1) =
            r • ⟨yTilde x.1, hyTilde_fil i.1 (Nat.le_of_lt i.2) (Submodule.mem_map_of_mem x.2)⟩ :=
          Subtype.ext (map_smul yTilde r x.1)
        rw [hsub, map_smulₛₗ, map_smulₛₗ, map_smulₛₗ, map_smul, smul_sub, smul_sub] }
  have hc'_A : ∀ (i : Fin (p - 1)) (a : A.fil i.1),
      c' i ⟨S.ι.toLinearMap a.1, S.ι.map_fil i.1 (Submodule.mem_map_of_mem a.2)⟩ = 0 := by
    intro i a
    change cA i a - (P.divFrob i.1 (Nat.le_of_lt i.2) ⟨yTilde (S.ι.toLinearMap a.1), _⟩ -
      yTilde (E.divFrob i.1 ⟨S.ι.toLinearMap a.1, _⟩)) = 0
    have h1 : (⟨yTilde (S.ι.toLinearMap a.1),
        hyTilde_fil i.1 (Nat.le_of_lt i.2) (Submodule.mem_map_of_mem (S.ι.map_fil i.1 (Submodule.mem_map_of_mem a.2)))⟩ : P.fil i.1) =
        ⟨yA a.1, hyA_fil i.1 (Nat.le_of_lt i.2) (Submodule.mem_map_of_mem a.2)⟩ :=
      Subtype.ext (hyTilde_A a.1)
    have h2 : yTilde (E.divFrob i.1 ⟨S.ι.toLinearMap a.1, S.ι.map_fil i.1 (Submodule.mem_map_of_mem a.2)⟩) =
        yA (A.divFrob i.1 a) := by
      rw [← S.ι.comm_divFrob i.1 a, hyTilde_A]
    rw [h1, h2, hyA_eq i a _, sub_self]
  have hc'_ker : ∀ (i : Fin (p - 1)) (x : E.fil i.1), S.π.toLinearMap x.1 = 0 → c' i x = 0 := by
    intro i x hx
    have hmem : x.1 ∈ E.fil i.1 ⊓ LinearMap.range S.ι.toLinearMap := by
      refine ⟨x.2, ?_⟩
      rw [S.exact]
      exact hx
    rw [← S.strict_ι i.1] at hmem
    rcases hmem with ⟨a, ha, hax⟩
    have hx_eq : x = ⟨S.ι.toLinearMap a, S.ι.map_fil i.1 (Submodule.mem_map_of_mem ha)⟩ :=
      Subtype.ext hax.symm
    rw [hx_eq]
    exact hc'_A i ⟨a, ha⟩
  -- For each `i`, `S.π` maps `E.fil i` surjectively onto `B.fil i` by `S.strict_π i`.
  have hπ_fil_surj : ∀ (i : ℕ) (b : B.fil i), ∃ x : E.fil i, S.π.toLinearMap x.1 = b.1 := by
    intro i b
    have hb : b.1 ∈ Submodule.map S.π.toLinearMap (E.fil i) := by
      rw [S.strict_π i]; exact b.2
    rcases hb with ⟨e, he, heb⟩
    exact ⟨⟨e, he⟩, heb⟩
  let cB : ∀ i : Fin (p - 1), B.fil i.1 →ₛₗ[σ] P.Carrier := fun i =>
    { toFun := fun b => c' i (hπ_fil_surj i.1 b).choose
      map_add' := fun b₁ b₂ => by
        let x₁ := (hπ_fil_surj i.1 b₁).choose
        let x₂ := (hπ_fil_surj i.1 b₂).choose
        let x₁₂ := (hπ_fil_surj i.1 (b₁ + b₂)).choose
        have hdiff : S.π.toLinearMap (x₁₂ - (x₁ + x₂)).1 = 0 := by
          change S.π.toLinearMap (x₁₂.1 - (x₁.1 + x₂.1)) = 0
          rw [map_sub, map_add, (hπ_fil_surj i.1 (b₁ + b₂)).choose_spec,
            (hπ_fil_surj i.1 b₁).choose_spec, (hπ_fil_surj i.1 b₂).choose_spec]
          exact sub_self _
        have h0 := hc'_ker i (x₁₂ - (x₁ + x₂)) hdiff
        rw [map_sub, map_add] at h0
        exact sub_eq_zero.mp h0
      map_smul' := fun r b => by
        let x := (hπ_fil_surj i.1 b).choose
        let rx := (hπ_fil_surj i.1 (r • b)).choose
        have hdiff : S.π.toLinearMap (rx - r • x).1 = 0 := by
          change S.π.toLinearMap (rx.1 - r • x.1) = 0
          rw [map_sub, map_smul, (hπ_fil_surj i.1 (r • b)).choose_spec,
            (hπ_fil_surj i.1 b).choose_spec]
          exact sub_self _
        have h0 := hc'_ker i (rx - r • x) hdiff
        rw [map_sub, map_smulₛₗ] at h0
        exact sub_eq_zero.mp h0 }
  have hcB_apply : ∀ (i : Fin (p - 1)) (x : E.fil i.1),
      cB i ⟨S.π.toLinearMap x.1, S.π.map_fil i.1 (Submodule.mem_map_of_mem x.2)⟩ = c' i x := by
    intro i x
    let b : B.fil i.1 := ⟨S.π.toLinearMap x.1, S.π.map_fil i.1 (Submodule.mem_map_of_mem x.2)⟩
    let x' := (hπ_fil_surj i.1 b).choose
    have hdiff : S.π.toLinearMap (x' - x).1 = 0 := by
      change S.π.toLinearMap (x'.1 - x.1) = 0
      rw [map_sub, (hπ_fil_surj i.1 b).choose_spec]
      exact sub_self _
    have h0 := hc'_ker i (x' - x) hdiff
    rw [map_sub] at h0
    exact sub_eq_zero.mp h0
  have hcB : ∀ (i : Fin (p - 1)) (b : B.Carrier) (hb : b ∈ B.fil (i.1 + 1)),
      cB i ⟨b, B.fil_antitone (Nat.le_succ i.1) hb⟩ = 0 := by
    intro i b hb
    obtain ⟨x, hx⟩ := hπ_fil_surj (i.1 + 1) ⟨b, hb⟩
    have hb_eq : (⟨b, B.fil_antitone (Nat.le_succ i.1) hb⟩ : B.fil i.1) =
        ⟨S.π.toLinearMap x.1, S.π.map_fil i.1 (Submodule.mem_map_of_mem (E.fil_antitone (Nat.le_succ i.1) x.2))⟩ :=
      Subtype.ext hx.symm
    rw [hb_eq, hcB_apply i ⟨x.1, E.fil_antitone (Nat.le_succ i.1) x.2⟩]
    change c i ⟨x.1, _⟩ - (P.divFrob i.1 (Nat.le_of_lt i.2) ⟨yTilde x.1, _⟩ - yTilde (E.divFrob i.1 ⟨x.1, _⟩)) = 0
    have h1 : c i ⟨x.1, E.fil_antitone (Nat.le_succ i.1) x.2⟩ = 0 := hc i x.1 x.2
    have h2 : P.divFrob i.1 (Nat.le_of_lt i.2) ⟨yTilde x.1,
        hyTilde_fil i.1 (Nat.le_of_lt i.2) (Submodule.mem_map_of_mem (E.fil_antitone (Nat.le_succ i.1) x.2))⟩ = 0 :=
      AcrisMod.divFrob_one_eq_zero_of_mem_succ (p := p) (Nat.succ_le_of_lt i.2) (yTilde x.1)
        (hyTilde_fil (i.1 + 1) (Nat.succ_le_of_lt i.2) (Submodule.mem_map_of_mem x.2))
    have h3 : E.divFrob i.1 ⟨x.1, E.fil_antitone (Nat.le_succ i.1) x.2⟩ = 0 := by
      rw [E.divFrob_succ i.1 x, ← Nat.cast_smul_eq_nsmul R,
        WittMod.natCast_p_eq_zero_one (p := p) hperf, zero_smul]
    rw [h1, h2, h3, map_zero, sub_zero, sub_zero]
  -- Step 4: Solve `yB` on `B` and set `y = yTilde + yB ∘ S.π`.
  obtain ⟨yB, hyB_fil, hyB_eq⟩ := hB cB hcB
  let y : E.Carrier →ₗ[R] P.Carrier := yTilde + yB.comp S.π.toLinearMap
  have hy_fil : ∀ (i : ℕ), i ≤ p - 1 → Submodule.map y (E.fil i) ≤ P.fil i := by
    intro i hi
    rintro _ ⟨e, he, rfl⟩
    exact Submodule.add_mem (P.fil i)
      (hyTilde_fil i hi (Submodule.mem_map_of_mem he))
      (hyB_fil i hi ⟨S.π.toLinearMap e, S.π.map_fil i (Submodule.mem_map_of_mem he), rfl⟩)
  refine ⟨y, hy_fil, fun i x hyx => ?_⟩
  have h1 : (⟨y x.1, hyx⟩ : P.fil i.1) =
      ⟨yTilde x.1, hyTilde_fil i.1 (Nat.le_of_lt i.2) (Submodule.mem_map_of_mem x.2)⟩ +
      ⟨yB (S.π.toLinearMap x.1), hyB_fil i.1 (Nat.le_of_lt i.2)
        ⟨S.π.toLinearMap x.1, S.π.map_fil i.1 (Submodule.mem_map_of_mem x.2), rfl⟩⟩ :=
    Subtype.ext rfl
  rw [h1, map_add]
  have h2 : y (E.divFrob i.1 x) = yTilde (E.divFrob i.1 x) +
      yB (B.divFrob i.1 ⟨S.π.toLinearMap x.1, S.π.map_fil i.1 (Submodule.mem_map_of_mem x.2)⟩) := by
    change yTilde (E.divFrob i.1 x) + yB (S.π.toLinearMap (E.divFrob i.1 x)) = _
    rw [S.π.comm_divFrob i.1 x]
  rw [h2]
  have hB_sol := hyB_eq i ⟨S.π.toLinearMap x.1, S.π.map_fil i.1 (Submodule.mem_map_of_mem x.2)⟩
    (hyB_fil i.1 (Nat.le_of_lt i.2) ⟨S.π.toLinearMap x.1, S.π.map_fil i.1 (Submodule.mem_map_of_mem x.2), rfl⟩)
  rw [hcB_apply i x] at hB_sol
  have hc'_def : c' i x =
      c i x - (P.divFrob i.1 (Nat.le_of_lt i.2) ⟨yTilde x.1, hyTilde_fil i.1 (Nat.le_of_lt i.2) (Submodule.mem_map_of_mem x.2)⟩ -
        yTilde (E.divFrob i.1 x)) := rfl
  rw [hc'_def] at hB_sol
  -- Now `(a + b) - (c₁ + d) = (a - c₁) + (b - d) = (a - c₁) + (c i x - (a - c₁)) = c i x`.
  calc (P.divFrob i.1 (Nat.le_of_lt i.2) ⟨yTilde x.1, _⟩ +
        P.divFrob i.1 (Nat.le_of_lt i.2) ⟨yB (S.π.toLinearMap x.1), _⟩) -
        (yTilde (E.divFrob i.1 x) + yB (B.divFrob i.1 ⟨S.π.toLinearMap x.1, _⟩))
      = (P.divFrob i.1 (Nat.le_of_lt i.2) ⟨yTilde x.1, _⟩ - yTilde (E.divFrob i.1 x)) +
        (P.divFrob i.1 (Nat.le_of_lt i.2) ⟨yB (S.π.toLinearMap x.1), _⟩ -
          yB (B.divFrob i.1 ⟨S.π.toLinearMap x.1, _⟩)) := by abel
    _ = (P.divFrob i.1 (Nat.le_of_lt i.2) ⟨yTilde x.1, _⟩ - yTilde (E.divFrob i.1 x)) +
        (c i x - (P.divFrob i.1 (Nat.le_of_lt i.2) ⟨yTilde x.1, _⟩ - yTilde (E.divFrob i.1 x))) := by
        rw [hB_sol]
    _ = c i x := by abel

/-- **Mod-`p` Obstruction Surjectivity on `HasCyclicSimpleDevissage`**. -/
theorem modPObsSurj_of_hasCyclicSimpleDevissage {k : Type*} [Field k] [CharP k p]
    (hperf : Function.Surjective (frobenius k p)) (ι : k →+* OFlat (p := p))
    {N : FLModule (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p}
    (hdev : FLModule.HasCyclicSimpleDevissage (p := p) hperf N) :
    ModPObsSurj (p := p) hperf ι N := by
  induction hdev with
  | zero N hsub => exact ModPObsSurj.zero hperf ι N hsub
  | rankOneUnit N r hr u e =>
    exact ModPObsSurj.of_iso hperf ι e (ModPObsSurj.rankOneUnit hperf ι r hr u)
  | cyclicSimple N d hd r hr u e =>
    exact ModPObsSurj.of_iso hperf ι e (ModPObsSurj.cyclicSimple hperf ι d hd r hr u)
  | ext S _ _ ihA ihB => exact ModPObsSurj.ext hperf ι S ihA ihB

/-- Canonical ring isomorphism `ZpMod p 1 ≃+* ZMod p`. -/
private noncomputable def zpModOneEquivZMod (p : ℕ) [hp : ThePrime p] : ZpMod p 1 ≃+* ZMod p :=
  letI : Fact p.Prime := ⟨hp.out⟩
  have hker_zp : RingHom.ker (PadicInt.toZModPow (p := p) 1) = Ideal.span {(p : ℤ_[p]) ^ 1} :=
    PadicInt.ker_toZModPow 1
  have hsurj_zp : Function.Surjective (PadicInt.toZModPow (p := p) 1) := fun c =>
    ⟨(c.val : ℤ_[p]), by rw [map_natCast, ZMod.natCast_zmod_val]⟩
  ((Ideal.quotEquivOfEq hker_zp.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj_zp)).trans
    (ZMod.ringEquivCongr (pow_one p))

/-- `RingHom.ker (PadicInt.toZMod) = Ideal.span {(p : ℤ_[p]) ^ 1}`. -/
private lemma padicInt_ker_toZMod_eq_span_p (p : ℕ) [hp : ThePrime p] :
    RingHom.ker (PadicInt.toZMod (p := p)) = Ideal.span {(p : ℤ_[p]) ^ 1} := by
  have : Fact p.Prime := ⟨hp.out⟩
  rw [PadicInt.ker_toZMod (p := p), pow_one]
  ext x
  rw [IsLocalRing.mem_maximalIdeal, Ideal.mem_span_singleton]
  constructor
  · intro hnu
    by_cases hx : x = 0
    · rw [hx]; exact dvd_zero _
    · have hspec := PadicInt.unitCoeff_spec hx
      by_cases hv : x.valuation = 0
      · rw [hv, pow_zero, mul_one] at hspec
        exact absurd (hspec ▸ (PadicInt.unitCoeff hx).isUnit) hnu
      · rw [hspec]
        exact dvd_mul_of_dvd_right (dvd_pow_self _ hv) _
  · rintro ⟨q, rfl⟩ hu
    have hp_u : IsUnit (p : ℤ_[p]) := isUnit_of_dvd_unit ⟨q, rfl⟩ hu
    have h0 : PadicInt.toZMod (p : ℤ_[p]) = 0 := by rw [map_natCast, ZMod.natCast_self]
    have h1 : IsUnit (0 : ZMod p) := h0 ▸ hp_u.map (PadicInt.toZMod (p := p))
    exact not_isUnit_zero h1

/-- **Mod-`p` Obstruction Surjectivity over `ZMod p`**: for any finite-dimensional
`M_zmod : FLModule (ZMod p) (frobenius (ZMod p) p) p`, every family of additive
obstructions `c_i : M_zmod.fil i →+ AcrisMod 1` vanishing on `M_zmod.fil (i + 1)`
is solved by a filtration-preserving additive map `y : M_zmod.Carrier →+ AcrisMod 1`. -/
private lemma modPObsSurj_zmod_of_finite
    (M_zmod : FLModule (ZMod p) (frobenius (ZMod p) p) p)
    [Module.Finite (ZMod p) M_zmod.Carrier]
    (c : ∀ i : Fin (p - 1), M_zmod.fil i.1 →+ AcrisMod (p := p) 1)
    (hc : ∀ (i : Fin (p - 1)) (x : M_zmod.Carrier) (hx : x ∈ M_zmod.fil (i.1 + 1)),
      c i ⟨x, M_zmod.fil_antitone (Nat.le_succ i.1) hx⟩ = 0) :
    ∃ (y : M_zmod.Carrier →+ AcrisMod (p := p) 1),
      (∀ (i : ℕ), i ≤ p - 1 → ∀ x : M_zmod.Carrier, x ∈ M_zmod.fil i → y x ∈ AcrisMod.fil (p := p) 1 i) ∧
      (∀ (i : Fin (p - 1)) (x : M_zmod.fil i.1)
        (hyx : y x.1 ∈ AcrisMod.fil (p := p) 1 i.1),
        AcrisMod.divFrob (p := p) 1 i.1 (Nat.le_of_lt i.2) ⟨y x.1, hyx⟩ -
          y (M_zmod.divFrob i.1 x) = c i x) := by
  let : Fact p.Prime := ⟨hp.out⟩
  let zmodToAcris : ZMod p →+* AcrisMod (p := p) 1 :=
    (AcrisMod.quotRingHom (p := p) 1).comp (zpModOneEquivZMod p).symm.toRingHom
  let : Module (ZMod p) (AcrisMod (p := p) 1) := Module.compHom (AcrisMod (p := p) 1) zmodToAcris
  let kbar := AlgebraicClosure (ZMod p)
  have : CharP kbar p := charP_of_injective_algebraMap (algebraMap (ZMod p) kbar).injective p
  let hperf := frobenius_surjective_of_isAlgClosed (p := p) kbar
  let hσ : ∀ a : ZMod p, algebraMap (ZMod p) kbar (frobenius (ZMod p) p a) =
      frobenius kbar p (algebraMap (ZMod p) kbar a) :=
    fun a => by rw [frobenius_def, frobenius_def, map_pow]
  let Mbar := M_zmod.baseChange kbar (frobenius kbar p) hσ
  let eq1 : @WittMod p ⟨hp.out⟩ kbar _ 1 ≃+* kbar := WittMod.equivModOne p hperf
  let MbarW := Mbar.restrictScalars eq1.toRingHom (WittMod.equivModOne_frob p hperf) hperf
  have hdev : FLModule.HasCyclicSimpleDevissage (p := p) hperf MbarW :=
    FLModule.baseChange_algClosure_hasCyclicSimpleDevissage (p := p) (ZMod p) M_zmod
  obtain ⟨ιbar⟩ := exists_algClosure_zmod_embed_OFlat (p := p)
  let hfix : ∀ (g : Unit) (x : kbar), (1 : Unit →* Gp p) g • ιbar x = ιbar x :=
    fun _ _ => one_smul _ _
  let Pbar := AcrisModUnramTarget (p := p) ιbar 1 (1 : Unit →* Gp p) hfix
  -- Scalar compatibility between `ZMod p` on `AcrisMod 1` and `ofWittMod ιbar 1 ∘ eq1.symm ∘ algebraMap (ZMod p) kbar`.
  have hring_eq : ((AcrisMod.ofWittMod (p := p) ιbar 1).comp eq1.symm.toRingHom).comp
      (algebraMap (ZMod p) kbar) = zmodToAcris :=
    Subsingleton.elim _ _
  have hsmul_zmod : ∀ (a : ZMod p) (z : AcrisMod (p := p) 1),
      AcrisMod.ofWittMod (p := p) ιbar 1 (eq1.symm (algebraMap (ZMod p) kbar a)) * z = a • z := by
    intro a z
    exact congrArg (· * z) (RingHom.congr_fun hring_eq a)
  have hc_smul : ∀ (i : Fin (p - 1)) (r : ZMod p) (x : M_zmod.fil i.1),
      c i (r • x) = r • c i x := by
    intro i r x
    conv_lhs => rw [← ZMod.natCast_zmod_val r, Nat.cast_smul_eq_nsmul, map_nsmul]
    conv_rhs => rw [← ZMod.natCast_zmod_val r, Nat.cast_smul_eq_nsmul]
  -- Lift `c i : M_zmod.fil i →+ AcrisMod 1` to `cbar i : MbarW.fil i →ₛₗ[WittMod.frob] Pbar.Carrier`.
  let filMap (i : ℕ) : (kbar ⊗[ZMod p] M_zmod.fil i) →ₗ[kbar] (kbar ⊗[ZMod p] M_zmod.Carrier) :=
    LinearMap.baseChange kbar (M_zmod.fil i).subtype
  have hfil_inj : ∀ i : ℕ, Function.Injective (filMap i) := fun i =>
    Module.Flat.lTensor_preserves_injective_linearMap (M_zmod.fil i).subtype Subtype.val_injective
  let filEquiv (i : ℕ) : (kbar ⊗[ZMod p] M_zmod.fil i) ≃ₗ[kbar] Mbar.fil i :=
    LinearEquiv.ofInjective (filMap i) (hfil_inj i)
  -- Bilinear map `(a, x) ↦ ofWittMod ιbar 1 (eq1.symm (frobenius kbar p a)) * c i x`.
  let bilin (i : Fin (p - 1)) : kbar →ₗ[ZMod p] (M_zmod.fil i.1 →ₗ[ZMod p] AcrisMod (p := p) 1) :=
    { toFun := fun a =>
        { toFun := fun x => AcrisMod.ofWittMod (p := p) ιbar 1 (eq1.symm (frobenius kbar p a)) * c i x
          map_add' := fun x₁ x₂ => by rw [map_add, mul_add]
          map_smul' := fun r x => by
            rw [hc_smul i r x, RingHom.id_apply, ← hsmul_zmod r (c i x), ← hsmul_zmod r (_ * _)]
            ring }
      map_add' := fun a₁ a₂ => by
        ext x
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, add_mul]
      map_smul' := fun r a => by
        ext x
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
        have hsm : r • a = algebraMap (ZMod p) kbar r * a := Algebra.smul_def r a
        rw [hsm, map_mul, ← hσ r, frobenius_def, ZMod.pow_card, map_mul, map_mul, mul_assoc, hsmul_zmod] }
  let cTensor (i : Fin (p - 1)) : (kbar ⊗[ZMod p] M_zmod.fil i.1) →ₗ[ZMod p] AcrisMod (p := p) 1 :=
    TensorProduct.lift (bilin i)
  have hcTensor_smul : ∀ (i : Fin (p - 1)) (s : @WittMod p ⟨hp.out⟩ kbar _ 1)
      (w : kbar ⊗[ZMod p] M_zmod.fil i.1),
      cTensor i (eq1 s • w) =
        AcrisMod.ofWittMod (p := p) ιbar 1 (@WittMod.frob p ⟨hp.out⟩ kbar _ _ 1 s) * cTensor i w := by
    intro i s w
    induction w using TensorProduct.inductionOn with
    | tmul a x =>
      change AcrisMod.ofWittMod (p := p) ιbar 1 (eq1.symm (frobenius kbar p (eq1 s * a))) * c i x =
        AcrisMod.ofWittMod (p := p) ιbar 1 (@WittMod.frob p ⟨hp.out⟩ kbar _ _ 1 s) *
          (AcrisMod.ofWittMod (p := p) ιbar 1 (eq1.symm (frobenius kbar p a)) * c i x)
      rw [map_mul, map_mul, map_mul, mul_assoc]
      congr 2
      apply eq1.injective
      rw [RingEquiv.apply_symm_apply, WittMod.equivModOne_frob]
    | add w₁ w₂ hw₁ hw₂ =>
      rw [smul_add, map_add, map_add, mul_add, hw₁, hw₂]
  let cbar : ∀ i : Fin (p - 1),
      MbarW.fil i.1 →ₛₗ[@WittMod.frob p ⟨hp.out⟩ kbar _ _ 1] Pbar.Carrier := fun i =>
    { toFun := fun z => cTensor i ((filEquiv i.1).symm z)
      map_add' := fun z₁ z₂ => by
        let z₁' : Mbar.fil i.1 := z₁
        let z₂' : Mbar.fil i.1 := z₂
        change cTensor i ((filEquiv i.1).symm (z₁' + z₂')) = _
        rw [map_add, map_add]
        rfl
      map_smul' := fun s z => by
        let z' : Mbar.fil i.1 := z
        change cTensor i ((filEquiv i.1).symm (eq1 s • z')) =
          AcrisMod.ofWittMod (p := p) ιbar 1 (@WittMod.frob p ⟨hp.out⟩ kbar _ _ 1 s) *
            cTensor i ((filEquiv i.1).symm z')
        rw [map_smul]
        exact hcTensor_smul i s ((filEquiv i.1).symm z') }
  have hcbar : ∀ (i : Fin (p - 1)) (z : MbarW.Carrier) (hz : z ∈ MbarW.fil (i.1 + 1)),
      cbar i ⟨z, MbarW.fil_antitone (Nat.le_succ i.1) hz⟩ = 0 := by
    intro i z hz
    obtain ⟨w, hw⟩ := (filEquiv (i.1 + 1)).surjective ⟨z, hz⟩
    let incl : M_zmod.fil (i.1 + 1) →ₗ[ZMod p] M_zmod.fil i.1 :=
      Submodule.inclusion (M_zmod.fil_antitone (Nat.le_succ i.1))
    have hcomm : ∀ u : kbar ⊗[ZMod p] M_zmod.fil (i.1 + 1),
        filMap (i.1 + 1) u = filMap i.1 (LinearMap.baseChange kbar incl u) := fun u => by
      induction u using TensorProduct.inductionOn with
      | tmul a x => rfl
      | add u₁ u₂ hu₁ hu₂ => rw [map_add, map_add, map_add, hu₁, hu₂]
    have hsymm : (filEquiv i.1).symm ⟨z, MbarW.fil_antitone (Nat.le_succ i.1) hz⟩ =
        LinearMap.baseChange kbar incl w := by
      apply (filEquiv i.1).injective
      rw [(filEquiv i.1).apply_symm_apply]
      apply Subtype.ext
      have hz_eq : (z : kbar ⊗[ZMod p] M_zmod.Carrier) = filMap (i.1 + 1) w := (congrArg Subtype.val hw).symm
      exact hz_eq.trans (hcomm w)
    change cTensor i ((filEquiv i.1).symm ⟨z, MbarW.fil_antitone (Nat.le_succ i.1) hz⟩) = 0
    rw [hsymm]
    clear hw hsymm
    induction w using TensorProduct.inductionOn with
    | tmul a x =>
      change AcrisMod.ofWittMod (p := p) ιbar 1 (eq1.symm (frobenius kbar p a)) *
        c i ⟨x.1, M_zmod.fil_antitone (Nat.le_succ i.1) x.2⟩ = 0
      rw [hc i x.1 x.2, mul_zero]
    | add u₁ u₂ hu₁ hu₂ => rw [map_add, map_add, hu₁, hu₂, add_zero]
  -- Apply `modPObsSurj_of_hasCyclicSimpleDevissage` on `MbarW`.
  obtain ⟨ybar, hybar_fil, hybar_eq⟩ :=
    modPObsSurj_of_hasCyclicSimpleDevissage (p := p) hperf ιbar hdev cbar hcbar
  -- Restrict `ybar` to `M_zmod` via `x ↦ ybar (1 ⊗ₜ x)`.
  let y : M_zmod.Carrier →+ AcrisMod (p := p) 1 :=
    { toFun := fun x => ybar ((1 : kbar) ⊗ₜ[ZMod p] x)
      map_zero' := by
        have h0 : ((1 : kbar) ⊗ₜ[ZMod p] (0 : M_zmod.Carrier) : MbarW.Carrier) = 0 := TensorProduct.tmul_zero _ _
        exact (congrArg ybar h0).trans (map_zero ybar)
      map_add' := fun x₁ x₂ => by
        have hadd : ((1 : kbar) ⊗ₜ[ZMod p] (x₁ + x₂) : MbarW.Carrier) =
            ((1 : kbar) ⊗ₜ[ZMod p] x₁ : MbarW.Carrier) + ((1 : kbar) ⊗ₜ[ZMod p] x₂ : MbarW.Carrier) :=
          TensorProduct.tmul_add _ _ _
        exact (congrArg ybar hadd).trans (map_add ybar _ _) }
  refine ⟨y, ?_, ?_⟩
  · intro i hi x hx
    have hmem : ((1 : kbar) ⊗ₜ[ZMod p] x) ∈ MbarW.fil i := ⟨(1 : kbar) ⊗ₜ[ZMod p] ⟨x, hx⟩, rfl⟩
    exact hybar_fil i hi ⟨_, hmem, rfl⟩
  · intro i x hyx
    have hmem : ((1 : kbar) ⊗ₜ[ZMod p] x.1) ∈ MbarW.fil i.1 := ⟨(1 : kbar) ⊗ₜ[ZMod p] x, rfl⟩
    have heq := hybar_eq i ⟨(1 : kbar) ⊗ₜ[ZMod p] x.1, hmem⟩ hyx
    have hsymm : (filEquiv i.1).symm ⟨(1 : kbar) ⊗ₜ[ZMod p] x.1, hmem⟩ = (1 : kbar) ⊗ₜ[ZMod p] x := by
      apply (filEquiv i.1).injective
      rw [(filEquiv i.1).apply_symm_apply]
      rfl
    have hc_eq : cbar i ⟨(1 : kbar) ⊗ₜ[ZMod p] x.1, hmem⟩ = c i x := by
      change cTensor i ((filEquiv i.1).symm ⟨(1 : kbar) ⊗ₜ[ZMod p] x.1, hmem⟩) = c i x
      rw [hsymm]
      change AcrisMod.ofWittMod (p := p) ιbar 1 (eq1.symm (frobenius kbar p 1)) * c i x = c i x
      rw [map_one, map_one, map_one, one_mul]
    have hdiv_eq : MbarW.divFrob i.1 ⟨(1 : kbar) ⊗ₜ[ZMod p] x.1, hmem⟩ =
        (1 : kbar) ⊗ₜ[ZMod p] (M_zmod.divFrob i.1 x) := by
      have hsub : (⟨(1 : kbar) ⊗ₜ[ZMod p] x.1, hmem⟩ : Mbar.fil i.1) =
          filEquiv i.1 ((1 : kbar) ⊗ₜ[ZMod p] x) := Subtype.ext rfl
      change Mbar.divFrob i.1 ⟨(1 : kbar) ⊗ₜ[ZMod p] x.1, hmem⟩ = _
      rw [hsub]
      dsimp only [Mbar, FLModule.baseChange, LinearMap.comp_apply]
      have hsym := (filEquiv i.1).symm_apply_apply ((1 : kbar) ⊗ₜ[ZMod p] x)
      exact (congrArg _ hsym).trans (by change (frobenius kbar p 1) ⊗ₜ[ZMod p] M_zmod.divFrob i.1 x = _; rw [map_one])
    rw [hc_eq, hdiv_eq] at heq
    exact heq

/-- Filtration-preserving lift of `fn : TcrisHom M (AcrisMod n)` to a `ℤ_[p]`-linear map
`fTilde : M.Carrier →ₗ[ℤ_[p]] AcrisMod (n + 1)` using an adapted `ℤ_[p]`-basis. -/
private lemma exists_filPreserving_lift_zp
    {Γ : Type*} [Group Γ] [OverGp Γ p]
    (M : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p)
    [Module.Finite ℤ_[p] M.Carrier] [Module.Free ℤ_[p] M.Carrier]
    (hsat_p : ∀ (i : ℕ) (x : M.Carrier), (p : ℤ_[p]) • x ∈ M.fil i → x ∈ M.fil i)
    (n : ℕ)
    (fn : TcrisHom M ((AcrisModPeriodTarget (p := p) n).compGroupHom (toGp (Γ := Γ)))) :
    ∃ fTilde : M.Carrier →ₗ[ℤ_[p]] AcrisMod (p := p) (n + 1),
      (∀ x : M.Carrier, AcrisMod.proj (p := p) (Nat.le_succ n) (fTilde x) = fn.toLinearMap x) ∧
      (∀ (i : ℕ) (x : M.Carrier), x ∈ M.fil i → fTilde x ∈ AcrisMod.fil (p := p) (n + 1) i) := by
  set d := Module.finrank ℤ_[p] M.Carrier
  obtain ⟨b, w, hw, hbw_char⟩ := FLModule.exists_adaptedBasis_zp (p := p) M hsat_p
  have hbw_mem : ∀ j : Fin d, b j ∈ M.fil (w j) := fun j =>
    (hbw_char (w j) (b j)).mpr fun l hl => by
      rw [b.repr_self, Finsupp.single_eq_of_ne (fun h => by subst h; exact lt_irrefl _ hl)]
  have hlift : ∀ j : Fin d, ∃ x : AcrisMod (p := p) (n + 1),
      x ∈ AcrisMod.fil (p := p) (n + 1) (w j) ∧
      AcrisMod.proj (p := p) (Nat.le_succ n) x = fn.toLinearMap (b j) := by
    intro j
    have hmem : fn.toLinearMap (b j) ∈ AcrisMod.fil (p := p) n (w j) :=
      fn.map_fil (w j) (Nat.le_of_lt (hw j)) (Submodule.mem_map_of_mem (hbw_mem j))
    obtain ⟨a, ha, ha_eq⟩ := (AcrisMod.mem_fil_iff (p := p) n (w j) _).mp hmem
    exact ⟨AcrisMod.mk (p := p) (n + 1) a,
      (AcrisMod.mem_fil_iff (p := p) (n + 1) (w j) _).mpr ⟨a, ha, rfl⟩,
      (AcrisMod.proj_mk (p := p) (Nat.le_succ n) a).trans ha_eq⟩
  let xLift : Fin d → AcrisMod (p := p) (n + 1) := fun j => (hlift j).choose
  have hxLift_fil : ∀ j : Fin d, xLift j ∈ AcrisMod.fil (p := p) (n + 1) (w j) :=
    fun j => (hlift j).choose_spec.1
  have hxLift_proj : ∀ j : Fin d, AcrisMod.proj (p := p) (Nat.le_succ n) (xLift j) = fn.toLinearMap (b j) :=
    fun j => (hlift j).choose_spec.2
  refine ⟨b.constr ℤ_[p] xLift, ?_, ?_⟩
  · intro x
    rw [← b.sum_repr x, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, map_smul, map_smul, Module.Basis.constr_basis, hxLift_proj j]
    rfl
  · intro i x hx
    rw [← b.sum_repr x, map_sum]
    refine Submodule.sum_mem ((AcrisMod.fil (p := p) (n + 1) i).restrictScalars ℤ_[p]) fun j _ => ?_
    rw [map_smul, Module.Basis.constr_basis]
    by_cases hiw : i ≤ w j
    · exact Submodule.smul_mem ((AcrisMod.fil (p := p) (n + 1) i).restrictScalars ℤ_[p]) _
        (AcrisMod.fil_antitone (p := p) (n + 1) hiw (hxLift_fil j))
    · have h0 : b.repr x j = 0 := (hbw_char i x).mp hx j (lt_of_not_ge hiw)
      rw [h0, zero_smul]
      exact Submodule.zero_mem _

/-- Helper: `(M.modPow hsat_p n).divFrob r` applied to a quotient element lifted from `m ∈ M.fil r`
equals `mkQ (M.divFrob r ⟨m, hm⟩)`. -/
private lemma modPow_divFrob_mk_o3 (M : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p)
    (hsat_p : ∀ (i : ℕ) (x : M.Carrier), (p : ℤ_[p]) • x ∈ M.fil i → x ∈ M.fil i)
    (n r : ℕ) (m : M.Carrier) (hm : m ∈ M.fil r)
    (q : (M.modPow hsat_p n).fil r)
    (hq : Submodule.mkQ (Ideal.span {(p : ℤ_[p]) ^ n} • (⊤ : Submodule ℤ_[p] M.Carrier)) m = q.1) :
    (M.modPow hsat_p n).divFrob r q =
      Submodule.mkQ (Ideal.span {(p : ℤ_[p]) ^ n} • (⊤ : Submodule ℤ_[p] M.Carrier))
        (M.divFrob r ⟨m, hm⟩) := by
  let I : Ideal ℤ_[p] := Ideal.span {(p : ℤ_[p]) ^ n}
  have hchoose : ∃ x : M.Carrier, x ∈ M.fil r ∧
      Submodule.mkQ (I • (⊤ : Submodule ℤ_[p] M.Carrier)) x = q.1 := q.2
  have hdiff : hchoose.choose - m ∈ I • (⊤ : Submodule ℤ_[p] M.Carrier) :=
    (Submodule.Quotient.eq _).mp (hchoose.choose_spec.2.trans hq.symm)
  have hinf : hchoose.choose - m ∈ I • M.fil r := by
    rw [← M.fil_inf_p_pow_eq hsat_p r n]
    exact ⟨Submodule.sub_mem _ hchoose.choose_spec.1 hm, hdiff⟩
  have hex : ∃ y ∈ M.fil r, ((p : ℤ_[p]) ^ n) • y = hchoose.choose - m := by
    refine Submodule.smul_induction_on hinf ?_ ?_
    · intro a ha y hy
      rcases Ideal.mem_span_singleton.mp ha with ⟨c, rfl⟩
      exact ⟨c • y, Submodule.smul_mem _ c hy, by rw [mul_comm, mul_smul, smul_comm]⟩
    · rintro _ _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, rfl⟩
      exact ⟨y₁ + y₂, Submodule.add_mem _ hy₁ hy₂, smul_add _ y₁ y₂⟩
  rcases hex with ⟨y, hy, hy_eq⟩
  have hsub : (⟨hchoose.choose, hchoose.choose_spec.1⟩ : M.fil r) - ⟨m, hm⟩ =
      ((p : ℤ_[p]) ^ n) • (⟨y, hy⟩ : M.fil r) := Subtype.ext hy_eq.symm
  have hfd : M.divFrob r ⟨hchoose.choose, hchoose.choose_spec.1⟩ - M.divFrob r ⟨m, hm⟩ =
      ((p : ℤ_[p]) ^ n) • M.divFrob r ⟨y, hy⟩ := by
    rw [← map_sub, hsub, map_smul]
  change Submodule.Quotient.mk (M.divFrob r ⟨hchoose.choose, hchoose.choose_spec.1⟩) =
    Submodule.Quotient.mk (M.divFrob r ⟨m, hm⟩)
  rw [Submodule.Quotient.eq, hfd]
  exact Submodule.smul_mem_smul (Ideal.subset_span rfl) trivial

/-- **Mod-`p` Obstruction Solution on a Finite Free `ℤ_[p]`-FL Module**:
given `M : FLModule ℤ_[p] id p` finite free and `p`-saturated, and `ℤ_[p]`-linear obstructions
`obs i : M.fil i →ₗ[ℤ_[p]] AcrisMod 1` vanishing on `M.fil (i + 1)`, there exists a
filtration-preserving `ℤ_[p]`-linear map `y : M.Carrier →ₗ[ℤ_[p]] AcrisMod 1` solving
`AcrisMod.divFrob 1 i (y x) - y (M.divFrob i x) = obs i x`. -/
private lemma exists_modPObs_solution_zp
    (M : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p)
    [Module.Finite ℤ_[p] M.Carrier] [Module.Free ℤ_[p] M.Carrier]
    (hsat_p : ∀ (i : ℕ) (x : M.Carrier), (p : ℤ_[p]) • x ∈ M.fil i → x ∈ M.fil i)
    (obs : ∀ i : Fin (p - 1), M.fil i.1 →ₗ[ℤ_[p]] AcrisMod (p := p) 1)
    (hobs_succ : ∀ (i : Fin (p - 1)) (x : M.Carrier) (hx : x ∈ M.fil (i.1 + 1)),
      obs i ⟨x, M.fil_antitone (Nat.le_succ i.1) hx⟩ = 0) :
    ∃ y : M.Carrier →ₗ[ℤ_[p]] AcrisMod (p := p) 1,
      (∀ (i : ℕ), i ≤ p - 1 → ∀ x : M.Carrier, x ∈ M.fil i → y x ∈ AcrisMod.fil (p := p) 1 i) ∧
      (∀ (i : Fin (p - 1)) (x : M.fil i.1) (hyx : y x.1 ∈ AcrisMod.fil (p := p) 1 i.1),
        AcrisMod.divFrob (p := p) 1 i.1 (Nat.le_of_lt i.2) ⟨y x.1, hyx⟩ - y (M.divFrob i.1 x) = obs i x) := by
  let : Fact p.Prime := ⟨hp.out⟩
  let M₁ := FLModule.modPow (p := p) M hsat_p 1
  let eZ : ZpMod p 1 ≃+* ZMod p := zpModOneEquivZMod p
  have hσ_eZ : ∀ c : ZMod p, eZ.symm (frobenius (ZMod p) p c) = RingHom.id (ZpMod p 1) (eZ.symm c) := by
    intro c
    simp only [RingHom.id_apply, frobenius_def, ZMod.pow_card]
  let M_zmod : FLModule (ZMod p) (frobenius (ZMod p) p) p :=
    M₁.restrictScalars eZ.symm.toRingHom hσ_eZ Function.surjective_id
  let qM : M.Carrier →ₗ[ℤ_[p]] (M.Carrier ⧸ (Ideal.span {(p : ℤ_[p]) ^ 1} • (⊤ : Submodule ℤ_[p] M.Carrier))) :=
    Submodule.mkQ (Ideal.span {(p : ℤ_[p]) ^ 1} • (⊤ : Submodule ℤ_[p] M.Carrier))
  have hfin_zmod : Module.Finite (ZMod p) M_zmod.Carrier := by
    set d := Module.finrank ℤ_[p] M.Carrier
    let bM : Module.Basis (Fin d) ℤ_[p] M.Carrier := Module.finBasis ℤ_[p] M.Carrier
    have htoZMod_ker : RingHom.ker (PadicInt.toZMod (p := p)) = Ideal.span {(p : ℤ_[p]) ^ 1} :=
      padicInt_ker_toZMod_eq_span_p p
    refine Module.Finite.of_surjective
      ({ toFun := fun (v : Fin d → ZMod p) => qM (∑ j : Fin d, ((v j).val : ℤ_[p]) • bM j)
         map_add' := fun v w => by
           change qM (∑ j : Fin d, ((v j + w j).val : ℤ_[p]) • bM j) =
             qM (∑ j : Fin d, ((v j).val : ℤ_[p]) • bM j) + qM (∑ j : Fin d, ((w j).val : ℤ_[p]) • bM j)
           rw [← map_add, ← Finset.sum_add_distrib, map_sum, map_sum]
           refine Finset.sum_congr rfl fun j _ => ?_
           rw [← add_smul, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, ← sub_smul]
           have hdiff : ((v j + w j).val : ℤ_[p]) - ((v j).val + (w j).val : ℤ_[p]) ∈
               Ideal.span {(p : ℤ_[p]) ^ 1} := by
             rw [← htoZMod_ker, RingHom.mem_ker, map_sub, map_add, map_natCast, map_natCast, map_natCast,
               ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_self]
           exact Submodule.smul_mem_smul hdiff trivial
         map_smul' := fun c v => by
           change qM (∑ j : Fin d, ((c * v j).val : ℤ_[p]) • bM j) =
             (eZ.symm c) • (qM (∑ j : Fin d, ((v j).val : ℤ_[p]) • bM j) : M₁.Carrier)
           have hc_eq : eZ.symm c = Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ 1}) (c.val : ℤ_[p]) := by
             apply eZ.injective
             rw [RingEquiv.apply_symm_apply]
             symm
             change (ZMod.ringEquivCongr (pow_one p)) (PadicInt.toZModPow 1 (c.val : ℤ_[p])) = c
             rw [map_natCast, map_natCast, ZMod.natCast_zmod_val]
           rw [hc_eq]
           change qM (∑ j : Fin d, ((c * v j).val : ℤ_[p]) • bM j) =
             qM ((c.val : ℤ_[p]) • ∑ j : Fin d, ((v j).val : ℤ_[p]) • bM j)
           rw [Finset.smul_sum, map_sum, map_sum]
           refine Finset.sum_congr rfl fun j _ => ?_
           rw [smul_smul, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, ← sub_smul]
           have hdiff : ((c * v j).val : ℤ_[p]) - (c.val : ℤ_[p]) * ((v j).val : ℤ_[p]) ∈
               Ideal.span {(p : ℤ_[p]) ^ 1} := by
             rw [← htoZMod_ker, RingHom.mem_ker, map_sub, map_mul, map_natCast, map_natCast, map_natCast,
               ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_self]
           exact Submodule.smul_mem_smul hdiff trivial } : (Fin d → ZMod p) →ₗ[ZMod p] M_zmod.Carrier) ?_
    intro q
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
    refine ⟨fun j => PadicInt.toZMod (bM.repr x j), ?_⟩
    change qM (∑ j : Fin d, (((PadicInt.toZMod (bM.repr x j)).val : ℤ_[p])) • bM j) = qM x
    conv_rhs => rw [← bM.sum_repr x]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, ← sub_smul]
    have hdiff : ((PadicInt.toZMod (bM.repr x j)).val : ℤ_[p]) - bM.repr x j ∈
        Ideal.span {(p : ℤ_[p]) ^ 1} := by
      rw [← htoZMod_ker, RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
    exact Submodule.smul_mem_smul hdiff trivial
  have hobs_ker_p : ∀ (i : Fin (p - 1)) (x : M.fil i.1), qM x.1 = 0 → obs i x = 0 := by
    intro i x hx
    have hmem : x.1 ∈ Ideal.span {(p : ℤ_[p]) ^ 1} • (⊤ : Submodule ℤ_[p] M.Carrier) :=
      (Submodule.Quotient.mk_eq_zero _).mp hx
    have hex : ∃ z : M.Carrier, (p : ℤ_[p]) • z = x.1 := by
      refine Submodule.smul_induction_on hmem ?_ ?_
      · intro a ha m _
        rw [pow_one] at ha
        rcases Ideal.mem_span_singleton.mp ha with ⟨q, rfl⟩
        exact ⟨q • m, by rw [smul_smul]⟩
      · rintro _ _ ⟨z₁, rfl⟩ ⟨z₂, rfl⟩
        exact ⟨z₁ + z₂, smul_add _ z₁ z₂⟩
    rcases hex with ⟨z, hz⟩
    have hz_fil : z ∈ M.fil i.1 := hsat_p i.1 z (hz.symm ▸ x.2)
    have hx_eq : x = (p : ℤ_[p]) • (⟨z, hz_fil⟩ : M.fil i.1) := Subtype.ext hz.symm
    rw [hx_eq, map_smul]
    exact AcrisMod.p_smul_one_eq_zero _
  have hqM_fil_surj : ∀ (i : ℕ) (q : M_zmod.fil i), ∃ x : M.fil i, qM x.1 = q.1 := fun i q => by
    rcases q.2 with ⟨x, hx, hxq⟩
    exact ⟨⟨x, hx⟩, hxq⟩
  let cZ : ∀ i : Fin (p - 1), M_zmod.fil i.1 →+ AcrisMod (p := p) 1 := fun i =>
    { toFun := fun q => obs i (hqM_fil_surj i.1 q).choose
      map_zero' := by
        let x0 := (hqM_fil_surj i.1 0).choose
        have h0 : qM x0.1 = 0 := (hqM_fil_surj i.1 0).choose_spec
        exact hobs_ker_p i x0 h0
      map_add' := fun q₁ q₂ => by
        let x₁ := (hqM_fil_surj i.1 q₁).choose
        let x₂ := (hqM_fil_surj i.1 q₂).choose
        let x₁₂ := (hqM_fil_surj i.1 (q₁ + q₂)).choose
        have h0 : qM (x₁₂ - (x₁ + x₂)).1 = 0 := by
          change qM (x₁₂.1 - (x₁.1 + x₂.1)) = 0
          rw [map_sub, map_add, (hqM_fil_surj i.1 (q₁ + q₂)).choose_spec,
            (hqM_fil_surj i.1 q₁).choose_spec, (hqM_fil_surj i.1 q₂).choose_spec]
          exact sub_self _
        have h := hobs_ker_p i (x₁₂ - (x₁ + x₂)) h0
        rw [map_sub, map_add] at h
        exact sub_eq_zero.mp h }
  have hcZ_apply : ∀ (i : Fin (p - 1)) (x : M.fil i.1),
      cZ i ⟨qM x.1, ⟨x.1, x.2, rfl⟩⟩ = obs i x := by
    intro i x
    let q : M_zmod.fil i.1 := ⟨qM x.1, ⟨x.1, x.2, rfl⟩⟩
    let x' := (hqM_fil_surj i.1 q).choose
    have h0 : qM (x' - x).1 = 0 := by
      change qM (x'.1 - x.1) = 0
      rw [map_sub, (hqM_fil_surj i.1 q).choose_spec]
      exact sub_self _
    have h := hobs_ker_p i (x' - x) h0
    rw [map_sub] at h
    exact sub_eq_zero.mp h
  have hcZ_succ : ∀ (i : Fin (p - 1)) (q : M_zmod.Carrier) (hq : q ∈ M_zmod.fil (i.1 + 1)),
      cZ i ⟨q, M_zmod.fil_antitone (Nat.le_succ i.1) hq⟩ = 0 := by
    intro i q hq
    obtain ⟨x, hx⟩ := hqM_fil_surj (i.1 + 1) ⟨q, hq⟩
    have hq_eq : (⟨q, M_zmod.fil_antitone (Nat.le_succ i.1) hq⟩ : M_zmod.fil i.1) =
        ⟨qM x.1, ⟨x.1, M.fil_antitone (Nat.le_succ i.1) x.2, rfl⟩⟩ :=
      Subtype.ext hx.symm
    rw [hq_eq, hcZ_apply i ⟨x.1, M.fil_antitone (Nat.le_succ i.1) x.2⟩]
    exact hobs_succ i x.1 x.2
  obtain ⟨yZ, hyZ_fil, hyZ_eq⟩ := modPObsSurj_zmod_of_finite (p := p) M_zmod cZ hcZ_succ
  let y : M.Carrier →ₗ[ℤ_[p]] AcrisMod (p := p) 1 :=
    { toFun := fun x => yZ (qM x)
      map_add' := fun x₁ x₂ => (congrArg yZ (map_add qM x₁ x₂)).trans (map_add yZ _ _)
      map_smul' := fun r x => by
        rw [RingHom.id_apply]
        have hker : RingHom.ker (PadicInt.toZMod (p := p)) = Ideal.span {(p : ℤ_[p]) ^ 1} :=
          padicInt_ker_toZMod_eq_span_p p
        have hdiff : r - ((PadicInt.toZMod r).val : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p]) ^ 1} := by
          rw [← hker, RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
        have hq : qM (r • x) = (PadicInt.toZMod r).val • (qM x) := by
          rw [← Nat.cast_smul_eq_nsmul ℤ_[p], ← map_smul]
          change Submodule.Quotient.mk (r • x) = Submodule.Quotient.mk (((PadicInt.toZMod r).val : ℤ_[p]) • x)
          rw [Submodule.Quotient.eq, ← sub_smul]
          exact Submodule.smul_mem_smul hdiff trivial
        have hstep : yZ (qM (r • x)) = (PadicInt.toZMod r).val • yZ (qM x) :=
          (congrArg yZ hq).trans (map_nsmul yZ (PadicInt.toZMod r).val (qM x))
        rw [hstep]
        rw [pow_one, Ideal.mem_span_singleton] at hdiff
        rcases hdiff with ⟨t, ht⟩
        have hr : r = ((PadicInt.toZMod r).val : ℤ_[p]) + (p : ℤ_[p]) * t := by linear_combination ht
        conv_rhs => rw [hr, add_smul, mul_smul, AcrisMod.p_smul_one_eq_zero, add_zero, Nat.cast_smul_eq_nsmul] }
  refine ⟨y, fun i hi x hx => hyZ_fil i hi (qM x) ⟨x, hx, rfl⟩, fun i x hyx => ?_⟩
  have hdiv_M₁ : M_zmod.divFrob i.1 ⟨qM x.1, ⟨x.1, x.2, rfl⟩⟩ = qM (M.divFrob i.1 x) :=
    modPow_divFrob_mk_o3 (p := p) M hsat_p 1 i.1 x.1 x.2 ⟨qM x.1, ⟨x.1, x.2, rfl⟩⟩ rfl
  have hsol := hyZ_eq i ⟨qM x.1, ⟨x.1, x.2, rfl⟩⟩ hyx
  rw [hdiv_M₁, hcZ_apply i x] at hsol
  exact hsol

/-- Extract the mod-`p` obstruction `obs` from a filtration-preserving lift `fTilde`. -/
private lemma exists_obs_of_filPreserving_lift
    {Γ : Type*} [Group Γ] [OverGp Γ p]
    (M : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p)
    (n : ℕ)
    (fn : TcrisHom M ((AcrisModPeriodTarget (p := p) n).compGroupHom (toGp (Γ := Γ))))
    (fTilde : M.Carrier →ₗ[ℤ_[p]] AcrisMod (p := p) (n + 1))
    (hfTilde_proj : ∀ x : M.Carrier, AcrisMod.proj (p := p) (Nat.le_succ n) (fTilde x) = fn.toLinearMap x)
    (hfTilde_fil : ∀ (i : ℕ) (x : M.Carrier), x ∈ M.fil i → fTilde x ∈ AcrisMod.fil (p := p) (n + 1) i) :
    ∃ obs : ∀ i : Fin (p - 1), M.fil i.1 →ₗ[ℤ_[p]] AcrisMod (p := p) 1,
      (∀ (i : Fin (p - 1)) (x : M.fil i.1),
        AcrisMod.mulPow (p := p) n (obs i x) =
          AcrisMod.divFrob (p := p) (n + 1) i.1 (Nat.le_of_lt i.2) ⟨fTilde x.1, hfTilde_fil i.1 x.1 x.2⟩ -
            fTilde (M.divFrob i.1 x)) ∧
      (∀ (i : Fin (p - 1)) (x : M.Carrier) (hx : x ∈ M.fil (i.1 + 1)),
        obs i ⟨x, M.fil_antitone (Nat.le_succ i.1) hx⟩ = 0) := by
  have hproj_zero : ∀ (r : ℕ) (hr : r ≤ p - 1) (x : M.fil r),
      AcrisMod.proj (p := p) (Nat.le_succ n)
        (AcrisMod.divFrob (p := p) (n + 1) r hr ⟨fTilde x.1, hfTilde_fil r x.1 x.2⟩ -
          fTilde (M.divFrob r x)) = 0 := by
    intro r hr x
    rw [map_sub, AcrisMod.proj_divFrob (p := p) (Nat.le_succ n) r hr,
      hfTilde_proj (M.divFrob r x)]
    have hsub : (⟨AcrisMod.proj (p := p) (Nat.le_succ n) (fTilde x.1),
        AcrisMod.proj_mem_fil (p := p) (Nat.le_succ n) r (hfTilde_fil r x.1 x.2)⟩ :
        (AcrisMod.fil (p := p) n r).restrictScalars ℤ_[p]) =
        ⟨fn.toLinearMap x.1, fn.map_fil r hr (Submodule.mem_map_of_mem x.2)⟩ :=
      Subtype.ext (hfTilde_proj x.1)
    have hdiv := congrArg (AcrisMod.divFrob (p := p) n r hr) hsub
    have hcomm : fn.toLinearMap (M.divFrob r x) =
        AcrisMod.divFrob (p := p) n r hr
          ⟨fn.toLinearMap x.1, fn.map_fil r hr (Submodule.mem_map_of_mem x.2)⟩ :=
      fn.comm_divFrob r hr x
    rw [hdiv, ← hcomm]
    exact sub_self (fn.toLinearMap (M.divFrob r x) : AcrisMod (p := p) n)
  let obsRaw (i : Fin (p - 1)) : M.fil i.1 →ₗ[ℤ_[p]] AcrisMod (p := p) (n + 1) :=
    { toFun := fun x =>
        AcrisMod.divFrob (p := p) (n + 1) i.1 (Nat.le_of_lt i.2) ⟨fTilde x.1, hfTilde_fil i.1 x.1 x.2⟩ -
          fTilde (M.divFrob i.1 x)
      map_add' := fun x₁ x₂ => by
        have hsub : (⟨fTilde (x₁ + x₂).1, hfTilde_fil i.1 (x₁ + x₂).1 (x₁ + x₂).2⟩ :
            (AcrisMod.fil (p := p) (n + 1) i.1).restrictScalars ℤ_[p]) =
            ⟨fTilde x₁.1, hfTilde_fil i.1 x₁.1 x₁.2⟩ + ⟨fTilde x₂.1, hfTilde_fil i.1 x₂.1 x₂.2⟩ :=
          Subtype.ext (map_add fTilde x₁.1 x₂.1)
        have hdiv : AcrisMod.divFrob (p := p) (n + 1) i.1 (Nat.le_of_lt i.2)
            ⟨fTilde (x₁ + x₂).1, hfTilde_fil i.1 (x₁ + x₂).1 (x₁ + x₂).2⟩ =
            AcrisMod.divFrob (p := p) (n + 1) i.1 (Nat.le_of_lt i.2) ⟨fTilde x₁.1, hfTilde_fil i.1 x₁.1 x₁.2⟩ +
            AcrisMod.divFrob (p := p) (n + 1) i.1 (Nat.le_of_lt i.2) ⟨fTilde x₂.1, hfTilde_fil i.1 x₂.1 x₂.2⟩ :=
          (congrArg (AcrisMod.divFrob (p := p) (n + 1) i.1 (Nat.le_of_lt i.2)) hsub).trans (map_add _ _ _)
        have h1 : fTilde (M.divFrob i.1 (x₁ + x₂)) = fTilde (M.divFrob i.1 x₁) + fTilde (M.divFrob i.1 x₂) :=
          (congrArg fTilde (map_add (M.divFrob i.1) x₁ x₂)).trans (map_add fTilde _ _)
        exact (congrArg₂ (· - ·) hdiv h1).trans (by abel)
      map_smul' := fun r x => by
        have hsub : (⟨fTilde (r • x).1, hfTilde_fil i.1 (r • x).1 (r • x).2⟩ :
            (AcrisMod.fil (p := p) (n + 1) i.1).restrictScalars ℤ_[p]) =
            r • ⟨fTilde x.1, hfTilde_fil i.1 x.1 x.2⟩ :=
          Subtype.ext (map_smul fTilde r x.1)
        have hdiv : AcrisMod.divFrob (p := p) (n + 1) i.1 (Nat.le_of_lt i.2)
            ⟨fTilde (r • x).1, hfTilde_fil i.1 (r • x).1 (r • x).2⟩ =
            r • AcrisMod.divFrob (p := p) (n + 1) i.1 (Nat.le_of_lt i.2) ⟨fTilde x.1, hfTilde_fil i.1 x.1 x.2⟩ :=
          (congrArg (AcrisMod.divFrob (p := p) (n + 1) i.1 (Nat.le_of_lt i.2)) hsub).trans (map_smul _ r _)
        have h1 : fTilde (M.divFrob i.1 (r • x)) = r • fTilde (M.divFrob i.1 x) :=
          (congrArg fTilde (map_smul (M.divFrob i.1) r x)).trans (map_smul fTilde r _)
        exact (congrArg₂ (· - ·) hdiv h1).trans (smul_sub r _ _).symm }
  have hobs_exists : ∀ (i : Fin (p - 1)) (x : M.fil i.1),
      ∃ u : AcrisMod (p := p) 1, AcrisMod.mulPow (p := p) n u = obsRaw i x := fun i x =>
    (AcrisMod.mem_range_mulPow_iff_proj_eq_zero (p := p) n _).mpr (hproj_zero i.1 (Nat.le_of_lt i.2) x)
  let obs : ∀ i : Fin (p - 1), M.fil i.1 →ₗ[ℤ_[p]] AcrisMod (p := p) 1 := fun i =>
    { toFun := fun x => (hobs_exists i x).choose
      map_add' := fun x₁ x₂ => by
        apply AcrisMod.mulPow_injective (p := p) n
        exact (hobs_exists i (x₁ + x₂)).choose_spec.trans <|
          (map_add (obsRaw i) x₁ x₂).trans <|
          (congrArg₂ (· + ·) (hobs_exists i x₁).choose_spec.symm (hobs_exists i x₂).choose_spec.symm).trans
          (map_add (AcrisMod.mulPow (p := p) n) _ _).symm
      map_smul' := fun r x => by
        apply AcrisMod.mulPow_injective (p := p) n
        exact (hobs_exists i (r • x)).choose_spec.trans <|
          (map_smul (obsRaw i) r x).trans <|
          (congrArg (r • ·) (hobs_exists i x).choose_spec.symm).trans
          (map_smul (AcrisMod.mulPow (p := p) n) r _).symm }
  refine ⟨obs, fun i x => (hobs_exists i x).choose_spec, fun i x hx => ?_⟩
  apply AcrisMod.mulPow_injective (p := p) n
  rw [map_zero]
  refine ((hobs_exists i ⟨x, M.fil_antitone (Nat.le_succ i.1) hx⟩).choose_spec).trans ?_
  have hA : AcrisMod.divFrob (p := p) (n + 1) i.1 (Nat.le_of_lt i.2)
      ⟨fTilde x, hfTilde_fil i.1 x (M.fil_antitone (Nat.le_succ i.1) hx)⟩ =
      p • AcrisMod.divFrob (p := p) (n + 1) (i.1 + 1) (Nat.succ_le_of_lt i.2)
        ⟨fTilde x, hfTilde_fil (i.1 + 1) x hx⟩ :=
    AcrisMod.divFrob_succ (p := p) (n + 1) (Nat.succ_le_of_lt i.2) ⟨fTilde x, hfTilde_fil (i.1 + 1) x hx⟩
  have hM : fTilde (M.divFrob i.1 ⟨x, M.fil_antitone (Nat.le_succ i.1) hx⟩) =
      p • fTilde (M.divFrob (i.1 + 1) ⟨x, hx⟩) :=
    (congrArg fTilde (M.divFrob_succ i.1 ⟨x, hx⟩)).trans (map_nsmul fTilde p _)
  obtain ⟨u, hu⟩ := (AcrisMod.mem_range_mulPow_iff_proj_eq_zero (p := p) n _).mpr
    (hproj_zero (i.1 + 1) (Nat.succ_le_of_lt i.2) ⟨x, hx⟩)
  refine (congrArg₂ (· - ·) hA hM).trans ?_
  rw [← smul_sub, ← hu, ← map_nsmul, ← Nat.cast_smul_eq_nsmul ℤ_[p], AcrisMod.p_smul_one_eq_zero, map_zero]

private lemma acrisMod_sub_rearr (n : ℕ) (a b c d : AcrisMod (p := p) n) (h : a - b = c - d) :
    d - b = c - a := by
  rw [sub_eq_sub_iff_sub_eq_sub] at h
  rw [← neg_inj, neg_sub, neg_sub]
  exact h.symm

set_option maxHeartbeats 2000000 in
/-- **Transition Surjectivity (`hsurj`)** (Fontaine–Laffaille 1982, §3 & §8.3):
for any finite free `p`-saturated Fontaine–Laffaille module `M` over `ℤ_[p]` and every `n : ℕ`,
the transition map `TcrisHom.projAcrisMod M (Nat.le_succ n) : T_{n+1} → T_n` is surjective. -/
theorem TcrisHom.projAcrisMod_surjective
    {Γ : Type*} [Group Γ] [OverGp Γ p]
    (M : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p)
    [Module.Finite ℤ_[p] M.Carrier] [Module.Free ℤ_[p] M.Carrier]
    (hsat_p : ∀ (i : ℕ) (x : M.Carrier), (p : ℤ_[p]) • x ∈ M.fil i → x ∈ M.fil i)
    (n : ℕ) :
    Function.Surjective (TcrisHom.projAcrisMod (p := p) (Γ := Γ) M (Nat.le_succ n)) := by
  intro fn
  -- Step 1–2: Obtain a filtration-preserving lift `fTilde : M.Carrier →ₗ[ℤ_[p]] AcrisMod (n + 1)`.
  obtain ⟨fTilde, hfTilde_proj, hfTilde_fil⟩ :=
    exists_filPreserving_lift_zp (p := p) (Γ := Γ) M hsat_p n fn
  -- Step 3: Extract the mod-`p` obstruction `obs i : M.fil i →ₗ[ℤ_[p]] AcrisMod 1`.
  obtain ⟨obs, hobs_spec, hobs_succ⟩ :=
    exists_obs_of_filPreserving_lift (p := p) (Γ := Γ) M n fn fTilde hfTilde_proj hfTilde_fil
  -- Step 4: Solve `obs` via `exists_modPObs_solution_zp`.
  obtain ⟨y, hy_fil, hy_eq⟩ := exists_modPObs_solution_zp (p := p) M hsat_p obs hobs_succ
  -- Step 5: Set `f_{n+1} = fTilde - AcrisMod.mulPow n ∘ y` and verify it is a `TcrisHom` lifting `fn`.
  let f_succ_lin : M.Carrier →ₗ[ℤ_[p]] AcrisMod (p := p) (n + 1) :=
    fTilde - (AcrisMod.mulPow (p := p) n).comp y
  have hf_succ_fil : ∀ (i : ℕ), i ≤ p - 1 →
      Submodule.map f_succ_lin (M.fil i) ≤ (AcrisMod.fil (p := p) (n + 1) i).restrictScalars ℤ_[p] := by
    intro i hi
    rintro _ ⟨x, hx, rfl⟩
    refine Submodule.sub_mem ((AcrisMod.fil (p := p) (n + 1) i).restrictScalars ℤ_[p]) (hfTilde_fil i x hx) ?_
    exact AcrisMod.mulPow_mem_fil (p := p) n i (hy_fil i hi x hx)
  let f_succ : TcrisHom M ((AcrisModPeriodTarget (p := p) (n + 1)).compGroupHom (toGp (Γ := Γ))) :=
    { toLinearMap := f_succ_lin
      map_fil := hf_succ_fil
      comm_divFrob := fun i hi x => by
        by_cases hilt : i < p - 1
        · have hyx : y x.1 ∈ AcrisMod.fil (p := p) 1 i := hy_fil i hi x.1 x.2
          have hsub : (⟨f_succ_lin x.1, hf_succ_fil i hi (Submodule.mem_map_of_mem x.2)⟩ :
              (AcrisMod.fil (p := p) (n + 1) i).restrictScalars ℤ_[p]) =
              ⟨fTilde x.1, hfTilde_fil i x.1 x.2⟩ -
              ⟨AcrisMod.mulPow (p := p) n (y x.1), AcrisMod.mulPow_mem_fil (p := p) n i hyx⟩ :=
            Subtype.ext rfl
          have hhi_eq : AcrisMod.divFrob (p := p) (n + 1) i hi =
              AcrisMod.divFrob (p := p) (n + 1) i (Nat.le_of_lt hilt) :=
            congrArg (AcrisMod.divFrob (p := p) (n + 1) i) (Subsingleton.elim hi (Nat.le_of_lt hilt))
          have hdiv : AcrisMod.divFrob (p := p) (n + 1) i hi
              ⟨f_succ_lin x.1, hf_succ_fil i hi (Submodule.mem_map_of_mem x.2)⟩ =
              AcrisMod.divFrob (p := p) (n + 1) i (Nat.le_of_lt hilt) ⟨fTilde x.1, hfTilde_fil i x.1 x.2⟩ -
              AcrisMod.mulPow (p := p) n (AcrisMod.divFrob (p := p) 1 i (Nat.le_of_lt hilt) ⟨y x.1, hyx⟩) := by
            rw [hhi_eq]
            exact (congrArg (AcrisMod.divFrob (p := p) (n + 1) i (Nat.le_of_lt hilt)) hsub).trans <|
              (map_sub (AcrisMod.divFrob (p := p) (n + 1) i (Nat.le_of_lt hilt)) _ _).trans <|
              congrArg (AcrisMod.divFrob (p := p) (n + 1) i (Nat.le_of_lt hilt) ⟨fTilde x.1, hfTilde_fil i x.1 x.2⟩ - ·)
                (AcrisMod.mulPow_divFrob (p := p) n i (Nat.le_of_lt hilt) ⟨y x.1, hyx⟩).symm
          have hsol := hy_eq ⟨i, hilt⟩ x hyx
          have hobs := hobs_spec ⟨i, hilt⟩ x
          dsimp only at hsol hobs
          rw [← hsol, map_sub] at hobs
          change fTilde (M.divFrob i x) - AcrisMod.mulPow (p := p) n (y (M.divFrob i x)) =
            AcrisMod.divFrob (p := p) (n + 1) i hi ⟨f_succ_lin x.1, hf_succ_fil i hi (Submodule.mem_map_of_mem x.2)⟩
          rw [hdiv]
          exact acrisMod_sub_rearr (p := p) (n + 1) _ _ _ _ hobs
        · -- `i = p - 1`: `M.fil (p - 1) = ⊥`, so `x = 0`.
          have hi_eq : i = p - 1 := by omega
          subst hi_eq
          have hx0 : x = 0 := Subtype.ext (by rcases x with ⟨v, hv⟩; rw [M.fil_top, Submodule.mem_bot] at hv; exact hv)
          subst hx0
          have h0 : (⟨f_succ_lin (0 : M.fil (p - 1)).1, hf_succ_fil (p - 1) hi (Submodule.mem_map_of_mem (0 : M.fil (p - 1)).2)⟩ :
              (AcrisMod.fil (p := p) (n + 1) (p - 1)).restrictScalars ℤ_[p]) = 0 := Subtype.ext (map_zero f_succ_lin)
          have h1 : f_succ_lin (M.divFrob (p - 1) 0) = 0 :=
            (congrArg f_succ_lin (map_zero (M.divFrob (p - 1)))).trans (map_zero f_succ_lin)
          have h2 : AcrisMod.divFrob (p := p) (n + 1) (p - 1) hi
              ⟨f_succ_lin (0 : M.fil (p - 1)).1, hf_succ_fil (p - 1) hi (Submodule.mem_map_of_mem (0 : M.fil (p - 1)).2)⟩ = 0 :=
            (congrArg (AcrisMod.divFrob (p := p) (n + 1) (p - 1) hi) h0).trans (map_zero _)
          exact h1.trans h2.symm }
  refine ⟨f_succ, ?_⟩
  ext x
  change AcrisMod.proj (p := p) (Nat.le_succ n) (fTilde x - AcrisMod.mulPow (p := p) n (y x)) = fn.toLinearMap x
  rw [map_sub, hfTilde_proj x]
  have h0 : AcrisMod.proj (p := p) (Nat.le_succ n) (AcrisMod.mulPow (p := p) n (y x)) = 0 :=
    (AcrisMod.mem_range_mulPow_iff_proj_eq_zero (p := p) n _).mp ⟨y x, rfl⟩
  rw [h0]
  exact sub_zero (fn.toLinearMap x : AcrisMod (p := p) n)

end Section3TransitionSurjectivity

/-! ============================================================================================
## Section 4: Integration with `InitialIntegralRealization.lean`
============================================================================================ -/

section Section4UnconditionalIntegration

variable {p : ℕ} [hp : ThePrime p] {Γ : Type*} [Group Γ] [OverGp Γ p]

/-- **Finite-Level Cardinality `|T_n| = p^{n * d}`** (`TcrisHom.natCard_acrisMod_eq_pow`
without the hypotheses `hsurj` and `hcard1`). -/
theorem TcrisHom.natCard_acrisMod_eq_pow_unconditional
    (M : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p)
    [Module.Finite ℤ_[p] M.Carrier] [Module.Free ℤ_[p] M.Carrier]
    (hsat_p : ∀ (i : ℕ) (x : M.Carrier), (p : ℤ_[p]) • x ∈ M.fil i → x ∈ M.fil i)
    (d : ℕ) (hd : Module.finrank ℤ_[p] M.Carrier = d) :
    ∀ n : ℕ,
      Finite (TcrisHom M ((AcrisModPeriodTarget (p := p) n).compGroupHom (toGp (Γ := Γ)))) ∧
      Nat.card (TcrisHom M ((AcrisModPeriodTarget (p := p) n).compGroupHom (toGp (Γ := Γ)))) =
        p ^ (n * d) := by
  have hsurj : ∀ k : ℕ, Function.Surjective (TcrisHom.projAcrisMod (p := p) (Γ := Γ) M (Nat.le_succ k)) :=
    TcrisHom.projAcrisMod_surjective (p := p) (Γ := Γ) M hsat_p
  obtain ⟨hfin1, hcard1⟩ :=
    TcrisHom.finite_and_natCard_modOne_eq_pow (p := p) (Γ := Γ) M hsat_p
  rw [hd] at hcard1
  have : Finite (TcrisHom M ((AcrisModPeriodTarget (p := p) 1).compGroupHom (toGp (Γ := Γ)))) := hfin1
  exact TcrisHom.natCard_acrisMod_eq_pow (p := p) (Γ := Γ) M d hsurj hcard1

/-- **`ℤ_[p]`-Basis of `T_cris^*(M, A_cris)`** (`TcrisHom.basisOfCardModOne`
without the hypotheses `hsurj` and `hcard1`). -/
noncomputable def TcrisHom.basisOfCardModOne_unconditional
    (M : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p)
    [Module.Finite ℤ_[p] M.Carrier] [Module.Free ℤ_[p] M.Carrier]
    (hsat_p : ∀ (i : ℕ) (x : M.Carrier), (p : ℤ_[p]) • x ∈ M.fil i → x ∈ M.fil i)
    (d : ℕ) (hd : Module.finrank ℤ_[p] M.Carrier = d) :
    Module.Basis (Fin d) ℤ_[p]
      (TcrisHom M ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ)))) := by
  have hsurj : ∀ k : ℕ, Function.Surjective (TcrisHom.projAcrisMod (p := p) (Γ := Γ) M (Nat.le_succ k)) :=
    TcrisHom.projAcrisMod_surjective (p := p) (Γ := Γ) M hsat_p
  obtain ⟨hfin1, hcard1⟩ :=
    TcrisHom.finite_and_natCard_modOne_eq_pow (p := p) (Γ := Γ) M hsat_p
  rw [hd] at hcard1
  haveI : Finite (TcrisHom M ((AcrisModPeriodTarget (p := p) 1).compGroupHom (toGp (Γ := Γ)))) := hfin1
  exact TcrisHom.basisOfCardModOne (p := p) (Γ := Γ) M d hsurj hcard1

/-- **Finite-Generated & Free Rank-`d` Theorem** for `T_cris^*(M, A_cris)`
(`TcrisHom.finite_free_of_cardModOne` without the hypotheses `hsurj` and `hcard1`). -/
theorem TcrisHom.finite_free_unconditional
    (M : FLModule ℤ_[p] (RingHom.id ℤ_[p]) p)
    [Module.Finite ℤ_[p] M.Carrier] [Module.Free ℤ_[p] M.Carrier]
    (hsat_p : ∀ (i : ℕ) (x : M.Carrier), (p : ℤ_[p]) • x ∈ M.fil i → x ∈ M.fil i)
    (d : ℕ) (hd : Module.finrank ℤ_[p] M.Carrier = d) :
    Module.Finite ℤ_[p]
        (TcrisHom M ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ)))) ∧
      Module.Free ℤ_[p]
        (TcrisHom M ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ)))) ∧
      Module.finrank ℤ_[p]
        (TcrisHom M ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ)))) = d := by
  have hsurj : ∀ k : ℕ, Function.Surjective (TcrisHom.projAcrisMod (p := p) (Γ := Γ) M (Nat.le_succ k)) :=
    TcrisHom.projAcrisMod_surjective (p := p) (Γ := Γ) M hsat_p
  obtain ⟨hfin1, hcard1⟩ :=
    TcrisHom.finite_and_natCard_modOne_eq_pow (p := p) (Γ := Γ) M hsat_p
  rw [hd] at hcard1
  have : Finite (TcrisHom M ((AcrisModPeriodTarget (p := p) 1).compGroupHom (toGp (Γ := Γ)))) := hfin1
  exact TcrisHom.finite_free_of_cardModOne (p := p) (Γ := Γ) M d hsurj hcard1

/-- **Mod-`p^n` Bijectivity of `eval_{L₀, n}`** (`AcrisIntegralLift.evalLMod_bijective_of_evalL_bijective_and_proj_surj`
without the hypothesis `hsurj`). -/
theorem AcrisIntegralLift.evalLMod_bijective_of_evalL_bijective_unconditional
    {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    {ρ : Representation ℤ_[p] Γ L}
    {M : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ))}
    {hM : IsStronglyDivisible (p := p) (dualRep ρ) M}
    [Module.Finite ℤ_[p] hM.toFLModule.Carrier] [Module.Free ℤ_[p] hM.toFLModule.Carrier]
    (lift : AcrisIntegralLift (p := p) ρ hM)
    (hbij : Function.Bijective lift.evalL)
    (n : ℕ) :
    Function.Bijective (lift.evalLMod n) :=
  AcrisIntegralLift.evalLMod_bijective_of_evalL_bijective_and_proj_surj (p := p) (Γ := Γ)
    lift hbij (TcrisHom.projAcrisMod_surjective (p := p) (Γ := Γ) hM.toFLModule hM.sat_p_zp) n

/-- **Initial Integral Realization & Mod-`p^n` Bijectivity** (`initialLattice_acrisIntegralLift_and_evalL_bijective`
without the hypotheses `hsurj`, `|T_1| = p^d`, and the assumed basis `bT`). -/
theorem initialLattice_acrisIntegralLift_and_evalL_bijective_unconditional
    {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ_[p] L)
    {ρ : Representation ℤ_[p] Γ L}
    {M₀ : @Submodule ℤ_[p] (Dcris (p := p) (dualRep ρ)) _ _ (Dcris.moduleCoeff (p := p) (dualRep ρ))}
    (hM₀ : IsStronglyDivisible (p := p) (dualRep ρ) M₀)
    [Module.Finite ℤ_[p] hM₀.toFLModule.Carrier] [Module.Free ℤ_[p] hM₀.toFLModule.Carrier]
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
            (Bcris.toBmax (p := p) (hM₀.compToBcrisDual eComp f (b.dualBasis i)))) :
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
  -- Deduce `Module.finrank ℤ_[p] hM₀.toFLModule.Carrier = Fintype.card ι` from `eComp`.
  have hfinrank_M₀ : Module.finrank ℤ_[p] hM₀.toFLModule.Carrier = Fintype.card ι := by
    have : Nontrivial (Bcris (p := p)) :=
      RingHom.domain_nontrivial
        ((algebraMap (Bmax (p := p)) (BdR (p := p))).comp (Bcris.toBmax (p := p)).toRingHom)
    let bM := Module.Free.chooseBasis ℤ_[p] hM₀.toFLModule.Carrier
    let bM_B := bM.baseChange (Bcris (p := p))
    let bD_B := b.dualBasis.baseChange (Bcris (p := p))
    have hcard_eq : Fintype.card (Module.Free.ChooseBasisIndex ℤ_[p] hM₀.toFLModule.Carrier) =
        Fintype.card ι := by
      have h1 := Module.finrank_eq_card_basis bM_B
      have h2 := Module.finrank_eq_card_basis bD_B
      rw [eComp.finrank_eq, h2] at h1
      exact h1.symm
    rw [Module.finrank_eq_card_basis bM, hcard_eq]
  -- Construct `bT` via `TcrisHom.basisOfCardModOne_unconditional`.
  let bT : Module.Basis (Fin (Fintype.card ι)) ℤ_[p]
      (TcrisHom hM₀.toFLModule ((AcrisPeriodTarget (p := p)).compGroupHom (toGp (Γ := Γ)))) :=
    TcrisHom.basisOfCardModOne_unconditional (p := p) (Γ := Γ)
      hM₀.toFLModule hM₀.sat_p_zp (Fintype.card ι) hfinrank_M₀
  exact initialLattice_acrisIntegralLift_and_evalL_bijective (p := p) (Γ := Γ)
    b hM₀ eComp heComp_gal heComp_frob heComp_toBmax hfil0 rfl bT

end Section4UnconditionalIntegration

end New.Congruences.FontaineLaffaille
