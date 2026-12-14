/-
Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
-/
import New.Congruences.FontaineLaffaille.CyclicTiltRatio
import New.Congruences.FontaineLaffaille.CyclicEigenSystem

/-!
# Mixed-weight `Ext¹`-injectivity for two cyclic objects over a finite field

Let `M` be a cyclic Fontaine–Laffaille object of period `d₁` and weights `r`, and `A` one of
period `d₂` and weights `s`, over a finite field `k`, with `p ≥ 5` and all weights at most
`p - 2`. The nodes of the weight grid are the pairs `(j, i)`; the diagonal step is
`(j, i) ↦ (j + 1, i + 1)`, and a diagonal is *equal* if `r j = s i` at each of its nodes.

* `IsEqualDiagonal` is the predicate that the diagonal through a node is equal.
* `exists_coboundary_on_equal_diagonals`: along the equal diagonals the defect of an
  eigen-system is a coboundary. The ratio of the leading coefficients of `H j i` and `τ i` is an
  element of the tilt, invariant under a Frobenius lift modulo the maximal ideal, so that its
  residue lies in `k`; the residues solve the coboundary equation. This is the case of
  self-extensions, where there are nonzero morphisms from the quotient to the kernel.
* `eq_zero_of_bad_head_of_eigen_system`: on the other diagonals, a defect supported at bad heads
  vanishes, by the tame same-character obstruction seen from the predecessor of the first node
  of unequal weights. No weight is assumed to be at most `p - 3`.
* `FLModule.cyclicSimpleWittModOne_exists_cochain_off_equal_diagonals` normalizes an arbitrary
  defect tuple outside the equal diagonals.
* `TcrisHom.unram_ext1Injective_CC_finite` is the resulting `Ext¹`-injectivity for all pairs of
  cyclic objects, and `TcrisHom.subquotient_closure_of_primitiveCyclicDevissage_finite_discharged`
  the closure of the essential image under subquotients without the three mixed-weight `Ext¹`
  hypotheses.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

namespace New.Congruences.FontaineLaffaille

open New New.Period New.Variety Ideal Submodule Module Nat Polynomial

universe u w

variable {p : ℕ} [hp : ThePrime p]

local notation "ξ₀" => WittVector.constantCoeff (xi (p := p))

local notation "ϖ" => ‖(p : ℂ_[p])‖

/-! ### Diagonals of the weight grid -/

private lemma finNext_iterate_mul_cf {d : ℕ} (hd : 0 < d) (m : ℕ) (j : Fin d) :
    (finNext hd)^[d * m] j = j := by
  apply Fin.ext
  rw [finNext_iterate_val, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]

private lemma exists_diag_origin_cf {d₁ d₂ : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (r : Fin d₁ → ℕ) (s : Fin d₂ → ℕ)
    (j : Fin d₁) (l : Fin d₂)
    (hdiag : ∃ i : ℕ, r ((finNext hd₁)^[i] j) ≠ s ((finNext hd₂)^[i] l)) :
    ∃ n : ℕ, ∃ (j₀ : Fin d₁) (i₀ : Fin d₂), 1 ≤ n ∧ r j₀ ≠ s i₀ ∧
      (finNext hd₁)^[n] j₀ = j ∧ (finNext hd₂)^[n] i₀ = l := by
  obtain ⟨i₁, hi₁⟩ := hdiag
  have hD : 1 ≤ d₁ * d₂ := Nat.mul_pos hd₁ hd₂
  have hle : i₁ + 1 ≤ d₁ * d₂ * (i₁ + 1) := Nat.le_mul_of_pos_left _ hD
  refine ⟨d₁ * d₂ * (i₁ + 1) - i₁, (finNext hd₁)^[i₁] j, (finNext hd₂)^[i₁] l, by omega, hi₁,
    ?_, ?_⟩
  · rw [← Function.iterate_add_apply]
    have h1 : d₁ * d₂ * (i₁ + 1) - i₁ + i₁ = d₁ * (d₂ * (i₁ + 1)) := by
      rw [← Nat.mul_assoc]; omega
    rw [h1, finNext_iterate_mul_cf]
  · rw [← Function.iterate_add_apply]
    have h1 : d₁ * d₂ * (i₁ + 1) - i₁ + i₁ = d₂ * (d₁ * (i₁ + 1)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm d₂ d₁]; omega
    rw [h1, finNext_iterate_mul_cf]

private lemma exists_diag_chain_cf {d₁ d₂ : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (r : Fin d₁ → ℕ) (s : Fin d₂ → ℕ)
    (j : Fin d₁) (l : Fin d₂)
    (hdiag : ∃ i : ℕ, r ((finNext hd₁)^[i] j) ≠ s ((finNext hd₂)^[i] l)) :
    ∃ (n : ℕ) (j₀ : Fin d₁) (i₀ : Fin d₂), r j₀ ≠ s i₀ ∧
      (finNext hd₁)^[n + 1] j₀ = j ∧ (finNext hd₂)^[n + 1] i₀ = l ∧
      ∀ m, 1 ≤ m → m ≤ n → r ((finNext hd₁)^[m] j₀) = s ((finNext hd₂)^[m] i₀) := by
  classical
  have hex := exists_diag_origin_cf hd₁ hd₂ r s j l hdiag
  obtain ⟨j₀, i₀, hN1, hne, hj, hl⟩ := Nat.find_spec hex
  have hmin : ∀ m, m < Nat.find hex → ¬ ∃ (j₀ : Fin d₁) (i₀ : Fin d₂), 1 ≤ m ∧ r j₀ ≠ s i₀ ∧
      (finNext hd₁)^[m] j₀ = j ∧ (finNext hd₂)^[m] i₀ = l := fun m hm => Nat.find_min hex hm
  obtain ⟨n, hn⟩ : ∃ n, Nat.find hex = n + 1 := ⟨Nat.find hex - 1, by omega⟩
  rw [hn] at hj hl hmin
  refine ⟨n, j₀, i₀, hne, hj, hl, fun m hm1 hmn => ?_⟩
  by_contra hmne
  apply hmin (n + 1 - m) (by omega)
  have hsum : n + 1 - m + m = n + 1 := by omega
  refine ⟨(finNext hd₁)^[m] j₀, (finNext hd₂)^[m] i₀, by omega, hmne, ?_, ?_⟩
  · rw [← Function.iterate_add_apply, hsum]; exact hj
  · rw [← Function.iterate_add_apply, hsum]; exact hl

/-- The diagonal of the weight grid through the node `(j, i)` consists of nodes of equal
weights only. -/
def IsEqualDiagonal {d₁ d₂ : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (r : Fin d₁ → ℕ) (s : Fin d₂ → ℕ)
    (j : Fin d₁) (i : Fin d₂) : Prop :=
  ∀ m : ℕ, r ((finNext hd₁)^[m] j) = s ((finNext hd₂)^[m] i)

lemma IsEqualDiagonal.eq {d₁ d₂ : ℕ} {hd₁ : 0 < d₁} {hd₂ : 0 < d₂} {r : Fin d₁ → ℕ}
    {s : Fin d₂ → ℕ} {j : Fin d₁} {i : Fin d₂} (h : IsEqualDiagonal hd₁ hd₂ r s j i) :
    r j = s i := h 0

lemma IsEqualDiagonal.next {d₁ d₂ : ℕ} {hd₁ : 0 < d₁} {hd₂ : 0 < d₂} {r : Fin d₁ → ℕ}
    {s : Fin d₂ → ℕ} {j : Fin d₁} {i : Fin d₂} (h : IsEqualDiagonal hd₁ hd₂ r s j i) :
    IsEqualDiagonal hd₁ hd₂ r s (finNext hd₁ j) (finNext hd₂ i) := fun m => by
  have h1 := h (m + 1)
  rwa [Function.iterate_succ_apply, Function.iterate_succ_apply] at h1

lemma IsEqualDiagonal.of_next {d₁ d₂ : ℕ} {hd₁ : 0 < d₁} {hd₂ : 0 < d₂} {r : Fin d₁ → ℕ}
    {s : Fin d₂ → ℕ} {j : Fin d₁} {i : Fin d₂}
    (h : IsEqualDiagonal hd₁ hd₂ r s (finNext hd₁ j) (finNext hd₂ i)) :
    IsEqualDiagonal hd₁ hd₂ r s j i := by
  intro m
  rcases m with _ | m
  · have hD : 1 ≤ d₁ * d₂ := Nat.mul_pos hd₁ hd₂
    have h1 := h (d₁ * d₂ - 1)
    have e : (d₁ * d₂ - 1).succ = d₁ * d₂ := by omega
    have e1 : (finNext hd₁)^[d₁ * d₂ - 1] (finNext hd₁ j) = j := by
      rw [← Function.iterate_succ_apply, e]
      exact finNext_iterate_mul_cf hd₁ d₂ j
    have e2 : (finNext hd₂)^[d₁ * d₂ - 1] (finNext hd₂ i) = i := by
      rw [← Function.iterate_succ_apply, e, Nat.mul_comm]
      exact finNext_iterate_mul_cf hd₂ d₁ i
    rw [e1, e2] at h1
    exact h1
  · have h1 := h m
    rwa [← Function.iterate_succ_apply, ← Function.iterate_succ_apply] at h1

/-! ### The defect along the equal diagonals -/

set_option maxHeartbeats 1600000 in
/-- **The defect along the equal diagonals is a coboundary.** Let `H j i ∈ Fil^{r j}` and
`τ i ∈ Fil^{s i}` be elements of `A_cris / p`, with `τ i ∉ Fil^{s i + 1}`, such that the divided
Frobenius maps `H j i` to `[q j] H (j + 1) (i + 1) + [-c j (i + 1)] τ (i + 1)` and `τ i` to
`[v i] τ (i + 1)`. Let `F` be a Galois element acting on the residue field of the tilt as the
`Fintype.card k`-th power, which multiplies `H j i` and `τ i` by one common unit Teichmüller
scalar. Then there is a matrix `β` over `k` with
`q j * β (j + 1) (i + 1) - v i * β j i ^ p = c j (i + 1)` at every node of an equal diagonal. -/
theorem exists_coboundary_on_equal_diagonals
    {k : Type*} [Field k] [CharP k p] [Fintype k] (ι : k →+* OFlat (p := p))
    {d₁ d₂ : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (r : Fin d₁ → ℕ) (s : Fin d₂ → ℕ)
    (hr : ∀ j, r j < p - 1) (hs : ∀ i, s i < p - 1)
    (qsc : Fin d₁ → k) (vsc : Fin d₂ → k) (hvsc : ∀ i, vsc i ≠ 0) (c : Fin d₁ → Fin d₂ → k)
    (H : Fin d₁ → Fin d₂ → AcrisMod (p := p) 1) (τ : Fin d₂ → AcrisMod (p := p) 1)
    (hH : ∀ j i, H j i ∈ AcrisMod.fil (p := p) 1 (r j))
    (hτ : ∀ i, τ i ∈ AcrisMod.fil (p := p) 1 (s i))
    (hτnd : ∀ i, τ i ∉ AcrisMod.fil (p := p) 1 (s i + 1))
    (hEP : ∀ j i, AcrisMod.divFrob (p := p) 1 (r j) (Nat.le_of_lt (hr j)) ⟨H j i, hH j i⟩ =
      AcrisMod.teich (ι (qsc j)) * H (finNext hd₁ j) (finNext hd₂ i) +
        AcrisMod.teich (ι (-(c j (finNext hd₂ i)))) * τ (finNext hd₂ i))
    (hdivτ : ∀ i, AcrisMod.divFrob (p := p) 1 (s i) (Nat.le_of_lt (hs i)) ⟨τ i, hτ i⟩ =
      AcrisMod.teich (ι (vsc i)) * τ (finNext hd₂ i))
    (F : Gp p)
    (hFres : ∀ x : OFlat (p := p), IsLocalRing.residue (OFlat (p := p)) (F • x) =
      IsLocalRing.residue (OFlat (p := p)) x ^ Fintype.card k)
    (hFgal : ∀ j i, ∃ ω : OFlat (p := p), IsUnit ω ∧
      AcrisMod.galAct (p := p) 1 F (H j i) = AcrisMod.teich ω * H j i ∧
      AcrisMod.galAct (p := p) 1 F (τ i) = AcrisMod.teich ω * τ i) :
    ∃ β : Fin d₁ → Fin d₂ → k, ∀ j i, IsEqualDiagonal hd₁ hd₂ r s j i →
      qsc j * β (finNext hd₁ j) (finNext hd₂ i) - vsc i * β j i ^ p = c j (finNext hd₂ i) := by
  classical
  have : Fact p.Prime := ⟨hp.out⟩
  have hπ_pos := norm_p_Cp_pos_tilt (p := p)
  obtain ⟨u, hu⟩ := exists_isDivFrobUnit (p := p)
  choose B yB hyB hBeq using fun (j : Fin d₁) (i : Fin d₂) =>
    AcrisMod.exists_presentation_of_mem_fil (hr j) (hH j i)
  choose b yb hyb hbeq using fun (i : Fin d₂) =>
    AcrisMod.exists_presentation_of_mem_fil (hs i) (hτ i)
  have hbgt : ∀ i, ϖ < tiltNorm (WittVector.constantCoeff (b i)) := fun i =>
    tiltNorm_constantCoeff_gt_of_not_mem_fil_succ (s := s i) (by have := hs i; omega) (hyb i)
      (by rw [← hbeq i]; exact hτnd i)
  have hunit : ∀ y : k, y ≠ 0 → IsUnit (ι y) := fun y hy => (IsUnit.mk0 y hy).map ι
  -- the Frobenius relations in the tilt
  have h1 : ∀ j i, ξ₀ ^ p ∣ u ^ r j * (WittVector.constantCoeff (B j i)) ^ p -
      (ι (qsc j) * (ξ₀ ^ r (finNext hd₁ j) *
          WittVector.constantCoeff (B (finNext hd₁ j) (finNext hd₂ i))) +
        ι (-(c j (finNext hd₂ i))) * (ξ₀ ^ s (finNext hd₂ i) *
          WittVector.constantCoeff (b (finNext hd₂ i)))) := fun j i =>
    hu.dvd_of_divFrob_eq (hr j) (hH j i) (hyB j i) (hyB _ _) (hyb _) (hBeq j i) (hBeq _ _)
      (hbeq _) (hEP j i)
  have h2 : ∀ i, ξ₀ ^ p ∣ u ^ s i * (WittVector.constantCoeff (b i)) ^ p -
      ι (vsc i) * (ξ₀ ^ s (finNext hd₂ i) * WittVector.constantCoeff (b (finNext hd₂ i))) :=
    fun i => hu.dvd_of_divFrob_eq_mul (hs i) (hτ i) (hyb i) (hyb _) (hbeq i) (hbeq _) (hdivτ i)
  -- the Galois relations of the Frobenius lift
  have hG : ∀ j i, ∃ ω : OFlat (p := p), IsUnit ω ∧
      ξ₀ ^ p ∣ F • (ξ₀ ^ r j * WittVector.constantCoeff (B j i)) -
        ω * (ξ₀ ^ r j * WittVector.constantCoeff (B j i)) ∧
      ξ₀ ^ p ∣ F • (ξ₀ ^ s i * WittVector.constantCoeff (b i)) -
        ω * (ξ₀ ^ s i * WittVector.constantCoeff (b i)) := by
    intro j i
    obtain ⟨ω, hω, e1, e2⟩ := hFgal j i
    refine ⟨ω, hω, ?_, ?_⟩
    · have h := dvd_smul_sub_mul_of_galAct_eq_teich_mul F ω (hyB j i) (hBeq j i) e1
      rwa [map_mul, map_pow] at h
    · have h := dvd_smul_sub_mul_of_galAct_eq_teich_mul F ω (hyb i) (hbeq i) e2
      rwa [map_mul, map_pow] at h
  -- integrality of the ratio of leading coefficients
  have hint : ∀ j i, IsEqualDiagonal hd₁ hd₂ r s j i →
      tiltNorm (WittVector.constantCoeff (B j i)) ≤ tiltNorm (WittVector.constantCoeff (b i)) := by
    intro j i hAE
    let f : Fin d₁ × Fin d₂ → ℝ := fun x =>
      tiltNorm (WittVector.constantCoeff (B x.1 x.2)) / tiltNorm (WittVector.constantCoeff (b x.2))
    let T : Fin d₁ × Fin d₂ → Fin d₁ × Fin d₂ := fun x => (finNext hd₁ x.1, finNext hd₂ x.2)
    have hstep : ∀ (j' : Fin d₁) (i' : Fin d₂), IsEqualDiagonal hd₁ hd₂ r s j' i' →
        1 < f (j', i') → f (j', i') ^ p ≤ f (T (j', i')) := by
      intro j' i' hx hlt
      have hb0 : 0 < tiltNorm (WittVector.constantCoeff (b i')) := hπ_pos.trans (hbgt i')
      have hlt' : tiltNorm (WittVector.constantCoeff (b i')) <
          tiltNorm (WittVector.constantCoeff (B j' i')) := (one_lt_div hb0).mp hlt
      have h1' := h1 j' i'
      have h2' := h2 i'
      rw [hx.next.eq] at h1'
      rw [← hx.eq] at h2'
      exact tiltNorm_ratio_pow_le_of_dvd hu.1 (hs _) (hunit _ (hvsc i')) h1' h2' (hbgt _) hlt'
    have hT : ∀ (n : ℕ), T^[n] (j, i) = ((finNext hd₁)^[n] j, (finNext hd₂)^[n] i) := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply',
          Function.iterate_succ_apply']
    have hAEn : ∀ n, IsEqualDiagonal hd₁ hd₂ r s ((finNext hd₁)^[n] j) ((finNext hd₂)^[n] i) := by
      intro n
      induction n with
      | zero => exact hAE
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact ih.next
    by_contra hcon
    have hb0 : 0 < tiltNorm (WittVector.constantCoeff (b i)) := hπ_pos.trans (hbgt i)
    have h0 : 1 < f (j, i) := (one_lt_div hb0).mpr (not_le.mp hcon)
    have hgrow : ∀ n, f (j, i) ≤ f (T^[n] (j, i)) ∧
        (1 ≤ n → f (j, i) ^ p ≤ f (T^[n] (j, i))) := by
      intro n
      induction n with
      | zero => exact ⟨le_rfl, fun h => absurd h (by omega)⟩
      | succ n ih =>
        have hn1 : 1 < f (T^[n] (j, i)) := lt_of_lt_of_le h0 ih.1
        have hst : f (T^[n] (j, i)) ^ p ≤ f (T^[n + 1] (j, i)) := by
          rw [Function.iterate_succ_apply', hT n]
          rw [hT n] at hn1
          exact hstep _ _ (hAEn n) hn1
        have hle : f (T^[n] (j, i)) ≤ f (T^[n] (j, i)) ^ p :=
          le_self_pow₀ hn1.le hp.out.ne_zero
        have hpw : f (j, i) ^ p ≤ f (T^[n] (j, i)) ^ p :=
          pow_le_pow_left₀ (zero_le_one.trans h0.le) ih.1 p
        exact ⟨ih.1.trans (hle.trans hst), fun _ => hpw.trans hst⟩
    have hper : T^[d₁ * d₂] (j, i) = (j, i) := by
      rw [hT]
      have e1 : (finNext hd₁)^[d₁ * d₂] j = j := finNext_iterate_mul_cf hd₁ d₂ j
      have e2 : (finNext hd₂)^[d₁ * d₂] i = i := by
        rw [Nat.mul_comm]; exact finNext_iterate_mul_cf hd₂ d₁ i
      rw [e1, e2]
    have hfin := (hgrow (d₁ * d₂)).2 (Nat.mul_pos hd₁ hd₂)
    rw [hper] at hfin
    exact absurd hfin (not_le.mpr (lt_self_pow₀ h0 hp.out.one_lt))
  have hdvd : ∀ j i, IsEqualDiagonal hd₁ hd₂ r s j i → ∃ a : OFlat (p := p),
      WittVector.constantCoeff (B j i) = WittVector.constantCoeff (b i) * a := fun j i h =>
    tiltNorm_le_iff_dvd.mp (hint j i h)
  choose a ha using hdvd
  -- the residues of the ratios lie in `k`
  have hres : ∀ j i (h : IsEqualDiagonal hd₁ hd₂ r s j i), ∃ β : k,
      IsLocalRing.residue (OFlat (p := p)) (a j i h) =
        IsLocalRing.residue (OFlat (p := p)) (ι β) := by
    intro j i h
    obtain ⟨ω, hω, e1, e2⟩ := hG j i
    rw [ha j i h, h.eq] at e1
    have hlt := tiltNorm_smul_ratio_sub_lt_one (hs i) hω e1 e2 (hbgt i)
    have h0 := residue_eq_zero_of_tiltNorm_lt_one hlt
    rw [map_sub, sub_eq_zero, hFres] at h0
    exact exists_residue_eq_of_pow_card_eq ι h0
  choose β₀ hβ₀ using hres
  refine ⟨fun j i => if h : IsEqualDiagonal hd₁ hd₂ r s j i then β₀ j i h else 0,
    fun j i h => ?_⟩
  have h' := h.next
  simp only [h, h', ↓reduceDIte]
  have e1 := h1 j i
  have e2 := h2 i
  rw [ha j i h, ha _ _ h', h'.eq] at e1
  rw [← h.eq] at e2
  have hlt := tiltNorm_frobenius_relation_lt_one (hs _) e1 e2 (hbgt _)
  have h0 := residue_eq_zero_of_tiltNorm_lt_one hlt
  rw [map_sub, map_sub, map_mul, map_mul, map_pow, hβ₀ j i h, hβ₀ _ _ h'] at h0
  have hinj : Function.Injective ((IsLocalRing.residue (OFlat (p := p))).comp ι) :=
    RingHom.injective _
  have h3 : ((IsLocalRing.residue (OFlat (p := p))).comp ι)
      (vsc i * β₀ j i h ^ p - qsc j * β₀ _ _ h' - -(c j (finNext hd₂ i))) = 0 := by
    simp only [RingHom.comp_apply, map_sub, map_mul, map_pow]
    exact h0
  have h4 := hinj (h3.trans (map_zero _).symm)
  linear_combination -h4

/-! ### The defect at bad heads -/

set_option maxHeartbeats 1600000 in
/-- **A defect supported at bad heads vanishes off the equal diagonals.** Let `H`, `τ` be an
eigen-system with defect `c`, as produced by `TcrisHom.exists_cyclic_eigen_system`, whose
defect vanishes at every edge with a head which is neither bad nor on an equal diagonal. Then
the defect vanishes at every edge with a bad head. All weights are at most `p - 2`. -/
theorem eq_zero_of_bad_head_of_eigen_system (hp5 : 5 ≤ p)
    {k : Type*} [Field k] [CharP k p] [Fintype k] (ι : k →+* OFlat (p := p))
    {k' : Type*} [Field k'] [CharP k' p] [Fintype k'] (ι' : k' →+* OFlat (p := p))
    (hιι' : ∀ x : k, ∃ x' : k', ι' x' = ι x)
    {d₁ d₂ : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (r : Fin d₁ → ℕ) (s : Fin d₂ → ℕ)
    (hr : ∀ j, r j < p - 1) (hs : ∀ i, s i < p - 1)
    (qsc : Fin d₁ → k) (vsc : Fin d₂ → k) (hqsc : ∀ j, qsc j ≠ 0) (hvsc : ∀ i, vsc i ≠ 0)
    (c : Fin d₁ → Fin d₂ → k)
    (H : Fin d₁ → Fin d₂ → AcrisMod (p := p) 1) (τ : Fin d₂ → AcrisMod (p := p) 1)
    (hH : ∀ j i, H j i ∈ AcrisMod.fil (p := p) 1 (r j))
    (hτ : ∀ i, τ i ∈ AcrisMod.fil (p := p) 1 (s i))
    (hτnd : ∀ i, τ i ∉ AcrisMod.fil (p := p) 1 (s i + 1))
    (hEP : ∀ j i, AcrisMod.divFrob (p := p) 1 (r j) (Nat.le_of_lt (hr j)) ⟨H j i, hH j i⟩ =
      AcrisMod.teich (ι (qsc j)) * H (finNext hd₁ j) (finNext hd₂ i) +
        AcrisMod.teich (ι (-(c j (finNext hd₂ i)))) * τ (finNext hd₂ i))
    (hdivτ : ∀ i, AcrisMod.divFrob (p := p) 1 (s i) (Nat.le_of_lt (hs i)) ⟨τ i, hτ i⟩ =
      AcrisMod.teich (ι (vsc i)) * τ (finNext hd₂ i))
    (hgal : ∀ g : Gp p, (∀ x : k', g • ι' x = ι' x) → ∀ j i, ∃ ω : OFlat (p := p), IsUnit ω ∧
      AcrisMod.galAct (p := p) 1 g (H j i) = AcrisMod.teich ω * H j i ∧
      AcrisMod.galAct (p := p) 1 g (τ i) = AcrisMod.teich ω * τ i)
    (hgood : ∀ (j : Fin d₁) (l : Fin d₂), ¬ s l < r (finNext hd₁ j) →
      ¬ IsEqualDiagonal hd₁ hd₂ r s (finNext hd₁ j) l → c j l = 0)
    (j : Fin d₁) (l : Fin d₂) (hbad : s l < r (finNext hd₁ j)) : c j l = 0 := by
  classical
  have : Fact p.Prime := ⟨hp.out⟩
  by_contra hcne
  obtain ⟨n, j₀, i₀, hne, hj, hl, hchain⟩ :=
    exists_diag_chain_cf hd₁ hd₂ r s (finNext hd₁ j) l
      ⟨0, fun h => by
        have h' : r (finNext hd₁ j) = s l := h
        omega⟩
  have hjn : (finNext hd₁)^[n] j₀ = j := by
    have h1 : finNext hd₁ ((finNext hd₁)^[n] j₀) = finNext hd₁ j :=
      (Function.iterate_succ_apply' (finNext hd₁) n j₀).symm.trans hj
    have h2 := congrArg (finPrev hd₁) h1
    rwa [finPrev_finNext, finPrev_finNext] at h2
  let J : ℕ → Fin d₁ := fun m => (finNext hd₁)^[m] j₀
  let I : ℕ → Fin d₂ := fun m => (finNext hd₂)^[m] i₀
  have hJ : ∀ m, J (m + 1) = finNext hd₁ (J m) := fun m => Function.iterate_succ_apply' _ _ _
  have hI : ∀ m, I (m + 1) = finNext hd₂ (I m) := fun m => Function.iterate_succ_apply' _ _ _
  have hunitι : ∀ y : k, y ≠ 0 → IsUnit (ι y) := fun y hy => (IsUnit.mk0 y hy).map ι
  -- no node of the chain lies on an equal diagonal
  have hback : ∀ m, IsEqualDiagonal hd₁ hd₂ r s (J m) (I m) →
      IsEqualDiagonal hd₁ hd₂ r s j₀ i₀ := by
    intro m
    induction m with
    | zero => exact id
    | succ m ih =>
      intro h
      rw [hJ, hI] at h
      exact ih h.of_next
  have hnotAE : ∀ m, ¬ IsEqualDiagonal hd₁ hd₂ r s (J m) (I m) := fun m hAE =>
    hne (hback m hAE).eq
  have hzero : ∀ m, m < n → c (J m) (I (m + 1)) = 0 := by
    intro m hm
    have heqm : r (J (m + 1)) = s (I (m + 1)) := hchain (m + 1) (by omega) (by omega)
    refine hgood _ _ ?_ ?_
    · rw [← hJ, heqm]
      exact lt_irrefl _
    · rw [← hJ]
      exact hnotAE (m + 1)
  have hcn : c (J n) (I (n + 1)) ≠ 0 := by
    have e1 : J n = j := hjn
    have e2 : I (n + 1) = l := hl
    rw [e1, e2]
    exact hcne
  have hlead : AcrisMod.LeadingNormEq (r j₀) (s i₀) (H j₀ i₀) (τ i₀) := by
    refine AcrisMod.leadingNormEq_of_divFrob_chain n (fun m => r (J m)) (fun m => s (I m))
      (fun m => hr (J m)) (fun m => hs (I m)) (fun m => H (J m) (I m)) (fun m => τ (I m))
      (fun m => hH (J m) (I m)) (fun m => hτ (I m))
      (fun m => ι (qsc (J m))) (fun m => ι (vsc (I m))) (ι (-(c (J n) (I (n + 1)))))
      (fun m _ => hunitι _ (hqsc _)) (fun m _ => hunitι _ (hvsc _))
      (hunitι _ (neg_ne_zero.mpr hcn)) (fun m hm => ?_) ?_ (fun m _ => ?_) hchain ?_ ?_
    · have h := hEP (J m) (I m)
      rw [← hJ, ← hI] at h
      have hz : c (J m) (I (m + 1)) = 0 := hzero m hm
      rw [hz, neg_zero, map_zero, AcrisMod.teich_zero, zero_mul, add_zero] at h
      exact h
    · have h := hEP (J n) (I n)
      rw [← hJ, ← hI] at h
      exact h
    · have h := hdivτ (I m)
      rw [← hI] at h
      exact h
    · have e1 : J (n + 1) = finNext hd₁ j := hj
      have e2 : I (n + 1) = l := hl
      change s (I (n + 1)) < r (J (n + 1))
      rw [e1, e2]
      exact hbad
    · exact hτnd (I (n + 1))
  -- the predecessor of the first node
  obtain ⟨j₁, hj₁⟩ : ∃ j₁, finNext hd₁ j₁ = j₀ := ⟨finPrev hd₁ j₀, finNext_finPrev hd₁ j₀⟩
  obtain ⟨i₁, hi₁⟩ : ∃ i₁, finNext hd₂ i₁ = i₀ := ⟨finPrev hd₂ i₀, finNext_finPrev hd₂ i₀⟩
  have hE := hEP j₁ i₁
  rw [hj₁, hi₁] at hE
  have hT := hdivτ i₁
  rw [hi₁] at hT
  refine AcrisMod.false_of_leadingNormEq_of_pred_same_character hp5 ι' (hr j₁) (hs i₁) (hr j₀)
    (hs i₀) hne (hH j₁ i₁) (hτ i₁) (hunitι _ (hqsc j₁)) (hunitι _ (hvsc i₁))
    (κ := ι (-(c j₁ i₀) * (vsc i₁)⁻¹)) ?_ hE hT hlead ?_
  · rw [← map_mul, inv_mul_cancel_right₀ (hvsc i₁)]
  · intro g hg
    refine ⟨?_, hgal g hg j₁ i₁⟩
    obtain ⟨x', hx'⟩ := hιι' (-(c j₁ i₀) * (vsc i₁)⁻¹)
    rw [← hx']
    exact hg x'

/-! ### Normalization of a Frobenius defect tuple -/

/-- **Normalization of defect tuples off the equal diagonals.** Let `r` and `s` be the weights
of a cyclic quotient and of a cyclic kernel `A`. Every tuple `c` of elements of `A` agrees with
the coboundary of a filtered tuple `b` at the coordinates `(j, l)` whose head node `(j + 1, l)`
is not bad and does not lie on an equal diagonal. -/
theorem FLModule.cyclicSimpleWittModOne_exists_cochain_off_equal_diagonals
    {k : Type*} [Field k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    {d₁ : ℕ} (hd₁ : 0 < d₁) (r : Fin d₁ → ℕ) (u : kˣ)
    {d₂ : ℕ} (hd₂ : 0 < d₂) (s : Fin d₂ → ℕ) (hs : ∀ l, s l < p - 1) (v : kˣ)
    (c : Fin d₁ → (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₂ hd₂ s hs v).Carrier) :
    ∃ b : (j : Fin d₁) → (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₂ hd₂ s hs v).fil (r j),
      ∀ (j : Fin d₁) (l : Fin d₂), ¬ s l < r (finNext hd₁ j) →
        ¬ IsEqualDiagonal hd₁ hd₂ r s (finNext hd₁ j) l →
        ((WittMod.equivModOne p hperf).symm (if (finNext hd₁ j).val = 0 then u.val else 1) •
          (b (finNext hd₁ j)).val -
          (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₂ hd₂ s hs v).divFrob (r j) (b j)) l =
        c j l := by
  classical
  have : Fact p.Prime := ⟨hp.out⟩
  let A := FLModule.cyclicSimpleWittModOne (p := p) k hperf d₂ hd₂ s hs v
  let eW := WittMod.equivModOne p hperf
  let qsc : Fin d₁ → k := fun j => if (finNext hd₁ j).val = 0 then u.val else 1
  let vc : Fin d₂ → k := fun l => if l.val = 0 then v.val else 1
  have hqsc : ∀ j, qsc j ≠ 0 := fun j => by
    change (if (finNext hd₁ j).val = 0 then u.val else 1) ≠ 0
    split_ifs
    · exact u.ne_zero
    · exact one_ne_zero
  let step : (Fin d₁ → Fin d₂ → k) → Fin d₁ → Fin d₂ → k := fun β j' l =>
    if s l < r j' then 0 else
      (qsc (finPrev hd₁ j'))⁻¹ * (c (finPrev hd₁ j') l +
        (if s (finPrev hd₂ l) = r (finPrev hd₁ j') then
          vc l * (β (finPrev hd₁ j') (finPrev hd₂ l)) ^ p else 0))
  let B : ℕ → Fin d₁ → Fin d₂ → k := fun m => step^[m] (fun _ _ => 0)
  have hB_succ : ∀ m j' l, B (m + 1) j' l =
      if s l < r j' then 0 else
        (qsc (finPrev hd₁ j'))⁻¹ * (c (finPrev hd₁ j') l +
          (if s (finPrev hd₂ l) = r (finPrev hd₁ j') then
            vc l * (B m (finPrev hd₁ j') (finPrev hd₂ l)) ^ p else 0)) := fun m j' l =>
    congrFun (congrFun (Function.iterate_succ_apply' step m (fun _ _ => 0)) j') l
  have hBfil : ∀ m (j' : Fin d₁) (l : Fin d₂), s l < r j' → B m j' l = 0 := by
    intro m j' l hl
    rcases m with _ | m
    · rfl
    · rw [hB_succ]
      simp only [hl, ↓reduceIte]
  -- the iteration is stationary along the diagonals which are not equal
  have hstab : ∀ m i, 1 ≤ i → i ≤ m → ∀ (j₀ : Fin d₁) (i₀ : Fin d₂), r j₀ ≠ s i₀ →
      B (m + 1) ((finNext hd₁)^[i] j₀) ((finNext hd₂)^[i] i₀) =
        B m ((finNext hd₁)^[i] j₀) ((finNext hd₂)^[i] i₀) := by
    intro m
    induction m with
    | zero => intro i h1 h2; omega
    | succ m ih =>
      intro i h1 h2 j₀ i₀ hne
      obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      have hJ' : finPrev hd₁ ((finNext hd₁)^[i' + 1] j₀) = (finNext hd₁)^[i'] j₀ := by
        rw [Function.iterate_succ_apply', finPrev_finNext]
      have hI' : finPrev hd₂ ((finNext hd₂)^[i' + 1] i₀) = (finNext hd₂)^[i'] i₀ := by
        rw [Function.iterate_succ_apply', finPrev_finNext]
      rw [hB_succ (m + 1) ((finNext hd₁)^[i' + 1] j₀) ((finNext hd₂)^[i' + 1] i₀),
        hB_succ m ((finNext hd₁)^[i' + 1] j₀) ((finNext hd₂)^[i' + 1] i₀), hJ', hI']
      by_cases hi' : i' = 0
      · subst hi'
        have hne' : ¬ s ((finNext hd₂)^[0] i₀) = r ((finNext hd₁)^[0] j₀) := fun h => hne h.symm
        simp only [hne', ↓reduceIte]
      · rw [ih i' (by omega) (by omega) j₀ i₀ hne]
  -- a uniform bound for the lengths of the chains
  have hrep := fun (j' : Fin d₁) (l : Fin d₂) (h : ¬ IsEqualDiagonal hd₁ hd₂ r s j' l) =>
    exists_diag_origin_cf hd₁ hd₂ r s j' l (not_forall.mp h)
  choose nf j₀f i₀f hnf1 hnfne hnfj hnfl using hrep
  let N : Fin d₁ → Fin d₂ → ℕ := fun j' l =>
    if h : IsEqualDiagonal hd₁ hd₂ r s j' l then 0 else nf j' l h
  have hN : ∀ j' l (h : ¬ IsEqualDiagonal hd₁ hd₂ r s j' l), N j' l = nf j' l h :=
    fun j' l h => by simp only [N, h, ↓reduceDIte]
  let Mb : ℕ := Finset.univ.sup fun j' : Fin d₁ => Finset.univ.sup fun l : Fin d₂ => N j' l
  have hMb : ∀ j' l (h : ¬ IsEqualDiagonal hd₁ hd₂ r s j' l), nf j' l h ≤ Mb := fun j' l h => by
    rw [← hN j' l h]
    exact le_trans (Finset.le_sup (f := fun l : Fin d₂ => N j' l) (Finset.mem_univ l))
      (Finset.le_sup (f := fun j' : Fin d₁ => Finset.univ.sup fun l : Fin d₂ => N j' l)
        (Finset.mem_univ j'))
  let β : Fin d₁ → Fin d₂ → k := B Mb
  have hβ : ∀ j' l, ¬ IsEqualDiagonal hd₁ hd₂ r s j' l → β j' l =
      if s l < r j' then 0 else
        (qsc (finPrev hd₁ j'))⁻¹ * (c (finPrev hd₁ j') l +
          (if s (finPrev hd₂ l) = r (finPrev hd₁ j') then
            vc l * (β (finPrev hd₁ j') (finPrev hd₂ l)) ^ p else 0)) := by
    intro j' l h
    have h1 := hstab Mb (nf j' l h) (hnf1 j' l h) (hMb j' l h) (j₀f j' l h) (i₀f j' l h)
      (hnfne j' l h)
    rw [hnfj j' l h, hnfl j' l h] at h1
    exact h1.symm.trans (hB_succ Mb j' l)
  refine ⟨fun j' => ⟨fun l => β j' l, fun l hl => hBfil Mb j' l hl⟩, fun j l hnb hnAE => ?_⟩
  change eW (eW.symm (qsc j)) * β (finNext hd₁ j) l -
    (if s (finPrev hd₂ l) = r j then vc l * (β j (finPrev hd₂ l)) ^ p else 0) = c j l
  rw [eW.apply_symm_apply, hβ (finNext hd₁ j) l hnAE]
  simp only [hnb, ↓reduceIte]
  rw [finPrev_finNext, mul_inv_cancel_left₀ (hqsc j), add_sub_cancel_right]

/-! ### `Ext¹`-injectivity for two cyclic objects -/

set_option maxHeartbeats 3200000 in
/-- **Mixed-weight `Ext¹`-injectivity for two cyclic objects over a finite field.** Let `k` be
a finite field and `p ≥ 5`. For a cyclic quotient and a cyclic kernel of arbitrary periods,
weights at most `p - 2` and unit parameters, every extension whose crystalline realization
splits Galois-equivariantly is split. -/
theorem TcrisHom.unram_ext1Injective_CC_finite (hp5 : 5 ≤ p)
    {k : Type u} [Field k] [CharP k p] [Fintype k]
    (hperf : Function.Surjective (frobenius k p)) (ι : k →+* OFlat (p := p))
    {Γ : Type w} [Group Γ] (ψ : Γ →* Gp p) (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (hψ_K0 : ∀ g : Gp p, (∀ x : k, g • ι x = ι x) → g ∈ Set.range ψ)
    {d₁ : ℕ} (hd₁ : 0 < d₁) (r : Fin d₁ → ℕ) (hr : ∀ j, r j < p - 1) (u : kˣ)
    {d₂ : ℕ} (hd₂ : 0 < d₂) (s : Fin d₂ → ℕ) (hs : ∀ l, s l < p - 1) (v : kˣ) :
    letI : Fact p.Prime := ⟨hp.out⟩
    TcrisHom.UnramExt1Injective (AcrisModUnramTarget (p := p) ι 1 ψ hfix)
      (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₁ hd₁ r hr u)
      (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₂ hd₂ s hs v) := by
  classical
  have : Fact p.Prime := ⟨hp.out⟩
  have hp0 : p ≠ 0 := by omega
  refine TcrisHom.unram_ext1Injective_cyclic_of_period_system hperf ι ψ hfix hd₁ r hr u _ ?_
  intro c Y hY hdiv hequiv
  let A := FLModule.cyclicSimpleWittModOne (p := p) k hperf d₂ hd₂ s hs v
  let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
  let eW := WittMod.equivModOne p hperf
  let qsc : Fin d₁ → k := fun j => if (finNext hd₁ j).val = 0 then u.val else 1
  let vsc : Fin d₂ → k := fun l => if (finNext hd₂ l).val = 0 then v.val else 1
  let vc : Fin d₂ → k := fun l => if l.val = 0 then v.val else 1
  have hqsc : ∀ j, qsc j ≠ 0 := fun j => by
    change (if (finNext hd₁ j).val = 0 then u.val else 1) ≠ 0
    split_ifs
    · exact u.ne_zero
    · exact one_ne_zero
  have hvsc : ∀ l, vsc l ≠ 0 := fun l => by
    change (if (finNext hd₂ l).val = 0 then v.val else 1) ≠ 0
    split_ifs
    · exact v.ne_zero
    · exact one_ne_zero
  let qW : Fin d₁ → WittMod p k 1 := fun j => eW.symm (qsc j)
  obtain ⟨b, hb⟩ := FLModule.cyclicSimpleWittModOne_exists_cochain_off_equal_diagonals hperf
    hd₁ r u hd₂ s hs v c
  -- the normalized period system
  let ev : A.Carrier → (TcrisHom A P →+ P.Carrier) := fun x =>
    AddMonoidHom.mk' (fun t => t.toLinearMap x) (fun _ _ => rfl)
  let c' : Fin d₁ → A.Carrier := fun j =>
    c j - (qW j • (b (finNext hd₁ j)).val - A.divFrob (r j) (b j))
  let Y' : Fin d₁ → (TcrisHom A P →+ P.Carrier) := fun j => Y j + ev (b j).val
  have hbt : ∀ (j : Fin d₁) (t : TcrisHom A P), t.toLinearMap (b j).val ∈ P.fil (r j) :=
    fun j t => t.map_fil (r j) (Nat.le_of_lt (hr j)) ⟨(b j).val, (b j).property, rfl⟩
  have hY' : ∀ j t, Y' j t ∈ P.fil (r j) := fun j t => (P.fil (r j)).add_mem (hY j t) (hbt j t)
  have hdiv' : ∀ j t, P.divFrob (r j) (Nat.le_of_lt (hr j)) ⟨Y' j t, hY' j t⟩ =
      qW j • Y' (finNext hd₁ j) t + t.toLinearMap (c' j) := by
    intro j t
    calc P.divFrob (r j) (Nat.le_of_lt (hr j)) ⟨Y' j t, hY' j t⟩
        = P.divFrob (r j) (Nat.le_of_lt (hr j)) ⟨Y j t, hY j t⟩ +
            P.divFrob (r j) (Nat.le_of_lt (hr j)) ⟨t.toLinearMap (b j).val, hbt j t⟩ :=
          map_add (P.divFrob (r j) (Nat.le_of_lt (hr j))) ⟨Y j t, hY j t⟩
            ⟨t.toLinearMap (b j).val, hbt j t⟩
      _ = (qW j • Y (finNext hd₁ j) t + t.toLinearMap (c j)) +
            t.toLinearMap (A.divFrob (r j) (b j)) :=
          congrArg₂ (· + ·) (hdiv j t)
            (t.comm_divFrob (r j) (Nat.le_of_lt (hr j)) (b j)).symm
      _ = qW j • (Y (finNext hd₁ j) t + t.toLinearMap (b (finNext hd₁ j)).val) +
            t.toLinearMap (c j - (qW j • (b (finNext hd₁ j)).val - A.divFrob (r j) (b j))) := by
          rw [smul_add, map_sub, map_sub, map_smul]
          abel
  have hequiv' : ∀ (g : Γ) (j : Fin d₁) (t : TcrisHom A P),
      Y' j (TcrisHom.galAction A P g t) = P.galAct g (Y' j t) := fun g j t =>
    (congrArg (· + (TcrisHom.galAction A P g t).toLinearMap (b j).val) (hequiv g j t)).trans
      (map_add (P.galAct g) (Y j t) (t.toLinearMap (b j).val)).symm
  have hc'_good : ∀ (j : Fin d₁) (l : Fin d₂), ¬ s l < r (finNext hd₁ j) →
      ¬ IsEqualDiagonal hd₁ hd₂ r s (finNext hd₁ j) l → c' j l = 0 := by
    intro j l hnb hnAE
    change c j l - (qW j • (b (finNext hd₁ j)).val - A.divFrob (r j) (b j)) l = 0
    rw [hb j l hnb hnAE, sub_self]
  -- the eigen-system of the normalized period system
  obtain ⟨k', hk'F, hk'C, hk'Ft, ι', H, τ, hH, hτ, hιι', hτnd, hEP, hdivτ, hgal⟩ :=
    TcrisHom.exists_cyclic_eigen_system (by omega) hperf ι ψ hfix hψ_K0 hd₁ r hr u hd₂ s hs v
      c' Y' hY' hdiv' hequiv'
  -- the defect vanishes off the equal diagonals
  have hc'_bad : ∀ (j : Fin d₁) (l : Fin d₂), s l < r (finNext hd₁ j) → c' j l = 0 :=
    fun j l hbad =>
      eq_zero_of_bad_head_of_eigen_system hp5 ι ι' hιι' hd₁ hd₂ r s hr hs qsc vsc hqsc hvsc
        (fun j l => c' j l) H τ hH hτ hτnd hEP hdivτ
        (fun g hg => hgal g
          (fun x => by
            obtain ⟨x', hx'⟩ := hιι' x
            rw [← hx']
            exact hg x')
          ⟨0, fun x => by rw [pow_zero, pow_one]; exact hg x⟩)
        hc'_good j l hbad
  have hc'_off : ∀ (j : Fin d₁) (l : Fin d₂),
      ¬ IsEqualDiagonal hd₁ hd₂ r s (finNext hd₁ j) l → c' j l = 0 := by
    intro j l h
    by_cases hbad : s l < r (finNext hd₁ j)
    · exact hc'_bad j l hbad
    · exact hc'_good j l hbad h
  -- a Frobenius lift fixing the residue field
  obtain ⟨frobG, hfrobG_frob⟩ := (isLocalGalois_padic (p := p)).frobenius_spec.1
  have hfrobG : IsFrob (intQpBar p) p frobG := by
    simpa [Selmer.residueCard_padic] using hfrobG_frob
  obtain ⟨fP, _, hcard⟩ := FiniteField.card k p
  have hFk : ∀ x : k, (frobG ^ (fP : ℕ)) • ι x = ι x := fun x => by
    rw [isFrob_pow_smul_oflat_of_finite_field ι hfrobG _ x, ← hcard, FiniteField.pow_card]
  have hFres : ∀ x : OFlat (p := p),
      IsLocalRing.residue (OFlat (p := p)) ((frobG ^ (fP : ℕ)) • x) =
        IsLocalRing.residue (OFlat (p := p)) x ^ Fintype.card k := fun x => by
    rw [hcard]
    exact residue_smul_of_isFrob_pow_oflat hfrobG _ x
  -- the defect along the equal diagonals is a coboundary
  obtain ⟨β, hβ⟩ := exists_coboundary_on_equal_diagonals ι hd₁ hd₂ r s hr hs qsc vsc hvsc
    (fun j l => c' j l) H τ hH hτ hτnd hEP hdivτ (frobG ^ (fP : ℕ)) hFres
    (fun j i => hgal (frobG ^ (fP : ℕ)) hFk
      ⟨fP, fun x => isFrob_pow_smul_oflat_of_finite_field ι' hfrobG _ x⟩ j i)
  let β' : Fin d₁ → Fin d₂ → k := fun j l =>
    if IsEqualDiagonal hd₁ hd₂ r s j l then β j l else 0
  have hβ'fil : ∀ (j : Fin d₁) (l : Fin d₂), s l < r j → β' j l = 0 := by
    intro j l hl
    by_cases h : IsEqualDiagonal hd₁ hd₂ r s j l
    · have := h.eq
      omega
    · simp only [β', h, ↓reduceIte]
  let b₂ : (j : Fin d₁) → A.fil (r j) := fun j =>
    ⟨fun l => β' j l, fun l hl => hβ'fil j l hl⟩
  refine ⟨fun j => b j + b₂ j, fun j => ?_⟩
  funext l
  have h2 : (qW j • (b₂ (finNext hd₁ j)).val - A.divFrob (r j) (b₂ j)) l = c' j l := by
    change eW (eW.symm (qsc j)) * β' (finNext hd₁ j) l -
      (if s (finPrev hd₂ l) = r j then vc l * (β' j (finPrev hd₂ l)) ^ p else 0) = c' j l
    rw [eW.apply_symm_apply]
    by_cases hAE : IsEqualDiagonal hd₁ hd₂ r s (finNext hd₁ j) l
    · have hAE' : IsEqualDiagonal hd₁ hd₂ r s j (finPrev hd₂ l) := by
        apply IsEqualDiagonal.of_next
        rw [finNext_finPrev]
        exact hAE
      have hk := hβ j (finPrev hd₂ l) hAE'
      have hv : vsc (finPrev hd₂ l) = vc l := by
        change (if (finNext hd₂ (finPrev hd₂ l)).val = 0 then v.val else 1) = _
        rw [finNext_finPrev]
      rw [finNext_finPrev, hv] at hk
      have hw : s (finPrev hd₂ l) = r j := hAE'.eq.symm
      simp only [β', hAE, hAE', hw, ↓reduceIte]
      exact hk
    · have hAE' : ¬ IsEqualDiagonal hd₁ hd₂ r s j (finPrev hd₂ l) := fun h => hAE (by
        have h1 := h.next
        rwa [finNext_finPrev] at h1)
      simp only [β', hAE, hAE', ↓reduceIte]
      rw [zero_pow hp0, mul_zero, mul_zero, ite_self, sub_zero]
      exact (hc'_off j l hAE).symm
  have e : qW j • ((b (finNext hd₁ j) + b₂ (finNext hd₁ j) : A.fil (r (finNext hd₁ j))) :
        A.Carrier) - A.divFrob (r j) (b j + b₂ j) =
      (qW j • (b (finNext hd₁ j)).val - A.divFrob (r j) (b j)) +
        (qW j • (b₂ (finNext hd₁ j)).val - A.divFrob (r j) (b₂ j)) := by
    rw [map_add, Submodule.coe_add, smul_add]
    abel
  refine (congrFun e l).trans ?_
  change (qW j • (b (finNext hd₁ j)).val - A.divFrob (r j) (b j)) l +
    (qW j • (b₂ (finNext hd₁ j)).val - A.divFrob (r j) (b₂ j)) l = c j l
  rw [h2]
  change (qW j • (b (finNext hd₁ j)).val - A.divFrob (r j) (b j)) l +
    (c j l - (qW j • (b (finNext hd₁ j)).val - A.divFrob (r j) (b j)) l) = c j l
  ring

/-! ### The dévissage closure without the `Ext¹` hypotheses -/

/-- The mixed-weight `Ext¹`-injectivity for two primitive cyclic objects over a finite residue
field, in the binder shape consumed by
`TcrisHom.subquotient_closure_of_primitiveCyclicDevissage_finite`. Primitivity is not used. -/
theorem TcrisHom.unram_ext1Injective_CC_family_finite (hp5 : 5 ≤ p)
    {k : Type u} [Field k] [CharP k p] [Fintype k]
    (hperf : Function.Surjective (frobenius k p)) (ι : k →+* OFlat (p := p))
    {Γ : Type w} [Group Γ] (ψ : Γ →* Gp p) (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (hψ_K0 : ∀ g : Gp p, (∀ x : k, g • ι x = ι x) → g ∈ Set.range ψ) :
    ∀ (d₁ : ℕ) (hd₁ : 0 < d₁) (r₁ : Fin d₁ → ℕ) (hr₁ : ∀ j, r₁ j < p - 1)
      (_hprim₁ : IsPrimitivePeriod hd₁ r₁) (u₁ : kˣ)
      (d₂ : ℕ) (hd₂ : 0 < d₂) (r₂ : Fin d₂ → ℕ) (hr₂ : ∀ j, r₂ j < p - 1)
      (_hprim₂ : IsPrimitivePeriod hd₂ r₂) (u₂ : kˣ),
      letI : Fact p.Prime := ⟨hp.out⟩
      TcrisHom.UnramExt1Injective.{u, u, w, 0} (AcrisModUnramTarget (p := p) ι 1 ψ hfix)
        (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₁ hd₁ r₁ hr₁ u₁)
        (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₂ hd₂ r₂ hr₂ u₂) :=
  fun _ hd₁ r₁ hr₁ _ u₁ _ hd₂ r₂ hr₂ _ u₂ =>
    TcrisHom.unram_ext1Injective_CC_finite hp5 hperf ι ψ hfix hψ_K0 hd₁ r₁ hr₁ u₁ hd₂ r₂ hr₂ u₂

/-- **Closure of the essential image under subquotients over a finite residue field.** For
`p ≥ 5` and a finite residue field, the Galois-stable subgroups of the crystalline realization
of an object with a primitive cyclic dévissage are the realizations of its quotients. The three
mixed-weight `Ext¹` hypotheses of
`TcrisHom.subquotient_closure_of_primitiveCyclicDevissage_finite` are supplied by
`TcrisHom.unram_ext1Injective_RC_finite`, `TcrisHom.unram_ext1Injective_CR_finite` and
`TcrisHom.unram_ext1Injective_CC_finite`. -/
theorem TcrisHom.subquotient_closure_of_primitiveCyclicDevissage_finite_discharged (hp5 : 5 ≤ p)
    {k : Type u} [Field k] [CharP k p] [Fintype k]
    (hperf : Function.Surjective (frobenius k p)) (ι : k →+* OFlat (p := p))
    {Γ : Type w} [Group Γ] (ψ : Γ →* Gp p) (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (hψ_K0 : ∀ g : Gp p, (∀ x : k, g • ι x = ι x) → g ∈ Set.range ψ)
    {M : FLModule.{u, u} (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p}
    (hM : FLModule.HasPrimitiveCyclicDevissage (p := p) hperf M)
    (W : AddSubgroup (TcrisHom M (AcrisModUnramTarget (p := p) ι 1 ψ hfix)))
    (hW_gal : ∀ (g : Γ) (t : TcrisHom M (AcrisModUnramTarget (p := p) ι 1 ψ hfix)),
      t ∈ W → TcrisHom.galAction M (AcrisModUnramTarget (p := p) ι 1 ψ hfix) g t ∈ W) :
    let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
    ∃ K : FLModule.StrictSubmodule M,
      (TcrisHom.map P K.mkQHom).range = W ∧
      FLModule.HasPrimitiveCyclicDevissage (p := p) hperf K.toFLModule ∧
      FLModule.HasPrimitiveCyclicDevissage (p := p) hperf K.quotientFL ∧
      Nonempty (TcrisHom K.quotientFL P ≃+ W) ∧
      Nonempty ((TcrisHom M P ⧸ W) ≃+ TcrisHom K.toFLModule P) :=
  TcrisHom.subquotient_closure_of_primitiveCyclicDevissage_finite (p := p) hp5 hperf ι ψ hfix
    hψ_K0
    (fun r₁ hr₁ u₁ _ hd₂ r₂ hr₂ hprim₂ u₂ =>
      TcrisHom.unram_ext1Injective_RC_finite (p := p) hp5 hperf ι ψ hfix hψ_K0
        r₁ hr₁ u₁ hd₂ r₂ hr₂ hprim₂ u₂)
    (fun _ hd₁ r₁ hr₁ hprim₁ u₁ r₂ hr₂ u₂ =>
      TcrisHom.unram_ext1Injective_CR_finite (p := p) hp5 hperf ι ψ hfix hψ_K0
        hd₁ r₁ hr₁ hprim₁ u₁ r₂ hr₂ u₂)
    (TcrisHom.unram_ext1Injective_CC_family_finite hp5 hperf ι ψ hfix hψ_K0) hM W hW_gal

end New.Congruences.FontaineLaffaille
