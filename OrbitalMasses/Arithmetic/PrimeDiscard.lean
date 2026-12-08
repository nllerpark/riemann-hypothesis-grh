-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
/-
Adapted material and project-specific additions.
Upstream proof: Levent Alpöge. Readable edition: Copyright 2026 Anthropic, PBC.
Modifications and original contributions: Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
Source details and retained third-party credits: FILE_PROVENANCE_MANIFEST.tsv and ATTRIBUTION.md.
-/
import OrbitalMasses.Nonvanishing.ArithmeticEndpoints

noncomputable section
namespace TrackA43.PrimeDiscard
open New Nat Finset Filter MeasureTheory Real NumberTheorySymbols jacobiSym
open ArithmeticFunction DirichletCharacter Complex Moebius ZMod LSeries
open scoped Classical Asymptotics

/-- Unsigned one-channel Gaussian integral on the visible scale. -/
def J (j : Fin 2) (c : ℕ → ℂ) (T : ℝ) : ℝ :=
  ∫ u : ℝ in Set.Ioi T⁻¹, ‖thetaSeries j c u‖ / u

def SharpForcing (σ H η : ℝ) : Prop :=
  ∀ {M : ℕ} [NeZero M] (ψ : DirichletCharacter ℂ M), ψ.IsPrimitive →
    ∃ j : Fin 2, ∀ᶠ T : ℝ in atTop, ∃ α : Fin 3 → ℕ → ℂ,
      (∀ i n, ‖α i n‖ ≤ 1) ∧ ∀ d : Nat.Primes, d.val % 8 = 7 → M.Coprime d.val →
      (M : ℝ)*d.val ≤ T^2 → IsPrimeWithTwistZero ψ σ H d.val →
      T^(2*η) < ∑ i, J j (fun n ↦ α i n * (quadTwist ψ d.val) n) T

def PrimitiveCount (σ H η : ℝ) : Prop :=
  ∀ {M : ℕ} [NeZero M] (ψ : DirichletCharacter ℂ M), ψ.IsPrimitive →
    ∃ C : ℝ, ∀ᶠ T : ℝ in atTop,
      (#{d ∈ Ioc 0 ⌊T^2⌋₊ | d % 8 = 7 ∧ M.Coprime d ∧ (M:ℝ)*d ≤ T^2 ∧
        IsPrimeWithTwistZero ψ σ H d} : ℝ) ≤ C*T^(2-η)


/-- Finite union over base characters and imprimitive Euler-factor descent.
This is the counting argument of QuadraticTwist.lean with its analytic
input exposed and its strip and saving independent. -/
theorem progression_count {σ H η : ℝ} (hσ : 0<σ) (count : PrimitiveCount σ H η)
    {N : ℕ} [NeZero N] {a : ZMod N}
    (h_class : ∀ d : ℕ, d.Prime → (d : ZMod N) = a → d%8=7 ∧ N.Coprime d) :
    (fun X : ℕ ↦ (#{d ∈ Ioc 0 X | IsBadPrime a σ H d} : ℝ)) =O[atTop]
      fun X : ℕ ↦ (X:ℝ)^(1-η/2) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have h_exists (ξ : DirichletCharacter ℂ N) :
      ∃ (M : ℕ) (hMN : M ∣ N) (ψ : DirichletCharacter ℂ M),
        NeZero M ∧ ψ.IsPrimitive ∧ changeLevel hMN ψ = ξ :=
    exists_isPrimitive_changeLevel_eq ξ
  choose M hMN ψ hM hψ h_induced using h_exists
  let S (ξ : DirichletCharacter ℂ N) (T : ℝ) : Finset ℕ :=
    {d ∈ Ioc 0 ⌊T ^ 2⌋₊ | d % 8 = 7 ∧ (M ξ).Coprime d ∧ M ξ * d ≤ T ^ 2 ∧
      IsPrimeWithTwistZero (ψ ξ) σ H d}
  have h_card (ξ : DirichletCharacter ℂ N) :
      ∃ C : ℝ, ∀ᶠ T : ℝ in atTop, #(S ξ T) ≤ C * T ^ (2 - η) :=
    count (ψ ξ) (hψ ξ)
  choose C hC using h_card
  have h_tendsto : Tendsto (fun X : ℕ ↦ √(N * X)) atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hN)
  refine .of_bound ((∑ ξ, C ξ) * N ^ (1 - η / 2)) ?_
  -- The bounds for all `ξ` hold at `T = √(N X)` once `X` is large.
  filter_upwards [h_tendsto.eventually (eventually_all.2 hC)] with X hX
  set T : ℝ := √(N * X)
  have hT : T ^ 2 = N * X := sq_sqrt (by positivity)
  have h_pow : T ^ (2 - η) = N ^ (1 - η / 2) * X ^ (1 - η / 2) := by
    rw [← mul_rpow hN.le X.cast_nonneg, ← hT, ← rpow_natCast_mul (sqrt_nonneg _), Nat.cast_ofNat,
      mul_one_sub, mul_div_cancel₀ η two_ne_zero]
  suffices h_subset : {d ∈ Ioc 0 X | IsBadPrime a σ H d} ⊆ univ.biUnion (S · T) by
    rw [Real.norm_natCast, norm_of_nonneg (by positivity), mul_assoc, ← h_pow, sum_mul]
    calc (#{d ∈ Ioc 0 X | IsBadPrime a σ H d} : ℝ)
      _ ≤ ∑ ξ, (#(S ξ T) : ℝ) := mod_cast (card_le_card h_subset).trans card_biUnion_le
      _ ≤ ∑ ξ, C ξ * T ^ (2 - η) := sum_le_sum fun ξ _ ↦ hX ξ
  intro d hd
  obtain ⟨hd_mem, hd_class, ξ, h_twist⟩ := mem_filter.1 hd
  have hd_prime : Fact d.Prime := h_twist.prime
  obtain ⟨s, h_re, h_im, h_zero⟩ := h_twist.exists_zero
  obtain ⟨hd_pos, hd_le⟩ := mem_Ioc.1 hd_mem
  obtain ⟨h8, h_coprime⟩ := h_class d hd_prime.out hd_class
  have h_coprime' : (M ξ).Coprime d := h_coprime.of_dvd_left (hMN ξ)
  have h_cond : M ξ * d ≤ N * X := Nat.mul_le_mul (le_of_dvd (NeZero.pos N) (hMN ξ)) hd_le
  -- The `L`-functions of the two twists differ by Euler factors, which do not vanish at `s`.
  have h_level : quadTwist ξ d =
      (quadTwist (ψ ξ) d).changeLevel (Nat.mul_dvd_mul_right (hMN ξ) d) := by
    conv_lhs => rw [← h_induced ξ]
    simp [quadTwist, ← changeLevel_trans]
  have h_zero' : (quadTwist (ψ ξ) d).LFunction s = 0 := by
    rw [h_level, LFunction_changeLevel _ _ (.inl (quadTwist_ne_one _ d (by omega) h_coprime'))]
      at h_zero
    exact (mul_eq_zero.1 h_zero).resolve_right (prod_euler_factor_ne_zero _ (by linarith))
  have h_cond' : (M ξ : ℝ) * d ≤ T ^ 2 :=
    (mod_cast h_cond : (M ξ : ℝ) * d ≤ N * X).trans hT.ge
  refine mem_biUnion.2 ⟨ξ, mem_univ ξ, mem_filter.2 ⟨mem_Ioc.2 ⟨hd_pos, ?_⟩,
    h8, h_coprime', h_cond', ⟨s, h_re, h_im, h_zero'⟩⟩⟩
  rw [hT, ← Nat.cast_mul, floor_natCast]
  exact (Nat.le_mul_of_pos_left d (NeZero.pos _)).trans h_cond
open TrackA34 TrackA36.Density

theorem portfolio {σ H η β : ℝ} (hσ : 0<σ) (hη : 0<η) (hη' : η<1)
    (count : PrimitiveCount σ H η) {q : ℕ} [NeZero q] (hq : 18480 ∣ q) {ρ : ℂ}
    (hβ : σ ≤ β) (hρ : β < ρ.re) (hH : |ρ.im| ≤ H) : TrackA31.HasSeparatingPortfolio q β ρ := by
  let a := q/2-1
  have hq0 := NeZero.pos q
  obtain ⟨k,hk⟩ := hq
  have hapos : a+1 = 9240*k := by dsimp [a]; omega
  have hcop : a.Coprime q := by
    have ht : a.Coprime 2 := (Nat.odd_iff.2 (by omega)).coprime_two_right
    rw [show q = 2*(a+1) by omega]; exact ht.mul_right (by simp)
  have hclass (d : ℕ) (_ : d.Prime) (h : (d : ZMod q) = a) : d % 8 = 7 ∧ q.Coprime d := by
    have hda := (ZMod.natCast_eq_natCast_iff d a q).1 h
    have h8 : 8 ∣ q := by omega
    have heq : d % 8 = a % 8 := hda.of_dvd h8
    exact ⟨heq.trans (by omega), Coprime.symm (hda.gcd_eq.trans hcop)⟩
  apply portfolio_of_sublinear_discard (show 18480 ∣ q from ⟨k,hk⟩) hβ hρ hH
    (show 0 ≤ 1-η/2 by linarith) (by linarith)
  apply Asymptotics.IsBigO.trans (.of_norm_le fun X ↦ ?_) (progression_count hσ count hclass)
  simp only [Real.norm_natCast,discarded_eq_card]
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (f:=Subtype.val) _ Subtype.val_injective.injOn
  intro d hd
  obtain ⟨hd,hpos⟩ := (@Finset.mem_filter Nat.Primes (fun u ↦ 0 < rectangleIncidences q σ H u) (fun u ↦ Nat.decLt 0 (rectangleIncidences q σ H u)) _ d).mp hd
  let : Fact d.val.Prime := ⟨d.prop⟩
  let : NeZero d.val := ⟨d.prop.ne_zero⟩
  have hmem : d.val ∈ Icc 1 X ∧ (d.val : ZMod q) = (a:ℕ) := by
    obtain ⟨v,hp⟩ := d
    change (⟨v,hp⟩ : {n : ℕ // n.Prime}) ∈ ((Icc 1 X).subtype Nat.Prime).filter
      (fun p ↦ (p.val : ZMod q) = (a:ℕ)) at hd
    simpa only [mem_filter,mem_subtype] using hd
  obtain ⟨ξ,z,hz,hzero⟩ := (incidence_positive_iff d σ H).mp hpos
  have ⟨h8,hcq⟩ := hclass d d.prop hmem.2
  rw [entireL,ite_eq_right (quadTwist_ne_one ξ d.val (by omega) hcq)] at hzero
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨d.prop.pos,(mem_Icc.mp hmem.1).2⟩,
    hmem.2,ξ,⟨z,hz.1.1,abs_le.mpr hz.2,hzero⟩⟩


end TrackA43.PrimeDiscard
