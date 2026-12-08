-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import New.A30.Arithmetic
import New.A30.ConductorCut
import New.Main

/-! A30 arithmetic on the sharp A29 logarithmic selection and determinant path. -/

noncomputable section
namespace TrackA30.Sharp
open New Finset Filter Module Real Submodule

/-- These four A29 analytic transfers are private in the frozen source. Resolve their actual
kernel names to reuse their proof terms without copying the arguments. -/
local macro "a29Transfer%" n:ident : term =>
  pure <| Lean.mkIdent (Lean.mkPrivateNameCore `New.Reduction.OneSidedBound n.getId)

theorem selectedFamily_of_five {P : Parameters} (D : Data P) (raw : D.RawSupply (5 / D.b^4)) :
    ∃ t : Finset D.chosenGL,
      (#t * finrank ℂ D.ramifiedSourceForms : ℝ) ≤ D.targetDim * (66 * D.logX) ∧
      (1-(D.x^63)⁻¹)*D.targetDim ≤ finrank ℂ ↥(⨆ g ∈ t, (D.normalizedPoincare g).range) := by
  classical
  letI := Fintype.ofFinite D.chosenGL
  have h : 5 / D.b^4 ≤ (D.x^63)⁻¹/4 := D.le_of_hasLogBound
  refine D.exists_logarithmic_family_of_raw (raw.1.mono h) (raw.2.trans ?_)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
    (by positivity)

theorem determinant_of_five {P : Parameters} (D : Data P) (raw : D.RawSupply (5/D.b^4)) :
    D.m * D.totalRemainder ≤ (2000001/1000000:ℝ)*(D.f*D.a*D.logB^4) :=
  star_inequality_of_logarithmic_family D (selectedFamily_of_five D raw)

/-- Integer and continuum bounds at independently chosen weight and support exponents. -/
theorem primeRemainder_of_five (raw : ∀ (P : Parameters) (D : Data P), D.RawSupply (5/D.b^4))
    (P : Parameters) {ε δ : ℝ} (hδ : 0 < δ) (hδε : δ ≤ ε) (hε : ε < 1/100) :
    ∀ᶠ y : ℝ in atTop, primeRemainder P.d P.q₀ y ≤
      ((401/200:ℝ)*P.q₀.totient)*y^(-1/2+4*ε+δ) := by
  have grid : ∀ᶠ x : ℕ in atTop, primeRemainder P.d P.q₀ x ≤
      ((20001/10000:ℝ)*P.q₀.totient+2)*(x:ℝ)^(-1/2+4*ε+δ) := by
    apply (a29Transfer% New.integer_bound_of_cost) P (C:=2000001/1000000)
      (by norm_num) (by norm_num) _ hδ hδε hε
    filter_upwards [eventually_exists_separate_sparse_data P hδ hδε hε] with x ⟨D,hx,hL,hm,hX,hu⟩
    exact ⟨D,hx,hL,hm,hX,hu,determinant_of_five D (raw P D)⟩
  have continuum := (a29Transfer% New.real_bound_of_integer) P (S:=10001/5000)
    (by norm_num) (by norm_num) grid hδ hδε hε
  have hφ : Nat.totient 18480 = 3840 := by
    rw [show (18480:ℕ) = 16*3*5*7*11 by decide,
      Nat.totient_mul (m:=16*3*5*7) (n:=11) (by decide),
      Nat.totient_mul (m:=16*3*5) (n:=7) (by decide),
      Nat.totient_mul (m:=16*3) (n:=5) (by decide),
      Nat.totient_mul (m:=16) (n:=3) (by decide)]
    decide
  have hd := Nat.le_of_dvd (Nat.totient_pos.mpr (NeZero.pos P.q₀)) (Nat.totient_dvd_of_dvd P.dvd_q₀)
  rw [hφ] at hd
  have hq : (3840:ℝ) ≤ P.q₀.totient := by exact_mod_cast hd
  filter_upwards [continuum,eventually_ge_atTop (0:ℝ)] with y h hy
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith only [hq]) (rpow_nonneg hy _))

end TrackA30.Sharp
