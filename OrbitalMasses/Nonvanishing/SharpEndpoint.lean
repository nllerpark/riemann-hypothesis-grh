/-
Park Junhu adapted the construction of proof terms from inherited declarations.
Upstream proof: Levent Alpöge. Readable edition: Copyright 2026 Anthropic, PBC.
Modifications and original contributions: Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
Source details and retained third-party credits: FILE_PROVENANCE_MANIFEST.tsv and ATTRIBUTION.md.
-/
import OrbitalMasses.Arithmetic.Rounding

noncomputable section
namespace TrackA37.SharpEndpoint
open New Filter Finset Lean Meta Elab Command

/-- The fixed-trajectory coefficient survives the exact substitution y = exp v. -/
theorem exponential_fixed (raw : Hybrid.Supply) (P : Parameters) {ε δ : ℝ}
    (hδ : 0<δ) (hδε : δ≤ε) (hε : ε<1/100) :
    ∀ᶠ v : ℝ in atTop, primeRemainder P.d P.q₀ v.exp ≤
      ((Rounding.continuum+16/3840)*P.q₀.totient)*Real.exp ((-1/2+4*ε+δ)*v) := by
  have h := Rounding.signed_uniform raw P hδ hδε hε
  filter_upwards [Real.tendsto_exp_atTop.eventually h] with v hv
  simpa only [mul_comm (-1/2+4*ε+δ) v,Real.exp_mul] using hv

/-- The positive exponent gap absorbs the fixed coefficient after the prime and modulus are fixed. -/
theorem exponential (raw : Hybrid.Supply) {q : ℕ} [NeZero q] (hq : 18480 ∣ q) (d : Nat.Primes)
    (hd : d.val ≡ q/2-1 [MOD q]) {β : ℝ} (hβ : 1/2 < β) :
    ∀ᶠ v : ℝ in atTop, primeRemainder d.val q v.exp ≤ Real.exp ((β-1)*v) := by
  let P : Parameters :=
    { q₀ := q, d := d.val, dvd_q₀ := hq, d_prime := d.property,
      q₀_dvd_and_not_dvd := dvd_two_mul_succ_and_not_dvd_succ (NeZero.pos q) (by omega) hd }
  let a := min ((β-1/2)/6) (1/200:ℝ)
  have ha : 0 < a := lt_min (by linarith) (by norm_num)
  have haa : a < 1/100 := (min_le_right _ _).trans_lt (by norm_num)
  have hex : 6*a ≤ β-1/2 := by linarith only [min_le_left ((β-1/2)/6) (1/200:ℝ)]
  have hc : ∀ᶠ y : ℝ in atTop, (Rounding.continuum+16/3840)*q.totient ≤ y^a :=
    (tendsto_rpow_atTop ha).eventually_ge_atTop _
  filter_upwards [exponential_fixed raw P ha le_rfl haa,
    Real.tendsto_exp_atTop.eventually hc, eventually_ge_atTop (0:ℝ)] with v hv hcv hv₀
  have hcoeff : (Rounding.continuum+16/3840)*q.totient ≤ Real.exp (v*a) := by
    rwa [Real.exp_mul]
  calc
    primeRemainder d.val q v.exp ≤ _ := hv
    _ ≤ Real.exp (v*a)*Real.exp ((-1/2+4*a+a)*v) :=
      mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le
    _ = Real.exp ((6*a-1/2)*v) := by rw [←Real.exp_add]; congr 1; ring
    _ ≤ Real.exp ((β-1)*v) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [hex]) hv₀)

/- Reuse the finite-portfolio, Landau and zero-detection proofs at the same
hypotheses. Each new body must contain the updated preceding theorem. -/
run_cmd liftTermElabM do
  let mut prior := `exponential
  for n in [`rigidity,`onePortfolio,`separating,`nonvanishing] do
    let old := `TrackA37.Hybrid ++ n
    let oldParent := `TrackA37.Hybrid ++ prior
    let newParent := `TrackA37.SharpEndpoint ++ prior
    let name := `TrackA37.SharpEndpoint ++ n
    let .thmInfo thm ← getConstInfo old | throwError "Expected theorem {old}"
    let body := thm.value.replace fun
      | .const k us => if k == oldParent then some (.const newParent us) else none
      | _ => none
    if body == thm.value then throwError "Missing preceding theorem {oldParent} in {old}"
    addDecl (.thmDecl {thm with name, value := body, all := [name]})
    prior := n

end TrackA37.SharpEndpoint
