import GRH

example : ∀ s : ℂ, riemannZeta s = 0 →
    (¬ ∃ n : ℕ, s = -2 * (n + 1)) → s ≠ 1 → s.re = 1 / 2 :=
  OrbitalMasses.riemannHypothesis

example : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2 :=
  OrbitalMasses.generalizedRiemannHypothesis

example : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0 :=
  TrackA43.CoverEndpoint.nonvanishing OrbitalMasses.Nonvanishing.priced_cover

#print OrbitalMasses.riemannHypothesis
#print OrbitalMasses.generalizedRiemannHypothesis
#print RiemannHypothesis
#print DirichletLZerosOnLine
#print axioms OrbitalMasses.generalizedRiemannHypothesis
#print axioms OrbitalMasses.riemannHypothesis

-- The local arithmetic estimates used by the two endpoints.
#check @New.Data.exists_colengthDvd_gaugeLe_compositeLift
#check @New.Data.exists_err_gaugeLe_compositeLift
#check @New.Selmer.normLength_dualDefect_le_of_isSummandClass
#check @New.Selmer.summand_defect_le_at_place

-- Identify the two analytic functions by their pinned Dirichlet series on Re(s) > 1.

example (s : ℂ) (hs : 1 < s.re) :
    riemannZeta s = ∑' n : ℕ, 1 / (n + 1 : ℂ) ^ s :=
  zeta_eq_tsum_one_div_nat_add_one_cpow hs

example (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ) (hs : 1 < s.re) :
    DirichletCharacter.LFunction χ s = LSeries (χ ·) s :=
  DirichletCharacter.LFunction_eq_LSeries χ hs

-- The zero-allowance case of the local estimate (primes ℓ with 2b < ℓ) by the Fontaine–Laffaille
-- argument, and the local lemma whose proof uses it.
#check @New.Congruences.FontaineLaffaille.KummerChart.dualDefect_eq_zero_of_two_mul_lt
#check @New.Selmer.normLength_dualDefect_le_of_noMultipleNear
#print axioms New.Congruences.FontaineLaffaille.KummerChart.dualDefect_eq_zero_of_two_mul_lt
