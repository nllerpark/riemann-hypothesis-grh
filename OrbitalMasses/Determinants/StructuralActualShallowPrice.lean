-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Determinants.StructuralActualShallowWeight

/-! The original incidence prefactor cancels precisely against the q^l average. -/
noncomputable section
namespace New.Filling
open NumberField Matrix Finset Fintype
open scoped Classical BigOperators
attribute [local instance low] Fintype.ofFinite
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

def a32ActualShallowWeight (w : S.chosenPlaces 0) (l : Fin 𝔰.n) (s : S.ResidueGL) : ℝ :=
  (Real.sqrt ((S.levelPrime 0 : ℝ)^𝔰.r)/(S.levelPrime 0)) *
    (((S.levelPrime 0 : ℝ)^(S.a32MinorDirectionRank w l false s) +
      (S.levelPrime 0 : ℝ)^(S.a32MinorDirectionRank w l true s) - 2)/2)

/-- Exact original two-direction shallow incidence price, for arbitrary real
weights. No uniform fixer-price estimate or amplitude hypothesis is supplied. -/
theorem a32_actual_shallow_price_eq (w : S.chosenPlaces 0) (l : Fin 𝔰.n)
    (Θ : S.ResidueGL → ℝ) :
    ((S.levelPrime 0 : ℝ)^l.val * Real.sqrt ((S.levelPrime 0 : ℝ)^𝔰.r)/(S.levelPrime 0)) *
      ((S.a32ShallowDirectionAverage w l false Θ+S.a32ShallowDirectionAverage w l true Θ)/2) =
      ∑ s : S.ResidueGL, S.a32ActualShallowWeight w l s * Θ s := by
  rw [S.a32_shallow_direction_average_eq,S.a32_shallow_direction_average_eq,← add_div,
    ← Finset.sum_add_distrib]
  have hq : (S.levelPrime 0 : ℝ) ≠ 0 := by exact_mod_cast (S.levelPrime_prime_and_ne 0).1.ne_zero
  have hp : (S.levelPrime 0 : ℝ)^l.val ≠ 0 := pow_ne_zero _ hq
  rw [div_div]
  simp only [div_eq_mul_inv]
  rw [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  unfold a32ActualShallowWeight
  field_simp [hq,hp]
  ring

/-- Nonnegativity is a consequence of the exact kernel ranks, not an assumed
weighted-incidence inequality. -/
theorem a32ActualShallowWeight_nonneg (w : S.chosenPlaces 0) (l : Fin 𝔰.n)
    (s : S.ResidueGL) : 0 ≤ S.a32ActualShallowWeight w l s := by
  have hq : (1 : ℝ) ≤ S.levelPrime 0 := by
    exact_mod_cast (S.levelPrime_prime_and_ne 0).1.one_le
  have hf := one_le_pow₀ hq (n := S.a32MinorDirectionRank w l false s)
  have ht := one_le_pow₀ hq (n := S.a32MinorDirectionRank w l true s)
  unfold a32ActualShallowWeight
  apply mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (zero_le_one.trans hq))
  apply div_nonneg _ (by norm_num)
  linarith

end New.Filling
