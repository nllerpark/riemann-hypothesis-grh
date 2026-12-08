-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Determinants.WeightedScalarSeparation
import New.Spanning.Unfolding.Setup

noncomputable section
namespace New.Filling
open NumberField Module
attribute [local instance low] Fintype.ofFinite
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}

/-- The actual level primes exceed the field degree plus one. -/
theorem a32_degree_lt_levelPrime_sub_one (i : Fin 2) :
    Module.finrank ℚ E < S.levelPrime i - 1 := by
  have hf := S.numInfPlaces_le_div
  have hb := S.thousand_le_b
  have hbp : S.b ≤ S.levelPrime i :=
    (show S.b ≤ S.b ^ 10 by
      simpa using pow_le_pow_right₀ S.one_le_b (show 1 ≤ 10 by omega)).trans (S.le_levelPrime i)
  have hcast : ((Module.finrank ℚ E + 1 : ℕ) : ℝ) < S.levelPrime i := by
    rw [finrank_eq_two_mul_card_infinitePlace]
    change ((2 * Fintype.card (InfinitePlace E) + 1 : ℕ) : ℝ) < _
    push_cast
    change (Core.numInfPlaces E : ℝ) ≤ S.b / 1000 at hf
    linarith
  have hn : Module.finrank ℚ E + 1 < S.levelPrime i := by exact_mod_cast hcast
  omega

/-- One chosen residue place suffices to distinguish a norm-one integral scalar
from one. This is stronger than the recovered all-places trace rigidity lemma. -/
theorem a32_eq_one_of_single_reduceAt_scalar_eq_one {ζ : E}
    (hζ : ζ * star ζ = 1) (h_int : (ζ : 𝔸f E) ∈ Ô E) (i : Fin 2)
    (w : S.chosenPlaces i) (hred : New.reduceAt w.1 ⟨ζ, h_int⟩ = 1) : ζ = 1 := by
  let : Fact (S.levelPrime i).Prime := ⟨(S.levelPrime_prime_and_ne i).1⟩
  let : CharP (ResField w.1) (S.levelPrime i) := charP_of_card_eq_prime (by
    rw [← Nat.card_eq_fintype_card, card_ResField, S.chosenPlaces_q i w.1 w.2])
  let z : 𝓞 E := ⟨ζ, algebraMap_mem_Ô.mp h_int⟩
  let red : 𝓞 E →+* ResField w.1 :=
    (New.reduceAt w.1).comp (algebraMap (𝓞 E) (Ô E))
  have hz_fin : algebraMap (𝓞 E) (Ô E) z = ⟨ζ, h_int⟩ := by
    ext v
    rfl
  have hz_red : red z = 1 := by
    change New.reduceAt w.1 (algebraMap (𝓞 E) (Ô E) z) = 1
    rw [hz_fin]
    exact hred
  have hz : z = 1 := A32.WeightedScalarSeparation.cm_norm_one_eq_one_of_single_reduction
    (S.levelPrime i) red hζ hz_red
      (S.a32_degree_lt_levelPrime_sub_one i)
  exact congrArg (fun x : 𝓞 E => (x : E)) hz

end New.Filling
