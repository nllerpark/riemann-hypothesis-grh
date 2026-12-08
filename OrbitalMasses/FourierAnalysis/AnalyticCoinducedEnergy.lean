-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Arithmetic.AnalyticCoinducedCharacter
import OrbitalMasses.IntegralGeometry.AnalyticConjugacyTransfer

/-! Exact finite counting-energy normalization for an actual coinduced
one-dimensional character. All group and subgroup cardinalities are explicit. -/
noncomputable section
namespace A32.AnalyticCoinducedEnergy
open A32.AnalyticFourierInducedSupport A32.AnalyticCoinducedCharacter
open A32.AnalyticConjugacyTransfer A32.StructuralFinite
open scoped BigOperators Classical
variable {G : Type*} [Group G] [Fintype G] (U : Subgroup G) (χ : U →* ℂˣ)

/-- Finite order makes the actual complex scalar character unitary. -/
theorem scalar_character_norm (u : U) : ‖(χ u : ℂ)‖ = 1 :=
  (((Units.coeHom ℂ).comp χ).isOfFinOrder (isOfFinOrder_of_finite u)).norm_eq_one

/-- Inversion of the actual zero-extended character is complex conjugation. -/
theorem zero_character_inv (x : G) :
    characterZeroExtension U χ x⁻¹ = star (characterZeroExtension U χ x) := by
  by_cases hx : x ∈ U
  · have hi := U.inv_mem hx
    change (if h : x⁻¹ ∈ U then (χ ⟨x⁻¹,h⟩ : ℂ) else 0) = _
    rw [dite_eq_left hi]
    have he : (⟨x⁻¹,hi⟩ : U) = (⟨x,hx⟩ : U)⁻¹ := rfl
    rw [he,map_inv,Units.val_inv_eq_inv_val,Complex.inv_eq_conj (scalar_character_norm U χ _)]
    simp [characterZeroExtension,hx]
  · have hi : x⁻¹ ∉ U := by simpa using hx
    simp [characterZeroExtension,hx,hi]

/-- The actual induced character also satisfies inversion-conjugation, derived
from its proved finite character sum. -/
theorem coind_character_inv (g : G) :
    (Representation.coind U.subtype (scalarRepresentation χ)).character g⁻¹ =
      star ((Representation.coind U.subtype (scalarRepresentation χ)).character g) := by
  simp only [coind_character_formula,star_mul,star_inv₀,star_natCast,star_sum]
  conv_rhs => rw [mul_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  have he : x*g⁻¹*x⁻¹=(x*g*x⁻¹)⁻¹ := by group
  rw [he,zero_character_inv]

/-- Exact group-average/induced-character normalization. -/
theorem fullAverage_character (g : G) :
    fullAverage (characterZeroExtension U χ) g =
      ((Fintype.card U : ℂ)/(Fintype.card G : ℂ)) *
        (Representation.coind U.subtype (scalarRepresentation χ)).character g := by
  have hu : (Fintype.card U : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [fullAverage,coind_character_formula]
  field_simp

/-- Exact character norm from Mathlib's proved finite character inner-product
theorem, applied to the actual coinduced representation. -/
theorem coind_character_norm_sum :
    (∑ g : G, ‖(Representation.coind U.subtype (scalarRepresentation χ)).character g‖^2) =
      (Fintype.card G : ℝ) * Module.finrank ℂ
        ((Representation.coind U.subtype (scalarRepresentation χ)).IntertwiningMap
          (Representation.coind U.subtype (scalarRepresentation χ))) := by
  have hg : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  let : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (by
    simpa only [Nat.card_eq_fintype_card] using hg)
  have h := Representation.card_inv_mul_sum_char_mul_char_eq_finrank
    (Representation.coind U.subtype (scalarRepresentation χ))
    (Representation.coind U.subtype (scalarRepresentation χ))
  simp only [Nat.card_eq_fintype_card,coind_character_inv] at h
  have hm : ∀ z : ℂ, z*star z = (‖z‖:ℂ)^2 := fun z => Complex.mul_conj' z
  simp_rw [hm] at h
  have hr : (Fintype.card G : ℝ)⁻¹ *
      (∑ g : G, ‖(Representation.coind U.subtype (scalarRepresentation χ)).character g‖^2) =
      Module.finrank ℂ ((Representation.coind U.subtype (scalarRepresentation χ)).IntertwiningMap
        (Representation.coind U.subtype (scalarRepresentation χ))) := by
    apply Complex.ofReal_injective
    push_cast
    exact h
  have hgR : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  calc
    _ = (Fintype.card G : ℝ)*((Fintype.card G : ℝ)⁻¹ *
      ∑ g : G, ‖(Representation.coind U.subtype (scalarRepresentation χ)).character g‖^2) := by field_simp
    _ = _ := by rw [hr]

/-- The exact finite energy-to-endomorphism bridge, in UNNORMALIZED counting
L2: |U|^2/|G|, with the original χ and the actual coinduced function model. -/
theorem countingEnergy_character :
    countingEnergy (fullAverage (characterZeroExtension U χ)) =
      (Fintype.card U : ℝ)^2/(Fintype.card G : ℝ) * Module.finrank ℂ
        ((Representation.coind U.subtype (scalarRepresentation χ)).IntertwiningMap
          (Representation.coind U.subtype (scalarRepresentation χ))) := by
  have hg : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold countingEnergy
  simp_rw [fullAverage_character,norm_mul,norm_div,norm_natCast,mul_pow]
  rw [← Finset.mul_sum,coind_character_norm_sum]
  field_simp

end A32.AnalyticCoinducedEnergy
