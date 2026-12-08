-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.FourierAnalysis.StructuralActualSiteEnergy
import OrbitalMasses.Determinants.StructuralHookCentralBound
import OrbitalMasses.OrbitalGeometry.MirabolicIndexCard

/-! Independent finite arithmetic supplier for the actual recovered A31 site.
This composes the original primitive phase, explicit finite Fourier recursion,
counting-measure normalization, exact finite orders, and residue cardinality. -/
noncomputable section
namespace New.Filling
open NumberField Matrix Floors A32.StructuralCharacters A32.StructuralAffine
open A32.AnalyticConjugacyTransfer A32.AnalyticCoinducedCharacter
open scoped Classical
attribute [local instance low] Fintype.ofFinite
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

/-- The actual local central character energy is independently bounded, with no
finite character estimate, End count, or arithmetic supplier as a hypothesis. -/
theorem a32_siteOffEnergy_le_mirabolic (i : Fin 2) (w : S.chosenPlaces i) :
    S.siteOffEnergy i w ≤ 4*((S.levelPrime i : ℝ)⁻¹)^(𝔰.k+1) := by
  have hh : 1 ≤ 𝔰.ϱ := by have h := S.ten_pow_five_le_varrho; omega
  obtain ⟨ψ,hψ,henergy⟩ := S.exists_a32ActualHookEnergy i w
  have hb := orderedHookCentralEnergy_le (κ := 𝔰.κ) 𝔰.ϱ hh ψ hψ
    (S.a32RightCoefficient (K := ResField w.val)) (S.a32RightCoefficient_ne_zero i w)
  change countingEnergy (fullAverage (characterZeroExtension
    (New.unitriangular (leftBlockLevel (n := 𝔰.ϱ) (hookBaseLevel (κ := 𝔰.κ) (h := 𝔰.ϱ)))
      (ResField w.val)) (S.a32OrderedHookCharacter ψ))) ≤ _ at hb
  rw [← henergy,div_mul_eq_mul_div] at hb
  have hr := A32.MirabolicIndexCard.actual_hook_ratio (K := ResField w.val) 𝔰 hh
  rw [← Nat.card_eq_fintype_card,S.card_resField_eq_levelPrime] at hr
  linarith

end New.Filling
