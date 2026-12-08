-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.FourierAnalysis.AnalyticCoinducedEnergy

/-! Exact ambient counting measure for the mirabolic energy calculation.
Zero extension contributes no extra ambient/subgroup index. -/
noncomputable section
namespace A32.AnalyticAmbientInducedEnergy
open A32.AnalyticFourierInducedSupport A32.AnalyticCoinducedCharacter
open A32.AnalyticCoinducedEnergy A32.AnalyticConjugacyTransfer A32.StructuralFinite
open scoped BigOperators Classical
variable {G : Type*} [Group G] [Fintype G] (P : Subgroup G)

omit [Fintype G] in
/-- Conjugation by P preserves exactly P and its complement. -/
theorem conjugate_mem_iff (p : P) (x : G) :
    p.val*x*p.val⁻¹ ∈ P ↔ x ∈ P := by
  constructor
  · intro h
    have hm := P.mul_mem (P.mul_mem (P.inv_mem p.property) h) p.property
    have he : p.val⁻¹*(p.val*x*p.val⁻¹)*p.val=x := by group
    exact he ▸ hm
  · intro h
    exact P.mul_mem (P.mul_mem p.property h) (P.inv_mem p.property)

/-- Actual ambient P-conjugation average of a zero extension is precisely the
zero extension of the full P-conjugation average. -/
theorem average_zeroExtension (f : P → ℂ) :
    conjugacyAverage P (zeroExtension P f) = zeroExtension P (fullAverage f) := by
  funext x
  by_cases hx : x ∈ P
  · unfold conjugacyAverage zeroExtension fullAverage
    rw [dite_eq_left hx]
    congr 1
    apply Finset.sum_congr rfl
    intro p _
    rw [dite_eq_left ((conjugate_mem_iff P p x).2 hx)]
    rfl
  · have hn (p : P) : p.val*x*p.val⁻¹ ∉ P :=
      fun h => hx ((conjugate_mem_iff P p x).1 h)
    simp [conjugacyAverage,zeroExtension,hx,hn]

/-- Zero extension preserves UNNORMALIZED counting energy exactly. -/
theorem energy_zeroExtension (f : P → ℂ) :
    countingEnergy (zeroExtension P f) = countingEnergy f := by
  have h := Fintype.sum_subtype_add_sum_subtype (fun x : G => x ∈ P)
    (fun x => ‖zeroExtension P f x‖^2)
  have hz : (∑ x : {x : G // x ∉ P}, ‖zeroExtension P f x.val‖^2) = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    simp [zeroExtension,x.property]
  rw [hz,add_zero] at h
  simpa [countingEnergy,zeroExtension] using h.symm

/-- Exact mirabolic energy in the ORIGINAL ambient group. The factor is
|U|^2/|P|, not |U|^2/|G|; no ambient/subgroup normalization is suppressed. -/
theorem ambient_countingEnergy_character (U : Subgroup P) (χ : U →* ℂˣ) :
    countingEnergy (conjugacyAverage P (zeroExtension P (characterZeroExtension U χ))) =
      (Fintype.card U : ℝ)^2/(Fintype.card P : ℝ) * Module.finrank ℂ
        ((Representation.coind U.subtype (scalarRepresentation χ)).IntertwiningMap
          (Representation.coind U.subtype (scalarRepresentation χ))) := by
  rw [average_zeroExtension,energy_zeroExtension,countingEnergy_character]

/-- The central energy in G is bounded by the exact actual P-endomorphism count. -/
theorem ambient_central_energy_le (U : Subgroup P) (χ : U →* ℂˣ) :
    countingEnergy (fullAverage (zeroExtension P (characterZeroExtension U χ))) ≤
      (Fintype.card U : ℝ)^2/(Fintype.card P : ℝ) * Module.finrank ℂ
        ((Representation.coind U.subtype (scalarRepresentation χ)).IntertwiningMap
          (Representation.coind U.subtype (scalarRepresentation χ))) := by
  rw [← ambient_countingEnergy_character P U χ]
  exact full_energy_le_subgroup P _

end A32.AnalyticAmbientInducedEnergy
