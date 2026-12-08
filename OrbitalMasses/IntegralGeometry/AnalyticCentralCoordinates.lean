-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.FourierAnalysis.AnalyticCoinducedEnergy
import OrbitalMasses.IntegralGeometry.AnalyticCoinductionTransport

/-! Exact coordinate invariance of finite central counting energy.
These are identities for actual functions, including the original characters
extended by zero; no arithmetic bound or orthogonal-projection axiom is used. -/
noncomputable section
namespace A32.AnalyticCentralCoordinates
open A32.AnalyticConjugacyTransfer A32.AnalyticCoinducedCharacter
open A32.AnalyticCoinductionTransport
open scoped BigOperators Classical

section Conjugation
variable {G : Type*} [Group G] [Fintype G]

/-- Inner conjugation of the input function leaves the actual central average
unchanged, by exact reindexing of the averaging variable. -/
theorem fullAverage_conjugate (a : G) (f : G → ℂ) :
    fullAverage (fun x => f (a*x*a⁻¹)) = fullAverage f := by
  funext x
  unfold fullAverage
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft a) _ _ ?_
  intro g
  change f (a*(g*x*g⁻¹)*a⁻¹) = f ((a*g)*x*(a*g)⁻¹)
  congr 1
  group

/-- Exact conjugation invariance of UNNORMALIZED central counting energy. -/
theorem centralEnergy_conjugate (a : G) (f : G → ℂ) :
    countingEnergy (fullAverage (fun x => f (a*x*a⁻¹))) =
      countingEnergy (fullAverage f) := by rw [fullAverage_conjugate]

end Conjugation

section GroupCoordinates
variable {G G' : Type*} [Group G] [Group G'] [Fintype G] [Fintype G'] (e : G ≃* G')

/-- Actual probability-normalized conjugation averages commute with group
coordinates; cardinal equality is proved from the exhibited bijection. -/
theorem fullAverage_mulEquiv (f : G' → ℂ) :
    fullAverage (fun x => f (e x)) = fun x => fullAverage f (e x) := by
  have hc := Fintype.card_congr e.toEquiv
  funext x
  unfold fullAverage
  rw [hc]
  congr 1
  refine Fintype.sum_equiv e.toEquiv _ _ ?_
  intro g
  simp

/-- Counting energy, with no volume rescaling, is invariant under actual group coordinates. -/
theorem countingEnergy_mulEquiv (f : G' → ℂ) :
    countingEnergy (fun x => f (e x)) = countingEnergy f := by
  unfold countingEnergy
  exact Fintype.sum_equiv e.toEquiv _ _ (fun _ => rfl)

/-- Exact central-energy transport across actual coordinate group isomorphisms. -/
theorem centralEnergy_mulEquiv (f : G' → ℂ) :
    countingEnergy (fullAverage (fun x => f (e x))) = countingEnergy (fullAverage f) := by
  rw [fullAverage_mulEquiv,countingEnergy_mulEquiv]

omit [Fintype G] [Fintype G'] in
/-- The pulled-back ORIGINAL character and subgroup have exactly the pulled-back
zero extension; support and phase are both retained. -/
theorem characterZeroExtension_pullback (U : Subgroup G') (χ : U →* ℂˣ) :
    characterZeroExtension (U.comap e.toMonoidHom) (pullbackCharacter e U χ) =
      fun x => characterZeroExtension U χ (e x) := by
  funext x
  by_cases hx : e x ∈ U
  · have hx' : x ∈ U.comap e.toMonoidHom := hx
    simp only [characterZeroExtension,dite_eq_left hx,dite_eq_left hx']
    rfl
  · simp [characterZeroExtension,Subgroup.mem_comap,hx]


end GroupCoordinates
end A32.AnalyticCentralCoordinates
