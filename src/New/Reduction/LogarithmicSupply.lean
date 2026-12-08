-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import New.Reduction.OneSidedBound

noncomputable section
namespace New
open Real Finset Filter Module

/-- The two genuine full-source inequalities on the same admissible datum. -/
def Data.RawSupply {P : Parameters} (D : Data P) (e : ℝ) : Prop :=
  letI := Fintype.ofFinite D.chosenGL
  IsNearIsometry ((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀ ∘ₗ D.scaledPoincare) e ∧
    D.targetDim * ∑ g : D.chosenGL,
      hilbertSchmidtNorm (D.scaledPoincare.adjoint ∘ₗ D.principalRep (D.spaceY 0) g ∘ₗ
          D.scaledPoincare)^2 ≤ Fintype.card D.chosenGL * ((1+e)*D.filling.sourceDim^2)

end New
