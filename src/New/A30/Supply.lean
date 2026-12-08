-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import New.A30.Residual
import New.A30.SourceIdentity

/-! Coupled arithmetic inputs on the original eventual trajectories. -/
noncomputable section
namespace New
open Finset Real Filter Module
open scoped Classical
attribute [local instance low] Fintype.ofFinite


/-- The normalized bad trace on the original Bessel source at each single prime. -/
def Data.LocalTracePrice {P : Parameters} (D : Data P) : Prop :=
  ∀ i : Fin 2, (∑ s, (1-D.goodIdempotentAbove i).coeff s * LinearMap.trace ℂ _
      (D.filling.besselTranslate (Pi.mulSingle i s))).re ≤
      ((D.b^8)⁻¹ / 2) * D.filling.sourceDim

end New
