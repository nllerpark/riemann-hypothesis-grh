-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import Mathlib.RingTheory.Ideal.Operations
import Lib.General.Algebra.SharpMinors
import New.Spanning.RemainingTerms.Size

/-! Actual paired-direction prefix ranks force a discriminant gain.
The weighted decay substitution keeps every source hypothesis and prefactor. -/
noncomputable section
open scoped Classical
namespace New.Filling
open Matrix NumberField
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

def a32PrefixFixedRank {l : ℕ} (s : S.ResidueGL)
    (p : (Σ i : Fin 2,S.chosenPlaces i) × Bool)
    (P : (Fin l → ResField p.1.snd.val) →ₗ[ResField p.1.snd.val]
      (Fin 𝔰.n → ResField p.1.snd.val)) : ℕ :=
  Module.finrank (ResField p.1.snd.val) (LinearMap.ker
    ((frameImage (S.actionAt s p)).mulVecLin.comp P-
      (frameImage (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (ResField p.1.snd.val))).mulVecLin.comp P))

end New.Filling
