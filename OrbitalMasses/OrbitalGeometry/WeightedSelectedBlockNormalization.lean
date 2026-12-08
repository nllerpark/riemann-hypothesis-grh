-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Determinants.WeightedBlockNormalization
import OrbitalMasses.OrbitalGeometry.WeightedActualSupport

/-! Actual selected-site remainder is controlled by the exact canonical
remaining-term block energy. The estimate of that energy remains open. -/
noncomputable section
open scoped Classical BigOperators
namespace New.Filling
open Matrix InnerProductSpace
attribute [local instance low] Fintype.ofFinite
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)
  [S.IsAdmissible] [HasPrimitiveRoot5040 E]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] {ρ : Representation ℂ S.ResidueGL V}
  {P : EuclideanSpace ℂ (S.Classes × S.BesselCoord) →ₗ[ℂ] V}


end New.Filling
namespace New.Data
open Matrix InnerProductSpace
variable {P : Parameters} (D : Data P)

/-- Specialization to the actual constructed scaled Poincare map. -/
theorem a32_scaledPoincare_canonical_remainder_eq :
    (∑ s : D.filling.ResidueGL,
      (∑ l : Fin D.shape.n,∑ w : D.filling.chosenPlaces 0,
        D.filling.a32ActualShallowWeight w l s)*
      hilbertSchmidtNorm (D.scaledPoincare.adjoint ∘ₗ D.levelRepresentation s ∘ₗ
        D.scaledPoincare-D.filling.besselTranslate s)^2) =
      D.filling.a32WeightedSecondMoment
        (fun s => ∑ l : Fin D.shape.n,∑ w : D.filling.chosenPlaces 0,
          D.filling.a32ActualShallowWeight w l s)
        (D.filling.amplitudeSum .full D.filling.remainingTerms) Set.univ :=
  D.hasAmplitudeBlocks_scaledPoincare.a32_canonical_remainder_eq_remaining_blocks D.filling

end New.Data
