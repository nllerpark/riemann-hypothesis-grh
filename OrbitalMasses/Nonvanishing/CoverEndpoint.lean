-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Arithmetic.PrimeDiscardMean
import OrbitalMasses.FourierAnalysis.GaussianMean
import OrbitalMasses.Arithmetic.SharpForcing
import OrbitalMasses.OrbitalGeometry.AuxiliaryFactors
import OrbitalMasses.OrbitalGeometry.DenominatorCover

noncomputable section
namespace TrackA43.CoverEndpoint
open New

/-- For each original datum all ranks and all frames may use the same single
denominator-clearing set, physical filling, and absolute price. -/
theorem nonvanishing (cover : ∀ (P : Parameters) (D : Data P),
    @Filling.A43Cover.Priced _ _ _ _ _ D.filling
      (TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.instIsAdmissibleEFilling D)) :
    DirichletLNonvanishingRightOfHalf :=
  PrimeDiscard.quarter_of_ordinary_mean (fun j {_η} hη ↦ GaussianMean.integral j hη)
    (DenominatorCover.quarter cover) Detector.full_strip

theorem grh (cover : ∀ (P : Parameters) (D : Data P),
    @Filling.A43Cover.Priced _ _ _ _ _ D.filling
      (TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.instIsAdmissibleEFilling D)) :
    DirichletLZerosOnLine := New.zeros_on_line (nonvanishing cover)

theorem rh (cover : ∀ (P : Parameters) (D : Data P),
    @Filling.A43Cover.Priced _ _ _ _ _ D.filling
      (TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.instIsAdmissibleEFilling D)) :
    RiemannHypothesis := New.zeta_zeros_on_line (nonvanishing cover)

end TrackA43.CoverEndpoint
