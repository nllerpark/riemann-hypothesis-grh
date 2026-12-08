-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Arithmetic.AnalyticCoinducedCharacter
import New.A31.ShellEnergy

noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 300000
namespace New.Filling
open Matrix NumberField Floors Finset Fintype
open A32.AnalyticFourierInducedSupport A32.AnalyticCoinducedCharacter
open scoped Classical
attribute [local instance low] Fintype.ofFinite
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)
    (i : Fin 2) (w : S.chosenPlaces i)

def besselSiteEmbedding : GL 𝔰.BesselIndex (ResField w.val) →* S.ResidueGL :=
  (MonoidHom.mulSingle (fun j : Fin 2 ↦
      ∀ v : S.chosenPlaces j, GL 𝔰.BesselIndex (ResField v.val)) i).comp
    (MonoidHom.mulSingle (fun v : S.chosenPlaces i ↦ GL 𝔰.BesselIndex (ResField v.val)) w)

def besselSiteInducingGroup : Subgroup (GL 𝔰.BesselIndex (ResField w.val)) :=
  (S.reducedImage besselU).comap (S.besselSiteEmbedding i w)


/-- The restriction of the actual unreordered phase itself as a one-dimensional character. -/
def besselSiteInducingChar : S.besselSiteInducingGroup i w →* ℂˣ :=
  MonoidHom.toHomUnits {
    toFun := fun u => S.reducedChar (S.besselSiteEmbedding i w u)
    map_one' := by simp [S.reducedChar_at_one]
    map_mul' := fun u v => by
      change S.reducedChar (S.besselSiteEmbedding i w (u.val*v.val)) = _
      rw [map_mul, S.reducedChar_mul_on_unipotent u.prop v.prop]
  }


end New.Filling
