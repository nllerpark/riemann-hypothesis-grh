-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Arithmetic.StructuralActualTowerCharacter
import OrbitalMasses.IntegralGeometry.AnalyticCentralCoordinates

/-! Exact original-site central counting energy of the constructed hook character. -/
noncomputable section
namespace New.Filling
open NumberField Matrix Floors Finset A32.StructuralCharacters
open A32.AnalyticConjugacyTransfer A32.AnalyticCoinducedCharacter
open A32.AnalyticCentralCoordinates
open scoped Classical BigOperators
attribute [local instance low] Fintype.ofFinite
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

/-- The actual site average uses the same probability-normalized conjugation mean. -/
theorem a32_siteMean_fullAverage (i : Fin 2) (w : S.chosenPlaces i) :
    S.siteMean i w = fullAverage (fun s =>
      S.reducedChar (Pi.mulSingle i (Pi.mulSingle w s))) := by
  funext s
  simp only [siteMean,fullAverage,Fintype.expect_eq_sum_div_card,div_eq_mul_inv,mul_comm]

/-- The identity contributes exactly one to unnormalized site counting energy. -/
theorem a32_siteEnergy_eq_one_add (i : Fin 2) (w : S.chosenPlaces i) :
    countingEnergy (S.siteMean i w) = 1 + S.siteOffEnergy i w := by
  have h := Finset.sum_erase_add (s := univ) (f := fun t => ‖S.siteMean i w t‖^2)
    (mem_univ 1)
  simpa only [siteOffEnergy,S.siteMean_one,norm_one,one_pow,add_comm,countingEnergy] using h.symm

/-- Exact bridge from the original site's central energy to the independent
weighted hook. The primitive phase is constructed from the actual source data. -/
theorem exists_a32ActualHookEnergy (i : Fin 2) (w : S.chosenPlaces i) :
    ∃ ψ : AddChar (ResField w.val) ℂ, ψ.IsPrimitive ∧
      1 + S.siteOffEnergy i w = countingEnergy (fullAverage
        (characterZeroExtension
          (New.unitriangular (leftBlockLevel (n := 𝔰.ϱ) (hookBaseLevel (κ := 𝔰.κ) (h := 𝔰.ϱ)))
            (ResField w.val)) (S.a32OrderedHookCharacter ψ))) := by
  obtain ⟨ψ,hψ,hchar⟩ := S.exists_a32PrimitiveActualTowerCharacter i w
  refine ⟨ψ,hψ,?_⟩
  let f : GL 𝔰.BesselIndex (ResField w.val) → ℂ := fun s =>
    S.reducedChar (Pi.mulSingle i (Pi.mulSingle w s))
  let F := characterZeroExtension
    (New.unitriangular (leftBlockLevel (n := 𝔰.ϱ) (hookBaseLevel (κ := 𝔰.κ) (h := 𝔰.ϱ)))
      (ResField w.val)) (S.a32OrderedHookCharacter ψ)
  have hf : (fun s => f (S.a32FullMiddleShear*s*(S.a32FullMiddleShear)⁻¹)) =
      fun s => F (hookGLReindex 𝔰.ϱ s) := by
    funext s
    exact hchar s
  calc
    1 + S.siteOffEnergy i w = countingEnergy (fullAverage f) := by
      rw [← S.a32_siteEnergy_eq_one_add i w,S.a32_siteMean_fullAverage]
    _ = countingEnergy (fullAverage (fun s => f
        (S.a32FullMiddleShear*s*(S.a32FullMiddleShear)⁻¹))) :=
      (centralEnergy_conjugate S.a32FullMiddleShear f).symm
    _ = countingEnergy (fullAverage (fun s => F (hookGLReindex 𝔰.ϱ s))) := by rw [hf]
    _ = countingEnergy (fullAverage F) := centralEnergy_mulEquiv (hookGLReindex 𝔰.ϱ) F

end New.Filling
