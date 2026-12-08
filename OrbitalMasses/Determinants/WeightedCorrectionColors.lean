-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.OrbitalGeometry.WeightedActualCorrectionQuotient
import OrbitalMasses.Arithmetic.StructuralNonsingularResidues

/-! Exact correction colors and source reconstruction. Equality of the finite
quotient colors, rather than rational equality alone, supplies the integral
class-unipotent correction. -/
noncomputable section
namespace New.Filling
open NumberField Matrix Module A32.AnalyticFiniteKernel
open scoped Classical
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

 def a32CorrectionColor {r m : ℕ} (c : S.Classes)
    (V : Matrix 𝔰.κ (Fin r) (𝔸f E))
    (hL : colLattice (Ô E) V ≤ S.classLatticeX₀ c) (d : (𝔸f E)ˣ)
    (η : Matrix 𝔰.κ (Fin m) E)
    (hη : ∀ j, (S.a32ClassBasisCoordinates c*finAdeleMatrix η).col j ∈
      correctionModule (Ô E) (S.a32CorrectionPairing c V hL) d) :
    Fin m → S.a32CorrectionQuotient c V hL d :=
  fun j => Submodule.Quotient.mk ⟨_,hη j⟩

 theorem a32_equal_correction_colors_integral {r m : ℕ} (c : S.Classes)
    (V : Matrix 𝔰.κ (Fin r) (𝔸f E))
    (hL : colLattice (Ô E) V ≤ S.classLatticeX₀ c) (d : (𝔸f E)ˣ)
    (η η' : Matrix 𝔰.κ (Fin m) E)
    (hη : ∀ j, (S.a32ClassBasisCoordinates c*finAdeleMatrix η).col j ∈
      correctionModule (Ô E) (S.a32CorrectionPairing c V hL) d)
    (hη' : ∀ j, (S.a32ClassBasisCoordinates c*finAdeleMatrix η').col j ∈
      correctionModule (Ô E) (S.a32CorrectionPairing c V hL) d)
    (hc : S.a32CorrectionColor c V hL d η hη=S.a32CorrectionColor c V hL d η' hη') :
    IsIntMatrix (Ô E) (S.classCoordX₀ c*finAdeleMatrix (η-η')) := by
  rw [← S.a32_classBasis_coordinates_integral_iff]
  intro i j
  have he := congrFun hc j
  have hm := (Submodule.Quotient.eq _).mp he
  change (S.a32ClassBasisCoordinates c*finAdeleMatrix η).col j-
      (S.a32ClassBasisCoordinates c*finAdeleMatrix η').col j ∈ intVectors (Ô E) (Fin 𝔰.k) at hm
  have hi := hm i
  have hs : finAdeleMatrix (η-η')=finAdeleMatrix η-finAdeleMatrix η' := by
    ext a b
    simp [finAdeleMatrix]
  rw [hs,Matrix.mul_sub]
  exact hi

 theorem a32_source_correction_subtraction {γ0 γ γ' : S.G E}
    {η η' : Matrix 𝔰.κ (Fin 𝔰.ϱ) E}
    (hη : framePartX₀ γ-framePartX₀ γ0=
      (S.M:E) • (η*isotropicRows (S.frameProducts γ0)))
    (hη' : framePartX₀ γ'-framePartX₀ γ0=
      (S.M:E) • (η'*isotropicRows (S.frameProducts γ0))) :
    framePartX₀ γ'-framePartX₀ γ=
      (S.M:E) • ((η'-η)*isotropicRows (S.frameProducts γ0)) := by
  rw [Matrix.sub_mul,smul_sub,← hη',← hη,sub_sub_sub_cancel_right]

 theorem a32_same_correction_color_move [HasPrimitiveRoot5040 E]
    {r : ℕ} (c : S.Classes) (V : Matrix 𝔰.κ (Fin r) (𝔸f E))
    (hL : colLattice (Ô E) V ≤ S.classLatticeX₀ c) (d : (𝔸f E)ˣ)
    {γ0 γ γ' : S.G E} {η η' : Matrix 𝔰.κ (Fin 𝔰.ϱ) E}
    (hZ : S.frameProducts γ=S.frameProducts γ0)
    (hZ' : S.frameProducts γ'=S.frameProducts γ0)
    (hη : framePartX₀ γ-framePartX₀ γ0=
      (S.M:E) • (η*isotropicRows (S.frameProducts γ0)))
    (hη' : framePartX₀ γ'-framePartX₀ γ0=
      (S.M:E) • (η'*isotropicRows (S.frameProducts γ0)))
    (hmem : ∀ j, (S.a32ClassBasisCoordinates c*finAdeleMatrix η).col j ∈
      correctionModule (Ô E) (S.a32CorrectionPairing c V hL) d)
    (hmem' : ∀ j, (S.a32ClassBasisCoordinates c*finAdeleMatrix η').col j ∈
      correctionModule (Ô E) (S.a32CorrectionPairing c V hL) d)
    (hc : S.a32CorrectionColor c V hL d η hmem=S.a32CorrectionColor c V hL d η' hmem') :
    ∃ u ∈ S.classUnipotent₀ c, framePartX₀ (u*γ')=framePartX₀ γ := by
  apply S.a32_middle_move_of_integral_correction (hZ'.trans hZ.symm)
    (S.a32_equal_correction_colors_integral c V hL d η' η hmem' hmem hc.symm)
  rw [hZ]
  exact S.a32_source_correction_subtraction hη hη'

end New.Filling
