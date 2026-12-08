-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Determinants.WeightedCorrectionInputs
import OrbitalMasses.OrbitalGeometry.AnalyticClassLattice
import OrbitalMasses.OrbitalGeometry.AnalyticCorrectionQuotient
import OrbitalMasses.Determinants.StructuralActualCorrection

/-! Literal class-basis coordinates for the finite dual correction quotient.
All integral matrices are constructed from the actual class lattice and the
common lattice; no saturation or unimodularity premise is added. -/
noncomputable section
namespace New.Filling
open NumberField Matrix Module
open scoped Classical
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

 def a32ClassBasisColumns (c : S.Classes) : Matrix 𝔰.κ (Fin 𝔰.k) (𝔸f E) :=
  (S.a32ClassLatticeBasis c).val.submatrix id (Fintype.equivFin 𝔰.κ).symm

 def a32ClassBasisCoordinates (c : S.Classes) : Matrix (Fin 𝔰.k) 𝔰.κ (𝔸f E) :=
  (S.a32ClassLatticeBasis c)⁻¹.val.submatrix (Fintype.equivFin 𝔰.κ).symm id

 theorem a32_classBasis_columns_coordinates (c : S.Classes) :
    S.a32ClassBasisColumns c*S.a32ClassBasisCoordinates c=1 := by
  simp only [a32ClassBasisColumns,a32ClassBasisCoordinates]
  rw [Matrix.submatrix_mul_equiv]
  simp

 theorem a32_classBasis_coordinates_columns (c : S.Classes) :
    S.a32ClassBasisCoordinates c*S.a32ClassBasisColumns c=1 := by
  simp only [a32ClassBasisColumns,a32ClassBasisCoordinates]
  rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id]
  simp

 theorem a32_classBasis_coordinates_integral_iff {m : Type*}
    (c : S.Classes) (X : Matrix 𝔰.κ m (𝔸f E)) :
    IsIntMatrix (Ô E) (S.a32ClassBasisCoordinates c*X) ↔
      IsIntMatrix (Ô E) (S.classCoordX₀ c*X) := by
  have he := S.a32_middle_integrality_iff (c.out⁻¹.val.val*X)
  have hinv : (S.a32ClassLatticeBasis c)⁻¹.val = S.a32PiScale⁻¹.val*c.out⁻¹.val.val := by
    simp [a32ClassLatticeBasis]
  have he' : IsIntMatrix (Ô E) ((S.a32ClassLatticeBasis c)⁻¹.val*X) ↔
      IsIntMatrix (Ô E) (S.classCoordX₀ c*X) := by
    simpa only [classCoordX₀,← Matrix.mul_assoc,hinv] using he.symm
  rw [← he']
  constructor
  · intro h i j
    simpa [a32ClassBasisCoordinates,Matrix.mul_apply] using h ((Fintype.equivFin 𝔰.κ) i) j
  · intro h i j
    exact h ((Fintype.equivFin 𝔰.κ).symm i) j

 theorem a32_classBasis_columns_integral (c : S.Classes) :
    IsIntMatrix (Ô E) (S.classCoordX₀ c*S.a32ClassBasisColumns c) := by
  rw [← S.a32_classBasis_coordinates_integral_iff,
    S.a32_classBasis_coordinates_columns]
  intro i j
  simp only [Matrix.one_apply]
  split_ifs <;> simp

 theorem a32_common_lattice_coordinates_integral {r : ℕ} (c : S.Classes)
    {V : Matrix 𝔰.κ (Fin r) (𝔸f E)}
    (hL : colLattice (Ô E) V ≤ S.classLatticeX₀ c) :
    IsIntMatrix (Ô E) (S.a32ClassBasisCoordinates c*V) := by
  rw [S.a32_classBasis_coordinates_integral_iff]
  intro i j
  exact hL (col_mem_colLattice (R:=Ô E) (M:=V) j) i

 theorem a32_common_lattice_pairing_integral {r : ℕ} (c : S.Classes)
    {V : Matrix 𝔰.κ (Fin r) (𝔸f E)}
    (hL : colLattice (Ô E) V ≤ S.classLatticeX₀ c) :
    IsIntMatrix (Ô E) (Vᴴ*S.a32ClassBasisColumns c) := by
  apply S.isIntMatrix_conjTranspose_mul_of_classCoordX₀ _ (S.a32_classBasis_columns_integral c)
  intro i j
  exact hL (col_mem_colLattice (R:=Ô E) (M:=V) j) i

 theorem a32_common_lattice_coordinate_gram {r : ℕ} (c : S.Classes)
    (V : Matrix 𝔰.κ (Fin r) (𝔸f E)) :
    (Vᴴ*S.a32ClassBasisColumns c)*(S.a32ClassBasisCoordinates c*V)=Vᴴ*V := by
  rw [← Matrix.mul_assoc (Vᴴ*S.a32ClassBasisColumns c),
    Matrix.mul_assoc Vᴴ,S.a32_classBasis_columns_coordinates,Matrix.mul_one]

end New.Filling
