-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Determinants.WeightedClassCorrection
import OrbitalMasses.Determinants.AnalyticCorrectionCardBound

/-! The actual class-lattice correction quotient is finite and has the exact
corank/discriminant cardinal bound. Actual source corrections map into it. -/
noncomputable section
namespace New.Filling
open NumberField Matrix Module A32.AnalyticFiniteKernel
open scoped Classical
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

 def a32CorrectionPairing {r : ℕ} (c : S.Classes)
    (V : Matrix 𝔰.κ (Fin r) (𝔸f E))
    (hL : colLattice (Ô E) V ≤ S.classLatticeX₀ c) :
    Matrix (Fin r) (Fin 𝔰.k) (Ô E) :=
  fun i j => ⟨(Vᴴ*S.a32ClassBasisColumns c) i j,
    S.a32_common_lattice_pairing_integral c hL i j⟩

 def a32CorrectionQuotient {r : ℕ} (c : S.Classes)
    (V : Matrix 𝔰.κ (Fin r) (𝔸f E))
    (hL : colLattice (Ô E) V ≤ S.classLatticeX₀ c) (d : (𝔸f E)ˣ) :=
  (correctionModule (Ô E) (S.a32CorrectionPairing c V hL) d) ⧸
    (intVectors (Ô E) (Fin 𝔰.k)).comap
      (correctionModule (Ô E) (S.a32CorrectionPairing c V hL) d).subtype

 theorem a32_actual_correction_quotient_bound [HasPrimitiveRoot5040 E]
    {r : ℕ} (c : S.Classes) {y : Matrix 𝔰.κ (Fin r) E}
    (hy : HasLeftInv y) (a : GL (Fin r) (𝔸f E)) (hr : r≤𝔰.k)
    (hL : colLattice (Ô E) (finAdeleMatrix y*a.val) ≤ S.classLatticeX₀ c)
    (d : (𝔸f E)ˣ) (hd : d.val ∈ Ô E) :
    Finite (S.a32CorrectionQuotient c (finAdeleMatrix y*a.val) hL d) ∧
    (Nat.card (S.a32CorrectionQuotient c (finAdeleMatrix y*a.val) hL d) : ℝ) ≤
      genIndex d.val^(𝔰.k-r)*discriminant r (colLattice (Ô E) (finAdeleMatrix y*a.val))^2 := by
  let V := finAdeleMatrix y*a.val
  let B := S.a32CorrectionPairing c V hL
  let Y : Matrix (Fin 𝔰.k) (Fin r) (Ô E) := fun i j =>
    ⟨(S.a32ClassBasisCoordinates c*V) i j,S.a32_common_lattice_coordinates_integral c hL i j⟩
  let G : GL (Fin r) (𝔸f E) := GeneralLinearGroup.mk'' (Vᴴ*V)
    (New.a32_gram_determinant_isUnit hy a)
  have hG : (B*Y).map (Ô E).subtype=G.val := by
    rw [Matrix.map_mul]
    exact S.a32_common_lattice_coordinate_gram c V
  obtain ⟨hfinite,hbound⟩ := adelic_correction_quotient_bound (Ô E) B Y hr G hG d hd
  refine ⟨hfinite,?_⟩
  change _ ≤ genIndex d.val^(𝔰.k-r)*genIndex (Vᴴ*V).det at hbound
  rwa [New.a32_gram_index_eq_discriminant_sq hy a] at hbound

 theorem a32_correction_columns_mem {r m : ℕ} (c : S.Classes)
    (V : Matrix 𝔰.κ (Fin r) (𝔸f E))
    (hL : colLattice (Ô E) V ≤ S.classLatticeX₀ c)
    (d : (𝔸f E)ˣ) {dE : E} (hd : d.val=algebraMap E (𝔸f E) dE)
    (η : Matrix 𝔰.κ (Fin m) E)
    (hden : IsIntMatrix (Ô E) (S.classCoordX₀ c*finAdeleMatrix (dE • η)))
    (hpair : IsIntMatrix (Ô E) ((finAdeleMatrix η)ᴴ*V)) (j : Fin m) :
    (S.a32ClassBasisCoordinates c*finAdeleMatrix η).col j ∈
      correctionModule (Ô E) (S.a32CorrectionPairing c V hL) d := by
  have hcoords := (S.a32_classBasis_coordinates_integral_iff c _).mpr hden
  constructor
  · intro i
    simpa only [hd,finAdeleMatrix_smul,Matrix.mul_smul,Matrix.smul_apply,smul_eq_mul,
      Matrix.col_apply] using hcoords i j
  · have hp := hpair.conjTranspose
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose] at hp
    have he : ((S.a32CorrectionPairing c V hL).map (Ô E).subtype)*
        (S.a32ClassBasisCoordinates c*finAdeleMatrix η)=Vᴴ*finAdeleMatrix η := by
      change (Vᴴ*S.a32ClassBasisColumns c)*(S.a32ClassBasisCoordinates c*finAdeleMatrix η)=_
      rw [← Matrix.mul_assoc (Vᴴ*S.a32ClassBasisColumns c),
        Matrix.mul_assoc Vᴴ,S.a32_classBasis_columns_coordinates,Matrix.mul_one]
    intro i
    have hi := hp i j
    rw [← he] at hi
    exact hi

 theorem a32_source_correction_columns [S.IsAdmissible]
    {c c' c'' : S.Classes} {s s' : S.ResidueGL} {γ γ' : S.G E} {r : ℕ}
    {y : Matrix 𝔰.κ (Fin r) E} {a : GL (Fin r) (𝔸f E)}
    (hγ : γ ∈ S.termsOver c s c') (hγ' : γ' ∈ S.termsOver c s' c'')
    (hL : colLattice (Ô E) (finAdeleMatrix y*a.val) ≤ S.termLattice c c' γ)
    (hL' : colLattice (Ô E) (finAdeleMatrix y*a.val) ≤ S.termLattice c c'' γ')
    (hZ : S.frameProducts γ'=S.frameProducts γ) (hδ : S.termDisc γ ≠ 0)
    (hv : S.a32CofactorResidual γ'=S.a32CofactorResidual γ)
    (d : (𝔸f E)ˣ) (hd : d.val=algebraMap E (𝔸f E) ((S.M:E)*(S.frameProducts γ).det)) :
    ∃ η : Matrix 𝔰.κ (Fin 𝔰.ϱ) E,
      framePartX₀ γ'-framePartX₀ γ=(S.M:E) • (η*isotropicRows (S.frameProducts γ)) ∧
      ∀ j, (S.a32ClassBasisCoordinates c*finAdeleMatrix η).col j ∈
        correctionModule (Ô E) (S.a32CorrectionPairing c (finAdeleMatrix y*a.val)
          (hL.trans inf_le_left)) d := by
  obtain ⟨η,hη,hden,hpair⟩ := S.a32_same_residual_arithmetic_correction hγ hγ' hL hL' hZ hδ hv
  exact ⟨η,hη,S.a32_correction_columns_mem c _ (hL.trans inf_le_left) d hd η hden hpair⟩

end New.Filling
