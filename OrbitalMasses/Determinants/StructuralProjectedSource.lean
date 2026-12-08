-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Determinants.StructuralProjectedRowCount

/-! Actual source colors in the finite projected pairing kernel. Finiteness,
j-generation, the common-lattice Gram and source support are all supplied. -/
noncomputable section
namespace New.Filling
open NumberField Matrix Module A32.StructuralModuleKernel
open scoped Classical
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

def a32ProjectedSourceColor [S.IsAdmissible]
    {c c' c'' : S.Classes} {s s' : S.ResidueGL} {γ γ' : S.G E}
    (hγ : γ∈S.termsOver c s c') (hγ' : γ'∈S.termsOver c s' c'')
    {j : Fin (𝔰.ϱ+2)} (hcell : S.HasCellRank j γ) (hcell' : S.HasCellRank j γ')
    (hj : j.val≤𝔰.ϱ) (hZ : S.frameProducts γ'=S.frameProducts γ) :
    Fin 𝔰.k→S.a32ProjectedRowQuotient j γ :=
  fun i=>S.a32IntrinsicToProjected j γ (S.a32IntrinsicSourceColor hγ hγ' hcell hcell' hj hZ i)

theorem a32_projected_source_color_kernel [S.IsAdmissible]
    {c c' c'' : S.Classes} {s s' : S.ResidueGL} {γ γ' : S.G E}
    (hγ : γ∈S.termsOver c s c') (hγ' : γ'∈S.termsOver c s' c'')
    {j : Fin (𝔰.ϱ+2)} (hcell : S.HasCellRank j γ) (hcell' : S.HasCellRank j γ')
    (hj : j.val≤𝔰.ϱ) (hZ : S.frameProducts γ'=S.frameProducts γ)
    {r : ℕ} {y : Matrix 𝔰.κ (Fin r) E} {a : GL (Fin r) (𝔸f E)}
    (hL : colLattice (Ô E) (finAdeleMatrix y*a.val) ≤ S.termLattice c c' γ)
    (hL' : colLattice (Ô E) (finAdeleMatrix y*a.val) ≤ S.termLattice c c'' γ') :
    S.a32ProjectedSourceColor hγ hγ' hcell hcell' hj hZ ∈
      (matrixAction (S.a32CorrectionPairing c (finAdeleMatrix y*a.val)
        (hL.trans inf_le_left))).ker := by
  let B := S.a32CorrectionPairing c (finAdeleMatrix y*a.val) (hL.trans inf_le_left)
  have h := S.a32_intrinsic_source_color_kernel hγ hγ' hcell hcell' hj hZ hL hL'
  change (matrixAction _) _=0 at h ⊢
  funext i
  have hi := congrFun h i
  change (∑ a,(B i a) • S.a32IntrinsicSourceColor hγ hγ' hcell hcell' hj hZ a)=0 at hi
  change (∑ a,(B i a) • S.a32IntrinsicToProjected j γ
    (S.a32IntrinsicSourceColor hγ hγ' hcell hcell' hj hZ a))=0
  rw [← (S.a32IntrinsicToProjected j γ).map_zero]
  simpa only [map_sum,map_smul] using congrArg (S.a32IntrinsicToProjected j γ) hi


theorem a32_actual_projected_kernel_bound [S.IsAdmissible] [HasPrimitiveRoot5040 E]
    {c c' : S.Classes} {s : S.ResidueGL} {γ : S.G E}
    (hγ : γ∈S.termsOver c s c') {j : Fin (𝔰.ϱ+2)}
    (hcell : S.HasCellRank j γ) (hj : j.val≤𝔰.ϱ)
    {r : ℕ} {y : Matrix 𝔰.κ (Fin r) E} (hy : HasLeftInv y)
    (a : GL (Fin r) (𝔸f E)) (hr : r≤𝔰.k)
    (hL : colLattice (Ô E) (finAdeleMatrix y*a.val)≤S.classLatticeX₀ c) :
    (Nat.card (matrixAction (Q:=S.a32ProjectedRowQuotient j γ)
      (S.a32CorrectionPairing c (finAdeleMatrix y*a.val) hL)).ker:ℝ) ≤
      genIndex (algebraMap E (𝔸f E) ((S.M:E)^j.val*leadingMinor (S.frameProducts γ) j))^(𝔰.k-r)*
        discriminant r (colLattice (Ô E) (finAdeleMatrix y*a.val))^(2*j.val) := by
  obtain ⟨hfinite,hcard⟩ := S.a32_projected_row_finite_card hγ hcell hj
  let : Finite (S.a32ProjectedRowQuotient j γ) := hfinite
  let V := finAdeleMatrix y*a.val
  let B := S.a32CorrectionPairing c V hL
  let Y : Matrix (Fin 𝔰.k) (Fin r) (Ô E) := fun i j=>
    ⟨(S.a32ClassBasisCoordinates c*V) i j,S.a32_common_lattice_coordinates_integral c hL i j⟩
  let G : GL (Fin r) (𝔸f E) := GeneralLinearGroup.mk'' (Vᴴ*V)
    (New.a32_gram_determinant_isUnit hy a)
  have hG : (B*Y).map (Ô E).subtype=G.val := by
    rw [Matrix.map_mul]
    exact S.a32_common_lattice_coordinate_gram c V
  have h := adelic_generated_kernel_le (Ô E) (S.a32ProjectedRowModulus j γ).mkQ
    (Submodule.mkQ_surjective _) B Y hr G hG
  change _≤(Nat.card (S.a32ProjectedRowQuotient j γ):ℝ)^(𝔰.k-r)*genIndex (Vᴴ*V).det^j.val at h
  rw [New.a32_gram_index_eq_discriminant_sq hy a,← pow_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard _) (by rw [pow_mul];exact pow_nonneg (sq_nonneg _) _))

end New.Filling
