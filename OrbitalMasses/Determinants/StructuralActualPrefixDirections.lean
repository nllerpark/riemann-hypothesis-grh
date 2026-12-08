-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.IntegralGeometry.StructuralPrefixKernelCount
import OrbitalMasses.Determinants.ActualPrefixDiscriminant
import New.A31.FlagArithmetic

/-! The actual shallow minor tests in both orientations are exactly the kernels
of the original source actionAt maps. The dual uses the actual lattice Gram. -/
noncomputable section
namespace New.Filling
open NumberField Matrix Finset A32.StructuralPrefix
open scoped Classical
attribute [local instance low] Fintype.ofFinite
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

def a32MinorPrefix (w : S.chosenPlaces 0) (l : Fin 𝔰.n) :
    (Fin l.castSucc → ResField w.val) →ₗ[ResField w.val] (Fin 𝔰.n → ResField w.val) :=
  prefixEmbedding l.castSucc.is_le


/-- Literal inverse-transpose minorDual fixing is equivalent to fixing the
source frame by its true Boolean action. This uses the recovered Gram conjugacy. -/
theorem a32_minor_direction_iff_vectorFixer (w : S.chosenPlaces 0) (l : Fin 𝔰.n)
    (o : Bool) (s : S.ResidueGL) (v : Fin l.castSucc → ResField w.val) (hv : v ≠ 0) :
    ((if o then minorDual w l else minorFrame w l) *ᵥ v =
      (if o then (invTransposeGL (s 0 w)).val else (s 0 w).val) *ᵥ
        ((if o then minorDual w l else minorFrame w l) *ᵥ v)) ↔
      s ∈ S.vectorFixer w ⟨o,S.a32MinorPrefix w l v,
        (prefixEmbedding_ne_zero l.castSucc.is_le).mpr hv⟩ := by
  cases o
  · rw [mem_vectorFixer_false]
    simp only [Bool.false_eq_true,↓reduceIte,minorFrame,a32MinorPrefix,prefixEmbedding,
      Matrix.mulVecLin_apply,Matrix.mulVec_mulVec]
    exact eq_comm
  · rw [mem_vectorFixer_true]
    simp only [↓reduceIte,minorDual,minorFrame,a32MinorPrefix,prefixEmbedding,
      Matrix.mulVecLin_apply,Units.smul_def,smul_eq_mulVec,Matrix.mulVec_mulVec]
    exact eq_comm

/-- Exact original native directional condition, not a renamed abstract rank. -/
theorem a32_minor_direction_iff_kernel (w : S.chosenPlaces 0) (l : Fin 𝔰.n)
    (o : Bool) (s : S.ResidueGL) (v : Fin l.castSucc → ResField w.val) (hv : v ≠ 0) :
    ((if o then minorDual w l else minorFrame w l) *ᵥ v =
      (if o then (invTransposeGL (s 0 w)).val else (s 0 w).val) *ᵥ
        ((if o then minorDual w l else minorFrame w l) *ᵥ v)) ↔
      v ∈ LinearMap.ker
        ((frameImage (S.actionAt s (⟨0,w⟩,o))).mulVecLin.comp (S.a32MinorPrefix w l) -
          (frameImage (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (ResField w.val))).mulVecLin.comp
            (S.a32MinorPrefix w l)) := by
  rw [S.a32_minor_direction_iff_vectorFixer w l o s v hv,mem_vectorFixer,
    mulVec_frameImage_one_mulVec]
  simp only [LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.comp_apply,Matrix.mulVecLin_apply,
    sub_eq_zero]

end New.Filling
