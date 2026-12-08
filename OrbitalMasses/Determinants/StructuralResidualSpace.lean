-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.FourierAnalysis.StructuralCommonLatticePhase

/-! The actual product of complex orthogonal complements for a common lattice.
Sup norms avoid any choice or conditioning of coordinates on the complement. -/
noncomputable section
open scoped Classical
namespace New.Filling
open NumberField Matrix Module Finset
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

abbrev a32ResidualSpace {r : ℕ} (y : Matrix 𝔰.κ (Fin r) E) :=
  ∀ v : InfinitePlace E, ((y.map (Φ v))ᴴ).mulVecLin.ker

def a32ArchVector (x : 𝔰.κ → E) : InfinitePlace E → (𝔰.κ → ℂ) :=
  fun v i => Φ v (x i)

theorem a32_complex_complement_finrank {r l : ℕ} {y : Matrix 𝔰.κ (Fin r) E}
    (hy : HasLeftInv y) (hr : r+l=𝔰.k) (v : InfinitePlace E) :
    finrank ℂ ((y.map (Φ v))ᴴ).mulVecLin.ker=l := by
  obtain ⟨z,hz⟩ := hy
  have hzv : z.map (Φ v) * y.map (Φ v)=1 := by simp [← Matrix.map_mul,hz]
  have hsur : ((y.map (Φ v))ᴴ).mulVecLin.range=⊤ :=
    LinearMap.range_eq_top.mpr fun x => ⟨(z.map (Φ v))ᴴ *ᵥ x,by
      simp [← Matrix.conjTranspose_mul,hzv]⟩
  have h := ((y.map (Φ v))ᴴ).mulVecLin.finrank_range_add_finrank_ker
  rw [hsur,finrank_top,Module.finrank_pi,Module.finrank_pi,Fintype.card_fin] at h
  change r+finrank ℂ ((y.map (Φ v))ᴴ).mulVecLin.ker=𝔰.k at h
  omega

theorem a32_residualSpace_finrank {r l : ℕ} {y : Matrix 𝔰.κ (Fin r) E}
    (hy : HasLeftInv y) (hr : r+l=𝔰.k) :
    finrank ℝ (a32ResidualSpace y)=2*Core.numInfPlaces E*l := by
  rw [Module.finrank_pi_fintype]
  simp_rw [finrank_real_of_complex,a32_complex_complement_finrank hy hr]
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul]
  ring

def a32ResidualPoint {r : ℕ} (y : Matrix 𝔰.κ (Fin r) E) (x : 𝔰.κ → E)
    (hx : x ∈ yᴴ.mulVecLin.ker) : a32ResidualSpace y :=
  fun v => ⟨a32ArchVector x v, by
    change (y.map (Φ v))ᴴ *ᵥ a32ArchVector x v=0
    ext i
    have he := congrArg (Φ v) (congrFun hx i)
    simpa [a32ArchVector,Matrix.mulVec,dotProduct] using he⟩

theorem a32_residualPoint_norm {r : ℕ} {y : Matrix 𝔰.κ (Fin r) E}
    {x : 𝔰.κ → E} (hx : x ∈ yᴴ.mulVecLin.ker) :
    ‖a32ResidualPoint y x hx‖=‖a32ArchVector x‖ := rfl

theorem a32_residualPoint_sub_norm {r : ℕ} {y : Matrix 𝔰.κ (Fin r) E}
    {x x' : 𝔰.κ → E} (hx : x ∈ yᴴ.mulVecLin.ker) (hx' : x' ∈ yᴴ.mulVecLin.ker) :
    ‖a32ResidualPoint y x hx-a32ResidualPoint y x' hx'‖=
      ‖a32ArchVector (x-x')‖ := by
  have he : a32ArchVector (x-x')=a32ArchVector x-a32ArchVector x' := by
    ext v i
    simp [a32ArchVector]
  rw [he]
  rfl

end New.Filling
