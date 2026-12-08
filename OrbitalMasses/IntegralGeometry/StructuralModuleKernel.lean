-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.IntegralGeometry.AnalyticFiniteKernelBound

/-! Rectangular correction kernels on arbitrary finite generated modules.
The row-denominator module need not be a scalar residue ring or a free module.
The square loss is the j-th power of the integral Gram cokernel, not the
(r*j)-th power of a scalar determinant-annihilator bound. -/
noncomputable section
namespace A32.StructuralModuleKernel
open Matrix Finset
open scoped Classical
variable {R Q : Type*} [CommRing R] [AddCommGroup Q] [Module R Q]

def matrixAction {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) :
    (Fin n→Q)→ₗ[R](Fin m→Q) where
  toFun x i := ∑ a,A i a • x a
  map_add' x y := by ext i;simp [smul_add,Finset.sum_add_distrib]
  map_smul' c x := by ext i;simp [Finset.smul_sum,smul_smul,mul_comm]

theorem matrixAction_mul {m n k : ℕ} (A : Matrix (Fin m) (Fin n) R)
    (Y : Matrix (Fin n) (Fin k) R) :
    (matrixAction (Q:=Q) A).comp (matrixAction Y)=matrixAction (A*Y) := by
  ext x i
  simp only [LinearMap.comp_apply,matrixAction,LinearMap.coe_mk,AddHom.coe_mk,
    Matrix.mul_apply,Finset.smul_sum,Finset.sum_smul,smul_smul]
  exact Finset.sum_comm

def presentationReduction {j r : ℕ} (π : (Fin j→R)→ₗ[R]Q) :
    (Fin j→Fin r→R)→ₗ[R](Fin r→Q) where
  toFun x i := π (fun t=>x t i)
  map_add' x y := by ext i;exact π.map_add _ _
  map_smul' c x := by ext i;exact π.map_smul c _

theorem presentationReduction_surjective {j r : ℕ} (π : (Fin j→R)→ₗ[R]Q)
    (hp : Function.Surjective π) : Function.Surjective (presentationReduction (r:=r) π) := by
  intro x
  choose y hy using fun i=>hp (x i)
  exact ⟨fun t i=>y i t,funext hy⟩

theorem presentationReduction_comp {j r : ℕ} (π : (Fin j→R)→ₗ[R]Q)
    (G : Matrix (Fin r) (Fin r) R) :
    (presentationReduction π).comp (G.mulVecLin.compLeft (Fin j))=
      (matrixAction G).comp (presentationReduction π) := by
  apply LinearMap.ext
  intro x
  funext i
  change π (fun t=>∑ a,G i a*x t a)=∑ a,G i a • π (fun t=>x t a)
  have he : (fun t=>∑ a,G i a*x t a)=∑ a,G i a • (fun t=>x t a) := by
    ext t
    simp
  rw [he,map_sum]
  simp

theorem replicated_cokernel_card {j r : ℕ} (G : Matrix (Fin r) (Fin r) R) :
    Nat.card ((Fin j→Fin r→R) ⧸ (G.mulVecLin.compLeft (Fin j)).range)=
      Nat.card ((Fin r→R) ⧸ G.mulVecLin.range)^j := by
  rw [LinearMap.range_compLeft]
  have he := Nat.card_congr (Submodule.quotientPi (fun _ : Fin j=>G.mulVecLin.range)).toEquiv
  simpa only [Nat.card_fun,Nat.card_fin] using he

set_option maxHeartbeats 800000 in
theorem generated_square_kernel_le [Finite Q] {j r : ℕ}
    (π : (Fin j→R)→ₗ[R]Q) (hp : Function.Surjective π)
    (G : Matrix (Fin r) (Fin r) R) [Finite ((Fin r→R) ⧸ G.mulVecLin.range)] :
    Nat.card (matrixAction (Q:=Q) G).ker ≤
      Nat.card ((Fin r→R) ⧸ G.mulVecLin.range)^j := by
  let F := G.mulVecLin.compLeft (Fin j)
  have hfin : Finite ((Fin j→Fin r→R) ⧸ F.range) := by
    dsimp only [F]
    rw [LinearMap.range_compLeft]
    exact Finite.of_equiv (Fin j→((Fin r→R) ⧸ G.mulVecLin.range))
      (Submodule.quotientPi (fun _ : Fin j=>G.mulVecLin.range)).symm.toEquiv
  let : Finite ((Fin j→Fin r→R) ⧸ F.range) := hfin
  have h : Nat.card (matrixAction (Q:=Q) G).ker ≤
      Nat.card ((Fin j→Fin r→R) ⧸ F.range) :=
    A32.AnalyticFiniteKernel.card_reduced_kernel_le (R:=R)
      (M:=Fin j→Fin r→R) (Q:=Fin r→Q) F (matrixAction G)
      (presentationReduction π) (presentationReduction_comp π G)
      (presentationReduction_surjective π hp)
  exact h.trans_eq (replicated_cokernel_card (j:=j) G)

theorem generated_rectangular_kernel_le [Finite Q] {j k r : ℕ}
    (π : (Fin j→R)→ₗ[R]Q) (hp : Function.Surjective π)
    (B : Matrix (Fin r) (Fin k) R) (Y : Matrix (Fin k) (Fin r) R) (hr : r≤k)
    [Finite ((Fin r→R) ⧸ (B*Y).mulVecLin.range)] :
    Nat.card (matrixAction (Q:=Q) B).ker ≤ Nat.card Q^(k-r)*
      Nat.card ((Fin r→R) ⧸ (B*Y).mulVecLin.range)^j := by
  have h := A32.AnalyticFiniteKernel.card_ker_comp_bound (matrixAction (Q:=Q) B) (matrixAction Y)
  rw [matrixAction_mul] at h
  simp only [Nat.card_fun,Nat.card_fin] at h
  have hpos : 0<Nat.card Q^r := pow_pos Nat.card_pos _
  have he : Nat.card Q^k=Nat.card Q^(k-r)*Nat.card Q^r := by
    rw [← pow_add,Nat.sub_add_cancel hr]
  rw [he] at h
  have hb : Nat.card (matrixAction (Q:=Q) B).ker ≤
      Nat.card Q^(k-r)*Nat.card (matrixAction (Q:=Q) (B*Y)).ker := by nlinarith
  exact hb.trans (Nat.mul_le_mul_left _ (generated_square_kernel_le π hp (B*Y)))

end A32.StructuralModuleKernel
