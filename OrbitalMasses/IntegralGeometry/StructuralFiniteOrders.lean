-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.OrbitalGeometry.StructuralMirabolicCard
import OrbitalMasses.FourierAnalysis.StructuralBesselCard
import OrbitalMasses.Determinants.StructuralHookBudget

/-! Exact classical group orders and their normalized finite products. -/
noncomputable section
namespace A32.StructuralCounting
open Matrix
open scoped BigOperators
variable {K : Type*} [Field K] [Fintype K]

def matrixAutEquiv (n : ℕ) : GL (Fin n) K ≃* ((Fin n → K) ≃ₗ[K] (Fin n → K)) :=
  GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv K (Fin n → K))

theorem card_coordinateAut (n : ℕ) :
    Nat.card ((Fin n → K) ≃ₗ[K] (Fin n → K)) =
      ∏ i : Fin n, (Fintype.card K ^ n - Fintype.card K ^ i.val) := by
  rw [← Nat.card_congr (matrixAutEquiv (K := K) n).toEquiv, Matrix.card_GL_field]

theorem card_coordinateMirabolic (n : ℕ) :
    Nat.card (A32.StructuralAffine.vectorMirabolic (K := K) (Z := Fin n → K)) =
      Fintype.card K ^ n * ∏ i : Fin n, (Fintype.card K ^ n - Fintype.card K ^ i.val) := by
  rw [A32.StructuralAffine.card_vectorMirabolic_rank,
    Module.finrank_fintype_fun_eq_card,Fintype.card_fin,card_coordinateAut]

open A32.StructuralHook

theorem pochhammer_eq_finprod (t : ℝ) (n : ℕ) :
    pochhammer t n = ∏ i : Fin n, (1-t^(i.val+1)) := by
  induction n with
  | zero => simp [pochhammer,Fin.prod_univ_zero]
  | succ n ih => rw [pochhammer,ih,Fin.prod_univ_castSucc]; rfl

theorem gaussian_factor (q : ℝ) (hq : q ≠ 0) (n : ℕ) (i : Fin n) :
    q^n-q^i.val = q^n*(1-(q⁻¹)^(n-i.val)) := by
  have he : q^n = q^(n-i.val)*q^i.val := by
    rw [← pow_add,Nat.sub_add_cancel i.isLt.le]
  rw [inv_pow]
  have hp : q^(n-i.val) ≠ 0 := pow_ne_zero _ hq
  field_simp
  nlinarith [he]

theorem gaussian_prod_normalized (q : ℝ) (hq : q ≠ 0) (n : ℕ) :
    (∏ i : Fin n, (q^n-q^i.val)) = q^(n*n)*pochhammer q⁻¹ n := by
  simp_rw [gaussian_factor q hq]
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_univ,Fintype.card_fin,← pow_mul]
  congr 1
  rw [pochhammer_eq_finprod]
  apply Fintype.prod_equiv Fin.revPerm
  intro i
  congr 2
  simp only [Fin.revPerm_apply,Fin.val_rev]
  omega

/-- |P_(n+1)| in the real normalization used by finite conjugacy energies. -/
theorem real_mirabolic_order (n : ℕ) :
    (Nat.card (A32.StructuralAffine.vectorMirabolic (K := K) (Z := Fin n → K)) : ℝ) =
      (Fintype.card K : ℝ)^(n*n+n) * pochhammer (Fintype.card K : ℝ)⁻¹ n := by
  have hq : (Fintype.card K : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [card_coordinateMirabolic,Nat.cast_mul,Nat.cast_pow,Nat.cast_prod]
  have hcast : ∀ i : Fin n,
      ((Fintype.card K ^ n - Fintype.card K ^ i.val : ℕ) : ℝ) =
        (Fintype.card K : ℝ)^n-(Fintype.card K : ℝ)^i.val := by
    intro i
    rw [Nat.cast_sub (Nat.pow_le_pow_right (by exact Fintype.card_pos) i.isLt.le)]
    simp
  simp_rw [hcast]
  rw [gaussian_prod_normalized _ hq]
  rw [← mul_assoc,← pow_add]
  congr 2
  omega

end A32.StructuralCounting
