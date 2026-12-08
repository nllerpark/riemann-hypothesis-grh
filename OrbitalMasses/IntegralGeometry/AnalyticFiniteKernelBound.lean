-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import Mathlib

/-! Smith-free finite-module reduction for integral correction quotients.
No saturation, unimodularity, field, or semisimplicity is assumed. -/
noncomputable section
namespace A32.AnalyticFiniteKernel
open scoped Classical
variable {R M N : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N]
  [Module R M] [Module R N]

/-- Image containment for a composite gives the exact cross-multiplied
kernel bound over arbitrary finite modules. -/
theorem card_ker_comp_bound [Finite M] [Finite N]
    (A : M→ₗ[R]N) (Y : N→ₗ[R]M) :
    Nat.card A.ker * Nat.card N ≤ Nat.card M * Nat.card (A.comp Y).ker := by
  have hA : Nat.card A.ker * Nat.card A.range = Nat.card M :=
    AddSubgroup.card_ker_mul_card_range A.toAddMonoidHom
  have hAY : Nat.card (A.comp Y).ker * Nat.card (A.comp Y).range = Nat.card N :=
    AddSubgroup.card_ker_mul_card_range (A.comp Y).toAddMonoidHom
  have hr : Nat.card (A.comp Y).range ≤ Nat.card A.range :=
    Nat.card_le_card_of_injective
      (Submodule.inclusion (LinearMap.range_comp_le_range Y A))
      (Submodule.inclusion_injective _)
  calc
    _ = Nat.card A.ker * (Nat.card (A.comp Y).ker * Nat.card (A.comp Y).range) := by rw [hAY]
    _ ≤ Nat.card A.ker * (Nat.card (A.comp Y).ker * Nat.card A.range) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hr)
    _ = Nat.card M * Nat.card (A.comp Y).ker := by rw [← hA];ring

/-- A square endomorphism of a finite module has equally many kernel and
cokernel elements, even over a finite ring with nilpotents. -/
theorem card_ker_eq_card_coker [Finite M] (F : M→ₗ[R]M) :
    Nat.card F.ker = Nat.card (M ⧸ F.range) := by
  have hF : Nat.card F.ker * Nat.card F.range = Nat.card M :=
    AddSubgroup.card_ker_mul_card_range F.toAddMonoidHom
  have hQ := Submodule.card_eq_card_quotient_mul_card F.range
  have hp : 0<Nat.card F.range := Nat.card_pos
  nlinarith

section Free
variable [Finite R] {k r : ℕ}

/-- Undivided matrix form, valid even when the row dimension exceeds the
column dimension. -/
theorem matrix_ker_mul_card_le (A : Matrix (Fin r) (Fin k) R)
    (Y : Matrix (Fin k) (Fin r) R) :
    Nat.card (Matrix.mulVecLin A).ker * Nat.card R^r ≤
      Nat.card R^k * Nat.card (Matrix.mulVecLin (A*Y)).ker := by
  have h := card_ker_comp_bound (Matrix.mulVecLin A) (Matrix.mulVecLin Y)
  have hcomp : (Matrix.mulVecLin A).comp (Matrix.mulVecLin Y) = Matrix.mulVecLin (A*Y) := by
    apply LinearMap.ext
    intro x
    exact Matrix.mulVec_mulVec x A Y
  rw [hcomp] at h
  simpa only [Nat.card_fun,Nat.card_fin] using h

/-- Concrete correction-matrix reduction. Over O/(d), the loss is the
corank power, multiplied by the square Gram-kernel count. -/
theorem matrix_ker_le (A : Matrix (Fin r) (Fin k) R)
    (Y : Matrix (Fin k) (Fin r) R) (hr : r≤k) :
    Nat.card (Matrix.mulVecLin A).ker ≤
      Nat.card R^(k-r) * Nat.card (Matrix.mulVecLin (A*Y)).ker := by
  have h := matrix_ker_mul_card_le A Y
  have hp : 0<Nat.card R^r := pow_pos Nat.card_pos _
  have he : Nat.card R^k=Nat.card R^(k-r)*Nat.card R^r := by
    rw [← pow_add,Nat.sub_add_cancel hr]
  rw [he] at h
  nlinarith
end Free

section QuotientLift
variable {Q : Type*} [AddCommGroup Q] [Module R Q]

/-- A surjective compatible reduction induces an actual cokernel map. -/
def cokernelReduction (F : M→ₗ[R]M) (f : Q→ₗ[R]Q) (p : M→ₗ[R]Q)
    (h : p.comp F=f.comp p) : (M ⧸ F.range)→ₗ[R](Q ⧸ f.range) :=
  F.range.mapQ f.range p (by
    rintro y ⟨x,rfl⟩
    exact ⟨p x,by simpa only [LinearMap.comp_apply] using (LinearMap.congr_fun h x).symm⟩)

theorem cokernelReduction_surjective (F : M→ₗ[R]M) (f : Q→ₗ[R]Q) (p : M→ₗ[R]Q)
    (h : p.comp F=f.comp p) (hp : Function.Surjective p) :
    Function.Surjective (cokernelReduction F f p h) := by
  intro z
  obtain ⟨y,rfl⟩ := f.range.mkQ_surjective z
  obtain ⟨x,rfl⟩ := hp y
  exact ⟨F.range.mkQ x,rfl⟩

/-- Square kernel modulo d is bounded by the integral cokernel, without
assuming saturation or a Smith decomposition. The reduction is an actual
surjective linear map and its compatibility is an equality of maps. -/
theorem card_reduced_kernel_le [Finite Q] (F : M→ₗ[R]M) (f : Q→ₗ[R]Q)
    (p : M→ₗ[R]Q) (h : p.comp F=f.comp p) (hp : Function.Surjective p)
    [Finite (M ⧸ F.range)] :
    Nat.card f.ker ≤ Nat.card (M ⧸ F.range) := by
  rw [card_ker_eq_card_coker]
  exact Nat.card_le_card_of_surjective (cokernelReduction F f p h)
    (cokernelReduction_surjective F f p h hp)
end QuotientLift

end A32.AnalyticFiniteKernel
