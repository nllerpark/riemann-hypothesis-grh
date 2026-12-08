-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.IntegralGeometry.TransverseResponse

/-! The cofactor residual is precisely the determinant-scaled transverse
response. Equality of residuals leaves a unique rational correction, not an
integral congruence correction. -/
noncomputable section
open scoped Classical
namespace A32.TransverseResponse
open Matrix
variable {K I : Type*} [Field K] {h : ℕ}

theorem cofactor_eq_scaled_response (Z : GL (Fin (h+1)) K)
    (Y : Matrix I (Fin (h+1)) K) (i : I) :
    (Y*Z.val.adjugate) i (Fin.last h) = Z.val.det*response Z Y i := by
  have ha : Z.val.adjugate = Z.val.det • Z.inv := by
    calc _ = Z.inv*(Z.val*Z.val.adjugate) := by
            rw [← Matrix.mul_assoc,Z.inv_val,Matrix.one_mul]
         _ = _ := by rw [Matrix.mul_adjugate,Matrix.mul_smul,Matrix.mul_one]
  rw [ha,Matrix.mul_smul]
  rfl

/-- The unique rational prefix correction for a shared actual cofactor
residual. The determinant is invertible because Z is explicitly in GL. -/
theorem equal_cofactor_iff_unique (Z : GL (Fin (h+1)) K)
    (Y Y' : Matrix I (Fin (h+1)) K) :
    (∀ i,(Y*Z.val.adjugate) i (Fin.last h)=(Y'*Z.val.adjugate) i (Fin.last h)) ↔
      ∃! X : Matrix I (Fin h) K,Y'-Y=X*prefixRows Z := by
  rw [← equal_response_iff_unique]
  simp_rw [cofactor_eq_scaled_response]
  exact (show (∀ i,Z.val.det*response Z Y i=Z.val.det*response Z Y' i) ↔
      response Z Y=response Z Y' from
    ⟨fun hs => funext fun i => mul_left_cancel₀ Z.det_ne_zero (hs i),
      fun he i => congrArg (fun x : K => Z.val.det*x) (congrFun he i)⟩)

end A32.TransverseResponse
