-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Tactic

/-! Exact transverse response and affine row fibers. This is rational linear
algebra only: it does not assert integrality of a source unipotent. -/
noncomputable section
open scoped Classical BigOperators
namespace A32.TransverseResponse
open Matrix
variable {K I : Type*} [Field K] {h : ℕ}

def prefixRows (Z : GL (Fin (h+1)) K) : Matrix (Fin h) (Fin (h+1)) K :=
  Z.val.submatrix Fin.castSucc id

def coefficients (Z : GL (Fin (h+1)) K) (Y : Matrix I (Fin (h+1)) K) :
    Matrix I (Fin h) K := (Y * Z.inv).submatrix id Fin.castSucc

def response (Z : GL (Fin (h+1)) K) (Y : Matrix I (Fin (h+1)) K) : I → K :=
  fun i => (Y * Z.inv) i (Fin.last h)

def extend (X : Matrix I (Fin h) K) : Matrix I (Fin (h+1)) K :=
  fun i => Fin.snoc (X i) 0

theorem extend_mul (Z : GL (Fin (h+1)) K) (X : Matrix I (Fin h) K) :
    extend X * Z.val = X * prefixRows Z := by
  ext i j
  simp [Matrix.mul_apply,extend,prefixRows,Fin.sum_univ_castSucc]

/-- Multiplication by the inverse recovers the full extended coefficient
matrix, so the affine gauge coefficient is unique. -/
theorem prefix_mul_inverse (Z : GL (Fin (h+1)) K) (X : Matrix I (Fin h) K) :
    (X*prefixRows Z)*Z.inv=extend X := by
  rw [← extend_mul,Matrix.mul_assoc,Z.val_inv,Matrix.mul_one]

/-- Exact decomposition into the row gauge and one transverse response. -/
theorem decomposition (Z : GL (Fin (h+1)) K) (Y : Matrix I (Fin (h+1)) K) :
    Y = coefficients Z Y * prefixRows Z +
      (Matrix.of fun i j => response Z Y i * Z.val (Fin.last h) j) := by
  have he : (Y*Z.inv)*Z.val=Y := by rw [Matrix.mul_assoc,Z.inv_val,Matrix.mul_one]
  conv_lhs => rw [← he]
  ext i j
  simp [Matrix.mul_apply,coefficients,prefixRows,response,Fin.sum_univ_castSucc]

/-- Zero response is precisely membership in the prefix row gauge. -/
theorem zero_response_iff (Z : GL (Fin (h+1)) K) (Y : Matrix I (Fin (h+1)) K) :
    response Z Y=0 ↔ ∃ X : Matrix I (Fin h) K,Y=X*prefixRows Z := by
  constructor
  · intro hY
    refine ⟨coefficients Z Y,?_⟩
    have hz : (Matrix.of fun i j => response Z Y i * Z.val (Fin.last h) j) =
        (0 : Matrix I (Fin (h+1)) K) := by
      ext i j
      change response Z Y i * Z.val (Fin.last h) j = 0
      have hi : response Z Y i=0 := congrFun hY i
      rw [hi,zero_mul]
    simpa only [hz,add_zero] using decomposition Z Y
  · rintro ⟨X,rfl⟩
    ext i
    change ((X*prefixRows Z)*Z.inv) i (Fin.last h)=0
    rw [prefix_mul_inverse]
    simp [extend]

/-- Equality of transverse responses gives a unique rational row correction.
No adelic-lattice, congruence or source-class membership is inferred. -/
theorem equal_response_iff_unique (Z : GL (Fin (h+1)) K)
    (Y Y' : Matrix I (Fin (h+1)) K) :
    response Z Y=response Z Y' ↔
      ∃! X : Matrix I (Fin h) K,Y'-Y=X*prefixRows Z := by
  have hresp : response Z (Y'-Y)=response Z Y'-response Z Y := by
    ext i
    simp [response,Matrix.sub_mul]
  constructor
  · intro h
    have hz : response Z (Y'-Y)=0 := by rw [hresp,h,sub_self]
    obtain ⟨X,hX⟩ := (zero_response_iff Z _).mp hz
    refine ⟨X,hX,?_⟩
    intro X' hX'
    have he : extend X'=extend X := by
      rw [← prefix_mul_inverse Z X',← prefix_mul_inverse Z X,← hX',← hX]
    ext i j
    simpa [extend] using congrFun₂ he i j.castSucc
  · rintro ⟨X,hX,_⟩
    have hz := (zero_response_iff Z (Y'-Y)).mpr ⟨X,hX⟩
    rw [hresp,sub_eq_zero] at hz
    exact hz.symm

end A32.TransverseResponse
