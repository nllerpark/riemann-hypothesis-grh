-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import Lib.General.Groups.BesselGroups

/-! Equal-level changes of basis normalize the entire actual block-unipotent
subgroup. Inverse block support is derived, not an additional hypothesis. -/
noncomputable section
namespace A32.AnalyticBlockNormalizer
open Matrix
open scoped BigOperators Classical
variable {J K : Type*} [Fintype J] [DecidableEq J] [Field K] (lev : J → ℕ)

/-- Matrix support only inside equal-level blocks. -/
def BlockSupported (a : Matrix J J K) : Prop := ∀ i j, lev i ≠ lev j → a i j=0

/-- Strictly upper-level support of the unipotent remainder. -/
def StrictSupported (a : Matrix J J K) : Prop := ∀ i j, lev j ≤ lev i → a i j=0

/-- Each level projector commutes with every equal-level block matrix. -/
theorem block_commutes_projection (a : Matrix J J K) (ha : BlockSupported lev a) (t : ℕ) :
    a * diagonal (fun i => if lev i=t then (1 : K) else 0) =
      diagonal (fun i => if lev i=t then (1 : K) else 0) * a := by
  ext i j
  simp only [Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases hi : lev i=t <;> by_cases hj : lev j=t
  · simp [hi,hj]
  · have hh : lev i≠lev j := by intro he; exact hj (he ▸ hi)
    simp [hi,hj,ha i j hh]
  · have hh : lev i≠lev j := by intro he; exact hi (he.symm ▸ hj)
    simp [hi,hj,ha i j hh]
  · simp [hi,hj]

/-- Block support passes to the actual inverse because all level projectors
commute with both the matrix and its inverse. -/
theorem inverse_block_supported (a : GL J K) (ha : BlockSupported lev a.val) :
    BlockSupported lev a⁻¹.val := by
  intro i j hij
  let d : Matrix J J K := diagonal (fun k => if lev k=lev j then (1 : K) else 0)
  have hd : a.val*d=d*a.val := block_commutes_projection lev a.val ha (lev j)
  have hi : d*a⁻¹.val=a⁻¹.val*d := by
    calc
      _ = (a⁻¹.val*a.val)*d*a⁻¹.val := by rw [a.inv_mul,Matrix.one_mul]
      _ = a⁻¹.val*(a.val*d)*a⁻¹.val := by simp only [Matrix.mul_assoc]
      _ = a⁻¹.val*(d*a.val)*a⁻¹.val := by rw [hd]
      _ = a⁻¹.val*d*(a.val*a⁻¹.val) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [a.mul_inv,Matrix.mul_one]
  have hx := congrArg (fun m : Matrix J J K => m i j) hi
  simpa [d,Matrix.diagonal_mul,Matrix.mul_diagonal,hij] using hx.symm

omit [DecidableEq J] in
/-- Left multiplication by an equal-level block matrix preserves strict support. -/
theorem block_mul_strict (a n : Matrix J J K)
    (ha : BlockSupported lev a) (hn : StrictSupported lev n) :
    StrictSupported lev (a*n) := by
  intro i j hij
  change (∑ k, a i k*n k j)=0
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : lev i=lev k
  · rw [hn k j (hk ▸ hij),mul_zero]
  · rw [ha i k hk,zero_mul]

omit [DecidableEq J] in
/-- Right multiplication by an equal-level block matrix preserves strict support. -/
theorem strict_mul_block (n a : Matrix J J K)
    (hn : StrictSupported lev n) (ha : BlockSupported lev a) :
    StrictSupported lev (n*a) := by
  intro i j hij
  change (∑ k, n i k*a k j)=0
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : lev k=lev j
  · rw [hn i k (hk.symm ▸ hij),zero_mul]
  · rw [ha k j hk,mul_zero]

/-- Conjugation by a within-level basis change preserves every block condition
of the ACTUAL recovered unitriangular subgroup. -/
theorem conjugate_mem_unitriangular (a g : GL J K)
    (ha : BlockSupported lev a.val) (hg : g ∈ New.unitriangular lev K) :
    a*g*a⁻¹ ∈ New.unitriangular lev K := by
  have hn : StrictSupported lev (g.val-1) := by
    intro i j hij
    simp only [Matrix.sub_apply,hg i j hij,sub_self]
  have hs := strict_mul_block lev (a.val*(g.val-1)) a⁻¹.val
    (block_mul_strict lev a.val (g.val-1) ha hn) (inverse_block_supported lev a ha)
  have he : a.val*(g.val-1)*a⁻¹.val = (a*g*a⁻¹).val-1 := by
    simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,a.mul_inv,Units.val_mul]
  intro i j hij
  have h := hs i j hij
  rw [he,Matrix.sub_apply,sub_eq_zero] at h
  exact h

/-- Actual conjugation preserves subgroup membership in both directions. -/
theorem conjugate_mem_unitriangular_iff (a g : GL J K)
    (ha : BlockSupported lev a.val) :
    a*g*a⁻¹ ∈ New.unitriangular lev K ↔ g ∈ New.unitriangular lev K := by
  constructor
  · intro h
    have hi := conjugate_mem_unitriangular lev a⁻¹ (a*g*a⁻¹)
      (inverse_block_supported lev a ha) h
    simpa [mul_assoc] using hi
  · exact conjugate_mem_unitriangular lev a g ha


end A32.AnalyticBlockNormalizer
