-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.IntegralGeometry.StructuralLeftReassembly
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! Exact source-hook index orientation, including the reversed eStar chain.
The resulting GL equivalence identifies the full actual unitriangular group. -/
noncomputable section
namespace A32.StructuralCharacters
open Matrix New
open scoped Classical
variable {κ : Type} {K : Type*} [Fintype κ] [DecidableEq κ]

def hookBaseLevel {h : ℕ} : κ ⊕ Fin (h+1) → ℕ :=
  Sum.elim (fun _ => 0) (fun j => j.val)

def hookIndexEquiv (h : ℕ) : ((κ ⊕ Fin (h+1)) ⊕ Fin h) ≃ SplitIndex h (κ ⊕ Unit) where
  toFun x := match x with
    | Sum.inr a => Sum.inl a
    | Sum.inl (Sum.inl i) => Sum.inr (Sum.inl (Sum.inl i))
    | Sum.inl (Sum.inr a) => Fin.cases (Sum.inr (Sum.inl (Sum.inr ())))
      (fun j => eStar j.rev) a
  invFun x := match x with
    | Sum.inl a => Sum.inr a
    | Sum.inr (Sum.inl (Sum.inl i)) => Sum.inl (Sum.inl i)
    | Sum.inr (Sum.inl (Sum.inr _)) => Sum.inl (Sum.inr 0)
    | Sum.inr (Sum.inr a) => Sum.inl (Sum.inr a.rev.succ)
  left_inv x := by
    rcases x with (i|a)|j
    · rfl
    · cases a using Fin.cases with
      | zero => rfl
      | succ a => simp
    · rfl
  right_inv x := by
    rcases x with a|((i|u)|a)
    · rfl
    · rfl
    · cases u; rfl
    · simp

omit [Fintype κ] [DecidableEq κ] in
theorem hookIndex_left (h : ℕ) (a : Fin h) :
    hookIndexEquiv (κ := κ) h (Sum.inr a) = Sum.inl a := rfl

omit [Fintype κ] [DecidableEq κ] in
theorem hookIndex_right (h : ℕ) (a : Fin h) :
    hookIndexEquiv (κ := κ) h (Sum.inl (Sum.inr a.succ)) = eStar a.rev := rfl

omit [Fintype κ] [DecidableEq κ] in
theorem hookIndex_level (h : ℕ) (x : (κ ⊕ Fin (h+1)) ⊕ Fin h) :
    BesselIndex.level (hookIndexEquiv h x) = leftBlockLevel hookBaseLevel x := by
  rcases x with (i|a)|j
  · rfl
  · cases a using Fin.cases with
    | zero => rfl
    | succ a =>
      change 2*h-a.rev.val = h+a.succ.val
      simp only [Fin.val_rev,Fin.val_succ]
      omega
  · rfl

variable [CommRing K]

def hookGLReindex (h : ℕ) : GL (SplitIndex h (κ ⊕ Unit)) K ≃* GL ((κ ⊕ Fin (h+1)) ⊕ Fin h) K :=
  Units.mapEquiv (Matrix.reindexRingEquiv K (hookIndexEquiv (κ := κ) h).symm).toMulEquiv

theorem hookGLReindex_entry (h : ℕ) (g : GL (SplitIndex h (κ ⊕ Unit)) K)
    (x y : (κ ⊕ Fin (h+1)) ⊕ Fin h) :
    (hookGLReindex h g).val x y = g.val (hookIndexEquiv h x) (hookIndexEquiv h y) := rfl

/-- Reversal of the right chain is applied to the ENTIRE subgroup, not only
its character labels or a selected root. -/
theorem hookGLReindex_mem_iff (h : ℕ) (g : GL (SplitIndex h (κ ⊕ Unit)) K) :
    hookGLReindex h g ∈ New.unitriangular (leftBlockLevel hookBaseLevel) K ↔
      g ∈ New.unitriangular BesselIndex.level K := by
  constructor
  · intro hg i j hij
    have hh := hg ((hookIndexEquiv h).symm i) ((hookIndexEquiv h).symm j)
      (by simpa only [← hookIndex_level,Equiv.apply_symm_apply] using hij)
    rw [hookGLReindex_entry] at hh
    simpa only [Equiv.apply_symm_apply,Matrix.one_apply,Equiv.symm_apply_eq] using hh
  · intro hg i j hij
    have hh := hg (hookIndexEquiv h i) (hookIndexEquiv h j)
      (by simpa only [hookIndex_level] using hij)
    rw [hookGLReindex_entry]
    simpa only [Matrix.one_apply,(hookIndexEquiv h).injective.eq_iff] using hh

end A32.StructuralCharacters
