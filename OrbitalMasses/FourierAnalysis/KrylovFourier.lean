import Mathlib

noncomputable section
namespace TrackA42.MatrixFourier
open Finset Matrix
open scoped Classical ComplexConjugate
variable {K n : Type*} [Field K] [Fintype K] [Fintype n] [DecidableEq n]
abbrev M (n K : Type*) := Matrix n n K

def pair (ψ : AddChar K ℂ) (A : M n K) : AddChar (M n K) ℂ where
  toFun Y := ψ (Y*A).trace
  map_zero_eq_one' := by simp
  map_add_eq_mul' Y Z := by simp [add_mul,AddChar.map_add_eq_mul]

private theorem orthog (ψ : AddChar K ℂ) (hψ : ψ.IsPrimitive) (A : M n K) :
    (∑ Y : M n K, ψ (Y*A).trace) = if A = 0 then (Fintype.card (M n K):ℂ) else 0 := by
  classical
  by_cases hA : A = 0
  · simp [hA]
  · rw [ite_eq_right hA]
    apply AddChar.sum_eq_zero_of_ne_one (ψ:=pair ψ A)
    intro he
    have heq (i j : n) : A i j = 0 := by
      by_contra hne
      apply hψ hne
      ext t
      have hh := DFunLike.congr_fun he (Matrix.single j i t)
      change ψ ((Matrix.single j i t * A).trace) = 1 at hh
      simpa [Matrix.trace_single_mul,AddChar.mulShift_apply,mul_comm] using hh
    exact hA (Matrix.ext heq)

/-- Unnormalized additive Fourier transform with negative sign in the exponent. -/
def ft (ψ : AddChar K ℂ) (f : M n K → ℂ) (Y : M n K) : ℂ :=
  ∑ X, f X * ψ (-(Y*X).trace)

theorem parseval (ψ : AddChar K ℂ) (hψ : ψ.IsPrimitive) (f : M n K → ℂ) :
    (∑ Y, ‖ft ψ f Y‖^2) = (Fintype.card (M n K):ℝ)*∑ X, ‖f X‖^2 := by
  classical
  have row (Y : M n K) : ft ψ f Y * conj (ft ψ f Y) =
      ∑ X, ∑ Z, (f X * conj (f Z)) * ψ (Y*(Z-X)).trace := by
    simp only [ft,map_sum,map_mul,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl; intro X _
    apply sum_congr rfl; intro Z _
    rw [←AddChar.inv_apply_eq_conj, ←AddChar.map_neg_eq_inv, neg_neg, mul_sub,trace_sub,
      sub_eq_add_neg,AddChar.map_add_eq_mul]
    ring
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_pow,
    ←Complex.mul_conj',row]
  rw [sum_comm]
  have col (X : M n K) :
      (∑ Y, ∑ Z, (f X*conj (f Z))*ψ (Y*(Z-X)).trace) =
        (Fintype.card (M n K):ℂ)*(f X*conj (f X)) := by
    rw [sum_comm]
    simp_rw [←mul_sum,orthog ψ hψ,sub_eq_zero, mul_ite, mul_zero]
    simp [mul_comm]
  simp_rw [col]
  rw [← mul_sum]

/-- Matrix conjugation on all endomorphisms, preserving uniform counting measure. -/
def ad (g : (M n K)ˣ) (X : M n K) := g.val * X * (g⁻¹).val

private def perm (g : (M n K)ˣ) : M n K ≃ M n K where
  toFun := ad g
  invFun := ad g⁻¹
  left_inv X := by simp [ad,←mul_assoc]
  right_inv X := by simp [ad,←mul_assoc]

theorem ft_conjugate (ψ : AddChar K ℂ) (f : M n K → ℂ) (g : (M n K)ˣ) (Y : M n K) :
    ft ψ (fun X ↦ f (ad g X)) Y = ft ψ f (ad g Y) := by
  apply Fintype.sum_equiv (perm g) _ _ _
  intro X
  change f (ad g X)*ψ (-(Y*X).trace) = f (ad g X)*ψ (-(ad g Y * ad g X).trace)
  have h : ad g Y * ad g X = ad g (Y*X) := by simp [ad,mul_assoc]
  rw [h]
  rw [show (ad g (Y*X)).trace = (Y*X).trace from Matrix.trace_units_conj g _]

/-- Extension by zero of one additive phase on the actual linear unipotent space. -/
def phase (ψ : AddChar K ℂ) (W : Submodule K (M n K)) (N X : M n K) : ℂ :=
  if X ∈ W then ψ (N*X).trace else 0

def cover (W : Submodule K (M n K)) (N Y : M n K) : Prop :=
  ∀ X ∈ W, ((N-Y)*X).trace = 0

theorem ft_phase (ψ : AddChar K ℂ) (hψ : ψ.IsPrimitive) (W : Submodule K (M n K)) (N Y : M n K) :
    ft ψ (phase ψ W N) Y = if cover W N Y then (Nat.card W:ℂ) else 0 := by
  classical
  let χ : AddChar W ℂ := (pair ψ (N-Y)).compAddMonoidHom W.subtype.toAddMonoidHom
  have hs : ft ψ (phase ψ W N) Y = ∑ x : W, χ x := by
    unfold ft phase
    simp only [ite_mul,zero_mul]
    rw [←Finset.sum_filter,Finset.sum_subtype _ (show ∀ X : M n K, X ∈ univ.filter (fun x ↦ x ∈ W) ↔ X ∈ W from fun _ ↦ by simp)]
    apply sum_congr rfl
    intro X _
    change ψ (N*X.val).trace * ψ (-(Y*X.val).trace) = ψ (X.val*(N-Y)).trace
    rw [←AddChar.map_add_eq_mul,Matrix.trace_mul_comm X.val _,sub_mul,trace_sub, sub_eq_add_neg]
  have hiff : χ = 1 ↔ cover W N Y := by
    constructor
    · intro hc X hX
      by_contra hz
      apply hψ hz
      ext t
      have hh := DFunLike.congr_fun hc (t • (⟨X,hX⟩ : W))
      change ψ (((t • X)*(N-Y)).trace) = 1 at hh
      rw [smul_mul_assoc, Matrix.trace_smul, Matrix.trace_mul_comm] at hh
      simpa [AddChar.mulShift_apply,mul_comm] using hh
    · intro h
      ext x
      change ψ (x.val*(N-Y)).trace = 1
      rw [Matrix.trace_mul_comm,h x.val x.prop,AddChar.map_zero_eq_one]
  rw [hs,AddChar.sum_eq_ite]
  simp only [show (0 : AddChar W ℂ) = 1 from rfl,hiff,Nat.card_eq_fintype_card]

end TrackA42.MatrixFourier
