import OrbitalMasses.FourierAnalysis.KrylovFourierEnergy
import OrbitalMasses.Determinants.StructuralActualNormalizedHook

noncomputable section
namespace TrackA42.MatrixFourier
open Matrix Finset New
open scoped Classical
variable {K n ℓ : Type*} [Field K] [Fintype n] [DecidableEq n] [LinearOrder ℓ]

/-- Strict block upper matrices, on precisely the free entries of New.unitriangular. -/
def strictSpace (lev : n → ℓ) : Submodule K (M n K) where
  carrier := {X | ∀ i j, lev j ≤ lev i → X i j = 0}
  zero_mem' := by simp
  add_mem' h g := by intro i j hi; simp [h i j hi,g i j hi]
  smul_mem' t _ h := by intro i j hi; simp [h i j hi]

theorem strict_unit (lev : n → ℓ) (X : M n K) (hX : X ∈ strictSpace lev) : IsUnit (1+X) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have h (i j : n) (hij : lev j ≤ lev i) : (1+X) i j = (1 : M n K) i j := by
    rw [Matrix.add_apply,hX i j hij,add_zero]
  rw [det_eq_one_of_unitriangular h]
  exact isUnit_one

theorem strict_sub_one (lev : n → ℓ) (g : GL n K) :
    g.val-1 ∈ strictSpace lev ↔ g ∈ unitriangular lev K := by
  change (∀ i j, lev j ≤ lev i → g.val i j-(1:M n K) i j=0) ↔ _
  simp only [sub_eq_zero]
  rfl

/-- The affine Fourier condition prescribes exactly the strict lower-block entries. -/
theorem cover_entries (lev : n → ℓ) (N Y : M n K) :
    cover (strictSpace lev) N Y ↔ ∀ i j, lev i < lev j → N j i = Y j i := by
  constructor
  · intro h i j hij
    have hS : Matrix.single i j (1:K) ∈ strictSpace lev := by
      intro a b hab
      by_cases ha : i = a
      · subst a
        have hj : j ≠ b := by rintro rfl; exact hij.not_ge hab
        simp [Matrix.single,hj]
      · simp [Matrix.single,ha]
    have H := h _ hS
    rw [Matrix.trace_mul_single] at H
    exact sub_eq_zero.mp (by simpa using H)
  · intro h X hX
    rw [Matrix.trace]
    apply Finset.sum_eq_zero
    intro i _
    rw [Matrix.diag_apply,Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : lev j < lev i
    · rw [Matrix.sub_apply,h j i hj,sub_self,zero_mul]
    · rw [hX j i (le_of_not_gt hj),mul_zero]

end TrackA42.MatrixFourier

namespace New.Filling
open NumberField Matrix Floors Finset TrackA42.MatrixFourier
open A32.AnalyticConjugacyTransfer A32.StructuralFinite
open scoped Classical
attribute [local instance low] Fintype.ofFinite
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

def a42HookN (K : Type*) [Field K] : Matrix 𝔰.BesselIndex 𝔰.BesselIndex K :=
  (∑ a : Fin 𝔰.ϱ, Matrix.single (𝔰.besselFrame a.succ) (𝔰.besselFrame a.castSucc) 1) +
  ∑ a : Fin 𝔰.ϱ, if h : a.val+1 < 𝔰.ϱ then Matrix.single (eStar a) (eStar ⟨a.val+1,h⟩) 1
    else Matrix.single (eStar a) 𝔰.z (-(S.N:K))

theorem a42HookTrace {K : Type} [Field K] (s : GL 𝔰.BesselIndex K) :
    (S.a42HookN K * (s.val-1)).trace = a32LeftRoot s + S.a32NormalizedRightRoot s := by
  unfold a42HookN a32LeftRoot a32NormalizedRightRoot
  rw [add_mul,Matrix.trace_add,Finset.sum_mul,Matrix.trace_sum,Finset.sum_mul,Matrix.trace_sum]
  congr 1
  · apply Finset.sum_congr rfl; intro a _
    rw [Matrix.trace_single_mul,one_smul,Matrix.sub_apply,Matrix.one_apply_ne (besselFrame_injective.ne a.castSucc_lt_succ.ne),sub_zero]
  · apply Finset.sum_congr rfl; intro a _
    split_ifs with h
    · have hne : (eStar (⟨a.val+1,h⟩ : Fin 𝔰.ϱ) : 𝔰.BesselIndex) ≠ eStar a := by
        intro he
        have : (⟨a.val+1,h⟩ : Fin 𝔰.ϱ) = a := by simpa [eStar] using he
        exact Nat.succ_ne_self a.val (congrArg Fin.val this)
      simp [Matrix.trace_single_mul,Matrix.one_apply_ne hne]
    · have hne : 𝔰.z ≠ eStar a := by simp [Shape.z,eStar]
      simp [Matrix.trace_single_mul,Matrix.one_apply_ne hne]

/-- The whole normalized physical reduced character at a selected place, for
every subgroup, with its squared counting norm and literal physical primitive
phase. The affine Fourier locus and its positive density are explicitly defined. -/
theorem a42PhysicalFourierEnergy (i : Fin 2) (w : S.chosenPlaces i) :
    let K := ResField w.val
    let W := strictSpace (K:=K) (BesselIndex.level : 𝔰.BesselIndex → ℕ)
    ∀ (H : Subgroup (GL 𝔰.BesselIndex K)) [Fintype H],
      countingEnergy (conjugacyAverage H (fun s ↦
        S.reducedChar (Pi.mulSingle i (Pi.mulSingle w
          (S.a32FullMiddleShear*s*(S.a32FullMiddleShear)⁻¹))))) =
        (∑ Y : Matrix 𝔰.BesselIndex 𝔰.BesselIndex K,
          density H W (S.a42HookN K) Y ^ 2) / Fintype.card (Matrix 𝔰.BesselIndex 𝔰.BesselIndex K) := by
  intro K W H _
  obtain ⟨ψ,hψ,hsite⟩ := S.exists_a32PrimitiveActualNormalizedHookCharacter i w
  apply gl_collision H ψ hψ W (S.a42HookN K) _ (fun X h ↦ strict_unit _ X h)
  intro g
  change _ = phase ψ (strictSpace _) (S.a42HookN K) (g.val-1)
  rw [hsite,phase,strict_sub_one,S.a42HookTrace]
end New.Filling
