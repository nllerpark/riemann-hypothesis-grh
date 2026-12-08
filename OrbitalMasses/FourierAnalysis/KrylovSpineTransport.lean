import OrbitalMasses.FourierAnalysis.KrylovFirstSpine

noncomputable section
namespace New.Filling
open NumberField Matrix Finset Module Polynomial
open TrackA42.MatrixFourier A32.AnalyticConjugacyTransfer A32.StructuralFinite
open scoped Classical
attribute [local instance low] Fintype.ofFinite
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

def a42FirstIndex : Fin 𝔰.ϱ := ⟨0,by have := S.ten_pow_five_le_varrho; omega⟩

/-- The actual incoming column of N, using the original Bessel root on each wing. -/
theorem a42FirstHookColumn {K : Type} [Field K] (x : 𝔰.BesselIndex) :
    S.a42HookN K x (Sum.inl S.a42FirstIndex) =
      (Pi.single (𝔰.besselFrame S.a42FirstIndex.succ) 1 : 𝔰.BesselIndex → K) x := by
  let j := S.a42FirstIndex
  unfold a42HookN
  rw [Matrix.add_apply, Matrix.sum_apply,Matrix.sum_apply]
  have right : (∑ a : Fin 𝔰.ϱ, (if h : a.val+1 < 𝔰.ϱ then Matrix.single (eStar a) (eStar ⟨a.val+1,h⟩) (1:K)
      else Matrix.single (eStar a) 𝔰.z (-(S.N:K))) x (Sum.inl j)) = 0 := by
    apply sum_eq_zero; intro a _
    split <;> simp [Matrix.single,Shape.z]
  rw [right,add_zero,sum_eq_single j]
  · rw [besselFrame_castSucc]
    by_cases hx : 𝔰.besselFrame j.succ = x
    · subst x; simp [Matrix.single,j]
    · change _ = (Pi.single (𝔰.besselFrame j.succ) 1 : 𝔰.BesselIndex → K) x
      simp [Matrix.single,hx]
  · intro b _ hb
    rw [besselFrame_castSucc]
    simp [Matrix.single,show b ≠ S.a42FirstIndex from hb]
  · simp

/-- Exact column on every positive affine frame; no hypothesis on its free diagonal. -/
theorem a42FirstFrameStep {K : Type} [Field K] (Z : Matrix 𝔰.BesselIndex 𝔰.BesselIndex K)
    (hZ : cover (strictSpace BesselIndex.level) (S.a42HookN K) Z) :
    Z *ᵥ (S.a42SpineStart (K:=K)) =
      Z (Sum.inl S.a42FirstIndex) (Sum.inl S.a42FirstIndex) • S.a42SpineStart +
        (Pi.single (𝔰.besselFrame S.a42FirstIndex.succ) 1 : 𝔰.BesselIndex → K) := by
  let pt : 𝔰.BesselIndex := Sum.inl S.a42FirstIndex
  let next := 𝔰.besselFrame S.a42FirstIndex.succ
  have hs : next ≠ pt := by
    rw [show pt = 𝔰.besselFrame S.a42FirstIndex.castSucc from (besselFrame_castSucc _).symm]
    exact besselFrame_injective.ne S.a42FirstIndex.castSucc_lt_succ.ne.symm
  change Z *ᵥ (Pi.single pt 1) = Z pt pt • Pi.single pt 1 + Pi.single next 1
  rw [Matrix.mulVec_single_one]
  funext x
  by_cases hx : x=pt
  · subst x; simp [Pi.single_eq_of_ne hs.symm]
  · have hlevel : BesselIndex.level pt < BesselIndex.level x := by
      rcases x with x|x|x
      · have hn : x.val ≠ 0 := fun hz ↦ hx (congrArg Sum.inl (Fin.ext hz))
        change 0 < x.val; omega
      · change 0 < 𝔰.ϱ; exact S.a42FirstIndex.isLt
      · change 0 < 2*𝔰.ϱ-x.val; have := x.isLt; omega
    have h := (cover_entries _ _ _).mp hZ pt x hlevel
    rw [S.a42FirstHookColumn] at h
    simpa [Matrix.col_apply,Pi.single_eq_of_ne hx] using h.symm

set_option maxHeartbeats 1000000 in
/-- A genuine two-dimensional physical slice. The upper coordinate c is
unrestricted and the second coordinate b can be any nonzero scalar. -/
theorem a42SecondSpinePhysicalPrice [S.IsAdmissible] (i : Fin 2) (w : S.chosenPlaces i)
    (c b : ResField w.val) (hb : b ≠ 0) :
    let K := ResField w.val
    let q : ℝ := S.levelPrime i
    let a := c • S.a42SpineStart +
      b • (Pi.single (𝔰.besselFrame S.a42FirstIndex.succ) 1 : 𝔰.BesselIndex → K)
    let G := GL 𝔰.BesselIndex K
    countingEnergy (conjugacyAverage (MulAction.stabilizer G a) (fun s ↦
      S.reducedChar (Pi.mulSingle i (Pi.mulSingle w
        (S.a32FullMiddleShear*s*(S.a32FullMiddleShear)⁻¹))))) ≤
      Fintype.card (MulAction.orbit G a) * (28*q^(-(9:ℝ)*𝔰.k/10)) := by
  intro K q a G
  let pt : 𝔰.BesselIndex := Sum.inl S.a42FirstIndex
  let a₀ := S.a42SpineStart (K:=K)
  let next := (Pi.single (𝔰.besselFrame S.a42FirstIndex.succ) 1 : 𝔰.BesselIndex → K)
  let pol (t : K) := C b * (X-C t)
  have hc : Fintype.card K ≤ S.levelPrime i ^ 1 := by
    rw [pow_one,←Nat.card_eq_fintype_card]; exact (S.card_resField_eq_levelPrime i w).le
  apply S.a42PhysicalTaggedFrames (d:=1) i w (by have := S.ten_pow_five_le_varrho; omega)
    pol (fun t ↦ mul_ne_zero (C_ne_zero.mpr hb) (X_sub_C_ne_zero t))
    (fun t ↦ by simp [pol,natDegree_C_mul hb]) hc a₀ a
    (fun Y g ↦ ad g Y pt pt - c/b)
  · intro T g hcover
    let Y := LinearMap.toMatrix' T
    let Z := ad g Y
    let t := Z pt pt-c/b
    have hstep : Z *ᵥ a₀ = Z pt pt • a₀ + next := S.a42FirstFrameStep Z hcover
    have hmul : g • (T (g⁻¹ • a₀)) = Z *ᵥ a₀ := by
      change g.val *ᵥ T ((g⁻¹).val *ᵥ a₀) = (g.val * Y * (g⁻¹).val) *ᵥ a₀
      simp only [Matrix.mulVec_mulVec,←LinearMap.toMatrix'_mulVec T]
      rw [Matrix.mul_assoc]
    change Polynomial.aeval T (C b*(X-C t)) (g⁻¹ • a₀) = g⁻¹ • a
    rw [map_mul,map_sub,aeval_X,aeval_C,aeval_C]
    change b • (T (g⁻¹ • a₀) - t • (g⁻¹ • a₀)) = g⁻¹ • a
    apply (MulAction.injective g)
    change g • (b • (T (g⁻¹ • a₀) - t • (g⁻¹ • a₀))) = g • (g⁻¹ • a)
    rw [smul_inv_smul,smul_comm g b,smul_sub,smul_comm g t,smul_inv_smul,hmul,hstep]
    change b • (Z pt pt • a₀+next - t • a₀) = c • a₀ + b • next
    rw [add_sub_right_comm,←sub_smul,smul_add,smul_smul]
    congr 2
    dsimp only [t]; field_simp
    ring
  · exact S.a42AlignedFramePrice i w

end New.Filling
