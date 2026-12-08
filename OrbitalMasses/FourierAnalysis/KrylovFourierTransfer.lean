import OrbitalMasses.FourierAnalysis.KrylovFourierFibers
import OrbitalMasses.FourierAnalysis.KrylovFourierVariance
import OrbitalMasses.OrbitalGeometry.FiniteFixerImproved

noncomputable section
namespace TrackA42.MatrixFourier
open Matrix Finset
open scoped Classical

/-- Equal-cardinality transport preserves the *normalized* counting integral.
Both Fintype arguments can be specified explicitly at the matrix/endomorphism boundary. -/
theorem normalized_reindex {X Y : Type*} [Fintype X] [Fintype Y] (e : X ≃ Y) (f : Y → ℝ) :
    (∑ x, f (e x)) / Nat.card X = (∑ y, f y) / Fintype.card Y := by
  rw [Equiv.sum_comp, Nat.card_congr e, Nat.card_eq_fintype_card]

end TrackA42.MatrixFourier

namespace New.Filling
open Matrix NumberField Finset Module TrackA42.MatrixFourier A32.StructuralFinite A32.AnalyticConjugacyTransfer
open scoped Classical
attribute [local instance low] Fintype.ofFinite
local instance finiteEndTransfer (K V : Type*) [Field K] [AddCommGroup V] [Module K V] [Finite V] :
    Finite (Module.End K V) :=
  Finite.of_injective (fun Y : Module.End K V ↦ (Y : V → V)) DFunLike.coe_injective
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰) [S.IsAdmissible]

set_option maxHeartbeats 1000000 in
/-- The remaining polynomial partition is given on the literal positive affine
frames. The full-group variance, matrix-to-End conversion, stabilizer-index
normalization, polynomial kernel tails and the numerical budget are supplied here. -/
theorem a42PhysicalPolynomialTransfer (i : Fin 2) (w : S.chosenPlaces i)
    {d : ℕ} (hd : d ≤ 𝔰.ϱ) {P : Type} [Fintype P]
    (pol : P → Polynomial (ResField w.val)) (hnz : ∀ p, pol p ≠ 0)
    (hdeg : ∀ p, (pol p).natDegree ≤ d) (hp : Fintype.card P ≤ S.levelPrime i ^ d) :
    let K := ResField w.val
    let V := 𝔰.BesselIndex → K
    let G := GL 𝔰.BesselIndex K
    let A := Matrix 𝔰.BesselIndex 𝔰.BesselIndex K
    let W := strictSpace (K:=K) (BesselIndex.level : 𝔰.BesselIndex → ℕ)
    let q : ℝ := S.levelPrime i
    let F (a : V) (Y : A) (v : V) := frameDensity adAction a (signal W (S.a42HookN K)) Y v
    ∀ (a₀ a : V) (mass : A → P → V → ℝ),
      (∀ Y p v, 0 ≤ mass Y p v) →
      (∀ Y v, (∑ p, mass Y p v) = F a₀ Y v) →
      (∀ (T : Module.End K V) v, TrackA34.FiniteFixer.push
        (fun p u ↦ Polynomial.aeval T (pol p) u) (mass (LinearMap.toMatrix' T)) v =
        F a (LinearMap.toMatrix' T) v) →
      (∑ Y, ∑ v, (F a₀ Y v)^2) / Fintype.card A ≤
             (1+4/q^(𝔰.k+1))/(q^(𝔰.k+2*𝔰.ϱ+1)-1) →
      countingEnergy (conjugacyAverage (MulAction.stabilizer G a) (fun s ↦
        S.reducedChar (Pi.mulSingle i (Pi.mulSingle w
          (S.a32FullMiddleShear*s*(S.a32FullMiddleShear)⁻¹))))) ≤
      Fintype.card (MulAction.orbit G a) * (28*q^(-(9:ℝ)*𝔰.k/10)) := by
  intro K V G A W q F a₀ a mass hnon hpre hpost halign
  let e : Module.End K V ≃ A := LinearMap.toMatrix'.toEquiv
  let weights (T : Module.End K V) := mass (e T)
  have pre (T : Module.End K V) :
      @Finset.sum V ℝ _ (@Finset.univ V (Fintype.ofFinite V)) (fun v ↦ (∑ p, weights T p v)^2) =
        ∑ v : V, (F a₀ (e T) v)^2 := by
    apply sum_congr (by ext; simp)
    intro v _
    exact congrArg (fun x : ℝ ↦ x^2) (hpre (e T) v)
  have total (T : Module.End K V) :
      @Finset.sum V ℝ _ (@Finset.univ V (Fintype.ofFinite V)) (fun v ↦ ∑ p, weights T p v) =
       density ⊤ W (S.a42HookN K) (e T) := by
    rw [←frame_total a₀ W (S.a42HookN K) (e T)]
    apply sum_congr (by ext; simp)
    intro v _
    exact hpre (e T) v
  have goalpost (T : Module.End K V) :
      @Finset.sum V ℝ _ (@Finset.univ V (Fintype.ofFinite V)) (fun v ↦
        (@TrackA34.FiniteFixer.push P V V _ (Fintype.ofFinite V) (fun p u ↦ Polynomial.aeval T (pol p) u) (weights T) v)^2) =
        ∑ v : V, (F a (e T) v)^2 := by
    apply sum_congr (by ext; simp)
    intro v _
    rw [Subsingleton.elim (Fintype.ofFinite V) (inferInstance : Fintype V)]
    exact congrArg (fun x : ℝ ↦ x^2) (hpost T v)
  have ha := S.chosen_place_collision i w hd pol hnz hdeg hp weights (fun T ↦ hnon (e T))
  have a1 := normalized_reindex e (fun Y ↦ ∑ v : V, (F a₀ Y v)^2)
  have a2 := normalized_reindex e (fun Y ↦ (density ⊤ W (S.a42HookN K) Y-1)^2)
  have a3 := normalized_reindex e (fun Y ↦ ∑ v : V, (F a Y v)^2)
  have H := ha (by
    refine le_trans (le_of_eq ?_) halign
    refine Eq.trans ?_ a1
    apply congrArg (fun t : ℝ ↦ t / Nat.card (Module.End K V))
    apply sum_congr (by ext; simp)
    intro T _; exact pre T) (by
    refine le_trans (le_of_eq ?_) (S.a42ActualFullVariance i w)
    refine Eq.trans ?_ a2
    apply congrArg (fun t : ℝ ↦ t / Nat.card (Module.End K V))
    apply sum_congr (by ext; simp)
    intro T _
    exact congrArg (fun t : ℝ ↦ (t-1)^2) (total T))
  have he := S.a42MarkedPhysicalCollision i w a
  change _ * ((∑ Y, ∑ v, (F a Y v)^2) / _) = _ at he
  refine (le_of_eq he.symm).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans (le_of_eq ?_) H
  apply a3.symm.trans
  apply congrArg (fun t : ℝ ↦ t / Nat.card (Module.End K V))
  apply sum_congr (by ext; simp)
  intro T _
  exact (goalpost T).symm

end New.Filling
