import OrbitalMasses.FourierAnalysis.KrylovFourierTransfer
import OrbitalMasses.FourierAnalysis.KrylovFramePartition

noncomputable section

namespace TrackA42.MatrixFourier
open Finset Matrix
open scoped Classical
variable {K n : Type*} [Field K] [Fintype K] [Fintype n] [DecidableEq n]

/-- Positive weight of a single frame in the finite conjugating group. -/
def atom (W : Submodule K (M n K)) (N Y : M n K) (g : (M n K)ˣ) : ℝ :=
  (Fintype.card (M n K)ˣ:ℝ)⁻¹ * signal W N (ad g Y)

theorem atom_nonneg (W : Submodule K (M n K)) (N Y : M n K) (g : (M n K)ˣ) :
    0 ≤ atom W N Y g := by
  unfold atom signal
  split <;> positivity

theorem frame_eq_atom (a : n → K) (W : Submodule K (M n K)) (N Y : M n K) (v : n → K) :
    frameDensity adAction a (signal W N) Y v =
      ∑ g : (M n K)ˣ, @ite ℝ (g⁻¹ • a = v) (Classical.propDecidable _) (atom W N Y g) 0 := by
  unfold frameDensity atom
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro g _
  by_cases h : g⁻¹ • a = v <;> simp [h]
  rfl

end TrackA42.MatrixFourier

namespace New.Filling
open Matrix NumberField Finset Module TrackA42.MatrixFourier TrackA42.FramePartition
open A32.StructuralFinite A32.AnalyticConjugacyTransfer
open scoped Classical
attribute [local instance low] Fintype.ofFinite
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰) [S.IsAdmissible]

set_option maxHeartbeats 1200000 in
/-- Once a degree-bounded polynomial carries the marked vector on each actual
affine frame, the tagged weighted slices, exact pushforward, and uniform variance
are consequences. Only the aligned frame price and pointwise arithmetic transport
occur as physical hypotheses. -/
theorem a42PhysicalTaggedFrames (i : Fin 2) (w : S.chosenPlaces i)
    {d : ℕ} (hd : d ≤ 𝔰.ϱ) {P : Type} [Fintype P]
    (pol : P → Polynomial (ResField w.val)) (hnz : ∀ p, pol p ≠ 0)
    (hdeg : ∀ p, (pol p).natDegree ≤ d) (hp : Fintype.card P ≤ S.levelPrime i ^ d) :
    let K := ResField w.val
    let V := 𝔰.BesselIndex → K
    let G := GL 𝔰.BesselIndex K
    let A := Matrix 𝔰.BesselIndex 𝔰.BesselIndex K
    let W := strictSpace (K:=K) (BesselIndex.level : 𝔰.BesselIndex → ℕ)
    let N := S.a42HookN K
    let q : ℝ := S.levelPrime i
    ∀ (a₀ a : V) (j : A → G → P),
      (∀ (T : Module.End K V) (g : G), cover W N (ad g (LinearMap.toMatrix' T)) →
        Polynomial.aeval T (pol (j (LinearMap.toMatrix' T) g)) (g⁻¹ • a₀) = g⁻¹ • a) →
      (∑ Y : A, ∑ v : V, (frameDensity adAction a₀ (signal W N) Y v)^2) / Fintype.card A ≤
             (1+4/q^(𝔰.k+1))/(q^(𝔰.k+2*𝔰.ϱ+1)-1) →
      countingEnergy (conjugacyAverage (MulAction.stabilizer G a) (fun s ↦
        S.reducedChar (Pi.mulSingle i (Pi.mulSingle w
          (S.a32FullMiddleShear*s*(S.a32FullMiddleShear)⁻¹))))) ≤
      Fintype.card (MulAction.orbit G a) * (28*q^(-(9:ℝ)*𝔰.k/10)) := by
  intro K V G A W N q a₀ a j hj haligned
  let mass (Y : A) := cell (j Y) (fun g : G ↦ g⁻¹ • a₀) (atom W N Y)
  apply S.a42PhysicalPolynomialTransfer i w hd pol hnz hdeg hp a₀ a mass
  · intro Y p v
    exact cell_nonneg _ _ _ (atom_nonneg W N Y) p v
  · intro Y v
    exact (marginal _ _ _ v).trans (frame_eq_atom a₀ W N Y v).symm
  · intro T v
    let Y := LinearMap.toMatrix' T
    have h (g : G) (hwt : atom W N Y g ≠ 0) :
        Polynomial.aeval T (pol (j Y g)) (g⁻¹ • a₀) = g⁻¹ • a := by
      apply hj
      by_contra hbad
      exact hwt (by simp [atom,signal,hbad,Y] at *)
    exact (pushed (j Y) (fun g : G ↦ g⁻¹ • a₀) (fun g : G ↦ g⁻¹ • a)
      (atom W N Y) _ h v).trans (frame_eq_atom a W N Y v).symm
  · exact haligned

end New.Filling
