-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.IntegralGeometry.StructuralModuleKernel
import OrbitalMasses.OrbitalGeometry.AnalyticAdelicCokernel

/-! Intrinsic finite-row-module correction estimate over the actual compact
adelic integer ring. Generation and finiteness of Q remain explicit until the
source row lattice supplies them. -/
noncomputable section
namespace A32.StructuralModuleKernel
open Matrix New
open scoped Classical
variable {A : Type*} [CommRing A] [StarRing A] [TopologicalSpace A]
  [IsTopologicalRing A] [LocallyCompactSpace A] [PolishSpace A]
  (O : Subring A) [IsAdelic O]
variable {Q : Type*} [AddCommGroup Q] [Module O Q] [Finite Q]

theorem adelic_generated_kernel_le {j k r : ℕ}
    (π : (Fin j→O)→ₗ[O]Q) (hp : Function.Surjective π)
    (B : Matrix (Fin r) (Fin k) O) (Y : Matrix (Fin k) (Fin r) O) (hr : r≤k)
    (G : GL (Fin r) A) (hG : (B*Y).map O.subtype=G.val) :
    (Nat.card (matrixAction (Q:=Q) B).ker : ℝ) ≤
      (Nat.card Q:ℝ)^(k-r)*genIndex G.val.det^j := by
  let : Finite ((Fin r→O) ⧸ (B*Y).mulVecLin.range) :=
    A32.AnalyticFiniteKernel.integral_cokernel_finite O (B*Y) G hG
  have hn := generated_rectangular_kernel_le π hp B Y hr
  have h : (Nat.card (matrixAction (Q:=Q) B).ker : ℝ) ≤
      (Nat.card Q:ℝ)^(k-r)*(Nat.card ((Fin r→O) ⧸ (B*Y).mulVecLin.range):ℝ)^j := by
    exact_mod_cast hn
  rwa [A32.AnalyticFiniteKernel.integral_cokernel_card_eq_genIndex O (B*Y) G hG] at h

end A32.StructuralModuleKernel
