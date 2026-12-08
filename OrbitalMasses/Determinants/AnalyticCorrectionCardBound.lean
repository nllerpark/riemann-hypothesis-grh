-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.OrbitalGeometry.AnalyticCorrectionQuotient

/-! Complete correction-quotient theorem over a compact-open adelic ring.
Finiteness is proved, so Nat.card zero for infinite types cannot make the
cardinality inequality vacuous. -/
noncomputable section
namespace A32.AnalyticFiniteKernel
open Matrix New
open scoped Classical
variable {A : Type*} [CommRing A] (O : Subring A) {k r : ℕ}


/-- The correction quotient is finite via its explicit kernel/range
isomorphism and a finite modular target. -/
theorem correction_quotient_finite (B : Matrix (Fin r) (Fin k) O)
    (d : Aˣ) (hd : (d:A)∈O)
    [Finite (O⧸Ideal.span ({⟨d,hd⟩}:Set O))] :
    Finite ((correctionModule O B d) ⧸
      (intVectors O (Fin k)).comap (correctionModule O B d).subtype) := by
  rw [← correctionReduction_ker O B d hd]
  exact Finite.of_equiv (correctionReduction O B d hd).range
    (correctionReduction O B d hd).quotKerEquivRange.symm.toEquiv

section Adelic
variable [StarRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [LocallyCompactSpace A] [PolishSpace A] [IsAdelic O]

/-- Complete global correction quotient theorem. The hypotheses retain
integral matrices, actual ambient invertibility of the Gram product, and an
integral ambient unit denominator. No saturation, unimodularity, or global
number-field integer freeness is assumed. -/
theorem adelic_correction_quotient_bound
    (B : Matrix (Fin r) (Fin k) O) (Y : Matrix (Fin k) (Fin r) O)
    (hr : r≤k) (G : GL (Fin r) A) (hG : (B*Y).map O.subtype=G.val)
    (d : Aˣ) (hd : (d:A)∈O) :
    Finite ((correctionModule O B d) ⧸
      (intVectors O (Fin k)).comap (correctionModule O B d).subtype) ∧
    (Nat.card ((correctionModule O B d) ⧸
      (intVectors O (Fin k)).comap (correctionModule O B d).subtype) : ℝ) ≤
      genIndex (d:A)^(k-r)*genIndex G.val.det := by
  let : Finite (O⧸Ideal.span ({⟨d,hd⟩}:Set O)) := integral_principal_quotient_finite O d hd
  refine ⟨correction_quotient_finite O B d hd,?_⟩
  have hq := correction_quotient_card_le O B d hd
  have hreal : (Nat.card ((correctionModule O B d) ⧸
      (intVectors O (Fin k)).comap (correctionModule O B d).subtype) : ℝ) ≤
      (Nat.card ((B.map (Ideal.Quotient.mk (Ideal.span ({⟨d,hd⟩}:Set O)))).mulVecLin.ker) : ℝ) := by
    exact_mod_cast hq
  exact hreal.trans (adelic_correction_kernel_le O B Y hr G hG d hd)
end Adelic

end A32.AnalyticFiniteKernel
