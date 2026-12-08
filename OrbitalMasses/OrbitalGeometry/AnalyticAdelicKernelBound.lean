-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.OrbitalGeometry.AnalyticAdelicCokernel

/-! Global compact-open-ring correction bound. It applies directly to Ô
inside the finite adeles and therefore does not require a globally free
number-field integer lattice or an unproved local-to-global product formula. -/
noncomputable section
namespace A32.AnalyticFiniteKernel
open Matrix New
open scoped Classical
variable {A : Type*} [CommRing A] [StarRing A] [TopologicalSpace A]
  [IsTopologicalRing A] [LocallyCompactSpace A] [PolishSpace A]
variable (O : Subring A) [IsAdelic O]

/-- An integral ambient unit gives a genuinely finite principal quotient,
including in a ring with zero divisors such as the finite adeles. -/
theorem integral_principal_quotient_finite (d : Aˣ) (hd : (d:A)∈O) :
    Finite (O ⧸ Ideal.span ({⟨d,hd⟩} : Set O)) := by
  obtain ⟨ho,hc⟩ := (inferInstance : IsAdelic O).isOpen_isCompact
  have he := genIndex_eq_card ho hc hd d.isUnit
  apply Nat.finite_of_card_ne_zero
  intro hz
  have hp := genIndex_pos d
  rw [hz,Nat.cast_zero] at he
  linarith

/-- The complete finite-adelic matrix bound: the integral pairing matrix B
and lattice columns Y satisfy BY=G, where G is invertible over the ambient
ring. The quotient count is bounded by genIndex(d)^(k-r) genIndex(det G).
Neither saturation of Y nor unimodularity is assumed. -/
theorem adelic_correction_kernel_le {k r : ℕ}
    (B : Matrix (Fin r) (Fin k) O) (Y : Matrix (Fin k) (Fin r) O)
    (hr : r≤k) (G : GL (Fin r) A) (hG : (B*Y).map O.subtype=G.val)
    (d : Aˣ) (hd : (d:A)∈O) :
    (Nat.card ((B.map (Ideal.Quotient.mk (Ideal.span ({⟨d,hd⟩} : Set O)))).mulVecLin.ker) : ℝ) ≤
      genIndex (d:A)^(k-r) * genIndex G.val.det := by
  let I : Ideal O := Ideal.span {⟨d,hd⟩}
  let : Finite (O⧸I) := integral_principal_quotient_finite O d hd
  let : Finite ((Fin r→O)⧸(B*Y).mulVecLin.range) :=
    integral_cokernel_finite O (B*Y) G hG
  have hnat := correction_kernel_le I B Y hr
  have hreal : (Nat.card ((B.map (Ideal.Quotient.mk I)).mulVecLin.ker) : ℝ) ≤
      (Nat.card (O⧸I) : ℝ)^(k-r) * (Nat.card ((Fin r→O)⧸(B*Y).mulVecLin.range) : ℝ) := by
    exact_mod_cast hnat
  obtain ⟨ho,hc⟩ := (inferInstance : IsAdelic O).isOpen_isCompact
  rw [integral_cokernel_card_eq_genIndex O (B*Y) G hG] at hreal
  have he : genIndex (d:A)=(Nat.card (O⧸I):ℝ) := genIndex_eq_card ho hc hd d.isUnit
  rw [← he] at hreal
  exact hreal

end A32.AnalyticFiniteKernel
