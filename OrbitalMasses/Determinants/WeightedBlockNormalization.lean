-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.OrbitalGeometry.WeightedActualCutoffTail
import OrbitalMasses.Determinants.WeightedScalarDual

/-! Exact conversion between the canonical shallow arithmetic weights,
class/reduction block energies, and the actual Poincare remainder.
These are identities, not a new estimate of the remainder. -/
noncomputable section
open scoped Classical BigOperators
namespace New.Filling
open Matrix Finset InnerProductSpace
attribute [local instance low] Fintype.ofFinite
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

/-- Finite Fubini with precisely one covolume square. -/
theorem a32_weighted_blocks_eq_singletons {V : Type*} [NormedAddCommGroup V]
    (w : S.ResidueGL → ℝ) (A : S.Classes → S.ResidueGL → S.Classes → V) :
    S.a32WeightedSecondMoment w A Set.univ =
      ∑ s : S.ResidueGL, w s * S.secondMoment A {s} := by
  simp only [a32WeightedSecondMoment,secondMoment,Set.mem_univ,
    Set.mem_singleton_iff,Finset.sum_filter,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.mul_sum]
  calc _ = ∑ c : S.Classes, ∑ s : S.ResidueGL, ∑ c' : S.Classes,
      w s * (‖A c s c'‖^2/S.unipotentCovolume^2) := by
        apply Finset.sum_congr rfl
        intro c _
        exact Finset.sum_comm
       _ = _ := Finset.sum_comm

/-- The actual two-direction incidence price equals the all-site block weight. -/
theorem a32_total_shallow_price_eq (Θ : S.ResidueGL → ℝ) :
    (∑ l : Fin 𝔰.n,∑ w : S.chosenPlaces 0,
      ((S.levelPrime 0 : ℝ)^l.val*Real.sqrt ((S.levelPrime 0 : ℝ)^𝔰.r)/(S.levelPrime 0))*
        ((S.a32ShallowDirectionAverage w l false Θ+
          S.a32ShallowDirectionAverage w l true Θ)/2)) =
      ∑ s : S.ResidueGL,
        (∑ l : Fin 𝔰.n,∑ w : S.chosenPlaces 0,S.a32ActualShallowWeight w l s)*Θ s := by
  simp_rw [S.a32_actual_shallow_price_eq,Finset.sum_mul]
  calc _ = ∑ l : Fin 𝔰.n,∑ s : S.ResidueGL,∑ w : S.chosenPlaces 0,
      S.a32ActualShallowWeight w l s*Θ s := by
        apply Finset.sum_congr rfl
        intro l _
        exact Finset.sum_comm
       _ = _ := Finset.sum_comm

variable [S.IsAdmissible] [HasPrimitiveRoot5040 E]

/-- Exact amplitude reduction inside every original shallow directional test. -/
theorem a32_shallow_compl_eq_remaining (w : S.chosenPlaces 0) (l : Fin 𝔰.n)
    (o : Bool) (side : FullOrCut) :
    S.a32ShallowDirectionAverage w l o
      (fun s => S.secondMoment (S.amplitudeSum side (S.ratMiddle E).besselSᶜ) {s}) =
    S.a32ShallowDirectionAverage w l o
      (fun s => S.secondMoment (S.amplitudeSum side S.remainingTerms) {s}) := by
  unfold a32ShallowDirectionAverage
  apply Finset.expect_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro s hs
  obtain ⟨hv,hfix⟩ := (Finset.mem_filter.mp hs).2
  have hmem := (S.a32_minor_direction_iff_vectorFixer w l o s v hv).mp hfix
  have he (c c' : S.Classes) := S.a32_vectorFixer_amplitude_eq w _ hmem side c c'
  simp only [secondMoment,Set.mem_singleton_iff,Finset.sum_filter,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,he]

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] {ρ : Representation ℂ S.ResidueGL V}
  {P : EuclideanSpace ℂ (S.Classes × S.BesselCoord) →ₗ[ℂ] V}

/-- No source normalization, class cardinality or Bessel factor is omitted. -/
theorem HasAmplitudeBlocks.a32_weighted_remainder_eq_blocks
    (hP : S.HasAmplitudeBlocks ρ P) (w : S.ResidueGL → ℝ) :
    (∑ s : S.ResidueGL,w s*
      hilbertSchmidtNorm (P.adjoint ∘ₗ ρ s ∘ₗ P-S.besselTranslate s)^2) =
      S.a32WeightedSecondMoment w
        (S.amplitudeSum .full (S.ratMiddle E).besselSᶜ) Set.univ := by
  rw [S.a32_weighted_blocks_eq_singletons]
  simp_rw [hP.hilbertSchmidtNorm_sub_besselTranslate_sq]

/-- The canonical all-order, all-first-prime weighted remainder is exactly
its original remainingTerms block energy, not merely bounded by it. -/
theorem HasAmplitudeBlocks.a32_canonical_remainder_eq_remaining_blocks
    (hP : S.HasAmplitudeBlocks ρ P) :
    (∑ s : S.ResidueGL,
      (∑ l : Fin 𝔰.n,∑ w : S.chosenPlaces 0,S.a32ActualShallowWeight w l s)*
        hilbertSchmidtNorm (P.adjoint ∘ₗ ρ s ∘ₗ P-S.besselTranslate s)^2) =
      S.a32WeightedSecondMoment
        (fun s => ∑ l : Fin 𝔰.n,∑ w : S.chosenPlaces 0,S.a32ActualShallowWeight w l s)
        (S.amplitudeSum .full S.remainingTerms) Set.univ := by
  rw [hP.a32_weighted_remainder_eq_blocks,S.a32_weighted_blocks_eq_singletons,
    S.a32_weighted_blocks_eq_singletons,← S.a32_total_shallow_price_eq,
    ← S.a32_total_shallow_price_eq]
  simp_rw [S.a32_shallow_compl_eq_remaining]

end New.Filling
