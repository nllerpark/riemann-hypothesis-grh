-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Determinants.StructuralActualPrefixDirections
import OrbitalMasses.IntegralGeometry.StructuralKernelAverage

/-! Exact original shallow directional counts and weighted averages. -/
noncomputable section
namespace New.Filling
open NumberField Matrix Finset Fintype A32.StructuralPrefix
open scoped Classical BigOperators
attribute [local instance low] Fintype.ofFinite
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

def a32MinorDirectionFixed (w : S.chosenPlaces 0) (l : Fin 𝔰.n)
    (o : Bool) (s : S.ResidueGL) (v : Fin l.castSucc → ResField w.val) : Prop :=
  (if o then minorDual w l else minorFrame w l) *ᵥ v =
    (if o then (invTransposeGL (s 0 w)).val else (s 0 w).val) *ᵥ
      ((if o then minorDual w l else minorFrame w l) *ᵥ v)

def a32MinorDirectionRank (w : S.chosenPlaces 0) (l : Fin 𝔰.n) (o : Bool) (s : S.ResidueGL) : ℕ :=
  S.a32PrefixFixedRank s (⟨0,w⟩,o) (S.a32MinorPrefix w l)

def a32ShallowDirectionAverage (w : S.chosenPlaces 0) (l : Fin 𝔰.n)
    (o : Bool) (Θ : S.ResidueGL → ℝ) : ℝ :=
  𝔼 v : Fin l.castSucc → ResField w.val,
    ∑ s : S.ResidueGL with v ≠ 0 ∧ S.a32MinorDirectionFixed w l o s v, Θ s

theorem a32_nonzero_minor_direction_iff_kernel (w : S.chosenPlaces 0) (l : Fin 𝔰.n)
    (o : Bool) (s : S.ResidueGL) (v : Fin l.castSucc → ResField w.val) :
    (v ≠ 0 ∧ S.a32MinorDirectionFixed w l o s v) ↔
      (v ≠ 0 ∧ ((frameImage (S.actionAt s (⟨0,w⟩,o))).mulVecLin.comp (S.a32MinorPrefix w l) -
        (frameImage (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (ResField w.val))).mulVecLin.comp
          (S.a32MinorPrefix w l)) v = 0) := by
  exact and_congr_right fun hv =>
    (S.a32_minor_direction_iff_kernel w l o s v hv).trans LinearMap.mem_ker

/-- Counts the original vectors, not lines or conjugacy classes. -/
theorem a32_card_minor_direction (w : S.chosenPlaces 0) (l : Fin 𝔰.n)
    (o : Bool) (s : S.ResidueGL) :
    Nat.card {v : Fin l.castSucc → ResField w.val //
      v ≠ 0 ∧ S.a32MinorDirectionFixed w l o s v} =
        S.levelPrime 0 ^ (S.a32MinorDirectionRank w l o s) - 1 := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight (S.a32_nonzero_minor_direction_iff_kernel w l o s)),
    card_nonzero_kernel,← Nat.card_eq_fintype_card,S.card_resField_eq_levelPrime]
  rfl

set_option maxHeartbeats 1000000 in
/-- Actual directional weighted average, including the zero vector test valued
at zero. The denominator is q^l exactly. Arbitrary real weights are allowed. -/
theorem a32_shallow_direction_average_eq (w : S.chosenPlaces 0) (l : Fin 𝔰.n)
    (o : Bool) (Θ : S.ResidueGL → ℝ) :
    S.a32ShallowDirectionAverage w l o Θ =
      (∑ s : S.ResidueGL,
        ((S.levelPrime 0 : ℝ)^(S.a32MinorDirectionRank w l o s)-1)*Θ s) /
          (S.levelPrime 0 : ℝ)^l.val := by
  unfold a32ShallowDirectionAverage
  simp_rw [S.a32_nonzero_minor_direction_iff_kernel]
  let F (s : S.ResidueGL) : (Fin l.castSucc → ResField w.val) →ₗ[ResField w.val]
      (𝔰.BesselIndex → ResField w.val) :=
    (frameImage (S.actionAt s (⟨0,w⟩,o))).mulVecLin.comp (S.a32MinorPrefix w l) -
      (frameImage (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (ResField w.val))).mulVecLin.comp
        (S.a32MinorPrefix w l)
  have h := nonzero_kernel_weighted_average (K := ResField w.val) (l := l.castSucc.val)
    (V := 𝔰.BesselIndex → ResField w.val) (I := S.ResidueGL) F Θ
  rw [← Nat.card_eq_fintype_card,S.card_resField_eq_levelPrime] at h
  simpa only [a32MinorDirectionRank,a32PrefixFixedRank,F,Fin.val_castSucc] using h

end New.Filling
