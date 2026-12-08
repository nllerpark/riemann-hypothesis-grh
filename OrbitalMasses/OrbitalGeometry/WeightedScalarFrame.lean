-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Determinants.WeightedScalarAtChosen
import New.Spanning.Unfolding.SquareExpansion

noncomputable section
open scoped BigOperators
open Matrix Finset
namespace A32.WeightedScalarFrame

/-- A scalar multiple of an upper-unitriangular matrix has a nonzero fixed
vector only when the scalar is one. This costs no dimension-dependent bound. -/
theorem scalar_eq_one_of_upper_fixed {F : Type*} [Field F] {n : ℕ}
    (U : Matrix (Fin n) (Fin n) F)
    (hU : ∀ a b, b ≤ a → U a b = (1 : Matrix (Fin n) (Fin n) F) a b)
    {x : Fin n → F} (hx : x ≠ 0) {z : F} (hfix : (z • U) *ᵥ x = x) : z = 1 := by
  classical
  have hex : ∃ a, x a ≠ 0 := by
    by_contra! he
    exact hx (funext he)
  let B : Finset (Fin n) := univ.filter fun a => x a ≠ 0
  have hB : B.Nonempty := by
    obtain ⟨a, ha⟩ := hex
    exact ⟨a, by simp [B, ha]⟩
  let a := B.max' hB
  have ha : x a ≠ 0 := (mem_filter.mp (B.max'_mem hB)).2
  have hgt (b : Fin n) (hb : a < b) : x b = 0 := by
    by_contra hne
    have hba : b ≤ a := B.le_max' b (by simp [B, hne])
    exact (not_le_of_gt hb) hba
  have hUx : (U *ᵥ x) a = x a := by
    change (∑ b, U a b * x b) = x a
    rw [sum_eq_single a]
    · rw [hU a a le_rfl]
      simp
    · intro b _ hba
      rcases lt_or_gt_of_ne hba with hlt | hgt'
      · rw [hU a b hlt.le]
        simp [one_apply, Ne.symm hba]
      · rw [hgt b hgt']
        simp
    · simp
  have he := congrFun hfix a
  rw [smul_mulVec, Pi.smul_apply, smul_eq_mul, hUx] at he
  exact (mul_eq_right₀ ha).mp he
end A32.WeightedScalarFrame

namespace New.Filling
open NumberField
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}

/-- The reduced Bessel group acts upper-unitriangularly on its frame
coordinates, including every proper isotropic prefix. -/
theorem a32_reduced_bessel_frame_upper {t : S.ResidueGL}
    (ht : t ∈ S.reducedImage besselS) (i : Fin 2) (w : S.chosenPlaces i)
    (a b : Fin (𝔰.ϱ+1)) (hab : b ≤ a) :
    (t i w).val (𝔰.besselFrame a) (𝔰.besselFrame b) =
      (1 : Matrix (Fin (𝔰.ϱ+1)) (Fin (𝔰.ϱ+1)) (ResField w.1)) a b := by
  obtain ⟨k, hk, rfl⟩ := ht
  have he := (mem_besselS_iff_frameImage.mp hk) (𝔰.besselFrame a) b
    (by rw [level_besselFrame]; exact hab)
  have hr := reduction_apply_congr (S := S) 1 i w he
  simpa [one_apply, besselFrame_injective.eq_iff] using hr

/-- A single-site nonzero frame-vector fixer avoids scalar Bessel cosets.
The vector may lie in ANY proper prefix; no conditions at other sites enter. -/
theorem a32_single_frame_vector_avoidsScalarCosets (i : Fin 2) (w : S.chosenPlaces i)
    (d : Fin (𝔰.ϱ+1) → ResField w.1) (hd : d ≠ 0) :
    S.AvoidsScalarCosets {s : S.ResidueGL |
      (s i w).val *ᵥ frameImage 1 *ᵥ d = frameImage 1 *ᵥ d} := by
  rintro ζ h_int hζ hne s hs ⟨t, ht, hcoset⟩
  apply hne
  apply S.a32_eq_one_of_single_reduceAt_scalar_eq_one hζ h_int i w
  let U : Matrix (Fin (𝔰.ϱ+1)) (Fin (𝔰.ϱ+1)) (ResField w.1) :=
    (t i w).val.submatrix 𝔰.besselFrame 𝔰.besselFrame
  apply A32.WeightedScalarFrame.scalar_eq_one_of_upper_fixed U
    (fun a b hab => S.a32_reduced_bessel_frame_upper ht i w a b hab) hd
  change (s i w).val *ᵥ frameImage 1 *ᵥ d = frameImage 1 *ᵥ d at hs
  rw [mulVec_frameImage_one_mulVec] at hs
  ext a
  have he := congrFun hs (𝔰.besselFrame a)
  simpa [U, frameImage, Matrix.mulVec, dotProduct, hcoset i w, Matrix.smul_apply, smul_eq_mul,
    one_apply, besselFrame_injective.eq_iff, Finset.mul_sum] using he

end New.Filling
