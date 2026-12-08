-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Determinants.WeightedCorrectionBudget

/-! Explicit source premises for the finite correction quotient. In
particular the modulus is integral, not merely nonzero. -/
noncomputable section
open scoped Classical
namespace New.Filling
open Matrix NumberField Module
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

 theorem a32_integral_correction_modulus [S.IsAdmissible]
    {c c' : S.Classes} {s : S.ResidueGL} {γ : S.G E}
    (hγ : γ ∈ S.termsOver c s c') :
    IsIntegral ℤ ((S.M:E)*(S.frameProducts γ).det) :=
  (isIntegral_natCast S.M).mul (IsIntegral.det (S.isIntegral_frameProducts hγ))

 theorem a32_correction_modulus_ne_zero {γ : S.G E} (hδ : S.termDisc γ ≠ 0) :
    (S.M:E)*(S.frameProducts γ).det ≠ 0 := by
  have hM : (S.M:E) ≠ 0 := by
    exact_mod_cast Nat.mul_ne_zero (S.levelPrime_prime_and_ne 0).1.ne_zero
      (S.levelPrime_prime_and_ne 1).1.ne_zero
  exact mul_ne_zero hM (S.hasCellRank_last hδ).leadingMinor_ne_zero

 theorem a32_correction_modulus_preserves_lattice [S.IsAdmissible]
    {c c' : S.Classes} {s : S.ResidueGL} {γ : S.G E}
    (hγ : γ ∈ S.termsOver c s c') (L : Submodule (Ô E) (𝔰.κ → 𝔸f E))
    {v : 𝔰.κ → 𝔸f E} (hv : v ∈ L) :
    algebraMap E (𝔸f E) ((S.M:E)*(S.frameProducts γ).det) • v ∈ L := by
  have hd := algebraMap_mem_Ô.mpr (S.a32_integral_correction_modulus hγ)
  exact L.smul_mem (⟨algebraMap E (𝔸f E) ((S.M:E)*(S.frameProducts γ).det),hd⟩ : Ô E) hv

end New.Filling

namespace New
open Matrix NumberField Filling
variable {E : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E]
variable {κ : Type} [Fintype κ] {r : ℕ}

 theorem a32_gram_index_eq_discriminant_sq {y : Matrix κ (Fin r) E}
    (hy : HasLeftInv y) (a : GL (Fin r) (𝔸f E)) :
    genIndex ((finAdeleMatrix y*a.val)ᴴ*(finAdeleMatrix y*a.val)).det =
      discriminant r (colLattice (Ô E) (finAdeleMatrix y*a.val))^2 := by
  have hL : IsLatticeOfRank r (colLattice (Ô E) (finAdeleMatrix y*a.val)) := ⟨y,a,hy,rfl⟩
  have hpos := hL.discriminant_pos
  rw [discriminant_colLattice hy a] at hpos ⊢
  exact (Real.sq_sqrt (Real.sqrt_pos.mp hpos).le).symm

 theorem a32_gram_determinant_isUnit {y : Matrix κ (Fin r) E}
    (hy : HasLeftInv y) (a : GL (Fin r) (𝔸f E)) :
    IsUnit ((finAdeleMatrix y*a.val)ᴴ*(finAdeleMatrix y*a.val)).det := by
  have hL : IsLatticeOfRank r (colLattice (Ô E) (finAdeleMatrix y*a.val)) := ⟨y,a,hy,rfl⟩
  apply genIndex.apply_ne_zero_iff.mp
  rw [a32_gram_index_eq_discriminant_sq hy a]
  exact pow_ne_zero _ hL.discriminant_pos.ne'

end New
