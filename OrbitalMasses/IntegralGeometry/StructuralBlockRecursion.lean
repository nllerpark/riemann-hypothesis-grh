-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.OrbitalGeometry.StructuralAffineOrbit

/-! Exact reassembly of the right-step stabilizer as the next upper-block
problem. This realizes the affine-orbit stabilizer geometrically. -/
noncomputable section
namespace A32.StructuralAffine
variable {K W Z : Type*} [Field K] [AddCommGroup W] [Module K W]
variable [AddCommGroup Z] [Module K Z]

theorem fixes_first_line (d : (K × Z) ≃ₗ[K] (K × Z))
    (hd : d (1,0) = (1,0)) (a : K) : d (a,0) = (a,0) := by
  have h := congrArg (fun p : K × Z => a • p) hd
  simpa only [← map_smul, Prod.smul_mk, smul_eq_mul, mul_one, smul_zero] using h

theorem symm_fixes_first (d : (K × Z) ≃ₗ[K] (K × Z))
    (hd : d (1,0) = (1,0)) : d.symm (1,0) = (1,0) := by
  apply d.injective
  simpa using hd.symm

theorem split_first (d : (K × Z) ≃ₗ[K] (K × Z))
    (hd : d (1,0) = (1,0)) (a : K) (z : Z) :
    d (a,z) = (a,0) + d (0,z) := by
  have h : (a,z) = (a,0) + (0,z) := by simp
  conv_lhs => rw [h, map_add, fixes_first_line d hd]

theorem second_independent_first (d : (K × Z) ≃ₗ[K] (K × Z))
    (hd : d (1,0) = (1,0)) (a : K) (z : Z) :
    (d (a,z)).2 = (d (0,z)).2 := by rw [split_first d hd]; simp

def tailMap (d : (K × Z) ≃ₗ[K] (K × Z)) : Z →ₗ[K] Z :=
  (LinearMap.snd K K Z).comp (d.toLinearMap.comp (LinearMap.inr K K Z))

def firstRow (d : (K × Z) ≃ₗ[K] (K × Z)) : Z →ₗ[K] K :=
  (LinearMap.fst K K Z).comp (d.toLinearMap.comp (LinearMap.inr K K Z))

/-- A linear automorphism fixing the first vector induces an actual invertible
tail map; invertibility is proved, not an extra premise. -/
def tailEquiv (d : (K × Z) ≃ₗ[K] (K × Z)) (hd : d (1,0) = (1,0)) : Z ≃ₗ[K] Z where
  toLinearMap := tailMap d
  invFun := tailMap d.symm
  left_inv z := by
    have h := second_independent_first d.symm (symm_fixes_first d hd)
      (d (0,z)).1 (d (0,z)).2
    simpa [tailMap] using h.symm
  right_inv z := by
    have h := second_independent_first d hd (d.symm (0,z)).1 (d.symm (0,z)).2
    simpa [tailMap] using h.symm

/-- Exact reconstruction of every right block fixing its first vector. -/
theorem upperBlock_reconstruct (d : (K × Z) ≃ₗ[K] (K × Z))
    (hd : d (1,0) = (1,0)) : d = upperBlock (firstRow d) (tailEquiv d hd) := by
  apply LinearEquiv.ext
  rintro ⟨a,z⟩
  rw [split_first d hd]
  apply Prod.ext <;> simp [upperBlock, firstRow, tailEquiv, tailMap]

end A32.StructuralAffine
