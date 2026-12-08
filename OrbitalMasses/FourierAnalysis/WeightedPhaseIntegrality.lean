-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import New.Spanning.RemainingTerms.FramesOverLattice

/-! Actual source integrality for residual norm-one phases. The class c' may
vary. No assertion is made that all corank-one fibers have this scalar shape. -/
noncomputable section
open scoped Classical
namespace New.Filling
open Matrix NumberField Finset
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}

 theorem a32_N_middle_column_mem [S.IsAdmissible]
    {c c' : S.Classes} {s : S.ResidueGL} {γ : S.G E}
    (hγ : γ ∈ S.termsOver c s c') (i : Fin (𝔰.ϱ+1)) :
    ((↑) : E → 𝔸f E) ∘ ((S.N:E) • (framePartX₀ γ).col i) ∈ S.classLatticeX₀ c := by
  have hz : algebraMap E (𝔸f E) ((S.N:E)*γ.val.val 𝔰.z (𝔰.besselFrame i)) ∈ Ô E := by
    have hi := algebraMap_mem_Ô.mpr ((S.isIntegral_frameProducts hγ 𝔰.top i).neg)
    simpa only [frameProducts_top_apply,neg_mul,neg_neg] using hi
  intro a
  have he : (S.classCoordX₀ c *ᵥ
      (((↑) : E → 𝔸f E) ∘ ((S.N:E) • (framePartX₀ γ).col i))) a =
      (S.N:𝔸f E)*frameMiddle (S.translateByClassReps c c' γ).val.val a i -
        (fromRows (0 : Matrix 𝔰.κ Unit (𝔸f E)) 1) a () *
          algebraMap E (𝔸f E) ((S.N:E)*γ.val.val 𝔰.z (𝔰.besselFrame i)) := by
    rw [frameMiddle_translateByClassReps]
    simp [Matrix.mul_apply,mulVec,dotProduct,framePartX₀,frameMiddle,
      Pi.smul_apply,smul_eq_mul,finAdeleMatrix]
    change (∑ x,S.classCoordX₀ c a x*((S.N:𝔸f E)*algebraMap E (𝔸f E) (γ.val.val (𝔰.indexX₀ x) (𝔰.besselFrame i)))) = _
    simp only [Shape.z,mul_add]
    ring_nf
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring
  change (S.classCoordX₀ c *ᵥ (((↑) : E → 𝔸f E) ∘ ((S.N:E) • (framePartX₀ γ).col i))) a ∈ Ô E
  rw [he]
  apply sub_mem
  · exact mul_mem (natCast_mem _ _) (termsOver.isIntMatrix_translateByClassReps hγ _ _)
  · apply mul_mem _ hz
    cases a <;> simp

 theorem a32_integral_pairing_class_lattice {c : S.Classes} {v w : 𝔰.κ → E}
    (hv : ((↑) : E → 𝔸f E) ∘ v ∈ S.classLatticeX₀ c)
    (hw : ((↑) : E → 𝔸f E) ∘ w ∈ S.classLatticeX₀ c) :
    IsIntegral ℤ (star v ⬝ᵥ w) := by
  let mv : Matrix 𝔰.κ Unit (𝔸f E) := fun a _ => algebraMap E (𝔸f E) (v a)
  let mw : Matrix 𝔰.κ Unit (𝔸f E) := fun a _ => algebraMap E (𝔸f E) (w a)
  have hv' : IsIntMatrix (Ô E) (S.classCoordX₀ c*mv) := by
    intro a _
    exact hv a
  have hw' : IsIntMatrix (Ô E) (S.classCoordX₀ c*mw) := by
    intro a _
    exact hw a
  have h := S.isIntMatrix_conjTranspose_mul_of_classCoordX₀ hv' hw' () ()
  change ∑ a,star (algebraMap E (𝔸f E) (v a))*algebraMap E (𝔸f E) (w a) ∈ Ô E at h
  apply algebraMap_mem_Ô.mp
  change algebraMap E (𝔸f E) (∑ a,star (v a)*w a) ∈ Ô E
  simpa only [map_sum,map_mul,star_algebraMap_finAdele] using h

 theorem a32_integral_N_sq_middle_pairing [S.IsAdmissible]
    {c c' c'' : S.Classes} {s s' : S.ResidueGL} {γ γ' : S.G E}
    (hγ : γ ∈ S.termsOver c s c') (hγ' : γ' ∈ S.termsOver c s' c'')
    (i j : Fin (𝔰.ϱ+1)) :
    IsIntegral ℤ ((S.N:E)^2 * (star ((framePartX₀ γ).col i) ⬝ᵥ (framePartX₀ γ').col j)) := by
  have h := a32_integral_pairing_class_lattice (S.a32_N_middle_column_mem hγ i)
    (S.a32_N_middle_column_mem hγ' j)
  convert h using 1
  simp [dotProduct,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,pow_two]
  congr 1
  ext a
  ring

 theorem a32_integral_phase_denominator [S.IsAdmissible]
    {c c' c'' : S.Classes} {s s' : S.ResidueGL} {γ γ' : S.G E}
    (hγ : γ ∈ S.termsOver c s c') (hγ' : γ' ∈ S.termsOver c s' c'')
    (i : Fin (𝔰.ϱ+1)) {ζ : E}
    (hphase : (framePartX₀ γ').col i=ζ • (framePartX₀ γ).col i) :
    IsIntegral ℤ (((S.N:E)^2 * (star ((framePartX₀ γ).col i) ⬝ᵥ (framePartX₀ γ).col i))*ζ) := by
  have h := S.a32_integral_N_sq_middle_pairing hγ hγ' i i
  rw [hphase] at h
  convert h using 1
  simp [dotProduct,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,Finset.sum_mul]
  congr 1
  ext a
  ring

end New.Filling
