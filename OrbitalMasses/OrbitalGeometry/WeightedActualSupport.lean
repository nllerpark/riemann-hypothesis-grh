-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import New.Spanning.Unfolding.Moments

/-! Actual unipotent support of the recovered Poincare source.
The existing full Bessel intertwiner and stable-amplitude covariance are reused,
not reproved. This file must be checked against the exact A31 project. -/
noncomputable section
namespace New.Filling
open Matrix Complex Module InnerProductSpace EuclideanSpace Finset Fintype Floors
open scoped Classical
attribute [local instance low] Fintype.ofFinite
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape}
  {S : Filling E 𝔰} [S.IsAdmissible] [HasPrimitiveRoot5040 E]

omit [S.IsAdmissible] [HasPrimitiveRoot5040 E] in
/-- Local reuse of the exact reduction calculation from A31 ShellLocal, avoiding
its much larger imports. This elementary identity is not counted as a new result. -/
private lemma reducedChar_of_lift (k : S.latticeStabilizer)
    (hk : k.val ∈ (S.latticeMiddle (𝔸f E)).besselU) :
    S.reducedChar (S.reduction k) = S.unipotentChar k.val := by
  let h : ∃ l : S.latticeStabilizer, l.val ∈ (S.latticeMiddle (𝔸f E)).besselU ∧
    S.reduction l = S.reduction k := ⟨k,hk,rfl⟩
  rw [reducedChar, dite_eq_left h]
  apply unipotentChar_eq_of_mem_principalLevel hk h.choose_spec.1 1
  have hker : k⁻¹*h.choose ∈ S.reduction.ker := by
    simp [MonoidHom.mem_ker, h.choose_spec.2]
  have hp : ((k⁻¹*h.choose : S.latticeStabilizer) : S.GFin) ∈ S.principalLevel :=
    ⟨_,hker,rfl⟩
  simpa using hp


variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] {ρ : Representation ℂ S.ResidueGL V}
  {L : EuclideanSpace ℂ (S.Classes × S.BesselCoord) →ₗ[ℂ] V}


omit [S.IsAdmissible] [HasPrimitiveRoot5040 E] in
/-- The reduced character is nonzero on the actual reduced unipotent group. -/
lemma a32_reducedChar_ne_zero {t : S.ResidueGL}
    (ht : t ∈ S.reducedImage besselU) : S.reducedChar t ≠ 0 := by
  obtain ⟨k,hk,rfl⟩ := ht
  rw [reducedChar_of_lift (S := S) k hk]
  have h : ‖S.unipotentChar k‖ = 1 := norm_selfDualChar
  intro hz
  simp [hz] at h


end New.Filling
