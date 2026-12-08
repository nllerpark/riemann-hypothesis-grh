-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.FourierAnalysis.KrylovFourierActual

noncomputable section
namespace TrackA42.MatrixFourier
open Finset A32.StructuralFinite A32.AnalyticConjugacyTransfer
open scoped Classical
variable {G G' : Type*} [Group G] [Fintype G] [Group G'] [Fintype G']

/-- Transport of both the tested subgroup and the conjugated function keeps
the counting energy exact for arbitrary subgroups and finite group automorphisms. -/
theorem reindex_subgroup_energy (e : G ≃* G') (H : Subgroup G)
    [Fintype H] [Fintype (H.map e.toMonoidHom)] (f : G → ℂ) :
    countingEnergy (conjugacyAverage H f) =
    countingEnergy (conjugacyAverage (H.map e.toMonoidHom) (f ∘ e.symm)) := by
  let k := H.equivMapOfInjective e.toMonoidHom e.injective
  apply Fintype.sum_equiv e.toEquiv
  intro x
  have hsum : (∑ h : H, f (h.val*x*h.val⁻¹)) =
     ∑ h : H.map e.toMonoidHom, f (e.symm (h.val * e x * h.val⁻¹)) := by
    apply Fintype.sum_equiv k.toEquiv
    intro h
    have hh : (k h).val = e h.val := rfl
    change _ = f (e.symm ((k h).val * e x * (k h).val⁻¹))
    rw [hh]; simp
  have hcard := Fintype.card_congr k.toEquiv
  simp only [conjugacyAverage,Function.comp_apply,MulEquiv.toEquiv_eq_coe,EquivLike.coe_coe]
  rw [hsum,hcard]

end TrackA42.MatrixFourier

namespace New.Filling
open Matrix NumberField TrackA42.MatrixFourier A32.StructuralFinite A32.AnalyticConjugacyTransfer
open scoped Classical
attribute [local instance low] Fintype.ofFinite
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)


end New.Filling
