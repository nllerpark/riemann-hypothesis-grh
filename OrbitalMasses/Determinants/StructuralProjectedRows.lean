-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.IntegralGeometry.StructuralIntrinsicMove
import OrbitalMasses.Determinants.StructuralRowProjection

/-! A canonically j-generated quotient that faithfully contains the literal
intrinsic row quotient. The scaled prefix is integral by the already proved
source saturation condition. -/
noncomputable section
namespace New.Filling
open NumberField Matrix Module
open scoped Classical
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

def a32ScaledRowPrefix (j : Fin (𝔰.ϱ+2)) (γ : S.G E) :
    S.a32IntrinsicDenominator γ→ₗ[Ô E](Fin j.val→Ô E) where
  toFun v a := ⟨(S.M:𝔸f E)*v.val ⟨a.val,lt_of_lt_of_le a.isLt j.is_le⟩,
    v.property.1 ⟨a.val,lt_of_lt_of_le a.isLt j.is_le⟩⟩
  map_add' v w := by funext a;apply Subtype.ext;change (S.M:𝔸f E)*(v.val _+w.val _)=(S.M:𝔸f E)*v.val _+(S.M:𝔸f E)*w.val _;ring
  map_smul' c v := by funext a;apply Subtype.ext;change (S.M:𝔸f E)*((c:𝔸f E)*v.val _)=(c:𝔸f E)*((S.M:𝔸f E)*v.val _);ring

def a32ProjectedRowModulus (j : Fin (𝔰.ϱ+2)) (γ : S.G E) : Submodule (Ô E) (Fin j.val→Ô E) :=
  ((S.a32IntrinsicRowLattice γ).comap (S.a32IntrinsicDenominator γ).subtype).map
    (S.a32ScaledRowPrefix j γ)

abbrev a32ProjectedRowQuotient (j : Fin (𝔰.ϱ+2)) (γ : S.G E) :=
  (Fin j.val→Ô E) ⧸ S.a32ProjectedRowModulus j γ

def a32IntrinsicToProjected (j : Fin (𝔰.ϱ+2)) (γ : S.G E) :
    S.a32IntrinsicQuotient γ→ₗ[Ô E]S.a32ProjectedRowQuotient j γ :=
  ((S.a32IntrinsicRowLattice γ).comap (S.a32IntrinsicDenominator γ).subtype).mapQ
    (S.a32ProjectedRowModulus j γ) (S.a32ScaledRowPrefix j γ)
    (by intro x hx;exact ⟨x,hx,rfl⟩)

theorem a32_intrinsic_denominator_in_rowspan (γ : S.G E)
    (v : S.a32IntrinsicDenominator γ) :
    v.val∈colSpan (finAdeleMatrix (isotropicRows (S.frameProducts γ)))ᵀ := by
  have hv : (S.M:𝔸f E) • v.val∈colSpan
      (finAdeleMatrix (isotropicRows (S.frameProducts γ)))ᵀ := v.property.2
  have h := Submodule.smul_mem _ ((S.ideleM⁻¹).val) hv
  simpa only [smul_smul,← S.ideleM_val,Units.inv_mul,one_smul] using h

theorem HasCellRank.a32_scaled_row_prefix_injective
    {j : Fin (𝔰.ϱ+2)} {γ : S.G E} (h : S.HasCellRank j γ) :
    Function.Injective (S.a32ScaledRowPrefix j γ) := by
  intro v w he
  apply Subtype.ext
  apply h.a32_rowspan_prefix_injective S (S.a32_intrinsic_denominator_in_rowspan γ v)
    (S.a32_intrinsic_denominator_in_rowspan γ w)
  funext a
  have hae := congrArg Subtype.val (congrFun he a)
  change (S.M:𝔸f E)*v.val _=(S.M:𝔸f E)*w.val _ at hae
  exact (S.ideleM.isUnit.mul_left_cancel (by simpa only [S.ideleM_val,a32RowPrefix,LinearMap.coe_mk,AddHom.coe_mk] using hae))

theorem HasCellRank.a32_intrinsic_to_projected_injective
    {j : Fin (𝔰.ϱ+2)} {γ : S.G E} (h : S.HasCellRank j γ) :
    Function.Injective (S.a32IntrinsicToProjected j γ) := by
  apply (LinearMap.ker_eq_bot).mp
  apply le_antisymm ?_ bot_le
  intro z hz
  obtain ⟨x,rfl⟩ := Submodule.mkQ_surjective
    ((S.a32IntrinsicRowLattice γ).comap (S.a32IntrinsicDenominator γ).subtype) z
  change (S.a32ProjectedRowModulus j γ).mkQ (S.a32ScaledRowPrefix j γ x)=0 at hz
  have hm := (Submodule.Quotient.mk_eq_zero _).mp hz
  obtain ⟨y,hy,hxy⟩ := hm
  have he : y=x := h.a32_scaled_row_prefix_injective S hxy
  rw [he] at hy
  exact (Submodule.Quotient.mk_eq_zero _).mpr hy


end New.Filling
