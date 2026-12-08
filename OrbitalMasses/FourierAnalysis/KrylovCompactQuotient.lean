-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.OrbitalGeometry.PairCompactReduction

noncomputable section
namespace New.Filling
open NumberField Matrix Finset Fintype Floors Subgroup IntegralPlace MeasureTheory PlaceData
open A32.AnalyticConjugacyTransfer A32.StructuralFinite
open scoped Classical BigOperators ENNReal
attribute [local instance low] Fintype.ofFinite
variable {E : Type} {𝔰 : Shape} [Field E] [CMType E] {S : Filling E 𝔰}
  {T : Finset (FinPlace E)} [T.StarStable] {P : IntegralPlace (LocProd T)}
  {F : PlaceData (Fin (𝔰.k-(6*𝔰.ϱ+13))) (S.latticeMiddle (LocProd T)) (𝔰.ϱ+1+2*𝔰.ϱ+5)}

private theorem finset_energy {G : Type*} [Group G] [Fintype G] (H : Subgroup G) [Fintype H] (f : G → ℂ) :
    let U := (H : Set G).toFinset
    (∑ s : G, ‖(U.card : ℝ)⁻¹ • ∑ t ∈ U, f (t*s*t⁻¹)‖^2) = countingEnergy (conjugacyAverage H f) := by
  intro U
  apply Finset.sum_congr rfl; intro s _
  have he : (∑ t ∈ U, f (t*s*t⁻¹)) = ∑ t : H, f (t.val*s*t.val⁻¹) :=
    Finset.sum_subtype U (fun t ↦ Set.mem_toFinset) _
  have hc : U.card = Fintype.card H := Set.toFinset_card _
  simp only [conjugacyAverage,he,hc,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast]

set_option maxHeartbeats 1700000 in
private theorem pair_compact_bochner (h : S.IsFillingData T F) {i : Fin 2} (w : S.chosenPlaces i)
    (Z : F.IntermediateGroup) (H : Subgroup (GL 𝔰.BesselIndex (ResField w.val))) [Fintype H]
    (π : S.integralGroupAt T →* GL 𝔰.BesselIndex (ResField w.val)) (hs : Function.Surjective π)
    (hk : π.ker = F.congruenceSubgroup.subgroupOf (S.integralGroupAt T))
    (ph : ∀ x : S.integralGroupAt T, extendedBesselChar F.levelUnit x.val =
        S.reducedChar (Pi.mulSingle i (Pi.mulSingle w (π x))))
    (fix : H.comap π = Z.val.subgroupOf (S.integralGroupAt T)) :
    (∫ x in (S.integralGroupAt T : Set _),
      ‖∫ y in (Z.val : Set _), extendedBesselChar F.levelUnit (y*x*y⁻¹) ∂F.groupMeasure‖^2
        ∂F.groupMeasure) =
      (F.groupMeasure.real Z.val)^2 * F.groupMeasure.real F.congruenceSubgroup *
         countingEnergy (conjugacyAverage H (fun s ↦ S.reducedChar (Pi.mulSingle i (Pi.mulSingle w s)))) := by
  let K := S.integralGroupAt T
  let μ := F.groupMeasure.comap K.subtype
  let G := GL 𝔰.BesselIndex (ResField w.val)
  let f (s : G) := S.reducedChar (Pi.mulSingle i (Pi.mulSingle w s))
  let U := (H : Set G).toFinset
  have hK : MeasurableSet (K : Set (S.latticeMiddle (LocProd T)).G) :=
    measurableSet_unitaryLevel (g:=1) (T:=S.latticeMiddle (LocProd T))
  have hem : MeasurableEmbedding K.subtype := .subtype_coe hK
  let := h.isHaarMeasure_groupMeasure
  have : μ.IsMulLeftInvariant := .comap _ hem
  let : MeasurableSpace G := ⊤
  let : MeasurableSingletonClass G := ⟨fun _ ↦ trivial⟩
  have hp : Measurable (π : K → G) := by
    apply measurable_to_countable'
    intro s
    obtain ⟨g,rfl⟩ := hs s
    have hset : π ⁻¹' {π g} = (fun x : K ↦ g.val⁻¹*x.val) ⁻¹' (F.congruenceSubgroup : Set _) := by
      ext x
      change π x = π g ↔ g.val⁻¹*x.val ∈ F.congruenceSubgroup
      have hx : g⁻¹*x ∈ π.ker ↔ g.val⁻¹*x.val ∈ F.congruenceSubgroup := by rw [hk]; rfl
      rw [MonoidHom.mem_ker,map_mul,map_inv,inv_mul_eq_one] at hx
      exact eq_comm.trans hx
    rw [hset]; exact measurableSet_unitaryLevel.preimage (by fun_prop)
  have hpre : π ⁻¹' (U : Set G) = K.subtype ⁻¹' (Z.val : Set _) := by
    ext x
    simp only [U,Set.coe_toFinset,Set.mem_preimage]
    exact SetLike.ext_iff.mp fix x
  have image_pre (L : Subgroup (S.latticeMiddle (LocProd T)).G) (hL : L ≤ K) :
      K.subtype '' (K.subtype ⁻¹' (L : Set _)) = (L : Set _) := by
    ext x
    exact ⟨fun ⟨y,hy,hyx⟩ ↦ hyx ▸ hy,fun hx ↦ ⟨⟨x,hL hx⟩,hx,rfl⟩⟩
  have hvolZ : μ.real (π ⁻¹' (U : Set _)) = F.groupMeasure.real Z.val := by
    rw [hpre,measureReal_def,show μ = F.groupMeasure.comap K.subtype from rfl,
      hem.comap_apply,image_pre Z.val Z.prop.2]; rfl
  have hvolC : μ.real (π.ker : Set _) = F.groupMeasure.real F.congruenceSubgroup := by
    rw [hk,measureReal_def,show μ = F.groupMeasure.comap K.subtype from rfl,
      hem.comap_apply]
    change (F.groupMeasure (K.subtype '' (K.subtype ⁻¹' (F.congruenceSubgroup : Set _)))).toReal = _
    rw [image_pre _ unitaryLevel_le_unitaryLevel_one]; rfl
  have hpush : μ.map K.subtype = F.groupMeasure.restrict K := map_comap_subtype_coe hK _
  let A (x y : (S.latticeMiddle (LocProd T)).G) := extendedBesselChar F.levelUnit (y*x*y⁻¹)
  have inner (x : K) :
      (∫ y in π ⁻¹' (U : Set _), f (π (y*x*y⁻¹)) ∂μ) =
        ∫ y in (Z.val : Set _), A x.val y ∂F.groupMeasure := by
    have hphase (t : K) : f (π t) = extendedBesselChar F.levelUnit t.val := (ph t).symm
    simp_rw [hphase]
    change (∫ y in π ⁻¹' (U : Set _), A x.val (K.subtype y) ∂μ) = _
    rw [hpre,← hem.setIntegral_map,hpush,Measure.restrict_restrict_of_subset Z.prop.2]
  have hU : U.Nonempty := ⟨1,Set.mem_toFinset.mpr H.one_mem⟩
  have eqn := TrackA33.compact_orbital_normalized μ π hp hs U hU f
  rw [hvolZ,hvolC] at eqn
  simp_rw [inner] at eqn
  have ee := finset_energy H f
  change (∑ s : G, ‖(U.card:ℝ)⁻¹ • ∑ t ∈ U,f (t*s*t⁻¹)‖^2) = _ at ee
  rw [ee] at eqn
  exact (integral_subtype_comap hK
    (fun x ↦ ‖∫ y in (Z.val : Set _), A x y ∂F.groupMeasure‖^2)).symm.trans eqn

set_option maxHeartbeats 1700000 in
/-- Orbital mass on the actual selected pair, for a measured compact group
mapping onto its finite residue group. Original volumes and unnormalized
counting energy are retained; the noncompact cancellation is proved. -/
theorem IsFillingData.a42MeasuredFinitePair (h : S.IsFillingData T F) {i : Fin 2} (w : S.chosenPlaces i)
    (hw : w.val ∈ T) (hpair : ∀ v ∈ T, v = w ∨ star v = w)
    (Z : F.IntermediateGroup) (H : Subgroup (GL 𝔰.BesselIndex (ResField w.val))) [Fintype H]
    (π : S.integralGroupAt T →* GL 𝔰.BesselIndex (ResField w.val)) (hs : Function.Surjective π)
    (hk : π.ker = F.congruenceSubgroup.subgroupOf (S.integralGroupAt T))
    (ph : ∀ x : S.integralGroupAt T, extendedBesselChar F.levelUnit x.val =
        S.reducedChar (Pi.mulSingle i (Pi.mulSingle w (π x))))
    (fix : H.comap π = Z.val.subgroupOf (S.integralGroupAt T)) :
    F.massIntegral Z.val = (F.groupMeasure Z.val)^2 * F.groupMeasure F.congruenceSubgroup *
      ENNReal.ofReal (countingEnergy (conjugacyAverage H (fun s ↦ S.reducedChar (Pi.mulSingle i (Pi.mulSingle w s))))) := by
  let K := S.integralGroupAt T
  let a := fun x : (S.latticeMiddle (LocProd T)).G ↦
    ∫ y in (Z.val : Set _), extendedBesselChar F.levelUnit (y*x*y⁻¹) ∂F.groupMeasure
  have hK : F.groupMeasure K < ⊤ := lt_top_iff_ne_top.mpr (h.groupMeasure_ne_top le_rfl)
  have hZ : F.groupMeasure Z.val < ⊤ := lt_top_iff_ne_top.mpr (h.groupMeasure_ne_top Z.prop.2)
  let : IsFiniteMeasure (F.groupMeasure.restrict K) := isFiniteMeasure_restrict.2 hK.ne
  let : IsFiniteMeasure (F.groupMeasure.restrict (Z.val : Set _)) := isFiniteMeasure_restrict.2 hZ.ne
  have ha : IntegrableOn (fun x ↦ ‖a x‖^2) K F.groupMeasure := by
    refine Integrable.of_bound ?_ ((F.groupMeasure.real Z.val)^2) ?_
    · have hf : StronglyMeasurable (Function.uncurry fun x y : (S.latticeMiddle (LocProd T)).G ↦
          extendedBesselChar F.levelUnit (y*x*y⁻¹)) := by
        apply Continuous.stronglyMeasurable
        unfold Function.uncurry
        exact continuous_extendedBesselChar.comp (by fun_prop)
      exact ((hf.integral_prod_right (ν:=F.groupMeasure.restrict Z.val)).norm.pow 2).aestronglyMeasurable
    · apply Filter.Eventually.of_forall
      intro x
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      gcongr
      exact (norm_setIntegral_le_of_norm_le_const hZ (C:=1) (fun _ _ ↦ norm_extendedBesselChar_le_one)).trans_eq (one_mul _)
  have conv := ofReal_integral_eq_lintegral_ofReal ha (Filter.Eventually.of_forall (fun x ↦ sq_nonneg ‖a x‖))
  rw [h.a42SelectedMassIntegral_eq_compact w hw hpair Z]
  change (∫⁻ x in (K : Set _), ‖a x‖ₑ^2 ∂F.groupMeasure) = _
  rw [show (∫⁻ x in (K : Set _), ‖a x‖ₑ^2 ∂F.groupMeasure) =
    ENNReal.ofReal (∫ x in (K : Set _), ‖a x‖^2 ∂F.groupMeasure) by
      simpa only [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm] using conv.symm]
  rw [show (∫ x in (K : Set _), ‖a x‖^2 ∂F.groupMeasure) = _ from pair_compact_bochner h w Z H π hs hk ph fix]
  simp only [Measure.real, ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg),
    ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (h.groupMeasure_ne_top unitaryLevel_le_unitaryLevel_one),
    ENNReal.ofReal_toReal hZ.ne]

end New.Filling

namespace New.Filling
open NumberField Matrix Finset Fintype Floors Subgroup IntegralPlace MeasureTheory PlaceData
open A32.AnalyticConjugacyTransfer A32.StructuralFinite
open scoped Classical BigOperators ENNReal
attribute [local instance low] Fintype.ofFinite
variable {E : Type} {𝔰 : Shape} [Field E] [CMType E] [WeilData E] {S : Filling E 𝔰} [S.IsAdmissible]
  {T : Finset (FinPlace E)} [T.StarStable] {P : IntegralPlace (LocProd T)}
  {F : PlaceData (Fin (𝔰.k-(6*𝔰.ϱ+13))) (S.latticeMiddle (LocProd T)) (𝔰.ϱ+1+2*𝔰.ϱ+5)}

set_option maxHeartbeats 1800000 in
/-- Both original orbital masses at the actual selected pair, on the very
same Haar measure and with the exact common principal-congruence volume. -/
theorem IsFillingData.a42CanonicalPairMasses (h : S.IsFillingData T F)
    (w : S.chosenPlaces 0) (d : S.FrameVector w) (hw : w.val ∈ T) (hpair : ∀ v ∈ T, v = w ∨ star v = w) :
    let Z := S.canonicalPairFixer T w d
    let K := S.integralGroupAt T
    let H := TrackA42.PairCompact.orientedFixer S w d
    let f := fun s : GL 𝔰.BesselIndex (ResField w.val) ↦ S.reducedChar (Pi.mulSingle 0 (Pi.mulSingle w s))
    (F.massIntegral Z = (F.groupMeasure Z)^2 * F.groupMeasure F.congruenceSubgroup *
      ENNReal.ofReal (countingEnergy (conjugacyAverage H f))) ∧
    (F.massIntegral K = (F.groupMeasure K)^2 * F.groupMeasure F.congruenceSubgroup *
      ENNReal.ofReal (countingEnergy (conjugacyAverage ⊤ f))) := by
  intro Z K H f
  obtain ⟨π,hs,hk,_,ph,fix⟩ := TrackA42.PairCompact.data S w hw hpair h
  let Z' : F.IntermediateGroup := ⟨Z,h.canonicalPairFixer_between w d hw⟩
  let K' : F.IntermediateGroup := ⟨K,unitaryLevel_le_unitaryLevel_one,le_rfl⟩
  constructor
  · exact h.a42MeasuredFinitePair w hw hpair Z' H π hs hk ph (fix d)
  · apply h.a42MeasuredFinitePair w hw hpair K' ⊤ π hs hk ph
    ext x
    exact ⟨fun _ ↦ x.prop, fun _ ↦ trivial⟩

end New.Filling
