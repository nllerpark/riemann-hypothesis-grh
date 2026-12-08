import OrbitalMasses.OrbitalGeometry.Adelic
import OrbitalMasses.OrbitalGeometry.CompactOrbital
import New.Spanning.Unfolding.Moments

noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 300000
namespace New.Filling
open NumberField Matrix Finset Fintype Floors Subgroup IntegralPlace MeasureTheory
open scoped Classical
attribute [local instance low] Fintype.ofFinite
variable {E : Type} {𝔰 : Shape} [Field E] [CMType E] [WeilData E]
variable {S : Filling E 𝔰} [S.IsAdmissible] {T : Finset (FinPlace E)} [T.StarStable]
  [P : IntegralPlace (LocProd T)]
variable {F : PlaceData (Fin (𝔰.k - (6 * 𝔰.ϱ + 13))) (S.latticeMiddle (LocProd T))
  (𝔰.ϱ + 1 + 2 * 𝔰.ϱ + 5)} [hT : Fact (S.ideleM⁻¹.val ∈ integralOff T)]
variable (h : S.IsFillingData T F)

abbrev integralGroupAt (S : Filling E 𝔰) (T : Finset (FinPlace E)) [T.StarStable]
    [P : IntegralPlace (LocProd T)] :=
  unitaryLevel P.integers 1 (S.latticeMiddle (LocProd T)).splitGram

/-- The actual reduction descends to the integral group over the selected places.
It recognizes the original phase, the congruence kernel, every residue fiber and
the lift-defined least fixer at once. -/
theorem IsFillingData.exists_compactReduction :
    ∃ π : S.integralGroupAt T →* S.ResidueGL, Function.Surjective π ∧
      (π.ker = F.congruenceSubgroup.subgroupOf (S.integralGroupAt T)) ∧
      (∀ g, MeasurableSet (π ⁻¹' {g})) ∧
      (∀ x : S.integralGroupAt T, extendedBesselChar F.levelUnit x.val = S.reducedChar (π x)) ∧
      (∀ (J : Finset (S.chosenPlaces 0)) (d : ∀ w : S.chosenPlaces 0, S.FrameVector w),
        (S.fixer J d).comap π =
          (h.leastFixerGroup J d hT.out).val.subgroupOf (S.integralGroupAt T)) := by
  let p := (S.toPlaces T).comp S.latticeStabilizer.subtype
  have hr : p.range = S.integralGroupAt T := range_toPlaces_latticeStabilizer
  have lift (x : S.integralGroupAt T) : ∃ a : S.latticeStabilizer, p a = x.val :=
    hr.ge x.prop
  let σ (x : S.integralGroupAt T) := (lift x).choose
  have hσ (x : S.integralGroupAt T) : p (σ x) = x.val := (lift x).choose_spec
  have same {a b : S.latticeStabilizer} (hab : p a = p b) : S.reduction a = S.reduction b := by
    apply (h.reduction_eq_iff a b).2
    change (p a)⁻¹ * p b ∈ _
    simp [hab]
  let π : S.integralGroupAt T →* S.ResidueGL := MonoidHom.mk'
    (fun x => S.reduction (σ x)) (fun x y => by
      rw [←map_mul]; apply same
      rw [map_mul,hσ,hσ,hσ]; rfl)
  have liftRed (a : S.latticeStabilizer) (x : S.integralGroupAt T) (ha : p a = x.val) :
      π x = S.reduction a := same ((hσ x).trans ha.symm)
  have hsur : Function.Surjective π := by
    intro g
    obtain ⟨a,ha⟩ := IsAdmissible.reduction_surjective (S:=S) g
    exact ⟨⟨p a,hr.le ⟨a,rfl⟩⟩, (liftRed a _ rfl).trans ha⟩
  have hker : π.ker = F.congruenceSubgroup.subgroupOf (S.integralGroupAt T) := by
    ext x
    change S.reduction (σ x) = 1 ↔ x.val ∈ F.congruenceSubgroup
    rw [← S.reduction.map_one, h.reduction_eq_iff]
    change (p (σ x))⁻¹ * p 1 ∈ F.congruenceSubgroup ↔ _
    simp [hσ]
  refine ⟨π,hsur,hker,?_,?_,?_⟩
  · intro g
    obtain ⟨a,rfl⟩ := hsur g
    have hset : π ⁻¹' {π a} = (fun x : S.integralGroupAt T => a.val⁻¹*x.val) ⁻¹'
        (F.congruenceSubgroup : Set _) := by
      ext x
      change π x = π a ↔ a.val⁻¹*x.val ∈ F.congruenceSubgroup
      have hk : a⁻¹*x ∈ π.ker ↔ a.val⁻¹*x.val ∈ F.congruenceSubgroup := by rw [hker]; rfl
      rw [MonoidHom.mem_ker,map_mul,map_inv,inv_mul_eq_one] at hk
      exact eq_comm.trans hk
    rw [hset]
    exact measurableSet_unitaryLevel.preimage (by fun_prop)
  · intro x
    rw [←hσ x]
    exact S.extendedBesselChar_toPlaces_eq_reducedChar h (σ x)
  · intro J d
    ext x
    change π x ∈ S.fixer J d ↔ ∃ a : S.latticeStabilizer, S.reduction a ∈ S.fixer J d ∧ p a = x.val
    exact ⟨fun hx => ⟨σ x,hx,hσ x⟩,fun ⟨a,ha,ha'⟩ => (liftRed a x ha').symm ▸ ha⟩

/-- Exact compact part of the orbital integral at the actual least fixer. Both
measures are the original Haar measure and all fixed directions are allowed. -/
theorem IsFillingData.compact_fixer_orbital (J : Finset (S.chosenPlaces 0))
    (d : ∀ w : S.chosenPlaces 0, S.FrameVector w) :
    let Z := (h.leastFixerGroup J d hT.out).val
    let H := (S.fixer J d : Set S.ResidueGL).toFinset
    (∫ x in (S.integralGroupAt T : Set _),
      ‖∫ y in (Z : Set _), extendedBesselChar F.levelUnit (y*x*y⁻¹) ∂F.groupMeasure‖^2
        ∂F.groupMeasure) =
      (F.groupMeasure.real Z)^2 * F.groupMeasure.real F.congruenceSubgroup *
        ∑ s : S.ResidueGL,
          ‖(H.card : ℝ)⁻¹ • ∑ t ∈ H, S.reducedChar (t*s*t⁻¹)‖^2 := by
  classical
  intro Z H
  let K := S.integralGroupAt T
  let μ := F.groupMeasure.comap K.subtype
  have hK : MeasurableSet (K : Set (S.latticeMiddle (LocProd T)).G) :=
    measurableSet_unitaryLevel (g:=1) (T:=S.latticeMiddle (LocProd T))
  have hem : MeasurableEmbedding K.subtype := .subtype_coe hK
  have : μ.IsMulLeftInvariant := .comap _ hem
  let : MeasurableSpace S.ResidueGL := ⊤
  let : MeasurableSingletonClass S.ResidueGL := ⟨fun _ => trivial⟩
  obtain ⟨π,hs,hker,hfib,hphase,hfix⟩ := h.exists_compactReduction
  have hp : Measurable π := measurable_to_countable' hfib
  have hZ : Z ≤ K := (h.leastFixerGroup J d hT.out).prop.2
  have hpre : π ⁻¹' (H : Set _) = K.subtype ⁻¹' (Z : Set _) := by
    ext x
    simp only [H,Set.coe_toFinset,Set.mem_preimage]
    exact SetLike.ext_iff.mp (hfix J d) x
  have image_pre (L : Subgroup (S.latticeMiddle (LocProd T)).G) (hL : L ≤ K) :
      K.subtype '' (K.subtype ⁻¹' (L : Set _)) = (L : Set _) := by
    ext x
    exact ⟨fun ⟨y,hy,hyx⟩ => hyx ▸ hy,fun hx => ⟨⟨x,hL hx⟩,hx,rfl⟩⟩
  have hvolZ : μ.real (π ⁻¹' (H : Set _)) = F.groupMeasure.real Z := by
    rw [hpre,measureReal_def,show μ = F.groupMeasure.comap K.subtype from rfl,
      hem.comap_apply,image_pre Z hZ]; rfl
  have hvolC : μ.real (π.ker : Set _) = F.groupMeasure.real F.congruenceSubgroup := by
    rw [hker,measureReal_def,show μ = F.groupMeasure.comap K.subtype from rfl,
      hem.comap_apply]
    change (F.groupMeasure (K.subtype '' (K.subtype ⁻¹' (F.congruenceSubgroup : Set _)))).toReal = _
    rw [image_pre _ unitaryLevel_le_unitaryLevel_one]; rfl
  have hpush : μ.map K.subtype = F.groupMeasure.restrict K := map_comap_subtype_coe hK _
  let f (x y : (S.latticeMiddle (LocProd T)).G) := extendedBesselChar F.levelUnit (y*x*y⁻¹)
  have inner_eq (x : K) :
      (∫ y in π ⁻¹' (H : Set _), S.reducedChar (π (y*x*y⁻¹)) ∂μ) =
        ∫ y in (Z : Set _), f x.val y ∂F.groupMeasure := by
    simp_rw [← hphase]
    change (∫ y in π ⁻¹' (H : Set _), f x.val (K.subtype y) ∂μ) = _
    rw [hpre,← hem.setIntegral_map,hpush,Measure.restrict_restrict_of_subset hZ]
  have hh : H.Nonempty := by refine ⟨1,?_⟩; simpa only [H,Set.mem_toFinset,SetLike.mem_coe] using (S.fixer J d).one_mem
  have eqn := TrackA33.compact_orbital_normalized μ π hp hs H hh S.reducedChar
  rw [hvolZ,hvolC] at eqn
  simp_rw [inner_eq] at eqn
  exact (integral_subtype_comap hK
    (fun x => ‖∫ y in (Z : Set _), f x y ∂F.groupMeasure‖^2)).symm.trans eqn

end New.Filling
