-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.OrbitalGeometry.RelativeOrbitalSupply
import OrbitalMasses.FourierAnalysis.KrylovFourierPhysical

noncomputable section
open Matrix New New.Filling NumberField New.Floors Valued IsLocalRing IntegralPlace MeasureTheory
open scoped Classical ENNReal
namespace TrackA42.PairCompact
open TrackA42.Pair
attribute [local instance low] Fintype.ofFinite
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)
  {T : Finset (FinPlace E)} [T.StarStable] [P : IntegralPlace (LocProd T)]
  {F : PlaceData (Fin (𝔰.k-(6*𝔰.ϱ+13))) (S.latticeMiddle (LocProd T)) (𝔰.ϱ+1+2*𝔰.ϱ+5)}
  {i : Fin 2} (w : S.chosenPlaces i) (hw : w.val ∈ T)
  (hp : ∀ u : T, u = ⟨w.val,hw⟩ ∨ u.val = star w.val)

private abbrev fieldGL := GL 𝔰.BesselIndex (ResField w.val)

def reduction : S.integralGroupAt T →* fieldGL S w :=
  (intGL.map (residue (LocInt w.val))).comp <|
    ((((GeneralLinearGroup.map (eval (⟨w.val,hw⟩ : T))).comp (U _).subtype).comp
      (S.integralGroupAt T).subtype).codRestrict _ fun x ↦ (integral_iff S _ hp x.val).1 x.prop)

private theorem reduction_lift (x : S.integralGroupAt T) (a : GL 𝔰.BesselIndex (LocInt w.val))
    (ha : GeneralLinearGroup.map (LocInt w.val).toSubring.subtype a = firstGL S ⟨w.val,hw⟩ x.val) :
    reduction S w hw hp x = GeneralLinearGroup.map (residue (LocInt w.val)) a := by
  apply GeneralLinearGroup.ext
  intro j k
  apply congrArg (residue (LocInt w.val))
  apply Subtype.ext
  exact (congrArg (fun g : GL 𝔰.BesselIndex (LocField w.val) ↦ g.val j k) ha).symm

theorem reduction_on_global (g : S.latticeStabilizer) (x : S.integralGroupAt T)
    (hx : S.toPlaces T g = x.val) : reduction S w hw hp x = S.reduction g i w := by
  apply GeneralLinearGroup.ext
  intro j k
  apply congrArg (residue (LocInt w.val))
  apply Subtype.ext
  exact congrArg (fun y : (S.latticeMiddle (LocProd T)).G ↦ firstGL S ⟨w.val,hw⟩ y j k) hx.symm

theorem reduction_surjective [WeilData E] [S.IsAdmissible] :
    Function.Surjective (reduction S w hw hp) := by
  intro s
  obtain ⟨g,hg⟩ := IsAdmissible.reduction_surjective (S:=S) (Pi.mulSingle i (Pi.mulSingle w s))
  let p := S.integralProjection T
  have hr : p.range = S.integralGroupAt T := range_toPlaces_latticeStabilizer
  refine ⟨⟨p g,hr.le ⟨g,rfl⟩⟩,?_⟩
  rw [reduction_on_global S w hw hp g _ rfl,hg]
  simp

theorem reduction_kernel (h : S.IsFillingData T F) :
    (reduction S w hw hp).ker = F.congruenceSubgroup.subgroupOf (S.integralGroupAt T) := by
  ext x
  obtain ⟨a,ha⟩ := (integral_iff S _ hp x.val).1 x.prop
  change reduction S w hw hp x = 1 ↔ x.val ∈ unitaryLevel P.integers F.levelUnit _
  rw [reduction_lift S w hw hp x a ha,h.levelUnit_eq]
  change _ ↔ x.val ∈ unitaryLevel SemilocalField.O (modulus S T) _
  rw [principal_iff S w hw hp]
  constructor
  · exact fun hh ↦ ⟨a,hh,ha⟩
  · rintro ⟨b,hb,hb'⟩
    have he : a = b := by
      apply GeneralLinearGroup.ext
      intro j k
      apply Subtype.ext
      exact congrArg (fun g : GL 𝔰.BesselIndex (LocField w.val) ↦ g.val j k) (ha.trans hb'.symm)
    rwa [he]

omit [T.StarStable] P in
private theorem coordinate_on_integers (Ψ : AddChar S.A32ResidueRing ℂ)
    (pull : ∀ r : Ô E, Ψ (S.a32ResidueMap r) = S.selfDualChar (S.ideleM⁻¹.val * (r : 𝔸f E)))
    (a : LocInt w.val) :
    A32.StructuralResidue.coordinateChar Ψ (⟨i,w⟩,false) (residue (LocInt w.val) a) =
      lineCharacter S (⟨w.val,hw⟩ : T) a.val := by
  let z := singleAdele w.val a.val
  have zi : z ∈ Ô E := mem_Ô.2 fun u ↦ by
    by_cases hu : u = w.val
    · subst u; change v (singleAdele w.val a.val w.val) ≤ 1; rw [singleAdele_same]; exact a.prop
    · simp [z,singleAdele_of_ne hu]
  let z₀ : Ô E := ⟨z,zi⟩
  have hm : S.a32ResidueMap z₀ =
      Pi.single (⟨i,w⟩,false) (residue (LocInt w.val) a) := by
    funext x
    obtain ⟨u,b⟩ := x
    cases b with
    | false =>
      by_cases hu : u = ⟨i,w⟩
      · subst u
        rw [Pi.single_eq_same]
        change residue (LocInt w.val) _ = _
        apply congrArg (residue (LocInt w.val))
        exact Subtype.ext (singleAdele_same _ _)
      · rw [Pi.single_eq_of_ne (by simpa using hu)]
        apply reduceAt_eq_zero.2
        have hv : u.snd.val ≠ w.val := fun e ↦ hu (S.chosenPlaces_injective e)
        change v (singleAdele w.val a.val u.snd.val) < 1
        simp [singleAdele_of_ne hv]
    | true =>
      rw [Pi.single_eq_of_ne (by simp)]
      apply reduceAt_eq_zero.2
      change v (star z u.snd.val) < 1
      have hv : star u.snd.val ≠ w.val := fun e ↦
        S.star_notMem_chosenPlaces u.snd.prop (by rw [e]; exact w.prop)
      simp [z,finAdele_star_apply,singleAdele_of_ne hv]
  have off : S.ideleM⁻¹.val * z ∈ integralOff T := (mem_integralOff T).2 fun v hv ↦ by
    have ne : v ≠ w.val := fun e ↦ hv (e ▸ hw)
    change Valued.v (S.ideleM⁻¹.val v * z v) ≤ 1
    simp [z,singleAdele_of_ne ne]
  have hs : evalPlaces T z = Pi.single (⟨w.val,hw⟩ : T) a.val := by
    funext v
    by_cases hv : v = ⟨w.val,hw⟩
    · subst v; rw [Pi.single_eq_same]; exact singleAdele_same _ _
    · change singleAdele w.val a.val v.val = _
      rw [singleAdele_of_ne (fun h ↦ hv (Subtype.ext h)),Pi.single_eq_of_ne hv]
  change Ψ (Pi.single _ _) = S.charOnPlaces T (evalPlaces T S.ideleM⁻¹.val * _)
  rw [←hm,pull,←S.charOnPlaces_evalPlaces T off,map_mul,hs]

private theorem map_upper {n : Type*} [Fintype n] [DecidableEq n] {A B : Type*}
    [CommRing A] [CommRing B] (lev : n → ℕ) (f : A →+* B) (k : GL n A)
    (hk : k ∈ unitriangular lev A) : GeneralLinearGroup.map f k ∈ unitriangular lev B := by
  intro b c hbc
  change f (k b c) = _
  rw [hk b c hbc]
  by_cases e : b = c <;> simp [Matrix.one_apply,e]

private abbrev rootSum {A : Type} [CommRing A] (k : GL 𝔰.BesselIndex A) :=
  a32LeftRoot k + ∑ a : Fin 𝔰.ϱ,
    if h : a.val+1 < 𝔰.ϱ then k (eStar ⟨a.val+1,h⟩) (eStar a)
    else ∑ t : 𝔰.MiddleIndex, k (Sum.inr (Sum.inl t)) (eStar a) * S.latticeMiddle A t (Sum.inr ())

private theorem map_root {A B : Type} [CommRing A] [Field B] (f : A →+* B) (k : GL 𝔰.BesselIndex A) :
    f (rootSum S k) = a32LeftRoot (GeneralLinearGroup.map f k) + S.a32RightRoot (GeneralLinearGroup.map f k) := by
  have gram (t : 𝔰.MiddleIndex) : f (S.latticeMiddle A t (Sum.inr ())) = S.latticeMiddle B t (Sum.inr ()) := by
    cases t with
    | inl b => by_cases hb : b=𝔰.k₀ <;> simp [Filling.latticeMiddle,latticeMiddleGram,fromBlocks,hb]
    | inr z => cases z; simp [Filling.latticeMiddle,latticeMiddleGram,fromBlocks]
  simp only [rootSum,a32RightRoot,a32LeftRoot,map_add,map_sum,GeneralLinearGroup.map_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  split_ifs <;> simp [gram]

private theorem integral_upper_phase (hF : S.IsFillingData T F) (g : S.integralGroupAt T)
    (hu : g.val ∈ (S.latticeMiddle (LocProd T)).besselU) (Ψ : AddChar S.A32ResidueRing ℂ)
    (pull : ∀ r : Ô E, Ψ (S.a32ResidueMap r) = S.selfDualChar (S.ideleM⁻¹.val * (r : 𝔸f E))) :
    P.ψ (F.levelUnit⁻¹.val * simpleRootSum g.val) =
      S.reducedChar (Pi.mulSingle i (Pi.mulSingle w (reduction S w hw hp g))) := by
  let v₀ : T := ⟨w.val,hw⟩
  let O := LocInt w.val
  let K := LocField w.val
  let ι := O.toSubring.subtype
  let inc := GeneralLinearGroup.map ι (n:=𝔰.BesselIndex)
  let red := GeneralLinearGroup.map (residue O) (n:=𝔰.BesselIndex)
  obtain ⟨k,hk⟩ := (integral_iff S v₀ hp g.val).1 g.prop
  change inc k = firstGL S v₀ g.val at hk
  have huK := (unipotent_iff S v₀ hp g.val).1 hu
  rw [←hk] at huK
  have huO : k ∈ unitriangular BesselIndex.level O := by
    intro a b h
    apply Subtype.ext
    have hh := huK a b h
    change ι (k a b) = _ at hh
    by_cases he : a=b <;> simpa [Matrix.one_apply,he,ι] using hh
  have hne : star w.val ≠ w.val := fun e ↦ S.star_notMem_chosenPlaces w.prop (e ▸ w.prop)
  rw [hF.psi_eq,hF.levelUnit_eq]
  change S.charOnPlaces T ((evalPlaces T S.ideleM⁻¹.val) * simpleRootSum g.val) = _
  rw [actual_hook_phase S v₀ hne hp g.val hu,←hk]
  rw [reduction_lift S w hw hp g k hk,S.a32ReducedChar_single Ψ pull i w]
  have huR : GeneralLinearGroup.map (residue (LocInt w.val)) k ∈
      unitriangular BesselIndex.level (ResField w.val) := map_upper BesselIndex.level (residue O) k huO
  rw [ite_eq_left huR,S.a32LeftRoot_invAdjoint _ huR,sub_neg_eq_add]
  calc _ = lineCharacter S v₀ (ι (rootSum S k)) := congrArg _ (map_root S ι k).symm
       _ = _ := ((coordinate_on_integers S w hw Ψ pull (rootSum S k)).symm).trans
          (congrArg (A32.StructuralResidue.coordinateChar Ψ (⟨i,w⟩,false)) (map_root S (residue O) k))

/-- The original extended physical phase on the complete compact group equals
the actual one-site slice, including off the reduction of the unipotent. -/
theorem phase (hF : S.IsFillingData T F) (x : S.integralGroupAt T) :
    extendedBesselChar F.levelUnit x.val =
      S.reducedChar (Pi.mulSingle i (Pi.mulSingle w (reduction S w hw hp x))) := by
  let v₀ : T := ⟨w.val,hw⟩
  let O := LocInt w.val
  let K := LocField w.val
  let ι := O.toSubring.subtype
  let inc := GeneralLinearGroup.map ι (n:=𝔰.BesselIndex)
  let red := GeneralLinearGroup.map (residue O) (n:=𝔰.BesselIndex)
  let π := reduction S w hw hp
  have same (u : S.integralGroupAt T) : π u = π x ↔ u.val⁻¹*x.val ∈ F.congruenceSubgroup := by
    have hk : u⁻¹*x ∈ π.ker ↔ u.val⁻¹*x.val ∈ F.congruenceSubgroup := by
      rw [reduction_kernel S w hw hp hF]; rfl
    simpa only [MonoidHom.mem_ker,map_mul,map_inv,inv_mul_eq_one] using hk
  obtain ⟨Ψ,_,pull⟩ := S.exists_a32PrimitiveSiteCharacters
  have hne : star w.val ≠ w.val := fun e ↦ S.star_notMem_chosenPlaces w.prop (e ▸ w.prop)
  by_cases hs : π x ∈ unitriangular BesselIndex.level (ResField w.val)
  · have lift : ∀ t : Unit → ResField w.val, ∃ a : O, ∀ j : Unit, residue O a = t j := by
      intro t
      obtain ⟨a,ha⟩ := residue_surjective (R:=O) (t ())
      exact ⟨a,fun j ↦ by cases j; exact ha⟩
    obtain ⟨u,hu,hred⟩ := exists_unitriangular_map_eq BesselIndex.level (fun _ : Unit ↦ residue O)
      lift (fun _ ↦ π x) (fun _ ↦ hs)
    let g := physicalCoordinates S v₀ hne hp (inc u)
    have hg : firstGL S v₀ g = inc u := (physicalCoordinates S v₀ hne hp).symm_apply_apply _
    let gu : S.integralGroupAt T := ⟨g,(integral_iff S v₀ hp g).2 ⟨u,hg.symm⟩⟩
    have huG : g ∈ (S.latticeMiddle (LocProd T)).besselU :=
      (unipotent_iff S v₀ hp g).2 (hg ▸ map_upper BesselIndex.level ι u hu)
    have hπ : π gu = π x := (reduction_lift S w hw hp gu u hg.symm).trans (hred ())
    rw [extendedBesselChar_eq huG ((same gu).1 hπ)]
    change _ = S.reducedChar (Pi.mulSingle i (Pi.mulSingle w (π x)))
    rw [←hπ]
    exact integral_upper_phase S w hw hp hF gu huG Ψ pull
  · rw [S.a32ReducedChar_single Ψ pull i w,ite_eq_right hs]
    by_contra hn
    obtain ⟨g,hg,hc⟩ := exists_besselU_of_extendedBesselChar_ne_zero hn
    have hgK : g ∈ S.integralGroupAt T := by
      have hcK := unitaryLevel_le_unitaryLevel_one hc
      simpa using (div_mem x.prop hcK)
    let gu : S.integralGroupAt T := ⟨g,hgK⟩
    have hπ := (same gu).2 hc
    obtain ⟨u,hu⟩ := (integral_iff S v₀ hp g).1 hgK
    have huK := (unipotent_iff S v₀ hp g).1 hg
    change inc u = firstGL S v₀ g at hu
    rw [←hu] at huK
    have hU : u ∈ unitriangular BesselIndex.level O := by
      intro a b hab
      apply Subtype.ext
      have he := huK a b hab
      change ι (u a b) = _ at he
      by_cases e : a=b <;> simpa [Matrix.one_apply,e,ι] using he
    apply hs
    rw [←hπ,show π gu = red u from reduction_lift S w hw hp gu u hu]
    exact map_upper BesselIndex.level (residue O) u hU

theorem measurable_fibres [WeilData E] [S.IsAdmissible] (hF : S.IsFillingData T F)
    (g : fieldGL S w) : MeasurableSet (reduction S w hw hp ⁻¹' {g}) := by
  let π := reduction S w hw hp
  obtain ⟨a,rfl⟩ := reduction_surjective S w hw hp g
  have hset : π ⁻¹' {π a} = (fun x : S.integralGroupAt T ↦ a.val⁻¹*x.val) ⁻¹'
      (F.congruenceSubgroup : Set _) := by
    ext x
    change π x = π a ↔ a.val⁻¹*x.val ∈ F.congruenceSubgroup
    have hk : a⁻¹*x ∈ π.ker ↔ a.val⁻¹*x.val ∈ F.congruenceSubgroup := by
      rw [reduction_kernel S w hw hp hF]; rfl
    rw [MonoidHom.mem_ker,map_mul,map_inv,inv_mul_eq_one] at hk
    exact eq_comm.trans hk
  change MeasurableSet (π ⁻¹' {π a})
  rw [hset]
  exact measurableSet_unitaryLevel.preimage (by fun_prop)

abbrev orientedFixer (d : S.FrameVector w) : Subgroup (GL 𝔰.BesselIndex (ResField w.val)) :=
  (MulAction.stabilizer (GL 𝔰.BesselIndex (ResField w.val))
    (inclMatrix (ResField w.val) 𝔰.besselFrame *ᵥ d.2.val)).comap (S.idOrInvAdjoint d.1).toMonoidHom

variable {S} in
theorem fixer_preimage [WeilData E] (w : S.chosenPlaces 0) (d : S.FrameVector w) (hw : w.val ∈ T)
    (hp : ∀ u : T, u = ⟨w.val,hw⟩ ∨ u.val = star w.val) :
    (orientedFixer S w d).comap (reduction S w hw hp) =
      (S.canonicalPairFixer T w d).subgroupOf (S.integralGroupAt T) := by
  let p := S.integralProjection T
  have hr : p.range = S.integralGroupAt T := range_toPlaces_latticeStabilizer
  ext x
  change reduction S w hw hp x ∈ orientedFixer S w d ↔
    ∃ a : S.latticeStabilizer, S.reduction a ∈ S.vectorFixer w d ∧ p a = x.val
  constructor
  · intro hx
    obtain ⟨g,hg⟩ := hr.ge x.prop
    refine ⟨g,?_,hg⟩
    change S.reduction g 0 w ∈ orientedFixer S w d
    rwa [←reduction_on_global S w hw hp g x hg]
  · rintro ⟨g,hg,hgx⟩
    rw [reduction_on_global S w hw hp g x hgx]
    exact hg

/-- The actual pair quotient with both orientations, Haar-measurable cosets,
the original extended phase and the first-congruence kernel. -/
theorem data [WeilData E] [S.IsAdmissible] (w : S.chosenPlaces 0) (hw : w.val ∈ T)
    (pair : ∀ v ∈ T, v = w ∨ star v = w) (hF : S.IsFillingData T F) :
    ∃ π : S.integralGroupAt T →* GL 𝔰.BesselIndex (ResField w.val), Function.Surjective π ∧
      π.ker = F.congruenceSubgroup.subgroupOf (S.integralGroupAt T) ∧
      (∀ g, MeasurableSet (π ⁻¹' {g})) ∧
      (∀ x : S.integralGroupAt T, extendedBesselChar F.levelUnit x.val =
        S.reducedChar (Pi.mulSingle 0 (Pi.mulSingle w (π x)))) ∧
      ∀ d : S.FrameVector w, (orientedFixer S w d).comap π =
        (S.canonicalPairFixer T w d).subgroupOf (S.integralGroupAt T) := by
  have hh (u : T) : u = ⟨w.val,hw⟩ ∨ u.val = star w.val := by
    obtain hz|hz := pair u u.prop
    · exact Or.inl (Subtype.ext hz)
    · exact Or.inr (by rw [←hz,star_star])
  exact ⟨reduction S w hw hh,reduction_surjective S w hw hh,reduction_kernel S w hw hh hF,
    measurable_fibres S w hw hh hF,phase S w hw hh hF,fun d ↦ fixer_preimage w d hw hh⟩

end TrackA42.PairCompact
