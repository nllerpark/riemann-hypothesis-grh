-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.FourierAnalysis.KrylovSelectedPrice
import OrbitalMasses.Arithmetic.IndependentSieve
import OrbitalMasses.Determinants.RepricedControl

noncomputable section
namespace TrackA43.Auxiliary
open New New.Filling NumberField Matrix Finset Fintype Floors Subgroup IntegralPlace MeasureTheory PlaceData
open scoped ENNReal Classical
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 950000
variable {E : Type} {𝔰 : Shape} [Field E] [CMType E] {S : Filling E 𝔰}
  {T : Finset (FinPlace E)} [T.StarStable] [P : IntegralPlace (LocProd T)]
  {F : PlaceData (Fin (𝔰.k-(6*𝔰.ϱ+13))) (S.latticeMiddle (LocProd T)) (𝔰.ϱ+1+2*𝔰.ϱ+5)}
  {ι : Type} [DecidableEq ι] [Fintype ι] (blk : FinPlace E → ι) [∀ i, (placeFiber T blk i).StarStable]
  [P' : ∀ i, IntegralPlace (LocProd (placeFiber T blk i))]
  {F' : ∀ i, PlaceData (Fin (𝔰.k-(6*𝔰.ϱ+13))) (S.latticeMiddle (LocProd (placeFiber T blk i))) (𝔰.ϱ+1+2*𝔰.ϱ+5)}

abbrev integrand {A : Type} [SemilocalField A] [StarRing A] [IntegralPlace A]
    {α : Type} [Fintype α] [DecidableEq α] {shape : Shape} {V : shape.Form A} [IsHermitianUnit V.splitGram]
    {a : ℕ} (F : PlaceData α V a) (K : Subgroup V.G) (x : V.G) : ℝ≥0∞ :=
  ‖∫ y in (K : Set _), extendedBesselChar F.levelUnit (y*x*y⁻¹) ∂F.groupMeasure‖ₑ^2

/-- One physical Haar scalar works for every measurable rectangle in the outer variable.
The conjugators run through the full original integral group. -/
theorem box_factorization (h : S.IsFillingData T F) (hf : ∀ i, S.IsFillingData (placeFiber T blk i) (F' i)) :
    ∃ t : ℝ≥0∞, ∀ (A : ∀ i, Set (S.latticeMiddle (LocProd (placeFiber T blk i))).G),
      (∀ i, MeasurableSet (A i)) →
      (∫⁻ x in (S.toFibers T blk) ⁻¹' (Set.univ.pi A), integrand F (S.integralGroupAt T) x ∂F.groupMeasure) =
      ‖t.toReal‖ₑ^2*t*∏ i, ∫⁻ x in A i, integrand (F' i) (S.integralGroupAt (placeFiber T blk i)) x ∂(F' i).groupMeasure := by
  let K := fun i ↦ S.integralGroupAt (placeFiber T blk i)
  have hk : (Subgroup.pi Set.univ K).comap (S.toFibers T blk) = S.integralGroupAt T := by
    simp only [K,integralGroupAt,unitaryLevel_eq_comap_toFibers blk,map_one]
  have emb : MeasurableEmbedding (S.toFibers T blk) := measurableEmbedding_toFibers blk
  let _ (i : ι) : SigmaFinite (F' i).groupMeasure := (hf i).isHaarMeasure_groupMeasure.sigmaFinite
  let _ : LocallyCompactSpace (∀ i, (S.latticeMiddle (LocProd (placeFiber T blk i))).G) := Pi.locallyCompactSpace_of_finite
  let _ (i : ι) : Nonempty (S.latticeMiddle (LocProd (placeFiber T blk i))).G := ⟨1⟩
  have hi : (F.groupMeasure.map (S.toFibers T blk)).IsMulRightInvariant := by
    refine ⟨(toFibers_surjective blk).forall.2 fun x ↦ ?_⟩
    have right : MeasurePreserving (· * x) F.groupMeasure F.groupMeasure := measurePreserving_mul_right _ x
    exact ((emb.measurable.measurePreserving _).of_semiconj right (fun y ↦ map_mul (S.toFibers T blk) y x) (by fun_prop)).map_eq
  obtain ⟨t,ht⟩ : ∃ t : ℝ≥0∞, F.groupMeasure.map (S.toFibers T blk) = t • Measure.pi (fun i ↦ (F' i).groupMeasure) := exists_eq_smul_haar _ hi
  refine ⟨t,fun A hA ↦ ?_⟩
  have phase (y : (S.latticeMiddle (LocProd T)).G) :
      extendedBesselChar F.levelUnit y = ∏ i, extendedBesselChar (F' i).levelUnit (S.toFibers T blk y i) := by
    rw [extendedBesselChar_eq_prod_toFibers blk h.psi_eq fun i ↦ (hf i).psi_eq]
    simp only [h.levelUnit_eq_map_evalFiber blk hf]
  have inner (x : (S.latticeMiddle (LocProd T)).G) :
      (∫ y in (S.integralGroupAt T : Set _), extendedBesselChar F.levelUnit (y*x*y⁻¹) ∂F.groupMeasure) =
        t.toReal • ∏ i, ∫ y in (K i : Set _), extendedBesselChar (F' i).levelUnit (y*S.toFibers T blk x i*y⁻¹) ∂(F' i).groupMeasure := by
    rw [←hk,← integral_fintype_prod_eq_prod, ← integral_smul_measure, ← Measure.restrict_pi_pi,
      ← Measure.restrict_smul, ← ht, emb.setIntegral_map]
    simp [coe_pi,phase]
  let ff := fun i ↦ integrand (F' i) (K i)
  have mf (i : ι) : Measurable (ff i) := by
    let _ := (hf i).isHaarMeasure_groupMeasure
    have hm : StronglyMeasurable (Function.uncurry (fun x y : (S.latticeMiddle (LocProd (placeFiber T blk i))).G ↦
        extendedBesselChar (F' i).levelUnit (y*x*y⁻¹))) := by
      apply Continuous.stronglyMeasurable
      unfold Function.uncurry
      exact continuous_extendedBesselChar.comp (by fun_prop)
    exact (hm.integral_prod_right (ν:=(F' i).groupMeasure.restrict (K i))).measurable.enorm.pow_const _
  have mprod : Measurable (fun z : ∀ i, (S.latticeMiddle (LocProd (placeFiber T blk i))).G ↦ ∏ i, ff i (z i)) := by fun_prop
  calc
    _ = ∫⁻ x in (S.toFibers T blk) ⁻¹' (Set.univ.pi A),
        ‖t.toReal‖ₑ^2 * ∏ i, ff i (S.toFibers T blk x i) ∂F.groupMeasure := by
      simp only [integrand,inner,ff,mul_pow,prod_pow,enorm,nnnorm_smul,nnnorm_prod,ENNReal.coe_mul,ENNReal.ofNNReal_finsetProd]
    _ = _ := by
      rw [lintegral_const_mul' _ _ (by simp), ← setLIntegral_map (MeasurableSet.univ_pi hA) mprod emb.measurable,
        ht,Measure.restrict_smul,Measure.restrict_pi_pi, lintegral_smul_measure,lintegral_pi_prod _ mf]
      simp [smul_eq_mul,mul_assoc,ff,K]

section Entry
open Valued
variable {E : Type} {𝔰 : Shape} [Field E] [CMType E] (S : Filling E 𝔰)


end Entry

theorem log_price {b C : ℝ} (hb : 1000≤b) (hc : 1≤C)
    (hlog : Real.log C ≤ 3/1000*b⁻¹^11+1/400*b⁻¹^23) :
    (1+(500001/1000000:ℝ)*b⁻¹^6)*(C-1) ≤ (3001/10^21:ℝ)*b⁻¹^6 := by
  let x := b⁻¹
  have bpos : 0<b := by linarith
  have xp : 0 ≤ x := inv_nonneg.mpr bpos.le
  have xsmall : x ≤ 1/1000 := by dsimp [x]; rw [one_div]; exact inv_anti₀ (by norm_num) hb
  have x5 : x^5 ≤ (1/1000:ℝ)^5 := pow_le_pow_left₀ xp xsmall _
  have x17 : x^17 ≤ (1/1000:ℝ)^17 := pow_le_pow_left₀ xp xsmall _
  have x6 : x^6 ≤ (1/1000:ℝ)^6 := pow_le_pow_left₀ xp xsmall _
  have xx : 0≤x^6 := by positivity
  have small : Real.log C ≤ (30001/10^22:ℝ)*x^6 := by
    change Real.log C ≤ 3/1000*x^11+1/400*x^23 at hlog
    rw [show 11=6+5 from rfl,show 23=6+17 from rfl,pow_add,pow_add] at hlog
    calc _ ≤ _ := hlog
      _ ≤ 3/1000*(x^6*(1/1000:ℝ)^5)+1/400*(x^6*(1/1000:ℝ)^17) := by gcongr
      _ ≤ _ := by norm_num [← mul_assoc]; linarith
  have h0 := Real.log_nonneg hc
  have hcap : Real.log C ≤ 1/10001 := by nlinarith only [small,x6]
  have hx := Real.exp_bound_div_one_sub_of_interval h0 (by linarith only [hcap] : Real.log C<1)
  rw [Real.exp_log (by linarith)] at hx
  have hlin : C-1 ≤ 10001/10000*Real.log C := by
    have pos : 0 < 1-Real.log C := by linarith only [hcap]
    refine (sub_le_iff_le_add.mpr (hx.trans ?_))
    rw [div_le_iff₀ pos]
    nlinarith only [mul_nonneg h0 (sub_nonneg.mpr hcap)]
  have hfactor : 1+(500001/1000000:ℝ)*x^6 ≤ 10001/10000 := by norm_num at x6 ⊢; linarith
  change (1+(500001/1000000:ℝ)*x^6)*(C-1) ≤ _
  calc
    _ ≤ (10001/10000:ℝ)*(10001/10000*Real.log C) := mul_le_mul hfactor hlin (sub_nonneg.mpr hc) (by norm_num)
    _ ≤ (10001/10000:ℝ)*(10001/10000*((30001/10^22:ℝ)*x^6)) := by gcongr
    _ ≤ _ := by change _ ≤ (3001/10^21:ℝ)*x^6; norm_num [←mul_assoc]; linarith

/-- Any proved local full-to-compact prices multiply for the *same* physical integral.
No division by a local Haar mass or a Cartesian complement is used. -/
theorem relative_to_compact_product (h : S.IsFillingData T F)
    (hf : ∀ i, S.IsFillingData (placeFiber T blk i) (F' i)) (c : ι → ℝ)
    (hc : ∀ i, 1 ≤ c i)
    (hp : ∀ i, let K := S.integralGroupAt (placeFiber T blk i)
      (F' i).massIntegral K ≤ (∫⁻ x in (K : Set _), integrand (F' i) K x ∂(F' i).groupMeasure) * ENNReal.ofReal (c i)) :
    let K := S.integralGroupAt T
    F.massIntegral K ≤ (∫⁻ x in (K : Set _), integrand F K x ∂F.groupMeasure) * ENNReal.ofReal (∏ i, c i) := by
  classical
  intro K
  let Y := fun i ↦ S.integralGroupAt (placeFiber T blk i)
  let C := fun i ↦ ∫⁻ x in (Y i : Set _), integrand (F' i) (Y i) x ∂(F' i).groupMeasure
  have hk : (S.toFibers T blk) ⁻¹' (Set.univ.pi (fun i ↦ (Y i : Set _))) = (K : Set _) := by
    rw [← Subgroup.coe_pi,← Subgroup.coe_comap]
    simp only [Y,K,integralGroupAt,unitaryLevel_eq_comap_toFibers blk,map_one]
  obtain ⟨t,box⟩ := box_factorization blk h hf
  have full := box (fun _ ↦ Set.univ) (fun _ ↦ MeasurableSet.univ)
  have compact := box (fun i ↦ (Y i : Set _)) (fun i ↦ measurableSet_unitaryLevel)
  rw [hk] at compact
  simp only [Set.pi_univ,Set.preimage_univ,Measure.restrict_univ] at full
  change F.massIntegral K = _ at full
  rw [full,compact,ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ zero_le_one.trans (hc i))]
  calc
    _ ≤ ‖t.toReal‖ₑ^2*t*∏ i, (C i * ENNReal.ofReal (c i)) := by gcongr with i; exact hp i
    _ = _ := by rw [Finset.prod_mul_distrib]; dsimp only [C,Y]; ac_rfl

/-- Effective outside-integral estimate for the actual filling. Every price premise
compares the two original Haar integrals on the indicated fibre. -/
theorem physical_tail [WeilData E] [S.IsAdmissible] [Fact (S.ideleM⁻¹.val ∈ integralOff T)]
    (h : S.IsFillingData T F) (hf : ∀ i, S.IsFillingData (placeFiber T blk i) (F' i))
    (c : ι → ℝ) (hc : ∀ i, 1 ≤ c i)
    (hp : ∀ i, let K := S.integralGroupAt (placeFiber T blk i)
      (F' i).massIntegral K ≤ (∫⁻ x in (K : Set _), integrand (F' i) K x ∂(F' i).groupMeasure)*ENNReal.ofReal (c i))
    (hl : Real.log (∏ i, c i) ≤ 3/1000*S.b⁻¹^11+1/400*S.b⁻¹^23) :
    let K := S.integralGroupAt T
    (∫⁻ x in (K : Set _)ᶜ, integrand F K x ∂F.groupMeasure) ≤ F.groupMeasure K *
      F.groupMeasure F.congruenceSubgroup * ENNReal.ofReal ((3001/10^21:ℝ)*S.b⁻¹^6) := by
  intro K
  let C := ∫⁻ x in (K : Set _), integrand F K x ∂F.groupMeasure
  let V := F.groupMeasure K * F.groupMeasure F.congruenceSubgroup
  let lhs := ∫⁻ x in (K : Set _)ᶜ, integrand F K x ∂F.groupMeasure
  let g := ∏ i, c i
  have hg : 1≤g := Finset.one_le_prod₀ (fun i _ ↦ hc i)
  let d (w : S.chosenPlaces 0) : S.FrameVector w := ⟨true,1,one_ne_zero⟩
  have hcost : C ≤ V*ENNReal.ofReal (1+(500001/1000000:ℝ)*S.b⁻¹^6) := h.compact_full_orbital_le d
  have hV : V ≠ ⊤ := ENNReal.mul_ne_top (h.groupMeasure_ne_top le_rfl) (h.groupMeasure_ne_top unitaryLevel_le_unitaryLevel_one)
  have hfin : C ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.mul_ne_top hV ENNReal.ofReal_ne_top) hcost
  have hsum : C + lhs = F.massIntegral K := lintegral_add_compl _ (measurableSet_unitaryLevel (g:=1) (T:=S.latticeMiddle (LocProd T)))
  have bound : C+lhs ≤ C*ENNReal.ofReal g := hsum.le.trans (relative_to_compact_product blk h hf c hc hp)
  have hex : lhs ≤ C*ENNReal.ofReal (g-1) := by
    apply (ENNReal.add_le_add_iff_left hfin).1
    calc _ ≤ _ := bound
         _ = C + C*ENNReal.ofReal (g-1) := by
           have eq : ENNReal.ofReal g = 1+ENNReal.ofReal (g-1) := by
             rw [←ENNReal.ofReal_one,←ENNReal.ofReal_add (by norm_num) (sub_nonneg.mpr hg)]
             congr 1; ring
           rw [eq,mul_add,mul_one]
  apply hex.trans
  calc _ ≤ (V*ENNReal.ofReal (1+(500001/1000000:ℝ)*S.b⁻¹^6))*ENNReal.ofReal (g-1) := by gcongr
       _ ≤ _ := by
         rw [mul_assoc,←ENNReal.ofReal_mul (by positivity)]
         exact mul_le_mul (show V ≤ V from le_rfl) (ENNReal.ofReal_le_ofReal (log_price S.thousand_le_b hg hl)) (zero_le) (zero_le)

/-- An unordered CM place orbit; at a fixed place it is a singleton. -/
def orbitKey (w : FinPlace E) : Finset (FinPlace E) := {w,star w}

private theorem orbitKey_star (w : FinPlace E) : orbitKey (star w) = orbitKey w := by
  simp [orbitKey,Finset.pair_comm]

private theorem key_partition (T : Finset (FinPlace E)) [tstar : T.StarStable] (hn : T.Nonempty) :
    ∃ b : FinPlace E → (T.image orbitKey),
      ∀ j, placeFiber T b j = j.val := by
  classical
  let I := T.image orbitKey
  let d : I := ⟨orbitKey hn.choose, mem_image_of_mem _ hn.choose_spec⟩
  let b (w : FinPlace E) : I := if h : w∈T then ⟨_,mem_image_of_mem orbitKey h⟩ else d
  refine ⟨b,fun j ↦ ?_⟩
  obtain ⟨w,hw,eq⟩ := mem_image.mp j.prop
  ext v
  constructor
  · intro hv
    obtain ⟨ht,hj⟩ := mem_filter.mp hv
    have he : orbitKey v=j.val := by simpa [b,ht] using congrArg Subtype.val hj
    rw [←he]; simp [orbitKey]
  · intro hv
    rw [←eq] at hv
    obtain rfl|rfl : v = w ∨ v = star w := by simpa [orbitKey] using hv
    · exact mem_filter.mpr ⟨hw,Subtype.ext (by simpa [b,hw] using eq)⟩
    · have hs := tstar.out w hw
      exact mem_filter.mpr ⟨hs,Subtype.ext (by simpa [b,hs,orbitKey_star] using eq)⟩

/-- The physical analytic input is required only on unselected individual CM orbits.
Each finite orbit set is charged once, including at inert places. -/
def LocalSupply (S : Filling E 𝔰) : Prop :=
  ∀ (T : Finset (FinPlace E)) [T.StarStable], S.ideleM⁻¹.val ∈ integralOff T →
    ∃ c : Finset (FinPlace E) → ℝ,
      (∀ U ∈ T.image orbitKey, 1 ≤ c U) ∧
      (∀ U ∈ T.image orbitKey, (∃ (i : Fin 2) (w : S.chosenPlaces i), w.val ∈ U) → c U=1) ∧
      Real.log (∏ U ∈ T.image orbitKey, c U) ≤ 3/1000*S.b⁻¹^11+1/400*S.b⁻¹^23 ∧
      ∀ {U : Finset (FinPlace E)} [U.StarStable] [_P₀ : IntegralPlace (LocProd U)]
        {F₀ : PlaceData (Fin (𝔰.k-(6*𝔰.ϱ+13))) (S.latticeMiddle (LocProd U)) (𝔰.ϱ+1+2*𝔰.ϱ+5)},
        (∃ w ∈ T, U=orbitKey w) → (∀ (i : Fin 2) (w : S.chosenPlaces i),w.val ∉ U) →
        S.IsFillingData U F₀ → let K := S.integralGroupAt U
        F₀.massIntegral K ≤ (∫⁻ x in (K : Set _), integrand F₀ K x ∂F₀.groupMeasure)*ENNReal.ofReal (c U)

/-- The local absolute input and the independently verified compact support on every
selected pair discharge the physical A39 exact-complement contract. -/
theorem exact_complement_of_rank [WeilData E] (S : Filling E 𝔰) [S.IsAdmissible]
    (hr : (2:ℝ)⁻¹^𝔰.ϱ ≤ S.b⁻¹^10) (supply : LocalSupply S) :
    TrackA39.OrbitalRelative.ExactComplement S := by
  classical
  intro T tstar P F h hlev
  let _ : Fact (S.ideleM⁻¹.val ∈ integralOff T) := ⟨hlev⟩
  have chosen : Nonempty (S.chosenPlaces 0) := Fintype.card_pos_iff.1 (by rw [S.card_chosenPlaces]; exact NeZero.pos _)
  let w₀ := Classical.choice chosen
  obtain ⟨blk,fib⟩ := key_partition T ⟨w₀.val,mem_of_inv_ideleM_mem_integralOff hlev w₀⟩
  let I := T.image orbitKey
  have pair (j : I) : ∃ v ∈ T, placeFiber T blk j = orbitKey v := by
    obtain ⟨v,hv,eq⟩ := mem_image.mp j.prop
    exact ⟨v,hv,(fib j).trans eq.symm⟩
  have keep (j : I) : (placeFiber T blk j).StarStable := by
    obtain ⟨v,_,he⟩ := pair j
    constructor; intro u hu
    rw [he] at hu ⊢
    obtain rfl|rfl : u=v ∨ u=star v := by simpa [orbitKey] using hu
    · simp [orbitKey]
    · simp [orbitKey]
  let (j : I) : (placeFiber T blk j).StarStable := keep j
  have localData (j : I) : ∃ (Pj : IntegralPlace (LocProd (placeFiber T blk j)))
      (Fj : PlaceData (Fin (𝔰.k-(6*𝔰.ϱ+13))) (S.latticeMiddle (LocProd (placeFiber T blk j)))
        (𝔰.ϱ+1+2*𝔰.ϱ+5)), S.IsFillingData (placeFiber T blk j) Fj :=
    TrackA42.Control.Rebuilt.New.Filling.exists_isFillingData (S:=S) _
  choose Pj Fj hF using localData
  obtain ⟨c,hc,cs,hlog,price⟩ := supply T hlev
  let q (j:I) := c j.val
  have allCost (j : I) : let K := S.integralGroupAt (placeFiber T blk j)
      (Fj j).massIntegral K ≤ (∫⁻ x in (K:Set _), integrand (Fj j) K x ∂(Fj j).groupMeasure)*ENNReal.ofReal (q j) := by
    intro K
    by_cases hs : ∃ (i : Fin 2) (w : S.chosenPlaces i), w.val ∈ placeFiber T blk j
    · obtain ⟨i,w,hw⟩ := hs
      have qc : q j=1 := cs j.val j.prop ⟨i,w,fib j ▸ hw⟩
      rw [qc,ENNReal.ofReal_one,mul_one]
      let Z : (Fj j).IntermediateGroup := ⟨K,unitaryLevel_le_unitaryLevel_one,le_rfl⟩
      apply (hF j).a42SelectedMassIntegral_eq_compact w hw _ Z |>.le
      intro u hu
      obtain ⟨v,_,he⟩ := pair j
      rw [he] at hu hw
      have hu' : u=v ∨ u=star v := by simpa [orbitKey] using hu
      have hw' : w.val=v ∨ w.val=star v := by simpa [orbitKey] using hw
      rcases hu' with rfl|rfl <;> rcases hw' with e|e <;> simp [e]
    · push Not at hs
      have hp := price (pair j) hs (hF j)
      rwa [show c (placeFiber T blk j)=q j from congrArg c (fib j)] at hp
  have hprod : Real.log (∏ j : I, q j) ≤ 3/1000*S.b⁻¹^11+1/400*S.b⁻¹^23 := by
    simpa only [q,I,Finset.prod_coe_sort] using hlog
  have ht := physical_tail blk h hF q (fun j ↦ hc j.val j.prop) allCost hprod
  let d (w : S.chosenPlaces 0) : S.FrameVector w := ⟨true,1,one_ne_zero⟩
  apply (TrackA39.OrbitalRelative.absolute_price_iff h d).1
  apply TrackA37.Orbital.absolute_of_room h d hr
  apply ht.trans
  apply mul_le_mul (le_refl _) (ENNReal.ofReal_le_ofReal ?_) (zero_le) (zero_le)
  exact (mul_le_mul_of_nonneg_right (by norm_num : (3001/10^21:ℝ) ≤ 1-1/10^12) (by positivity)).trans (TrackA37.Orbital.uniform_room S.thousand_le_b)

theorem exact_complement {Q : Parameters} (D : Data Q) [D.filling.IsAdmissible]
    (supply : LocalSupply D.filling) : TrackA39.OrbitalRelative.ExactComplement D.filling :=
  exact_complement_of_rank D.filling (TrackA37.Orbital.actual_rank D) supply

end TrackA43.Auxiliary
