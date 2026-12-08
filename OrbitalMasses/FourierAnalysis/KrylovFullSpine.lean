import OrbitalMasses.FourierAnalysis.KrylovSpineTransport

noncomputable section
namespace TrackA42.Spine
open Finset Module Polynomial
open scoped Classical
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def frameSpan (e : ℕ → V) (d : ℕ) : Submodule K V :=
  Submodule.span K (Set.range (fun j : Fin d ↦ e j.val))

private theorem mem_frameSpan (e : ℕ → V) {i d : ℕ} (h : i < d) : e i ∈ frameSpan (K:=K) e d :=
  Submodule.subset_span ⟨⟨i,h⟩,rfl⟩

private theorem frameSpan_mono (e : ℕ → V) {d k : ℕ} (h : d ≤ k) :
    frameSpan (K:=K) e d ≤ frameSpan (K:=K) e k := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact mem_frameSpan (K:=K) e (j.isLt.trans_le h)

/-- Unit subdiagonal and lower terms in the preceding column suffice to
identify the complete initial flag with its Krylov flag, including the lead. -/
theorem triangular_lead (Y : End K V) (e : ℕ → V) (d : ℕ)
    (hess : ∀ j < d, Y (e j)-e (j+1) ∈ frameSpan (K:=K) e (j+1)) :
    let u (j : ℕ) := (Y^j) (e 0)
    (∀ j ≤ d, e j - u j ∈ frameSpan (K:=K) u j) ∧ frameSpan (K:=K) e d ≤ frameSpan (K:=K) u d := by
  intro u
  have ple {k : ℕ} (hs : ∀ j < k, e j - u j ∈ frameSpan (K:=K) u j) :
      frameSpan (K:=K) e k ≤ frameSpan (K:=K) u k := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change e j.val ∈ frameSpan (K:=K) u k
    have h1 := frameSpan_mono (K:=K) u j.isLt.le (hs j j.isLt)
    have h2 := mem_frameSpan (K:=K) u j.isLt
    simpa only [sub_add_cancel] using (frameSpan (K:=K) u k).add_mem h1 h2
  have step (j : ℕ) : Y (u j) = u (j+1) := by simp [u,pow_succ',End.mul_apply]
  have lead (n : ℕ) (hn : n ≤ d) : e n - u n ∈ frameSpan (K:=K) u n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => simp [u]
      | succ n =>
        have hmem := ih n (by omega) (by omega)
        have hmap : frameSpan (K:=K) u n ≤ (frameSpan (K:=K) u (n+1)).comap Y := by
          apply Submodule.span_le.mpr
          rintro _ ⟨j,rfl⟩
          change Y (u j.val) ∈ frameSpan (K:=K) u (n+1)
          rw [step]
          exact mem_frameSpan (K:=K) u (by omega)
        have h1 := hmap hmem
        change Y (e n-u n) ∈ frameSpan (K:=K) u (n+1) at h1
        have h2 := ple (k:=n+1) (fun j hj ↦ ih j hj (by omega)) (hess n (by omega))
        have h3 := (frameSpan (K:=K) u (n+1)).sub_mem h1 h2
        rw [map_sub,step] at h3
        convert h3 using 1
        abel
  exact ⟨lead,ple (fun j hj ↦ lead j hj.le)⟩

def taggedPolynomial (d : ℕ) (b : K) (c : Fin d → K) : K[X] :=
  C b*X^d + ∑ i, C (c i)*X^i.val

theorem tagged_degree (d : ℕ) (b : K) (c : Fin d → K) : (taggedPolynomial d b c).natDegree ≤ d :=
  (natDegree_add_le _ _).trans (max_le (natDegree_C_mul_X_pow_le _ _) <|
    natDegree_sum_le_of_forall_le _ _ (fun i _ ↦ (natDegree_C_mul_X_pow_le _ _).trans i.isLt.le))

theorem tagged_nonzero (d : ℕ) {b : K} (hb : b ≠ 0) (c : Fin d → K) : taggedPolynomial d b c ≠ 0 := by
  intro hz
  have h := congrArg (fun P : K[X] ↦ P.coeff d) hz
  simp [taggedPolynomial,fun (i : Fin d) ↦ Ne.symm i.isLt.ne] at h
  exact hb h

/-- An actual point with prescribed leading coordinate uses only d free
coefficients. Their family has q^d members even for d=0. -/
theorem exists_tag (Y : End K V) (e : ℕ → V) (d : ℕ) (a : V) (b : K)
    (ha : a - b • e d ∈ frameSpan (K:=K) e d)
    (hess : ∀ j < d, Y (e j)-e (j+1) ∈ frameSpan (K:=K) e (j+1)) :
    ∃ c : Fin d → K, aeval Y (taggedPolynomial d b c) (e 0) = a := by
  let u (n : ℕ) := (Y^n) (e 0)
  obtain ⟨hl,ht⟩ := triangular_lead Y e d hess
  have h1 := ht ha
  have h2 := (frameSpan (K:=K) u d).smul_mem b (hl d le_rfl)
  have h3 : a-b • u d ∈ frameSpan (K:=K) u d := by
    rw [smul_sub] at h2
    convert (frameSpan (K:=K) u d).add_mem h1 h2 using 1
    abel
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp h3
  refine ⟨c,?_⟩
  simp only [taggedPolynomial,map_add,map_sum,map_mul,map_pow,aeval_C,aeval_X,
    LinearMap.add_apply,LinearMap.sum_apply,End.mul_apply]
  change b • u d + (∑ j : Fin d,c j • u j.val) = a
  rw [hc]; abel

end TrackA42.Spine

namespace New.Filling
open NumberField Matrix Finset Module Polynomial
open TrackA42.MatrixFourier TrackA42.Spine A32.AnalyticConjugacyTransfer A32.StructuralFinite
open scoped Classical
attribute [local instance low] Fintype.ofFinite
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

def a42SpineIndex (𝔰 : Shape) (n : ℕ) : 𝔰.BesselIndex :=
  𝔰.besselFrame ⟨min n 𝔰.ϱ,by omega⟩

def a42SpineBasis (𝔰 : Shape) (K : Type*) [Field K] (n : ℕ) : 𝔰.BesselIndex → K :=
  Pi.single (a42SpineIndex 𝔰 n) 1

private theorem idx_cast (j : Fin 𝔰.ϱ) : a42SpineIndex 𝔰 j.val = Sum.inl j := by
  rw [← besselFrame_castSucc j]
  exact congrArg 𝔰.besselFrame (Fin.ext (min_eq_left j.isLt.le))

private theorem idx_succ (j : Fin 𝔰.ϱ) : a42SpineIndex 𝔰 (j.val+1) = 𝔰.besselFrame j.succ := by
  exact congrArg 𝔰.besselFrame (Fin.ext (min_eq_left j.isLt))

theorem a42HookLowerColumn {K : Type} [Field K] (j : Fin 𝔰.ϱ) (x : 𝔰.BesselIndex) :
    S.a42HookN K x (Sum.inl j) = a42SpineBasis 𝔰 K (j.val+1) x := by
  unfold a42HookN a42SpineBasis
  rw [Matrix.add_apply, Matrix.sum_apply,Matrix.sum_apply,idx_succ]
  have right : (∑ a : Fin 𝔰.ϱ, (if h : a.val+1 < 𝔰.ϱ then Matrix.single (eStar a) (eStar ⟨a.val+1,h⟩) (1:K)
      else Matrix.single (eStar a) 𝔰.z (-(S.N:K))) x (Sum.inl j)) = 0 := by
    apply sum_eq_zero; intro a _
    split <;> simp [Matrix.single,Shape.z]
  rw [right,add_zero,sum_eq_single j]
  · rw [besselFrame_castSucc]
    by_cases hx : 𝔰.besselFrame j.succ = x
    · subst x; simp [Matrix.single]
    · simp [Matrix.single,hx]
  · intro b _ hb
    rw [besselFrame_castSucc]
    simp [Matrix.single,hb]
  · simp

/-- Affine matrices are upper Hessenberg on the full left spine, including
the last step into z in the middle block of dimension k+1. -/
theorem a42AffineSpineHessenberg {K : Type} [Field K] (Z : Matrix 𝔰.BesselIndex 𝔰.BesselIndex K)
    (hZ : cover (strictSpace BesselIndex.level) (S.a42HookN K) Z) (j : Fin 𝔰.ϱ) :
    Z *ᵥ a42SpineBasis 𝔰 K j.val - a42SpineBasis 𝔰 K (j.val+1) ∈
      frameSpan (K:=K) (a42SpineBasis 𝔰 K) (j.val+1) := by
  let col := fun x ↦ Z x (Sum.inl j) - a42SpineBasis 𝔰 K (j.val+1) x
  have hs (x : 𝔰.BesselIndex) (hlt : (j.val : ℕ) < BesselIndex.level x) : col x = 0 :=
    sub_eq_zero.mpr (((cover_entries _ _ _).mp hZ (Sum.inl j) x hlt).symm.trans (S.a42HookLowerColumn j x))
  have hx : Z *ᵥ a42SpineBasis 𝔰 K j.val - a42SpineBasis 𝔰 K (j.val+1) = col := by
    unfold a42SpineBasis; rw [idx_cast,Matrix.mulVec_single_one]; rfl
  rw [hx]
  apply (Submodule.mem_span_range_iff_exists_fun K).mpr
  let idx (t : Fin (j.val+1)) : Fin 𝔰.ϱ := ⟨t.val,t.isLt.trans_le j.isLt⟩
  refine ⟨fun t ↦ col (Sum.inl (idx t)),?_⟩
  funext x
  simp only [Finset.sum_apply,Pi.smul_apply]
  have hentry (t : Fin (j.val+1)) : a42SpineBasis 𝔰 K t.val x =
      (Pi.single (Sum.inl (idx t)) 1 : 𝔰.BesselIndex → K) x := by
    unfold a42SpineBasis; rw [show a42SpineIndex 𝔰 t.val = Sum.inl (idx t) from idx_cast (idx t)]
  simp_rw [hentry]
  rcases x with x|x
  · by_cases hlt : x.val < j.val+1
    · let t : Fin (j.val+1) := ⟨x.val,hlt⟩
      rw [sum_eq_single t]
      · simp [idx,t]
      · intro z _ hz
        have hne : (Sum.inl x : 𝔰.BesselIndex) ≠ Sum.inl (idx z) := by
          intro h; exact hz (Fin.ext ((congrArg Fin.val (Sum.inl.inj h)).symm))
        simp [Pi.single_eq_of_ne hne]
      · simp
    · rw [hs (Sum.inl x) (show j.val < x.val by omega)]
      apply sum_eq_zero; intro z _
      have hne : (Sum.inl x : 𝔰.BesselIndex) ≠ Sum.inl (idx z) := by
        intro eq; exact hlt ((congrArg Fin.val (Sum.inl.inj eq)) ▸ z.isLt)
      simp [Pi.single_eq_of_ne hne]
  · rw [hs _ (lt_of_lt_of_le j.isLt (le_level_inr x))]
    simp

end New.Filling

namespace New.Filling
open NumberField Matrix Finset Module Polynomial
open TrackA42.MatrixFourier TrackA42.Spine A32.AnalyticConjugacyTransfer A32.StructuralFinite
open scoped Classical
attribute [local instance low] Fintype.ofFinite
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

private theorem actual_tag {K : Type} [Field K] [Fintype K] {d : ℕ} (hd : d ≤ 𝔰.ϱ)
    (a : 𝔰.BesselIndex → K) (b : K)
    (ha : a - b • a42SpineBasis 𝔰 K d ∈ frameSpan (K:=K) (a42SpineBasis 𝔰 K) d)
    (Y : Matrix 𝔰.BesselIndex 𝔰.BesselIndex K) (g : GL 𝔰.BesselIndex K)
    (hcover : cover (strictSpace BesselIndex.level) (S.a42HookN K) (ad g Y)) :
    ∃ t : Fin d → K, aeval Y.toLin' (taggedPolynomial d b t) (g⁻¹ • S.a42SpineStart) = g⁻¹ • a := by
  let Z := ad g Y
  let e := a42SpineBasis 𝔰 K
  let a₀ := S.a42SpineStart (K:=K)
  have he0 : e 0 = a₀ := by
    change Pi.single (a42SpineIndex 𝔰 0) 1 = a₀
    rw [show a42SpineIndex 𝔰 0 = Sum.inl S.a42FirstIndex from idx_cast S.a42FirstIndex]
    rfl
  obtain ⟨t,ht⟩ := exists_tag Z.toLin' e d a b ha
    (fun j hj ↦ S.a42AffineSpineHessenberg Z hcover ⟨j,hj.trans_le hd⟩)
  refine ⟨t,?_⟩
  have step (v : 𝔰.BesselIndex → K) : g • Y.toLin' (g⁻¹ • v) = Z.toLin' v := by
    change g.val *ᵥ (Y *ᵥ ((g⁻¹).val *ᵥ v)) = (g.val*Y*(g⁻¹).val) *ᵥ v
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,Matrix.mul_assoc]
  have powers (j : ℕ) : g • ((Y.toLin'^j) (g⁻¹ • a₀)) = (Z.toLin'^j) a₀ := by
    induction j with
    | zero => simp
    | succ j ih =>
      simp only [pow_succ',End.mul_apply]
      rw [←(inv_smul_eq_iff.mpr ih.symm : g⁻¹ • ((Z.toLin'^j) a₀) = (Y.toLin'^j) (g⁻¹ • a₀))]
      exact step _
  apply (MulAction.injective g)
  change g • aeval Y.toLin' (taggedPolynomial d b t) (g⁻¹ • a₀) = g • (g⁻¹ • a)
  rw [smul_inv_smul,←ht,he0]
  simp only [taggedPolynomial,map_add,map_sum,map_mul,map_pow,aeval_C,aeval_X,
    LinearMap.add_apply,LinearMap.sum_apply,End.mul_apply]
  change g • (b • ((Y.toLin'^d) (g⁻¹ • a₀)) + ∑ j : Fin d,t j • ((Y.toLin'^j.val) (g⁻¹ • a₀))) =
    b • ((Z.toLin'^d) a₀) + ∑ j : Fin d,t j • ((Z.toLin'^j.val) a₀)
  simp only [smul_add,Finset.smul_sum,smul_comm g b,smul_comm g (t _),powers]

set_option maxHeartbeats 1000000 in
/-- Unconditional finite chosen-place price for a given leading coordinate
and every possible lower vector, all the way through the central coordinate z. -/
theorem a42WholeSpinePhysicalPrice [S.IsAdmissible] (i : Fin 2) (w : S.chosenPlaces i)
    {d : ℕ} (hd : d ≤ 𝔰.ϱ) (a : 𝔰.BesselIndex → ResField w.val) (b : ResField w.val) (hb : b ≠ 0)
    (ha : a-b • a42SpineBasis 𝔰 (ResField w.val) d ∈
      frameSpan (K:=ResField w.val) (a42SpineBasis 𝔰 (ResField w.val)) d) :
    let K := ResField w.val
    let q : ℝ := S.levelPrime i
    let G := GL 𝔰.BesselIndex K
    countingEnergy (conjugacyAverage (MulAction.stabilizer G a) (fun s ↦
      S.reducedChar (Pi.mulSingle i (Pi.mulSingle w
        (S.a32FullMiddleShear*s*(S.a32FullMiddleShear)⁻¹))))) ≤
      Fintype.card (MulAction.orbit G a) * (28*q^(-(9:ℝ)*𝔰.k/10)) := by
  intro K q G
  let C (Y : Matrix 𝔰.BesselIndex 𝔰.BesselIndex K) (g : G) :=
    cover (strictSpace BesselIndex.level) (S.a42HookN K) (ad g Y)
  let j (Y : Matrix 𝔰.BesselIndex 𝔰.BesselIndex K) (g : G) : Fin d → K :=
    if h : C Y g then (actual_tag S hd a b ha Y g h).choose else 0
  have hc : Fintype.card (Fin d → K) ≤ S.levelPrime i ^ d := by
    rw [Fintype.card_fun,Fintype.card_fin,← Nat.card_eq_fintype_card,S.card_resField_eq_levelPrime]
  apply S.a42PhysicalTaggedFrames i w hd (taggedPolynomial d b) (tagged_nonzero d hb)
    (tagged_degree d b) hc S.a42SpineStart a j
  · intro T g hC
    have h := (actual_tag S hd a b ha (LinearMap.toMatrix' T) g hC).choose_spec
    change C (LinearMap.toMatrix' T) g at hC
    simpa only [j,dite_eq_left hC,Matrix.toLin'_toMatrix'] using h
  · exact S.a42AlignedFramePrice i w

end New.Filling

namespace New.Filling
open NumberField Matrix Finset Module Polynomial
open TrackA42.MatrixFourier TrackA42.Spine A32.AnalyticConjugacyTransfer A32.StructuralFinite
open scoped Classical
attribute [local instance low] Fintype.ofFinite
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

private theorem frame_classification {K : Type} [Field K] (u : Fin (𝔰.ϱ+1) → K) (hu : u ≠ 0) :
    let a := inclMatrix K 𝔰.besselFrame *ᵥ u
    ∃ d : Fin (𝔰.ϱ+1), u d ≠ 0 ∧ a - u d • a42SpineBasis 𝔰 K d.val ∈
      frameSpan (K:=K) (a42SpineBasis 𝔰 K) d.val := by
  intro a
  let z := Finset.univ.filter (fun j ↦ u j ≠ 0)
  have hn : z.Nonempty := by
    obtain ⟨t,ht⟩ := Function.ne_iff.mp hu
    exact ⟨t,mem_filter.mpr ⟨mem_univ _,ht⟩⟩
  let d := z.max' hn
  have hlast := mem_filter.mp (z.max'_mem hn)
  refine ⟨d,hlast.2,?_⟩
  let J (s : Fin d.val) : Fin (𝔰.ϱ+1) := ⟨s.val,s.isLt.trans d.isLt⟩
  have idx (j : Fin (𝔰.ϱ+1)) : a42SpineIndex 𝔰 j.val = 𝔰.besselFrame j :=
    congrArg 𝔰.besselFrame (Fin.ext (min_eq_left (by omega)))
  apply (Submodule.mem_span_range_iff_exists_fun K).mpr
  refine ⟨fun s ↦ u (J s),?_⟩
  funext x
  have hfun (s : Fin d.val) : a42SpineBasis 𝔰 K s.val x =
      (Pi.single (𝔰.besselFrame (J s)) 1 : 𝔰.BesselIndex → K) x := by
    unfold a42SpineBasis; rw [show a42SpineIndex 𝔰 s.val = 𝔰.besselFrame (J s) from idx (J s)]
  simp only [Finset.sum_apply,Pi.smul_apply,hfun,Pi.sub_apply]
  have hbase : a42SpineBasis 𝔰 K d.val x = (Pi.single (𝔰.besselFrame d) 1 : 𝔰.BesselIndex → K) x := by
    unfold a42SpineBasis; rw [idx]
  rw [hbase]
  by_cases hx : x ∈ Set.range 𝔰.besselFrame
  · obtain ⟨t,rfl⟩ := hx
    have hcoord : a (𝔰.besselFrame t) = u t := by
      change (inclMatrix K 𝔰.besselFrame *ᵥ u) (𝔰.besselFrame t) = u t
      simp [inclMatrix,mulVec,dotProduct,Matrix.one_apply,besselFrame_injective.eq_iff]
    rw [hcoord]
    rcases lt_trichotomy t.val d.val with h|h|h
    · let s : Fin d.val := ⟨t.val,h⟩
      have hne := besselFrame_injective.ne (show t ≠ d from Fin.ne_of_lt h)
      rw [Pi.single_eq_of_ne hne,smul_zero,sub_zero,sum_eq_single s]
      · simp [s,J]
      · intro z _ hz
        have hne : 𝔰.besselFrame t ≠ 𝔰.besselFrame (J z) :=
          besselFrame_injective.ne (fun eq ↦ hz (Fin.ext ((congrArg Fin.val eq).symm)))
        simp [Pi.single_eq_of_ne hne]
      · simp
    · obtain rfl : t = d := Fin.ext h
      simp only [Pi.single_eq_same,smul_eq_mul,mul_one,sub_self]
      apply sum_eq_zero; intro s _
      have hne := besselFrame_injective.ne (show d ≠ J s from Fin.ne_of_gt s.isLt)
      simp [Pi.single_eq_of_ne hne]
    · have ht : u t = 0 := by
        by_contra hne
        exact (not_le.mpr h) (z.le_max' _ (mem_filter.mpr ⟨mem_univ _,hne⟩))
      have hne := besselFrame_injective.ne (show t ≠ d from Fin.ne_of_gt h)
      rw [ht,Pi.single_eq_of_ne hne,smul_zero,sub_zero]
      apply sum_eq_zero; intro s _
      have hne := besselFrame_injective.ne (show t ≠ J s from Fin.ne_of_gt (s.isLt.trans h))
      simp [Pi.single_eq_of_ne hne]
  · have coord (t : Fin (𝔰.ϱ+1)) : x ≠ 𝔰.besselFrame t := fun eq ↦ hx ⟨t,eq.symm⟩
    have hcoord : a x = 0 := by
      change (inclMatrix K 𝔰.besselFrame *ᵥ u) x = 0
      simp [inclMatrix,mulVec,dotProduct,coord]
    simp [hcoord,Pi.single_eq_of_ne (coord d)]
    apply sum_eq_zero; intro j _
    simp [Pi.single_eq_of_ne (coord (J j))]

private theorem conj_average_fixed {G : Type*} [Group G] [Fintype G] (H : Subgroup G) [Fintype H]
    (f : G → ℂ) (t : G) (ht : t ∈ H) :
    conjugacyAverage H (fun x ↦ f (t*x*t⁻¹)) = conjugacyAverage H f := by
  funext x
  unfold conjugacyAverage
  congr 1
  apply Fintype.sum_equiv (Equiv.mulLeft (⟨t,ht⟩ : H))
  intro g; simp [mul_assoc]

set_option maxHeartbeats 1000000 in
/-- The complete actual *unsheared* direct finite vector fixer of the original
source frame; the shear lies inside every tested stabilizer. -/
theorem a42DirectFramePhysicalPrice [S.IsAdmissible] (i : Fin 2) (w : S.chosenPlaces i)
    (u : Fin (𝔰.ϱ+1) → ResField w.val) (hu : u ≠ 0) :
    let K := ResField w.val
    let a := inclMatrix K 𝔰.besselFrame *ᵥ u
    let q : ℝ := S.levelPrime i
    let G := GL 𝔰.BesselIndex K
    countingEnergy (conjugacyAverage (MulAction.stabilizer G a) (fun s ↦
      S.reducedChar (Pi.mulSingle i (Pi.mulSingle w s)))) ≤
      Fintype.card (MulAction.orbit G a) * (28*q^(-(9:ℝ)*𝔰.k/10)) := by
  intro K a q G
  obtain ⟨d,hd,ha⟩ := frame_classification u hu
  have hh := S.a42WholeSpinePhysicalPrice i w (Nat.le_of_lt_succ d.isLt) a (u d) hd ha
  let H := MulAction.stabilizer G a
  let f := fun s : G ↦ S.reducedChar (Pi.mulSingle i (Pi.mulSingle w s))
  have ht : S.a32FullMiddleShear (K:=K) ∈ H := by
    have hcoord : a (𝔰.indexX₀ 𝔰.k₀) = 0 := by
      have neq (t : Fin (𝔰.ϱ+1)) : 𝔰.indexX₀ 𝔰.k₀ ≠ 𝔰.besselFrame t := Ne.symm (a32Frame_ne_middleIndex t)
      simp [a,inclMatrix,mulVec,dotProduct,neq]
    change (1 + Matrix.single 𝔰.z (𝔰.indexX₀ 𝔰.k₀) (-(S.N:K)⁻¹)) *ᵥ a = a
    simp [Matrix.add_mulVec, Matrix.single_mulVec_eq,hcoord]
  change countingEnergy (conjugacyAverage H (fun s ↦ f (S.a32FullMiddleShear*s*(S.a32FullMiddleShear)⁻¹))) ≤ _ at hh
  rwa [conj_average_fixed H f S.a32FullMiddleShear ht] at hh

end New.Filling
