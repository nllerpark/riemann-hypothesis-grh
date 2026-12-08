import Mathlib

noncomputable section
open Finset Fintype Module
open scoped Classical
namespace TrackA42.Krylov

attribute [local instance low] Fintype.ofFinite

variable (K V : Type*) [Field K] [Fintype K] [AddCommGroup V] [Module K V] [Finite V]

def preserves (Y : Module.End K V) (W : Submodule K V) : Prop :=
  ∀ v ∈ W, Y v ∈ W

private def lowerBlock (W : Submodule K V) :
    Module.End K V →ₗ[K] (W →ₗ[K] V ⧸ W) where
  toFun Y := W.mkQ.comp (Y.comp W.subtype)
  map_add' := by intro X Y; ext; simp
  map_smul' := by intro t Y; ext; simp

omit [Fintype K] in
private theorem lower_surj (W : Submodule K V) : Function.Surjective (lowerBlock K V W) := by
  obtain ⟨j,hj⟩ := W.mkQ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 W.mkQ_surjective)
  obtain ⟨p,hp⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
  intro f
  refine ⟨(j.comp f).comp p,?_⟩
  ext x
  change W.mkQ (j (f (p (W.subtype x)))) = f x
  rw [show p (W.subtype x) = x from DFunLike.congr_fun hp x]
  exact DFunLike.congr_fun hj _

/-- Exact cost of preserving a specified subspace under a uniformly chosen endomorphism. -/
theorem invariant_count (W : Submodule K V) :
    Nat.card {Y : Module.End K V // preserves K V Y W} *
      Fintype.card K ^ (finrank K W * (finrank K V-finrank K W)) =
      Nat.card (Module.End K V) := by
  let L := lowerBlock K V W
  have hm (Y : Module.End K V) : Y ∈ LinearMap.ker L ↔ preserves K V Y W := by
    rw [LinearMap.mem_ker]
    constructor
    · intro h x hx
      have hx' := DFunLike.congr_fun h (⟨x,hx⟩ : W)
      exact (Submodule.Quotient.mk_eq_zero W).mp hx'
    · intro h
      ext x
      exact (Submodule.Quotient.mk_eq_zero W).mpr (h x x.prop)
  let e : {Y : Module.End K V // preserves K V Y W} ≃ L.ker :=
    Equiv.subtypeEquivProp (funext fun Y ↦ propext (hm Y).symm)
  have hq := W.finrank_quotient_add_finrank
  have h := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 (lower_surj K V W), finrank_top, Module.finrank_linearMap] at h
  have hdim : finrank K L.ker + finrank K W*(finrank K V-finrank K W) = finrank K (Module.End K V) := by
    have hu : finrank K (V ⧸ W) = finrank K V-finrank K W := by omega
    rw [←hu, add_comm]
    exact h
  rw [Nat.card_congr e, Module.natCard_eq_pow_finrank (K:=K) (V:=L.ker),Module.natCard_eq_pow_finrank (K:=K) (V:=Module.End K V),Nat.card_eq_fintype_card,←pow_add,hdim]

abbrev Planes (s : ℕ) := {W : Submodule K V // finrank K W = s}
abbrev Bases (s : ℕ) := {v : Fin s → (Fin s → K) // LinearIndependent K v}

/-- Counting ordered bases simultaneously in all s-planes avoids any choice of measure on the Grassmannian. -/
theorem planes_times_bases (s : ℕ) :
    Nat.card (Planes K V s) * Nat.card (Bases K s) ≤ (Fintype.card K)^(finrank K V * s) := by
  let e (W : Planes K V s) : (Fin s → K) ≃ₗ[K] W.1 :=
    (Module.finBasisOfFinrankEq K W.1 W.2).equivFun.symm
  let incl (W : Planes K V s) : (Fin s → K) →ₗ[K] V := W.1.subtype.comp (e W).toLinearMap
  let F (p : Planes K V s × Bases K s) := incl p.1 ∘ p.2.val
  have spanF (p : Planes K V s × Bases K s) : Submodule.span K (Set.range (F p)) = p.1.1 := by
    change Submodule.span K (Set.range (incl p.1 ∘ p.2.val)) = _
    rw [Set.range_comp, ←Submodule.map_span, p.2.2.span_eq_top_of_card_eq_finrank' (by simp),
      Submodule.map_top]
    dsimp [incl]
    rw [LinearMap.range_comp, LinearEquiv.range,Submodule.map_top,Submodule.range_subtype]
  have inj : Function.Injective F := by
    rintro ⟨W,x⟩ ⟨T,y⟩ he
    have hW : W = T := Subtype.ext ((spanF (W,x)).symm.trans ((congrArg (fun v ↦ Submodule.span K (Set.range v)) he).trans (spanF (T,y))))
    subst T
    have hxy : x = y := by
      apply Subtype.ext
      funext i
      exact (e W).injective (Subtype.ext (congrFun he i))
    rw [hxy]
  have hc := Nat.card_le_card_of_injective F inj
  simpa only [Nat.card_prod,Nat.card_fun,Nat.card_fin,Module.natCard_eq_pow_finrank (K:=K) (V:=V),
    Nat.card_eq_fintype_card (α:=K), ←pow_mul] using hc

private theorem loss_product (x : ℕ → ℝ) (a : ℕ) (hz : ∀ i < a, 0 ≤ x i)
    (ho : ∀ i < a, x i ≤ 1) :
    1 - ∑ i ∈ range a, x i ≤ ∏ i ∈ range a, (1-x i) := by
  induction a with
  | zero => simp
  | succ n ih =>
    have h := ih (fun i hi ↦ hz i (by omega)) (fun i hi ↦ ho i (by omega))
    have hp : ∏ i ∈ range n, (1-x i) ≤ 1 :=
      Finset.prod_le_one₀ (fun i hi ↦ sub_nonneg.mpr (ho i (by simpa using lt_trans (mem_range.mp hi) n.lt_succ_self)))
        (fun i hi ↦ sub_le_self _ (hz i (lt_trans (mem_range.mp hi) n.lt_succ_self)))
    rw [sum_range_succ,prod_range_succ]
    nlinarith only [h,mul_nonneg (hz n n.lt_succ_self) (sub_nonneg.mpr hp)]

/-- At least a quarter of all square matrices are ordered bases, also over F₂. -/
theorem bases_lower (s : ℕ) :
    (Fintype.card K : ℝ)^(s*s) ≤ 4 * Nat.card (Bases K s) := by
  classical
  let q : ℝ := Fintype.card K
  have hq : 2 ≤ q := by dsimp [q]; exact_mod_cast (show 2 ≤ Fintype.card K from Fintype.one_lt_card)
  have hq1 : 1 ≤ q := by linarith
  have hq0 : 0 < q := by linarith
  have hc := card_linearIndependent (K:=K) (V:=Fin s → K) (k:=s) (by simp)
  simp only [Module.finrank_pi,Fintype.card_fin] at hc
  change Nat.card (Bases K s) = _ at hc
  rw [hc,Fin.prod_univ_eq_prod_range (fun i ↦ Fintype.card K^s - Fintype.card K^i),Nat.cast_prod]
  cases s with
  | zero => simp
  | succ n =>
    let Q := q^(n+1)
    have hQ : 0 < Q := pow_pos hq0 _
    have hi (i) (h : i ≤ n) : q^i ≤ Q := pow_le_pow_right₀ hq1 (by omega)
    have hgeom (m : ℕ) : (∑ j ∈ range m, q^j) ≤ q^m := by
      induction m with
      | zero => simp
      | succ t ih =>
        rw [sum_range_succ,pow_succ]
        nlinarith only [ih,mul_le_mul_of_nonneg_left hq (pow_nonneg hq0.le t)]
    have hrn : q^n/Q ≤ 1/2 := by
      rw [div_le_div_iff₀ hQ (by norm_num)]
      dsimp only [Q]; rw [pow_succ]
      nlinarith only [mul_le_mul_of_nonneg_left hq (pow_nonneg hq0.le n)]
    have hg : ∑ i ∈ range n, q^i/Q ≤ 1/2 := by
      rw [←sum_div]
      exact (div_le_div_of_nonneg_right (hgeom n) hQ.le).trans hrn
    have hp := loss_product (fun i ↦ q^i/Q) n (fun i _ ↦ by positivity)
      (fun i h ↦ (div_le_one hQ).mpr (hi _ h.le))
    have ht : (1/4:ℝ) ≤ ∏ i ∈ range (n+1), (1-q^i/Q) := by
      rw [prod_range_succ]
      calc (1/4:ℝ) = (1/2)*(1/2) := by norm_num
           _ ≤ _ := mul_le_mul (by linarith only [hp,hg]) (by linarith only [hrn])
             (by norm_num) (by linarith only [hp,hg])
    have hdiv : (∏ i ∈ range (n+1), (1-q^i/Q)) =
        (∏ i ∈ range (n+1), (Q-q^i)) / Q^(n+1) := by
      rw [show Q^(n+1) = ∏ _i ∈ range (n+1), Q by simp, ←Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro i _
      field_simp
    rw [hdiv,le_div_iff₀ (pow_pos hQ _)] at ht
    have castgap (i : ℕ) (h : i ∈ range (n+1)) :
        ((Fintype.card K^(n+1)-Fintype.card K^i : ℕ) : ℝ) = Q-q^i := by
      rw [Nat.cast_sub (Nat.pow_le_pow_right (by exact Fintype.card_pos) (mem_range.mp h).le)]
      push_cast
      rfl
    simp_rw [Finset.prod_congr rfl castgap]
    change q^((n+1)*(n+1)) ≤ _
    rw [pow_mul]
    change Q^(n+1) ≤ _
    linarith only [ht]

end TrackA42.Krylov
