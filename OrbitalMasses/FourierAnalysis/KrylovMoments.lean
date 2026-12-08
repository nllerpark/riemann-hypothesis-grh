import OrbitalMasses.FourierAnalysis.KrylovPlanes

noncomputable section
open Finset Module
open scoped Classical
namespace TrackA42.Krylov

attribute [local instance low] Fintype.ofFinite
variable (K V : Type*) [Field K] [Fintype K] [AddCommGroup V] [Module K V] [Finite V]

local instance : Finite (Module.End K V) :=
  Finite.of_injective (fun Y : Module.End K V ↦ (Y : V → V)) DFunLike.coe_injective

/-- The least invariant subspace containing a vector has dimension at most d
iff there is such a containing space of dimension at most d. -/
def short (d : ℕ) (Y : Module.End K V) (v : V) : Prop :=
  ∃ W : Submodule K V, preserves K V Y W ∧ v ∈ W ∧ finrank K W ≤ d

omit [Fintype K] in
private theorem cover {m d : ℕ} (Y : Module.End K V) (v : Fin m → V)
    (hv : ∀ i, short K V d Y (v i)) :
    ∃ W : Submodule K V, preserves K V Y W ∧ (∀ i, v i ∈ W) ∧ finrank K W ≤ m*d := by
  induction m with
  | zero =>
    refine ⟨⊥,?_,fun i ↦ i.elim0,by simp⟩
    intro x hx
    have h : x = 0 := by simpa using hx
    simp [h]
  | succ n ih =>
    obtain ⟨W,hW,hvW,hdW⟩ := ih (fun i ↦ v i.castSucc) (fun i ↦ hv i.castSucc)
    obtain ⟨T,hT,ht,hdT⟩ := hv (Fin.last n)
    refine ⟨W ⊔ T,?_,?_,?_⟩
    · intro x hx
      obtain ⟨u,hu,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
      rw [map_add]
      exact Submodule.add_mem_sup (hW u hu) (hT b hb)
    · exact Fin.lastCases (Submodule.mem_sup_right ht) (fun i ↦ Submodule.mem_sup_left (hvW i))
    · have h := Submodule.finrank_sup_add_finrank_inf_eq W T
      rw [Nat.succ_mul]; omega

abbrev Short (d : ℕ) (Y : Module.End K V) := {v : V // short K V d Y v}

private theorem count_tuples (m d : ℕ) :
    (∑ Y : Module.End K V, Nat.card (Short K V d Y)^m) ≤
      ∑ j : Fin (m*d+1), ∑ W : Planes K V j,
        Nat.card {Y : Module.End K V // preserves K V Y W.1} * (Fintype.card K)^(j.val*m) := by
  classical
  let A := (Σ Y : Module.End K V, Fin m → Short K V d Y)
  let B := (Σ j : Fin (m*d+1), Σ W : Planes K V j,
    {Y : Module.End K V // preserves K V Y W.1} × (Fin m → W.1))
  let sel (p : A) := (cover K V p.1 (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2)).choose
  have hs (p : A) := (cover K V p.1 (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i).2)).choose_spec
  let f (p : A) : B :=
    ⟨⟨finrank K (sel p),by have h := (hs p).2.2; exact Nat.lt_succ_of_le h⟩,⟨sel p,rfl⟩,
      ⟨p.1,(hs p).1⟩,fun i ↦ ⟨(p.2 i).1,(hs p).2.1 i⟩⟩
  let forget (b : B) : Module.End K V × (Fin m → V) := (b.2.2.1.val,fun i ↦ (b.2.2.2 i).1)
  have hinj : Function.Injective f := by
    rintro ⟨Y,x⟩ ⟨Z,z⟩ h
    have h' := congrArg forget h
    have hy : Y = Z := congrArg Prod.fst h'
    subst Z
    have hx : x = z := by
      funext i
      exact Subtype.ext (congrFun (congrArg Prod.snd h') i)
    rw [hx]
  have hc := Nat.card_le_card_of_injective f hinj
  dsimp only [A,B] at hc
  simp only [Nat.card_sigma, Nat.card_prod, Nat.card_fun,Nat.card_fin] at hc
  apply hc.trans_eq
  apply sum_congr rfl; intro j _
  apply sum_congr rfl; intro W _
  rw [Module.natCard_eq_pow_finrank (K:=K) (V:=W.1),Nat.card_eq_fintype_card (α:=K),W.2,pow_mul]

private theorem rank_layer (m s : ℕ) :
    (∑ W : Planes K V s, (Nat.card {Y : Module.End K V // preserves K V Y W.1} : ℝ) *
       (Fintype.card K : ℝ)^(s*m)) ≤
       4 * Nat.card (Module.End K V) * (Fintype.card K : ℝ)^(s*m) := by
  classical
  by_cases h : Nonempty (Planes K V s)
  · let W := h.some
    let q : ℝ := Fintype.card K
    let r := finrank K V
    let z : ℝ := q^(s*(r-s))
    have hz : 0 < z := by dsimp [z,q]; positivity
    have prodCount (T : Planes K V s) :
        (Nat.card {Y : Module.End K V // preserves K V Y T.1} : ℝ)*z =
        Nat.card (Module.End K V) := by
      have hcount := invariant_count K V T.1
      rw [T.2] at hcount
      dsimp [z,q,r]
      exact_mod_cast hcount
    have hb := bases_lower K s
    have hP : (Nat.card (Planes K V s) : ℝ) * Nat.card (Bases K s) ≤ q^(r*s) := by
      dsimp [q,r]
      exact_mod_cast planes_times_bases K V s
    have hsr : s ≤ r := W.2 ▸ Submodule.finrank_le W.1
    have hdim : r*s=s*(r-s)+s*s := by rw [←Nat.mul_add,Nat.sub_add_cancel hsr,Nat.mul_comm]
    rw [hdim,pow_add] at hP
    have hplanes : (Nat.card (Planes K V s):ℝ) ≤ 4*z := by
      apply (le_of_mul_le_mul_right (a:=q^(s*s)) _ (by dsimp [q]; positivity))
      calc _ ≤ (Nat.card (Planes K V s):ℝ)*(4*Nat.card (Bases K s)) := by gcongr
           _ ≤ _ := by dsimp [z]; linarith only [hP]
    change (∑ T : Planes K V s, _ * q^(s*m)) ≤ _
    rw [←sum_mul]
    apply mul_le_mul_of_nonneg_right _ (by dsimp [q]; positivity)
    apply (le_of_mul_le_mul_right (a:=z) _ hz)
    rw [sum_mul]
    simp_rw [prodCount]
    simp only [sum_const,card_univ,nsmul_eq_mul, ←Nat.card_eq_fintype_card]
    nlinarith only [mul_le_mul_of_nonneg_right hplanes (Nat.cast_nonneg (Nat.card (Module.End K V)))]
  · have : IsEmpty (Planes K V s) := not_nonempty_iff.mp h
    simp only [univ_eq_empty, sum_empty]; positivity

/-- Uniform endomorphisms, with replacement in the vector tuple. No invertibility
or independence of the repeated vector tests is assumed. -/
theorem short_moment (m d : ℕ) (hm : 1 ≤ m) :
    (∑ Y : Module.End K V, (Nat.card (Short K V d Y) : ℝ)^m) ≤
      Nat.card (Module.End K V) * (8 * (Fintype.card K : ℝ)^(m*m*d)) := by
  classical
  let q : ℝ := Fintype.card K
  have hq : 2 ≤ q := by dsimp [q]; exact_mod_cast (show 2 ≤ Fintype.card K from Fintype.one_lt_card)
  have hx : 2 ≤ q^m := hq.trans (le_self_pow₀ (by linarith) (by omega))
  have N (c : ℕ) : (∑ j ∈ range (c+1), (q^m)^j) ≤ 2*(q^m)^c := by
    induction c with
    | zero => simp
    | succ t ih =>
      rw [sum_range_succ,pow_succ (q^m) t]
      nlinarith only [ih,mul_le_mul_of_nonneg_left hx (show 0 ≤ (q^m)^t by dsimp [q]; positivity)]
  have hc := count_tuples K V m d
  have hcr : (∑ Y : Module.End K V, (Nat.card (Short K V d Y):ℝ)^m) ≤
      ∑ j : Fin (m*d+1), ∑ W : Planes K V j,
        (Nat.card {Y : Module.End K V // preserves K V Y W.1}:ℝ) * q^(j.val*m) := by
    dsimp [q]; exact_mod_cast hc
  refine hcr.trans ((sum_le_sum (fun (j : Fin (m*d+1)) _ ↦ rank_layer K V m j.val)).trans ?_)
  change ∑ j : Fin (m*d+1), 4 * (Nat.card (Module.End K V):ℝ) * q^(j.val*m) ≤ _
  simp_rw [Nat.mul_comm _ m,pow_mul]
  rw [←mul_sum, Fin.sum_univ_eq_sum_range]
  calc _ ≤ (4*(Nat.card (Module.End K V):ℝ))*(2*(q^m)^(m*d)) := by gcongr; exact N _
       _ = _ := by rw [←pow_mul,←Nat.mul_assoc]; ring

end TrackA42.Krylov
