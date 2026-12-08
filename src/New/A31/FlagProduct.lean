import New.A31.FlagBlocks
noncomputable section
namespace New.FlagBlocks
open Matrix Finset Fintype Real Complex AddChar
open scoped Classical
variable {G I n m k H : Type*} [Group G] [Fintype G] [Fintype I] [DecidableEq I]
  [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Field k] [Fintype k] [DecidableEq k]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A common determinant failure on all sites. Only simultaneous stabilizers
on the active subset enter the Fourier bound. -/
theorem det_all_sites (ρ : I → G →* GL n k) (A C : I → Matrix n m k)
    {u : G → H} {β : G → ℝ} (hβ : ∀ g,0 ≤ β g)
    (hGram : ∀ a b, inner ℂ (u a) (u b) = (β (a⁻¹*b):ℂ)) {B W : ℝ} (hB : 0 ≤ B)
    (hcost : (card k:ℝ)^card m * √((card k:ℝ)^card n) ≤ W)
    (hfixX : ∀ (J : Finset I) (x : J → m → k), (∀ i,x i ≠ 0) →
      (∑ s : G with ∀ i : J, C i *ᵥ x i = invTransposeGL (ρ i s) • (C i *ᵥ x i), β s) ≤
        B*W⁻¹^#J)
    (hfixZ : ∀ (J : Finset I) (z : J → m → k), (∀ i,z i ≠ 0) →
      (∑ s : G with ∀ i : J, A i *ᵥ z i = ρ i s • (A i *ᵥ z i), β s) ≤ B*W⁻¹^#J) :
    (card k:ℝ)^card I * (∑ s : G with ∀ i, ((C i)ᵀ*(ρ i s).val*A i).det=0, β s)
      ≤ 3^card I * B := by
  classical
  obtain ⟨ψ,hψ⟩ : ∃ ψ : AddChar k ℂ, ψ.IsPrimitive :=
    ⟨_, FiniteField.primitiveChar_to_Complex_isPrimitive k⟩
  let Z (i : I) (s : G) := (C i)ᵀ*(ρ i s).val*A i
  let phase (i : I) (a : (m → k) × (m → k)) (s : G) := ψ (a.1 ᵥ* Z i s ⬝ᵥ a.2)
  refine multiSite_kernel_bound (X:=m → k) (card k) Fintype.card_pos β hβ
    (fun i s ↦ #{y | y ᵥ* Z i s=0}) _ (fun s hs i ↦ card_le_card_filter_vecMul_eq_zero (hs i))
    phase ?_ hB ?_
  · intro i s
    rw [Fintype.sum_prod_type]
    simp only [phase,Portfolio.GroupSparsityAndPositivity.sum_addChar_dotProduct_eq hψ]
    rw [Fintype.card_fun, Nat.cast_pow, natCast_card_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    split_ifs <;> simp_all only [mul_one,mul_zero]
  intro F
  let J := univ.filter (fun i ↦ (F i).1 ≠ 0 ∧ (F i).2 ≠ 0)
  let y (i : J) := (F i.val).1
  let v (i : J) := (F i.val).2
  have hy (i : J) : y i ≠ 0 := (mem_filter.mp i.property).2.1
  have hv (i : J) : v i ≠ 0 := (mem_filter.mp i.property).2.2
  let x (i : J) := C i *ᵥ y i
  let z (i : J) := A i *ᵥ v i
  have hfour := fourier_sum (fun i : J ↦ ρ i.val) x z hψ hGram (hfixX J y hy) (hfixZ J v hv)
  have heq (s : G) : ∏ i, phase i (F i) s = ψ (∑ i : J, x i ⬝ᵥ (ρ i.val s • z i)) := by
    have hs (i : I) (hi : i ∉ J) : phase i (F i) s = 1 := by
      by_cases h : (F i).1=0
      · simp [phase,h,AddChar.map_zero_eq_one]
      · have hh : (F i).2=0 := by
          by_contra hz; exact hi (mem_filter.mpr ⟨mem_univ _,h,hz⟩)
        simp [phase,hh,AddChar.map_zero_eq_one]
    rw [← Finset.prod_subset (s₁:=J) (s₂:=univ) (Finset.subset_univ _) (fun i _ hi ↦ hs i hi)]
    rw [← J.prod_attach (fun i ↦ phase i (F i) s)]
    change (∏ i : J, phase i.val (F i.val) s) = _
    have hsumψ (K : Finset J) (g : J → k) : ψ (∑ i ∈ K,g i)=∏ i ∈ K,ψ (g i) := by
      induction K using Finset.induction_on with
      | empty => simp [AddChar.map_zero_eq_one]
      | insert a S ha ih => rw [sum_insert ha,prod_insert ha,AddChar.map_add_eq_mul,ih]
    rw [hsumψ]
    apply Finset.prod_congr rfl
    intro i _
    congr 1
    dsimp [phase,Z,x,z,y,v]
    simp [Units.smul_def, dotProduct_mulVec, ← vecMul_vecMul, vecMul_transpose]
  have hprice : ∏ i, axisPrice (F i) = ((card (m → k):ℝ)⁻¹)^#J := by
    rw [← Finset.prod_subset (s₁:=J) (s₂:=univ) (Finset.subset_univ _) (fun i _ hi ↦ ?_)]
    · rw [← Finset.prod_const]
      exact prod_congr rfl fun i hi ↦ by
        obtain ⟨ha,hb⟩ := (mem_filter.mp hi).2
        simp [axisPrice,ha,hb]
    · by_cases ha : (F i).1=0
      · simp [axisPrice,ha]
      · have hb : (F i).2=0 := by by_contra hz; exact hi (mem_filter.mpr ⟨mem_univ _,ha,hz⟩)
        simp [axisPrice,hb]
  rw [hprice]
  simp only [heq]
  rw [Fintype.card_coe] at hfour
  apply hfour.trans
  rw [mul_left_comm,← mul_pow,Fintype.card_fun,Nat.cast_pow]
  apply mul_le_mul_of_nonneg_left _ hB
  have hp : 0 < (card k:ℝ)^card m := by positivity
  have hr : 0 < √((card k:ℝ)^card n) := by positivity
  have hw : 0 < W := (mul_pos hp hr).trans_le hcost
  apply pow_le_pow_left₀ (mul_nonneg hr.le (inv_nonneg.mpr hw.le))
  rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ hw hp, one_mul, mul_comm]
  exact hcost
end New.FlagBlocks
