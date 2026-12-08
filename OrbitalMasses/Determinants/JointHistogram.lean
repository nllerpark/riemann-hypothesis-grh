-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.OrbitalGeometry.JointDeterminantIncidence
import OrbitalMasses.OrbitalGeometry.WeightedFixer
noncomputable section
namespace A32.JointKernel
open New TrackA32 Finset Fintype Matrix Complex
open A32.ProductFieldFourier Portfolio.GroupSparsityAndPositivity
open scoped Classical BigOperators InnerProductSpace

/-- Exact weighted single-direction counting. -/
theorem direction_sum_eq_histogram {G V : Type*} [Fintype G] [Fintype V] [Zero V]
    [DecidableEq V] (F : G → V → Prop) [∀ g v,Decidable (F g v)] (Θ : G → ℝ) :
    (∑ v : V with v ≠ 0,∑ g : G with F g v,Θ g) =
      ∑ g : G,(fixedDirections F g : ℝ)*Θ g := by
  simp only [fixedDirections,natCast_card_filter,sum_mul,boole_mul,sum_filter]
  conv_rhs => rw [sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  by_cases hv : v=0 <;> simp [hv]

/-- Exact same-source intersection counting. The weight is never factored. -/
theorem joint_direction_sum_eq_histogram {G V₀ V₁ : Type*} [Fintype G] [Fintype V₀] [Fintype V₁]
    [Zero V₀] [Zero V₁] [DecidableEq V₀] [DecidableEq V₁]
    (F₀ : G → V₀ → Prop) (F₁ : G → V₁ → Prop)
    [∀ g v,Decidable (F₀ g v)] [∀ g v,Decidable (F₁ g v)] (Θ : G → ℝ) :
    (∑ v₀ : V₀ with v₀ ≠ 0,∑ v₁ : V₁ with v₁ ≠ 0,
      ∑ g : G with F₀ g v₀ ∧ F₁ g v₁,Θ g) =
      ∑ g : G,(fixedDirections F₀ g : ℝ)*(fixedDirections F₁ g : ℝ)*Θ g := by
  symm
  simp only [fixedDirections,natCast_card_filter,sum_mul,mul_sum,boole_mul,sum_filter]
  conv_lhs =>
    rw [sum_comm]
    arg 2
    ext v₁
    rw [sum_comm]
  rw [sum_comm]
  apply Finset.sum_congr rfl
  intro v₀ _
  by_cases h₀ : v₀=0
  · simp [h₀]
  · simp only [h₀,ne_eq,not_false_eq_true,ite_true,true_and]
    apply Finset.sum_congr rfl
    intro v₁ _
    by_cases h₁ : v₁=0
    · simp [h₁]
    · simp only [h₁,not_false_eq_true,ite_true,true_and]
      apply Finset.sum_congr rfl
      intro g _
      split_ifs <;> simp_all

variable {G n k m : Type*} [Group G] [Fintype G] [Fintype n] [DecidableEq n]
  [Field k] [Fintype k] [DecidableEq k] [Fintype m] [DecidableEq m]

theorem singleCost_eq_histogram (π : G →* GL n k) (A B : Matrix n m k) (Θ : G → ℝ) :
    singleCost π A B Θ = Real.sqrt ((card k : ℝ)^card n)/2 *
      ∑ g : G,((fixedDirections (fun s v => (π s).val *ᵥ (A *ᵥ v)=A *ᵥ v) g : ℝ)+
        (fixedDirections (fun s y => ((invTransposeAut.comp π) s).val *ᵥ (B *ᵥ y)=B *ᵥ y) g : ℝ))*Θ g := by
  unfold singleCost directMass dualMass
  rw [direction_sum_eq_histogram (fun (s : G) (v : m → k) => (π s).val *ᵥ (A *ᵥ v)=A *ᵥ v) Θ,
    direction_sum_eq_histogram (fun (s : G) (y : m → k) => ((invTransposeAut.comp π) s).val *ᵥ (B *ᵥ y)=B *ᵥ y) Θ]
  simp only [add_mul,sum_add_distrib]


variable {k₀ k₁ m₀ m₁ : Type*}
  [Field k₀] [Field k₁] [Fintype k₀] [Fintype k₁] [DecidableEq k₀] [DecidableEq k₁]
  [Fintype m₀] [Fintype m₁] [DecidableEq m₀] [DecidableEq m₁]

/-- The mixed cost is exactly the sum of same-orientation count products under beta. -/
theorem jointCost_eq_histogram (π : G →* GL n k₀) (σ : G →* GL n k₁)
    (A₀ B₀ : Matrix n m₀ k₀) (A₁ B₁ : Matrix n m₁ k₁) (Θ : G → ℝ) :
    jointCost π σ A₀ B₀ A₁ B₁ Θ = Real.sqrt (((card k₀ : ℝ)*card k₁)^card n)/2 *
      ∑ g : G,
        ((fixedDirections (fun s v => (π s).val *ᵥ (A₀ *ᵥ v)=A₀ *ᵥ v) g : ℝ)*
          (fixedDirections (fun s v => (σ s).val *ᵥ (A₁ *ᵥ v)=A₁ *ᵥ v) g : ℝ)+
         (fixedDirections (fun s y => ((invTransposeAut.comp π) s).val *ᵥ (B₀ *ᵥ y)=B₀ *ᵥ y) g : ℝ)*
          (fixedDirections (fun s y => ((invTransposeAut.comp σ) s).val *ᵥ (B₁ *ᵥ y)=B₁ *ᵥ y) g : ℝ))*Θ g := by
  unfold jointCost jointDirectMass jointDualMass
  rw [joint_direction_sum_eq_histogram
    (fun (s : G) (v : m₀ → k₀) => (π s).val *ᵥ (A₀ *ᵥ v)=A₀ *ᵥ v)
    (fun (s : G) (v : m₁ → k₁) => (σ s).val *ᵥ (A₁ *ᵥ v)=A₁ *ᵥ v) Θ,
    joint_direction_sum_eq_histogram
    (fun (s : G) (y : m₀ → k₀) => ((invTransposeAut.comp π) s).val *ᵥ (B₀ *ᵥ y)=B₀ *ᵥ y)
    (fun (s : G) (y : m₁ → k₁) => ((invTransposeAut.comp σ) s).val *ᵥ (B₁ *ᵥ y)=B₁ *ᵥ y) Θ]
  simp only [add_mul,sum_add_distrib]

/- Empty minor on either side has determinant one, so both-singular mass is zero. -/
omit [Fintype k₀] [Fintype k₁] in
theorem joint_singular_mass_zero_left [IsEmpty m₀]
    (π : G →* GL n k₀) (σ : G →* GL n k₁)
    (A₀ B₀ : Matrix n m₀ k₀) (A₁ B₁ : Matrix n m₁ k₁) (Θ : G → ℝ) :
    (∑ g : G with (B₀ᵀ*(π g).val*A₀).det=0 ∧ (B₁ᵀ*(σ g).val*A₁).det=0,Θ g)=0 := by
  simp [Matrix.det_isEmpty]

omit [Fintype k₀] [Fintype k₁] in
theorem joint_singular_mass_zero_right [IsEmpty m₁]
    (π : G →* GL n k₀) (σ : G →* GL n k₁)
    (A₀ B₀ : Matrix n m₀ k₀) (A₁ B₁ : Matrix n m₁ k₁) (Θ : G → ℝ) :
    (∑ g : G with (B₀ᵀ*(π g).val*A₀).det=0 ∧ (B₁ᵀ*(σ g).val*A₁).det=0,Θ g)=0 := by
  simp [Matrix.det_isEmpty]

end A32.JointKernel
