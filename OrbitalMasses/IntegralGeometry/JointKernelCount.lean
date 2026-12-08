-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.FourierAnalysis.JointFourierMean
noncomputable section
namespace A32.JointKernel
open New Finset Fintype Matrix Complex AddChar
open scoped Classical BigOperators

/-- Count only nonzero left-kernel vectors. -/
def nonzeroKernelCount {k m : Type*} [Field k] [Fintype k] [DecidableEq k] [Fintype m] [DecidableEq m]
    (Z : Matrix m m k) : ℕ := #{y : m → k | y ≠ 0 ∧ y ᵥ* Z=0}

theorem sub_one_card_le_nonzeroKernelCount {k m : Type*} [Field k] [Fintype k]
    [DecidableEq k] [Fintype m] [DecidableEq m] {Z : Matrix m m k} (hZ : Z.det=0) :
    (card k : ℝ)-1 ≤ nonzeroKernelCount Z := by
  have hz : (0 : m → k) ∈ (univ.filter fun y => y ᵥ* Z=0) := by simp
  have he : (univ.filter fun y : m → k => y ᵥ* Z=0).erase 0 =
      (univ.filter fun y : m → k => y ≠ 0 ∧ y ᵥ* Z=0) := by
    ext y; simp [and_comm]
  have hc := Finset.card_erase_add_one hz
  rw [he] at hc
  have hf : (card k : ℝ) ≤ #{y : m → k | y ᵥ* Z=0} :=
    mod_cast card_le_card_filter_vecMul_eq_zero hZ
  have hc' : (nonzeroKernelCount Z : ℝ)+1 = #{y : m → k | y ᵥ* Z=0} := by
    exact_mod_cast hc
  linarith

theorem card_nonzero_vectors {k m : Type*} [Field k] [Fintype k]
    [DecidableEq k] [Fintype m] [DecidableEq m] :
    ((#{y : m → k | y ≠ 0} : ℕ) : ℝ) = (card k : ℝ)^card m-1 := by
  have he : (univ.filter fun y : m → k => y ≠ 0) = univ.erase 0 := by ext; simp
  rw [he,card_erase_of_mem (mem_univ _),card_univ,
    Nat.cast_sub (Fintype.card_pos_iff.mpr (⟨0⟩ : Nonempty (m → k))),Nat.cast_one,
    Fintype.card_fun,Nat.cast_pow]

section Joint
variable {G k₀ k₁ m₀ m₁ : Type*} [Fintype G]
  [Field k₀] [Field k₁] [Fintype k₀] [Fintype k₁] [DecidableEq k₀] [DecidableEq k₁]
  [Fintype m₀] [Fintype m₁] [DecidableEq m₀] [DecidableEq m₁]
  (Z₀ : G → Matrix m₀ m₀ k₀) (Z₁ : G → Matrix m₁ m₁ k₁) (Θ : G → ℝ)

/-- Both-singular incidence is bounded pointwise by the product of nonzero-kernel counts. -/
theorem joint_singular_le_kernel_product (hΘ : ∀ g,0 ≤ Θ g) :
    ((card k₀ : ℝ)-1)*((card k₁ : ℝ)-1)*
      (∑ g : G with (Z₀ g).det=0 ∧ (Z₁ g).det=0,Θ g) ≤
    ∑ g : G,(nonzeroKernelCount (Z₀ g) : ℝ)*(nonzeroKernelCount (Z₁ g) : ℝ)*Θ g := by
  rw [mul_sum,sum_filter]
  apply Finset.sum_le_sum
  intro g _
  split_ifs with hg
  · apply mul_le_mul_of_nonneg_right _ (hΘ g)
    exact mul_le_mul (sub_one_card_le_nonzeroKernelCount hg.1)
      (sub_one_card_le_nonzeroKernelCount hg.2)
      (by
        have h : 1 ≤ (card k₁ : ℝ) := by exact_mod_cast Fintype.one_lt_card.le
        linarith)
      (Nat.cast_nonneg _)
  · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hΘ g)

/-- Exact two-field orthogonality under a common weight. -/
theorem joint_kernel_fourier_eq {ψ : AddChar k₀ ℂ} {χ : AddChar k₁ ℂ}
    (hψ : ψ.IsPrimitive) (hχ : χ.IsPrimitive) :
    ∑ g : G,(nonzeroKernelCount (Z₀ g) : ℝ)*(nonzeroKernelCount (Z₁ g) : ℝ)*Θ g =
      ∑ y₀ : m₀ → k₀ with y₀ ≠ 0,∑ y₁ : m₁ → k₁ with y₁ ≠ 0,
        𝔼 v₀ : m₀ → k₀,𝔼 v₁ : m₁ → k₁,
        (∑ g : G,(ψ (y₀ ᵥ* Z₀ g ⬝ᵥ v₀)*χ (y₁ ᵥ* Z₁ g ⬝ᵥ v₁))*Θ g).re := by
  have mean_char (y₀ : m₀ → k₀) (y₁ : m₁ → k₁) (g : G) :
      (𝔼 v₀ : m₀ → k₀,𝔼 v₁ : m₁ → k₁,
        (ψ (y₀ ᵥ* Z₀ g ⬝ᵥ v₀)*χ (y₁ ᵥ* Z₁ g ⬝ᵥ v₁))*(Θ g : ℂ)) =
      if y₀ ᵥ* Z₀ g=0 ∧ y₁ ᵥ* Z₁ g=0 then (Θ g : ℂ) else 0 := by
    simp only [←expect_mul,←mul_expect,expect_addChar_dotProduct hχ]
    by_cases h₁ : y₁ ᵥ* Z₁ g=0
    · simp [h₁,expect_addChar_dotProduct hψ]
    · simp [h₁]
  have mean_eq (y₀ : m₀ → k₀) (y₁ : m₁ → k₁) :
      (𝔼 v₀ : m₀ → k₀,𝔼 v₁ : m₁ → k₁,
        (∑ g : G,(ψ (y₀ ᵥ* Z₀ g ⬝ᵥ v₀)*χ (y₁ ᵥ* Z₁ g ⬝ᵥ v₁))*Θ g).re) =
      ∑ g : G with y₀ ᵥ* Z₀ g=0 ∧ y₁ ᵥ* Z₁ g=0,Θ g := by
    simp_rw [←re_expect,expect_sum_comm,mean_char]
    simp [sum_filter,apply_ite Complex.re]
  simp_rw [mean_eq]
  simp only [nonzeroKernelCount,natCast_card_filter,sum_mul,mul_sum,boole_mul,sum_filter]
  conv_lhs =>
    rw [sum_comm]
    arg 2
    ext y₁
    rw [sum_comm]
  rw [sum_comm]
  apply Finset.sum_congr rfl
  intro y₀ _
  by_cases h₀ : y₀=0
  · simp [h₀]
  · simp only [h₀,ne_eq,not_false_eq_true,ite_true,true_and]
    apply Finset.sum_congr rfl
    intro y₁ _
    by_cases h₁ : y₁=0
    · simp [h₁]
    · simp only [h₁,not_false_eq_true,ite_true,true_and]
      apply Finset.sum_congr rfl
      intro g _
      split_ifs <;> simp_all

end Joint

end A32.JointKernel
