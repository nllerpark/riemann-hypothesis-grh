-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.OrbitalGeometry.NonzeroKernelIncidence
noncomputable section
namespace A32.JointKernel
open New Finset Fintype Matrix Complex
open A32.ProductFieldFourier Portfolio.GroupSparsityAndPositivity
open scoped BigOperators InnerProductSpace
variable {G n k₀ k₁ : Type*} [Group G] [Fintype n] [DecidableEq n]
  [CommRing k₀] [CommRing k₁]

/-- Product-ring fixing is exactly simultaneous fixing in both coordinates. -/
theorem product_direct_fixer_iff (π : G →* GL n k₀) (σ : G →* GL n k₁)
    (g : G) (z₀ : n → k₀) (z₁ : n → k₁) :
    ((productRep π σ) g).val *ᵥ (fun j => (z₀ j,z₁ j)) = (fun j => (z₀ j,z₁ j)) ↔
      (π g).val *ᵥ z₀=z₀ ∧ (σ g).val *ᵥ z₁=z₁ := by
  change matrixPair (π g).val (σ g).val *ᵥ _ = _ ↔ _
  constructor
  · intro h
    constructor
    · ext j; simpa only [matrixPair_mulVec] using congrArg Prod.fst (congrFun h j)
    · ext j; simpa only [matrixPair_mulVec] using congrArg Prod.snd (congrFun h j)
  · rintro ⟨h₀,h₁⟩
    ext j <;> simp only [matrixPair_mulVec,h₀,h₁]

/-- Dual fixing has the same orientation at both primes. -/
theorem product_dual_fixer_iff (π : G →* GL n k₀) (σ : G →* GL n k₁)
    (g : G) (x₀ : n → k₀) (x₁ : n → k₁) :
    ((invTransposeAut.comp (productRep π σ)) g).val *ᵥ (fun j => (x₀ j,x₁ j)) =
      (fun j => (x₀ j,x₁ j)) ↔
      ((invTransposeAut.comp π) g).val *ᵥ x₀=x₀ ∧
      ((invTransposeAut.comp σ) g).val *ᵥ x₁=x₁ := by
  exact product_direct_fixer_iff (invTransposeAut.comp π) (invTransposeAut.comp σ) g x₀ x₁

/-- A single correlated positive-type weight is bounded by its two simultaneous
fixer masses, not by products of marginal masses. -/
theorem re_product_fourier_mean_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Fintype G] [Fintype k₀] [Fintype k₁] [DecidableEq k₀] [DecidableEq k₁]
    {ψ : AddChar k₀ ℂ} {χ : AddChar k₁ ℂ} (hψ : ψ.IsPrimitive) (hχ : χ.IsPrimitive)
    (π : G →* GL n k₀) (σ : G →* GL n k₁) {u : G → H} {Θ : G → ℝ}
    (hΘ : ∀ g,0 ≤ Θ g) (hu : ∀ a b,⟪u a,u b⟫_ℂ=(Θ (a⁻¹*b) : ℂ))
    (x₀ z₀ : n → k₀) (x₁ z₁ : n → k₁) {X Z : ℝ}
    (hx : (∑ g : G with ((invTransposeAut.comp π) g).val *ᵥ x₀=x₀ ∧
      ((invTransposeAut.comp σ) g).val *ᵥ x₁=x₁,Θ g) ≤ X)
    (hz : (∑ g : G with (π g).val *ᵥ z₀=z₀ ∧ (σ g).val *ᵥ z₁=z₁,Θ g) ≤ Z) :
    (∑ g : G,(ψ (x₀ ⬝ᵥ ((π g).val *ᵥ z₀))*χ (x₁ ⬝ᵥ ((σ g).val *ᵥ z₁)))*Θ g).re ≤
      Real.sqrt (((card k₀ : ℝ)*card k₁)^card n)*((X+Z)/2) := by
  let a := ∑ g : G with ((invTransposeAut.comp π) g).val *ᵥ x₀=x₀ ∧
    ((invTransposeAut.comp σ) g).val *ᵥ x₁=x₁,Θ g
  let b := ∑ g : G with (π g).val *ᵥ z₀=z₀ ∧ (σ g).val *ᵥ z₁=z₁,Θ g
  have ha : 0 ≤ a := sum_nonneg fun g _ => hΘ g
  have hb : 0 ≤ b := sum_nonneg fun g _ => hΘ g
  have hmean : Real.sqrt (a*b) ≤ (X+Z)/2 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · linarith
    · have hm := mul_le_mul hx hz hb (ha.trans hx)
      nlinarith [sq_nonneg (X-Z)]
  have hnorm := norm_sum_product_char_le hψ hχ π σ hu
    (fun j => (x₀ j,x₁ j)) (fun j => (z₀ j,z₁ j))
  simp only [product_dual_fixer_iff,product_direct_fixer_iff] at hnorm
  exact (Complex.re_le_norm _).trans
    (hnorm.trans (mul_le_mul_of_nonneg_left hmean (Real.sqrt_nonneg _)))

end A32.JointKernel
