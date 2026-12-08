-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.IntegralGeometry.JointKernelCount
import OrbitalMasses.IntegralGeometry.FourCornerAverage
noncomputable section
namespace A32.JointKernel
open New Finset Fintype Matrix Complex AddChar
open A32.ProductFieldFourier Portfolio.GroupSparsityAndPositivity
open scoped Classical BigOperators InnerProductSpace

variable {G n k m : Type*} [Group G] [Fintype G] [Fintype n] [DecidableEq n]
  [Field k] [Fintype k] [DecidableEq k] [Fintype m] [DecidableEq m]

def directMass (π : G →* GL n k) (A : Matrix n m k) (Θ : G → ℝ) (v : m → k) : ℝ :=
  ∑ g : G with (π g).val *ᵥ (A *ᵥ v)=A *ᵥ v,Θ g

def dualMass (π : G →* GL n k) (B : Matrix n m k) (Θ : G → ℝ) (y : m → k) : ℝ :=
  ∑ g : G with ((invTransposeAut.comp π) g).val *ᵥ (B *ᵥ y)=B *ᵥ y,Θ g

def singleCost (π : G →* GL n k) (A B : Matrix n m k) (Θ : G → ℝ) : ℝ :=
  Real.sqrt ((card k : ℝ)^card n)/2 *
    ((∑ v : m → k with v ≠ 0,directMass π A Θ v)+(∑ y : m → k with y ≠ 0,dualMass π B Θ y))

variable {k₀ k₁ m₀ m₁ : Type*}
  [Field k₀] [Field k₁] [Fintype k₀] [Fintype k₁] [DecidableEq k₀] [DecidableEq k₁]
  [Fintype m₀] [Fintype m₁] [DecidableEq m₀] [DecidableEq m₁]

def jointDirectMass (π : G →* GL n k₀) (σ : G →* GL n k₁)
    (A₀ : Matrix n m₀ k₀) (A₁ : Matrix n m₁ k₁) (Θ : G → ℝ)
    (v₀ : m₀ → k₀) (v₁ : m₁ → k₁) : ℝ :=
  ∑ g : G with (π g).val *ᵥ (A₀ *ᵥ v₀)=A₀ *ᵥ v₀ ∧
    (σ g).val *ᵥ (A₁ *ᵥ v₁)=A₁ *ᵥ v₁,Θ g

def jointDualMass (π : G →* GL n k₀) (σ : G →* GL n k₁)
    (B₀ : Matrix n m₀ k₀) (B₁ : Matrix n m₁ k₁) (Θ : G → ℝ)
    (y₀ : m₀ → k₀) (y₁ : m₁ → k₁) : ℝ :=
  ∑ g : G with ((invTransposeAut.comp π) g).val *ᵥ (B₀ *ᵥ y₀)=B₀ *ᵥ y₀ ∧
    ((invTransposeAut.comp σ) g).val *ᵥ (B₁ *ᵥ y₁)=B₁ *ᵥ y₁,Θ g

def jointCost (π : G →* GL n k₀) (σ : G →* GL n k₁)
    (A₀ B₀ : Matrix n m₀ k₀) (A₁ B₁ : Matrix n m₁ k₁) (Θ : G → ℝ) : ℝ :=
  Real.sqrt (((card k₀ : ℝ)*card k₁)^card n)/2 *
    ((∑ v₀ : m₀ → k₀ with v₀ ≠ 0,∑ v₁ : m₁ → k₁ with v₁ ≠ 0,jointDirectMass π σ A₀ A₁ Θ v₀ v₁)+
     (∑ y₀ : m₀ → k₀ with y₀ ≠ 0,∑ y₁ : m₁ → k₁ with y₁ ≠ 0,jointDualMass π σ B₀ B₁ Θ y₀ y₁))

/-- Full two-field determinant inequality under one correlated positive-type weight.
The fields may have different characteristics and even different minor orders. -/
theorem joint_determinant_incidence {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : G →* GL n k₀) (σ : G →* GL n k₁)
    (A₀ B₀ : Matrix n m₀ k₀) (A₁ B₁ : Matrix n m₁ k₁)
    {u : G → H} {Θ : G → ℝ} (hΘ : ∀ g,0 ≤ Θ g)
    (hu : ∀ a b,⟪u a,u b⟫_ℂ=(Θ (a⁻¹*b) : ℂ)) :
    ((card k₀ : ℝ)-1)*((card k₁ : ℝ)-1)*
      (∑ g : G with (B₀ᵀ*(π g).val*A₀).det=0 ∧ (B₁ᵀ*(σ g).val*A₁).det=0,Θ g) ≤
    (((card k₀ : ℝ)^card m₀-1)/(card k₀ : ℝ)^card m₀)*
    (((card k₁ : ℝ)^card m₁-1)/(card k₁ : ℝ)^card m₁)*
      ((∑ g : G,Θ g)+singleCost π A₀ B₀ Θ+singleCost σ A₁ B₁ Θ+jointCost π σ A₀ B₀ A₁ B₁ Θ) := by
  let ψ : AddChar k₀ ℂ := FiniteField.primitiveChar_to_Complex k₀
  let χ : AddChar k₁ ℂ := FiniteField.primitiveChar_to_Complex k₁
  have hψ : ψ.IsPrimitive := FiniteField.primitiveChar_to_Complex_isPrimitive k₀
  have hχ : χ.IsPrimitive := FiniteField.primitiveChar_to_Complex_isPrimitive k₁
  let Z₀ (g : G) := B₀ᵀ*(π g).val*A₀
  let Z₁ (g : G) := B₁ᵀ*(σ g).val*A₁
  let f (y₀ : m₀ → k₀) (y₁ : m₁ → k₁) (v₀ : m₀ → k₀) (v₁ : m₁ → k₁) : ℝ :=
    (∑ g : G,(ψ (y₀ ᵥ* Z₀ g ⬝ᵥ v₀)*χ (y₁ ᵥ* Z₁ g ⬝ᵥ v₁))*Θ g).re
  have dot₀ (y v : m₀ → k₀) (g : G) :
      y ᵥ* Z₀ g ⬝ᵥ v=(B₀ *ᵥ y) ⬝ᵥ (π g • A₀ *ᵥ v) := by
    simp [Z₀,Units.smul_def,dotProduct_mulVec,←vecMul_vecMul,vecMul_transpose]
  have dot₁ (y v : m₁ → k₁) (g : G) :
      y ᵥ* Z₁ g ⬝ᵥ v=(B₁ *ᵥ y) ⬝ᵥ (σ g • A₁ *ᵥ v) := by
    simp [Z₁,Units.smul_def,dotProduct_mulVec,←vecMul_vecMul,vecMul_transpose]
  have local₀ (y v : m₀ → k₀) :
      (∑ g : G,ψ (y ᵥ* Z₀ g ⬝ᵥ v)*Θ g).re ≤
      Real.sqrt ((card k₀ : ℝ)^card n)/2*(dualMass π B₀ Θ y+directMass π A₀ Θ v) := by
    simp only [dot₀]
    have h := re_sum_addChar_mean_fix_le hψ π hΘ hu
      (x:=B₀ *ᵥ y) (z:=A₀ *ᵥ v) (X:=dualMass π B₀ Θ y) (Z:=directMass π A₀ Θ v)
      (by simp [dualMass,invTransposeAut,invTransposeGL,transposeGL,Units.smul_def,eq_comm])
      (by simp [directMass,Units.smul_def,eq_comm])
    convert h using 1
    ring
  have local₁ (y v : m₁ → k₁) :
      (∑ g : G,χ (y ᵥ* Z₁ g ⬝ᵥ v)*Θ g).re ≤
      Real.sqrt ((card k₁ : ℝ)^card n)/2*(dualMass σ B₁ Θ y+directMass σ A₁ Θ v) := by
    simp only [dot₁]
    have h := re_sum_addChar_mean_fix_le hχ σ hΘ hu
      (x:=B₁ *ᵥ y) (z:=A₁ *ᵥ v) (X:=dualMass σ B₁ Θ y) (Z:=directMass σ A₁ Θ v)
      (by simp [dualMass,invTransposeAut,invTransposeGL,transposeGL,Units.smul_def,eq_comm])
      (by simp [directMass,Units.smul_def,eq_comm])
    convert h using 1
    ring
  have joint (y₀ : m₀ → k₀) (y₁ : m₁ → k₁) (v₀ : m₀ → k₀) (v₁ : m₁ → k₁) :
      f y₀ y₁ v₀ v₁ ≤ Real.sqrt (((card k₀ : ℝ)*card k₁)^card n)/2*
        (jointDualMass π σ B₀ B₁ Θ y₀ y₁+jointDirectMass π σ A₀ A₁ Θ v₀ v₁) := by
    have h := re_product_fourier_mean_le hψ hχ π σ hΘ hu
      (B₀ *ᵥ y₀) (A₀ *ᵥ v₀) (B₁ *ᵥ y₁) (A₁ *ᵥ v₁) (X:=jointDualMass π σ B₀ B₁ Θ y₀ y₁)
      (Z:=jointDirectMass π σ A₀ A₁ Θ v₀ v₁) le_rfl le_rfl
    dsimp [f]
    simp only [dot₀,dot₁,Units.smul_def]
    convert h using 1
    ring
  have hc := four_corner_average_le f (∑ g : G,Θ g)
    (Real.sqrt ((card k₀ : ℝ)^card n)) (Real.sqrt ((card k₁ : ℝ)^card n))
    (Real.sqrt (((card k₀ : ℝ)*card k₁)^card n))
    (dualMass π B₀ Θ) (directMass π A₀ Θ) (dualMass σ B₁ Θ) (directMass σ A₁ Θ)
    (jointDualMass π σ B₀ B₁ Θ) (jointDirectMass π σ A₀ A₁ Θ)
    (fun _ _ _ _ => by simp [f])
    (fun y₀ _ v₀ _ _ _ => by simpa [f] using local₀ y₀ v₀)
    (fun _ y₁ v₁ _ _ _ => by simpa [f] using local₁ y₁ v₁)
    (fun y₀ y₁ v₀ v₁ _ _ _ _ => joint y₀ y₁ v₀ v₁)
  have hl := joint_singular_le_kernel_product Z₀ Z₁ Θ hΘ
  rw [joint_kernel_fourier_eq Z₀ Z₁ Θ hψ hχ] at hl
  apply (hl.trans hc).trans_eq
  simp only [card_nonzero_vectors,Fintype.card_fun,Nat.cast_pow,singleCost,jointCost]
  ring

end A32.JointKernel
