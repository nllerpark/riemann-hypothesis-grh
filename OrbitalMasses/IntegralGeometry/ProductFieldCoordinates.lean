-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.FourierAnalysis.ProductFieldFourier
import New.A30.AveragedIncidence
noncomputable section
namespace A32.ProductFieldFourier
open Finset Fintype Matrix Complex
open scoped BigOperators InnerProductSpace
variable {n R S : Type*} [Fintype n] [DecidableEq n] [CommRing R] [CommRing S]

def matrixPair (A : Matrix n n R) (B : Matrix n n S) : Matrix n n (R×S) :=
  fun i j => (A i j,B i j)

omit [DecidableEq n] in
@[simp] theorem matrixPair_mul (A B : Matrix n n R) (C D : Matrix n n S) :
    matrixPair (A*B) (C*D) = matrixPair A C * matrixPair B D := by
  ext i j <;> simp [matrixPair,Matrix.mul_apply,← prod_mk_sum]

omit [Fintype n] in
@[simp] theorem matrixPair_one : matrixPair (1 : Matrix n n R) (1 : Matrix n n S) = 1 := by
  ext i j <;> by_cases h : i=j <;> simp [matrixPair,Matrix.one_apply,h]

def productGL (g : GL n R) (h : GL n S) : GL n (R×S) where
  val := matrixPair g.val h.val
  inv := matrixPair g.inv h.inv
  val_inv := by rw [← matrixPair_mul,g.val_inv,h.val_inv,matrixPair_one]
  inv_val := by rw [← matrixPair_mul,g.inv_val,h.inv_val,matrixPair_one]

def productRep {G : Type*} [Group G] (π : G →* GL n R) (σ : G →* GL n S) :
    G →* GL n (R×S) where
  toFun g := productGL (π g) (σ g)
  map_one' := by apply Units.ext; simp [productGL]
  map_mul' g h := by apply Units.ext; simpa only [productGL,map_mul,Units.val_mul] using matrixPair_mul (π g).val (π h).val (σ g).val (σ h).val

omit [DecidableEq n] in
@[simp] theorem matrixPair_mulVec (A : Matrix n n R) (B : Matrix n n S) (z : n → R×S) (i : n) :
    ((matrixPair A B)*ᵥ z) i = ((A*ᵥ fun j => (z j).1) i,(B*ᵥ fun j => (z j).2) i) := by
  apply Prod.ext <;> simp [matrixPair,Matrix.mulVec,dotProduct,← prod_mk_sum]

omit [DecidableEq n] in
@[simp] theorem product_dot (x z : n → R×S) :
    x ⬝ᵥ z = ((fun i => (x i).1) ⬝ᵥ (fun i => (z i).1),
      (fun i => (x i).2) ⬝ᵥ (fun i => (z i).2)) := by
  apply Prod.ext <;> simp [dotProduct,← prod_mk_sum]

/-- Both local characters are evaluated against the same positive-type weight.
The right side contains simultaneous stabilizer masses, never their product. -/
theorem norm_sum_product_char_le {G H : Type*} [Group G] [Fintype G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype R] [Fintype S]
    [DecidableEq R] [DecidableEq S]
    {ψ : AddChar R ℂ} {χ : AddChar S ℂ} (hψ : ψ.IsPrimitive) (hχ : χ.IsPrimitive)
    (π : G →* GL n R) (σ : G →* GL n S)
    {u : G → H} {Θ : G → ℝ} (hu : ∀ a b, ⟪u a,u b⟫_ℂ=(Θ (a⁻¹*b):ℂ))
    (x z : n → R×S) :
    ‖∑ s : G, (ψ ((fun j => (x j).1) ⬝ᵥ ((π s).val *ᵥ fun j => (z j).1)) *
        χ ((fun j => (x j).2) ⬝ᵥ ((σ s).val *ᵥ fun j => (z j).2))) * Θ s‖ ≤
      Real.sqrt (((card R:ℝ)*card S)^card n) * Real.sqrt
        ((∑ s : G with ((Portfolio.GroupSparsityAndPositivity.invTransposeAut.comp (productRep π σ)) s).val *ᵥ x=x, Θ s)*
         (∑ s : G with ((productRep π σ) s).val *ᵥ z=z, Θ s)) := by
  have h := norm_sum_addChar_orbit_le (productChar_primitive hψ hχ) (productRep π σ) hu x z
  have h' := h.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _))
  simpa [productChar,productRep,productGL,Fintype.card_prod] using h'

end A32.ProductFieldFourier
