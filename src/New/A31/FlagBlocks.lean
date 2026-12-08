import New.A31.FlagTensor
noncomputable section
namespace New.FlagBlocks
open Matrix Finset Fintype Real Complex
open scoped Classical
variable {G I n m k H : Type*} [Group G] [Fintype G] [Fintype I] [DecidableEq I]
  [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Field k] [Fintype k] [DecidableEq k]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Diagonal action on the ambient vector spaces of the selected local tests. -/
def action (ρ : I → G →* GL n k) : G →* GL (n × I) k where
  toFun g := {
    val := blockDiagonal (fun i ↦ (ρ i g).val)
    inv := blockDiagonal (fun i ↦ (ρ i g).inv)
    val_inv := by simp [← blockDiagonal_mul, show blockDiagonal (fun _ : I ↦ (1 : Matrix n n k)) = 1 from blockDiagonal_one]
    inv_val := by simp [← blockDiagonal_mul, show blockDiagonal (fun _ : I ↦ (1 : Matrix n n k)) = 1 from blockDiagonal_one] }
  map_one' := by apply Units.ext; change blockDiagonal (fun i ↦ (ρ i 1).val) = (1 : Matrix (n × I) (n × I) k); simp; exact blockDiagonal_one
  map_mul' a b := by apply Units.ext; change blockDiagonal (fun i ↦ (ρ i (a*b)).val) = blockDiagonal (fun i ↦ (ρ i a).val) * blockDiagonal (fun i ↦ (ρ i b).val); simp

lemma block_action (ρ : I → G →* GL n k) (z : I → n → k) (g : G) (i : I) (j : n) :
    ((action ρ g) • (fun t : n × I ↦ z t.2 t.1)) (j,i) = (ρ i g • z i) j := by
  change (blockDiagonal (fun i ↦ (ρ i g).val) *ᵥ (fun t : n × I ↦ z t.2 t.1)) (j,i) = ((ρ i g).val *ᵥ z i) j
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply, ite_mul]

lemma block_dual (ρ : I → G →* GL n k) (z : I → n → k) (g : G) (i : I) (j : n) :
    (invTransposeGL (action ρ g) • (fun t : n × I ↦ z t.2 t.1)) (j,i) =
      (invTransposeGL (ρ i g) • z i) j := by
  change ((blockDiagonal (fun i ↦ (ρ i g).inv))ᵀ *ᵥ (fun t : n × I ↦ z t.2 t.1)) (j,i) = ((ρ i g).invᵀ *ᵥ z i) j
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply, ite_mul]

/-- A simultaneous Fourier test only pays for the number of active places. -/
theorem fourier_sum (ρ : I → G →* GL n k) (x z : I → n → k)
    {ψ : AddChar k ℂ} (hψ : ψ.IsPrimitive) {u : G → H} {β : G → ℝ}
    (hGram : ∀ a b, inner ℂ (u a) (u b) = (β (a⁻¹*b):ℂ)) {Y : ℝ}
    (hfixX : ∑ s : G with ∀ i, x i = invTransposeGL (ρ i s) • x i, β s ≤ Y)
    (hfixZ : ∑ s : G with ∀ i, z i = ρ i s • z i, β s ≤ Y) :
    (∑ s : G, ψ (∑ i, x i ⬝ᵥ (ρ i s • z i)) * β s).re ≤
      (√((Fintype.card k:ℝ)^Fintype.card n))^Fintype.card I * Y := by
  let X : n × I → k := fun t ↦ x t.2 t.1
  let Z : n × I → k := fun t ↦ z t.2 t.1
  have hx (s : G) : X = invTransposeGL (action ρ s) • X ↔ ∀ i, x i = invTransposeGL (ρ i s) • x i := by
    constructor
    · intro h i; ext j; exact (congrFun h (j,i)).trans (block_dual ρ x s i j)
    · intro h; ext ⟨j,i⟩; exact (congrFun (h i) j).trans (block_dual ρ x s i j).symm
  have hz (s : G) : Z = (action ρ s) • Z ↔ ∀ i, z i = ρ i s • z i := by
    constructor
    · intro h i; ext j; exact (congrFun h (j,i)).trans (block_action ρ z s i j)
    · intro h; ext ⟨j,i⟩; exact (congrFun (h i) j).trans (block_action ρ z s i j).symm
  have hdot (s : G) : X ⬝ᵥ (action ρ s • Z) = ∑ i, x i ⬝ᵥ (ρ i s • z i) := by
    unfold dotProduct
    rw [Fintype.sum_prod_type, sum_comm]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by
      change x i j * _ = _; rw [show (action ρ s • Z) (j,i) = _ from block_action ρ z s i j]
  have h := re_sum_addChar_dotProduct_mul_le hψ (action ρ) hGram (x:=X) (z:=Z)
    (by simpa only [hx] using hfixX) (by simpa only [hz] using hfixZ)
  have hs (j : ℕ) : √(((card k:ℝ)^card n)^j) = (√((card k:ℝ)^card n))^j := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ,Real.sqrt_mul (by positivity),ih,pow_succ]
  simpa only [hdot, Fintype.card_prod, pow_mul,hs] using h
end New.FlagBlocks
