import Lib.General.Groups.BesselGroups
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Group.AddChar
import Mathlib.Analysis.Complex.Basic

noncomputable section
namespace New.Floors.A34Flags
open Matrix Finset
open scoped Classical

variable {F I : Type*} [Field F] [Fintype I] [DecidableEq I] {n : ℕ}

/-- Rank-one stationarity on the block-upper radical, in noise-free residue
coordinates: the coefficient sum is that of the normalized hook spine. -/
def stationary (lev : I → ℕ) (node : Fin (n+1) → I) (c : Fin n → F)
    (A : Submodule F (I → F)) : Prop :=
  ∀ v ∈ A, ∀ f : (I → F) →ₗ[F] F, A ≤ f.ker →
    (∀ i j, lev j ≤ lev i → v i * f (Pi.single j 1) = 0) →
    ∑ a : Fin n, c a * v (node a.castSucc) * f (Pi.single (node a.succ) 1) = 0

private def flagSpace (lev : I → ℕ) (b : ℕ) : Submodule F (I → F) where
  carrier := {v | ∀ i, b < lev i → v i = 0}
  add_mem' hx hy i hi := by simp [hx i hi,hy i hi]
  zero_mem' _ _ := rfl
  smul_mem' a v hv i hi := by simp [hv i hi]

omit [Fintype I] in
private theorem basis_mem_flagSpace (lev : I → ℕ) {i : I} {b : ℕ} (hi : lev i ≤ b) :
    Pi.single i (1:F) ∈ flagSpace lev b := by
  intro j hj
  have hne : j ≠ i := fun h ↦ (not_lt_of_ge hi) (h ▸ hj)
  simp [hne]

omit [Fintype I] in
/-- A pivot at a spine node forces a fresh pivot at its successor, with all
higher coordinates zero. The separating linear functional is constructed from
the current subspace and the flag, without any assumption of propagation. -/
theorem successor_pivot {lev : I → ℕ} {node : Fin (n+1) → I} {c : Fin n → F}
    {A : Submodule F (I → F)} (hl : ∀ p, lev (node p) = p.val)
    (hc : ∀ a, c a ≠ 0) (hs : stationary lev node c A) (p : Fin n)
    {v : I → F} (hv : v ∈ A) (hbound : ∀ i, p.val < lev i → v i = 0)
    (hp : v (node p.castSucc) ≠ 0) :
    ∃ w ∈ A, (∀ i, p.val+1 < lev i → w i = 0) ∧ w (node p.succ) ≠ 0 := by
  let U : Submodule F (I → F) := flagSpace lev p.val
  let e : I → F := Pi.single (node p.succ) 1
  have he : e ∈ A ⊔ U := by
    by_contra hnot
    obtain ⟨f,hfe,hker⟩ := Submodule.exists_le_ker_of_notMem hnot
    have hf (j : I) (hj : lev j ≤ p.val) : f (Pi.single j 1) = 0 :=
      hker (Submodule.mem_sup_right (basis_mem_flagSpace lev hj))
    have hadd := hs v hv f (le_sup_left.trans hker) (by
      intro i j hij
      by_cases hi : p.val < lev i
      · simp [hbound i hi]
      · simp [hf j (hij.trans (le_of_not_gt hi))])
    rw [Finset.sum_eq_single p] at hadd
    · exact hfe ((mul_eq_zero.mp hadd).resolve_left (mul_ne_zero (hc p) hp))
    · intro j _ hj
      rcases lt_or_gt_of_ne hj with hj | hj
      · have hlev : lev (node j.succ) ≤ p.val := by rw [hl]; exact hj
        simp [hf _ hlev]
      · have hlev : p.val < lev (node j.castSucc) := by rw [hl]; exact hj
        simp [hbound _ hlev]
    · simp
  obtain ⟨w,hw,q,hq,heq⟩ := Submodule.mem_sup.mp he
  have hq0 (i : I) (hi : p.val < lev i) : q i = 0 := hq i hi
  have hval (i : I) (hi : p.val < lev i) : w i = e i := by
    have h := congrFun heq i
    simpa [hq0 i hi] using h
  refine ⟨w,hw,fun i hi ↦ ?_,?_⟩
  · rw [hval i (by omega)]
    have hne : i ≠ node p.succ := by
      rintro rfl
      simp [hl] at hi
    simp [e,hne]
  · rw [hval _ (by simp [hl])]
    simp [e]

omit [Fintype I] in
/-- A zero terminal row prevents any spine pivot, by descending the entire
chain. This covers the middle node with its distinguished coordinate. -/
theorem no_spine_pivot {lev : I → ℕ} {node : Fin (n+1) → I} {c : Fin n → F}
    {A : Submodule F (I → F)} (hl : ∀ p, lev (node p) = p.val)
    (hc : ∀ a, c a ≠ 0) (hs : stationary lev node c A)
    (htop : ∀ v ∈ A, v (node (Fin.last n)) = 0) (p : Fin (n+1))
    {v : I → F} (hv : v ∈ A) (hbound : ∀ i, p.val < lev i → v i = 0) :
    v (node p) = 0 := by
  induction p using Fin.reverseInduction generalizing v with
  | last => exact htop v hv
  | cast p ih =>
    by_contra hne
    obtain ⟨w,hw,hwbound,hp⟩ := successor_pivot hl hc hs p hv hbound hne
    exact hp (ih hw hwbound)

/-- If every non-middle index is its level's spine node, the leading column
space projects injectively to the whole middle block. -/
theorem middle_detects {lev : I → ℕ} {node : Fin (n+1) → I} {c : Fin n → F}
    {A : Submodule F (I → F)} (hl : ∀ p, lev (node p) = p.val)
    (hc : ∀ a, c a ≠ 0) (hs : stationary lev node c A)
    (htop : ∀ v ∈ A, v (node (Fin.last n)) = 0)
    (middle : I → Prop) (hwing : ∀ i, ¬middle i → ∃ p, node p = i)
    {v : I → F} (hv : v ∈ A) (hm : ∀ i, middle i → v i = 0) : v = 0 := by
  classical
  by_contra hne
  have hnon : (Finset.univ.filter (fun i ↦ v i ≠ 0)).Nonempty := by
    by_contra he
    apply hne
    funext i
    by_contra hvi
    exact he ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hvi⟩⟩
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image _ lev hnon
  have hvi := (Finset.mem_filter.mp hi).2
  obtain ⟨p,rfl⟩ := hwing i (fun h ↦ hvi (hm i h))
  apply hvi
  apply no_spine_pivot hl hc hs htop p hv
  intro j hj
  by_contra hne'
  have hle := hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hne'⟩)
  rw [hl] at hle
  omega

/-- Consecutive vertices of the normalized hook in the original Bessel basis,
with the right wing traversed in reverse index order. -/
def hookNode (𝔰 : Shape) (p : Fin (2*𝔰.ϱ+1)) : 𝔰.BesselIndex :=
  if hp : p.val < 𝔰.ϱ then Sum.inl ⟨p.val,hp⟩
  else if hz : p.val = 𝔰.ϱ then 𝔰.z
  else eStar ⟨2*𝔰.ϱ-p.val,by omega⟩

theorem hookNode_level (𝔰 : Shape) (p : Fin (2*𝔰.ϱ+1)) :
    BesselIndex.level (hookNode 𝔰 p) = p.val := by
  unfold hookNode
  split_ifs <;> simp [BesselIndex.level,Shape.z] <;> omega

private def isMiddle {𝔰 : Shape} : 𝔰.BesselIndex → Prop :=
  fun i ↦ ∃ j : 𝔰.MiddleIndex, i = Sum.inr (Sum.inl j)

private theorem wing_is_node (𝔰 : Shape) (i : 𝔰.BesselIndex) (hi : ¬isMiddle i) :
    ∃ p, hookNode 𝔰 p = i := by
  rcases i with j | (j | j)
  · refine ⟨⟨j.val,by omega⟩,?_⟩
    simp [hookNode,j.isLt]
  · exact (hi ⟨j,rfl⟩).elim
  · let p : Fin (2*𝔰.ϱ+1) := ⟨2*𝔰.ϱ-j.val,by omega⟩
    refine ⟨p,?_⟩
    have h1 : ¬p.val < 𝔰.ϱ := by dsimp [p]; omega
    have h2 : ¬p.val = 𝔰.ϱ := by dsimp [p]; omega
    simp only [hookNode,dite_eq_right h1,dite_eq_right h2]
    congr 2
    dsimp [p]
    omega

private theorem level_bound {𝔰 : Shape} (i : 𝔰.BesselIndex) :
    BesselIndex.level i ≤ 2*𝔰.ϱ := by
  rcases i with j | (j | j) <;> simp [BesselIndex.level] <;> omega

/-- A strictly block-upper matrix cannot survive both Cartan stationarity
tests. The tests use its actual column space and transposed row space, with
the genuine middle block and the two oppositely oriented hook spines. -/
theorem two_sided_hook_forces_zero {𝔰 : Shape} (L : Matrix 𝔰.BesselIndex 𝔰.BesselIndex F)
    (c d : Fin (2*𝔰.ϱ) → F) (hc : ∀ j, c j ≠ 0) (hd : ∀ j, d j ≠ 0)
    (hupper : ∀ i j, BesselIndex.level j ≤ BesselIndex.level i → L i j = 0)
    (hcol : stationary BesselIndex.level (hookNode 𝔰) c (LinearMap.range L.mulVecLin))
    (hrow : stationary (fun i ↦ 2*𝔰.ϱ - BesselIndex.level i) (fun p ↦ hookNode 𝔰 p.rev) d
      (LinearMap.range Lᵀ.mulVecLin)) : L = 0 := by
  classical
  let N := 2*𝔰.ϱ
  have hclast : ∀ v ∈ LinearMap.range L.mulVecLin, v (hookNode 𝔰 (Fin.last N)) = 0 := by
    rintro _ ⟨x,rfl⟩
    change (L *ᵥ x) _ = 0
    apply Finset.sum_eq_zero
    intro j _
    change L (hookNode 𝔰 (Fin.last N)) j * x j = 0
    rw [hupper (hookNode 𝔰 (Fin.last N)) j (by rw [hookNode_level]; exact level_bound j),zero_mul]
  have hrlast : ∀ v ∈ LinearMap.range Lᵀ.mulVecLin,
      v (hookNode 𝔰 (Fin.last N).rev) = 0 := by
    rintro _ ⟨x,rfl⟩
    change (Lᵀ *ᵥ x) _ = 0
    apply Finset.sum_eq_zero
    intro j _
    change L j _ * x j = 0
    rw [hupper j _ (by simp [hookNode_level]),zero_mul]
  have hlrev (p : Fin (N+1)) : 2*𝔰.ϱ - BesselIndex.level (hookNode 𝔰 p.rev) = p.val := by
    rw [hookNode_level,Fin.val_rev]
    dsimp [N] at *
    omega
  have hrevWing (i : 𝔰.BesselIndex) (hi : ¬isMiddle i) : ∃ p : Fin (N+1), hookNode 𝔰 p.rev = i := by
    obtain ⟨p,hp⟩ := wing_is_node 𝔰 i hi
    exact ⟨p.rev,by simpa using hp⟩
  have hmiddlerow (i : 𝔰.BesselIndex) (hi : isMiddle i) : L.row i = 0 := by
    apply middle_detects (lev := fun i : 𝔰.BesselIndex ↦ 2*𝔰.ϱ - BesselIndex.level i)
      (node := fun p : Fin (N+1) ↦ hookNode 𝔰 p.rev) hlrev hd hrow hrlast isMiddle hrevWing
    · exact ⟨Pi.single i 1, Matrix.mulVec_single_one Lᵀ i⟩
    · rintro j ⟨j,rfl⟩
      obtain ⟨i,rfl⟩ := hi
      exact hupper _ _ le_rfl
  ext i j
  have hzero : L.col j = 0 := by
    apply middle_detects (hookNode_level 𝔰) hc hcol hclast isMiddle (wing_is_node 𝔰)
    · exact ⟨Pi.single j 1, Matrix.mulVec_single_one L j⟩
    · intro a ha
      exact congrFun (hmiddlerow a ha) j
  exact congrFun hzero i

/-- The zero-free phase on a normalized hook matrix (its use here is restricted
to upper-unitriangular transvections). -/
def spineCharacter (ψ : AddChar F ℂ) (node : Fin (n+1) → I) (c : Fin n → F)
    (M : Matrix I I F) : ℂ :=
  ψ (∑ a : Fin n, c a * M (node a.castSucc) (node a.succ))

/-- The finite consequence of bi-invariance on a Cartan cell: every indicated
rank-one transvection has trivial value in the original hook character. -/
def passesTransvections (lev : I → ℕ) (A : Submodule F (I → F)) (χ : Matrix I I F → ℂ) : Prop :=
  ∀ v ∈ A, ∀ f : (I → F) →ₗ[F] F, A ≤ f.ker →
    (∀ i j, lev j ≤ lev i → v i * f (Pi.single j 1) = 0) →
    χ (1 + vecMulVec v (fun j ↦ f (Pi.single j 1))) = 1

omit [Fintype I] in
theorem stationary_of_character {lev : I → ℕ} {node : Fin (n+1) → I} {c : Fin n → F}
    {A : Submodule F (I → F)} {ψ : AddChar F ℂ} (hψ : ∃ a, ψ a ≠ 1)
    (hl : ∀ p, lev (node p) = p.val)
    (ht : passesTransvections lev A (spineCharacter ψ node c)) : stationary lev node c A := by
  intro v hv f hf hu
  let S : F := ∑ a : Fin n, c a * v (node a.castSucc) * f (Pi.single (node a.succ) 1)
  change S = 0
  by_contra hS
  obtain ⟨z,hz⟩ := hψ
  let b := z/S
  have he (a : Fin n) : node a.castSucc ≠ node a.succ := by
    intro h
    have h' := congrArg lev h
    simp [hl] at h'
  have h := ht (b • v) (A.smul_mem b hv) f hf (by
    intro i j hij
    change b * v i * f (Pi.single j 1) = 0
    rw [mul_assoc,hu i j hij,mul_zero])
  have hs : ∑ a : Fin n, c a * (1 + vecMulVec (b • v)
      (fun j ↦ f (Pi.single j 1)) : Matrix I I F) (node a.castSucc) (node a.succ) = b*S := by
    rw [show b*S = ∑ a : Fin n, b*(c a*v (node a.castSucc)*f (Pi.single (node a.succ) 1))
      from Finset.mul_sum ..]
    apply Finset.sum_congr rfl
    intro a _
    simp [Matrix.add_apply,Matrix.one_apply_ne (he a),vecMulVec_apply]
    ring
  change ψ _ = 1 at h
  rw [hs,show b*S=z from div_mul_cancel₀ z hS] at h
  exact hz h

omit [Fintype I] [DecidableEq I] in
theorem reversed_spine_character (ψ : AddChar F ℂ) (node : Fin (n+1) → I) (c : Fin n → F)
    (M : Matrix I I F) :
    spineCharacter ψ (fun p ↦ node p.rev) (fun a ↦ c a.rev) M =
      spineCharacter ψ node c Mᵀ := by
  unfold spineCharacter
  congr 1
  apply Fintype.sum_equiv Fin.revPerm
  intro a
  simp [Fin.rev_castSucc,Fin.rev_succ,Fin.revPerm_apply,transpose_apply]

/-- Direct finite-character version. Both tests use the same original
character: on the right it is evaluated on transposed dual transvections. -/
theorem two_sided_hook_character_forces_zero {𝔰 : Shape} (L : Matrix 𝔰.BesselIndex 𝔰.BesselIndex F)
    (c : Fin (2*𝔰.ϱ) → F) (hc : ∀ j, c j ≠ 0) {ψ : AddChar F ℂ} (hψ : ∃ a, ψ a ≠ 1)
    (hupper : ∀ i j, BesselIndex.level j ≤ BesselIndex.level i → L i j = 0)
    (hcol : passesTransvections BesselIndex.level (LinearMap.range L.mulVecLin)
      (spineCharacter ψ (hookNode 𝔰) c))
    (hrow : passesTransvections (fun i ↦ 2*𝔰.ϱ - BesselIndex.level i) (LinearMap.range Lᵀ.mulVecLin)
      (fun M ↦ spineCharacter ψ (hookNode 𝔰) c Mᵀ)) : L = 0 := by
  apply two_sided_hook_forces_zero L c (fun j ↦ c j.rev) hc (fun j ↦ hc j.rev) hupper
  · exact stationary_of_character hψ (hookNode_level 𝔰) hcol
  · apply stationary_of_character hψ
    · intro p
      rw [hookNode_level,Fin.val_rev]
      omega
    · intro v hv f hf hu
      rw [reversed_spine_character]
      exact hrow v hv f hf hu

end New.Floors.A34Flags
