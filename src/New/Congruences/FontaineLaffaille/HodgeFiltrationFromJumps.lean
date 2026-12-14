/-
Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
-/
import New.Congruences.FontaineLaffaille.ChartFreeDual
import New.Congruences.FontaineLaffaille.IntegralFLRealization
import Lib.PadicHodge.Crystalline.HodgeTateJumps

/-!
# The dual of a crystalline lattice: crystallinity and the Hodge filtration from the jumps

Let `T` be a finite free `ℤ_p`-module with a representation `ρ` of `Γ`.

* `isCrystalline_dualRep_unramified`: over an unramified base, the contragredient of a crystalline
  `ρ` is crystalline. The proof is that of `O5ChartFree.tateDual_crystalline_unramified`, with the
  trivial representation in place of the cyclotomic character.
* `Dcris.hodgeFil_dualRep_le_succ_of_jump_eq_zero`: if `-r` is not a Hodge–Tate jump of `ρ`, then
  `Fil^r D_cris(ρ^∨) = Fil^{r+1} D_cris(ρ^∨)`.
* `Dcris.hodgeFil_dualRep_of_jump_bounds`: if the Hodge–Tate jumps of `ρ` lie in `[-(p - 2), 0]`,
  then `Fil^0 D_cris(ρ^∨)` is everything and `Fil^{p-1} D_cris(ρ^∨)` is zero.

An element `d` of `D_cris(ρ^∨)` is a `Γ`-equivariant `ℤ_p`-linear map `T → B_max`
(`dualContract`). It lies in `Fil^r` exactly when the values lie in `t^r B_dR^+`. Dividing the
values by `t^r` and applying `θ` gives a map `T → ℂ_p` that transforms by `χ^r`, that is, a
Hodge–Tate form of weight `-r` in the sense of `New.Period.hodgeTateMaps`; it vanishes exactly
when `d` lies in `Fil^{r+1}`. The filtration is exhaustive and separated because `B_dR^+` is a
discrete valuation ring with uniformizer `t` and fraction field `B_dR`.
-/

noncomputable section

namespace New.Congruences.FontaineLaffaille

open New New.Period New.Lift TensorProduct Module LinearMap

variable {p : ℕ} [hp : ThePrime p]

/-! ## Crystallinity of the contragredient -/

/-- **The contragredient of a crystalline lattice is crystalline** over an unramified base. -/
theorem isCrystalline_dualRep_unramified {G : Type} [Group G] [OverGp G p]
    (hK : O5ChartFree.IsUnramifiedBaseCF (p := p) G)
    {T : Type} [AddCommGroup T] [Module ℤ_[p] T] [Module.Finite ℤ_[p] T] [Module.Free ℤ_[p] T]
    (ρ : Representation ℤ_[p] G T) (hρ : IsCrystalline ρ) : IsCrystalline (dualRep ρ) := by
  classical
  let b := Free.chooseBasis ℤ_[p] T
  let J := Free.ChooseBasisIndex ℤ_[p] T
  obtain ⟨s, v, w, hw⟩ := Dcris.exists_basis_of_isCrystalline ρ hρ hK
  let : Finite s := Module.Finite.finite_basis v
  let _ := Fintype.ofFinite s
  let ev : Module.Dual ℤ_[p] T →ₗ[ℤ_[p]] T →ₗ[ℤ_[p]] ℤ_[p] := LinearMap.id
  let Y := Bmax (p := p) ⊗[ℤ_[p]] ℤ_[p]
  let e : Bmax ⊗[ℤ_[p]] Module.Dual ℤ_[p] T →ₗ[Bmax] (s → Y) :=
    LinearMap.pi fun i => (baseChangePairing ev).flip (v i)
  let read (j : J) : (s → Y) →ₗ[Bmax] Y :=
    ∑ i, v.repr ((1 : Bmax) ⊗ₜ[ℤ_[p]] b j) i • LinearMap.proj i
  let ins (j : J) : ℤ_[p] →ₗ[ℤ_[p]] Module.Dual ℤ_[p] T :=
    LinearMap.toSpanSingleton ℤ_[p] _ (b.coord j)
  let r := ∑ j, ((ins j).baseChange Bmax).comp (read j)
  have hτ : IsCrystalline (1 : Representation ℤ_[p] G ℤ_[p]) :=
    isAdmissible_of_cyclotomicGp_zpow 0 (by simp)
  apply O5ChartFree.crystalline_of_period_embedding hK hτ e r
  · have hread (j : J) (x : Bmax ⊗[ℤ_[p]] Module.Dual ℤ_[p] T) :
        read j (e x) = baseChangePairing ev x ((1 : Bmax) ⊗ₜ[ℤ_[p]] b j) := by
      calc read j (e x) = ∑ i, v.repr ((1 : Bmax) ⊗ₜ[ℤ_[p]] b j) i •
              baseChangePairing ev x (v i) := by simp [e, read]
           _ = baseChangePairing ev x
                 (∑ i, v.repr ((1 : Bmax) ⊗ₜ[ℤ_[p]] b j) i • v i) := by
             simp only [map_sum, map_smul]
           _ = _ := by rw [v.sum_repr]
    intro x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy
    | tmul a t =>
      change r (e (a ⊗ₜ[ℤ_[p]] t)) = _
      simp only [r, LinearMap.sum_apply, comp_apply, hread]
      have hterm : ∀ j : J, ((ins j).baseChange Bmax)
          (baseChangePairing ev (a ⊗ₜ[ℤ_[p]] t) ((1 : Bmax) ⊗ₜ[ℤ_[p]] b j)) =
            a ⊗ₜ[ℤ_[p]] (t (b j) • b.coord j) := by
        intro j
        simp [baseChangePairing, ev, ins]
        rw [smul_comm, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      simp only [hterm]
      rw [← TensorProduct.tmul_sum, b.sum_dual_apply_smul_coord]
  · intro g x i
    have hvi := (Dcris.mem_iff ρ).mp (w i).property g
    rw [hw i] at hvi
    have equiv (u : Module.Dual ℤ_[p] T) (y : T) :
        ev (dualRep ρ g u) (ρ g y) = (1 : Representation ℤ_[p] G ℤ_[p]) g (ev u y) := by
      have hinv : ρ g⁻¹ * ρ g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
      exact congrArg u (LinearMap.congr_fun hinv y)
    exact (congrArg ((baseChangePairing ev) (tensorAction Bmax (toGp g) (dualRep ρ g) x))
        hvi.symm).trans
      (baseChangePairing_map ev equiv x (v i) (smul_mul' (toGp g)))

/-! ## Contraction of `B ⊗ T^∨` against vectors of `T` -/

section Contraction

variable {T : Type*} [AddCommGroup T] [Module ℤ_[p] T]

/-- Contraction of an element of `B ⊗ T^∨` against a vector of `T`: `a ⊗ φ ↦ φ(v) a`. -/
def dualContract (B : Type*) [CommRing B] [Algebra ℤ_[p] B] (v : T) :
    B ⊗[ℤ_[p]] Module.Dual ℤ_[p] T →ₗ[B] B :=
  (TensorProduct.AlgebraTensorModule.rid ℤ_[p] B B).toLinearMap ∘ₗ
    (LinearMap.applyₗ (R := ℤ_[p]) v : Module.Dual ℤ_[p] T →ₗ[ℤ_[p]] ℤ_[p]).baseChange B

@[simp]
lemma dualContract_tmul (B : Type*) [CommRing B] [Algebra ℤ_[p] B] (v : T) (a : B)
    (φ : Module.Dual ℤ_[p] T) :
    dualContract (p := p) B v (a ⊗ₜ[ℤ_[p]] φ) = φ v • a := by
  simp [dualContract]

lemma dualContract_add (B : Type*) [CommRing B] [Algebra ℤ_[p] B] (v w : T)
    (z : B ⊗[ℤ_[p]] Module.Dual ℤ_[p] T) :
    dualContract (p := p) B (v + w) z = dualContract B v z + dualContract B w z := by
  induction z using TensorProduct.inductionOn with
  | tmul a φ => simp [add_smul]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]; abel

lemma dualContract_smul (B : Type*) [CommRing B] [Algebra ℤ_[p] B] (c : ℤ_[p]) (v : T)
    (z : B ⊗[ℤ_[p]] Module.Dual ℤ_[p] T) :
    dualContract (p := p) B (c • v) z = c • dualContract B v z := by
  induction z using TensorProduct.inductionOn with
  | tmul a φ => simp [mul_smul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, smul_add]

/-- Contraction commutes with extension of the period ring. -/
lemma dualContract_periodTensorMap (B B' : Type*) [CommRing B] [Algebra ℤ_[p] B] [CommRing B']
    [Algebra ℤ_[p] B'] [Algebra B B'] [IsScalarTower ℤ_[p] B B'] (v : T)
    (z : B ⊗[ℤ_[p]] Module.Dual ℤ_[p] T) :
    dualContract (p := p) B' v (periodTensorMap B B'
        (LinearMap.id : Module.Dual ℤ_[p] T →ₗ[ℤ_[p]] Module.Dual ℤ_[p] T) z) =
      algebraMap B B' (dualContract B v z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a φ =>
    have h1 : periodTensorMap B B'
        (LinearMap.id : Module.Dual ℤ_[p] T →ₗ[ℤ_[p]] Module.Dual ℤ_[p] T) (a ⊗ₜ[ℤ_[p]] φ) =
          algebraMap B B' a ⊗ₜ[ℤ_[p]] φ := rfl
    rw [h1, dualContract_tmul, dualContract_tmul, Algebra.smul_def, Algebra.smul_def, map_mul,
      ← IsScalarTower.algebraMap_apply]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Contraction of the diagonal action on `B ⊗ T^∨` for the contragredient representation. -/
lemma dualContract_tensorAction {Γ : Type*} [Group Γ] (ρ : Representation ℤ_[p] Γ T)
    (B : Type*) [CommRing B] [Algebra ℤ_[p] B] {M : Type*} [Monoid M] [MulSemiringAction M B]
    [SMulCommClass M ℤ_[p] B] (m : M) (g : Γ) (v : T)
    (z : B ⊗[ℤ_[p]] Module.Dual ℤ_[p] T) :
    dualContract (p := p) B v (tensorAction B m (dualRep ρ g) z) =
      m • dualContract B (ρ g⁻¹ v) z := by
  induction z using TensorProduct.inductionOn with
  | tmul a φ =>
    have h1 : tensorAction B m (dualRep ρ g) (a ⊗ₜ[ℤ_[p]] φ) =
        (m • a) ⊗ₜ[ℤ_[p]] (dualRep ρ g φ) := rfl
    rw [h1, dualContract_tmul, dualContract_tmul, dualRep_apply]
    exact (smul_comm m _ a).symm
  | add x y hx hy => simp only [map_add, smul_add, hx, hy]

/-- Expansion of an element of `B ⊗ T^∨` in the dual of a basis of `T`. -/
lemma sum_dualContract_smul {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ_[p] T)
    (B : Type*) [CommRing B] [Algebra ℤ_[p] B] (z : B ⊗[ℤ_[p]] Module.Dual ℤ_[p] T) :
    ∑ i, dualContract (p := p) B (b i) z • ((1 : B) ⊗ₜ[ℤ_[p]] b.dualBasis i) = z := by
  induction z using TensorProduct.inductionOn with
  | tmul a φ =>
    have hterm : ∀ i, dualContract (p := p) B (b i) (a ⊗ₜ[ℤ_[p]] φ) •
        ((1 : B) ⊗ₜ[ℤ_[p]] b.dualBasis i) = a ⊗ₜ[ℤ_[p]] (φ (b i) • b.coord i) := by
      intro i
      rw [dualContract_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
        TensorProduct.smul_tmul, Basis.coe_dualBasis]
    simp only [hterm]
    rw [← TensorProduct.tmul_sum, b.sum_dual_apply_smul_coord]
  | add x y hx hy => simp only [map_add, add_smul, Finset.sum_add_distrib, hx, hy]

end Contraction

/-! ## The filtration of `B_dR` -/

/-- Every element of `B_dR` lies in `t^{-n} B_dR^+` for some `n`. -/
lemma exists_mem_hodgeFil_neg (x : BdR (p := p)) :
    ∃ n : ℕ, x ∈ Period.hodgeFil (p := p) (-(n : ℤ)) := by
  obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := BdRPlus (p := p)) x
  have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hs0
    (prime_tPeriod (p := p)).irreducible
  refine ⟨n, mem_hodgeFil.mpr ⟨a * ((u⁻¹ : (BdRPlus (p := p))ˣ) : BdRPlus (p := p)), ?_⟩⟩
  have ht : ((tUnit (p := p) ^ (-(n : ℤ)) : (BdR (p := p))ˣ) : BdR (p := p)) =
      (algebraMap (BdRPlus (p := p)) (BdR (p := p)) (tPeriod ^ n))⁻¹ := by
    rw [zpow_neg, zpow_natCast, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, map_pow]
    rfl
  have hu' : algebraMap (BdRPlus (p := p)) (BdR (p := p)) (u : BdRPlus (p := p)) *
      algebraMap (BdRPlus (p := p)) (BdR (p := p))
        ((u⁻¹ : (BdRPlus (p := p))ˣ) : BdRPlus (p := p)) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  rw [ht, hu, map_mul]
  change algebraMap (BdRPlus (p := p)) (BdR (p := p))
      (a * ((u⁻¹ : (BdRPlus (p := p))ˣ) : BdRPlus (p := p))) * _ = _
  rw [map_mul, div_eq_mul_inv, mul_inv, mul_assoc, eq_inv_of_mul_eq_one_right hu']

/-- An element of `B_dR` lying in `t^m B_dR^+` for all large `m` is zero. -/
lemma eq_zero_of_forall_mem_hodgeFil {x : BdR (p := p)} (m₀ : ℤ)
    (h : ∀ n : ℕ, x ∈ Period.hodgeFil (p := p) (m₀ + n)) : x = 0 := by
  obtain ⟨y₀, hy₀⟩ := mem_hodgeFil.mp (by simpa using h 0)
  have hdiv : ∀ n : ℕ, (tPeriod (p := p)) ^ n ∣ y₀ := by
    intro n
    obtain ⟨yn, hyn⟩ := mem_hodgeFil.mp (h n)
    refine ⟨yn, ?_⟩
    apply IsFractionRing.injective (BdRPlus (p := p)) (BdR (p := p))
    apply mul_right_cancel₀ (Units.ne_zero (tUnit (p := p) ^ m₀))
    rw [hy₀, ← hyn, zpow_add, Units.val_mul, map_mul, map_pow, zpow_natCast,
      Units.val_pow_eq_pow_val]
    change _ = algebraMap (BdRPlus (p := p)) (BdR (p := p)) tPeriod ^ n *
      algebraMap (BdRPlus (p := p)) (BdR (p := p)) yn * _
    have ht : ((tUnit (p := p) : (BdR (p := p))ˣ) : BdR (p := p)) =
        algebraMap (BdRPlus (p := p)) (BdR (p := p)) tPeriod := rfl
    rw [ht]
    ring
  have hy0 : y₀ = 0 := by
    by_contra hne
    obtain ⟨n, hn⟩ := FiniteMultiplicity.of_not_isUnit (prime_tPeriod (p := p)).not_isUnit hne
    exact hn (hdiv (n + 1))
  rw [← hy₀, hy0]
  change algebraMap (BdRPlus (p := p)) (BdR (p := p)) 0 * _ = 0
  rw [map_zero, zero_mul]

/-! ## The Hodge filtration of `D_cris` of the contragredient -/

section HodgeFiltration

variable {Γ : Type*} [Group Γ] [OverGp Γ p] {T : Type*} [AddCommGroup T] [Module ℤ_[p] T]

/-- The values of an element of `Fil^r (B_dR ⊗ T^∨)` lie in `t^r B_dR^+`. -/
lemma algebraMap_dualContract_mem_hodgeFil (r : ℤ)
    (z : Bmax (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] T)
    (hz : periodTensorMap (Bmax (p := p)) (BdR (p := p))
        (LinearMap.id : Module.Dual ℤ_[p] T →ₗ[ℤ_[p]] Module.Dual ℤ_[p] T) z ∈
      BdRHodgeFil (p := p) (T := Module.Dual ℤ_[p] T) r) (v : T) :
    algebraMap (Bmax (p := p)) (BdR (p := p)) (dualContract (Bmax (p := p)) v z) ∈
      Period.hodgeFil (p := p) r := by
  obtain ⟨x, -, hx⟩ := hz
  rw [← dualContract_periodTensorMap, ← hx]
  change dualContract (BdR (p := p)) v
      (((tUnit (p := p) ^ r : (BdR (p := p))ˣ) : BdR (p := p)) •
        periodTensorMap (BdRPlus (p := p)) (BdR (p := p))
          (LinearMap.id : Module.Dual ℤ_[p] T →ₗ[ℤ_[p]] Module.Dual ℤ_[p] T) x) ∈ _
  rw [map_smul, dualContract_periodTensorMap, smul_eq_mul, mul_comm]
  exact mem_hodgeFil.mpr ⟨_, rfl⟩

/-- Membership in `Fil^r (B_dR ⊗ T^∨)` is tested on the values at a basis of `T`. -/
lemma periodTensorMap_mem_BdRHodgeFil_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℤ_[p] T) (r : ℤ) (z : Bmax (p := p) ⊗[ℤ_[p]] Module.Dual ℤ_[p] T) :
    periodTensorMap (Bmax (p := p)) (BdR (p := p))
        (LinearMap.id : Module.Dual ℤ_[p] T →ₗ[ℤ_[p]] Module.Dual ℤ_[p] T) z ∈
      BdRHodgeFil (p := p) (T := Module.Dual ℤ_[p] T) r ↔
    ∀ i, algebraMap (Bmax (p := p)) (BdR (p := p)) (dualContract (Bmax (p := p)) (b i) z) ∈
      Period.hodgeFil (p := p) r := by
  refine ⟨fun hz i => algebraMap_dualContract_mem_hodgeFil r z hz (b i), fun h => ?_⟩
  choose y hy using fun i => mem_hodgeFil.mp (h i)
  refine ⟨∑ i, y i ⊗ₜ[ℤ_[p]] b.dualBasis i, trivial, ?_⟩
  change ((tUnit (p := p) ^ r : (BdR (p := p))ˣ) : BdR (p := p)) •
      periodTensorMap (BdRPlus (p := p)) (BdR (p := p))
        (LinearMap.id : Module.Dual ℤ_[p] T →ₗ[ℤ_[p]] Module.Dual ℤ_[p] T)
        (∑ i, y i ⊗ₜ[ℤ_[p]] b.dualBasis i) = _
  rw [← sum_dualContract_smul b (BdR (p := p)) (periodTensorMap (Bmax (p := p)) (BdR (p := p))
    (LinearMap.id : Module.Dual ℤ_[p] T →ₗ[ℤ_[p]] Module.Dual ℤ_[p] T) z), map_sum,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : periodTensorMap (BdRPlus (p := p)) (BdR (p := p))
      (LinearMap.id : Module.Dual ℤ_[p] T →ₗ[ℤ_[p]] Module.Dual ℤ_[p] T)
      (y i ⊗ₜ[ℤ_[p]] b.dualBasis i) =
        algebraMap (BdRPlus (p := p)) (BdR (p := p)) (y i) ⊗ₜ[ℤ_[p]] b.dualBasis i := rfl
  rw [h1, dualContract_periodTensorMap, ← hy i, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
    smul_eq_mul, smul_eq_mul, mul_one, mul_comm]

variable [Module.Finite ℤ_[p] T] [Module.Free ℤ_[p] T]

/-- **A step of the Hodge filtration with no Hodge–Tate jump is trivial.** If `-r` is not a
Hodge–Tate jump of `ρ`, then `Fil^r D_cris(ρ^∨) ≤ Fil^{r+1} D_cris(ρ^∨)`. -/
theorem Dcris.hodgeFil_dualRep_le_succ_of_jump_eq_zero (ρ : Representation ℤ_[p] Γ T) (r : ℤ)
    (hr : jump ρ (Algebra.ofId ℤ_[p] ℂ_[p]) (-r) = 0) :
    Dcris.hodgeFil (p := p) (dualRep ρ) r ≤ Dcris.hodgeFil (p := p) (dualRep ρ) (r + 1) := by
  classical
  intro d hd
  let b := Free.chooseBasis ℤ_[p] T
  have hC : ∀ v : T, algebraMap (Bmax (p := p)) (BdR (p := p))
      (dualContract (Bmax (p := p)) v d.1) ∈ Period.hodgeFil (p := p) r :=
    fun v => algebraMap_dualContract_mem_hodgeFil r d.1 hd v
  choose y hy using fun v => mem_hodgeFil.mp (hC v)
  have hinj : Function.Injective (algebraMap (BdRPlus (p := p)) (BdR (p := p))) :=
    IsFractionRing.injective _ _
  have hunit : ((tUnit (p := p) ^ r : (BdR (p := p))ˣ) : BdR (p := p)) ≠ 0 := Units.ne_zero _
  have hy_add : ∀ v w, y (v + w) = y v + y w := by
    intro v w
    apply hinj
    apply mul_right_cancel₀ hunit
    rw [hy, map_add, add_mul, hy, hy, dualContract_add, map_add]
  have hy_smul : ∀ (c : ℤ_[p]) (v : T), y (c • v) = c • y v := by
    intro c v
    apply hinj
    apply mul_right_cancel₀ hunit
    rw [hy, dualContract_smul, Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, mul_assoc, hy,
      ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have hy_gal : ∀ (g : Γ) (v : T), y (ρ g v) =
      ((cyclotomicGp (toGp g) ^ r : ℤ_[p]ˣ) : ℤ_[p]) • (toGp g • y v) := by
    intro g v
    apply hinj
    apply mul_right_cancel₀ hunit
    have hfix := (Dcris.mem_iff (dualRep ρ)).mp d.2 g
    have h1 : dualContract (Bmax (p := p)) (ρ g v) d.1 =
        toGp g • dualContract (Bmax (p := p)) v d.1 := by
      have h2 := dualContract_tensorAction ρ (Bmax (p := p)) (toGp g) g (ρ g v) d.1
      rw [hfix] at h2
      rw [h2]
      have hinv : ρ g⁻¹ * ρ g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
      rw [show ρ g⁻¹ (ρ g v) = v from LinearMap.congr_fun hinv v]
    calc algebraMap (BdRPlus (p := p)) (BdR (p := p)) (y (ρ g v)) *
          ((tUnit (p := p) ^ r : (BdR (p := p))ˣ) : BdR (p := p))
        = algebraMap (Bmax (p := p)) (BdR (p := p)) (toGp g • dualContract (Bmax (p := p)) v d.1) := by
          rw [hy, h1]
      _ = toGp g • (algebraMap (BdRPlus (p := p)) (BdR (p := p)) (y v) *
            ((tUnit (p := p) ^ r : (BdR (p := p))ˣ) : BdR (p := p))) := by
          rw [hy, smul_algebraMap_eq_algebraMap_smul]
      _ = algebraMap (BdRPlus (p := p)) (BdR (p := p)) (toGp g • y v) *
            (((cyclotomicGp (toGp g) ^ r : ℤ_[p]ˣ) : ℤ_[p]) •
              ((tUnit (p := p) ^ r : (BdR (p := p))ˣ) : BdR (p := p))) := by
          rw [smul_mul', smul_tUnit_zpow, smul_algebraMap_eq_algebraMap_smul]
      _ = algebraMap (BdRPlus (p := p)) (BdR (p := p))
            (((cyclotomicGp (toGp g) ^ r : ℤ_[p]ˣ) : ℤ_[p]) • (toGp g • y v)) *
            ((tUnit (p := p) ^ r : (BdR (p := p))ˣ) : BdR (p := p)) := by
          rw [mul_smul_comm, Algebra.smul_def (((cyclotomicGp (toGp g) ^ r : ℤ_[p]ˣ) : ℤ_[p]))
            (toGp g • y v), map_mul, ← IsScalarTower.algebraMap_apply, Algebra.smul_def, mul_assoc]
  have hθ_smul : ∀ (c : ℤ_[p]) (a : BdRPlus (p := p)),
      thetaBdR (p := p) (c • a) = algebraMap ℤ_[p] ℂ_[p] c * thetaBdR (p := p) a := by
    intro c a
    rw [Algebra.smul_def, map_mul, IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (BdRPlus (p := p)),
      AlgHom.commutes, ← IsScalarTower.algebraMap_apply]
  let γ : ℤ_[p] →ₐ[ℤ_[p]] ℂ_[p] := Algebra.ofId ℤ_[p] ℂ_[p]
  let F : T →ₛₗ[RingHomClass.toRingHom γ] ℂ_[p] :=
    { toFun := fun v => thetaBdR (p := p) (y v)
      map_add' := fun v w => by rw [hy_add, map_add]
      map_smul' := fun c v => by
        rw [hy_smul, hθ_smul]
        rfl }
  have hF : F ∈ hodgeTateMaps ρ γ (-r) := by
    intro v
    refine Filter.Eventually.of_forall fun g => ?_
    change thetaBdR (p := p) (y (ρ g v)) =
      ((χ g ^ (- -r) : ℤ_[p]ˣ) : ℤ_[p]) • toGp g • thetaBdR (p := p) (y v)
    rw [hy_gal, neg_neg, hθ_smul, thetaBdR_smul, Algebra.smul_def]
    rfl
  have hF0 : F = 0 := (jump_eq_zero_iff.mp hr) F hF
  refine (periodTensorMap_mem_BdRHodgeFil_iff b (r + 1) d.1).mpr fun i => ?_
  have hθ0 : thetaBdR (p := p) (y (b i)) = 0 := by
    have := congrArg (fun f : T →ₛₗ[RingHomClass.toRingHom γ] ℂ_[p] => f (b i)) hF0
    simpa [F] using this
  have h1 : algebraMap (BdRPlus (p := p)) (BdR (p := p)) (y (b i)) ∈ Period.hodgeFil (p := p) 1 :=
    algebraMap_mem_hodgeFil_one_iff.mpr hθ0
  have h2 : ((tUnit (p := p) ^ r : (BdR (p := p))ˣ) : BdR (p := p)) ∈
      Period.hodgeFil (p := p) r := mem_hodgeFil.mpr ⟨1, by simp⟩
  have h3 := mul_mem_hodgeFil h1 h2
  rw [hy, add_comm] at h3
  exact h3

/-- **The Hodge filtration of the contragredient from the jumps.** If the Hodge–Tate jumps of a
finite free lattice `ρ` lie in `[-(p - 2), 0]`, then `Fil^0 D_cris(ρ^∨) = D_cris(ρ^∨)` and
`Fil^{p-1} D_cris(ρ^∨) = 0`. -/
theorem Dcris.hodgeFil_dualRep_of_jump_bounds (ρ : Representation ℤ_[p] Γ T)
    (hwt : ∀ u : ℤ, jump ρ (Algebra.ofId ℤ_[p] ℂ_[p]) u ≠ 0 →
      -((p - 2 : ℕ) : ℤ) ≤ u ∧ u ≤ 0) :
    Dcris.hodgeFil (p := p) (dualRep ρ) 0 = ⊤ ∧
      Dcris.hodgeFil (p := p) (dualRep ρ) ((p - 1 : ℕ) : ℤ) = ⊥ := by
  classical
  let b := Free.chooseBasis ℤ_[p] T
  have hp2 : ((p - 1 : ℕ) : ℤ) = ((p - 2 : ℕ) : ℤ) + 1 := by
    have := hp.out.two_le
    omega
  have hstep : ∀ r : ℤ, (r < 0 ∨ ((p - 1 : ℕ) : ℤ) ≤ r) →
      Dcris.hodgeFil (p := p) (dualRep ρ) r ≤ Dcris.hodgeFil (p := p) (dualRep ρ) (r + 1) := by
    intro r hr
    apply Dcris.hodgeFil_dualRep_le_succ_of_jump_eq_zero
    by_contra hne
    have := hwt (-r) hne
    omega
  constructor
  · rw [eq_top_iff]
    intro d _
    have hex : ∃ n : ℕ, d ∈ Dcris.hodgeFil (p := p) (dualRep ρ) (-(n : ℤ)) := by
      choose N hN using fun i => exists_mem_hodgeFil_neg
        (algebraMap (Bmax (p := p)) (BdR (p := p)) (dualContract (Bmax (p := p)) (b i) d.1))
      refine ⟨Finset.univ.sup N, (periodTensorMap_mem_BdRHodgeFil_iff b _ d.1).mpr fun i => ?_⟩
      refine hodgeFil_anti ?_ (hN i)
      have : N i ≤ Finset.univ.sup N := Finset.le_sup (f := N) (Finset.mem_univ i)
      omega
    obtain ⟨n, hn⟩ := hex
    induction n with
    | zero => simpa using hn
    | succ n ih =>
      apply ih
      have h := hstep (-((n + 1 : ℕ) : ℤ)) (Or.inl (by omega)) hn
      have he : -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) := by push_cast; ring
      rwa [he] at h
  · rw [eq_bot_iff]
    intro d hd
    have hall : ∀ n : ℕ, d ∈ Dcris.hodgeFil (p := p) (dualRep ρ) (((p - 1 : ℕ) : ℤ) + n) := by
      intro n
      induction n with
      | zero => simpa using hd
      | succ n ih =>
        have h := hstep _ (Or.inr (by omega)) ih
        have he : ((p - 1 : ℕ) : ℤ) + (n : ℤ) + 1 = ((p - 1 : ℕ) : ℤ) + ((n + 1 : ℕ) : ℤ) := by
          push_cast; ring
        rwa [he] at h
    have hzero : ∀ i, dualContract (Bmax (p := p)) (b i) d.1 = 0 := by
      intro i
      apply FaithfulSMul.algebraMap_injective (Bmax (p := p)) (BdR (p := p))
      rw [map_zero]
      exact eq_zero_of_forall_mem_hodgeFil _ fun n =>
        (periodTensorMap_mem_BdRHodgeFil_iff b _ d.1).mp (hall n) i
    have hd0 : d.1 = 0 := by
      rw [← sum_dualContract_smul b (Bmax (p := p)) d.1]
      simp [hzero]
    exact (Submodule.mem_bot _).mpr (Subtype.ext hd0)

end HodgeFiltration

end New.Congruences.FontaineLaffaille
