/-
Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
-/
import New.Congruences.FontaineLaffaille.ChartFreeDescent
import New.Congruences.FontaineLaffaille.CrystallineEssentialImage
import Lib.ClassField.LocalDuality.CrystallineDuality

/-! Unramified crystalline descent for equivariant period embeddings. -/

noncomputable section

namespace New.Congruences.FontaineLaffaille.O5ChartFree

open New New.Period New.Lift TensorProduct Module LinearMap

variable {p : ℕ} [ThePrime p] {Γ : Type*} [Group Γ] [OverGp Γ p]
    {R T S : Type*} [CommRing R] [Algebra ℤ_[p] R]
    [AddCommGroup T] [Module R T] [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T]
    [AddCommGroup S] [Module R S] [Module ℤ_[p] S] [IsScalarTower ℤ_[p] R S]
    {ρ : Representation R Γ T} {τ : Representation R Γ S}

/-- Coordinates in a fixed period basis transform by the Galois action on the
coefficient ring. -/
theorem repr_galois_fixed_basis {ι : Type*} (v : Basis ι Bmax (Bmax (p := p) ⊗[ℤ_[p]] S))
    (hv : ∀ i, v i ∈ fixedPeriods τ Bmax ⊤) (g : Γ) (y : Bmax ⊗[ℤ_[p]] S) :
    v.repr (tensorAction Bmax (toGp g) (τ g) y) = toGp g • v.repr y := by
  have h (c : ι →₀ Bmax) : tensorAction Bmax (toGp g) (τ g) (v.repr.symm c) =
      v.repr.symm (toGp g • c) := by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add c d hc hd => simp only [map_add, smul_add, hc, hd]
    | single i b =>
      have hvi := Filter.eventually_top.mp (hv i) g
      simp [tensorAction_smul, hvi]
  simpa using congrArg v.repr (h (v.repr y))

/-- A representation admitting a split period embedding into a finite product of
a crystalline representation is crystalline over an unramified base. -/
theorem crystalline_of_period_embedding {κ : Type*} [Finite κ]
    (hK : IsUnramifiedBaseCF (p := p) Γ) (hτ : IsCrystalline τ)
    (e : Bmax ⊗[ℤ_[p]] T →ₗ[Bmax] (κ → Bmax ⊗[ℤ_[p]] S))
    (r : (κ → Bmax ⊗[ℤ_[p]] S) →ₗ[Bmax] Bmax ⊗[ℤ_[p]] T)
    (hr : Function.LeftInverse r e)
    (he : ∀ g x i, e (tensorAction Bmax (toGp g) (ρ g) x) i =
      tensorAction Bmax (toGp g) (τ g) (e x i)) : IsCrystalline ρ := by
  classical
  let _ := Fintype.ofFinite κ
  obtain ⟨s, v, w, hw⟩ := Dcris.exists_basis_of_isCrystalline τ hτ hK
  have hv (i : s) : v i ∈ fixedPeriods τ Bmax ⊤ := hw i ▸ (w i).property
  let B := Pi.basis fun _ : κ => v
  let E := B.repr.toLinearMap.comp e
  apply crystalline_of_saturated_coords hK ρ E (B.repr.injective.comp hr.injective)
  · intro c hc z hz
    obtain ⟨x, hx⟩ := hz
    let retract := r.comp B.repr.symm.toLinearMap
    have hret : retract (E x) = x := by simpa [retract, E] using hr x
    refine ⟨retract z, ?_⟩
    apply smul_right_injective _ hc
    calc c • E (retract z) = E (retract (c • z)) := by simp only [map_smul]
         _ = c • z := by rw [← hx, hret]
  · intro g x
    ext ⟨i, j⟩
    simpa [E, B, he] using DFunLike.congr_fun (repr_galois_fixed_basis v hv g (e x i)) j

section TateDual

variable {G O : Type} [Group G] [OverGp G p] [CommRing O] [Algebra ℤ_[p] O]
    [Module.Finite ℤ_[p] O]

/-- The cyclotomic Tate dual of a crystalline finite free coefficient lattice is
crystalline over an unramified base. The retraction reconstructs a functional
by its evaluations on an integral coefficient basis. -/
theorem tateDual_crystalline_unramified (hK : IsUnramifiedBaseCF (p := p) G)
    (L : GalLattice O G) (hL : IsCrystalline L.ρ) : IsCrystalline L.tateDual.ρ := by
  classical
  let : Module.Finite ℤ_[p] L.Carrier := Module.Finite.trans O L.Carrier
  let b := Free.chooseBasis O L.Carrier
  let J := Free.ChooseBasisIndex O L.Carrier
  obtain ⟨s, v, w, hw⟩ := Dcris.exists_basis_of_isCrystalline L.ρ hL hK
  let : Finite s := Module.Finite.finite_basis v
  let _ := Fintype.ofFinite s
  let ev : L.tateDual.Carrier →ₗ[ℤ_[p]] L.Carrier →ₗ[ℤ_[p]] O :=
    (LinearMap.id : (L.Carrier →ₗ[O] O) →ₗ[O] L.Carrier →ₗ[O] O).restrictScalars₁₂ ℤ_[p] ℤ_[p]
  let Y := Bmax (p := p) ⊗[ℤ_[p]] O
  let e : Bmax ⊗[ℤ_[p]] L.tateDual.Carrier →ₗ[Bmax] (s → Y) :=
    LinearMap.pi fun i => (baseChangePairing ev).flip (v i)
  let read (j : J) : (s → Y) →ₗ[Bmax] Y :=
    ∑ i, v.repr ((1 : Bmax) ⊗ₜ[ℤ_[p]] b j) i • LinearMap.proj i
  let ins (j : J) : O →ₗ[ℤ_[p]] L.tateDual.Carrier :=
    (LinearMap.toSpanSingleton O _ (b.coord j)).restrictScalars ℤ_[p]
  let r := ∑ j, ((ins j).baseChange Bmax).comp (read j)
  have hτ : IsCrystalline (actionRep O O (χ (Γ := G))) :=
    isAdmissible_of_cyclotomicGp_zpow 1 (by simp [Units.smul_def])
  apply crystalline_of_period_embedding hK hτ e r
  · have hread (j : J) (x : Bmax ⊗[ℤ_[p]] L.tateDual.Carrier) :
        read j (e x) = baseChangePairing ev x ((1 : Bmax) ⊗ₜ[ℤ_[p]] b j) := by
      calc read j (e x) = ∑ i, v.repr ((1 : Bmax) ⊗ₜ[ℤ_[p]] b j) i •
              baseChangePairing ev x (v i) := by simp [e, read]
           _ = baseChangePairing ev x
                 (∑ i, v.repr ((1 : Bmax) ⊗ₜ[ℤ_[p]] b j) i • v i) := by
             simp only [map_sum, map_smul]
           _ = _ := by rw [v.sum_repr]
    intro x
    induction x with
    | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy
    | tmul a t =>
      change r (e (a ⊗ₜ[ℤ_[p]] t)) = _
      simp only [r, LinearMap.sum_apply, comp_apply, hread]
      simp [baseChangePairing, ev, ins, TensorProduct.smul_tmul', ← TensorProduct.tmul_sum]
  · intro g x i
    have hvi := (Dcris.mem_iff L.ρ).mp (w i).property g
    rw [hw i] at hvi
    have equiv (u : L.tateDual.Carrier) (y : L.Carrier) :
        ev (L.tateDual.ρ g u) (L.ρ g y) = (actionRep O O χ g) (ev u y) := by
      simp [ev, Units.smul_def]
    exact (congrArg ((baseChangePairing ev) (tensorAction Bmax (toGp g) (L.tateDual.ρ g) x))
        hvi.symm).trans
      (baseChangePairing_map ev equiv x (v i) (smul_mul' (toGp g)))

end TateDual

end New.Congruences.FontaineLaffaille.O5ChartFree
