/-
Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
-/
import New.Congruences.FontaineLaffaille.ChartFreeRatio

/-! Descent for a saturated submodule in a coordinatewise Galois representation. -/

noncomputable section

namespace New.Congruences.FontaineLaffaille.O5ChartFree

open New New.Period Submodule

variable {p : ℕ} [ThePrime p] {Γ : Type*} [Group Γ] [OverGp Γ p]

/-- A saturated stable submodule of a free coordinate module over an unramified
base has fixed generators. Saturation is required inside the ambient free module. -/
theorem span_fixed_of_saturated {ι : Type*} (hK : IsUnramifiedBaseCF (p := p) Γ)
    (W : Submodule (Bmax (p := p)) (ι →₀ Bmax))
    (hs : ∀ (c : Bmax), c ≠ 0 → ∀ w, c • w ∈ W → w ∈ W)
    (hG : ∀ (g : Γ) (w : ι →₀ Bmax), w ∈ W → toGp g • w ∈ W) :
    span Bmax {w ∈ W | ∀ g : Γ, toGp g • w = w} = W := by
  apply le_antisymm (span_le.mpr fun _ hw => hw.1)
  apply le_of_echelon (LinearEquiv.refl Bmax (ι →₀ Bmax))
  intro v hv hv₀ prop
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := Finsupp.ne_iff.mp hv₀
  have hr (g : Γ) : v i • toGp g • v = (toGp g • v i) • v :=
    prop (toGp g • v) (hG g v hv) (fun j hj => by simpa using congrArg (toGp g • ·) hj) i
  obtain ⟨u, he, hu⟩ := regularity_unramified hK v hi hr
  have huW := hs (v i) hi u (he ▸ hv)
  have hc (j : ι) : v j = v i * u j := DFunLike.congr_fun he j
  refine ⟨u, ⟨huW, subset_span ⟨huW, hu⟩⟩, ⟨i, (left_eq_mul₀ hi).mp (hc i)⟩, ?_⟩
  intro j hj
  exact (mul_eq_zero.mp ((hc j).symm.trans hj)).resolve_left hi

open TensorProduct

/-- A representation embedded equivariantly into a free period coordinate module
is crystalline if its image is saturated. -/
theorem crystalline_of_saturated_coords {ι R T : Type*} [CommRing R] [Algebra ℤ_[p] R]
    [AddCommGroup T] [Module R T] [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T]
    (hK : IsUnramifiedBaseCF (p := p) Γ) (ρ : Representation R Γ T)
    (e : Bmax ⊗[ℤ_[p]] T →ₗ[Bmax] ι →₀ Bmax (p := p))
    (hinj : Function.Injective e)
    (hs : ∀ (c : Bmax), c ≠ 0 → ∀ w, c • w ∈ LinearMap.range e → w ∈ LinearMap.range e)
    (he : ∀ (g : Γ) x, e (tensorAction Bmax (toGp g) (ρ g) x) = toGp g • e x) :
    IsCrystalline ρ := by
  let W := LinearMap.range e
  have hG (g : Γ) (w : ι →₀ Bmax) (hw : w ∈ W) : toGp g • w ∈ W := by
    obtain ⟨x, rfl⟩ := hw
    exact ⟨_, he g x⟩
  have hgen := span_fixed_of_saturated hK W hs hG
  have hl : W ≤ (span Bmax (fixedPeriods ρ Bmax ⊤)).map e := by
    rw [← hgen, span_le]
    rintro _ ⟨⟨x, rfl⟩, hx⟩
    refine ⟨x, subset_span ?_, rfl⟩
    exact Filter.eventually_top.mpr fun g => hinj ((he g x).trans (hx g))
  apply top_unique
  intro x _
  obtain ⟨y, hy, hxy⟩ := hl (show e x ∈ W from ⟨x, rfl⟩)
  exact hinj hxy ▸ hy

end New.Congruences.FontaineLaffaille.O5ChartFree
