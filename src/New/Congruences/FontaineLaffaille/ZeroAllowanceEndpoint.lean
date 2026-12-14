/-
Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
-/
import New.Congruences.FontaineLaffaille.GradedProjectivity
import New.Congruences.FontaineLaffaille.ResidueStabilizerIndex

/-!
# The zero allowance at an unramified prime with `2 b < ℓ`

The zero allowance from the Fontaine–Laffaille argument, with the comparison data constructed.

* `dualDefect_eq_zero_of_letterRoot`: the statement of
  `dualDefect_eq_zero_of_prescribedLatticeData_of_letterRoot` without the hypothesis
  `UnramFLPrescribedLatticeData`, which is supplied by `unramFLPrescribedLatticeData`.
* `dualDefect_eq_zero_of_letterWindows`: the same vanishing with the hypotheses indexed by the
  units `i` of the residue field `𝔽_{ℓ^f}`: the windows at `i` constrain the jump sets of the
  embeddings `g` of the coefficient ring with `g ζ` the Teichmüller root of unity of `i`, and the
  invariance of the residue field is derived from the index of the image of `Γ`.

No chart occurs in this file.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1200000

namespace New.Congruences.FontaineLaffaille

open New New.Period New.Lift New.Variety TensorProduct

open scoped Classical in
/-- **The zero allowance, with the comparison data constructed.** Under the hypotheses of the
small-weight case (`2 b < ℓ`, unramified base of residue degree `f` whose residue stabilizer is
the image of `Γ`), if the sign of every embedding `g` of the coefficient ring `O` is read from
the value `g ζ` at an element `ζ` of `O` with `ζ ^ (ℓ ^ f - 1) = 1`, then the dual defect
vanishes. -/
theorem dualDefect_eq_zero_of_letterRoot
    {ℓ : ℕ} [ThePrime ℓ] [Γ : GroupOverGp ℓ] [TopologicalSpace Γ]
    {O : CoeffRing ℓ} {L : GalLattice O Γ}
    {Q m h μ G b δ η W : ℕ}
    {th : (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → Prop} {ε : (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → ℤˣ}
    {U U' : (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → Finset ℤ}
    (h_sizes : ShadowCrystallineSizes Q m h G b δ η W)
    (h_seven : 7 ≤ ℓ)
    (h_open : Topology.IsOpenEmbedding Γ.overGp.toGp)
    (hL : InClass ⊤ ⊥ U' L)
    (hU : ∀ g : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ], ShadowFitsWindows η (-ε g) ((if th g then b else G) + δ) W (U g))
    (hU' : ∀ g : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ], ShadowFitsWindows η (ε g) ((if th g then b else G) + δ) W (U' g))
    (h_jumps : ShadowHasFewLowJumps L h μ η U U' ∨
      ∀ g : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ], U' g ⊆ Finset.Icc (-η : ℤ) 0)
    (h_loss : 2 * b < ℓ)
    (f : ℕ+) (hperf : Function.Surjective (frobenius (flatFq (p := ℓ) f) ℓ))
    (hfix : ∀ (g : Γ) (a : flatFq (p := ℓ) f),
      toGp g • (flatFq (p := ℓ) f).subtype a = (flatFq (p := ℓ) f).subtype a)
    (hψ_K0 : ∀ g : Gp ℓ,
      (∀ a : flatFq (p := ℓ) f,
        g • (flatFq (p := ℓ) f).subtype a = (flatFq (p := ℓ) f).subtype a) →
      g ∈ Set.range (toGp : Γ → Gp ℓ))
    (ζ : (O : Type)) (hζ : ζ ^ (ℓ ^ f.val - 1) = 1) (s : ℂ_[ℓ] → ℤˣ)
    (hs : ∀ g : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ], ε g = s (g ζ)) :
    dualDefect (InClass ⊤ ⊥ U) L = 0 :=
  dualDefect_eq_zero_of_prescribedLatticeData_of_letterRoot h_sizes h_seven h_open hL hU hU'
    h_jumps h_loss f hperf hfix hψ_K0
    (unramFLPrescribedLatticeData (by omega) hperf (flatFq (p := ℓ) f).subtype hfix hψ_K0)
    ζ hζ s hs

/-- **The zero allowance, with the hypotheses read at the units of the residue field.** Let the
image of `Γ` have index `f` and contain the stabilizer of `𝔽_{ℓ^f}`, and let `ζ` in `O` have
`ζ ^ (ℓ ^ f - 1) = 1`. For a unit `i` of `𝔽_{ℓ^f}` and an embedding `g` of `O` with `g ζ` the
Teichmüller root of unity of `i`, let `U g` and `U' g` fit the windows with sign `∓ s i` and
position `b + δ` or `G + δ`. If `2 b < ℓ`, the dual defect vanishes. -/
theorem dualDefect_eq_zero_of_letterWindows
    {ℓ : ℕ} [ThePrime ℓ] [Γ : GroupOverGp ℓ] [TopologicalSpace Γ]
    {O : CoeffRing ℓ} {L : GalLattice O Γ}
    {Q m h μ G b δ η W : ℕ}
    {U U' : (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → Finset ℤ}
    (h_sizes : ShadowCrystallineSizes Q m h G b δ η W)
    (h_seven : 7 ≤ ℓ)
    (h_open : Topology.IsOpenEmbedding Γ.overGp.toGp)
    (hL : InClass ⊤ ⊥ U' L)
    (f : ℕ+)
    (h_index : Γ.overGp.toGp.range.index = f.val)
    (hψ_K0 : ∀ g : Gp ℓ,
      (∀ a : flatFq (p := ℓ) f,
        g • (flatFq (p := ℓ) f).subtype a = (flatFq (p := ℓ) f).subtype a) →
      g ∈ Set.range (toGp : Γ → Gp ℓ))
    (ζ : (O : Type)) (hζ : ζ ^ (ℓ ^ f.val - 1) = 1)
    {T : (flatFq (p := ℓ) f)ˣ → Prop} [hT : DecidablePred T] {s : (flatFq (p := ℓ) f)ˣ → ℤˣ}
    (hU : ∀ (i : (flatFq (p := ℓ) f)ˣ) (g : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]),
      g ζ = wittFqEmb f (WittVector.teichmuller ℓ (i : flatFq (p := ℓ) f) : WittFq f) →
      ShadowFitsWindows η (-s i) (if T i then b + δ else G + δ) W (U g))
    (hU' : ∀ (i : (flatFq (p := ℓ) f)ˣ) (g : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]),
      g ζ = wittFqEmb f (WittVector.teichmuller ℓ (i : flatFq (p := ℓ) f) : WittFq f) →
      ShadowFitsWindows η (s i) (if T i then b + δ else G + δ) W (U' g))
    (h_jumps : ShadowHasFewLowJumps L h μ η U U' ∨
      ∀ g : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ], U' g ⊆ Finset.Icc (-η : ℤ) 0)
    (h_loss : 2 * b < ℓ) :
    dualDefect (InClass ⊤ ⊥ U) L = 0 := by
  classical
  have hfix := fixes_flatFq_of_index (p := ℓ) (Γ := Γ) f h_index hψ_K0
  have hperf : Function.Surjective (frobenius (flatFq (p := ℓ) f) ℓ) :=
    Finite.injective_iff_surjective.mp (frobenius_inj (flatFq (p := ℓ) f) ℓ)
  -- the unit of the residue field attached to a root of unity
  have hex : ∀ g : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ], ∃ i : (flatFq (p := ℓ) f)ˣ,
      wittFqEmb f (WittVector.teichmuller ℓ (i : flatFq (p := ℓ) f) : WittFq f) = g ζ := by
    intro g
    have hg : (g ζ) ^ (ℓ ^ f.val - 1) = 1 := by rw [← map_pow, hζ, map_one]
    obtain ⟨β, hβ⟩ := exists_teichmuller_wittFqEmb_eq_of_pow_eq_one (p := ℓ) f hg
    have hβ0 : β ≠ 0 := by
      rintro rfl
      rw [WittVector.teichmuller_zero, map_zero] at hβ
      have hge : 2 ≤ ℓ ^ f.val :=
        calc 2 ≤ ℓ := (Fact.out : ℓ.Prime).two_le
          _ = ℓ ^ 1 := (pow_one ℓ).symm
          _ ≤ ℓ ^ f.val := Nat.pow_le_pow_right (Fact.out : ℓ.Prime).pos f.pos
      rw [← hβ, zero_pow (by omega)] at hg
      exact zero_ne_one hg
    exact ⟨Units.mk0 β hβ0, hβ⟩
  have hchoice : ∀ c : ℂ_[ℓ], ∃ i : (flatFq (p := ℓ) f)ˣ,
      (∃ j : (flatFq (p := ℓ) f)ˣ,
        wittFqEmb f (WittVector.teichmuller ℓ (j : flatFq (p := ℓ) f) : WittFq f) = c) →
      wittFqEmb f (WittVector.teichmuller ℓ (i : flatFq (p := ℓ) f) : WittFq f) = c := by
    intro c
    by_cases hc : ∃ j : (flatFq (p := ℓ) f)ˣ,
        wittFqEmb f (WittVector.teichmuller ℓ (j : flatFq (p := ℓ) f) : WittFq f) = c
    · obtain ⟨j, hj⟩ := hc
      exact ⟨j, fun _ => hj⟩
    · exact ⟨1, fun h => absurd h hc⟩
  choose letterOf hletterOf using hchoice
  have hletter : ∀ g : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ],
      g ζ = wittFqEmb f
        (WittVector.teichmuller ℓ ((letterOf (g ζ) : (flatFq (p := ℓ) f)ˣ) : flatFq (p := ℓ) f) :
          WittFq f) :=
    fun g => (hletterOf (g ζ) (hex g)).symm
  have hconv : ∀ (i : (flatFq (p := ℓ) f)ˣ),
      (if T i then b + δ else G + δ) =
        (@ite ℕ (T i) (Classical.propDecidable _) b G) + δ := by
    intro i
    by_cases hT : T i <;> simp [hT]
  refine dualDefect_eq_zero_of_letterRoot
    (th := fun g : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ] => T (letterOf (g ζ)))
    (ε := fun g : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ] => s (letterOf (g ζ))) h_sizes h_seven h_open hL ?_ ?_ h_jumps h_loss f hperf
    hfix hψ_K0 ζ hζ (fun c => s (letterOf c)) (fun g => rfl)
  · intro g
    have h1 := hU (letterOf (g ζ)) g (hletter g)
    rw [hconv] at h1
    exact h1
  · intro g
    have h1 := hU' (letterOf (g ζ)) g (hletter g)
    rw [hconv] at h1
    exact h1

end New.Congruences.FontaineLaffaille
