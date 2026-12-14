/-
Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
-/
import New.Congruences.FontaineLaffaille.ZeroAllowanceEndpoint
import New.Congruences.Lifting.CupOrthogonalityBounds

/-!
# The zero allowance at the hypotheses of an unramified Kummer chart

The released proof states its local hypotheses at an unramified prime in terms of a Kummer chart
`k`: the residue degree `k.f`, the letters `k.Letter`, a root `ζ : k.LetterRoot O` and the jump
sets `k.letterJumps ζ U i`. This file reads those hypotheses for the Fontaine–Laffaille
endpoint `dualDefect_eq_zero_of_letterWindows`. The chart enters only through these definitions
and through the two facts `k.isChartOf` and `θ(E) = 0`, which identify the image of `Γ` with
the stabilizer of the residue field; no estimate on the chart is used.

* `KummerChart.mem_range_toGp_of_fixes_flatFq`: an element of `G_ℓ` fixing the residue field of
  an unramified chart lies in the image of `Γ`.
* `KummerChart.dualDefect_eq_zero_of_two_mul_lt`: the dual defect vanishes if `2 b < ℓ`.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1200000

namespace New.Congruences.FontaineLaffaille

open New New.Period New.Lift New.Variety TensorProduct

/-- **The image of `Γ` contains the stabilizer of the residue field** of an unramified chart:
an element fixing `𝔽_{ℓ^f}` fixes `Λ = W(𝔽_{ℓ^f})` and `θ(z) = -ℓ`. -/
theorem KummerChart.mem_range_toGp_of_fixes_flatFq {ℓ : ℕ} [ThePrime ℓ] [Γ : GroupOverGp ℓ]
    (k : KummerChart Γ) (h_un : k.IsUnramified) (g : Gp ℓ)
    (hg : ∀ a : flatFq (p := ℓ) k.f,
      g • (flatFq (p := ℓ) k.f).subtype a = (flatFq (p := ℓ) k.f).subtype a) :
    g ∈ Set.range (toGp : Γ → Gp ℓ) := by
  have hΛ : FixesLambda k.f g := by
    intro w
    change g • WittVector.map (flatFq (p := ℓ) k.f).subtype w =
      WittVector.map (flatFq (p := ℓ) k.f).subtype w
    ext j
    exact hg (w.coeff j)
  have hz := k.chart.theta_E
  rw [h_un.1] at hz
  change theta ((k.z : Ainf) + (ℓ : Ainf)) = 0 at hz
  rw [map_add, map_natCast] at hz
  have hz' := eq_neg_of_add_eq_zero_left hz
  obtain ⟨t, ht⟩ := k.isChartOf g ⟨hΛ, by rw [hz']; simp⟩
  exact ⟨t.val, ht⟩

/-- **The zero allowance at an unramified chart.** Under the hypotheses of
`New.Selmer.normLength_dualDefect_le_of_noMultipleNear` that do not involve the loss `v`
(with the size and low-jump hypotheses in their mirrored form), if `2 b < ℓ` then the dual
defect vanishes. The proof is the Fontaine–Laffaille argument
(`dualDefect_eq_zero_of_letterWindows`). -/
theorem KummerChart.dualDefect_eq_zero_of_two_mul_lt
    {ℓ : ℕ} [ThePrime ℓ] [Γ : GroupOverGp ℓ] [TopologicalSpace Γ]
    {O : CoeffRing ℓ} {L : GalLattice O Γ}
    {Q m h μ G b δ η W : ℕ}
    {U U' : (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → Finset ℤ}
    (h_sizes : ShadowCrystallineSizes Q m h G b δ η W)
    {k : KummerChart Γ} (h_un : k.IsUnramified) (h_seven : 7 ≤ ℓ)
    (h_index : k.f = Γ.overGp.toGp.range.index) (ζ : k.LetterRoot O)
    (h_open : Topology.IsOpenEmbedding Γ.overGp.toGp) (hL : InClass ⊤ ⊥ U' L)
    {T : k.Letter → Prop} [hT : DecidablePred T] {s : k.Letter → ℤˣ}
    (hU : ∀ i : k.Letter,
      FitsWindows η (-s i) (if T i then b + δ else G + δ) W (k.letterJumps ζ U i))
    (hU' : ∀ i : k.Letter,
      FitsWindows η (s i) (if T i then b + δ else G + δ) W (k.letterJumps ζ U' i))
    (h_jumps : ShadowHasFewLowJumps L h μ η U U' ∨
      ∀ g : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ], U' g ⊆ Finset.Icc (-η : ℤ) 0)
    (h_loss : 2 * b < ℓ) :
    dualDefect (InClass ⊤ ⊥ U) L = 0 := by
  classical
  have hcard : Nat.card k.Letter = ℓ ^ k.f.val - 1 := by
    change Nat.card (flatFq (p := ℓ) k.f)ˣ = ℓ ^ k.f.val - 1
    rw [Nat.card_units, card_flatFq]
  have hζ : (ζ : (O : Type)) ^ (ℓ ^ k.f.val - 1) = 1 := by
    rw [← hcard]
    exact ζ.2
  -- the Teichmüller root of unity of a letter
  have hteich : ∀ i : (flatFq (p := ℓ) k.f)ˣ,
      ((theta (k.letterTeich i : Ainf) : OC) : ℂ_[ℓ]) =
        wittFqEmb k.f (WittVector.teichmuller ℓ (i : flatFq (p := ℓ) k.f) : WittFq k.f) :=
    fun i => rfl
  have hmem : ∀ (V : (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → Finset ℤ) (i : (flatFq (p := ℓ) k.f)ˣ)
      (g : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]),
      g (ζ : (O : Type)) =
        wittFqEmb k.f (WittVector.teichmuller ℓ (i : flatFq (p := ℓ) k.f) : WittFq k.f) →
      ∀ u ∈ V g, u ∈ k.letterJumps ζ V i := by
    intro V i g hg u hu
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨g, by simpa [hteich i] using hg, hu⟩)
  exact dualDefect_eq_zero_of_letterWindows (T := T) (hT := hT) (s := s) h_sizes h_seven h_open hL k.f
    h_index.symm (KummerChart.mem_range_toGp_of_fixes_flatFq k h_un) (ζ : (O : Type)) hζ
    (fun i g hg u hu => hU i u (hmem U i g hg u hu))
    (fun i g hg u hu => hU' i u (hmem U' i g hg u hu))
    h_jumps h_loss

end New.Congruences.FontaineLaffaille
