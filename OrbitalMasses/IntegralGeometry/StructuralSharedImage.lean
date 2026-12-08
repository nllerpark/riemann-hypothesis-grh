-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
/-
Adapted material and project-specific additions.
Upstream proof: Levent Alpöge. Readable edition: Copyright 2026 Anthropic, PBC.
Modifications and original contributions: Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
Source details and retained third-party credits: FILE_PROVENANCE_MANIFEST.tsv and ATTRIBUTION.md.
-/
import OrbitalMasses.Determinants.StructuralGramImage
import New.Spanning.RemainingTerms.FramesOverLattice

/-! Shared-vector image packing for arbitrary actual near terms. Separation
and the old frame-set counting conclusion are unnecessary. Integrality and
archimedean radius use the explicitly retained elementary source lemmas. -/
noncomputable section
namespace New.Filling
open NumberField Matrix Module Fintype ENNReal
open scoped Classical
variable {E : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E]
  {𝔰 : Shape} (S : Filling E 𝔰) [S.IsAdmissible]

theorem a32_shared_image_count {c : S.Classes} {A : Set (S.Classes × S.G E)}
    {j : Fin (𝔰.ϱ+2)} (hcell : ∀p∈A,S.HasCellRank j p.2)
    (hnear : ∀p∈A,S.IsNear p.2)
    (hover : ∀p∈A,∃s,p.2∈S.termsOver c s p.1) :
    (Set.range fun p : A=>S.sharedVectors j p.val.2).encard≤
      ENNReal.ofReal (S.b^(366*𝔰.n^4*numInfPlaces E)) := by
  have hb : 1000≤S.b := S.thousand_le_b
  have hp : (Set.range fun p : A=>S.sharedVectors j p.val.2).encard≤ENNReal.ofReal
      ((1+2*S.b^(182*𝔰.n^2))^(card (Fin 𝔰.ϱ×Fin 𝔰.n)*numInfPlaces E*2)) := by
    refine encard_le_of_isIntegral_norm_le Function.uncurry (by positivity) ?_
      Function.uncurry_injective.injOn
    rintro _ ⟨⟨p,hp⟩,rfl⟩ ⟨a,k⟩
    obtain ⟨s,hs⟩ := hover p hp
    exact ⟨isIntegral_sharedVectors hs a k,
      fun v=>(hcell p hp).norm_sharedVectors_le (hnear p hp) v a k⟩
  have hrad : 1+2*S.b^(182*𝔰.n^2)≤S.b^(183*𝔰.n^2) := by
    have hx : 1≤S.b^(182*𝔰.n^2) := one_le_pow₀ S.one_le_b
    have hbn : (3:ℝ)≤S.b^(𝔰.n^2) := by
      have h := pow_le_pow_right₀ S.one_le_b (show 1≤𝔰.n^2 from one_le_pow₀ (show 1≤𝔰.n by simp [Shape.n]))
      rw [pow_one] at h
      exact (show (3:ℝ)≤S.b by linarith).trans h
    calc _≤3*S.b^(182*𝔰.n^2) := by linarith
      _≤S.b^(𝔰.n^2)*S.b^(182*𝔰.n^2) := mul_le_mul_of_nonneg_right hbn (by positivity [S.b_pos])
      _=_ := by rw [← pow_add];exact congrArg (fun n : ℕ=>S.b^n) (by omega)
  have he : 183*𝔰.n^2*(card (Fin 𝔰.ϱ×Fin 𝔰.n)*numInfPlaces E*2)≤
      366*𝔰.n^4*numInfPlaces E := by
    rw [card_prod,Fintype.card_fin,Fintype.card_fin]
    calc _=366*(𝔰.ϱ*𝔰.n^3)*numInfPlaces E := by ring
      _≤366*(𝔰.n*𝔰.n^3)*numInfPlaces E := by gcongr;exact Nat.le_succ _
      _=_ := by ring
  grw [hp,hrad,← pow_mul]
  exact ofReal_le_ofReal (pow_le_pow_right₀ (by linarith) he)

end New.Filling
