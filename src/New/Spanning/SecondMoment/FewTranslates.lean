-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
/-
Modified from the readable-edition source.
Upstream proof: Levent Alpöge. Readable edition: Copyright 2026 Anthropic, PBC.
Modifications and original contributions: Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
Source details and retained third-party credits: FILE_PROVENANCE_MANIFEST.tsv and ATTRIBUTION.md.
-/
import Lib.Shimura.Uniformisation.HolomorphicFamilies
import New.Spanning.SecondMoment.PositiveType

/-!
# Few translates fill

Let a finite group act unitarily on `T`, let `pr₀` be the projection onto a stable subspace `T₀`,
and let `B : S → T` be linear. Suppose that `pr₀ B` is almost an isometry from below in mean square
and that the second moment of the operators `B* s B` is nearly as small as Cauchy–Schwarz allows.
Then a few translates `s pr₀ B` span almost all of `T₀`. In this file `‖A‖`, written of a linear map
`A`, is its Hilbert–Schmidt norm.

* `New.hilbertSchmidtNorm`, `New.IsNearIsometry`: the Hilbert–Schmidt norm, and the first
  hypothesis.
* `New.isSpread_of_second_moment`: for any subspace `W` of `T₀`, the preimage of `W` under some
  translate `s pr₀ B` is small, in terms of the share of `W` in `T₀` (`New.IsSpread`).
* `New.IsSpread.exists_few_le_finrank_iSup_range`: a logarithm times `dim T₀ / dim S` translates
  span almost all of `T₀`.

## Relation to the literature

Rank bounds from second moments: Welch 1974. Greedy covering with a logarithmic loss: Wolsey, Greedy
algorithm for the submodular set covering problem, 1982.
-/

open Module LinearMap Finset

open scoped InnerProductSpace

namespace New

section HilbertSchmidt

open Complex

variable {S T T' : Type}
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
  [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
  [NormedAddCommGroup T'] [InnerProductSpace ℂ T'] [FiniteDimensional ℂ T']

/-- The values of a linear map on an orthonormal basis of the source, as one vector of a Hilbert
space. Its inner product is the Hilbert–Schmidt inner product of maps. -/
noncomputable def hilbertSchmidtVector : (S →ₗ[ℂ] T) →ₗ[ℂ] PiLp 2 fun _ : Fin (finrank ℂ S) ↦
  T where
  toFun A := WithLp.toLp 2 fun i ↦ A (stdOrthonormalBasis ℂ S i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The Hilbert–Schmidt norm of a linear map. -/
noncomputable def hilbertSchmidtNorm (A : S →ₗ[ℂ] T) : ℝ := ‖hilbertSchmidtVector A‖

omit [FiniteDimensional ℂ T] in
lemma hilbertSchmidtNorm_nonneg (A : S →ₗ[ℂ] T) : 0 ≤ hilbertSchmidtNorm A := norm_nonneg _

/-- The inner product of `hilbertSchmidtVector A` and `hilbertSchmidtVector B`, the vectors of the
values of `A` and `B` on an orthonormal basis, is the trace of `A* B`: the Hilbert–Schmidt inner
product. -/
lemma inner_hilbertSchmidtVector (A B : S →ₗ[ℂ] T) :
    ⟪hilbertSchmidtVector A, hilbertSchmidtVector B⟫_ℂ = trace ℂ S (A.adjoint ∘ₗ B) := by
  rw [trace_eq_sum_inner _ (stdOrthonormalBasis ℂ S), PiLp.inner_apply]
  exact sum_congr rfl fun i _ ↦ (adjoint_inner_right A _ _).symm

lemma hilbertSchmidtNorm_sq_eq_trace (A : S →ₗ[ℂ] T) :
    ((hilbertSchmidtNorm A ^ 2 : ℝ) : ℂ) = trace ℂ S (A.adjoint ∘ₗ A) := by
  simp [← inner_hilbertSchmidtVector, hilbertSchmidtNorm, inner_self_eq_norm_sq_to_K]

/-- The squared Hilbert–Schmidt norm of `A` is the sum of `‖A (b i)‖ ^ 2` over the vectors `b i` of
any orthonormal basis `b` of `S`. -/
lemma hilbertSchmidtNorm_sq_eq_sum {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℂ S)
    (A : S →ₗ[ℂ] T) :
    hilbertSchmidtNorm A ^ 2 = ∑ i : ι, ‖A (b i)‖ ^ 2 := by
  apply ofReal_injective
  rw [hilbertSchmidtNorm_sq_eq_trace, trace_eq_sum_inner _ b, ofReal_sum]
  simp [inner_self_eq_norm_sq_to_K, adjoint_inner_right]

/-- The squared Hilbert–Schmidt norm is the sum of the squared moduli of the matrix entries. -/
lemma hilbertSchmidtNorm_sq_eq_sum_entries {ι κ : Type} [Fintype ι] [Fintype κ]
    (b : OrthonormalBasis ι ℂ S) (c : OrthonormalBasis κ ℂ T) (A : S →ₗ[ℂ] T) :
    hilbertSchmidtNorm A ^ 2 = ∑ j : κ, ∑ i : ι, ‖⟪A (b i), c j⟫_ℂ‖ ^ 2 := by
  rw [hilbertSchmidtNorm_sq_eq_sum b, sum_comm]
  exact sum_congr rfl fun i _ ↦ (c.sum_sq_norm_inner_left _).symm

lemma hilbertSchmidtNorm_adjoint (A : S →ₗ[ℂ] T) :
    hilbertSchmidtNorm A.adjoint = hilbertSchmidtNorm A := by
  rw [← sq_eq_sq₀ (hilbertSchmidtNorm_nonneg _) (hilbertSchmidtNorm_nonneg _), ← ofReal_inj,
    hilbertSchmidtNorm_sq_eq_trace,
    hilbertSchmidtNorm_sq_eq_trace, adjoint_adjoint, trace_comp_comm']

/-- If `‖A x‖ ≤ ‖B x‖` for all `x`, then the Hilbert–Schmidt norm of `A` is at most that of `B`. -/
lemma hilbertSchmidtNorm_le_of_norm_le {A : S →ₗ[ℂ] T} {B : S →ₗ[ℂ] T'}
    (h_le : ∀ x : S, ‖A x‖ ≤ ‖B x‖) :
    hilbertSchmidtNorm A ≤ hilbertSchmidtNorm B := by
  rw [← sq_le_sq₀ (hilbertSchmidtNorm_nonneg _) (hilbertSchmidtNorm_nonneg _),
    hilbertSchmidtNorm_sq_eq_sum (stdOrthonormalBasis ℂ S),
      hilbertSchmidtNorm_sq_eq_sum (stdOrthonormalBasis ℂ S)]
  exact sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (h_le _) 2

/-- The orthogonal projection onto a subspace, as the linear map under `starProjection`. -/
noncomputable def orthoProj (U : Submodule ℂ S) : S →ₗ[ℂ] S := U.starProjection

lemma adjoint_orthoProj (U : Submodule ℂ S) : (orthoProj U).adjoint = orthoProj U :=
  U.starProjection_isSymmetric.adjoint_eq

lemma orthoProj_comp_self (U : Submodule ℂ S) : orthoProj U ∘ₗ orthoProj U = orthoProj U :=
  LinearMap.ext fun x ↦ Submodule.starProjection_eq_self_iff.2 (U.starProjection_apply_mem x)

/-- The squared Hilbert–Schmidt norm of the orthogonal projection onto `U` is `dim U`. -/
lemma hilbertSchmidtNorm_orthoProj_sq (U : Submodule ℂ S) :
    hilbertSchmidtNorm (orthoProj U) ^ 2 = finrank ℂ U := by
  have h_proj : IsProj U (orthoProj U) :=
    ⟨U.starProjection_apply_mem, fun _ ↦ Submodule.starProjection_eq_self_iff.2⟩
  apply ofReal_injective
  rw [hilbertSchmidtNorm_sq_eq_trace, adjoint_orthoProj, orthoProj_comp_self, h_proj.trace,
    ofReal_natCast]

lemma hilbertSchmidtNorm_comp_orthoProj_le (A : S →ₗ[ℂ] T) (U : Submodule ℂ S) :
    hilbertSchmidtNorm (A ∘ₗ orthoProj U) ≤ hilbertSchmidtNorm A := by
  rw [← hilbertSchmidtNorm_adjoint (A ∘ₗ orthoProj U), ← hilbertSchmidtNorm_adjoint A, adjoint_comp,
    adjoint_orthoProj]
  exact hilbertSchmidtNorm_le_of_norm_le fun x ↦ U.norm_starProjection_apply_le (A.adjoint x)

/-- The squared Hilbert–Schmidt norm of `pr_W A` is the real part of the inner product of
`pr_W` with `A A*`, where `hilbertSchmidtVector` carries the Hilbert–Schmidt inner product of
maps. -/
lemma hilbertSchmidtNorm_orthoProj_comp_sq (W : Submodule ℂ T) (A : S →ₗ[ℂ] T) :
    hilbertSchmidtNorm (orthoProj W ∘ₗ A) ^ 2 = re ⟪hilbertSchmidtVector (orthoProj W),
      hilbertSchmidtVector (A ∘ₗ A.adjoint)⟫_ℂ := by
  set p : T →ₗ[ℂ] T := orthoProj W
  have h_adjoint : (p ∘ₗ A).adjoint ∘ₗ (p ∘ₗ A) = A.adjoint ∘ₗ p ∘ₗ A := by
    rw [adjoint_comp, adjoint_orthoProj, comp_assoc, ← comp_assoc A p, orthoProj_comp_self]
  rw [inner_hilbertSchmidtVector, adjoint_orthoProj, ← comp_assoc, trace_comp_comm', ← h_adjoint,
    ← hilbertSchmidtNorm_sq_eq_trace, ofReal_re]

/-- `A` is almost an isometry from below in mean square, with the error `ε`: on every subspace `U`
its squared Hilbert–Schmidt norm `‖A pr_U‖²` is at least `dim U - ε dim S`. -/
def IsNearIsometry (A : S →ₗ[ℂ] T) (ε : ℝ) : Prop :=
  ∀ U : Submodule ℂ S, finrank ℂ U - ε * finrank ℂ S ≤ hilbertSchmidtNorm (A ∘ₗ orthoProj U) ^ 2

/-- If the squared Hilbert–Schmidt norm of `A* A - 1` is at most `ε² dim S`, then
`IsNearIsometry A ε`: on every subspace `U` the squared Hilbert–Schmidt norm of `A` is at least
`dim U - ε dim S`. -/
lemma isNearIsometry_of_hilbertSchmidtNorm_le {A : S →ₗ[ℂ] T} {ε : ℝ} (hε : 0 ≤ ε)
    (h_defect : hilbertSchmidtNorm (A.adjoint ∘ₗ A - 1) ^ 2 ≤ ε ^ 2 * finrank ℂ S) :
      IsNearIsometry A ε := by
  intro U
  set p : S →ₗ[ℂ] S := orthoProj U
  have h_norm : hilbertSchmidtNorm (A ∘ₗ p) ^ 2 = re ⟪hilbertSchmidtVector p,
    hilbertSchmidtVector (A.adjoint ∘ₗ A)⟫_ℂ := by
    rw [← hilbertSchmidtNorm_adjoint, adjoint_comp, adjoint_orthoProj,
      hilbertSchmidtNorm_orthoProj_comp_sq,
      adjoint_adjoint]
  have h_dim : (finrank ℂ U : ℝ) = re ⟪hilbertSchmidtVector p,
    hilbertSchmidtVector (1 : S →ₗ[ℂ] S)⟫_ℂ := by
    simpa [hilbertSchmidtNorm_orthoProj_sq, End.one_eq_id] using
      hilbertSchmidtNorm_orthoProj_comp_sq U (1 : S →ₗ[ℂ] S)
  have h_diff : hilbertSchmidtNorm (A ∘ₗ p) ^ 2 - finrank ℂ U =
      re ⟪hilbertSchmidtVector p, hilbertSchmidtVector (A.adjoint ∘ₗ A - 1)⟫_ℂ := by
    rw [map_sub, inner_sub_right, sub_re, h_norm, h_dim]
  have h_bound : hilbertSchmidtNorm p * hilbertSchmidtNorm (A.adjoint ∘ₗ A - 1) ≤ ε * finrank ℂ
    S := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    calc (hilbertSchmidtNorm p * hilbertSchmidtNorm (A.adjoint ∘ₗ A - 1)) ^ 2
        ≤ finrank ℂ S * (ε ^ 2 * finrank ℂ S) := by
          rw [mul_pow, hilbertSchmidtNorm_orthoProj_sq]
          gcongr
          exact U.finrank_le
      _ = (ε * finrank ℂ S) ^ 2 := by ring
  have h_cs : |re ⟪hilbertSchmidtVector p,
    hilbertSchmidtVector (A.adjoint ∘ₗ A - 1)⟫_ℂ| ≤ ε * finrank ℂ S :=
    (abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans h_bound)
  linarith [(abs_le.1 h_cs).1]

omit [FiniteDimensional ℂ T] in
/-- A near isometry with the error `ε` is one with any larger error. -/
lemma IsNearIsometry.mono {A : S →ₗ[ℂ] T} {ε ε' : ℝ} (hA : IsNearIsometry A ε) (h_le : ε ≤ ε') :
    IsNearIsometry A ε' :=
  fun U ↦ le_trans (by gcongr) (hA U)


omit [FiniteDimensional ℂ T] in
/-- An orthogonal projection `pr` splits `y` orthogonally: `‖y‖² = ‖pr y‖² + ‖(1 - pr) y‖²`. -/
lemma norm_sq_eq_add_of_isSymmetricProjection {pr : T →ₗ[ℂ] T} (hpr : pr.IsSymmetricProjection)
    (y : T) : ‖y‖ ^ 2 = ‖pr y‖ ^ 2 + ‖(1 - pr) y‖ ^ 2 := by
  have h_orth : ⟪pr y, (1 - pr) y⟫_ℂ = 0 := by
    rw [hpr.isSymmetric, ← End.mul_apply, hpr.isIdempotentElem.mul_one_sub_self,
      LinearMap.zero_apply, inner_zero_right]
  simpa [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h_orth

/-- For an orthogonal projection `p` and any `q`: in squared Hilbert–Schmidt norm, the part
`(1 - p q) A` that `p q` misses is at most the sum of the parts that `p` and `q` miss. -/
lemma hilbertSchmidtNorm_one_sub_mul_comp_sq_le {p : T →ₗ[ℂ] T} (hp : p.IsSymmetricProjection)
    (q : T →ₗ[ℂ] T) (A : S →ₗ[ℂ] T) : hilbertSchmidtNorm ((1 - p * q) ∘ₗ A) ^ 2 ≤
      hilbertSchmidtNorm ((1 - p) ∘ₗ A) ^ 2 + hilbertSchmidtNorm ((1 - q) ∘ₗ A) ^ 2 := by
  simp only [hilbertSchmidtNorm_sq_eq_sum (stdOrthonormalBasis ℂ S), ← sum_add_distrib, comp_apply]
  refine sum_le_sum fun i _ ↦ ?_
  -- The inequality holds for the value `y` of `A` at each basis vector.
  generalize A (stdOrthonormalBasis ℂ S i) = y
  -- Split `1 - p q` into the orthogonal parts `p (1 - q)` and `1 - p`.
  have h_range : p * (1 - p * q) = p * (1 - q) := by
    simp [mul_sub, ← mul_assoc, hp.isIdempotentElem.eq]
  have h_ker : (1 - p) * (1 - p * q) = 1 - p := by
    simp [mul_sub, ← mul_assoc, hp.isIdempotentElem.one_sub_mul_self]
  have h_split : ‖(1 - p * q) y‖ ^ 2 = ‖p ((1 - q) y)‖ ^ 2 + ‖(1 - p) y‖ ^ 2 := by
    rw [norm_sq_eq_add_of_isSymmetricProjection hp, ← End.mul_apply, ← End.mul_apply (1 - p),
      h_range, h_ker, End.mul_apply]
  have h_contract : ‖p ((1 - q) y)‖ ^ 2 ≤ ‖(1 - q) y‖ ^ 2 := by
    linarith [norm_sq_eq_add_of_isSymmetricProjection hp ((1 - q) y),
      sq_nonneg ‖(1 - p) ((1 - q) y)‖]
  linarith

/-- Let `IsNearIsometry A ε`: `dim U - ε dim S ≤ ‖A pr_U‖²` in Hilbert–Schmidt norm for all
subspaces `U`. If an orthogonal projection `pr` misses at most `δ dim S` of the squared norm of
`A`, then `IsNearIsometry (pr A) (ε + δ)`. -/
lemma IsNearIsometry.proj_comp {A : S →ₗ[ℂ] T} {ε δ : ℝ} (hA : IsNearIsometry A ε)
    {pr : T →ₗ[ℂ] T} (hpr : pr.IsSymmetricProjection)
    (h_rest : hilbertSchmidtNorm ((1 - pr) ∘ₗ A) ^ 2 ≤ δ * finrank ℂ S) :
    IsNearIsometry (pr ∘ₗ A) (ε + δ) := by
  intro U
  have h_split : hilbertSchmidtNorm (A ∘ₗ orthoProj U) ^ 2 = hilbertSchmidtNorm
    ((pr ∘ₗ A) ∘ₗ orthoProj U) ^ 2 +
      hilbertSchmidtNorm (((1 - pr) ∘ₗ A) ∘ₗ orthoProj U) ^ 2 := by
    simp only [hilbertSchmidtNorm_sq_eq_sum (stdOrthonormalBasis ℂ S), ← sum_add_distrib,
      comp_apply]
    exact sum_congr rfl fun i _ ↦ norm_sq_eq_add_of_isSymmetricProjection hpr _
  have h_cut : hilbertSchmidtNorm (((1 - pr) ∘ₗ A) ∘ₗ orthoProj U) ^ 2 ≤ hilbertSchmidtNorm
    ((1 - pr) ∘ₗ A) ^ 2 :=
    pow_le_pow_left₀ (hilbertSchmidtNorm_nonneg _) (hilbertSchmidtNorm_comp_orthoProj_le _ U) 2
  linarith [hA U]

variable {Γ : Type} [Group Γ] {ρ : Representation ℂ Γ T}

lemma adjoint_rep_of_unitary (hρ : ∀ (s : Γ) (x y : T), ⟪ρ s x, ρ s y⟫_ℂ = ⟪x, y⟫_ℂ) (s : Γ) :
    (ρ s).adjoint = ρ s⁻¹ := by
  refine ((eq_adjoint_iff _ _).2 fun x y ↦ ?_).symm
  rw [← hρ s, ρ.self_inv_apply]

/-- Let `ρ` be a unitary representation of `Γ` on `T`. The vector `hilbertSchmidtVector X` lists the
values of a map `X` on an orthonormal basis, so `⟪hilbertSchmidtVector X, hilbertSchmidtVector Y⟫`
is the Hilbert–Schmidt inner product `tr (X* Y)`. This product of `s B B* s⁻¹` and `t B B* t⁻¹` is
the squared Hilbert–Schmidt norm of `B* s⁻¹ t B`. So `s ↦ ‖B* s B‖²` has positive type in this
norm. -/
lemma inner_hilbertSchmidtVector_translate (hρ : ∀ (s : Γ) (x y : T), ⟪ρ s x, ρ s y⟫_ℂ = ⟪x, y⟫_ℂ)
    (B : S →ₗ[ℂ] T) (s t : Γ) :
    ⟪hilbertSchmidtVector ((ρ s ∘ₗ B) ∘ₗ (ρ s ∘ₗ B).adjoint),
      hilbertSchmidtVector ((ρ t ∘ₗ B) ∘ₗ (ρ t ∘ₗ B).adjoint)⟫_ℂ =
      (hilbertSchmidtNorm (B.adjoint ∘ₗ ρ (s⁻¹ * t) ∘ₗ B) ^ 2 : ℝ) := by
  set X : S →ₗ[ℂ] T := ρ s ∘ₗ B with hX
  set Y : S →ₗ[ℂ] T := ρ t ∘ₗ B with hY
  have h_factor : B.adjoint ∘ₗ ρ (s⁻¹ * t) ∘ₗ B = X.adjoint ∘ₗ Y := by
    simp [hX, hY, adjoint_comp, adjoint_rep_of_unitary hρ, End.mul_eq_comp, comp_assoc]
  rw [h_factor, hilbertSchmidtNorm_sq_eq_trace, inner_hilbertSchmidtVector]
  calc trace ℂ T ((X ∘ₗ X.adjoint).adjoint ∘ₗ Y ∘ₗ Y.adjoint)
      = trace ℂ T (((X ∘ₗ X.adjoint) ∘ₗ Y) ∘ₗ Y.adjoint) := by
        rw [adjoint_comp, adjoint_adjoint, comp_assoc _ Y]
    _ = trace ℂ S (Y.adjoint ∘ₗ (X ∘ₗ X.adjoint) ∘ₗ Y) := trace_comp_comm' _ _
    _ = trace ℂ S ((X.adjoint ∘ₗ Y).adjoint ∘ₗ X.adjoint ∘ₗ Y) := by
        simp only [adjoint_comp, adjoint_adjoint, comp_assoc]

/-! Uncentered spreading (`sq_sum_hilbertSchmidtNorm_orthoProj_comp_le`,
`isSpread_of_second_moment`, `IsSpread.exists_codim_le`, `IsSpread.exists_codim_le_max`,
`IsSpread.exists_few_le_finrank_iSup_range`) physically deleted and superseded by
`Portfolio.SPADESHS` (`centered_projection_variance_bound`,
`isCenteredSpread_of_second_moment`, `IsCenteredSpread.exists_few_theoremB_100_99`). -/

end HilbertSchmidt

section FewTranslates

open Submodule Real

variable {Θ V W : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]

/-- The images of a subspace `C` under `#t` maps span at most `#t dim C` dimensions. -/
lemma finrank_biSup_map_le (B : Θ → V →ₗ[ℂ] W) (t : Finset Θ) (C : Submodule ℂ V) :
    finrank ℂ ↥(⨆ s ∈ t, C.map (B s)) ≤ #t * finrank ℂ C := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert s t hs ih =>
    rw [t.iSup_insert, card_insert_of_notMem hs]
    calc finrank ℂ ↥(C.map (B s) ⊔ ⨆ s ∈ t, C.map (B s))
        ≤ finrank ℂ (C.map (B s)) + finrank ℂ ↥(⨆ s ∈ t, C.map (B s)) :=
          finrank_add_le_finrank_add_finrank _ _
      _ ≤ finrank ℂ C + #t * finrank ℂ C := add_le_add (finrank_map_le (B s) C) ih
      _ = (#t + 1) * finrank ℂ C := by ring

/-- Restricting finitely many maps to a subspace `U` lowers the dimension of the span of their
images by at most the codimension of `U` for each map. -/
lemma finrank_biSup_range_le (B : Θ → V →ₗ[ℂ] W) (t : Finset Θ) (U : Submodule ℂ V) :
    finrank ℂ ↥(⨆ s ∈ t, (B s).range) ≤
      finrank ℂ ↥(⨆ s ∈ t, U.map (B s)) + #t * (finrank ℂ V - finrank ℂ U : ℝ) := by
  obtain ⟨C, hC⟩ : ∃ C : Submodule ℂ V, IsCompl U C := U.exists_isCompl
  have h_dim : (finrank ℂ V - finrank ℂ U : ℝ) = finrank ℂ C := by
    rw [← finrank_add_eq_of_isCompl hC, Nat.cast_add, add_sub_cancel_left]
  have h_split : ⨆ s ∈ t, (B s).range = (⨆ s ∈ t, U.map (B s)) ⊔ ⨆ s ∈ t, C.map (B s) := by
    simp only [← iSup_sup_eq, ← Submodule.map_sup, hC.sup_eq_top, Submodule.map_top]
  rw [h_dim, h_split]
  exact_mod_cast (finrank_add_le_finrank_add_finrank _ _).trans
    (add_le_add_right (finrank_biSup_map_le B t C) _)

end FewTranslates

end New
