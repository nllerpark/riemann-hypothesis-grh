-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
/-
Modified from the readable-edition source.
Upstream proof: Levent Alpöge. Readable edition: Copyright 2026 Anthropic, PBC.
Modifications and original contributions: Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
Source details and retained third-party credits: FILE_PROVENANCE_MANIFEST.tsv and ATTRIBUTION.md.
-/
import New.Determinant.AuxiliaryForms.RegularParameters
import New.Spanning.MainTerm.BadTypes
import New.Spanning.Multiplicities.EqualMultiplicities
import New.Spanning.Unfolding.Moments
import New.Spanning.Unfolding.SeriesPeriod
import Portfolio.SPADESHS

/-!
# The dimension of the target and one good translate of the Poincaré map

For admissible data `D`, the finite group `Ḡ = D.chosenGL` acts on the forms on `Y₀`, and `e₀`
projects them onto the target `D.targetForms`, the good forms, of dimension `D.targetDim`. The
source `D.SourceForm` is the space of the forms that the Poincaré map `P = D.poincare` sends to
forms on `Y₀`. This file supplies the hypotheses of the lemma on one translate,
`New.isSpread_of_second_moment`, for `P` and draws its conclusion. The spanning theorem itself,
`New.Data.enough_forms`, is deduced in `New.Reduction.ShortAndEnough`.

## Main definitions and results

* `New.Data.targetDim_le_card_mul_besselDegree_mul_mass`: the target has dimension at most
  `#Ḡ · deg · mass_r`. It is counted on the definite space `D.spaceW D.m`, where the level is free.
* `New.Data.hasAmplitudeBlocks_scaledPoincare`: the blocks of `P* s P`, once `P` is scaled
  (`New.Data.scaledPoincare`).
* `New.Data.bad_types_rare`: `e₀` is a product of two central idempotents, one for each level prime,
  and their complements have a small coefficient at `1`.
* `New.Data.isNearIsometry_e₀_comp_scaledPoincare`,
  `New.Data.targetDim_mul_sum_hilbertSchmidtNorm_sq_le`: the two hypotheses of the lemma on one
  translate.
* `New.Data.isSpread_goodPoincare`: for every space of target forms, with share `α` of the
  dimension, some translate `s e₀ P` has a preimage of dimension at most about `(1 + α) / 2` times
  the dimension of the source.

Notions from other files:
* `New.Data.filling`: the data `New.Filling` attached to `D`: the level `N`, the two level primes
  with their chosen places, and Bessel systems chosen from `New.Data.exists_besselSystem`.
* `New.Filling.besselDegree`: the product `deg` of the formal degrees at the infinite places.
* `New.mass`: the mass `mass_r` of the genus of the standard lattice of rank `r`.
* `New.Data.paramW`: twice the parameter `New.Data.targetParameter`, indexed by the basis of `Y₀`.
* `New.Data.RowIndex`: the index set of the basis of `Y₀`.

## Relation to the literature

For every space `F` of target forms, with share `α` of the dimension, some translate `s e₀ P` has
rank modulo `F` at least nearly `(1 - α) / 2` times the dimension of the source. Spanning by
Poincaré series and the link between least second moment and tight frames are known in the
literature. Related work: Petersson, Über die Entwicklungskoeffizienten der automorphen Formen,
1932; Benedetto–Fickus, Finite normalized tight frames, 2003; Muić, Spectral decomposition of
compactly supported Poincaré series and existence of cusp forms, 2010.
-/

namespace New.Data

variable {P : Parameters} (D : Data P)

/-! ## The dimension of the target -/

section TargetDimension

/-- At every infinite place `v`, the parameter `D.paramW v` decreases along the numbering
`D.basisNumber` of the basis of `Y₀`: exactly `D.basisNumber i` of its entries exceed the entry at
`i` (`decreasingPosition` is the number of larger entries). -/
lemma decreasingPosition_paramW (v : D.Φ) (i : D.RowIndex) :
    decreasingPosition (D.paramW v) i = D.basisNumber i :=
  D.card_filter_basisNumber (q := fun j : D.RowIndex ↦ D.paramW v i < D.paramW v j) 0
    (D.basisNumber i) (by simp [paramW_lt_iff]) (by simp)

/-- The forms of principal level on the definite space `D.spaceW D.m`, where the level is free, have
dimension `#Ḡ · mass_r` times the product over the infinite places of the formal degrees of the
parameter `D.paramW v` for the definite signs. Here `Ḡ = D.chosenGL` and `mass_r = mass D.E D.r`. -/
lemma finrank_principalForms_spaceW :
    (Module.finrank ℂ (D.principalForms (D.spaceW D.m)) : ℝ) =
      Nat.card D.chosenGL * mass D.E D.r * ∏ v : D.Φ, (toHCParam 1 (D.paramW v)).formalDegree := by
  -- These are algebraic forms of a free level, so their dimension is the class number times the
  -- dimension of the weight `(κ, e)`, which is the product of the compact formal degrees.
  obtain ⟨κ, e, h_wt⟩ := Exchange.exists_isHCParam_of_hasGap D.hasGap_signsY_paramW
  have h_free (g : Gf D.E D.RowIndex) :
      classAut (stdSpace D.E D.RowIndex).embFin.range D.chosenLevel g = ⊥ :=
    D.classAut_eq_bot_of_le_chosenLevel le_rfl D.nat_le_of_hasLogBound g
  -- the level has index `Nat.card D.chosenGL` in the maximal one, whose class sum is the mass
  have h_classes :
      classSum (stdSpace D.E D.RowIndex).embFin.range D.chosenLevel 1 =
        (Nat.card D.chosenGL * mass D.E D.r : ℝ) := by
    rw [classSum_one_of_le levelOf_le_stdLevel, relIndex_levelOf, classSum_stdRatPoints_eq_mass,
      Subgroup.index_bot, card_rowIndex]
  calc (Module.finrank ℂ (D.principalForms (D.spaceW D.m)) : ℝ)
      = Module.finrank ℂ (levelSpace (algFormRep (n := D.RowIndex) κ e) D.chosenLevel) :=
        mod_cast (Space.algFormEquiv _ h_wt _).finrank_eq.symm
    _ = _ := by
      rw [finrank_levelSpace_smoothFormRep h_free, Nat.cast_mul, card_classes_eq_classSum h_free,
        h_classes, Module.finrank_pi, ← h_wt.prod_formalDegree]

/-- **Dimension of the target.** For admissible data `D`, the dimension `D.targetDim` of the space
of good forms on `Y₀` is at most `#Ḡ · deg · mass_r`. -/
theorem targetDim_le_card_mul_besselDegree_mul_mass :
    D.targetDim ≤ Nat.card D.chosenGL * D.filling.besselDegree * mass D.E D.r := by
  -- The target has the dimension of the good forms on `D.spaceW D.m`, which are among the forms
  -- of principal level there.
  obtain ⟨κ, e, h_wt⟩ := Exchange.exists_isHCParam_of_hasGap D.hasGap_signsY_paramW
  -- both degrees are given by Weyl's dimension formula
  have h_deg : ∏ v, (toHCParam 1 (D.paramW v)).formalDegree = D.filling.besselDegree := by
    simp [Filling.besselDegree, (D.filling_fits.isDiscreteSeriesBessel _).deg_eq,
      Orbital.harish_chandra_degree_and_orbital, h_wt.hasGap]
  calc (D.targetDim : ℝ)
      = Module.finrank ℂ (D.goodForms (D.spaceW D.m)) :=
        mod_cast D.targetDim_eq_finrank_goodForms_spaceW ⟨D.m, D.nat_le_of_hasLogBound, le_rfl⟩
    _ ≤ Module.finrank ℂ (D.principalForms (D.spaceW D.m)) := mod_cast Submodule.finrank_le _
    _ = Nat.card D.chosenGL * D.filling.besselDegree * mass D.E D.r := by
      rw [D.finrank_principalForms_spaceW, h_deg, mul_right_comm]

end TargetDimension

/-! ## One translate of the Poincaré map -/

section Spreading

open Module Submodule Filling Fintype

/-- The map `#Ḡ · e₀ s P` from all source forms to the target forms. Here `Ḡ = D.chosenGL`, the map
`P = D.poincare` is the unscaled Poincaré map and `e₀ = D.e₀` projects onto the good forms. As `e₀`
is central, it is the translate by `s` of `#Ḡ · e₀ P`. -/
noncomputable def goodPoincare (s : D.chosenGL) : D.SourceForm →ₗ[ℂ] D.targetForms :=
  D.goodProjTranslate s ∘ₗ D.poincare

/-- The action of the finite group `Ḡ` on the forms of principal level, with the chosen places
sorted by the level prime below them. -/
noncomputable def levelRepresentation :
    Representation ℂ D.filling.ResidueGL (D.principalForms (D.spaceY 0)) :=
  .comp (D.principalRep (D.spaceY 0)) (.mk' Sigma.uncurry fun _ _ ↦ rfl)

/-- The representation `D.levelRepresentation` sends an element `s` of `D.filling.ResidueGL`, the
finite group with the chosen places sorted by the level prime below them, to the action under
`D.principalRep (D.spaceY 0)` of its uncurried form `Sigma.uncurry s`. -/
lemma levelRepresentation_apply (s : D.filling.ResidueGL) :
    D.levelRepresentation s = D.principalRep (D.spaceY 0) (Sigma.uncurry s) :=
  rfl

/-- The representation `D.levelRepresentation` is unitary. -/
lemma inner_levelRepresentation (s : D.filling.ResidueGL) (x y : D.principalForms (D.spaceY 0)) :
    inner ℂ (D.levelRepresentation s x) (D.levelRepresentation s y) = inner ℂ x y :=
  Space.inner_formRep ..

/-- The factor `(vol J · ν) ^ (-1/2)` that makes the Poincaré map almost an isometry. Here `J` is
the principal level and `ν` the covolume of its unipotent points. -/
noncomputable def poincareScale : ℝ :=
  √(MeasureTheory.volume.real D.filling.stdPrincipalLevel.carrier * D.filling.unipotentCovolume)⁻¹

/-- The scale of the Poincaré map is positive, as the principal level has positive volume. -/
lemma poincareScale_pos : 0 < D.poincareScale :=
  Real.sqrt_pos.2 (inv_pos.2
    (mul_pos (measureReal_pos_of_isLevel (K := D.chosenLevel)) D.filling.unipotentCovolume_pos))

/-- The Poincaré map times `D.poincareScale`, in the coordinates `D.sourceFormCoords` of the source
forms, whose standard inner product serves as the inner product of the source. -/
noncomputable def scaledPoincare :
    EuclideanSpace ℂ (D.filling.Classes × D.filling.BesselCoord) →ₗ[ℂ]
      D.principalForms (D.spaceY 0) :=
  (D.poincareScale : ℂ) • D.poincare ∘ₗ D.sourceFormCoords.symm.toLinearMap

/-- **Unfolding.** Let `S = D.filling` and let `P = D.scaledPoincare` be the scaled Poincaré map.
Let `s` lie in `S.ResidueGL`, the product of the general linear groups over the residue fields at
the chosen places above each of the two level primes. For classes `c, c'` and Bessel coordinates
`i, j`, with basis vectors `e` of the source, `⟪s P e_(c', j), P e_(c, i)⟫ = ν⁻¹ ∑_γ A_γ(i, j)`. The
sum is over the rational `γ` such that `h_c⁻¹ γ h_c'` is integral with reduction `s` (`S.termsOver`,
where `h_c = S.classRep c`). The amplitude `A_γ = S.amplitude .full c c' γ` is an integral over the
infinite places of `W(y) ⊗ W(γ⁻¹ y)^*` against cutoffs, where `.full` selects the Bessel function
`W` itself and not its cut. The explicit number `ν = S.unipotentCovolume` is the covolume, the same
for all `c`, of the group `S.classUnipotent c` of rational unipotent points in the real unipotent
group. -/
theorem hasAmplitudeBlocks_scaledPoincare :
    D.filling.HasAmplitudeBlocks D.levelRepresentation D.scaledPoincare := by
  have h_series :
      D.poincare ∘ₗ D.sourceFormCoords.symm.toLinearMap = D.filling_fits.poincareMap := by
    rw [D.poincare_eq_poincareMap_comp]
    exact LinearMap.ext fun φ ↦
      congrArg D.filling_fits.poincareMap (D.sourceFormCoords.apply_symm_apply φ)
  rw [scaledPoincare, h_series]
  exact hasAmplitudeBlocks_smul_of_inner_eq (measureReal_pos_of_isLevel (K := D.chosenLevel))
    fun _ ⟨c, i⟩ ⟨c', i'⟩ ↦ D.filling_fits.petersson_poincare c c' i i'
      (reduceFamily_liftResidue (w := D.chosenPlace) _)

open scoped Classical in
/-- The idempotent `e_{p_i}` for the level prime `p_i = D.levelPrime i`: the sum of the
`⊗_w e_{c_w}` over the tuples `c` of allowed polynomials of degree `r` at the chosen places above
`p_i` that have a primitive member. -/
noncomputable def goodIdempotentAbove (i : Fin 2) :
    MonoidAlgebra ℂ (∀ w : D.filling.chosenPlaces i, GL D.RowIndex (ResField w.val)) :=
  ∑ c ∈ goodTuples (P.q₂ D.towerExp) (card D.RowIndex),
    tupleIdem (k := fun w : D.filling.chosenPlaces i ↦ ResField w.val) D.RowIndex c

/-- The element `e_{p_i} = D.goodIdempotentAbove i` is a central idempotent of the group algebra at
the level prime `p_i`. -/
lemma isCentralProj_goodIdempotentAbove (i : Fin 2) : IsCentralProj (D.goodIdempotentAbove i) := by
  classical
  exact isCentralProj_sum_tupleIdem

open MonoidAlgebra Representation in
private theorem goodTensor_eq_on_space {σ : D.RowIndex → ℤˣ} (V : Space D.E D.RowIndex σ) :
    Representation.asAlgebraHom ((D.principalRep V).comp (.mk' Sigma.uncurry fun _ _ ↦ rfl) : Representation ℂ D.filling.ResidueGL (D.principalForms V)) (piTensorElem D.goodIdempotentAbove) =
      (D.principalRep V).asAlgebraHom D.e₀ := by
  classical
  have : Fintype D.chosenGL := .ofFinite D.chosenGL
  -- Both coefficients are the sum over the families of the products over all chosen places.
  have h_tensor (s : D.filling.ResidueGL) : (piTensorElem D.goodIdempotentAbove).coeff s =
      ∑ c ∈ piFinset fun _ : Fin 2 ↦ goodTuples (P.q₂ D.towerExp) (card D.RowIndex),
        ∏ i : Fin 2, ∏ w : D.filling.chosenPlaces i,
          (labelIdem D.RowIndex (c i w)).coeff (s i w) := by
    simp [goodIdempotentAbove, tupleIdem, Finset.prod_univ_sum]
  have h_proj (t : D.chosenGL) : D.e₀.coeff t =
      ∑ c ∈ piFinset fun _ : Fin 2 ↦ goodTuples (P.q₂ D.towerExp) (card D.RowIndex),
        ∏ i : Fin 2, ∏ w : D.ChosenPlace i,
          (labelIdem D.RowIndex (c i w)).coeff (t ⟨i, w⟩) := by
    simp [e₀, goodTupleFamilies, tupleIdem, Fintype.prod_sigma, Sigma.uncurry]
  simp_rw [asAlgebraHom_eq_sum]
  refine Fintype.sum_equiv (κ := D.chosenGL) (Equiv.piCurry _).symm _ _ fun s ↦ ?_
  rw [h_tensor, h_proj]
  rfl -- the definition of `Sigma.uncurry`


/-- The tensor product of the two idempotents `D.goodIdempotentAbove i` acts through
`D.levelRepresentation` as the projector `D.e₀` onto the good forms. -/
lemma levelRepresentation_goodIdempotentAbove_eq :
    D.levelRepresentation.asAlgebraHom (piTensorElem D.goodIdempotentAbove) =
      (D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀ :=
  D.goodTensor_eq_on_space (D.spaceY 0)

/-- The share of the bad types, those that the idempotent `e_{p_i} = D.goodIdempotentAbove i` kills,
is small at the level prime `p_i = D.levelPrime i`: the coefficient of `1 - e_{p_i}` at the identity
has real part at most `b⁻⁸ / 2`, where `b = D.b` is the weight at the places `D.bPlaces`. -/
lemma re_coeff_one_sub_goodIdempotentAbove_le (i : Fin 2) :
    ((1 - D.goodIdempotentAbove i).coeff 1).re ≤ (D.b ^ 8)⁻¹ / 2 := by
  classical
  -- The share of the bad types is at most `f ε + b⁻⁹`, with `ε = (1 + q₂ + 2 r) / p_i`.
  have h_small : D.f * ((1 + P.q₂ D.towerExp + 2 * card D.RowIndex) / D.levelPrime i) +
      Real.exp (-(9 * D.logB)) ≤ (D.b ^ 8)⁻¹ / 2 := D.le_of_hasLogBound
  have h_one_lt_card : 1 < card D.RowIndex := D.nat_lt_of_hasLogBound
  have h_card_lt_prime : card D.RowIndex < D.levelPrime i := D.nat_lt_of_hasLogBound
  have h_ratio_le_one : (1 + P.q₂ D.towerExp + 2 * card D.RowIndex : ℝ) / D.levelPrime i ≤ 1 :=
    D.le_of_hasLogBound
  have h_le_f : 2 * card D.RowIndex *
      (2 * (card D.RowIndex * Real.log (D.levelPrime i)) + 1) * (9 * D.logB) ≤ (D.f : ℝ) :=
    D.le_of_hasLogBound
  exact (re_coeff_one_sub_sum_tupleIdem_le (q := D.levelPrime i) _ (9 * D.logB)
    (card_resField_eq_levelPrime _ i) rfl
    (card_chosenPlaces _ i) h_one_lt_card h_card_lt_prime h_ratio_le_one le_rfl h_le_f).trans
    h_small

/-- **Bad types are rare.** The two elements `e_{p_i} = D.goodIdempotentAbove i` of the group
algebras at the level primes `p_i` are central idempotents. Their tensor product
`piTensorElem D.goodIdempotentAbove` acts through `D.levelRepresentation` as the projector `D.e₀`
onto the good forms. The share of the bad types, those that `e_{p_i}` kills, is small: the
coefficient of `1 - e_{p_i}` at the identity has real part at most `b⁻⁸ / 2`, where `b = D.b`. -/
theorem bad_types_rare :
    (∀ i : Fin 2, IsCentralProj (D.goodIdempotentAbove i)) ∧
    D.levelRepresentation.asAlgebraHom (piTensorElem D.goodIdempotentAbove) =
      (D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀ ∧
    ∀ i : Fin 2, ((1 - D.goodIdempotentAbove i).coeff 1).re ≤ (D.b ^ 8)⁻¹ / 2 :=
  ⟨D.isCentralProj_goodIdempotentAbove, D.levelRepresentation_goodIdempotentAbove_eq,
    D.re_coeff_one_sub_goodIdempotentAbove_le⟩

/-- **Good forms.** The composite `e₀ P` of the scaled Poincaré map `P = D.scaledPoincare` with the
projector `e₀ = D.e₀` onto the good forms on `Y₀` is almost an isometry in mean square
(`IsNearIsometry`): `‖e₀ P pr_U‖² ≥ dim U - 5 b⁻⁴ D_X` for every subspace `U` of the source. Here
`‖·‖` is the Hilbert–Schmidt norm, `pr_U` the orthogonal projection onto `U`, `b = D.b`, and `D_X`
is the dimension of the source. -/
theorem isNearIsometry_e₀_comp_scaledPoincare :
    IsNearIsometry ((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀ ∘ₗ D.scaledPoincare)
      (5 * (D.b ^ 4)⁻¹) := by
  obtain ⟨h_central, h_proj_eq, h_bad⟩ := D.bad_types_rare
  rw [← h_proj_eq]
  exact D.hasAmplitudeBlocks_scaledPoincare.isNearIsometry_piTensorElem_comp
    D.inner_levelRepresentation
    h_central h_bad

/-- **Second moment.** For the scaled Poincaré map `P = D.scaledPoincare`, the sum over `s` in
`Ḡ = D.chosenGL` of the squared Hilbert–Schmidt norm `hilbertSchmidtNorm` of `P* s P` is at most
`1 + 9 b⁻⁴` times `D.filling.mainSecondMoment = D_X² / (deg · mass_r)`, where `D_X` is the dimension
of the source. -/
theorem sum_hilbertSchmidtNorm_scaledPoincare_sq_le_exact [Fintype D.chosenGL] :
    ∑ s : D.chosenGL,
        hilbertSchmidtNorm (D.scaledPoincare.adjoint ∘ₗ D.principalRep (D.spaceY 0) s ∘ₗ
          D.scaledPoincare) ^ 2 ≤
      (1 + 5 / (D.b ^ 4 - 1)) * D.filling.mainSecondMoment := by
  -- The bound holds for the group with the chosen places sorted by primes; uncurry the index.
  refine le_of_eq_of_le (Eq.symm ?_)
    (D.hasAmplitudeBlocks_scaledPoincare.sum_hilbertSchmidtNorm_sq_le_exact D.inner_levelRepresentation)
  refine Finset.sum_equiv (κ := D.chosenGL) (Equiv.piCurry _).symm (by simp) fun s _ ↦ ?_
  rw [levelRepresentation_apply]
  -- `congr` compares only the two group elements; a plain `rfl` unfolds the representation.
  congr 4


/-- The second moment with the bound for the dimension of the target: `D.targetDim` times the sum
over `s` in `D.chosenGL` of `‖L* s L‖²` is at most
`#D.chosenGL (1 + 9 / D.b ^ 4) D.filling.sourceDim²`. Here `L = D.scaledPoincare` is the Poincaré
map times `D.poincareScale`, and `L*` is its adjoint. `‖·‖` is the Hilbert–Schmidt norm, `D.b` is
the scale `b` of the data, and `D.filling.sourceDim` is the dimension of the source. -/
lemma targetDim_mul_sum_hilbertSchmidtNorm_sq_le_exact [Fintype D.chosenGL] :
    D.targetDim * ∑ s : D.chosenGL,
        hilbertSchmidtNorm (D.scaledPoincare.adjoint ∘ₗ D.principalRep (D.spaceY 0) s ∘ₗ
          D.scaledPoincare) ^ 2 ≤
      card D.chosenGL * ((1 + 5 / (D.b ^ 4 - 1)) * D.filling.sourceDim ^ 2) := by
  -- The factor `deg · mass_r` in the bound for the dimension cancels the denominator of
  -- `mainSecondMoment = D_X² / (deg · mass_r)`.
  have h_deg : 0 < D.filling.besselDegree := D.filling.besselDegree_pos
  have h_mass : 0 < mass D.E D.r := mass_pos D.E D.r
  calc _ ≤ (Nat.card D.chosenGL * D.filling.besselDegree * mass D.E D.r) *
        ((1 + 5 / (D.b ^ 4 - 1)) * D.filling.mainSecondMoment) :=
      mul_le_mul D.targetDim_le_card_mul_besselDegree_mul_mass
        D.sum_hilbertSchmidtNorm_scaledPoincare_sq_le_exact (by positivity) (by positivity)
    _ = _ := by
      rw [mainSecondMoment, Shape.r, card_rowIndex, Nat.card_eq_fintype_card]
      field

lemma targetDim_mul_sum_hilbertSchmidtNorm_sq_le [Fintype D.chosenGL] :
    D.targetDim * ∑ s : D.chosenGL,
        hilbertSchmidtNorm (D.scaledPoincare.adjoint ∘ₗ D.principalRep (D.spaceY 0) s ∘ₗ
          D.scaledPoincare) ^ 2 ≤
      card D.chosenGL * ((1 + 9 / D.b ^ 4) * D.filling.sourceDim ^ 2) := by
  have hb : (1000:ℝ) ≤ D.b := D.le_of_hasLogBound
  exact D.targetDim_mul_sum_hilbertSchmidtNorm_sq_le_exact.trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Filling.exactMoment_le_nine hb) (sq_nonneg _)) (by positivity))

section DefiniteTarget
open LinearMap Function Finset MonoidAlgebra Representation
open scoped Classical

private theorem trace_eq_zero_of_zero_diagonal {I W : Type*} [Fintype I]
    [DecidableEq I] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (T : (I → W) →ₗ[ℂ] (I → W)) (h : ∀ i v, T (Pi.single i v) i = 0) :
    trace ℂ _ T = 0 := by
  let p (i : I) := proj (R := ℂ) (φ := fun _ : I ↦ W) i
  let j (i : I) := single ℂ (fun _ : I ↦ W) i
  have hid : ∑ i, j i ∘ₗ p i = LinearMap.id := by
    ext x i
    simp [p, j, Finset.sum_apply]
  have hzero (i : I) : p i ∘ₗ (T ∘ₗ j i) = 0 := LinearMap.ext (h i)
  have hT : ∑ i, T ∘ₗ (j i ∘ₗ p i) = T := by
    apply LinearMap.ext
    intro x
    funext k
    have hx := congrArg (fun f : (I → W) →ₗ[ℂ] (I → W) ↦ f x) hid
    change (∑ i, (j i ∘ₗ p i)) x = x at hx
    simp only [LinearMap.sum_apply, LinearMap.comp_apply] at hx ⊢
    rw [← congrFun (congrArg T hx) k, map_sum]
  rw [← hT, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [← LinearMap.comp_assoc, trace_comp_comm', hzero, map_zero]

/-- The other principal-level prime kills every return of a nonidentity single-prime translate. -/
private theorem chosenPrime_no_return (i : Fin 2)
    (s : ∀ w : D.ChosenPlace i, GL D.RowIndex (ResField w.val)) (hs : s ≠ 1)
    (x : Gf D.E D.RowIndex) (γ : U (stdSpace D.E D.RowIndex).J) :
    x⁻¹ * (stdSpace D.E D.RowIndex).embFin γ *
      (x * (liftResidue (w := D.chosenPlace) (Sigma.uncurry ((Pi.mulSingle i s : D.filling.ResidueGL)))).val) ∉
        D.chosenLevel := by
  let j : Fin 2 := i + 1
  have hji : j ≠ i := by fin_cases i <;> decide
  let K := levelOf (n := D.RowIndex) (fun w : D.ChosenPlace j ↦ w.val) ⊥
  let g := liftResidue (w := D.chosenPlace) (Sigma.uncurry ((Pi.mulSingle i s : D.filling.ResidueGL)))
  have hle : D.chosenLevel ≤ K := by
    intro k hk
    obtain ⟨hk_int, hk_red⟩ := mem_levelOf.1 hk
    exact mem_levelOf.2 ⟨hk_int, Subgroup.mem_bot.2 (funext fun w ↦ congrFun (Subgroup.mem_bot.1 hk_red) ⟨j, w⟩)⟩
  have hgK : g.val ∈ K := by
    have hred := reduceFamily_liftResidue (w := D.chosenPlace) (s := Sigma.uncurry ((Pi.mulSingle i s : D.filling.ResidueGL)))
    refine mem_levelOf.2 ⟨g.property, Subgroup.mem_bot.2 (funext fun w ↦ ?_)⟩
    change stdLevel.reduceFamily D.chosenPlace g ⟨j,w⟩ = 1
    rw [show stdLevel.reduceFamily D.chosenPlace g = _ from hred]
    change (Pi.mulSingle i s : D.filling.ResidueGL) j w = 1
    have hj : (Pi.mulSingle i s : D.filling.ResidueGL) j = 1 := Pi.mulSingle_eq_of_ne hji _ 
    exact congrFun hj w
  intro hk
  have hm : x⁻¹ * (stdSpace D.E D.RowIndex).embFin γ * x ∈ K := by
    simpa [g, mul_assoc] using K.mul_mem (hle hk) (K.inv_mem hgK)
  have ha : (stdSpace D.E D.RowIndex).embFin γ ∈ classAut stdRatPoints K x := ⟨⟨γ, rfl⟩, hm⟩
  rw [D.classAut_eq_bot_of_le_levelOf_chosenPlace j le_rfl D.nat_le_of_hasLogBound x] at ha
  have hg : g.val ∈ D.chosenLevel := by simpa [Subgroup.mem_bot.1 ha] using hk
  have hred := Subgroup.mem_bot.1 (mem_levelOf.1 hg).2
  change stdLevel.reduceFamily D.chosenPlace g = 1 at hred
  rw [show stdLevel.reduceFamily D.chosenPlace g = Sigma.uncurry ((Pi.mulSingle i s : D.filling.ResidueGL)) from reduceFamily_liftResidue _] at hred
  apply hs
  funext w
  have := congrFun hred ⟨i, w⟩
  change (Pi.mulSingle i s : D.filling.ResidueGL) i w = 1 at this
  have hii : (Pi.mulSingle i s : D.filling.ResidueGL) i = s := Pi.mulSingle_eq_same _ _
  exact (congrFun hii w).symm.trans this

/-- Restriction to either level-prime factor has character zero away from the identity. -/
private theorem trace_single_prime_definite (i : Fin 2)
    (s : ∀ w : D.ChosenPlace i, GL D.RowIndex (ResField w.val)) (hs : s ≠ 1) :
    trace ℂ _ (D.principalRep (D.spaceW D.m) (Sigma.uncurry ((Pi.mulSingle i s : D.filling.ResidueGL)))) = 0 := by
  classical
  obtain ⟨κ, e, h_wt⟩ := Exchange.exists_isHCParam_of_hasGap D.hasGap_signsY_paramW
  let V := D.spaceW D.m
  let U := stdSpace D.E D.RowIndex
  let W := WeylIndex D.RowIndex κ → ℂ
  let I := DoubleCosets U.embFin.range D.chosenLevel
  have hf (g : Gf D.E D.RowIndex) : classAut U.embFin.range D.chosenLevel g = ⊥ :=
    D.classAut_eq_bot_of_le_chosenLevel le_rfl D.nat_le_of_hasLogBound g
  let a := V.algFormEquiv h_wt D.chosenLevel
  let d := freeLevelEquiv U.embFin (U.weightRep κ e) (1 : D.chosenLevel →* ℂ) hf Quot.out_eq
  let E : D.principalForms V ≃ₗ[ℂ] (I → W) := a.symm.trans d
  let g := liftResidue (w := D.chosenPlace) (Sigma.uncurry ((Pi.mulSingle i s : D.filling.ResidueGL)))
  let T := D.principalRep V (Sigma.uncurry ((Pi.mulSingle i s : D.filling.ResidueGL)))
  change trace ℂ _ T = 0
  rw [← trace_conj' T E]
  apply trace_eq_zero_of_zero_diagonal
  intro c v
  let f : I → W := Pi.single c v
  have htranslate (y : D.principalForms V) :
      E (T y) c = (a.symm y).val.val (c.out * g.val) := by
    change (V.toAlgForm h_wt (V.formRep _ g.val y.val)).val c.out = _
    rw [V.toAlgForm_formRep]
    rfl
  change E (T (E.symm f)) c = 0
  rw [htranslate]
  have hcomp : a.symm (E.symm f) = d.symm f := a.symm_apply_apply _
  rw [hcomp]
  change (∑ k : I, deltaForm U.embFin (U.weightRep κ e) 1 k.out (f k)).val.val (c.out * g.val) = 0
  rw [Fintype.sum_eq_single c (fun k hk ↦ by simp [f, Pi.single_eq_of_ne hk])]
  rw [deltaForm_apply]
  apply Finset.sum_eq_zero
  intro γ hγ
  exact False.elim (D.chosenPrime_no_return i s hs c.out γ (mem_transporter.1 hγ))

/-- The two free prime actions and the local bad-type counts give a lower bound for the
actual target, independently of the Poincaré seed or any of its moments. -/
theorem targetDim_ge_definite_good_share :
    (1 - (D.b ^ 8)⁻¹) * finrank ℂ (D.principalForms (D.spaceW D.m)) ≤ (D.targetDim : ℝ) := by
  classical
  let V := D.spaceW D.m
  let ρ : Representation ℂ D.filling.ResidueGL (D.principalForms V) :=
    (D.principalRep V).comp (.mk' Sigma.uncurry fun _ _ ↦ rfl)
  let N := finrank ℂ (D.principalForms V)
  let E (i : Fin 2) := Representation.asAlgebraHom (ρ.comp (.mulSingle _ i)) (D.goodIdempotentAbove i)
  have hE (i : Fin 2) : IsIdempotentElem (E i) :=
    (D.isCentralProj_goodIdempotentAbove i).isIdempotentElem.map _
  have hlocal (i : Fin 2) : (1 - (D.b ^ 8)⁻¹ / 2) * N ≤ (finrank ℂ (E i).range : ℝ) := by
    let : Fintype (∀ w : D.filling.chosenPlaces i, GL D.RowIndex (ResField w.val)) := .ofFinite _
    have ht : trace ℂ _ (E i) = (D.goodIdempotentAbove i).coeff 1 * N := by
      rw [show E i = _ from asAlgebraHom_eq_sum .., map_sum]
      apply Eq.trans (Fintype.sum_eq_single (1 : ∀ w : D.filling.chosenPlaces i, GL D.RowIndex (ResField w.val)) ?_)
      · simp [ρ, N]
      · intro s hs
        rw [map_smul]
        change (D.goodIdempotentAbove i).coeff s • trace ℂ _ (D.principalRep V (Sigma.uncurry (Pi.mulSingle i s : D.filling.ResidueGL))) = 0
        rw [D.trace_single_prime_definite i s hs, smul_zero]
    rw [(hE i).isProj_range.trace] at ht
    have ht' := congrArg Complex.re ht
    have hl := D.re_coeff_one_sub_goodIdempotentAbove_le i
    simp [Finsupp.coe_sub] at hl
    simp [Complex.mul_re] at ht'
    nlinarith [mul_le_mul_of_nonneg_right hl (show 0 ≤ (N : ℝ) by positivity)]
  have hproduct : (D.principalRep V).asAlgebraHom D.e₀ = E 0 * E 1 := by
    rw [← D.goodTensor_eq_on_space V]
    have h_split : D.goodIdempotentAbove = Pi.mulSingle 0 (D.goodIdempotentAbove 0) * Pi.mulSingle 1 (D.goodIdempotentAbove 1) := by
      ext i : 1
      fin_cases i <;> simp
    rw [h_split, map_mul, map_mul, asAlgebraHom_piTensorElem_mulSingle, asAlgebraHom_piTensorElem_mulSingle]
  have hk : finrank ℂ ((E 0) ∘ₗ (E 1)).ker ≤ finrank ℂ (E 0).ker + finrank ℂ (E 1).ker := by
    have H := (E 1).lift_rank_comap_le (E 0).ker
    simp only [← Submodule.finrank_eq_rank, Cardinal.lift_natCast] at H
    exact_mod_cast H
  have h_rank : finrank ℂ (E 0).range + finrank ℂ (E 1).range ≤
      finrank ℂ ((E 0) * (E 1)).range + N := by
    change _ ≤ finrank ℂ ((E 0) ∘ₗ (E 1)).range + finrank ℂ (D.principalForms V)
    lia [(E 0).finrank_range_add_finrank_ker, (E 1).finrank_range_add_finrank_ker,
      ((E 0) ∘ₗ (E 1)).finrank_range_add_finrank_ker]
  rw [D.targetDim_eq_finrank_goodForms_spaceW ⟨D.m, D.nat_le_of_hasLogBound, le_rfl⟩]
  change _ ≤ (finrank ℂ ((D.principalRep V).asAlgebraHom D.e₀).range : ℝ)
  rw [hproduct]
  have hr : (finrank ℂ (E 0).range : ℝ) + finrank ℂ (E 1).range ≤ finrank ℂ ((E 0) * (E 1)).range + N := by exact_mod_cast h_rank
  change (1 - (D.b ^ 8)⁻¹) * N ≤ _
  nlinarith [hlocal 0, hlocal 1]

/-- The positive-dimensional definite principal forms retain a positive good share. -/
lemma finrank_targetForms_ne_zero : finrank ℂ D.targetForms ≠ 0 := by
  have hN : 0 < (finrank ℂ (D.principalForms (D.spaceW D.m)) : ℝ) := by
    obtain ⟨κ, e, h_wt⟩ := Exchange.exists_isHCParam_of_hasGap D.hasGap_signsY_paramW
    have h_deg : ∏ v, (toHCParam 1 (D.paramW v)).formalDegree = D.filling.besselDegree := by
      simp [Filling.besselDegree, (D.filling_fits.isDiscreteSeriesBessel _).deg_eq,
        Orbital.harish_chandra_degree_and_orbital, h_wt.hasGap]
    rw [D.finrank_principalForms_spaceW, h_deg]
    exact mul_pos (mul_pos (by exact_mod_cast Nat.card_pos (α := D.chosenGL)) (mass_pos D.E D.r))
      D.filling.besselDegree_pos
  have hb : (1 : ℝ) < D.b ^ 8 := D.lt_of_hasLogBound
  have : 0 < (D.targetDim : ℝ) := lt_of_lt_of_le
    (mul_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ hb)) hN) D.targetDim_ge_definite_good_share
  exact_mod_cast this.ne'

end DefiniteTarget

/-- Let `s` lie in the finite group `D.chosenGL`, let `e₀ = D.e₀` be the projector onto the target
forms and let `P = D.scaledPoincare` be the scaled Poincaré map. A space `F` of target forms has the
same preimage under `e₀ s P` as under `D.goodPoincare s` read in the coordinates
`D.sourceFormCoords` of the source: the two maps differ only by nonzero factors. -/
lemma comap_scaledPoincare_eq_comap_goodPoincare (s : D.chosenGL) (F : Submodule ℂ D.targetForms) :
    F.comap (((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀).rangeRestrict ∘ₗ
        D.principalRep (D.spaceY 0) s ∘ₗ D.scaledPoincare) =
      (F.comap (D.goodPoincare s)).comap D.sourceFormCoords.symm.toLinearMap := by
  have h_scale : (D.poincareScale : ℂ) ≠ 0 := mod_cast D.poincareScale_pos.ne'
  have h_card : (Nat.card D.chosenGL : ℂ) ≠ 0 := mod_cast Nat.card_pos.ne'
  ext φ
  set e := ((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀).rangeRestrict
  let y : D.targetForms := e (D.principalRep (D.spaceY 0) s
    (D.poincare (D.sourceFormCoords.symm φ)))
  have h_scaled : (e ∘ₗ D.principalRep (D.spaceY 0) s ∘ₗ D.scaledPoincare) φ =
      (D.poincareScale : ℂ) • y := by
    rw [scaledPoincare, LinearMap.comp_smul, LinearMap.comp_smul]
    rfl
  -- by definition `D.goodPoincare s` takes the value `#Ḡ • y` here
  change _ ∈ F ↔ (Nat.card D.chosenGL : ℂ) • y ∈ F
  rw [h_scaled, F.smul_mem_iff h_scale, F.smul_mem_iff h_card]

private lemma hsNorm_eq_hilbertSchmidtNorm {S T : Type}
    [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
    [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
    (A : S →ₗ[ℂ] T) :
    Portfolio.SPADESHS.hsNorm A = hilbertSchmidtNorm A := rfl

private lemma starProjection_eq_orthoProj {S : Type}
    [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
    (U : Submodule ℂ S) :
    (U.starProjection : S →ₗ[ℂ] S) = orthoProj U := rfl

/-- The two arithmetic supplies may be given at the precision used by the final height budget. -/
theorem isCenteredSpread_goodPoincare_of_budget [Fintype D.chosenGL] {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hnear : IsNearIsometry ((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀ ∘ₗ D.scaledPoincare) ε)
    (hraw : D.targetDim * ∑ g : D.chosenGL,
      hilbertSchmidtNorm (D.scaledPoincare.adjoint ∘ₗ D.principalRep (D.spaceY 0) g ∘ₗ
          D.scaledPoincare)^2 ≤
      card D.chosenGL * ((1+ε)*D.filling.sourceDim^2)) :
    Portfolio.SPADESHS.IsCenteredSpread D.goodPoincare ε := by
  let ρ : Representation ℂ D.chosenGL (D.principalForms (D.spaceY 0)) := D.principalRep (D.spaceY 0)
  have h_unitary (s : D.chosenGL) (x y : D.principalForms (D.spaceY 0)) :
      inner ℂ (ρ s x) (ρ s y) = inner ℂ x y := Space.inner_formRep ..
  have h_comm (s : D.chosenGL) : Commute (ρ.asAlgebraHom D.e₀) (ρ s) := by
    simpa using ((D.isCentralProj_e₀.2.commute (.single s 1)).map ρ.asAlgebraHom).symm
  have h_isom : ∀ U : Submodule ℂ (EuclideanSpace ℂ (D.filling.Classes × D.filling.BesselCoord)),
      (finrank ℂ U : ℝ) - ε *
        finrank ℂ (EuclideanSpace ℂ (D.filling.Classes × D.filling.BesselCoord)) ≤
      Portfolio.SPADESHS.hsNorm
        ((ρ.asAlgebraHom D.e₀ ∘ₗ D.scaledPoincare) ∘ₗ U.starProjection.toLinearMap) ^ 2 := by
    intro U
    rw [hsNorm_eq_hilbertSchmidtNorm, starProjection_eq_orthoProj]
    exact hnear U
  have h_moment : (finrank ℂ (ρ.asAlgebraHom D.e₀).range : ℝ) *
      ∑ s : D.chosenGL,
        Portfolio.SPADESHS.hsNorm (D.scaledPoincare.adjoint ∘ₗ ρ s ∘ₗ D.scaledPoincare) ^ 2 ≤
      card D.chosenGL * ((1 + ε) *
        (finrank ℂ (EuclideanSpace ℂ (D.filling.Classes × D.filling.BesselCoord)) : ℝ) ^ 2) := by
    simp_rw [hsNorm_eq_hilbertSchmidtNorm]
    rw [finrank_source_eq_sourceDim]
    exact hraw
  intro F
  obtain ⟨s, hs⟩ := Portfolio.SPADESHS.isCenteredSpread_of_second_moment h_unitary
    (D.isCentralProj_e₀.isSymmetricProjection h_unitary) h_comm hε0 hε1 h_isom h_moment F
  refine ⟨s, ?_⟩
  rwa [D.comap_scaledPoincare_eq_comap_goodPoincare s F,
    (D.sourceFormCoords.symm.ofSubmodule' _).finrank_eq,
    ← D.sourceFormCoords.finrank_eq] at hs

end Spreading

end New.Data
