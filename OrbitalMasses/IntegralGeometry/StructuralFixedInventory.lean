-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
/-
Adapted material and project-specific additions.
Upstream proof: Levent Alpöge. Readable edition: Copyright 2026 Anthropic, PBC.
Modifications and original contributions: Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
Source details and retained third-party credits: FILE_PROVENANCE_MANIFEST.tsv and ATTRIBUTION.md.
-/
import OrbitalMasses.Determinants.StructuralInventoryBudget

/-! Actual fixed-exponent lattice inventory.
The new fixed ideal-zeta exponent is 4. This file retains the exact finite
row-incidence/saturation infrastructure and the adelic-Minkowski height sum.
Their mathematical provenance is recorded in B_FIXED_EXPONENT_INVENTORY.md;
compilation alone does not establish that provenance. -/
noncomputable section
namespace New.Filling
open NumberField Matrix Module Fintype ENNReal Finset DoubleCoset Subgroup
open scoped BigOperators
variable {E : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E]
  {𝔰 : Shape} {S : Filling E 𝔰}
lemma a32_sum_tsum_discWeight_fixed_le [Fintype S.LatticeStabilizerCoset] (u : Gf E 𝔰.κ)
    {y : S.LatticeStabilizerCoset → stdLevel E 𝔰.κ}
    (hy : ∀ φ : S.LatticeStabilizerCoset, (y φ : S.LatticeStabilizerCoset) = φ)
    {r l : ℕ} (h_rank : r + l = 𝔰.k) :
    ∑ φ : S.LatticeStabilizerCoset, ∑' L : S.BoundedDiscSublattice r (unimodularLattice u),
        S.discWeightIfRowVanishes u (y φ) r L.val ≤
      ENNReal.ofReal ((S.N ^ numInfPlaces E) ^ l * S.discriminantBound ^ 6) *
        (ENNReal.ofReal ((200 * (numInfPlaces E * 𝔰.k) * rootDiscr E) ^
          (numInfPlaces E * (𝔰.k + 1) * l)) * 3 ^ (numInfPlaces E * 𝔰.k)) := by
  -- Each `L` is a sublattice of finite index in the saturated lattice of some subspace `V`. Sort
  -- the `L` by `V`, and sum first over the sublattices and then over the subspaces.
  set C : ℝ≥0∞ :=
    ENNReal.ofReal ((S.N ^ numInfPlaces E) ^ l * S.discriminantBound ^ 6)
  let Sub (V : Submodule E (𝔰.κ → E)) : Type :=
    {M : Submodule (Ô E) (𝔰.κ → 𝔸f E) // M ≤ saturatedLattice u.1.val_inv V ∧
      submoduleIndex M (saturatedLattice u.1.val_inv V) ≠ 0}
  let w (V : Submodule E (𝔰.κ → E)) (M : Sub V) : ℝ≥0∞ :=
    (submoduleIndex M.1 (saturatedLattice u.1.val_inv V) : ℝ≥0∞)⁻¹ ^ (finrank E V + 4)
  have h_span (L : S.BoundedDiscSublattice r (unimodularLattice u)) :
      ∃ (V : Submodule E (𝔰.κ → E)) (M : Sub V), M.1 = L.1 ∧
        ∑ φ : S.LatticeStabilizerCoset, S.discWeightIfRowVanishes u (y φ) r L.1 ≤ C *
          (subspaceDiscWeight u l V * w V M) := by
    obtain ⟨V, h_sub, h_term⟩ := exists_sum_discWeightIfRowVanishes_le u hy h_rank 4 L
    exact ⟨V, ⟨L.1, h_sub⟩, rfl, h_term⟩
  choose span M hM h_term using h_span
  let sort (L : S.BoundedDiscSublattice r (unimodularLattice u)) : Σ V : Submodule E (𝔰.κ → E),
    Sub V :=
    ⟨span L, M L⟩
  have h_sort : Function.Injective sort := by
    intro L L' h
    have h_eq : (sort L).snd.val = (sort L').snd.val := by rw [h]
    exact Subtype.ext (by rwa [← hM L, ← hM L'])
  calc _ = ∑' L : S.BoundedDiscSublattice r (unimodularLattice u), ∑ φ : S.LatticeStabilizerCoset,
          S.discWeightIfRowVanishes u (y φ) r L.1 :=
      (Summable.tsum_finsetSum fun _ _ ↦ ENNReal.summable).symm
    _ ≤ ∑' L : S.BoundedDiscSublattice r (unimodularLattice u),
          C * (subspaceDiscWeight u l (span L) * w (span L) (M L)) := ENNReal.tsum_le_tsum h_term
    _ ≤ ∑' p : Σ V : Submodule E (𝔰.κ → E), Sub V, C * (subspaceDiscWeight u l p.1 * w p.1 p.2) :=
      tsum_comp_le_tsum_of_injective h_sort fun p ↦ C * (subspaceDiscWeight u l p.1 * w p.1 p.2)
    _ = C * ∑' V : Submodule E (𝔰.κ → E), subspaceDiscWeight u l V * ∑' M : Sub V, w V M := by
      simp only [ENNReal.tsum_sigma', ENNReal.tsum_mul_left]
    _ ≤ C * ((∑' V : Submodule E (𝔰.κ → E), subspaceDiscWeight u l V) * 3 ^ (numInfPlaces E * 𝔰.k)) := by
      rw [← ENNReal.tsum_mul_right]
      gcongr with V
      exact (a32_lattice_index_zeta_four_le
        (isLatticeOfRank_saturatedLattice u.1.val_inv V)).trans
        (pow_le_pow_right₀ (by norm_num : (1:ℝ≥0∞) ≤ 3)
          (Nat.mul_le_mul_left _ (V.finrank_le.trans_eq (finrank_fintype_fun_eq_card E))))
    _ ≤ _ := by
      gcongr
      -- The weight vanishes off the subspaces of codimension `l`.
      have h_support : Function.support (subspaceDiscWeight u l) ⊆
          {V : Submodule E (𝔰.κ → E) | finrank E V + l = Fintype.card 𝔰.κ} :=
        fun V hV ↦ of_not_not fun h_codim ↦ hV (ite_eq_right h_codim)
      have h_weight (V : {V : Submodule E (𝔰.κ → E) // finrank E V + l = Fintype.card 𝔰.κ}) :
          subspaceDiscWeight u l V.val = ENNReal.ofReal
            (sublatticeDiscriminant u.1.val_inv V.val ^ (𝔰.k + 1))⁻¹ :=
        ite_eq_left V.property
      rw [← tsum_subtype_eq_of_support_subset h_support]
      exact (tsum_congr h_weight).trans_le (tsum_sublatticeDiscriminant_inv_le u l)

theorem a32_sum_discriminant_inv_le_fixed {S : Filling E 𝔰} [S.IsAdmissible] {r l : ℕ}
    (h_rank : r + l = 𝔰.k) :
    ∑ c : S.Classes, ∑' L : {L : Submodule (Ô E) (𝔰.κ → 𝔸f E) // IsLatticeOfRank r L ∧
        L ≤ S.classLatticeX₀ c ∧ discriminant r L ≤ S.discriminantBound},
      ENNReal.ofReal (discriminant r L.val ^ 𝔰.k)⁻¹ ≤
      .ofReal (card S.Classes / S.N ^ (𝔰.k * numInfPlaces E) * S.tailScale ^ (l + 1)) := by
  -- The mean over the classes is a mean over `u` of the mean over the lattice stabilizer cosets
  -- `φ`, of which there are at least `(N ^ k / b) ^ f`.
  have hb : 0 < S.b := by linarith [S.thousand_le_b]
  have hN : (0 : ℝ) < S.N := by linarith [S.five_le_N]
  have hτ : 0 ≤ S.tailScale := S.tailScale_nonneg
  have discriminantBound_nonneg : 0 ≤ S.discriminantBound := pow_nonneg hb.le _
  have h_rd : 0 < rootDiscr E := rootDiscr_pos E
  have h_card : (S.N ^ 𝔰.k / S.b) ^ numInfPlaces E ≤ (Nat.card S.LatticeStabilizerCoset : ℝ) :=
    IsAdmissible.le_relIndex
  have h_card_pos : (0 : ℝ) < Nat.card S.LatticeStabilizerCoset := h_card.trans_lt' (by positivity)
  have : Fintype S.LatticeStabilizerCoset :=
    Subgroup.fintypeOfIndexNeZero (Nat.cast_pos.1 h_card_pos).ne'
  rw [mul_comm_div]
  refine sum_classes_le_of_sum_translates_le (fun φ : S.LatticeStabilizerCoset ↦ φ.out.1) _
    (by positivity) fun u ↦ ?_
  have h_rep : ∀ φ : S.LatticeStabilizerCoset, ∃ (η : U (stdSpace E 𝔰.κ).J) (y : stdLevel E 𝔰.κ),
      (y : S.LatticeStabilizerCoset) = φ ∧
        (⟦u * φ.out⟧ : S.Classes).out = (stdSpace E 𝔰.κ).embFin η * u * y :=
    exists_mk_out_eq_embFin_mul u
  choose η y hy h_out using h_rep
  calc ∑ φ : S.LatticeStabilizerCoset, ∑' L :
         S.BoundedDiscSublattice r (S.classLatticeX₀ ⟦u * φ.out⟧),
        ENNReal.ofReal (discriminant r L.1 ^ 𝔰.k)⁻¹
    _ ≤ ∑ φ : S.LatticeStabilizerCoset, ∑' L : S.BoundedDiscSublattice r (unimodularLattice u),
          S.discWeightIfRowVanishes u (y φ) r L.1 :=
      Finset.sum_le_sum fun φ _ ↦ tsum_discriminant_inv_le_of_out_eq (h_out φ) r
    _ ≤ ENNReal.ofReal ((S.N ^ numInfPlaces E) ^ l * S.discriminantBound ^ 6 *
          ((200 * (numInfPlaces E * 𝔰.k) * rootDiscr E) ^ (numInfPlaces E * (𝔰.k + 1) * l) *
            3 ^ (numInfPlaces E * 𝔰.k))) := by
      refine (a32_sum_tsum_discWeight_fixed_le u hy h_rank).trans_eq ?_
      simp (disch := positivity) only [ENNReal.ofReal_mul, ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 3),
        ENNReal.ofReal_ofNat]
    _ ≤ ENNReal.ofReal (S.tailScale ^ (l + 1) / S.b ^ numInfPlaces E) :=
      ENNReal.ofReal_le_ofReal (S.a32_inventory_fixed_budget l)
    _ = ENNReal.ofReal ((S.N ^ 𝔰.k / S.b) ^ numInfPlaces E *
          (S.tailScale ^ (l + 1) / S.N ^ (𝔰.k * numInfPlaces E))) := by
      congr 1
      rw [div_pow, ← pow_mul]
      field_simp
    _ ≤ ENNReal.ofReal
          (card S.LatticeStabilizerCoset *
            (S.tailScale ^ (l + 1) / S.N ^ (𝔰.k * numInfPlaces E))) := by
      grw [h_card, Nat.card_eq_fintype_card]

end New.Filling
