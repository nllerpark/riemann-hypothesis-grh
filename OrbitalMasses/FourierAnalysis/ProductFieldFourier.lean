-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import Portfolio.GroupSparsityAndPositivity

/-! SPADES Fourier bound over finite commutative rings with a primitive additive
character. The field hypothesis in the established proof is unnecessary: finite
character orthogonality is sufficient. This extension admits the product of the
two distinct residue fields without factoring the positive-type source weight. -/
noncomputable section
namespace A32.ProductFieldFourier
open Finset Matrix Complex
open scoped BigOperators InnerProductSpace
open Portfolio.GroupSparsityAndPositivity (invTransposeAut invTranspose_dot)

/-- The `G`-orbit of a vector `z : n → k` under `π : G →* GL n k`. -/
def orbitFinset {G n k : Type*} [Group G] [Fintype G] [Fintype n] [DecidableEq n]
    [CommRing k] [DecidableEq k] (π : G →* GL n k) (z : n → k) : Finset (n → k) :=
  Finset.univ.image fun s : G ↦ (π s).val *ᵥ z

lemma norm_addChar_eq_one {k : Type*} [CommRing k] [Fintype k] (ψ : AddChar k ℂ) (a : k) :
    ‖ψ a‖ = 1 := by
  have hpow : ψ a ^ Fintype.card k = 1 := by
    rw [← AddChar.map_nsmul_eq_pow]
    have hcard : Fintype.card k • a = 0 := by simp
    rw [hcard, AddChar.map_zero_eq_one]
  have hnorm_pow : ‖ψ a‖ ^ Fintype.card k = 1 := by
    rw [← norm_pow, hpow, norm_one]
  have hpos : 0 < Fintype.card k := Fintype.card_pos
  have hle : ‖ψ a‖ ≤ 1 := by
    by_contra hlt
    push Not at hlt
    have : 1 < ‖ψ a‖ ^ Fintype.card k := one_lt_pow₀ hlt hpos.ne'
    linarith
  have hge : 1 ≤ ‖ψ a‖ := by
    by_contra hlt
    push Not at hlt
    have : ‖ψ a‖ ^ Fintype.card k < 1 := pow_lt_one₀ (norm_nonneg _) hlt hpos.ne'
    linarith
  linarith

lemma sum_addChar_dotProduct_eq {n k : Type*} [Fintype n] [DecidableEq n]
    [CommRing k] [Fintype k] [DecidableEq k] {ψ : AddChar k ℂ} (hψ : ψ.IsPrimitive) (v : n → k) :
    ∑ ζ : n → k, ψ (v ⬝ᵥ ζ) = if v = 0 then (Fintype.card k : ℂ) ^ Fintype.card n else 0 := by
  have hmap_sum : ∀ (s : Finset n) (f : n → k),
      ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp [AddChar.map_zero_eq_one]
    | insert a t hat ih => rw [Finset.sum_insert hat, Finset.prod_insert hat, AddChar.map_add_eq_mul, ih]
  have hprod : ∑ ζ : n → k, ψ (v ⬝ᵥ ζ) = ∏ i : n, ∑ t : k, ψ (v i * t) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun ζ _ ↦ ?_
    exact hmap_sum Finset.univ (fun i ↦ v i * ζ i)
  rw [hprod]
  by_cases hv : v = 0
  · subst hv
    simp [AddChar.map_zero_eq_one]
  · simp only [hv, ↓reduceIte]
    have hex : ∃ i : n, v i ≠ 0 := Function.ne_iff.mp hv
    obtain ⟨i₀, hi₀⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    have hshift : ∑ t : k, ψ (v i₀ * t) = ∑ t : k, (ψ.mulShift (v i₀)) t := by
      refine Finset.sum_congr rfl fun t _ ↦ by simp [AddChar.mulShift_apply, mul_comm]
    rw [hshift]
    exact AddChar.sum_eq_zero_of_ne_one (hψ hi₀)

/-- **Orbit-Compressed Positive-Type Character-Sum Bound (`SPADES-Fourier`, Candidate `L2`)**:
Let `G` be a finite group acting on `kⁿ` via `π : G →* GL n k`, with contragredient
`π' = invTransposeAut ∘ π`, primitive additive character `ψ : AddChar k ℂ`, and positive-type
function `Θ (a⁻¹ * b) = ⟪u a, u b⟫_ℂ`. Then with asymmetric stabilizer masses
`Y'_x = ∑_{π' s • x = x} Θ s` and `Y_z = ∑_{π s • z = z} Θ s`:
`‖∑ s, ψ (x ⬝ᵥ π s • z) * Θ s‖ ≤ min (√(q ^ |n|)) (√(|O'_x| * |O_z|)) * √(Y'_x * Y_z)`. -/
theorem norm_sum_addChar_orbit_le {G H n k : Type*}
    [Group G] [Fintype G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Fintype n] [DecidableEq n] [CommRing k] [Fintype k] [DecidableEq k]
    {ψ : AddChar k ℂ} (hψ : ψ.IsPrimitive) (π : G →* GL n k)
    {u : G → H} {Θ : G → ℝ} (hu : ∀ a b : G, ⟪u a, u b⟫_ℂ = (Θ (a⁻¹ * b) : ℂ))
    (x z : n → k) :
    let π' : G →* GL n k := invTransposeAut.comp π
    let Y' : ℝ := ∑ s : G with (π' s).val *ᵥ x = x, Θ s
    let Y : ℝ := ∑ s : G with (π s).val *ᵥ z = z, Θ s
    ‖∑ s : G, ψ (x ⬝ᵥ ((π s).val *ᵥ z)) * (Θ s : ℂ)‖ ≤
      min (Real.sqrt ((Fintype.card k : ℝ) ^ Fintype.card n))
          (Real.sqrt (((orbitFinset π' x).card : ℝ) * ((orbitFinset π z).card : ℝ))) *
      Real.sqrt (Y' * Y) := by
  dsimp only
  set π' : G →* GL n k := invTransposeAut.comp π
  set Y' : ℝ := ∑ s : G with (π' s).val *ᵥ x = x, Θ s
  set Y : ℝ := ∑ s : G with (π s).val *ᵥ z = z, Θ s
  set O' : Finset (n → k) := orbitFinset π' x
  set O : Finset (n → k) := orbitFinset π z
  set NΓ : ℝ := (Fintype.card G : ℝ)
  have hNΓ : 0 < NΓ := Nat.cast_pos.mpr (Fintype.card_pos (α := G))
  have hq : (0 : ℝ) < (Fintype.card k : ℝ) ^ Fintype.card n := by
    exact_mod_cast pow_pos Fintype.card_pos (Fintype.card n)
  -- Helper: group-shift sum identity for any `f : G → ℂ`
  have h_shift : ∀ f : G → ℂ, ∑ a : G, ∑ b : G, f (a⁻¹ * b) = (Fintype.card G : ℂ) * ∑ s : G, f s := by
    intro f
    have hrow : ∀ a : G, ∑ b : G, f (a⁻¹ * b) = ∑ s : G, f s := fun a ↦
      (Group.mulLeft_bijective a⁻¹).sum_comp f
    simp [hrow]
  -- Define orbit-grouped vectors `U' ξ = ∑_{π' a • x = ξ} u a` and `U η = ∑_{π b • z = η} u b`
  let U' (ξ : n → k) : H := ∑ a : G with (π' a).val *ᵥ x = ξ, u a
  let U (η : n → k) : H := ∑ b : G with (π b).val *ᵥ z = η, u b
  -- Exact squared norm sums: `∑_{ξ ∈ O'} ‖U' ξ‖² = |G| * Y'` and `∑_{η ∈ O} ‖U η‖² = |G| * Y`
  have h_orb_norm : ∀ (ρ : G →* GL n k) (w : n → k),
      ∑ ξ ∈ orbitFinset ρ w, ‖∑ a : G with (ρ a).val *ᵥ w = ξ, u a‖ ^ 2 =
        NΓ * ∑ s : G with (ρ s).val *ᵥ w = w, Θ s := by
    intro ρ w
    have h_inner_eq : ∀ ξ : n → k,
        ((‖∑ a : G with (ρ a).val *ᵥ w = ξ, u a‖ ^ 2 : ℝ) : ℂ) =
        ∑ a : G with (ρ a).val *ᵥ w = ξ, ∑ b : G with (ρ b).val *ᵥ w = ξ,
          (Θ (a⁻¹ * b) : ℂ) := by
      intro ξ
      have h_sq : ((‖∑ a : G with (ρ a).val *ᵥ w = ξ, u a‖ ^ 2 : ℝ) : ℂ) =
          ⟪∑ a : G with (ρ a).val *ᵥ w = ξ, u a, ∑ a : G with (ρ a).val *ᵥ w = ξ, u a⟫_ℂ := by
        rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), RCLike.ofReal_eq_complex_ofReal, ofReal_pow]
      rw [h_sq, sum_inner]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [inner_sum]
      exact Finset.sum_congr rfl fun b _ ↦ hu a b
    apply Complex.ofReal_injective
    rw [ofReal_sum, ofReal_mul, ofReal_sum]
    have h_step1 : ∑ ξ ∈ orbitFinset ρ w, ((‖∑ a : G with (ρ a).val *ᵥ w = ξ, u a‖ ^ 2 : ℝ) : ℂ) =
        ∑ a : G, ∑ b : G with (ρ b).val *ᵥ w = (ρ a).val *ᵥ w, (Θ (a⁻¹ * b) : ℂ) := by
      calc ∑ ξ ∈ orbitFinset ρ w, ((‖∑ a : G with (ρ a).val *ᵥ w = ξ, u a‖ ^ 2 : ℝ) : ℂ)
          = ∑ ξ ∈ orbitFinset ρ w, ∑ a : G with (ρ a).val *ᵥ w = ξ,
              ∑ b : G with (ρ b).val *ᵥ w = ξ, (Θ (a⁻¹ * b) : ℂ) :=
              Finset.sum_congr rfl fun ξ _ ↦ h_inner_eq ξ
        _ = ∑ ξ ∈ orbitFinset ρ w, ∑ a : G with (ρ a).val *ᵥ w = ξ,
              ∑ b : G with (ρ b).val *ᵥ w = (ρ a).val *ᵥ w, (Θ (a⁻¹ * b) : ℂ) := by
              refine Finset.sum_congr rfl fun ξ _ ↦ Finset.sum_congr rfl fun a ha ↦ ?_
              rw [(Finset.mem_filter.mp ha).2]
        _ = ∑ a : G, ∑ b : G with (ρ b).val *ᵥ w = (ρ a).val *ᵥ w, (Θ (a⁻¹ * b) : ℂ) := by
              exact Finset.sum_fiberwise_of_maps_to (g := fun a : G ↦ (ρ a).val *ᵥ w)
                (fun a _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ a)) _
    rw [h_step1]
    have h_cond : ∀ a b : G, (ρ b).val *ᵥ w = (ρ a).val *ᵥ w ↔ (ρ (a⁻¹ * b)).val *ᵥ w = w := by
      intro a b
      rw [map_mul, map_inv, Units.val_mul, ← mulVec_mulVec]
      constructor
      · intro h
        rw [h, mulVec_mulVec]
        change ((ρ a).inv * (ρ a).val) *ᵥ w = w
        rw [(ρ a).inv_val, one_mulVec]
      · intro h
        have h' := congrArg ((ρ a).val *ᵥ ·) h
        rw [mulVec_mulVec] at h'
        change ((ρ a).val * (ρ a).inv) *ᵥ ((ρ b).val *ᵥ w) = (ρ a).val *ᵥ w at h'
        rwa [(ρ a).val_inv, one_mulVec] at h'
    calc ∑ a : G, ∑ b : G with (ρ b).val *ᵥ w = (ρ a).val *ᵥ w, (Θ (a⁻¹ * b) : ℂ)
        = ∑ a : G, ∑ b : G, if (ρ (a⁻¹ * b)).val *ᵥ w = w then (Θ (a⁻¹ * b) : ℂ) else 0 := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.sum_filter]
            exact Finset.sum_congr rfl fun b _ ↦ by simp [h_cond a b]
      _ = (Fintype.card G : ℂ) * ∑ s : G, if (ρ s).val *ᵥ w = w then (Θ s : ℂ) else 0 :=
            h_shift (fun s ↦ if (ρ s).val *ᵥ w = w then (Θ s : ℂ) else 0)
      _ = (NΓ : ℂ) * ∑ s : G with (ρ s).val *ᵥ w = w, (Θ s : ℂ) := by
            rw [Finset.sum_filter]
            simp [NΓ]
  have hY'_sum : ∑ ξ ∈ O', ‖U' ξ‖ ^ 2 = NΓ * Y' := h_orb_norm π' x
  have hY_sum : ∑ η ∈ O, ‖U η‖ ^ 2 = NΓ * Y := h_orb_norm π z
  have hY'_nonneg : 0 ≤ Y' := by
    have : 0 ≤ NΓ * Y' := hY'_sum ▸ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    exact nonneg_of_mul_nonneg_right this hNΓ
  have hY_nonneg : 0 ≤ Y := by
    have : 0 ≤ NΓ * Y := hY_sum ▸ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    exact nonneg_of_mul_nonneg_right this hNΓ
  -- Express `NΓ * ∑ s, ψ(x ⬝ᵥ π s • z) * Θ s` as double orbit sum `∑_{ξ ∈ O'} ∑_{η ∈ O} ψ(ξ ⬝ᵥ η) ⟪U' ξ, U η⟫`
  have h_main_eq : (Fintype.card G : ℂ) * ∑ s : G, ψ (x ⬝ᵥ ((π s).val *ᵥ z)) * (Θ s : ℂ) =
      ∑ ξ ∈ O', ∑ η ∈ O, ψ (ξ ⬝ᵥ η) * ⟪U' ξ, U η⟫_ℂ := by
    rw [← h_shift (fun s ↦ ψ (x ⬝ᵥ ((π s).val *ᵥ z)) * (Θ s : ℂ))]
    have h_ab : ∀ a b : G,
        ψ (x ⬝ᵥ ((π (a⁻¹ * b)).val *ᵥ z)) * (Θ (a⁻¹ * b) : ℂ) =
        ψ (((π' a).val *ᵥ x) ⬝ᵥ ((π b).val *ᵥ z)) * ⟪u a, u b⟫_ℂ := by
      intro a b
      rw [hu a b, map_mul, map_inv]
      congr 2
      exact (invTranspose_dot (π a) (π b) x z).symm
    calc ∑ a : G, ∑ b : G, ψ (x ⬝ᵥ ((π (a⁻¹ * b)).val *ᵥ z)) * (Θ (a⁻¹ * b) : ℂ)
        = ∑ a : G, ∑ b : G, ψ (((π' a).val *ᵥ x) ⬝ᵥ ((π b).val *ᵥ z)) * ⟪u a, u b⟫_ℂ :=
            Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ h_ab a b
      _ = ∑ ξ ∈ O', ∑ a : G with (π' a).val *ᵥ x = ξ,
            ∑ b : G, ψ (((π' a).val *ᵥ x) ⬝ᵥ ((π b).val *ᵥ z)) * ⟪u a, u b⟫_ℂ := by
            exact (Finset.sum_fiberwise_of_maps_to (g := fun a : G ↦ (π' a).val *ᵥ x)
              (fun a _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ a)) _).symm
      _ = ∑ ξ ∈ O', ∑ a : G with (π' a).val *ᵥ x = ξ,
            ∑ η ∈ O, ∑ b : G with (π b).val *ᵥ z = η,
              ψ (ξ ⬝ᵥ η) * ⟪u a, u b⟫_ℂ := by
            refine Finset.sum_congr rfl fun ξ _ ↦ Finset.sum_congr rfl fun a ha ↦ ?_
            rw [(Finset.mem_filter.mp ha).2]
            rw [← Finset.sum_fiberwise_of_maps_to (g := fun b : G ↦ (π b).val *ᵥ z)
              (fun b _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ b))]
            refine Finset.sum_congr rfl fun η _ ↦ Finset.sum_congr rfl fun b hb ↦ ?_
            rw [(Finset.mem_filter.mp hb).2]
      _ = ∑ ξ ∈ O', ∑ η ∈ O, ψ (ξ ⬝ᵥ η) * ⟪U' ξ, U η⟫_ℂ := by
            refine Finset.sum_congr rfl fun ξ _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun η _ ↦ ?_
            simp only [U', U, sum_inner, inner_sum, Finset.mul_sum]
            exact Finset.sum_comm
  -- Reduce to proving both branches of `min`
  rw [min_mul_of_nonneg _ _ (Real.sqrt_nonneg _)]
  refine le_min ?_ ?_
  · -- Branch 1: Fourier/Parseval bound `√(q ^ |n|) * √(Y' * Y)` via `PiLp 2 (fun _ : n → k => H)`
    set r : ℝ := Real.sqrt ((Fintype.card k : ℝ) ^ Fintype.card n)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hq
    let X₁ : PiLp 2 (fun _ : n → k ↦ H) :=
      WithLp.toLp 2 fun ζ ↦ ∑ ξ ∈ O', (ψ (-(ξ ⬝ᵥ ζ)) / (r : ℂ)) • U' ξ
    let X₀ : PiLp 2 (fun _ : n → k ↦ H) :=
      WithLp.toLp 2 fun ζ ↦ if ζ ∈ O then U ζ else 0
    -- Inner product `⟪X₁, X₀⟫_ℂ = (NΓ / r) * ∑ s, ψ(...) * Θ s`
    have h_ip : ⟪X₁, X₀⟫_ℂ =
        ((Fintype.card G : ℂ) * ∑ s : G, ψ (x ⬝ᵥ ((π s).val *ᵥ z)) * (Θ s : ℂ)) / (r : ℂ) := by
      rw [h_main_eq, PiLp.inner_apply, Finset.sum_div]
      calc ∑ ζ : n → k, ⟪X₁ ζ, X₀ ζ⟫_ℂ
          = ∑ ζ ∈ O, ⟪∑ ξ ∈ O', (ψ (-(ξ ⬝ᵥ ζ)) / (r : ℂ)) • U' ξ, U ζ⟫_ℂ := by
              rw [← Finset.sum_subset (Finset.subset_univ O)]
              · refine Finset.sum_congr rfl fun ζ hζ ↦ by simp [X₁, X₀, hζ]
              · intro ζ _ hζ; simp [X₀, hζ]
        _ = ∑ ζ ∈ O, ∑ ξ ∈ O', (ψ (ξ ⬝ᵥ ζ) / (r : ℂ)) * ⟪U' ξ, U ζ⟫_ℂ := by
              refine Finset.sum_congr rfl fun ζ _ ↦ ?_
              rw [sum_inner]
              refine Finset.sum_congr rfl fun ξ _ ↦ ?_
              rw [inner_smul_left]
              congr 1
              simp only [map_div₀, Complex.conj_ofReal, ← AddChar.map_neg_eq_conj, neg_neg]
        _ = ∑ ξ ∈ O', (∑ η ∈ O, ψ (ξ ⬝ᵥ η) * ⟪U' ξ, U η⟫_ℂ) / (r : ℂ) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun ξ _ ↦ ?_
              rw [Finset.sum_div]
              exact Finset.sum_congr rfl fun η _ ↦ div_mul_eq_mul_div _ _ _
    -- Norm of `X₀`: `‖X₀‖² = NΓ * Y`
    have h_norm0 : ‖X₀‖ ^ 2 = NΓ * Y := by
      rw [← hY_sum, PiLp.norm_sq_eq_of_L2]
      rw [← Finset.sum_subset (Finset.subset_univ O)]
      · exact Finset.sum_congr rfl fun ζ hζ ↦ by simp [X₀, hζ]
      · intro ζ _ hζ; simp [X₀, hζ]
    -- Norm of `X₁`: `‖X₁‖² = NΓ * Y'` by character orthogonality
    have h_norm1 : ‖X₁‖ ^ 2 = NΓ * Y' := by
      apply Complex.ofReal_injective
      have hX1_sq : ((‖X₁‖ ^ 2 : ℝ) : ℂ) = ⟪X₁, X₁⟫_ℂ := by
        rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), RCLike.ofReal_eq_complex_ofReal, ofReal_pow]
      rw [← hY'_sum, ofReal_sum, hX1_sq, PiLp.inner_apply]
      calc ∑ ζ : n → k, ⟪X₁ ζ, X₁ ζ⟫_ℂ
          = ∑ ζ : n → k, ∑ ξ ∈ O', ∑ ξ' ∈ O',
              (ψ ((ξ - ξ') ⬝ᵥ ζ) / ((r : ℂ) ^ 2)) * ⟪U' ξ, U' ξ'⟫_ℂ := by
              refine Finset.sum_congr rfl fun ζ _ ↦ ?_
              simp only [X₁]
              rw [sum_inner]
              refine Finset.sum_congr rfl fun ξ _ ↦ ?_
              rw [inner_sum]
              refine Finset.sum_congr rfl fun ξ' _ ↦ ?_
              rw [inner_smul_left, inner_smul_right]
              have h_conj : starRingEnd ℂ (ψ (-(ξ ⬝ᵥ ζ)) / (r : ℂ)) = ψ (ξ ⬝ᵥ ζ) / (r : ℂ) := by
                simp [map_div₀, Complex.conj_ofReal, ← AddChar.map_neg_eq_conj]
              rw [h_conj]
              have h_mul : ψ (ξ ⬝ᵥ ζ) * ψ (-(ξ' ⬝ᵥ ζ)) = ψ ((ξ - ξ') ⬝ᵥ ζ) := by
                rw [← AddChar.map_add_eq_mul, sub_dotProduct, sub_eq_add_neg]
              calc ψ (ξ ⬝ᵥ ζ) / (r : ℂ) * (ψ (-(ξ' ⬝ᵥ ζ)) / (r : ℂ) * ⟪U' ξ, U' ξ'⟫_ℂ)
                  = (ψ (ξ ⬝ᵥ ζ) * ψ (-(ξ' ⬝ᵥ ζ))) / ((r : ℂ) ^ 2) * ⟪U' ξ, U' ξ'⟫_ℂ := by ring
                _ = ψ ((ξ - ξ') ⬝ᵥ ζ) / ((r : ℂ) ^ 2) * ⟪U' ξ, U' ξ'⟫_ℂ := by rw [h_mul]
        _ = ∑ ξ ∈ O', ∑ ξ' ∈ O',
              ((∑ ζ : n → k, ψ ((ξ - ξ') ⬝ᵥ ζ)) / ((r : ℂ) ^ 2)) * ⟪U' ξ, U' ξ'⟫_ℂ := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun ξ _ ↦ ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun ξ' _ ↦ ?_
              rw [← Finset.sum_mul, ← Finset.sum_div]
        _ = ∑ ξ ∈ O', ((‖U' ξ‖ ^ 2 : ℝ) : ℂ) := by
              refine Finset.sum_congr rfl fun ξ hξ ↦ ?_
              rw [Finset.sum_eq_single ξ]
              · rw [sub_self, sum_addChar_dotProduct_eq hψ, ite_eq_left rfl]
                have hr2 : ((r : ℂ) ^ 2) = (Fintype.card k : ℂ) ^ Fintype.card n := by
                  rw [← ofReal_pow, Real.sq_sqrt hq.le]
                  push_cast; rfl
                rw [hr2, div_self (by exact_mod_cast hq.ne'), one_mul,
                  inner_self_eq_norm_sq_to_K (𝕜 := ℂ), RCLike.ofReal_eq_complex_ofReal, ofReal_pow]
              · intro ξ' _ hne
                rw [sum_addChar_dotProduct_eq hψ, ite_eq_right (sub_ne_zero.mpr hne.symm), zero_div,
                  zero_mul]
              · intro h; exact (h hξ).elim
    -- Cauchy–Schwarz `‖⟪X₁, X₀⟫_ℂ‖ ≤ ‖X₁‖ * ‖X₀‖`
    have h_cs : ‖⟪X₁, X₀⟫_ℂ‖ ≤ ‖X₁‖ * ‖X₀‖ := norm_inner_le_norm X₁ X₀
    rw [h_ip, norm_div, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr_pos] at h_cs
    have h_nrm_prod : ‖X₁‖ * ‖X₀‖ = NΓ * Real.sqrt (Y' * Y) := by
      refine (sq_eq_sq₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (mul_nonneg hNΓ.le (Real.sqrt_nonneg _))).mp ?_
      rw [mul_pow, mul_pow, h_norm1, h_norm0, Real.sq_sqrt (mul_nonneg hY'_nonneg hY_nonneg)]
      ring
    rw [h_nrm_prod, div_le_iff₀ hr_pos] at h_cs
    have h_final : NΓ * ‖∑ s : G, ψ (x ⬝ᵥ ((π s).val *ᵥ z)) * (Θ s : ℂ)‖ ≤
        NΓ * (r * Real.sqrt (Y' * Y)) := by
      calc NΓ * ‖∑ s : G, ψ (x ⬝ᵥ ((π s).val *ᵥ z)) * (Θ s : ℂ)‖
          ≤ NΓ * Real.sqrt (Y' * Y) * r := h_cs
        _ = NΓ * (r * Real.sqrt (Y' * Y)) := by ring
    exact le_of_mul_le_mul_left h_final hNΓ
  · -- Branch 2: Orbit-compressed bound `√(|O'| * |O|) * √(Y' * Y)` via Cauchy–Schwarz on `O'` and `O`
    have h_tri : ‖(Fintype.card G : ℂ) * ∑ s : G, ψ (x ⬝ᵥ ((π s).val *ᵥ z)) * (Θ s : ℂ)‖ ≤
        (∑ ξ ∈ O', ‖U' ξ‖) * (∑ η ∈ O, ‖U η‖) := by
      rw [h_main_eq]
      calc ‖∑ ξ ∈ O', ∑ η ∈ O, ψ (ξ ⬝ᵥ η) * ⟪U' ξ, U η⟫_ℂ‖
          ≤ ∑ ξ ∈ O', ‖∑ η ∈ O, ψ (ξ ⬝ᵥ η) * ⟪U' ξ, U η⟫_ℂ‖ := norm_sum_le _ _
        _ ≤ ∑ ξ ∈ O', ∑ η ∈ O, ‖ψ (ξ ⬝ᵥ η) * ⟪U' ξ, U η⟫_ℂ‖ :=
              Finset.sum_le_sum fun ξ _ ↦ norm_sum_le _ _
        _ ≤ ∑ ξ ∈ O', ∑ η ∈ O, ‖U' ξ‖ * ‖U η‖ := by
              refine Finset.sum_le_sum fun ξ _ ↦ Finset.sum_le_sum fun η _ ↦ ?_
              rw [norm_mul, norm_addChar_eq_one, one_mul]
              exact norm_inner_le_norm _ _
        _ = (∑ ξ ∈ O', ‖U' ξ‖) * (∑ η ∈ O, ‖U η‖) := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun ξ _ ↦ (Finset.mul_sum ..).symm
    have h_cs_O' : (∑ ξ ∈ O', ‖U' ξ‖) ^ 2 ≤ (O'.card : ℝ) * (NΓ * Y') := by
      rw [← hY'_sum]
      have h := Finset.sum_mul_sq_le_sq_mul_sq O' (fun _ ↦ (1 : ℝ)) (fun ξ ↦ ‖U' ξ‖)
      simpa using h
    have h_cs_O : (∑ η ∈ O, ‖U η‖) ^ 2 ≤ (O.card : ℝ) * (NΓ * Y) := by
      rw [← hY_sum]
      have h := Finset.sum_mul_sq_le_sq_mul_sq O (fun _ ↦ (1 : ℝ)) (fun η ↦ ‖U η‖)
      simpa using h
    have h_sq_prod : ((∑ ξ ∈ O', ‖U' ξ‖) * (∑ η ∈ O, ‖U η‖)) ^ 2 ≤
        (NΓ * (Real.sqrt ((O'.card : ℝ) * (O.card : ℝ)) * Real.sqrt (Y' * Y))) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow,
        Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
        Real.sq_sqrt (mul_nonneg hY'_nonneg hY_nonneg)]
      have hmul := mul_le_mul h_cs_O' h_cs_O (sq_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hNΓ.le hY'_nonneg))
      linarith [show (O'.card : ℝ) * (NΓ * Y') * ((O.card : ℝ) * (NΓ * Y)) =
        NΓ ^ 2 * ((O'.card : ℝ) * (O.card : ℝ) * (Y' * Y)) by ring]
    have h_lin : (∑ ξ ∈ O', ‖U' ξ‖) * (∑ η ∈ O, ‖U η‖) ≤
        NΓ * (Real.sqrt ((O'.card : ℝ) * (O.card : ℝ)) * Real.sqrt (Y' * Y)) :=
      (sq_le_sq₀ (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) (by positivity)).mp h_sq_prod
    have h_all := h_tri.trans h_lin
    rw [norm_mul, Complex.norm_natCast] at h_all
    exact le_of_mul_le_mul_left h_all hNΓ


/-- Product primitive characters retain all nonzero ideals, including the two
coordinate ideals. No common residue characteristic is required. -/
def productChar {R S : Type*} [CommRing R] [CommRing S]
    (ψ : AddChar R ℂ) (χ : AddChar S ℂ) : AddChar (R × S) ℂ where
  toFun x := ψ x.1 * χ x.2
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by simp only [Prod.fst_add,Prod.snd_add,AddChar.map_add_eq_mul]; ring

theorem productChar_primitive {R S : Type*} [CommRing R] [CommRing S]
    {ψ : AddChar R ℂ} {χ : AddChar S ℂ} (hψ : ψ.IsPrimitive) (hχ : χ.IsPrimitive) :
    (productChar ψ χ).IsPrimitive := by
  intro a ha h
  have hf : ∀ x : R, ψ (a.1*x) = 1 := by
    intro x
    have hh := DFunLike.congr_fun h (x,0)
    simpa [AddChar.mulShift_apply,productChar,mul_comm] using hh
  have hs : ∀ y : S, χ (a.2*y) = 1 := by
    intro y
    have hh := DFunLike.congr_fun h (0,y)
    simpa [AddChar.mulShift_apply,productChar,mul_comm] using hh
  have h0 : a.1=0 := by
    by_contra hn
    apply hψ hn
    ext x
    simpa only [AddChar.mulShift_apply,AddChar.one_apply,mul_comm] using hf x
  have h1 : a.2=0 := by
    by_contra hn
    apply hχ hn
    ext y
    simpa only [AddChar.mulShift_apply,AddChar.one_apply,mul_comm] using hs y
  exact ha (Prod.ext h0 h1)


end A32.ProductFieldFourier
