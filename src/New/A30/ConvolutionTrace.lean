-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import New.A30.Mixed

noncomputable section
open Complex Module LinearMap LinearIsometryEquiv Finset Fintype
open scoped InnerProductSpace
namespace New

private noncomputable def traceRightAction {G H V : Type*} [Group G] [Group H] [Fintype H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] (φ : G →* H) :
    Representation ℂ G (PiLp 2 fun _ : H ↦ V) :=
  { toFun t := (piLpCongrLeft 2 ℂ V (Equiv.mulRight (φ t)⁻¹)).toLinearEquiv.toLinearMap
    map_one' := by
      ext f s
      change f (s * (φ 1)⁻¹⁻¹) = f s
      simp
    map_mul' t u := by
      ext f s
      change f (s * (φ (t*u))⁻¹⁻¹) = f (s * (φ t)⁻¹⁻¹ * (φ u)⁻¹⁻¹)
      simp [mul_assoc] }

private lemma traceRightAction_apply {G H V : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] (φ : G →* H) (x : MonoidAlgebra ℂ G)
    (v : PiLp 2 fun _ : H ↦ V) (s : H) :
    (traceRightAction φ).asAlgebraHom x v s = ∑ t, x.coeff t • v (s * φ t) := by
  simp [traceRightAction, asAlgebraHom_eq_sum]

private lemma traceRightAction_unitary {G H V : Type*} [Group G] [Group H] [Fintype H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] (φ : G →* H)
    (s : G) (v w : PiLp 2 fun _ : H ↦ V) :
    ⟪traceRightAction φ s v, traceRightAction φ s w⟫_ℂ = ⟪v,w⟫_ℂ :=
  (piLpCongrLeft 2 ℂ V (Equiv.mulRight (φ s)⁻¹)).inner_map_map v w

private lemma traceCut_inner {G H : Type*} {U : Type} [Group G] [Group H] [Fintype G] [Fintype H]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U]
    (φ : G →* H) (B : Subgroup H) (r f : H → U →ₗ[ℂ] U)
    (hr0 : ∀ s ∉ B, r s = 0)
    (hunit : ∀ s ∈ B, (r s).adjoint ∘ₗ r s = 1)
    (heq : ∀ s ∈ B, ∀ t, f (s * φ t) = r s ∘ₗ f (φ t))
    (x : MonoidAlgebra ℂ G) :
    ⟪WithLp.toLp 2 (fun s ↦ hilbertSchmidtVector (r s)),
      (traceRightAction φ).asAlgebraHom x
      (WithLp.toLp 2 (fun s ↦ hilbertSchmidtVector (f s)))⟫_ℂ =
       (Nat.card B : ℂ) * ∑ t, x.coeff t * trace ℂ U (f (φ t)) := by
  classical
  rw [PiLp.inner_apply]
  have hpoint (s : H) :
      ⟪hilbertSchmidtVector (r s), ∑ t, x.coeff t • hilbertSchmidtVector (f (s * φ t))⟫_ℂ =
      if s ∈ B then ∑ t, x.coeff t * trace ℂ U (f (φ t)) else 0 := by
    split_ifs with h
    · simp only [inner_sum, inner_smul_right, heq s h, inner_hilbertSchmidtVector,
        ← comp_assoc, hunit s h, End.one_eq_id, id_comp]
    · simp [hr0 s h]
  simp only [traceRightAction_apply, hpoint, ← sum_filter, sum_const, nsmul_eq_mul,
    ← Fintype.card_subtype, Nat.card_eq_fintype_card]
/-- A central cut of a strip error costs its model trace share. The square is
weighted by the size of the finite subgroup carrying the unitary model. -/
theorem traceCut_error_sq_le {G H U : Type} [Group G] [Group H] [Fintype G] [Fintype H]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U]
    (φ : G →* H) (B : Subgroup H) (r f : H → U →ₗ[ℂ] U)
    (hr0 : ∀ s ∉ B, r s = 0)
    (hunit : ∀ s ∈ B, (r s).adjoint ∘ₗ r s = 1)
    (hr : ∀ s ∈ B, ∀ t, r (s * φ t) = r s ∘ₗ r (φ t))
    (hf : ∀ s ∈ B, ∀ t, f (s * φ t) = r s ∘ₗ f (φ t))
    (x : MonoidAlgebra ℂ G) (hx : IsCentralProj x) :
    (Nat.card B : ℝ) * ‖∑ t, x.coeff t * trace ℂ U (f (φ t))‖^2 ≤
      (∑ t, x.coeff t * trace ℂ U (r (φ t))).re * ∑ s, hilbertSchmidtNorm (f s)^2 := by
  let a := WithLp.toLp 2 (fun s ↦ hilbertSchmidtVector (r s))
  let z := WithLp.toLp 2 (fun s ↦ hilbertSchmidtVector (f s))
  let T := (traceRightAction (V := PiLp 2 fun _ : Fin (finrank ℂ U) ↦ U) φ).asAlgebraHom x
  have hT : T.IsSymmetricProjection := hx.isSymmetricProjection (traceRightAction_unitary φ)
  have hsymm (v w : _) : ⟪T v, w⟫_ℂ = ⟪v, T w⟫_ℂ := hT.isSymmetric v w
  have hTa : ⟪T a, T a⟫_ℂ = ⟪a, T a⟫_ℂ := by
    rw [hsymm, ← End.mul_apply, hT.isIdempotentElem.eq]
  have hrr := traceCut_inner φ B r r hr0 hunit hr x
  have hrz := traceCut_inner φ B r f hr0 hunit hf x
  change ⟪a,T a⟫_ℂ = _ at hrr
  change ⟪a,T z⟫_ℂ = _ at hrz
  have hnorm : ‖T a‖^2 = (Nat.card B : ℝ) * (∑ t, x.coeff t * trace ℂ U (r (φ t))).re := by
    have ht := congrArg Complex.re (hTa.trans hrr)
    simpa [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow] using ht
  have hsum : ‖z‖^2 = ∑ s, hilbertSchmidtNorm (f s)^2 := PiLp.norm_sq_eq_of_L2 _ z
  have hcs := norm_inner_le_norm (𝕜 := ℂ) (T a) z
  rw [hsymm, hrz, norm_mul, Complex.norm_natCast] at hcs
  have hs := pow_le_pow_left₀ (by positivity) hcs 2
  rw [mul_pow, mul_pow, hnorm, hsum] at hs
  have hn : (0 : ℝ) < Nat.card B := Nat.cast_pos.mpr Nat.card_pos
  apply le_of_mul_le_mul_left (a := (Nat.card B : ℝ)) _ hn
  nlinarith only [hs]
end New
