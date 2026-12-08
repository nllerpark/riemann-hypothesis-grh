-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Determinants.StructuralResidualBounds

/-! Direct actual residual-vector packing in every common lattice corank.
No phase orbit, fixed Gram, or nonzero discriminant is needed for this count. -/
noncomputable section
open scoped Classical
namespace New.Filling
open Matrix NumberField Finset Complex Module ENNReal
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

theorem a32_class_complement_packing [S.IsAdmissible]
    {c : S.Classes} {r l : ℕ} {y : Matrix 𝔰.κ (Fin r) E}
    (hy : HasLeftInv y) (hr : r+l=𝔰.k) (A : Set (𝔰.κ → E)) {R : ℝ} (hR : 0 ≤ R)
    (hint : ∀ x ∈ A,((↑) : E → 𝔸f E) ∘ x ∈ S.classLatticeX₀ c)
    (horth : ∀ x ∈ A,x ∈ yᴴ.mulVecLin.ker)
    (hbound : ∀ x ∈ A,‖a32ArchVector x‖ ≤ R) :
    A.encard ≤ ENNReal.ofReal ((1+2*R*S.b)^(2*Core.numInfPlaces E*l)) := by
  let F (x : A) : a32ResidualSpace y := a32ResidualPoint y x.val (horth x.val x.property)
  have hsep : (Set.univ : Set A).Pairwise (fun x x' => S.b⁻¹ ≤ ‖F x-F x'‖) := by
    intro x _ x' _ hne
    rw [a32_residualPoint_sub_norm]
    exact S.a32_arch_class_spacing (hint x x.property) (hint x' x'.property)
      (Subtype.val_injective.ne hne)
  have hb : ∀ x ∈ (Set.univ : Set A),‖F x‖ ≤ R := by
    intro x _
    rw [a32_residualPoint_norm]
    exact hbound x x.property
  have h := New.encard_le_of_separated (inv_pos.mpr S.b_pos) hR hsep hb
  simpa only [Set.encard_univ,ENat.card_coe_set_eq,
    a32_residualSpace_finrank hy hr,div_inv_eq_mul] using h

theorem a32_near_residual_image_count [S.IsAdmissible]
    {c : S.Classes} {r l : ℕ} {y : Matrix 𝔰.κ (Fin r) E}
    {a : GL (Fin r) (𝔸f E)} (hy : HasLeftInv y) (hr : r+l=𝔰.k)
    {B : Set (S.Classes × S.G E)}
    (hnear : ∀ p ∈ B,S.IsNear p.2)
    (hover : ∀ p ∈ B,∃ s,p.2 ∈ S.termsOver c s p.1)
    (hL : ∀ p ∈ B,colLattice (Ô E) (finAdeleMatrix y*a.val) ≤ S.termLattice c p.1 p.2) :
    ((fun p : S.Classes × S.G E => S.a32CofactorResidual p.2) '' B).encard ≤
      ENNReal.ofReal (S.b^((148*𝔰.n^2+60*𝔰.n+4)*Core.numInfPlaces E*l)) := by
  let A := (fun p : S.Classes × S.G E => S.a32CofactorResidual p.2) '' B
  let C := (fun x : 𝔰.κ → E => (S.N:E) • x) '' A
  have hN : (S.N:E) ≠ 0 := by exact_mod_cast S.N_prime.ne_zero
  have hNinj : Function.Injective (fun x : 𝔰.κ → E => (S.N:E) • x) := by
    intro x x' he
    ext i
    exact mul_left_cancel₀ hN (congrFun he i)
  have hcard : C.encard=A.encard := hNinj.injOn.encard_image
  have hbound := S.a32_class_complement_packing (c := c) hy hr C
    (show 0 ≤ S.b^(74*𝔰.n^2+30*𝔰.n) by positivity [S.b_pos])
    (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_)
  · have hR : 1 ≤ S.b^(74*𝔰.n^2+30*𝔰.n) := one_le_pow₀ S.one_le_b
    have h3 : (3:ℝ) ≤ S.b := (by norm_num : (3:ℝ) ≤ 1000).trans S.thousand_le_b
    have hb : 1+2*S.b^(74*𝔰.n^2+30*𝔰.n)*S.b ≤ S.b^(74*𝔰.n^2+30*𝔰.n+2) := by
      have hRb : 1 ≤ S.b^(74*𝔰.n^2+30*𝔰.n)*S.b :=
        one_le_mul_of_one_le_of_one_le hR S.one_le_b
      calc _ ≤ 3*(S.b^(74*𝔰.n^2+30*𝔰.n)*S.b) := by linarith
        _ ≤ S.b*(S.b^(74*𝔰.n^2+30*𝔰.n)*S.b) :=
          mul_le_mul_of_nonneg_right h3 (by positivity [S.b_pos])
        _ = _ := by rw [pow_add S.b (74*𝔰.n^2+30*𝔰.n) 2,pow_two]; ring
    rw [hcard] at hbound
    refine hbound.trans (ENNReal.ofReal_le_ofReal ?_)
    calc _ ≤ (S.b^(74*𝔰.n^2+30*𝔰.n+2))^(2*Core.numInfPlaces E*l) :=
        pow_le_pow_left₀ (by positivity [S.b_pos]) hb _
      _ = _ := by rw [← pow_mul]; congr 1; ring
  · obtain ⟨z,⟨p,hp,rfl⟩,rfl⟩ := hx
    obtain ⟨s,hs⟩ := hover p hp
    exact S.a32_N_cofactor_residual_mem hs
  · obtain ⟨z,⟨p,hp,rfl⟩,rfl⟩ := hx
    obtain ⟨w,hw⟩ := exists_isLift (hL p hp)
    exact yᴴ.mulVecLin.ker.smul_mem (S.N:E) (hw.a32_cofactor_residual_mem S)
  · obtain ⟨z,⟨p,hp,rfl⟩,rfl⟩ := hx
    exact S.a32_scaled_residual_arch_bound (hnear p hp)

end New.Filling
