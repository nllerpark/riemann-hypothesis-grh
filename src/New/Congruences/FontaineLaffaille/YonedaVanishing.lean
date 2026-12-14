/-
Copyright (c) 2026 Park Junhu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Park Junhu
-/
import Lib.ClassField.LocalDuality.CrystallineDuality
import New.Congruences.FontaineLaffaille.ThreeStepExtension

/-!
# Yoneda-Product Vanishing to Galois Cup-Product Vanishing & Small-Weight Spread

Formalizes the two endpoint bridges of Park Junhu's `local:fl-zero` argument in
`manuscript/sections/galois_local_derivation.tex`:

1. `small_weight_spread_le_sub_two` (lines 117–120): Under the `CrystallineSizes`
   inequalities and `2 * b < p` (which holds whenever `p ∤ MJ` since `(2b)! ∣ J`),
   proves the joint Fontaine–Laffaille weight-spread inequality
   `b + δ + W + 2 * η + 1 ≤ p - 2`.
2. `ThreeStepGalExtension` and `isCupCoboundary_of_threeStepGalExtension` (lines 174–189):
   Given `Y L : GalLattice O Γ`, `P : Pairing Y L`, 1-cocycles `y : Γ → Y` and
   `x : Γ → L`, and a continuous 3-step `ℤ_[p]`-linear `Γ`-extension `W` realizing the
   vanishing of the Yoneda product of the mod-`p^m` extension for `y` with the pullback
   along `P.modPairing` of the dual extension for `x`, explicitly constructs the continuous
   1-cochain (incorporating graded commutativity `d(g) = P.modPairing (y g) (x g)`) and
   proves `P.IsCupCoboundary y x` in `New.B2 (unitsRep.comp toGp)`.
-/

noncomputable section

namespace New.Congruences.FontaineLaffaille

open New New.Period New.Lift

section WeightSpread

/-- **Fontaine–Laffaille Weight-Spread Bound (`galois_local_derivation.tex:117-120`):**
Under the `CrystallineSizes` parameter inequalities and `2 * b < p` (which holds whenever
`p ∤ MJ` since `(2b)! ∣ J`), the joint Hodge–Tate weight spread of the two crystalline
extensions `V_y` and `V_x^∨(1)` is at most `p - 2`. -/
theorem small_weight_spread_le_sub_two {Q h G b δ η W p : ℕ}
    (hQ_pos : 0 < Q)
    (hη : 99 * ((η + W) * Q + η + h) ≤ h ^ 3)
    (hG : 99 * h ^ 3 ≤ G)
    (hb : 99 * (G * h ^ 3 + G) ≤ b)
    (hδ : δ < η)
    (hp : 2 * b < p) :
    b + δ + W + 2 * η + 1 ≤ p - 2 := by
  have h1 : 99 * (η + W) ≤ h ^ 3 := by nlinarith
  have h2 : 99 * (η + W) ≤ G := by nlinarith
  have h3 : 99 * G ≤ b := by nlinarith
  omega

end WeightSpread

section YonedaToCup

variable {p : ℕ} [ThePrime p] {Γ : Type} [Group Γ] [OverGp Γ p] [TopologicalSpace Γ]
  {O : CoeffRing p}

/-- Modulo `p ^ P.exponent`, `P.modPairing` is `Γ`-equivariant into the cyclotomic
twist `ℤ_p / p^m (1)`. -/
lemma modPairing_equivariant {Y L : GalLattice O Γ} (P : Pairing Y L)
    (g : Γ) (y : Y.Carrier) (l : L.Carrier) :
    P.modPairing (Y.ρ g y) (L.ρ g l) =
      (cyclotomicGp (toGp g)).val • P.modPairing y l := by
  have hcov := P.pow_smul_cocycle g
  have hval' := congrArg (fun f : (Y.tensor L).tateDual.Carrier =>
    P.toZp (f ((Y.ρ g y) ⊗ₜ[O] (L.ρ g l)))) hcov
  have hinv_tprod : (Y.tensor L).ρ g⁻¹ ((Y.ρ g y) ⊗ₜ[O] (L.ρ g l)) = y ⊗ₜ[O] l := by
    simp only [GalLattice.tensor, Representation.tprod_apply, TensorProduct.map_tmul]
    have hy : Y.ρ g⁻¹ (Y.ρ g y) = y := by
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
    have hl : L.ρ g⁻¹ (L.ρ g l) = l := by
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
    rw [hy, hl]
  have hact : (Y.tensor L).tateDual.ρ g P.integralForm ((Y.ρ g y) ⊗ₜ[O] (L.ρ g l)) =
      (cyclotomicGp (toGp g)).val • P.integralForm (y ⊗ₜ[O] l) := by
    change (actionRep O O χ g) (P.integralForm ((Y.tensor L).ρ g⁻¹ ((Y.ρ g y) ⊗ₜ[O] (L.ρ g l)))) = _
    rw [hinv_tprod]
    rfl
  rw [LinearMap.sub_apply, LinearMap.smul_apply, map_sub, hact, map_nsmul, map_smul] at hval'
  have hq : Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ P.exponent})
      ((cyclotomicGp (toGp g)).val • P.toZp (P.integralForm (y ⊗ₜ[O] l)) -
        P.toZp (P.integralForm ((Y.ρ g y) ⊗ₜ[O] (L.ρ g l)))) = 0 := by
    rw [← hval', map_nsmul]
    exact Selmer.nsmul_quot_eq_zero dvd_rfl _
  rw [map_sub, sub_eq_zero] at hq
  exact hq.symm

/-- A three-step `ℤ_[p]`-linear `Γ`-module `W` realizing the vanishing of the
Yoneda product of the mod-`p^m` extension for `y` and the pullback along `P.modPairing`
of the dual extension for `x` (`galois_local_derivation.tex:174-183`).

No coboundary witness is assumed as a field: `W` carries only the `Γ`-action,
the injective `ℤ_[p]`-linear map `ιA : ℤ_p/p^m(1) → W`, the section `sB : Y → W` of the
pulled-back extension `E₁`, and a single lift `w₀ ∈ W` of `1 ∈ ℤ_p/p^m`. -/
structure ThreeStepGalExtension {Y L : GalLattice O Γ} (P : Pairing Y L)
    (y : Γ → Y.Carrier) (x : Γ → L.Carrier) where
  W : Type*
  [addCommGroup : AddCommGroup W]
  [module : Module ℤ_[p] W]
  ρW : Representation ℤ_[p] Γ W
  ιA : QuotSpan ((p : ℤ_[p]) ^ P.exponent) →ₗ[ℤ_[p]] W
  ιA_inj : Function.Injective ιA
  ιA_equivariant : ∀ (g : Γ) (a : QuotSpan ((p : ℤ_[p]) ^ P.exponent)),
    ρW g (ιA a) = ιA ((cyclotomicGp (toGp g)).val • a)
  sB : Y.Carrier →ₗ[ℤ_[p]] W
  sB_cocycle : ∀ (g : Γ) (b : Y.Carrier),
    ρW g (sB b) - sB (Y.ρ g b) = ιA (P.modPairing (Y.ρ g b) (x g))
  w₀ : W
  c : Γ → QuotSpan ((p : ℤ_[p]) ^ P.exponent)
  c_continuous : Continuous (fun g : Γ => zmodPowToUnits P.exponent (c g))
  w₀_coboundary : ∀ g : Γ, ρW g w₀ - w₀ = sB (y g) + ιA (c g)

attribute [instance] ThreeStepGalExtension.addCommGroup ThreeStepGalExtension.module

/-- **Yoneda-Product Vanishing Implies Galois Cup-Product Vanishing
(`galois_local_derivation.tex:174-189`):**
If `y` and `x` are 1-cocycles whose mod-`p^m` extensions fit into a `ThreeStepGalExtension`
and `g ↦ zmodPowToUnits P.exponent (P.modPairing (y g) (x g))` is continuous, then
`P.IsCupCoboundary y x` holds in `New.B2 (unitsRep.comp toGp)`. -/
theorem isCupCoboundary_of_threeStepGalExtension
    {Y L : GalLattice O Γ} (P : Pairing Y L)
    {y : Γ → Y.Carrier} {x : Γ → L.Carrier}
    (hy_cocycle : ∀ g h : Γ, y (g * h) = y g + Y.ρ g (y h))
    (hx_cocycle : ∀ g h : Γ, x (g * h) = x g + L.ρ g (x h))
    (hdiag_cont : Continuous (fun g : Γ => zmodPowToUnits P.exponent (P.modPairing (y g) (x g))))
    (ext : ThreeStepGalExtension P y x) :
    P.IsCupCoboundary y x := by
  -- Step 1: From `ρW (g * h) w₀ = ρW g (ρW h w₀)`, extract the Yoneda connecting identity:
  -- `P.modPairing (Y.ρ g (y h)) (x g) = c (g * h) - c g - χ(g) • c h`.
  have hyoneda : ∀ g h : Γ,
      P.modPairing (Y.ρ g (y h)) (x g) =
        ext.c (g * h) - ext.c g - (cyclotomicGp (toGp g)).val • ext.c h := by
    intro g h
    apply ext.ιA_inj
    have h1 : ext.ρW (g * h) ext.w₀ - ext.w₀ =
        ext.sB (y g) + ext.sB (Y.ρ g (y h)) + ext.ιA (ext.c (g * h)) := by
      rw [ext.w₀_coboundary (g * h), hy_cocycle g h, map_add]
    have h2 : ext.ρW (g * h) ext.w₀ - ext.w₀ =
        ext.sB (y g) + ext.ρW g (ext.sB (y h)) +
          ext.ιA (ext.c g) + ext.ιA ((cyclotomicGp (toGp g)).val • ext.c h) := by
      have hgh : ext.ρW (g * h) ext.w₀ - ext.ρW g ext.w₀ =
          ext.ρW g (ext.sB (y h)) + ext.ιA ((cyclotomicGp (toGp g)).val • ext.c h) := by
        have hstep := congrArg (ext.ρW g) (ext.w₀_coboundary h)
        rw [map_sub, map_add, ← Module.End.mul_apply, ← map_mul, ext.ιA_equivariant] at hstep
        exact hstep
      have hg := ext.w₀_coboundary g
      calc ext.ρW (g * h) ext.w₀ - ext.w₀
          = (ext.ρW (g * h) ext.w₀ - ext.ρW g ext.w₀) + (ext.ρW g ext.w₀ - ext.w₀) := by abel
        _ = (ext.ρW g (ext.sB (y h)) + ext.ιA ((cyclotomicGp (toGp g)).val • ext.c h)) +
            (ext.sB (y g) + ext.ιA (ext.c g)) := by rw [hgh, hg]
        _ = ext.sB (y g) + ext.ρW g (ext.sB (y h)) +
            ext.ιA (ext.c g) + ext.ιA ((cyclotomicGp (toGp g)).val • ext.c h) := by abel
    have hdiff : ext.ρW g (ext.sB (y h)) - ext.sB (Y.ρ g (y h)) =
        ext.ιA (ext.c (g * h)) - ext.ιA (ext.c g) -
          ext.ιA ((cyclotomicGp (toGp g)).val • ext.c h) := by
      have heq := h1.symm.trans h2
      calc ext.ρW g (ext.sB (y h)) - ext.sB (Y.ρ g (y h))
          = (ext.sB (y g) + ext.ρW g (ext.sB (y h)) + ext.ιA (ext.c g) +
              ext.ιA ((cyclotomicGp (toGp g)).val • ext.c h)) -
            ext.sB (y g) - ext.sB (Y.ρ g (y h)) - ext.ιA (ext.c g) -
            ext.ιA ((cyclotomicGp (toGp g)).val • ext.c h) := by abel
        _ = (ext.sB (y g) + ext.sB (Y.ρ g (y h)) + ext.ιA (ext.c (g * h))) -
            ext.sB (y g) - ext.sB (Y.ρ g (y h)) - ext.ιA (ext.c g) -
            ext.ιA ((cyclotomicGp (toGp g)).val • ext.c h) := by rw [← heq]
        _ = ext.ιA (ext.c (g * h)) - ext.ιA (ext.c g) -
            ext.ιA ((cyclotomicGp (toGp g)).val • ext.c h) := by abel
    rw [ext.sB_cocycle g (y h)] at hdiff
    simpa [map_sub] using hdiff
  -- Step 2: Graded commutativity in degrees (1, 1):
  -- `d(g) = P.modPairing (y g) (x g)` has coboundary `-P.modPairing (y g) (L.ρ g (x h)) - P.modPairing (Y.ρ g (y h)) (x g)`.
  let d : Γ → QuotSpan ((p : ℤ_[p]) ^ P.exponent) := fun g => P.modPairing (y g) (x g)
  have hd_cob : ∀ g h : Γ,
      (cyclotomicGp (toGp g)).val • d h - d (g * h) + d g =
        -P.modPairing (y g) (L.ρ g (x h)) - P.modPairing (Y.ρ g (y h)) (x g) := by
    intro g h
    dsimp only [d]
    rw [← modPairing_equivariant P g (y h) (x h), hy_cocycle g h, hx_cocycle g h,
      map_add (P.modPairing (y g + Y.ρ g (y h))),
      map_add P.modPairing, LinearMap.add_apply, LinearMap.add_apply]
    abel
  -- Step 3: Combine `c_tot g := ext.c g - d g`; its coboundary equals `P.modPairing (y g) (L.ρ g (x h))`.
  let c_tot : Γ → QuotSpan ((p : ℤ_[p]) ^ P.exponent) := fun g => ext.c g - d g
  have hcob_mod : ∀ g h : Γ,
      P.modPairing (y g) (L.ρ g (x h)) =
        (cyclotomicGp (toGp g)).val • c_tot h - c_tot (g * h) + c_tot g := by
    intro g h
    have h1 := hyoneda g h
    have h2 := hd_cob g h
    dsimp only [c_tot]
    rw [smul_sub]
    have h3 : -P.modPairing (y g) (L.ρ g (x h)) =
        (cyclotomicGp (toGp g)).val • d h - d (g * h) + d g +
          (ext.c (g * h) - ext.c g - (cyclotomicGp (toGp g)).val • ext.c h) := by
      rw [← h1, h2]; abel
    have h4 := congrArg Neg.neg h3
    simpa [neg_neg, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h4
  -- Step 4: Push forward along `zmodPowToUnits P.exponent` to `New.B2 (unitsRep.comp toGp)`.
  refine ⟨fun g => zmodPowToUnits P.exponent (c_tot g), ?_, ?_⟩
  · have hfun : (fun g : Γ => zmodPowToUnits P.exponent (c_tot g)) =
        fun g : Γ => zmodPowToUnits P.exponent (ext.c g) - zmodPowToUnits P.exponent (d g) := by
      funext g
      exact map_sub (zmodPowToUnits P.exponent) (ext.c g) (d g)
    rw [hfun]
    exact ext.c_continuous.sub hdiag_cont
  · intro g h
    dsimp only
    rw [hcob_mod g h, map_add, map_sub]
    have hact : zmodPowToUnits P.exponent ((cyclotomicGp (toGp g)).val • c_tot h) =
        (unitsRep.comp toGp) g (zmodPowToUnits P.exponent (c_tot h)) := by
      simpa using map_cyclotomicGp_smul (zmodPowToUnits P.exponent)
        (nsmul_zmodPowToUnits (m := P.exponent)) (c_tot h) (toGp g)
    rw [hact]

end YonedaToCup

end New.Congruences.FontaineLaffaille
