/-
Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
-/
import New.Congruences.FontaineLaffaille.CyclicTameObstruction

/-!
# Periods of a cyclic kernel and their Teichmüller scaling

The realization of a cyclic Fontaine–Laffaille object of period `d` is a line over the field
with `p ^ d` elements: Teichmüller representatives of elements of the tilt fixed by the `d`-th
power of Frobenius act on it, the basis vector `e_l` being scaled by the `p ^ l`-th power.

* `AcrisMod.divFrob_teich_mul` is the Frobenius-semilinearity of the divided Frobenius of
  `A_cris / p` for Teichmüller scalars.
* `TcrisHom.cyclic_ext` and `TcrisHom.exists_cyclic_of_basis_values` identify the periods of a
  cyclic object with the tuples of basis values satisfying the cyclic relations.
* `TcrisHom.exists_cyclic_teich_scale` is the scaling action.
* `exists_finiteField_oflat_extension` provides a finite field containing the residue field
  and a field with `p ^ n` elements, embedded in the tilt.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

namespace New.Congruences.FontaineLaffaille

open New New.Period New.Variety Ideal Submodule Module Nat Polynomial

universe u w

variable {p : ℕ} [hp : ThePrime p]

/-! ### Semilinearity of the divided Frobenius for scalars of `A_inf` -/

/-- The divided Frobenius of `A_cris / p` is semilinear for the scalars coming from `A_inf`. -/
lemma AcrisMod.divFrob_ofAinf_mul {r : ℕ} (hr : r ≤ p - 1) (a : Ainf (p := p))
    {y : AcrisMod (p := p) 1} (hy : y ∈ AcrisMod.fil (p := p) 1 r) :
    AcrisMod.divFrob (p := p) 1 r hr
        ⟨AcrisMod.mk 1 (Acris.ofAinf a) * y, Ideal.mul_mem_left _ _ hy⟩ =
      AcrisMod.mk 1 (Acris.ofAinf (frobEnd a)) * AcrisMod.divFrob (p := p) 1 r hr ⟨y, hy⟩ := by
  have : Fact p.Prime := ⟨hp.out⟩
  obtain ⟨x, hx, rfl⟩ := (AcrisMod.mem_fil_iff (p := p) 1 r y).mp hy
  have hax : Acris.ofAinf a * x ∈ Acris.pdFil (p := p) r := Ideal.mul_mem_left _ _ hx
  have h1 : AcrisMod.divFrob (p := p) 1 r hr
      ⟨AcrisMod.mk 1 (Acris.ofAinf a) * AcrisMod.mk 1 x, Ideal.mul_mem_left _ _ hy⟩ =
      AcrisMod.mk 1 (Acris.divFrob r hr ⟨Acris.ofAinf a * x, hax⟩) := by
    have h := AcrisMod.divFrob_mk (p := p) 1 r hr ⟨Acris.ofAinf a * x, hax⟩
    rw [← h]
    congr 1
  have h2 : AcrisMod.divFrob (p := p) 1 r hr ⟨AcrisMod.mk 1 x, hy⟩ =
      AcrisMod.mk 1 (Acris.divFrob r hr ⟨x, hx⟩) := AcrisMod.divFrob_mk (p := p) 1 r hr ⟨x, hx⟩
  have h3 : Acris.divFrob r hr ⟨Acris.ofAinf a * x, hax⟩ =
      Acris.ofAinf (frobEnd a) * Acris.divFrob r hr ⟨x, hx⟩ := by
    apply Acris.p_pow_regular (p := p) r
    change (p : Acris (p := p)) ^ r * Acris.divFrob r hr _ =
      (p : Acris (p := p)) ^ r * (Acris.ofAinf (frobEnd a) * Acris.divFrob r hr ⟨x, hx⟩)
    have hf : Acris.frob (Acris.ofAinf a) = Acris.ofAinf (frobEnd a) := by
      rw [Acris.frob, Acris.act_ofAinf]; rfl
    rw [Acris.p_pow_mul_divFrob, mul_left_comm, Acris.p_pow_mul_divFrob]
    change Acris.frob (Acris.ofAinf a * x) = Acris.ofAinf (frobEnd a) * Acris.frob x
    rw [map_mul, hf]
  rw [h1, h2, h3, map_mul]

/-- The divided Frobenius of `A_cris / p` is Frobenius-semilinear for Teichmüller scalars. -/
lemma AcrisMod.divFrob_teich_mul {r : ℕ} (hr : r ≤ p - 1) (μ : OFlat (p := p))
    {y : AcrisMod (p := p) 1} (hy : y ∈ AcrisMod.fil (p := p) 1 r) :
    AcrisMod.divFrob (p := p) 1 r hr ⟨AcrisMod.teich μ * y, Ideal.mul_mem_left _ _ hy⟩ =
      AcrisMod.teich (μ ^ p) * AcrisMod.divFrob (p := p) 1 r hr ⟨y, hy⟩ := by
  have : Fact p.Prime := ⟨hp.out⟩
  have h := AcrisMod.divFrob_ofAinf_mul hr (WittVector.teichmuller p μ) hy
  rw [frobEnd_teichmuller, ← map_pow] at h
  exact h

/-! ### Periods of a cyclic object are determined by their values on the basis -/

/-- Two crystalline periods of a cyclic object which agree on the basis vectors are equal. -/
theorem TcrisHom.cyclic_ext
    {k : Type*} [Field k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    {d : ℕ} (hd : 0 < d) (s : Fin d → ℕ) (hs : ∀ l, s l < p - 1) (v : kˣ)
    {Γ : Type*} [Group Γ]
    (P : FLPeriodTarget (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p Γ)
    (t t' : TcrisHom (FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd s hs v) P)
    (h : ∀ l : Fin d, t.toLinearMap (Pi.single l (1 : k)) = t'.toLinearMap (Pi.single l (1 : k))) :
    t = t' := by
  classical
  have : Fact p.Prime := ⟨hp.out⟩
  let M := FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd s hs v
  let eW := WittMod.equivModOne p hperf
  let e (j : Fin d) : M.Carrier := Pi.single j (1 : k)
  have hdecomp : ∀ x : M.Carrier, x = ∑ j : Fin d, eW.symm (x j) • e j := by
    intro x
    funext m
    have hsum : ∀ S : Finset (Fin d),
        ((∑ j ∈ S, eW.symm (x j) • e j : M.Carrier) : Fin d → k) m =
        ∑ j ∈ S, x j * (if m = j then 1 else 0) := by
      intro S
      induction S using Finset.cons_induction with
      | empty => rfl
      | cons a S ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        change ((eW.symm (x a) • e a : M.Carrier) : Fin d → k) m +
          ((∑ j ∈ S, eW.symm (x j) • e j : M.Carrier) : Fin d → k) m = _
        rw [ih]; congr 1
        change eW (eW.symm (x a)) * (Pi.single a (1 : k) : Fin d → k) m = _
        rw [eW.apply_symm_apply, Pi.single_apply]
    rw [hsum]
    simp only [mul_ite, mul_one, mul_zero]
    exact ((Finset.sum_ite_eq Finset.univ m x).trans (by simp)).symm
  apply TcrisHom.ext
  intro x
  rw [hdecomp x, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, map_smul]
  exact congrArg (fun z => eW.symm (x j) • z) (h j)

/-! ### Periods of a cyclic object from their values on the basis -/

set_option maxHeartbeats 1600000 in
/-- **Periods of a cyclic object from basis values.** A tuple `y j` in the filtration steps
`r j` of `A_cris / p` which satisfies the cyclic divided Frobenius relations is the tuple of
values on the basis of one crystalline period of the cyclic object. -/
theorem TcrisHom.exists_cyclic_of_basis_values
    {k : Type*} [Field k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p))
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p) (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    {d : ℕ} (hd : 0 < d) (r : Fin d → ℕ) (hr : ∀ j : Fin d, r j < p - 1) (u : kˣ)
    (y : Fin d → AcrisMod (p := p) 1) (hy : ∀ j, y j ∈ AcrisMod.fil (p := p) 1 (r j))
    (hdiv : ∀ j : Fin d,
      AcrisMod.divFrob (p := p) 1 (r j) (Nat.le_of_lt (hr j)) ⟨y j, hy j⟩ =
        AcrisMod.ofWittMod (p := p) ι 1
          ((WittMod.equivModOne p hperf).symm (if (finNext hd j).val = 0 then u.val else 1)) *
          y (finNext hd j)) :
    ∃ t : TcrisHom (FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r hr u)
      (AcrisModUnramTarget (p := p) ι 1 ψ hfix),
      ∀ j : Fin d, t.toLinearMap (Pi.single j (1 : k) : Fin d → k) = y j := by
  classical
  have : Fact p.Prime := ⟨hp.out⟩
  let eq1 : WittMod p k 1 ≃+* k := WittMod.equivModOne p hperf
  let M := FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r hr u
  let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
  let vv : Fin d → AcrisMod (p := p) 1 := fun j =>
    AcrisMod.ofWittMod (p := p) ι 1 (eq1.symm (if (finNext hd j).val = 0 then u.val else 1))
  let fLin : M.Carrier →ₗ[WittMod p k 1] P.Carrier :=
    { toFun := fun (w : Fin d → k) =>
        ∑ j : Fin d, AcrisMod.ofWittMod (p := p) ι 1 (eq1.symm (w j)) * y j
      map_add' := fun (w₁ w₂ : Fin d → k) => by
        change ∑ j : Fin d, AcrisMod.ofWittMod (p := p) ι 1 (eq1.symm (w₁ j + w₂ j)) * y j =
          (∑ j : Fin d, AcrisMod.ofWittMod (p := p) ι 1 (eq1.symm (w₁ j)) * y j) +
          (∑ j : Fin d, AcrisMod.ofWittMod (p := p) ι 1 (eq1.symm (w₂ j)) * y j)
        simp only [map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c (w : Fin d → k) => by
        simp only [RingHom.id_apply]
        change ∑ j : Fin d, AcrisMod.ofWittMod (p := p) ι 1 (eq1.symm (eq1 c * w j)) * y j =
          AcrisMod.ofWittMod (p := p) ι 1 c *
            ∑ j : Fin d, AcrisMod.ofWittMod (p := p) ι 1 (eq1.symm (w j)) * y j
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, RingEquiv.symm_apply_apply, map_mul, mul_assoc] }
  let t : TcrisHom M P :=
    { toLinearMap := fLin
      map_fil := fun i hi => by
        rintro _ ⟨w, hw, rfl⟩
        change ∑ j : Fin d, AcrisMod.ofWittMod (p := p) ι 1 (eq1.symm ((w : Fin d → k) j)) * y j ∈
          AcrisMod.fil (p := p) 1 i
        refine Submodule.sum_mem _ fun j _ => ?_
        by_cases hji : r j < i
        · rw [hw j hji, map_zero, map_zero, zero_mul]; exact Submodule.zero_mem _
        · exact Ideal.mul_mem_left _ _ (AcrisMod.fil_antitone 1 (by omega : i ≤ r j) (hy j))
      comm_divFrob := fun i hi w => by
        let w' : Fin d → k := w.1
        have hw' : ∀ j, r j < i → w' j = 0 := w.2
        have hLHS : fLin (M.divFrob i w) =
            ∑ j : Fin d, if r j = i then
              AcrisMod.ofWittMod (p := p) ι 1 (eq1.symm ((w' j) ^ p)) *
                (vv j * y (finNext hd j))
            else 0 := by
          change ∑ l : Fin d,
            AcrisMod.ofWittMod (p := p) ι 1 (eq1.symm ((M.divFrob i w : Fin d → k) l)) * y l = _
          let eNext : Fin d ≃ Fin d :=
            { toFun := finNext hd, invFun := finPrev hd,
              left_inv := finPrev_finNext hd, right_inv := finNext_finPrev hd }
          rw [← Equiv.sum_comp eNext]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hval : (M.divFrob i w : Fin d → k) (finNext hd j) =
              if r j = i then (if (finNext hd j).val = 0 then u.val else 1) * (w' j) ^ p
              else 0 := by
            change (if r (finPrev hd (finNext hd j)) = i then
              (if (finNext hd j).val = 0 then u.val else 1) * (w' (finPrev hd (finNext hd j))) ^ p
              else 0) = _
            rw [finPrev_finNext]
          dsimp [eNext]
          rw [hval]
          by_cases hri : r j = i
          · simp only [hri, ↓reduceIte]
            have hmul_eq :
                AcrisMod.ofWittMod (p := p) ι 1
                  (eq1.symm ((if (finNext hd j).val = 0 then u.val else 1) * (w' j) ^ p)) =
                AcrisMod.ofWittMod (p := p) ι 1 (eq1.symm ((w' j) ^ p)) * vv j := by
              simp only [vv]
              rw [map_mul, map_mul]
              exact mul_comm _ _
            exact (congrArg (· * y (finNext hd j)) hmul_eq).trans (mul_assoc _ _ _)
          · simp [hri]
        have hterm_mem : ∀ j : Fin d,
            AcrisMod.ofWittMod (p := p) ι 1 (eq1.symm (w' j)) * y j ∈
              AcrisMod.fil (p := p) 1 i := fun j => by
          by_cases hji : r j < i
          · rw [hw' j hji, map_zero, map_zero, zero_mul]; exact Submodule.zero_mem _
          · exact Ideal.mul_mem_left _ _ (AcrisMod.fil_antitone 1 (by omega : i ≤ r j) (hy j))
        have hfLin_mem : fLin w.1 ∈ P.fil i := by
          change ∑ j : Fin d, AcrisMod.ofWittMod (p := p) ι 1 (eq1.symm (w' j)) * y j ∈
            AcrisMod.fil (p := p) 1 i
          exact Submodule.sum_mem _ fun j _ => hterm_mem j
        have hRHS : P.divFrob i hi ⟨fLin w.1, hfLin_mem⟩ =
            ∑ j : Fin d, if r j = i then
              AcrisMod.ofWittMod (p := p) ι 1 (eq1.symm ((w' j) ^ p)) *
                AcrisMod.divFrob (p := p) 1 (r j) (Nat.le_of_lt (hr j)) ⟨y j, hy j⟩
            else 0 := by
          have hsum_sub : (⟨fLin w.1, hfLin_mem⟩ : P.fil i) =
              ∑ j : Fin d,
                ⟨AcrisMod.ofWittMod (p := p) ι 1 (eq1.symm (w' j)) * y j, hterm_mem j⟩ := by
            apply Subtype.ext
            rw [AddSubmonoidClass.coe_finsetSum]; rfl
          rw [hsum_sub, map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hri : r j = i
          · simp only [hri, ↓reduceIte]
            subst hri
            have hsm : (⟨AcrisMod.ofWittMod (p := p) ι 1 (eq1.symm (w' j)) * y j, hterm_mem j⟩ :
                P.fil (r j)) =
                (eq1.symm (w' j)) • (⟨y j, hy j⟩ : P.fil (r j)) := Subtype.ext rfl
            rw [hsm, map_smulₛₗ]
            have hfrob_eq : WittMod.frob p k 1 (eq1.symm (w' j)) = eq1.symm ((w' j) ^ p) := by
              apply eq1.injective
              rw [WittMod.equivModOne_frob, RingEquiv.apply_symm_apply,
                RingEquiv.apply_symm_apply, frobenius_def]
            rw [hfrob_eq]; rfl
          · simp only [hri, ↓reduceIte]
            by_cases hlt : r j < i
            · have h0 : (⟨AcrisMod.ofWittMod (p := p) ι 1 (eq1.symm (w' j)) * y j, hterm_mem j⟩ :
                  P.fil i) = 0 := Subtype.ext (by
                change AcrisMod.ofWittMod (p := p) ι 1 (eq1.symm (w' j)) * y j = 0
                rw [hw' j hlt, eq1.symm.map_zero, (AcrisMod.ofWittMod (p := p) ι 1).map_zero,
                  zero_mul])
              rw [h0, map_zero]; rfl
            · have hgt : i + 1 ≤ r j := by omega
              have hmem1 : AcrisMod.ofWittMod (p := p) ι 1 (eq1.symm (w' j)) * y j ∈
                  AcrisMod.fil (p := p) 1 (i + 1) :=
                Ideal.mul_mem_left _ _ (AcrisMod.fil_antitone 1 hgt (hy j))
              have hsucc := P.divFrob_succ i (by have := hr j; omega) ⟨_, hmem1⟩
              have hp0 : ∀ z : AcrisMod (p := p) 1, p • z = 0 := fun z => by
                rw [nsmul_eq_mul, show (p : AcrisMod (p := p) 1) = 0 from by
                  simpa [pow_one] using AcrisMod.natCast_p_pow_eq_zero' (p := p) 1, zero_mul]
              exact hsucc.trans (hp0 _)
        rw [hLHS, hRHS]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hri : r j = i
        · simp only [hri, ↓reduceIte]
          exact congrArg (AcrisMod.ofWittMod (p := p) ι 1 (eq1.symm ((w' j) ^ p)) * ·)
            (hdiv j).symm
        · simp only [hri, ↓reduceIte]; rfl }
  refine ⟨t, fun j => ?_⟩
  change ∑ l : Fin d,
      AcrisMod.ofWittMod (p := p) ι 1 (eq1.symm ((Pi.single j (1 : k) : Fin d → k) l)) * y l =
      y j
  rw [Finset.sum_eq_single j]
  · rw [Pi.single_eq_same, map_one, map_one, one_mul]
  · intro l _ hlj
    rw [Pi.single_eq_of_ne hlj, map_zero, map_zero, zero_mul]
  · intro h'; exact absurd (Finset.mem_univ j) h'

/-! ### Teichmüller scalars in `A_cris / p` -/

lemma AcrisMod.teich_mul (a b : OFlat (p := p)) :
    AcrisMod.teich (a * b) = AcrisMod.teich a * AcrisMod.teich b := by
  have : Fact p.Prime := ⟨hp.out⟩
  unfold AcrisMod.teich
  rw [map_mul (WittVector.teichmuller p), map_mul, map_mul]

lemma AcrisMod.teich_one : AcrisMod.teich (1 : OFlat (p := p)) = 1 := by
  have : Fact p.Prime := ⟨hp.out⟩
  unfold AcrisMod.teich
  rw [map_one (WittVector.teichmuller p), map_one, map_one]

lemma AcrisMod.teich_zero : AcrisMod.teich (0 : OFlat (p := p)) = 0 := by
  have : Fact p.Prime := ⟨hp.out⟩
  unfold AcrisMod.teich
  rw [WittVector.teichmuller_zero, map_zero, map_zero]

lemma AcrisMod.teich_pow (a : OFlat (p := p)) (n : ℕ) :
    AcrisMod.teich (a ^ n) = AcrisMod.teich a ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, AcrisMod.teich_one]
  | succ n ih => rw [pow_succ, pow_succ, AcrisMod.teich_mul, ih]

/-- The Galois action on a Teichmüller scalar of `A_cris / p`. -/
lemma AcrisMod.galAct_teich (g : Gp p) (μ : OFlat (p := p)) :
    AcrisMod.galAct (p := p) 1 g (AcrisMod.teich μ) = AcrisMod.teich (g • μ) := by
  have : Fact p.Prime := ⟨hp.out⟩
  have h2 : WittVector.teichmuller p (g • μ) = g • WittVector.teichmuller p μ := by
    ext m
    change (WittVector.teichmuller p (g • μ)).coeff m = g • (WittVector.teichmuller p μ).coeff m
    rcases m with _ | m
    · simp [WittVector.teichmuller_coeff_zero]
    · simp [WittVector.teichmuller_coeff_pos p _ (m + 1) (Nat.succ_pos m)]
  unfold AcrisMod.teich
  rw [AcrisMod.galAct_mk, h2]
  congr 1
  exact Acris.act_ofAinf (1, g) (WittVector.teichmuller p μ)

/-- The scalar action of the residue field on `A_cris / p` is multiplication by Teichmüller
representatives. -/
lemma AcrisMod.ofWittMod_equivModOne_symm {k : Type*} [Field k] [CharP k p]
    (hperf : Function.Surjective (frobenius k p)) (ι : k →+* OFlat (p := p)) (a : k) :
    AcrisMod.ofWittMod (p := p) ι 1 ((WittMod.equivModOne p hperf).symm a) =
      AcrisMod.teich (ι a) := by
  have : Fact p.Prime := ⟨hp.out⟩
  have heq : (WittMod.equivModOne p hperf).symm a =
      WittMod.mk p k 1 (WittVector.teichmuller p a) := by
    apply (WittMod.equivModOne p hperf).injective
    rw [RingEquiv.apply_symm_apply, WittMod.equivModOne_mk, WittVector.teichmuller_coeff_zero]
  rw [heq, AcrisMod.ofWittMod_mk]
  unfold AcrisMod.teich
  congr 1
  exact congrArg Acris.ofAinf (WittVector.map_teichmuller p ι a)

/-! ### A finite field containing the residue field and a Galois field -/

/-- A finite field which contains the residue field `k` and a field with `p ^ n` elements, with
an embedding in the tilt that extends the one of `k`. -/
theorem exists_finiteField_oflat_extension {k : Type u} [Field k] [CharP k p] [Fintype k]
    (ι : k →+* OFlat (p := p)) (n : ℕ) :
    ∃ (k' : Type u) (_ : Field k') (_ : CharP k' p) (_ : Fintype k')
      (ι' : k' →+* OFlat (p := p)) (j : k →+* k') (_ : @GaloisField p ⟨hp.out⟩ n →+* k'),
      ∀ x : k, ι' (j x) = ι x := by
  classical
  have : Fact p.Prime := ⟨hp.out⟩
  obtain ⟨ιbar, hιbar⟩ := exists_ringHom_algClosure_oflat (p := p) ι
  have : CharP (AlgebraicClosure k) p :=
    charP_of_injective_algebraMap (algebraMap k (AlgebraicClosure k)).injective p
  let _ : Algebra (ZMod p) (AlgebraicClosure k) := ZMod.algebra (AlgebraicClosure k) p
  let f : GaloisField p n →ₐ[ZMod p] AlgebraicClosure k := IsAlgClosed.lift
  let k' : IntermediateField k (AlgebraicClosure k) := IntermediateField.adjoin k (Set.range f)
  have : Finite (Set.range f) := (Set.finite_range f).to_subtype
  have : FiniteDimensional k k' :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have : Finite k' := Module.finite_of_finite k
  let _ : Fintype k' := Fintype.ofFinite k'
  have : CharP k' p := charP_of_injective_algebraMap (algebraMap k k').injective p
  refine ⟨k', inferInstance, inferInstance, inferInstance,
    ιbar.comp (algebraMap k' (AlgebraicClosure k)), algebraMap k k',
    (f : GaloisField p n →+* AlgebraicClosure k).codRestrict k'
      (fun x => IntermediateField.subset_adjoin k _ ⟨x, rfl⟩), fun x => ?_⟩
  exact RingHom.congr_fun hιbar x

/-! ### Teichmüller scaling of the periods of a cyclic kernel -/

/-- **Teichmüller scaling.** Let `μ` be an element of the tilt fixed by the `d`-th power of
Frobenius. For every crystalline period `t` of a cyclic object of period `d` there is a period
whose value on the basis vector `e_l` is `[μ ^ (p ^ l)]` times that of `t`. -/
theorem TcrisHom.exists_cyclic_teich_scale
    {k : Type*} [Field k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p))
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p) (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    {d : ℕ} (hd : 0 < d) (s : Fin d → ℕ) (hs : ∀ l, s l < p - 1) (v : kˣ)
    (μ : OFlat (p := p)) (hμ : μ ^ (p ^ d) = μ)
    (t : TcrisHom (FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd s hs v)
      (AcrisModUnramTarget (p := p) ι 1 ψ hfix)) :
    ∃ t' : TcrisHom (FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd s hs v)
      (AcrisModUnramTarget (p := p) ι 1 ψ hfix),
      ∀ (l : Fin d) (τ : AcrisMod (p := p) 1),
        τ = t.toLinearMap (Pi.single l (1 : k) : Fin d → k) →
        t'.toLinearMap (Pi.single l (1 : k) : Fin d → k) =
          AcrisMod.teich (μ ^ (p ^ l.val)) * τ := by
  classical
  have : Fact p.Prime := ⟨hp.out⟩
  let M := FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd s hs v
  let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
  let eW := WittMod.equivModOne p hperf
  let q (j : Fin d) := eW.symm (if (finNext hd j).val = 0 then v.val else 1)
  let e (j : Fin d) : M.Carrier := Pi.single j (1 : k)
  let τ : Fin d → AcrisMod (p := p) 1 := fun l => t.toLinearMap (e l)
  have he (j : Fin d) : e j ∈ M.fil (s j) :=
    fun m hm => Pi.single_eq_of_ne (fun h => by subst h; omega) 1
  have hφ (j : Fin d) : M.divFrob (s j) ⟨e j, he j⟩ = q j • e (finNext hd j) := by
    change (FLModule.cyclicSimple (p := p) k d hd s hs v).divFrob (s j) _ =
      eW (eW.symm _) • _
    rw [eW.apply_symm_apply]
    exact FLModule.cyclicSimple_divFrob_single (p := p) k d hd s hs v j
  have hτ (j : Fin d) : τ j ∈ AcrisMod.fil (p := p) 1 (s j) :=
    t.map_fil (s j) (Nat.le_of_lt (hs j)) ⟨e j, he j, rfl⟩
  have hdivτ (j : Fin d) :
      AcrisMod.divFrob (p := p) 1 (s j) (Nat.le_of_lt (hs j)) ⟨τ j, hτ j⟩ =
        AcrisMod.ofWittMod (p := p) ι 1 (q j) * τ (finNext hd j) := by
    have h1 := t.comm_divFrob (s j) (Nat.le_of_lt (hs j)) ⟨e j, he j⟩
    rw [hφ j, map_smul] at h1
    exact h1.symm
  have hexp (j : Fin d) : (μ ^ (p ^ j.val)) ^ p = μ ^ (p ^ (finNext hd j).val) := by
    rw [← pow_mul, ← pow_succ]
    by_cases hj : j.val + 1 < d
    · have hval : (finNext hd j).val = j.val + 1 := Nat.mod_eq_of_lt hj
      rw [hval]
    · have hjd : j.val + 1 = d := by have := j.isLt; omega
      have hval : (finNext hd j).val = 0 := by
        change (j.val + 1) % d = 0
        rw [hjd, Nat.mod_self]
      rw [hval, hjd, hμ, pow_zero, pow_one]
  obtain ⟨t', ht'⟩ := TcrisHom.exists_cyclic_of_basis_values hperf ι ψ hfix hd s hs v
    (fun l => AcrisMod.teich (μ ^ (p ^ l.val)) * τ l)
    (fun l => Ideal.mul_mem_left _ _ (hτ l)) (fun j => by
      rw [AcrisMod.divFrob_teich_mul (Nat.le_of_lt (hs j)) (μ ^ (p ^ j.val)) (hτ j), hdivτ j,
        hexp j]
      exact mul_left_comm _ _ _)
  refine ⟨t', fun l τ' hτ' => ?_⟩
  rw [ht' l, hτ']

end New.Congruences.FontaineLaffaille
