/-
Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
-/
import New.Congruences.FontaineLaffaille.CyclicRankOneExt
import New.Congruences.FontaineLaffaille.CyclicCartierDual
import New.Congruences.FontaineLaffaille.CyclicResidueTrace

/-!
# Cartier duality for the rank-one quotient case

The cyclic quotient case is proved in `CyclicRankOneExt`. This file treats extensions in the
opposite order, with rank-one quotient, by reducing them to that case through Cartier duality.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

namespace New.Congruences.FontaineLaffaille

open New New.Period New.Variety Ideal Submodule Module Nat Polynomial

section UnconditionalRC

variable {p : ℕ} [hp : ThePrime p]

private theorem acrisMod_divFrob_congr_local {n a b : ℕ}
    (ha : a ≤ p - 1) (hb : b ≤ p - 1) (hab : a = b)
    (x : (AcrisMod.fil (p := p) n a).restrictScalars ℤ_[p])
    (y : (AcrisMod.fil (p := p) n b).restrictScalars ℤ_[p])
    (hxy : (x : AcrisMod (p := p) n) = y) :
    AcrisMod.divFrob (p := p) n a ha x = AcrisMod.divFrob (p := p) n b hb y := by
  subst b
  have hxy' : x = y := Subtype.ext hxy
  subst y
  exact congrArg (fun h : a ≤ p - 1 => AcrisMod.divFrob (p := p) n a h x)
    (Subsingleton.elim ha hb)

private theorem acrisMod_pairing_expand {p : ℕ} [hp : ThePrime p]
    (a x b y c z : AcrisMod (p := p) 1) (hab : a * b = 1) :
    (a * x) * (b * y + c * z) = x * y + (a * c) * (x * z) := by
  calc
    (a * x) * (b * y + c * z) = (a * b) * (x * y) + (a * c) * (x * z) := by ring
    _ = x * y + (a * c) * (x * z) := by rw [hab, one_mul]

/-- Pairing expansion for the unit coordinate: all carriers are `AcrisMod 1`. -/
private theorem acrisMod_pairing_expand_unit {p : ℕ} [hp : ThePrime p] {d : ℕ}
    (X Y U Ui F0 G0 : AcrisMod (p := p) 1) (C D F : Fin d → AcrisMod (p := p) 1)
    (hX : X = U * F0 + ∑ j : Fin d, C j * F j) (hY : Y = Ui * G0)
    (hU : U * Ui = 1) (hC : ∀ j, C j * Ui = D j) :
    X * Y = F0 * G0 + ∑ j : Fin d, D j * (F j * G0) := by
  rw [hX, hY, add_mul, Finset.sum_mul]
  congr 1
  · calc U * F0 * (Ui * G0) = (U * Ui) * (F0 * G0) := by ring
      _ = F0 * G0 := by rw [hU, one_mul]
  · refine Finset.sum_congr rfl fun j _ => ?_
    calc C j * F j * (Ui * G0) = (C j * Ui) * (F j * G0) := by ring
      _ = D j * (F j * G0) := by rw [hC j]

/-- Frobenius-fixedness of the pairing value after reindexing along a permutation `σ`:
all carriers are `AcrisMod 1`. -/
private theorem acrisMod_pairing_frob_fixed {p : ℕ} [hp : ThePrime p] {d : ℕ}
    (σ : Fin d ≃ Fin d)
    (DF F G V D : Fin d → AcrisMod (p := p) 1) (DF0 F0 G0 : AcrisMod (p := p) 1)
    (hj : ∀ j, DF j = F (σ j) * G (σ j) + V j * (F (σ j) * G0))
    (h0 : DF0 = F0 * G0 + ∑ j : Fin d, D j * (F j * G0))
    (hVD : ∀ j, V j + D (σ j) = 0) :
    ∑ j : Fin d, DF j + DF0 = ∑ j : Fin d, F j * G j + F0 * G0 := by
  have hsum : ∑ j : Fin d, DF j =
      ∑ j : Fin d, (F (σ j) * G (σ j) + V j * (F (σ j) * G0)) :=
    Finset.sum_congr rfl fun j _ => hj j
  have h1 : ∑ j : Fin d, F (σ j) * G (σ j) = ∑ j : Fin d, F j * G j :=
    Equiv.sum_comp σ (fun j => F j * G j)
  have h2 : ∑ j : Fin d, D j * (F j * G0) = ∑ j : Fin d, D (σ j) * (F (σ j) * G0) :=
    (Equiv.sum_comp σ (fun j => D j * (F j * G0))).symm
  have h3 : ∑ j : Fin d, V j * (F (σ j) * G0) + ∑ j : Fin d, D (σ j) * (F (σ j) * G0) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← add_mul, hVD j, zero_mul]
  rw [hsum, Finset.sum_add_distrib, h0, h1, h2]
  linear_combination h3

set_option maxHeartbeats 2400000 in
/-- Explicit `Γ`-equivariant bilinear pairing `B : T(E) →+ T(E*) →+ T(R_{p - 2})`
associated to an `RC` extension `S : 0 → A → E → M → 0` and its Cartier dual `S*`. -/
private def dualRC_pairing
    {k : Type*} [Field k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    (hp5 : 5 ≤ p)
    (ι : k →+* OFlat (p := p))
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p) (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (s : ℕ) (hs : s < p - 1) (uM : (@WittMod p ⟨hp.out⟩ k _ 1)ˣ)
    {d : ℕ} (hd : 0 < d) (r : Fin d → ℕ) (hr : ∀ j, r j < p - 1) (uA : kˣ)
    {E : FLModule (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p}
    (S : FLModule.StrictShortExact
      (FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r hr uA) E
      (FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p s hs uM))
    (e₀ : E.Carrier) (he₀_fil : e₀ ∈ E.fil s)
    (a₀ : Fin d → k) (ha₀ : S.ι.toLinearMap a₀ = E.divFrob s ⟨e₀, he₀_fil⟩ - uM.val • e₀) :
    letI : Fact p.Prime := ⟨hp.out⟩
    let eW := WittMod.equivModOne p hperf
    let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
    let rStar : Fin d → ℕ := fun j => p - 2 - r j
    let hrStar : ∀ j, rStar j < p - 1 := fun j => by dsimp [rStar]; omega
    let sStar : ℕ := p - 2 - s
    let hsStar : sStar < p - 1 := by dsimp [sStar]; omega
    let vA : Fin d → kˣ := fun j => if (finNext hd j).val = 0 then uA else 1
    let cStar : Fin d → k := fun j => -(vA j).inv * (Units.map eW.toMonoidHom uM).inv * a₀ (finNext hd j)
    let EStar := (dualRC_ext_k (p := p) k hperf d hd rStar hrStar uA⁻¹ sStar hsStar
      (Units.map eW.toMonoidHom uM⁻¹) cStar).restrictScalars
      eW.toRingHom (WittMod.equivModOne_frob p hperf) hperf
    let Rp2 := FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p (p - 2) (by omega) 1
    letI : Mul P.Carrier := inferInstanceAs (Mul (AcrisMod (p := p) 1))
    { B : TcrisHom E P →+ TcrisHom EStar P →+ TcrisHom Rp2 P //
      (∀ f fStar, (B f fStar).toLinearMap 1 =
        (∑ j : Fin d, f.toLinearMap (S.ι.toLinearMap (Pi.single j (1 : k))) *
          fStar.toLinearMap (Pi.single j (1 : k), (0 : k))) +
        f.toLinearMap e₀ * fStar.toLinearMap ((0 : Fin d → k), (1 : k))) ∧
      (∀ g f fStar, B (TcrisHom.galAction E P g f) (TcrisHom.galAction EStar P g fStar) =
        TcrisHom.galAction Rp2 P g (B f fStar)) } := by
  haveI : Fact p.Prime := ⟨hp.out⟩
  let eW := WittMod.equivModOne p hperf
  let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
  letI : Mul P.Carrier := inferInstanceAs (Mul (AcrisMod (p := p) 1))
  letI : HMul (AcrisMod (p := p) 1) P.Carrier P.Carrier := by
    refine ⟨fun x y => ?_⟩
    change AcrisMod (p := p) 1 at y
    exact x * y
  let rStar : Fin d → ℕ := fun j => p - 2 - r j
  let hrStar : ∀ j, rStar j < p - 1 := fun j => by dsimp [rStar]; omega
  let sStar : ℕ := p - 2 - s
  let hsStar : sStar < p - 1 := by dsimp [sStar]; omega
  let uMk : kˣ := Units.map eW.toMonoidHom uM
  let vA : Fin d → kˣ := fun j => if (finNext hd j).val = 0 then uA else 1
  let cStar : Fin d → k := fun j => -(vA j).inv * uMk.inv * a₀ (finNext hd j)
  let A := FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r hr uA
  let EStar := (dualRC_ext_k (p := p) k hperf d hd rStar hrStar uA⁻¹ sStar hsStar
    (Units.map eW.toMonoidHom uM⁻¹) cStar).restrictScalars
    eW.toRingHom (WittMod.equivModOne_frob p hperf) hperf
  let Rp2 := FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p (p - 2) (by omega) 1
  let valB : TcrisHom E P → TcrisHom EStar P → AcrisMod (p := p) 1 := fun f fStar =>
    (∑ j : Fin d, f.toLinearMap (S.ι.toLinearMap (Pi.single j (1 : k))) *
      fStar.toLinearMap (Pi.single j (1 : k), (0 : k))) +
    f.toLinearMap e₀ * fStar.toLinearMap ((0 : Fin d → k), (1 : k))
  have hej_fil : ∀ j : Fin d, S.ι.toLinearMap (Pi.single j (1 : k)) ∈ E.fil (r j) := fun j =>
    S.ι.map_fil (r j) ⟨Pi.single j (1 : k), fun m hm => Pi.single_eq_of_ne (fun h => by subst h; omega) 1, rfl⟩
  have hejS_fil : ∀ j : Fin d, ((Pi.single j (1 : k), (0 : k)) : EStar.Carrier) ∈ EStar.fil (rStar j) := fun j =>
    ⟨fun m hm => Pi.single_eq_of_ne (fun h => by subst h; omega) 1, fun _ => rfl⟩
  have he0S_fil : (((0 : Fin d → k), (1 : k)) : EStar.Carrier) ∈ EStar.fil sStar :=
    ⟨fun _ _ => rfl, fun h => absurd h (lt_irrefl _)⟩
  have hvalB_fil : ∀ f fStar, valB f fStar ∈ P.fil (p - 2) := fun f fStar => by
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun j _ => ?_) ?_
    · have h1 : f.toLinearMap (S.ι.toLinearMap (Pi.single j (1 : k))) ∈ AcrisMod.fil (p := p) 1 (r j) :=
        f.map_fil (r j) (Nat.le_of_lt (hr j)) ⟨_, hej_fil j, rfl⟩
      have h2 : fStar.toLinearMap (Pi.single j (1 : k), (0 : k)) ∈ AcrisMod.fil (p := p) 1 (rStar j) :=
        fStar.map_fil (rStar j) (Nat.le_of_lt (hrStar j)) ⟨_, hejS_fil j, rfl⟩
      have hsum : r j + rStar j = p - 2 := by dsimp [rStar]; have := hr j; omega
      rw [← hsum]; exact AcrisMod.fil_mul_mem h1 h2
    · have h1 : f.toLinearMap e₀ ∈ AcrisMod.fil (p := p) 1 s :=
        f.map_fil s (Nat.le_of_lt hs) ⟨e₀, he₀_fil, rfl⟩
      have h2 : fStar.toLinearMap ((0 : Fin d → k), (1 : k)) ∈ AcrisMod.fil (p := p) 1 sStar :=
        fStar.map_fil sStar (Nat.le_of_lt hsStar) ⟨_, he0S_fil, rfl⟩
      have hsum : s + sStar = p - 2 := by omega
      rw [← hsum]; exact AcrisMod.fil_mul_mem h1 h2
  have hvalB_fix : ∀ f fStar,
      P.divFrob (p - 2) (by omega) ⟨valB f fStar, hvalB_fil f fStar⟩ =
        @HSMul.hSMul (WittMod p k 1) P.Carrier P.Carrier instHSMul (1 : WittMod p k 1) (valB f fStar) := fun f fStar => by
    change AcrisMod.divFrob 1 (p - 2) (by omega) ⟨valB f fStar, hvalB_fil f fStar⟩ =
      AcrisMod.ofWittMod (p := p) ι 1 1 * valB f fStar
    rw [map_one, one_mul]
    have hterm_j : ∀ j : Fin d,
        f.toLinearMap (S.ι.toLinearMap (Pi.single j (1 : k))) * fStar.toLinearMap (Pi.single j (1 : k), (0 : k)) ∈
          AcrisMod.fil (p := p) 1 (p - 2) := fun j => by
      have hsum : r j + rStar j = p - 2 := by dsimp [rStar]; have := hr j; omega
      rw [← hsum]
      exact AcrisMod.fil_mul_mem
        (f.map_fil (r j) (Nat.le_of_lt (hr j)) ⟨_, hej_fil j, rfl⟩)
        (fStar.map_fil (rStar j) (Nat.le_of_lt (hrStar j)) ⟨_, hejS_fil j, rfl⟩)
    have hterm_0 : f.toLinearMap e₀ * fStar.toLinearMap ((0 : Fin d → k), (1 : k)) ∈
        AcrisMod.fil (p := p) 1 (p - 2) := by
      have hsum : s + sStar = p - 2 := by omega
      rw [← hsum]
      exact AcrisMod.fil_mul_mem
        (f.map_fil s (Nat.le_of_lt hs) ⟨e₀, he₀_fil, rfl⟩)
        (fStar.map_fil sStar (Nat.le_of_lt hsStar) ⟨_, he0S_fil, rfl⟩)
    have hsplit : (⟨valB f fStar, hvalB_fil f fStar⟩ : (AcrisMod.fil (p := p) 1 (p - 2)).restrictScalars ℤ_[p]) =
        (∑ j : Fin d, (⟨_, hterm_j j⟩ : (AcrisMod.fil (p := p) 1 (p - 2)).restrictScalars ℤ_[p])) +
          ⟨_, hterm_0⟩ := by
      apply Subtype.ext
      simp only [valB, Submodule.coe_add, Submodule.coe_sum, Subtype.coe_mk]
      rfl
    rw [hsplit, map_add, map_sum]
    have hdiv_j : ∀ j : Fin d,
        AcrisMod.divFrob 1 (p - 2) (by omega) ⟨_, hterm_j j⟩ =
          f.toLinearMap (S.ι.toLinearMap
            (Pi.single (finNext hd j) (1 : k) : A.Carrier)) *
            fStar.toLinearMap (Pi.single (finNext hd j) (1 : k), (0 : k)) +
          (AcrisMod.ofWittMod (p := p) ι 1 (eW.symm ((vA j).val * cStar j)) : P.Carrier) *
            (f.toLinearMap (S.ι.toLinearMap
              (Pi.single (finNext hd j) (1 : k) : A.Carrier)) *
              fStar.toLinearMap ((0 : Fin d → k), (1 : k))) := fun j => by
      have hsum : r j + rStar j = p - 2 := by dsimp [rStar]; have := hr j; omega
      have hf1 := f.map_fil (r j) (Nat.le_of_lt (hr j)) ⟨_, hej_fil j, rfl⟩
      have hf2 := fStar.map_fil (rStar j) (Nat.le_of_lt (hrStar j)) ⟨_, hejS_fil j, rfl⟩
      have hmul := AcrisMod.divFrob_mul (p := p) (n := 1) (a := r j) (b := rStar j) (by omega) hf1 hf2
        (AcrisMod.fil_mul_mem hf1 hf2)
      have hcongr := acrisMod_divFrob_congr_local (p := p) (n := 1) (by omega) (by omega) hsum
        ⟨_, AcrisMod.fil_mul_mem hf1 hf2⟩ ⟨_, hterm_j j⟩ rfl
      have hcommf := f.comm_divFrob (r j) (Nat.le_of_lt (hr j))
        ⟨S.ι.toLinearMap (Pi.single j (1 : k)), hej_fil j⟩
      change f.toLinearMap (E.divFrob (r j) ⟨_, hej_fil j⟩) =
        AcrisMod.divFrob 1 (r j) (Nat.le_of_lt (hr j)) ⟨_, hf1⟩ at hcommf
      have hcommfStar := fStar.comm_divFrob (rStar j) (Nat.le_of_lt (hrStar j))
        ⟨(Pi.single j (1 : k), (0 : k)), hejS_fil j⟩
      change fStar.toLinearMap (EStar.divFrob (rStar j) ⟨_, hejS_fil j⟩) =
        AcrisMod.divFrob 1 (rStar j) (Nat.le_of_lt (hrStar j)) ⟨_, hf2⟩ at hcommfStar
      rw [← hcongr, hmul, ← hcommf, ← hcommfStar]
      have hE_div : E.divFrob (r j) ⟨S.ι.toLinearMap (Pi.single j (1 : k)), hej_fil j⟩ =
          eW.symm (vA j).val • S.ι.toLinearMap (Pi.single (finNext hd j) (1 : k) : A.Carrier) := by
        rw [← S.ι.comm_divFrob (r j) ⟨Pi.single j (1 : k), fun m hm => Pi.single_eq_of_ne (fun h => by subst h; omega) 1⟩]
        letI : Module (WittMod p k 1) (Fin d → k) := A.module
        have h1 := FLModule.cyclicSimple_divFrob_single (p := p) k d hd r hr uA j
        have h2 : A.divFrob (r j) ⟨Pi.single j (1 : k), fun m hm => Pi.single_eq_of_ne (fun h => by subst h; omega) 1⟩ =
            eW.symm (vA j).val • (Pi.single (finNext hd j) (1 : k) : A.Carrier) := by
          change (FLModule.cyclicSimple (p := p) k d hd r hr uA).divFrob (r j) _ =
            eW (eW.symm (vA j).val) • Pi.single (finNext hd j) (1 : k)
          have hv : eW (eW.symm (vA j).val) =
              if (finNext hd j).val = 0 then uA.val else 1 := by
            calc
              _ = (vA j).val := eW.apply_symm_apply (vA j).val
              _ = if (finNext hd j).val = 0 then uA.val else 1 := by
                dsimp [vA]
                split_ifs <;> rfl
          exact h1.trans (congrArg (fun c : k => c • Pi.single (finNext hd j) (1 : k)) hv.symm)
        rw [h2]
        exact S.ι.toLinearMap.map_smul _ _
      letI : Module (WittMod p k 1) ((Fin d → k) × k) := EStar.module
      let xStar : EStar.Carrier := (Pi.single (finNext hd j) (1 : k), (0 : k))
      let xUnit : EStar.Carrier := ((0 : Fin d → k), (1 : k))
      have hES_div : EStar.divFrob (rStar j) ⟨(Pi.single j (1 : k), (0 : k)), hejS_fil j⟩ =
          eW.symm (((vA j)⁻¹).val) • xStar + eW.symm (cStar j) • xUnit := by
        apply Prod.ext
        · funext k'
          change (if rStar (finPrev hd k') = rStar j then
              (if k'.val = 0 then uA⁻¹.val else 1) * ((Pi.single j (1 : k) : Fin d → k) (finPrev hd k')) ^ p
            else 0) =
            eW (eW.symm (((vA j)⁻¹).val)) * (Pi.single (finNext hd j) (1 : k) : Fin d → k) k' +
              eW (eW.symm (cStar j)) * 0
          rw [eW.apply_symm_apply, mul_zero, add_zero]
          by_cases hkj : k' = finNext hd j
          · subst hkj; rw [finPrev_finNext]; simp [Pi.single_eq_same, one_pow, vA]; split_ifs <;> simp
          · have hne : finPrev hd k' ≠ j := fun h => hkj (by have := congrArg (finNext hd) h; rwa [finNext_finPrev] at this)
            simp [hne, hkj, zero_pow hp.out.ne_zero]
        · change (if sStar = rStar j then (Units.map eW.toMonoidHom uM⁻¹).val * (0 : k) ^ p else 0) +
              (∑ m : Fin d, if rStar m = rStar j then ((Pi.single j (1 : k) : Fin d → k) m) ^ p * cStar m else 0) =
              eW (eW.symm (((vA j)⁻¹).val)) * 0 + eW (eW.symm (cStar j)) * 1
          rw [zero_pow hp.out.ne_zero, mul_zero, ite_self, zero_add, mul_zero, zero_add,
            mul_one, Finset.sum_eq_single j]
          · simp [Pi.single_eq_same, one_pow]
          · intro m _ hmj; simp [hmj, zero_pow hp.out.ne_zero]
          · intro h; exact absurd (Finset.mem_univ j) h
      let xNext : A.Carrier := Pi.single (finNext hd j) (1 : k)
      have hf_div :
          f.toLinearMap (E.divFrob (r j)
            ⟨S.ι.toLinearMap (Pi.single j (1 : k)), hej_fil j⟩) =
            (AcrisMod.ofWittMod (p := p) ι 1 (eW.symm (vA j).val) : P.Carrier) *
              f.toLinearMap (S.ι.toLinearMap xNext) := by
        rw [hE_div]
        exact f.toLinearMap.map_smul _ _
      have hstar_div :
          fStar.toLinearMap (EStar.divFrob (rStar j)
            ⟨(Pi.single j (1 : k), (0 : k)), hejS_fil j⟩) =
            (AcrisMod.ofWittMod (p := p) ι 1 (eW.symm (((vA j)⁻¹).val)) : P.Carrier) *
                fStar.toLinearMap xStar +
              (AcrisMod.ofWittMod (p := p) ι 1 (eW.symm (cStar j)) : P.Carrier) *
              fStar.toLinearMap xUnit := by
        have hstar_add := fStar.toLinearMap.map_add
          (eW.symm (((vA j)⁻¹).val) • xStar) (eW.symm (cStar j) • xUnit)
        have hstar_smul₁ := fStar.toLinearMap.map_smul (eW.symm (((vA j)⁻¹).val))
          xStar
        have hstar_smul₂ := fStar.toLinearMap.map_smul (eW.symm (cStar j)) xUnit
        have hstar_smul₁_mul : fStar.toLinearMap (eW.symm (((vA j)⁻¹).val) • xStar) =
            (AcrisMod.ofWittMod (p := p) ι 1 (eW.symm (((vA j)⁻¹).val)) : P.Carrier) *
              fStar.toLinearMap xStar := by
          rw [hstar_smul₁]
          change AcrisMod.ofWittMod (p := p) ι 1 (eW.symm (((vA j)⁻¹).val)) *
            fStar.toLinearMap xStar = _
          rfl
        have hstar_smul₂_mul : fStar.toLinearMap (eW.symm (cStar j) • xUnit) =
            (AcrisMod.ofWittMod (p := p) ι 1 (eW.symm (cStar j)) : P.Carrier) *
              fStar.toLinearMap xUnit := by
          rw [hstar_smul₂]
          change AcrisMod.ofWittMod (p := p) ι 1 (eW.symm (cStar j)) *
            fStar.toLinearMap xUnit = _
          rfl
        calc
          fStar.toLinearMap (EStar.divFrob (rStar j)
              ⟨(Pi.single j (1 : k), (0 : k)), hejS_fil j⟩) =
              fStar.toLinearMap
                (eW.symm (((vA j)⁻¹).val) • xStar + eW.symm (cStar j) • xUnit) :=
            congrArg fStar.toLinearMap hES_div
          _ = _ := by
            calc
              _ = fStar.toLinearMap
                    (eW.symm (((vA j)⁻¹).val) • xStar) +
                    fStar.toLinearMap (eW.symm (cStar j) • xUnit) := hstar_add
              _ = _ := by
                rw [hstar_smul₁_mul, hstar_smul₂_mul]
      rw [hf_div, hstar_div]
      change (AcrisMod.ofWittMod (p := p) ι 1 (eW.symm (vA j).val) *
          f.toLinearMap (S.ι.toLinearMap
            (Pi.single (finNext hd j) (1 : k) : A.Carrier))) *
        (AcrisMod.ofWittMod (p := p) ι 1 (eW.symm (vA j).inv) *
          fStar.toLinearMap (Pi.single (finNext hd j) (1 : k), (0 : k)) +
        AcrisMod.ofWittMod (p := p) ι 1 (eW.symm (cStar j)) *
          fStar.toLinearMap ((0 : Fin d → k), (1 : k))) = _
      have hvv : AcrisMod.ofWittMod (p := p) ι 1 (eW.symm (vA j).val) *
          AcrisMod.ofWittMod (p := p) ι 1 (eW.symm (vA j).inv) = 1 := by
        rw [← map_mul, ← map_mul, (vA j).val_inv, map_one, map_one]
      have hvc : AcrisMod.ofWittMod (p := p) ι 1 (eW.symm (vA j).val) *
          AcrisMod.ofWittMod (p := p) ι 1 (eW.symm (cStar j)) =
          AcrisMod.ofWittMod (p := p) ι 1 (eW.symm ((vA j).val * cStar j)) := by
        rw [← map_mul, ← map_mul]
      change (AcrisMod.ofWittMod (p := p) ι 1 (eW.symm (vA j).val) *
          (f.toLinearMap (S.ι.toLinearMap xNext) : AcrisMod (p := p) 1)) *
          ((AcrisMod.ofWittMod (p := p) ι 1 (eW.symm (vA j).inv) *
            (fStar.toLinearMap xStar : AcrisMod (p := p) 1)) +
            AcrisMod.ofWittMod (p := p) ι 1 (eW.symm (cStar j)) *
              (fStar.toLinearMap xUnit : AcrisMod (p := p) 1)) =
        (f.toLinearMap (S.ι.toLinearMap xNext) : AcrisMod (p := p) 1) *
            (fStar.toLinearMap xStar : AcrisMod (p := p) 1) +
          AcrisMod.ofWittMod (p := p) ι 1 (eW.symm ((vA j).val * cStar j)) *
            ((f.toLinearMap (S.ι.toLinearMap xNext) : AcrisMod (p := p) 1) *
              (fStar.toLinearMap xUnit : AcrisMod (p := p) 1))
      exact (acrisMod_pairing_expand
        (AcrisMod.ofWittMod (p := p) ι 1 (eW.symm (vA j).val))
        (f.toLinearMap (S.ι.toLinearMap xNext))
        (AcrisMod.ofWittMod (p := p) ι 1 (eW.symm (vA j).inv))
        (fStar.toLinearMap xStar)
        (AcrisMod.ofWittMod (p := p) ι 1 (eW.symm (cStar j)))
        (fStar.toLinearMap xUnit) hvv).trans (by rw [hvc]; rfl)
    have hdiv_0 : AcrisMod.divFrob 1 (p - 2) (by omega) ⟨_, hterm_0⟩ =
        f.toLinearMap e₀ * fStar.toLinearMap ((0 : Fin d → k), (1 : k)) +
          ∑ j : Fin d, (AcrisMod.ofWittMod (p := p) ι 1 (eW.symm (uMk.inv * a₀ j)) : P.Carrier) *
            (f.toLinearMap (S.ι.toLinearMap (Pi.single j (1 : k))) *
              fStar.toLinearMap ((0 : Fin d → k), (1 : k))) := by
      have hsum : s + sStar = p - 2 := by omega
      have hf1 := f.map_fil s (Nat.le_of_lt hs) ⟨e₀, he₀_fil, rfl⟩
      have hf2 := fStar.map_fil sStar (Nat.le_of_lt hsStar) ⟨_, he0S_fil, rfl⟩
      have hmul := AcrisMod.divFrob_mul (p := p) (n := 1) (a := s) (b := sStar) (by omega) hf1 hf2
        (AcrisMod.fil_mul_mem hf1 hf2)
      have hcongr := acrisMod_divFrob_congr_local (p := p) (n := 1) (by omega) (by omega) hsum
        ⟨_, AcrisMod.fil_mul_mem hf1 hf2⟩ ⟨_, hterm_0⟩ rfl
      have hf_comm := f.comm_divFrob s (Nat.le_of_lt hs) ⟨e₀, he₀_fil⟩
      change f.toLinearMap (E.divFrob s ⟨e₀, he₀_fil⟩) =
        AcrisMod.divFrob 1 s (by omega) ⟨f.toLinearMap e₀, hf1⟩ at hf_comm
      have hfStar_comm := fStar.comm_divFrob sStar (Nat.le_of_lt hsStar)
        ⟨((0 : Fin d → k), (1 : k)), he0S_fil⟩
      change fStar.toLinearMap (EStar.divFrob sStar
          ⟨((0 : Fin d → k), (1 : k)), he0S_fil⟩) =
        AcrisMod.divFrob 1 sStar (by omega) ⟨fStar.toLinearMap ((0 : Fin d → k), (1 : k)), hf2⟩
        at hfStar_comm
      rw [← hcongr, hmul, ← hf_comm, ← hfStar_comm]
      have hE0 : E.divFrob s ⟨e₀, he₀_fil⟩ = uM.val • e₀ + S.ι.toLinearMap a₀ := by
        have := congrArg (· + uM.val • e₀) ha₀; simpa [add_comm] using this.symm
      letI : Module (WittMod p k 1) ((Fin d → k) × k) := EStar.module
      let xUnit0 : EStar.Carrier := ((0 : Fin d → k), (1 : k))
      have hES0 : EStar.divFrob sStar ⟨((0 : Fin d → k), (1 : k)), he0S_fil⟩ =
          uM.inv • xUnit0 := by
        apply Prod.ext
        · funext k'
          change (if rStar (finPrev hd k') = sStar then
              (if k'.val = 0 then uA⁻¹.val else 1) *
                ((0 : Fin d → k) (finPrev hd k')) ^ p else 0) =
            eW uM.inv * (0 : Fin d → k) k'
          simp [zero_pow hp.out.ne_zero]
        · change (if sStar = sStar then (Units.map eW.toMonoidHom uM⁻¹).val * (1 : k) ^ p else 0) +
              (∑ j : Fin d, if rStar j = sStar then (0 : k) ^ p * cStar j else 0) = eW uM.inv * 1
          simp [one_pow, zero_pow hp.out.ne_zero]
      -- The cyclic basis and the cocycle vector, typed in the cyclic carrier.
      let basA : Fin d → A.Carrier := fun j => Pi.single j (1 : k)
      let a₀A : A.Carrier := a₀
      have ha₀_sum : a₀A = ∑ j : Fin d, eW.symm (a₀ j) • basA j := by
        funext m
        change a₀ m =
          (∑ j : Fin d, eW (eW.symm (a₀ j)) • (Pi.single j (1 : k) : Fin d → k)) m
        simp [Finset.sum_apply, Pi.single_apply]
      have hfa₀ : f.toLinearMap (S.ι.toLinearMap a₀A) =
          ∑ j : Fin d, eW.symm (a₀ j) • f.toLinearMap (S.ι.toLinearMap (basA j)) := by
        let g : A.Carrier →ₗ[WittMod p k 1] P.Carrier := f.toLinearMap.comp S.ι.toLinearMap
        have hg : g (∑ j : Fin d, eW.symm (a₀ j) • basA j) =
            ∑ j : Fin d, eW.symm (a₀ j) • g (basA j) := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun j _ => g.map_smul _ _
        exact (congrArg g ha₀_sum).trans hg
      have hfE : f.toLinearMap (E.divFrob s ⟨e₀, he₀_fil⟩) =
          uM.val • f.toLinearMap e₀ +
            ∑ j : Fin d, eW.symm (a₀ j) • f.toLinearMap (S.ι.toLinearMap (basA j)) := by
        rw [hE0, f.toLinearMap.map_add, f.toLinearMap.map_smul]
        exact congrArg (uM.val • f.toLinearMap e₀ + ·) hfa₀
      have hfS : fStar.toLinearMap (EStar.divFrob sStar
          ⟨((0 : Fin d → k), (1 : k)), he0S_fil⟩) =
          uM.inv • fStar.toLinearMap xUnit0 :=
        (congrArg fStar.toLinearMap hES0).trans (fStar.toLinearMap.map_smul uM.inv xUnit0)
      have huu : AcrisMod.ofWittMod (p := p) ι 1 uM.val *
          AcrisMod.ofWittMod (p := p) ι 1 uM.inv = 1 := by
        rw [← map_mul, uM.val_inv, map_one]
      have hcoef : ∀ j : Fin d, AcrisMod.ofWittMod (p := p) ι 1 (eW.symm (a₀ j)) *
          AcrisMod.ofWittMod (p := p) ι 1 uM.inv =
          AcrisMod.ofWittMod (p := p) ι 1 (eW.symm (uMk.inv * a₀ j)) := fun j => by
        rw [← map_mul]
        refine congrArg (AcrisMod.ofWittMod (p := p) ι 1) (eW.injective ?_)
        rw [map_mul, eW.apply_symm_apply, eW.apply_symm_apply]
        exact mul_comm _ _
      exact acrisMod_pairing_expand_unit
        (f.toLinearMap (E.divFrob s ⟨e₀, he₀_fil⟩))
        (fStar.toLinearMap (EStar.divFrob sStar ⟨((0 : Fin d → k), (1 : k)), he0S_fil⟩))
        (AcrisMod.ofWittMod (p := p) ι 1 uM.val) (AcrisMod.ofWittMod (p := p) ι 1 uM.inv)
        (f.toLinearMap e₀) (fStar.toLinearMap ((0 : Fin d → k), (1 : k)))
        (fun j => AcrisMod.ofWittMod (p := p) ι 1 (eW.symm (a₀ j)))
        (fun j => AcrisMod.ofWittMod (p := p) ι 1 (eW.symm (uMk.inv * a₀ j)))
        (fun j => f.toLinearMap (S.ι.toLinearMap (Pi.single j (1 : k))))
        hfE hfS huu hcoef
    let eNext : Fin d ≃ Fin d :=
      { toFun := finNext hd, invFun := finPrev hd,
        left_inv := finPrev_finNext hd, right_inv := finNext_finPrev hd }
    have hVD : ∀ j : Fin d,
        AcrisMod.ofWittMod (p := p) ι 1 (eW.symm ((vA j).val * cStar j)) +
          AcrisMod.ofWittMod (p := p) ι 1 (eW.symm (uMk.inv * a₀ (finNext hd j))) = 0 := fun j => by
      have hvc_zero : (vA j).val * cStar j + uMk.inv * a₀ (finNext hd j) = 0 := by
        dsimp only [cStar]
        calc (vA j).val * (-(vA j).inv * uMk.inv * a₀ (finNext hd j)) + uMk.inv * a₀ (finNext hd j)
            = -(((vA j).val * (vA j).inv) * uMk.inv * a₀ (finNext hd j)) + uMk.inv * a₀ (finNext hd j) := by ring
          _ = 0 := by rw [(vA j).val_inv]; ring
      rw [← map_add, ← map_add, hvc_zero, map_zero, map_zero]
    exact acrisMod_pairing_frob_fixed eNext
      (fun j => AcrisMod.divFrob 1 (p - 2) (by omega) ⟨_, hterm_j j⟩)
      (fun j => f.toLinearMap (S.ι.toLinearMap (Pi.single j (1 : k))))
      (fun j => fStar.toLinearMap (Pi.single j (1 : k), (0 : k)))
      (fun j => AcrisMod.ofWittMod (p := p) ι 1 (eW.symm ((vA j).val * cStar j)))
      (fun j => AcrisMod.ofWittMod (p := p) ι 1 (eW.symm (uMk.inv * a₀ j)))
      (AcrisMod.divFrob 1 (p - 2) (by omega) ⟨_, hterm_0⟩)
      (f.toLinearMap e₀) (fStar.toLinearMap ((0 : Fin d → k), (1 : k)))
      hdiv_j hdiv_0 hVD
  let mkHom : TcrisHom E P → TcrisHom EStar P → TcrisHom Rp2 P := fun f fStar =>
    (TcrisHom.equivRankOneUnit P (p - 2) (by omega) 1).symm ⟨⟨valB f fStar, hvalB_fil f fStar⟩, hvalB_fix f fStar⟩
  have hmk_one : ∀ f fStar, (mkHom f fStar).toLinearMap 1 = valB f fStar := fun f fStar => by
    change AcrisMod.ofWittMod (p := p) ι 1 (1 : WittMod p k 1) * valB f fStar = valB f fStar
    rw [map_one, one_mul]
  -- Typed evaluations in `AcrisMod 1`, used for linearity in the dual argument and for the
  -- Galois action.
  let evS : TcrisHom EStar P → EStar.Carrier → AcrisMod (p := p) 1 :=
    fun fStar x => fStar.toLinearMap x
  let bS : Fin d → EStar.Carrier := fun j => (Pi.single j (1 : k), (0 : k))
  let uS : EStar.Carrier := ((0 : Fin d → k), (1 : k))
  let cE : TcrisHom E P → Fin d → AcrisMod (p := p) 1 :=
    fun f j => f.toLinearMap (S.ι.toLinearMap (Pi.single j (1 : k)))
  let cE0 : TcrisHom E P → AcrisMod (p := p) 1 := fun f => f.toLinearMap e₀
  have hvalB_ev : ∀ f fStar, valB f fStar =
      (∑ j : Fin d, cE f j * evS fStar (bS j)) + cE0 f * evS fStar uS := fun _ _ => rfl
  have hevS_zero : ∀ x, evS 0 x = 0 := fun _ => rfl
  have hevS_add : ∀ f1 f2 x, evS (f1 + f2) x = evS f1 x + evS f2 x := fun _ _ _ => rfl
  have hvalB_zero_right : ∀ f, valB f 0 = 0 := fun f => by
    rw [hvalB_ev]
    simp only [hevS_zero, mul_zero, Finset.sum_const_zero, add_zero]
  have hvalB_add_right : ∀ f f1 f2, valB f (f1 + f2) = valB f f1 + valB f f2 :=
    fun f f1 f2 => by
      rw [hvalB_ev, hvalB_ev, hvalB_ev]
      simp only [hevS_add, mul_add, Finset.sum_add_distrib]
      ring
  have hcE_zero : ∀ j, cE 0 j = 0 := fun _ => rfl
  have hcE0_zero : cE0 0 = 0 := rfl
  have hcE_add : ∀ f1 f2 j, cE (f1 + f2) j = cE f1 j + cE f2 j := fun _ _ _ => rfl
  have hcE0_add : ∀ f1 f2, cE0 (f1 + f2) = cE0 f1 + cE0 f2 := fun _ _ => rfl
  have hvalB_zero_left : ∀ fStar, valB 0 fStar = 0 := fun fStar => by
    rw [hvalB_ev]
    simp only [hcE_zero, hcE0_zero, zero_mul, Finset.sum_const_zero, add_zero]
  have hvalB_add_left : ∀ f1 f2 fStar, valB (f1 + f2) fStar = valB f1 fStar + valB f2 fStar :=
    fun f1 f2 fStar => by
      rw [hvalB_ev, hvalB_ev, hvalB_ev]
      simp only [hcE_add, hcE0_add, add_mul, Finset.sum_add_distrib]
      ring
  have hcE_gal : ∀ g f j, cE (TcrisHom.galAction E P g f) j =
      AcrisMod.galAct (p := p) 1 (ψ g) (cE f j) := fun _ _ _ => rfl
  have hcE0_gal : ∀ g f, cE0 (TcrisHom.galAction E P g f) =
      AcrisMod.galAct (p := p) 1 (ψ g) (cE0 f) := fun _ _ => rfl
  have hevS_gal : ∀ g fStar x, evS (TcrisHom.galAction EStar P g fStar) x =
      AcrisMod.galAct (p := p) 1 (ψ g) (evS fStar x) := fun _ _ _ => rfl
  have hvalB_gal : ∀ g f fStar,
      valB (TcrisHom.galAction E P g f) (TcrisHom.galAction EStar P g fStar) =
        AcrisMod.galAct (p := p) 1 (ψ g) (valB f fStar) := fun g f fStar => by
    rw [hvalB_ev, hvalB_ev, map_add, map_sum, map_mul]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_) ?_
    · rw [map_mul, hcE_gal, hevS_gal]
    · rw [hcE0_gal, hevS_gal]
  let B : TcrisHom E P →+ TcrisHom EStar P →+ TcrisHom Rp2 P :=
    { toFun := fun f =>
        { toFun := fun fStar => mkHom f fStar
          map_zero' := by
            apply (TcrisHom.equivRankOneUnit P (p - 2) (by omega) 1).injective
            apply Subtype.ext; apply Subtype.ext
            exact (hmk_one f 0).trans (hvalB_zero_right f)
          map_add' := fun f1 f2 => by
            apply (TcrisHom.equivRankOneUnit P (p - 2) (by omega) 1).injective
            apply Subtype.ext; apply Subtype.ext
            change (mkHom f (f1 + f2)).toLinearMap 1 = (mkHom f f1).toLinearMap 1 + (mkHom f f2).toLinearMap 1
            rw [hmk_one, hmk_one, hmk_one]
            exact hvalB_add_right f f1 f2 }
      map_zero' := by
        refine AddMonoidHom.ext fun fStar => ?_
        apply (TcrisHom.equivRankOneUnit P (p - 2) (by omega) 1).injective
        apply Subtype.ext; apply Subtype.ext
        exact (hmk_one 0 fStar).trans (hvalB_zero_left fStar)
      map_add' := fun f1 f2 => by
        refine AddMonoidHom.ext fun fStar => ?_
        apply (TcrisHom.equivRankOneUnit P (p - 2) (by omega) 1).injective
        apply Subtype.ext; apply Subtype.ext
        change (mkHom (f1 + f2) fStar).toLinearMap 1 = (mkHom f1 fStar).toLinearMap 1 + (mkHom f2 fStar).toLinearMap 1
        rw [hmk_one, hmk_one, hmk_one]
        exact hvalB_add_left f1 f2 fStar }
  refine ⟨B, fun f fStar => hmk_one f fStar, fun g f fStar => ?_⟩
  apply (TcrisHom.equivRankOneUnit P (p - 2) (by omega) 1).injective
  apply Subtype.ext; apply Subtype.ext
  change (mkHom (TcrisHom.galAction E P g f) (TcrisHom.galAction EStar P g fStar)).toLinearMap 1 =
    AcrisMod.galAct 1 (ψ g) ((mkHom f fStar).toLinearMap 1)
  exact ((hmk_one _ _).trans (hvalB_gal g f fStar)).trans
    (congrArg (AcrisMod.galAct (p := p) 1 (ψ g)) (hmk_one f fStar).symm)

/-- `ofAinf (ξ ^ r * b)` lies in the `r`-th divided-power filtration of `A_cris`. -/
private lemma acris_ofAinf_xi_pow_mul_mem_pdFil_local (r : ℕ) (b : Ainf (p := p)) :
    Acris.ofAinf (xi (p := p) ^ r * b) ∈ Acris.pdFil (p := p) r := by
  rw [map_mul, map_pow]
  have hxi : (Acris.ofAinf (xi (p := p))) ^ r ∈ Acris.pdFil (p := p) r := by
    rw [← Acris.factorial_mul_pd r (Acris.ofAinf (xi (p := p))) Acris.ofAinf_xi_mem_pdIdeal]
    exact Ideal.mul_mem_left _ _ (Acris.pd_xi_mem_pdFil r)
  exact Ideal.mul_mem_right _ _ hxi

/-- Lifts all coordinates `t(Pi.single j 1)` (`j : Fin d`) of `t ∈ TcrisHom (cyclicSimpleWittModOne ...) P`
with explicit `OFlat` leading coefficients `c j` satisfying `residue (c j) = (Φ t) ^ (p ^ j.val)`. -/
private lemma cyclicSimple_all_lifts_of_leadingTerm
    {k : Type*} [Field k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p))
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p) (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    {d : ℕ} (hd : 0 < d) (r : Fin d → ℕ) (hr : ∀ j, r j < p - 1) (u : kˣ)
    {π : OFlat (p := p)} (hπ : π ^ (p ^ d - 1) = WittVector.constantCoeff (xi (p := p)))
    (Φ : LeadingTermMap (p := p) hperf ι ψ hfix hd r hr u π)
    (t : TcrisHom (FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r hr u)
      (AcrisModUnramTarget (p := p) ι 1 ψ hfix)) :
    ∃ (xL : Fin d → Acris (p := p)) (b : Fin d → Ainf (p := p))
      (y : Fin d → Acris (p := p)) (c : Fin d → OFlat (p := p)),
      (∀ j, y j ∈ Acris.pdFil (p := p) p) ∧
      (∀ j, AcrisMod.mk 1 (xL j) = t.toLinearMap (Pi.single j (1 : k))) ∧
      (∀ j, xL j = Acris.ofAinf (xi (p := p) ^ (r j) * b j) + y j) ∧
      (∀ j, WittVector.constantCoeff (b j) = c j * π ^ (cyclicWeightNat p hd r j)) ∧
      (∀ j, IsLocalRing.residue (OFlat (p := p)) (c j) = (Φ.toAddHom t) ^ (p ^ j.val)) := by
  classical
  haveI : Fact p.Prime := ⟨hp.out⟩
  let M := FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r hr u
  let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
  obtain ⟨u₀, w_ξ, z_ξ, hz_ξ, hres_u₀, hfrob_ξ⟩ := acris_frob_ofAinf_xi_decomp_o1 (p := p)
  let u₀O : OFlat (p := p) := WittVector.constantCoeff u₀.val
  have hξ_ne : WittVector.constantCoeff (xi (p := p)) ≠ 0 := (constantCoeff_xi_eq_pow_tau (p := p)).2.1
  have hπ_ne : π ≠ 0 := fun h0 => hξ_ne (by
    have hpd : 0 < p ^ d - 1 := by
      have : 2 ≤ p ^ d := le_trans hp.out.two_le (by simpa using Nat.pow_le_pow_right hp.out.pos hd)
      omega
    rw [← hπ, h0, zero_pow (Nat.ne_of_gt hpd)])
  have hπ_res : IsLocalRing.residue (OFlat (p := p)) π = 0 := by
    have h1 : (IsLocalRing.residue (OFlat (p := p)) π) ^ (p ^ d - 1) = 0 := by
      rw [← map_pow, hπ]; exact (constantCoeff_xi_eq_pow_tau (p := p)).2.2
    exact eq_zero_of_pow_eq_zero h1
  have hexp_u : ∀ m : ℕ, ∃ (w₁ z₁ : Acris (p := p)), z₁ ∈ Acris.pdFil (p := p) p ∧
      (Acris.ofAinf u₀.val + (p : Acris (p := p)) * w_ξ + z_ξ) ^ m =
        Acris.ofAinf (u₀.val ^ m) + (p : Acris (p := p)) * w₁ + z₁ := by
    intro m; induction m with
    | zero => exact ⟨0, 0, Submodule.zero_mem _, by simp⟩
    | succ m ih =>
      obtain ⟨w₁, z₁, hz₁, hm⟩ := ih
      refine ⟨(Acris.ofAinf (u₀.val ^ m) + (p : Acris (p := p)) * w₁ + z₁) * w_ξ + w₁ * (Acris.ofAinf u₀.val + z_ξ),
        Acris.ofAinf (u₀.val ^ m) * z_ξ + z₁ * (Acris.ofAinf u₀.val + z_ξ),
        Submodule.add_mem _ (Ideal.mul_mem_left _ _ hz_ξ) (Ideal.mul_mem_right _ _ hz₁), ?_⟩
      rw [pow_succ, hm, pow_succ, map_mul]; ring
  -- Step 1: Prove by induction on `n < d` that coordinate `⟨n, hn⟩` has the required lift.
  have hstep : ∀ (n : ℕ) (hn : n < d),
      ∃ (xn : Acris (p := p)) (bn : Ainf (p := p)) (yn : Acris (p := p)) (cn : OFlat (p := p)),
        yn ∈ Acris.pdFil (p := p) p ∧
        AcrisMod.mk 1 xn = t.toLinearMap (Pi.single ⟨n, hn⟩ (1 : k)) ∧
        xn = Acris.ofAinf (xi (p := p) ^ (r ⟨n, hn⟩) * bn) + yn ∧
        WittVector.constantCoeff bn = cn * π ^ (cyclicWeightNat p hd r ⟨n, hn⟩) ∧
        IsLocalRing.residue (OFlat (p := p)) cn = (Φ.toAddHom t) ^ (p ^ n) := by
    intro n
    induction n with
    | zero =>
      intro hn
      obtain ⟨x₀, b₀, y₀, c₀, hy₀, hmk₀, hx₀, hb₀⟩ := Φ.exists_lift t
      have hres₀ := Φ.eq_of_lift t x₀ b₀ y₀ hy₀ hmk₀ hx₀ c₀ hb₀
      exact ⟨x₀, b₀, y₀, c₀, hy₀, hmk₀, hx₀, hb₀, by simp [hres₀]⟩
    | succ n ih =>
      intro hn
      obtain ⟨xn, bn, yn, cn, hyn, hmkn, hxn, hbn, hresn⟩ := ih (by omega)
      let jn : Fin d := ⟨n, by omega⟩
      let jn1 : Fin d := ⟨n + 1, hn⟩
      have hnext_jn : finNext hd jn = jn1 := by
        apply Fin.ext; dsimp only [finNext, jn, jn1]; exact Nat.mod_eq_of_lt hn
      have hnext_ne0 : (finNext hd jn).val ≠ 0 := by rw [hnext_jn]; simp [jn1]
      -- Lift `t(e_{n+1})` from `AcrisMod.fil 1 (r jn1)`.
      have he1_fil : (Pi.single jn1 (1 : k) : Fin d → k) ∈ M.fil (r jn1) :=
        fun m hm => Pi.single_eq_of_ne (fun h => by subst h; omega) 1
      have hmem1 : t.toLinearMap (Pi.single jn1 (1 : k)) ∈ AcrisMod.fil (p := p) 1 (r jn1) :=
        t.map_fil (r jn1) (Nat.le_of_lt (hr jn1)) ⟨_, he1_fil, rfl⟩
      obtain ⟨x1, hx1_pd, hmk1⟩ := (AcrisMod.mem_fil_iff (p := p) 1 (r jn1) _).mp hmem1
      obtain ⟨b1, y1, hy1_pd, hx1_eq⟩ := acris_pdFil_decomp_xi_pow_o1 (p := p) (hr jn1) hx1_pd
      -- Use `divFrob (r jn) (t(e_n)) = t(e_{n+1})`.
      have hdiv_eq : AcrisMod.divFrob 1 (r jn) (Nat.le_of_lt (hr jn))
          ⟨t.toLinearMap (Pi.single jn (1 : k)),
            t.map_fil (r jn) (Nat.le_of_lt (hr jn)) ⟨_, fun m hm => Pi.single_eq_of_ne (fun h => by subst h; omega) 1, rfl⟩⟩ =
          t.toLinearMap (Pi.single jn1 (1 : k)) := by
        have hcomm := t.comm_divFrob (r jn) (Nat.le_of_lt (hr jn))
          ⟨Pi.single jn (1 : k), fun m hm => Pi.single_eq_of_ne (fun h => by subst h; omega) 1⟩
        have h1 := FLModule.cyclicSimple_divFrob_single (p := p) k d hd r hr u jn
        have h2 : (if (finNext hd jn).val = 0 then u.val else 1) •
            (Pi.single (finNext hd jn) (1 : k) : Fin d → k) = Pi.single jn1 (1 : k) := by
          rw [if_neg hnext_ne0, one_smul, hnext_jn]
        exact hcomm.symm.trans (congrArg t.toLinearMap (h1.trans h2))
      -- Compute `Acris.divFrob (r jn) xn`.
      have ha_pd : Acris.ofAinf (xi (p := p) ^ (r jn) * bn) ∈ Acris.pdFil (p := p) (r jn) :=
        acris_ofAinf_xi_pow_mul_mem_pdFil_local (r jn) bn
      have hyn_r : yn ∈ Acris.pdFil (p := p) (r jn) :=
        Acris.pdFil_antitone (by have := hr jn; omega) hyn
      have hxn_pd : xn ∈ Acris.pdFil (p := p) (r jn) := by
        rw [hxn]
        exact Submodule.add_mem _ ha_pd hyn_r
      have hdiv_mk : AcrisMod.mk 1 (Acris.divFrob (r jn) (Nat.le_of_lt (hr jn)) ⟨xn, hxn_pd⟩) =
          AcrisMod.mk 1 x1 := by
        have hsub : (⟨t.toLinearMap (Pi.single jn (1 : k)),
            t.map_fil (r jn) (Nat.le_of_lt (hr jn)) ⟨_, fun m hm => Pi.single_eq_of_ne (fun h => by subst h; omega) 1, rfl⟩⟩ :
            (AcrisMod.fil (p := p) 1 (r jn)).restrictScalars ℤ_[p]) =
            ⟨AcrisMod.mk 1 xn, Ideal.mem_map_of_mem _ hxn_pd⟩ := Subtype.ext hmkn.symm
        exact ((AcrisMod.divFrob_mk 1 (r jn) (Nat.le_of_lt (hr jn)) ⟨xn, hxn_pd⟩).symm.trans
          ((congrArg (AcrisMod.divFrob 1 (r jn) (Nat.le_of_lt (hr jn))) hsub.symm).trans hdiv_eq)).trans
          hmk1.symm
      have hmk0 : AcrisMod.mk (p := p) 1
          (Acris.divFrob (r jn) (Nat.le_of_lt (hr jn)) ⟨xn, hxn_pd⟩ - x1) = 0 := by
        rw [map_sub, sub_eq_zero]; exact hdiv_mk
      have hmem0 := Ideal.Quotient.eq_zero_iff_mem.mp hmk0
      rw [Ideal.mem_span_singleton, pow_one] at hmem0
      obtain ⟨wf, hwf⟩ := hmem0
      -- `Acris.divFrob (r jn) xn = ofAinf (u₀^(r jn) * frobEnd bn) + p * w1 + z1`
      obtain ⟨w1, z1, hz1, hu_pow⟩ := hexp_u (r jn)
      obtain ⟨wy, hwy⟩ := Acris.p_dvd_divFrob_of_mem_pdFil_p (hr jn) hyn
      have hdiv_a : Acris.divFrob (r jn) (Nat.le_of_lt (hr jn))
          ⟨Acris.ofAinf (xi (p := p) ^ (r jn) * bn), ha_pd⟩ =
          (Acris.ofAinf u₀.val + (p : Acris (p := p)) * w_ξ + z_ξ) ^ (r jn) * Acris.ofAinf (frobEnd bn) := by
        apply Acris.p_pow_regular (p := p) (r jn)
        change (p : Acris (p := p)) ^ (r jn) * Acris.divFrob (r jn) (Nat.le_of_lt (hr jn)) _ = _
        rw [Acris.p_pow_mul_divFrob]
        change Acris.frob (Acris.ofAinf (xi (p := p) ^ (r jn) * bn)) = _
        rw [map_mul, map_pow, map_mul, map_pow, hfrob_ξ, mul_pow]
        have hf3 : Acris.frob (Acris.ofAinf bn) = Acris.ofAinf (frobEnd bn) := by
          rw [Acris.frob, Acris.act_ofAinf]; rfl
        rw [hf3]; ring
      have hdiv_x : Acris.divFrob (r jn) (Nat.le_of_lt (hr jn)) ⟨xn, hxn_pd⟩ =
          Acris.divFrob (r jn) (Nat.le_of_lt (hr jn))
            ⟨Acris.ofAinf (xi (p := p) ^ (r jn) * bn), ha_pd⟩ +
          Acris.divFrob (r jn) (Nat.le_of_lt (hr jn)) ⟨yn, hyn_r⟩ := by
        have hsp : (⟨xn, hxn_pd⟩ : Acris.pdFil (p := p) (r jn)) =
            ⟨Acris.ofAinf (xi (p := p) ^ (r jn) * bn), ha_pd⟩ + ⟨yn, hyn_r⟩ := Subtype.ext hxn
        rw [hsp, map_add]
      have hdvd_xi : (WittVector.constantCoeff (xi (p := p))) ^ p ∣
          u₀O ^ (r jn) * (WittVector.constantCoeff bn) ^ p -
            (WittVector.constantCoeff (xi (p := p))) ^ (r jn1) * WittVector.constantCoeff b1 := by
        have hmem_z : z1 * Acris.ofAinf (frobEnd bn) - y1 ∈ Acris.pdFil (p := p) p :=
          Submodule.sub_mem _ (Ideal.mul_mem_right _ _ hz1) hy1_pd
        have hdvd := Acris.xi_pow_p_dvd_constantCoeff_of_mem_p_add_pdFil_p hmem_z (by
          refine ⟨wf - w1 * Acris.ofAinf (frobEnd bn) - wy, ?_⟩
          have hmap : Acris.ofAinf (u₀.val ^ (r jn) * frobEnd bn - xi (p := p) ^ (r jn1) * b1) =
              Acris.ofAinf (u₀.val ^ (r jn)) * Acris.ofAinf (frobEnd bn) - Acris.ofAinf (xi (p := p) ^ (r jn1) * b1) := by
            simp only [map_sub, map_mul]
          rw [hmap]
          have hwf' := hwf
          rw [hdiv_x, hdiv_a, hu_pow, hwy, hx1_eq] at hwf'
          linear_combination hwf')
        simpa only [map_sub, map_mul, map_pow, constantCoeff_frobEnd, u₀O] using hdvd
      -- Rewrite in terms of `π` using `cyclicWeightNat_shift`.
      have hshift := cyclicWeightNat_shift (p := p) hd r jn
      rw [hnext_jn] at hshift
      have hlt_exp : r jn1 * (p ^ d - 1) + cyclicWeightNat p hd r jn1 < p * (p ^ d - 1) := by
        have hN1 := cyclicWeightNat_lt (p := p) hd hr jn1
        have hr1 := hr jn1
        calc r jn1 * (p ^ d - 1) + cyclicWeightNat p hd r jn1
            < r jn1 * (p ^ d - 1) + (p ^ d - 1) := Nat.add_lt_add_left hN1 _
          _ = (r jn1 + 1) * (p ^ d - 1) := by ring
          _ ≤ p * (p ^ d - 1) := Nat.mul_le_mul_right _ (by omega)
      rcases hdvd_xi with ⟨q, hq⟩
      have hpow_lhs : u₀O ^ (r jn) * (WittVector.constantCoeff bn) ^ p =
          u₀O ^ (r jn) * cn ^ p * π ^ (r jn1 * (p ^ d - 1) + cyclicWeightNat p hd r jn1) := by
        rw [hbn, mul_pow, ← pow_mul, mul_comm (cyclicWeightNat p hd r jn) p, hshift]; ring
      have hxi_pow : (WittVector.constantCoeff (xi (p := p))) ^ (r jn1) = π ^ (r jn1 * (p ^ d - 1)) := by
        rw [← hπ, ← pow_mul, mul_comm]
      have hxi_p : (WittVector.constantCoeff (xi (p := p))) ^ p = π ^ (p * (p ^ d - 1)) := by
        rw [← hπ, ← pow_mul, mul_comm]
      rw [hpow_lhs, hxi_pow, hxi_p] at hq
      let c1 : OFlat (p := p) := u₀O ^ (r jn) * cn ^ p -
        π ^ (p * (p ^ d - 1) - (r jn1 * (p ^ d - 1) + cyclicWeightNat p hd r jn1)) * q
      have hb1_eq : WittVector.constantCoeff b1 = c1 * π ^ (cyclicWeightNat p hd r jn1) := by
        apply mul_left_cancel₀ (pow_ne_zero (r jn1 * (p ^ d - 1)) hπ_ne)
        have h1 : π ^ (r jn1 * (p ^ d - 1)) * (c1 * π ^ (cyclicWeightNat p hd r jn1)) =
            u₀O ^ (r jn) * cn ^ p * π ^ (r jn1 * (p ^ d - 1) + cyclicWeightNat p hd r jn1) -
              π ^ (p * (p ^ d - 1)) * q := by
          dsimp only [c1]
          have hadd : r jn1 * (p ^ d - 1) + cyclicWeightNat p hd r jn1 +
              (p * (p ^ d - 1) - (r jn1 * (p ^ d - 1) + cyclicWeightNat p hd r jn1)) = p * (p ^ d - 1) := by omega
          calc π ^ (r jn1 * (p ^ d - 1)) *
                ((u₀O ^ (r jn) * cn ^ p -
                  π ^ (p * (p ^ d - 1) - (r jn1 * (p ^ d - 1) + cyclicWeightNat p hd r jn1)) * q) *
                  π ^ (cyclicWeightNat p hd r jn1))
              = u₀O ^ (r jn) * cn ^ p * (π ^ (r jn1 * (p ^ d - 1)) * π ^ (cyclicWeightNat p hd r jn1)) -
                  (π ^ (r jn1 * (p ^ d - 1)) * π ^ (cyclicWeightNat p hd r jn1) *
                    π ^ (p * (p ^ d - 1) - (r jn1 * (p ^ d - 1) + cyclicWeightNat p hd r jn1))) * q := by ring
            _ = u₀O ^ (r jn) * cn ^ p * π ^ (r jn1 * (p ^ d - 1) + cyclicWeightNat p hd r jn1) -
                  π ^ (p * (p ^ d - 1)) * q := by rw [← pow_add, ← pow_add, hadd]
        rw [h1]; linear_combination -hq
      have hres1 : IsLocalRing.residue (OFlat (p := p)) c1 = (Φ.toAddHom t) ^ (p ^ (n + 1)) := by
        dsimp only [c1]
        rw [map_sub, map_mul, map_pow, map_pow, map_mul, map_pow, hres_u₀, one_pow, one_mul,
          hresn, hπ_res, zero_pow (by omega), zero_mul, sub_zero, ← pow_mul, ← pow_succ]
      exact ⟨x1, b1, y1, c1, hy1_pd, hmk1, hx1_eq, hb1_eq, hres1⟩
  exact ⟨fun j => (hstep j.val j.isLt).choose,
    fun j => (hstep j.val j.isLt).choose_spec.choose,
    fun j => (hstep j.val j.isLt).choose_spec.choose_spec.choose,
    fun j => (hstep j.val j.isLt).choose_spec.choose_spec.choose_spec.choose,
    fun j => (hstep j.val j.isLt).choose_spec.choose_spec.choose_spec.choose_spec.1,
    fun j => (hstep j.val j.isLt).choose_spec.choose_spec.choose_spec.choose_spec.2.1,
    fun j => (hstep j.val j.isLt).choose_spec.choose_spec.choose_spec.choose_spec.2.2.1,
    fun j => (hstep j.val j.isLt).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.1,
    fun j => (hstep j.val j.isLt).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2⟩

/-- Nondegeneracy witness for the Cartier pairing on `A × A*`: there exist `tA ∈ T(A)` and
`tA* ∈ T(A*)` with `∑ j, tA(e_j) * tA*(e*_j) ≠ 0` in `AcrisMod 1`. -/
private lemma dualRC_pairing_nondegenerate_A
    {k : Type*} [Field k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    (hp5 : 5 ≤ p)
    (ι : k →+* OFlat (p := p))
    {Γ : Type*} [Group Γ] (ψ : Γ →* Gp p) (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (hInertia : ∀ g ∈ inertiaGroup (Gp p) (intQpBar p), ∃ γ : Γ, ψ γ = g)
    {d : ℕ} (hd : 0 < d) (r : Fin d → ℕ) (hr : ∀ j, r j < p - 1)
    (hprim : IsPrimitivePeriod hd r) (uA : kˣ) :
    letI : Fact p.Prime := ⟨hp.out⟩
    let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
    let A := FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r hr uA
    let rStar : Fin d → ℕ := fun j => p - 2 - r j
    let AStar := FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd rStar (fun j => by dsimp [rStar]; omega) uA⁻¹
    letI : Mul P.Carrier := inferInstanceAs (Mul (AcrisMod (p := p) 1))
    ∃ (tA : TcrisHom A P) (tAStar : TcrisHom AStar P),
      ∑ j : Fin d, tA.toLinearMap (Pi.single j (1 : k)) * tAStar.toLinearMap (Pi.single j (1 : k)) ≠ 0 := by
  classical
  haveI : Fact p.Prime := ⟨hp.out⟩
  let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
  let A := FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r hr uA
  let rStar : Fin d → ℕ := fun j => p - 2 - r j
  have hrStar : ∀ j, rStar j < p - 1 := fun j => by dsimp [rStar]; omega
  let AStar := FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd rStar hrStar uA⁻¹
  have hprimStar : IsPrimitivePeriod hd rStar := isPrimitivePeriod_dual hd hr hprim
  -- Pick `π : OFlat` with `π ^ (p^d - 1) = constantCoeff xi`.
  have hpd_pos : 0 < p ^ d - 1 := by
    have : 2 ≤ p ^ d := le_trans hp.out.two_le (by simpa using Nat.pow_le_pow_right hp.out.pos hd)
    omega
  haveI : IsAbsIntegrallyClosed (OFlat (p := p)) := OFlat.isAbsIntegrallyClosed
  let Q : Polynomial (OFlat (p := p)) := Polynomial.X ^ (p ^ d - 1) - Polynomial.C (WittVector.constantCoeff (xi (p := p)))
  have hdeg_lt : (Polynomial.C (WittVector.constantCoeff (xi (p := p)))).degree <
      (Polynomial.X ^ (p ^ d - 1) : Polynomial (OFlat (p := p))).degree :=
    lt_of_le_of_lt Polynomial.degree_C_le (by rw [Polynomial.degree_X_pow]; exact WithBot.coe_lt_coe.mpr hpd_pos)
  obtain ⟨π, hπ_root⟩ := IsAbsIntegrallyClosed.exists_root Q
    ((Polynomial.monic_X_pow _).sub_of_left hdeg_lt)
    (by rw [Polynomial.natDegree_eq_of_degree_eq_some
      (by rw [Polynomial.degree_sub_eq_left_of_degree_lt hdeg_lt, Polynomial.degree_X_pow])]; exact hpd_pos)
  have hπ : π ^ (p ^ d - 1) = WittVector.constantCoeff (xi (p := p)) :=
    sub_eq_zero.mp (by simpa [Q, Polynomial.IsRoot.def] using hπ_root)
  have hξ_ne : WittVector.constantCoeff (xi (p := p)) ≠ 0 := (constantCoeff_xi_eq_pow_tau (p := p)).2.1
  have hπ_ne : π ≠ 0 := fun h0 => hξ_ne (by rw [← hπ, h0, zero_pow (Nat.ne_of_gt hpd_pos)])
  have hπ_res : IsLocalRing.residue (OFlat (p := p)) π = 0 := by
    have h1 : (IsLocalRing.residue (OFlat (p := p)) π) ^ (p ^ d - 1) = 0 := by
      rw [← map_pow, hπ]; exact (constantCoeff_xi_eq_pow_tau (p := p)).2.2
    exact eq_zero_of_pow_eq_zero h1
  -- Get `LeadingTermMap`s and `equivResSubfield` for `A` and `A*`.
  obtain ⟨Φ⟩ := exists_leadingTermMap_cyclicSimpleWittModOne (p := p) hperf ι ψ hfix hd r hr uA hπ
  obtain ⟨ΦStar⟩ := exists_leadingTermMap_cyclicSimpleWittModOne (p := p) hperf ι ψ hfix hd rStar hrStar uA⁻¹ hπ
  obtain ⟨α, hα_ne, hα_pow, Ψ, hΨ⟩ := Φ.equivResSubfield hInertia hprim hπ
  obtain ⟨αStar, hαStar_ne, hαStar_pow, ΨStar, hΨStar⟩ := ΦStar.equivResSubfield hInertia hprimStar hπ
  -- Note `(α * αStar) ^ (p^d - 1) = 1`, so `α * αStar ∈ (resSubfield p d) \ {0}`.
  have hαα_pow : (α * αStar) ^ (p ^ d - 1) = 1 := by
    rw [mul_pow, hα_pow, hαStar_pow, ← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
  have hαα_ne : α * αStar ≠ 0 := mul_ne_zero hα_ne hαStar_ne
  have hαα_inv_mem : (α * αStar)⁻¹ ∈ resSubfield p d := by
    change ((α * αStar)⁻¹) ^ (p ^ d) = (α * αStar)⁻¹
    rw [inv_pow, show p ^ d = (p ^ d - 1) + 1 by omega, pow_succ, hαα_pow, one_mul]
  obtain ⟨γ, hγ_tr⟩ := exists_resSubfield_trace_ne_zero (p := p) hd
  let tA : TcrisHom A P := Ψ.symm 1
  let tAStar : TcrisHom AStar P := ΨStar.symm (γ * ⟨(α * αStar)⁻¹, hαα_inv_mem⟩)
  have hΨ_tA : Ψ tA = 1 := Ψ.apply_symm_apply 1
  have hΨStar_tAStar : ΨStar tAStar = γ * ⟨(α * αStar)⁻¹, hαα_inv_mem⟩ :=
    ΨStar.apply_symm_apply _
  have hΦ_tA : Φ.toAddHom tA = α := by
    have h1 := hΨ tA
    rw [hΨ_tA] at h1
    change (1 : IsLocalRing.ResidueField (OFlat (p := p))) = α⁻¹ * Φ.toAddHom tA at h1
    calc Φ.toAddHom tA = α * (α⁻¹ * Φ.toAddHom tA) := by rw [← mul_assoc, mul_inv_cancel₀ hα_ne, one_mul]
      _ = α := by rw [← h1, mul_one]
  have hΦ_tAStar : ΦStar.toAddHom tAStar = αStar * γ.1 * (α * αStar)⁻¹ := by
    have h1 := hΨStar tAStar
    rw [hΨStar_tAStar] at h1
    change γ.1 * (α * αStar)⁻¹ = αStar⁻¹ * ΦStar.toAddHom tAStar at h1
    calc ΦStar.toAddHom tAStar = αStar * (αStar⁻¹ * ΦStar.toAddHom tAStar) := by
            rw [← mul_assoc, mul_inv_cancel₀ hαStar_ne, one_mul]
      _ = αStar * (γ.1 * (α * αStar)⁻¹) := by rw [← h1]
      _ = αStar * γ.1 * (α * αStar)⁻¹ := by ring
  have hprod_Φ : Φ.toAddHom tA * ΦStar.toAddHom tAStar = γ.1 := by
    rw [hΦ_tA, hΦ_tAStar]
    calc α * (αStar * γ.1 * (α * αStar)⁻¹) = ((α * αStar) * (α * αStar)⁻¹) * γ.1 := by ring
      _ = γ.1 := by rw [mul_inv_cancel₀ hαα_ne, one_mul]
  -- Lift all coordinates of `tA` and `tAStar` and check that their pairing sum is nonzero.
  refine ⟨tA, tAStar, fun hsum0 => hγ_tr ?_⟩
  obtain ⟨xL, b, y, c, hy, hmk, hxL, hb, hres⟩ :=
    cyclicSimple_all_lifts_of_leadingTerm hperf ι ψ hfix hd r hr uA hπ Φ tA
  obtain ⟨xLS, bS, yS, cS, hyS, hmkS, hxLS, hbS, hresS⟩ :=
    cyclicSimple_all_lifts_of_leadingTerm hperf ι ψ hfix hd rStar hrStar uA⁻¹ hπ ΦStar tAStar
  let E0 : ℕ := (p - 2) * ∑ m : Fin d, p ^ (d - 1 - m.val)
  have hN_add : ∀ j : Fin d, cyclicWeightNat p hd r j + cyclicWeightNat p hd rStar j = E0 := fun j => by
    unfold cyclicWeightNat
    change _ = (p - 2) * ∑ m : Fin d, p ^ (d - 1 - m.val)
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hrm := hr ⟨(j.val + 1 + m.val) % d, Nat.mod_lt _ hd⟩
    dsimp only [rStar]
    rw [← mul_add, show r ⟨(j.val + 1 + m.val) % d, Nat.mod_lt _ hd⟩ +
      (p - 2 - r ⟨(j.val + 1 + m.val) % d, Nat.mod_lt _ hd⟩) = p - 2 by omega, mul_comm]
  have hE0_lt : E0 < p ^ d - 1 := by
    have h1 : cyclicWeightNat p hd r ⟨0, hd⟩ + cyclicWeightNat p hd rStar ⟨0, hd⟩ = E0 := hN_add ⟨0, hd⟩
    have hmul : (p - 1) * E0 = (p - 2) * (p ^ d - 1) := by
      have hgeom : (p - 1) * ∑ m : Fin d, p ^ (d - 1 - m.val) = p ^ d - 1 := by
        have h := geom_sum_rev_mul p d hp.out.pos
        simpa [Fin.sum_univ_eq_sum_range] using h
      calc (p - 1) * E0 = (p - 2) * ((p - 1) * ∑ m : Fin d, p ^ (d - 1 - m.val)) := by dsimp only [E0]; ring
        _ = (p - 2) * (p ^ d - 1) := by rw [hgeom]
    have hlt : (p - 1) * E0 < (p - 1) * (p ^ d - 1) := by
      rw [hmul]
      exact mul_lt_mul_of_pos_right (by omega : p - 2 < p - 1) hpd_pos
    exact lt_of_mul_lt_mul_left hlt (Nat.zero_le _)
  have hsum_mk : AcrisMod.mk (p := p) 1 (∑ j : Fin d, xL j * xLS j) = 0 := by
    rw [map_sum]; simp_rw [map_mul, hmk, hmkS]; exact hsum0
  have hwf := Ideal.Quotient.eq_zero_iff_mem.mp hsum_mk
  rw [Ideal.mem_span_singleton, pow_one] at hwf
  -- `∑ j, xL j * xLS j = ofAinf (xi^(p - 2) * ∑ j, b j * bS j) + Y` with `Y ∈ pdFil p`.
  let Yj : Fin d → Acris (p := p) := fun j =>
    Acris.ofAinf (xi (p := p) ^ (r j) * b j) * yS j + y j * Acris.ofAinf (xi (p := p) ^ (rStar j) * bS j) + y j * yS j
  have hYj_pd : ∀ j, Yj j ∈ Acris.pdFil (p := p) p := fun j =>
    Submodule.add_mem _ (Submodule.add_mem _ (Ideal.mul_mem_left _ _ (hyS j)) (Ideal.mul_mem_right _ _ (hy j)))
      (Ideal.mul_mem_left _ _ (hyS j))
  have hdecomp : ∑ j : Fin d, xL j * xLS j =
      Acris.ofAinf (xi (p := p) ^ (p - 2) * ∑ j : Fin d, b j * bS j) + ∑ j : Fin d, Yj j := by
    rw [Finset.mul_sum, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hrsum : r j + rStar j = p - 2 := by
      change r j + (p - 2 - r j) = p - 2
      have := hr j; omega
    rw [hxL j, hxLS j]
    have hprod : Acris.ofAinf (xi (p := p) ^ (r j) * b j) * Acris.ofAinf (xi (p := p) ^ (rStar j) * bS j) =
        Acris.ofAinf (xi (p := p) ^ (p - 2) * (b j * bS j)) := by
      rw [← map_mul]; congr 1
      calc (xi (p := p) ^ (r j) * b j) * (xi (p := p) ^ (rStar j) * bS j)
          = (xi (p := p) ^ (r j) * xi (p := p) ^ (rStar j)) * (b j * bS j) := by ring
        _ = xi (p := p) ^ (p - 2) * (b j * bS j) := by rw [← pow_add, hrsum]
    dsimp only [Yj]; linear_combination hprod
  have hY_pd : ∑ j : Fin d, Yj j ∈ Acris.pdFil (p := p) p := Submodule.sum_mem _ fun j _ => hYj_pd j
  have hp_dvd : (p : Acris (p := p)) ∣
      Acris.ofAinf (xi (p := p) ^ (p - 2) * ∑ j : Fin d, b j * bS j) + ∑ j : Fin d, Yj j := by
    rw [← hdecomp]; exact hwf
  have hdvd := Acris.xi_pow_p_dvd_constantCoeff_of_mem_p_add_pdFil_p hY_pd hp_dvd
  rw [map_mul, map_pow, map_sum] at hdvd
  have hcc_sum : (∑ j : Fin d, WittVector.constantCoeff (b j * bS j)) =
      (∑ j : Fin d, c j * cS j) * π ^ E0 := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, hb j, hbS j]
    calc (c j * π ^ cyclicWeightNat p hd r j) * (cS j * π ^ cyclicWeightNat p hd rStar j)
        = (c j * cS j) * (π ^ cyclicWeightNat p hd r j * π ^ cyclicWeightNat p hd rStar j) := by ring
      _ = (c j * cS j) * π ^ E0 := by rw [← pow_add, hN_add j]
  rw [hcc_sum] at hdvd
  rcases hdvd with ⟨q, hq⟩
  have hπ_dvd : π ∣ ∑ j : Fin d, c j * cS j := by
    have hlt : (p - 2) * (p ^ d - 1) + E0 < p * (p ^ d - 1) := by
      calc (p - 2) * (p ^ d - 1) + E0 < (p - 2) * (p ^ d - 1) + (p ^ d - 1) :=
            Nat.add_lt_add_left hE0_lt _
        _ = (p - 2 + 1) * (p ^ d - 1) := by ring
        _ ≤ p * (p ^ d - 1) := Nat.mul_le_mul_right _ (by omega)
    refine ⟨π ^ (p * (p ^ d - 1) - ((p - 2) * (p ^ d - 1) + E0) - 1) * q, ?_⟩
    apply mul_left_cancel₀ (pow_ne_zero ((p - 2) * (p ^ d - 1) + E0) hπ_ne)
    have h1 : (WittVector.constantCoeff (xi (p := p))) ^ (p - 2) * ((∑ j : Fin d, c j * cS j) * π ^ E0) =
        π ^ ((p - 2) * (p ^ d - 1) + E0) * ∑ j : Fin d, c j * cS j := by
      rw [← hπ, ← pow_mul, mul_comm (p ^ d - 1) (p - 2), pow_add]; ring
    have h2 : (WittVector.constantCoeff (xi (p := p))) ^ p * q = π ^ (p * (p ^ d - 1)) * q := by
      rw [← hπ, ← pow_mul, mul_comm (p ^ d - 1) p]
    rw [h1, h2] at hq
    rw [hq]
    have hexp : ((p - 2) * (p ^ d - 1) + E0) + 1 + (p * (p ^ d - 1) - ((p - 2) * (p ^ d - 1) + E0) - 1) =
        p * (p ^ d - 1) := by omega
    calc π ^ (p * (p ^ d - 1)) * q
        = π ^ (((p - 2) * (p ^ d - 1) + E0) + 1 + (p * (p ^ d - 1) - ((p - 2) * (p ^ d - 1) + E0) - 1)) * q := by rw [hexp]
      _ = π ^ ((p - 2) * (p ^ d - 1) + E0) * (π * (π ^ (p * (p ^ d - 1) - ((p - 2) * (p ^ d - 1) + E0) - 1) * q)) := by
          rw [pow_add, pow_add, pow_one]; ring
  rcases hπ_dvd with ⟨r0, hr0⟩
  have hres_zero : IsLocalRing.residue (OFlat (p := p)) (∑ j : Fin d, c j * cS j) = 0 := by
    rw [hr0, map_mul, hπ_res, zero_mul]
  rw [map_sum] at hres_zero
  rw [← hres_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, hres j, hresS j, ← mul_pow, hprod_Φ]

/-- Given a `Γ`-equivariant splitting `τ` of `T(S)` for an `RC` extension `S : 0 → A → E → M → 0`,
constructs a `Γ`-equivariant splitting `τ*` of `T(S*)` for the Cartier dual `CR` extension `S*`. -/
private lemma dualRC_gal_split_of_gal_split.{u, w}
    {k : Type u} [Field k] [CharP k p] [Fintype k] (hperf : Function.Surjective (frobenius k p))
    (hp5 : 5 ≤ p)
    (ι : k →+* OFlat (p := p))
    {Γ : Type w} [Group Γ] (ψ : Γ →* Gp p) (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (hInertia : ∀ g ∈ inertiaGroup (Gp p) (intQpBar p), ∃ γ : Γ, ψ γ = g)
    (s : ℕ) (hs : s < p - 1) (uM : (@WittMod p ⟨hp.out⟩ k _ 1)ˣ)
    {d : ℕ} (hd : 0 < d) (r : Fin d → ℕ) (hr : ∀ j, r j < p - 1)
    (hprim : IsPrimitivePeriod hd r) (uA : kˣ)
    {E : FLModule.{u, u} (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p}
    (S : FLModule.StrictShortExact
      (FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r hr uA) E
      (FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p s hs uM))
    (e₀ : E.Carrier) (he₀_fil : e₀ ∈ E.fil s)
    (a₀ : Fin d → k) (ha₀ : S.ι.toLinearMap a₀ = E.divFrob s ⟨e₀, he₀_fil⟩ - uM.val • e₀)
    (τ : TcrisHom E (AcrisModUnramTarget (p := p) ι 1 ψ hfix) →+
      TcrisHom (FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p s hs uM)
        (AcrisModUnramTarget (p := p) ι 1 ψ hfix))
    (hτ_gal : ∀ g t, τ (TcrisHom.galAction E (AcrisModUnramTarget (p := p) ι 1 ψ hfix) g t) =
      TcrisHom.galAction _ (AcrisModUnramTarget (p := p) ι 1 ψ hfix) g (τ t))
    (hτ_sec : ∀ g, τ (TcrisHom.map (AcrisModUnramTarget (p := p) ι 1 ψ hfix) S.π g) = g) :
    letI : Fact p.Prime := ⟨hp.out⟩
    let eW := WittMod.equivModOne p hperf
    let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
    let rStar : Fin d → ℕ := fun j => p - 2 - r j
    let hrStar : ∀ j, rStar j < p - 1 := fun j => by dsimp [rStar]; omega
    let sStar : ℕ := p - 2 - s
    let hsStar : sStar < p - 1 := by dsimp [sStar]; omega
    let vA : Fin d → kˣ := fun j => if (finNext hd j).val = 0 then uA else 1
    let cStar : Fin d → k := fun j => -(vA j).inv * (Units.map eW.toMonoidHom uM).inv * a₀ (finNext hd j)
    let SStar := dualRC_strictShortExact (p := p) hperf hd rStar hrStar uA⁻¹ sStar hsStar uM⁻¹ cStar
    ∃ τStar : TcrisHom _ P →+ TcrisHom _ P,
      (∀ g t, τStar (TcrisHom.galAction _ P g t) = TcrisHom.galAction _ P g (τStar t)) ∧
      (∀ g, τStar (TcrisHom.map P SStar.π g) = g) := by
  classical
  haveI : Fact p.Prime := ⟨hp.out⟩
  let eW := WittMod.equivModOne p hperf
  let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
  let rStar : Fin d → ℕ := fun j => p - 2 - r j
  have hrStar : ∀ j, rStar j < p - 1 := fun j => by dsimp [rStar]; omega
  let sStar : ℕ := p - 2 - s
  have hsStar : sStar < p - 1 := by dsimp [sStar]; omega
  let vA : Fin d → kˣ := fun j => if (finNext hd j).val = 0 then uA else 1
  let cStar : Fin d → k := fun j => -(vA j).inv * (Units.map eW.toMonoidHom uM).inv * a₀ (finNext hd j)
  let A := FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r hr uA
  let M := FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p s hs uM
  let AStar := FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd rStar hrStar uA⁻¹
  let MStar := FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p sStar hsStar uM⁻¹
  let SStar := dualRC_strictShortExact (p := p) hperf hd rStar hrStar uA⁻¹ sStar hsStar uM⁻¹ cStar
  let EStar := (dualRC_ext_k (p := p) k hperf d hd rStar hrStar uA⁻¹ sStar hsStar
    (Units.map eW.toMonoidHom uM⁻¹) cStar).restrictScalars
    eW.toRingHom (WittMod.equivModOne_frob p hperf) hperf
  let Rp2 := FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p (p - 2) (by omega) 1
  obtain ⟨B, hB_one, hB_gal⟩ := dualRC_pairing hperf hp5 ι ψ hfix s hs uM hd r hr uA S e₀ he₀_fil a₀ ha₀
  -- Exact sequences for `T(S)` and `T(S*)`.
  have hM_dev : FLModule.HasCyclicSimpleDevissage (p := p) hperf M :=
    FLModule.HasCyclicSimpleDevissage.rankOneUnit M s hs uM
      ⟨FLModule.Hom.id M, FLModule.Hom.id M, FLModule.Hom.ext (fun _ => rfl), FLModule.Hom.ext (fun _ => rfl)⟩
  have hAS_dev : FLModule.HasCyclicSimpleDevissage (p := p) hperf AStar :=
    FLModule.HasCyclicSimpleDevissage.cyclicSimple AStar d hd rStar hrStar uA⁻¹
      ⟨FLModule.Hom.id AStar, FLModule.Hom.id AStar, FLModule.Hom.ext (fun _ => rfl), FLModule.Hom.ext (fun _ => rfl)⟩
  obtain ⟨hS_inj, hS_exact, hS_surj⟩ :=
    TcrisHom.shortExact_unram_of_cyclicSimpleDevissage (p := p) hperf ι ψ hfix S hM_dev
  obtain ⟨hSS_inj, hSS_exact, hSS_surj⟩ :=
    TcrisHom.shortExact_unram_of_cyclicSimpleDevissage (p := p) hperf ι ψ hfix SStar hAS_dev
  -- Define `W* := { f* ∈ T(E*) | ∀ f ∈ ker τ, B f f* = 0 }`.
  let WStar : AddSubgroup (TcrisHom EStar P) :=
    { carrier := { fStar | ∀ f : TcrisHom E P, τ f = 0 → B f fStar = 0 }
      add_mem' := fun {a b} ha hb f hf => by rw [map_add, ha f hf, hb f hf, add_zero]
      zero_mem' := fun f _ => map_zero (B f)
      neg_mem' := fun {a} ha f hf => by rw [map_neg, ha f hf, neg_zero] }
  have hWStar_gal : ∀ (g : Γ) (fStar : TcrisHom EStar P), fStar ∈ WStar →
      TcrisHom.galAction EStar P g fStar ∈ WStar := by
    intro g fStar hfStar f hf
    have hfg : τ (TcrisHom.galAction E P g⁻¹ f) = 0 := by
      rw [hτ_gal, hf, TcrisHom.galAction_zero]
    have h0 := hfStar (TcrisHom.galAction E P g⁻¹ f) hfg
    have h1 := congrArg (TcrisHom.galAction Rp2 P g) h0
    rw [TcrisHom.galAction_zero, ← hB_gal, ← TcrisHom.galAction_mul, mul_inv_cancel,
      TcrisHom.galAction_one] at h1
    exact h1
  -- Typed coordinate evaluations in `AcrisMod 1` for `T(A)` and `T(A*)`.
  let evA : TcrisHom A P → Fin d → AcrisMod (p := p) 1 :=
    fun tA j => tA.toLinearMap (Pi.single j (1 : k))
  let evAS : TcrisHom AStar P → Fin d → AcrisMod (p := p) 1 :=
    fun u j => u.toLinearMap (Pi.single j (1 : k))
  -- Fact A: `WStar ∩ range(T(SStar.π)) = ⊥`.
  have hW_disj : ∀ tAS : TcrisHom AStar P, TcrisHom.map P SStar.π tAS ∈ WStar → tAS = 0 := by
    intro tAS htAS
    -- Show `∀ tA ∈ T(A), ∑ j, tA(e_j) * tAS(e*_j) = 0`.
    let KStar : AddSubgroup (TcrisHom AStar P) :=
      { carrier := { u | ∀ tA : TcrisHom A P, ∑ j : Fin d, evA tA j * evAS u j = 0 }
        add_mem' := fun {a b} ha hb tA => by
          have hadd : ∀ j, evAS (a + b) j = evAS a j + evAS b j := fun _ => rfl
          have ha' : ∑ j : Fin d, evA tA j * evAS a j = 0 := ha tA
          have hb' : ∑ j : Fin d, evA tA j * evAS b j = 0 := hb tA
          simp_rw [hadd, mul_add, Finset.sum_add_distrib, ha', hb', add_zero]
        zero_mem' := fun tA => Finset.sum_eq_zero fun j _ => by
          have h0 : evAS 0 j = 0 := rfl
          rw [h0, mul_zero]
        neg_mem' := fun {a} ha tA => by
          have hneg : ∀ j, evAS (-a) j = -evAS a j := fun _ => rfl
          have ha' : ∑ j : Fin d, evA tA j * evAS a j = 0 := ha tA
          simp_rw [hneg, mul_neg, Finset.sum_neg_distrib, ha', neg_zero] }
    have hKStar_mem : ∀ u : TcrisHom AStar P, u ∈ KStar ↔
        ∀ tA : TcrisHom A P, ∑ j : Fin d, evA tA j * evAS u j = 0 := fun _ => Iff.rfl
    have hKStar_gal : ∀ (g : Γ) (u : TcrisHom AStar P), u ∈ KStar →
        TcrisHom.galAction AStar P g u ∈ KStar := by
      intro g u hu
      refine (hKStar_mem _).mpr fun tA => ?_
      have hu' := (hKStar_mem u).mp hu
      have hgg : TcrisHom.galAction A P g (TcrisHom.galAction A P g⁻¹ tA) = tA := by
        rw [← TcrisHom.galAction_mul, mul_inv_cancel, TcrisHom.galAction_one]
      have h1 := congrArg (AcrisMod.galAct (p := p) 1 (ψ g))
        (hu' (TcrisHom.galAction A P g⁻¹ tA))
      rw [map_zero, map_sum] at h1
      refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h1
      rw [map_mul]
      exact congrArg₂ (· * ·) (congrArg (fun t : TcrisHom A P => evA t j) hgg).symm rfl
    have hKStar_ne_top : KStar ≠ ⊤ := by
      intro htop
      obtain ⟨tA, tAStar, hne⟩ :=
        dualRC_pairing_nondegenerate_A hperf hp5 ι ψ hfix hInertia hd r hr hprim uA
      have hmem : tAStar ∈ KStar := by rw [htop]; exact AddSubgroup.mem_top _
      exact hne ((hKStar_mem tAStar).mp hmem tA)
    have hKStar_bot : KStar = ⊥ :=
      (TcrisHom.irred_cyclicSimpleWittModOne_of_isPrimitivePeriod (p := p) hperf ι ψ hfix hInertia
        d hd rStar hrStar (isPrimitivePeriod_dual hd hr hprim) uA⁻¹ KStar hKStar_gal).resolve_right hKStar_ne_top
    have htAS_mem : tAS ∈ KStar := by
      refine (hKStar_mem tAS).mpr fun tA => ?_
      obtain ⟨f₀, hf₀⟩ := hS_surj tA
      let f : TcrisHom E P := f₀ - TcrisHom.map P S.π (τ f₀)
      have hf_τ : τ f = 0 := by
        change τ (f₀ - TcrisHom.map P S.π (τ f₀)) = 0
        rw [map_sub, hτ_sec, sub_self]
      have hf_ι : TcrisHom.map P S.ι f = tA := by
        change TcrisHom.map P S.ι (f₀ - TcrisHom.map P S.π (τ f₀)) = tA
        rw [map_sub, hf₀, (hS_exact _).mpr ⟨τ f₀, rfl⟩, sub_zero]
      have hB0 : (B f (TcrisHom.map P SStar.π tAS)).toLinearMap 1 = 0 :=
        congrArg (fun h : TcrisHom Rp2 P => h.toLinearMap 1) (htAS f hf_τ)
      have hB1 := (hB_one f (TcrisHom.map P SStar.π tAS)).symm.trans hB0
      let F0 : AcrisMod (p := p) 1 := f.toLinearMap e₀
      let Z0 : AcrisMod (p := p) 1 := tAS.toLinearMap (0 : AStar.Carrier)
      have hZ0 : Z0 = 0 := tAS.toLinearMap.map_zero
      have hB2 : (∑ j : Fin d, evA (TcrisHom.map P S.ι f) j * evAS tAS j) + F0 * Z0 = 0 := hB1
      rw [hZ0, mul_zero, add_zero, hf_ι] at hB2
      exact hB2
    rw [hKStar_bot, AddSubgroup.mem_bot] at htAS_mem
    exact htAS_mem
  -- Fact B: Cardinality pigeonhole gives `T(SStar.ι)|_{WStar} : WStar ≃+ T(MStar)`.
  -- First compute cardinalities: `|T(A)| = p^d`, `|T(A*)| = p^d`, `|T(M*)| = p`, `|T(Rp2)| = p`.
  obtain ⟨_, _, ⟨eMStar⟩, _⟩ := TcrisHom.exists_linearEquiv_rankOneUnit_zpModOne hperf ι sStar hsStar uM⁻¹ ψ hfix
  obtain ⟨_, _, ⟨eRp2⟩, _⟩ := TcrisHom.exists_linearEquiv_rankOneUnit_zpModOne hperf ι (p - 2) (by omega) 1 ψ hfix
  have hpd_pos : 0 < p ^ d - 1 := by
    have : 2 ≤ p ^ d := le_trans hp.out.two_le (by simpa using Nat.pow_le_pow_right hp.out.pos hd)
    omega
  haveI : IsAbsIntegrallyClosed (OFlat (p := p)) := OFlat.isAbsIntegrallyClosed
  let Q : Polynomial (OFlat (p := p)) := Polynomial.X ^ (p ^ d - 1) - Polynomial.C (WittVector.constantCoeff (xi (p := p)))
  have hdeg_lt : (Polynomial.C (WittVector.constantCoeff (xi (p := p)))).degree <
      (Polynomial.X ^ (p ^ d - 1) : Polynomial (OFlat (p := p))).degree :=
    lt_of_le_of_lt Polynomial.degree_C_le (by rw [Polynomial.degree_X_pow]; exact WithBot.coe_lt_coe.mpr hpd_pos)
  obtain ⟨π, hπ_root⟩ := IsAbsIntegrallyClosed.exists_root Q
    ((Polynomial.monic_X_pow _).sub_of_left hdeg_lt)
    (by rw [Polynomial.natDegree_eq_of_degree_eq_some
      (by rw [Polynomial.degree_sub_eq_left_of_degree_lt hdeg_lt, Polynomial.degree_X_pow])]; exact hpd_pos)
  have hπ : π ^ (p ^ d - 1) = WittVector.constantCoeff (xi (p := p)) :=
    sub_eq_zero.mp (by simpa [Q, Polynomial.IsRoot.def] using hπ_root)
  obtain ⟨ΦA⟩ := exists_leadingTermMap_cyclicSimpleWittModOne (p := p) hperf ι ψ hfix hd r hr uA hπ
  obtain ⟨ΦAS⟩ := exists_leadingTermMap_cyclicSimpleWittModOne (p := p) hperf ι ψ hfix hd rStar hrStar uA⁻¹ hπ
  obtain ⟨_, _, _, ΨA, _⟩ := ΦA.equivResSubfield hInertia hprim hπ
  obtain ⟨_, _, _, ΨAS, _⟩ := ΦAS.equivResSubfield hInertia (isPrimitivePeriod_dual hd hr hprim) hπ
  obtain ⟨hft_res, hcard_res⟩ := resSubfield_card (p := p) hd
  haveI : Finite (resSubfield p d) := @Finite.of_fintype _ hft_res
  have hZp1_equiv : Nonempty (ZpMod p 1 ≃+ ZMod p) := by
    have hsurj : Function.Surjective (PadicInt.toZModPow (p := p) 1) := by
      intro x
      obtain ⟨n, rfl⟩ := ZMod.intCast_surjective x
      exact ⟨(n : ℤ_[p]), map_intCast _ n⟩
    have hker : RingHom.ker (PadicInt.toZModPow (p := p) 1) = Ideal.span {(p : ℤ_[p]) ^ 1} :=
      PadicInt.ker_toZModPow (p := p) 1
    let e1 : ZpMod p 1 ≃+* ZMod (p ^ 1) :=
      (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
    let e2 : ZMod (p ^ 1) ≃+* ZMod p := ZMod.ringEquivCongr (pow_one p)
    exact ⟨(e1.trans e2).toAddEquiv⟩
  obtain ⟨eZp1⟩ := hZp1_equiv
  let eMS : TcrisHom MStar P ≃+ ZMod p := eMStar.trans eZp1
  let eRp : TcrisHom Rp2 P ≃+ ZMod p := eRp2.trans eZp1
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  haveI : Finite (TcrisHom MStar P) := Finite.of_equiv (ZMod p) eMS.symm.toEquiv
  have hcard_MS : Nat.card (TcrisHom MStar P) = p :=
    (Nat.card_congr eMS.toEquiv).trans (Nat.card_zmod p)
  have hcard_AS : Nat.card (TcrisHom AStar P) = p ^ d :=
    (Nat.card_congr ΨAS.toEquiv).trans hcard_res
  -- `ker(τ) ≃+ T(A) ≃+ resSubfield p d`.
  let Kτ : AddSubgroup (TcrisHom E P) := τ.ker
  let φK : Kτ →+ TcrisHom A P := (TcrisHom.map P S.ι).comp Kτ.subtype
  have hφK_inj : Function.Injective φK := by
    refine (injective_iff_map_eq_zero φK).mpr ?_
    rintro ⟨a, ha⟩ h0
    have hτa : τ a = 0 := AddMonoidHom.mem_ker.mp ha
    have h0' : TcrisHom.map P S.ι a = 0 := h0
    obtain ⟨g, hg⟩ := (hS_exact a).mp h0'
    have hg0 : g = 0 := by
      have h1 := congrArg τ hg
      rw [hτ_sec, hτa] at h1
      exact h1
    apply Subtype.ext
    change a = 0
    rw [← hg, hg0, map_zero]
  have hφK_surj : Function.Surjective φK := by
    intro tA
    obtain ⟨f₀, hf₀⟩ := hS_surj tA
    have hmem : f₀ - TcrisHom.map P S.π (τ f₀) ∈ Kτ := by
      refine AddMonoidHom.mem_ker.mpr ?_
      rw [map_sub, hτ_sec, sub_self]
    refine ⟨⟨_, hmem⟩, ?_⟩
    change TcrisHom.map P S.ι (f₀ - TcrisHom.map P S.π (τ f₀)) = tA
    rw [map_sub, hf₀, (hS_exact _).mpr ⟨τ f₀, rfl⟩, sub_zero]
  let eKτ : Kτ ≃+ resSubfield p d := (AddEquiv.ofBijective φK ⟨hφK_inj, hφK_surj⟩).trans ΨA
  -- `|T(E*)| = |T(A*)| * |T(M*)| = p^d * p` by Lagrange along `T(SStar.ι)`.
  let ρ : TcrisHom EStar P →+ TcrisHom MStar P := TcrisHom.map P SStar.ι
  have hρ_surj : Function.Surjective ρ := hSS_surj
  have hker_ρ : Nat.card ρ.ker = p ^ d := by
    have hbij : Function.Bijective (fun a : TcrisHom AStar P =>
        (⟨TcrisHom.map P SStar.π a,
          AddMonoidHom.mem_ker.mpr ((hSS_exact _).mpr ⟨a, rfl⟩)⟩ : ρ.ker)) := by
      constructor
      · intro a b hab
        exact hSS_inj (congrArg Subtype.val hab)
      · rintro ⟨x, hx⟩
        obtain ⟨a, ha⟩ := (hSS_exact x).mp (AddMonoidHom.mem_ker.mp hx)
        exact ⟨a, Subtype.ext ha⟩
    exact (Nat.card_eq_of_bijective _ hbij).symm.trans hcard_AS
  have hcard_ES : Nat.card (TcrisHom EStar P) = p ^ d * p := by
    calc Nat.card (TcrisHom EStar P)
        = Nat.card (TcrisHom EStar P ⧸ ρ.ker) * Nat.card ρ.ker :=
          AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup ρ.ker
      _ = p * p ^ d := by
          rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective ρ hρ_surj).toEquiv,
            hcard_MS, hker_ρ]
      _ = p ^ d * p := mul_comm _ _
  -- Define `Φ_B : T(E*) →+ (Kτ →+ T(Rp2))` with `ker Φ_B = WStar`.
  let Φ_B : TcrisHom EStar P →+ (Kτ →+ TcrisHom Rp2 P) :=
    { toFun := fun fStar =>
        { toFun := fun f => B f.1 fStar
          map_zero' :=
            congrArg (fun h : TcrisHom EStar P →+ TcrisHom Rp2 P => h fStar) (map_zero B)
          map_add' := fun a b =>
            congrArg (fun h : TcrisHom EStar P →+ TcrisHom Rp2 P => h fStar)
              (map_add B a.1 b.1) }
      map_zero' := AddMonoidHom.ext fun f => map_zero (B f.1)
      map_add' := fun a b => AddMonoidHom.ext fun f => map_add (B f.1) a b }
  have hker_Φ : Φ_B.ker = WStar := by
    ext fStar
    simp only [AddMonoidHom.mem_ker, AddMonoidHom.ext_iff, AddMonoidHom.zero_apply]
    constructor
    · intro h f hf; exact h ⟨f, hf⟩
    · intro h ⟨f, hf⟩; exact h f hf
  -- By Lagrange: `|WStar| * |range Φ_B| = |T(E*)| = p^d * p`, and `|range Φ_B| ≤ p^d`, so `p ≤ |WStar|`.
  have hcard_mul : Nat.card WStar * Nat.card Φ_B.range = p ^ d * p := by
    have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup Φ_B.ker
    rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange Φ_B).toEquiv, hker_Φ, hcard_ES] at h1
    exact (mul_comm _ _).trans h1.symm
  have hrange_le : Nat.card Φ_B.range ≤ p ^ d := by
    haveI : CharP (resSubfield p d) p := inferInstance
    letI : Algebra (ZMod p) (resSubfield p d) := ZMod.algebra (resSubfield p d) p
    have hdual : Nat.card (resSubfield p d →ₗ[ZMod p] ZMod p) = p ^ d := by
      have h1 := Module.natCard_eq_pow_finrank (K := ZMod p)
        (V := Module.Dual (ZMod p) (resSubfield p d))
      have h2 := Module.natCard_eq_pow_finrank (K := ZMod p) (V := resSubfield p d)
      rw [Subspace.dual_finrank_eq] at h1
      exact h1.trans (h2.symm.trans hcard_res)
    haveI : Finite (resSubfield p d →ₗ[ZMod p] ZMod p) :=
      Nat.finite_of_card_ne_zero (by rw [hdual]; exact pow_ne_zero d hp.out.ne_zero)
    let J : Φ_B.range → (resSubfield p d →ₗ[ZMod p] ZMod p) := fun h =>
      AddMonoidHom.toZModLinearMap p (eRp.toAddMonoidHom.comp (h.1.comp eKτ.symm.toAddMonoidHom))
    have hJ_inj : Function.Injective J := by
      rintro ⟨h1, hh1⟩ ⟨h2, hh2⟩ h12
      apply Subtype.ext
      refine AddMonoidHom.ext fun x => eRp.injective ?_
      have h3 := congrArg (fun L : resSubfield p d →ₗ[ZMod p] ZMod p => L (eKτ x)) h12
      change eRp (h1 (eKτ.symm (eKτ x))) = eRp (h2 (eKτ.symm (eKτ x))) at h3
      rw [eKτ.symm_apply_apply] at h3
      exact h3
    exact (Nat.card_le_card_of_injective J hJ_inj).trans_eq hdual
  have hW_ge : p ≤ Nat.card WStar := by
    by_contra hlt
    have hlt' : Nat.card WStar + 1 ≤ p := by omega
    have hpd_pos' : 0 < p ^ d := pow_pos hp.out.pos d
    have h1 : Nat.card WStar * Nat.card Φ_B.range ≤ Nat.card WStar * p ^ d :=
      Nat.mul_le_mul_left _ hrange_le
    have h2 : (Nat.card WStar + 1) * p ^ d ≤ p * p ^ d := Nat.mul_le_mul_right _ hlt'
    rw [hcard_mul] at h1
    have h4 : (Nat.card WStar + 1) * p ^ d = Nat.card WStar * p ^ d + p ^ d := by ring
    have h5 : p * p ^ d = p ^ d * p := mul_comm _ _
    omega
  -- `T(SStar.ι)|_{WStar} : WStar →+ T(MStar)` is injective, hence bijective.
  let resI : WStar →+ TcrisHom MStar P := (TcrisHom.map P SStar.ι).comp WStar.subtype
  have hresI_inj : Function.Injective resI := by
    refine (injective_iff_map_eq_zero resI).mpr ?_
    rintro ⟨a, ha⟩ h0
    have h0' : TcrisHom.map P SStar.ι a = 0 := h0
    obtain ⟨tAS, htAS⟩ := (hSS_exact a).mp h0'
    have htAS0 : tAS = 0 :=
      hW_disj tAS ((congrArg (fun x : TcrisHom EStar P => x ∈ WStar) htAS).mpr ha)
    apply Subtype.ext
    change a = 0
    rw [← htAS, htAS0, map_zero]
  have hresI_bij : Function.Bijective resI :=
    hresI_inj.bijective_of_nat_card_le (by rw [hcard_MS]; exact hW_ge)
  let eW_MS : WStar ≃+ TcrisHom MStar P := AddEquiv.ofBijective resI hresI_bij
  let secM : TcrisHom MStar P →+ TcrisHom EStar P := WStar.subtype.comp eW_MS.symm.toAddMonoidHom
  have hsecM_ι : ∀ m, TcrisHom.map P SStar.ι (secM m) = m := fun m => eW_MS.apply_symm_apply m
  have hsecM_gal : ∀ g m, secM (TcrisHom.galAction MStar P g m) = TcrisHom.galAction EStar P g (secM m) := by
    intro g m
    have hmem : TcrisHom.galAction EStar P g (secM m) ∈ WStar := hWStar_gal g _ (eW_MS.symm m).2
    have h1 : resI ⟨TcrisHom.galAction EStar P g (secM m), hmem⟩ = TcrisHom.galAction MStar P g m := by
      change TcrisHom.map P SStar.ι (TcrisHom.galAction EStar P g (secM m)) = _
      rw [TcrisHom.map_galAction, hsecM_ι]
    have h2 : eW_MS.symm (TcrisHom.galAction MStar P g m) = ⟨TcrisHom.galAction EStar P g (secM m), hmem⟩ :=
      eW_MS.injective (by rw [eW_MS.apply_symm_apply]; exact h1.symm)
    exact congrArg Subtype.val h2
  -- Define `τStar : T(E*) →+ T(A*)` from `fStar ↦ fStar - secM (T(SStar.ι) fStar)`.
  have hproj_mem : ∀ fStar : TcrisHom EStar P,
      ∃ tAS : TcrisHom AStar P, TcrisHom.map P SStar.π tAS = fStar - secM (TcrisHom.map P SStar.ι fStar) := fun fStar =>
    (hSS_exact _).mp (by rw [map_sub, hsecM_ι, sub_self])
  let tauFun : TcrisHom EStar P → TcrisHom AStar P := fun fStar => (hproj_mem fStar).choose
  have htauFun : ∀ fStar, TcrisHom.map P SStar.π (tauFun fStar) =
      fStar - secM (TcrisHom.map P SStar.ι fStar) := fun fStar => (hproj_mem fStar).choose_spec
  let τStar : TcrisHom EStar P →+ TcrisHom AStar P :=
    { toFun := tauFun
      map_zero' := by
        apply hSS_inj
        rw [htauFun, map_zero, map_zero, map_zero, sub_self]
      map_add' := fun a b => by
        apply hSS_inj
        rw [map_add, htauFun, htauFun, htauFun, map_add, map_add]
        abel }
  have hτStar : ∀ fStar, TcrisHom.map P SStar.π (τStar fStar) =
      fStar - secM (TcrisHom.map P SStar.ι fStar) := htauFun
  refine ⟨τStar, fun g fStar => ?_, fun tAS => ?_⟩
  · change τStar (TcrisHom.galAction EStar P g fStar) = TcrisHom.galAction AStar P g (τStar fStar)
    apply hSS_inj
    rw [TcrisHom.map_galAction, hτStar, hτStar, TcrisHom.galAction_sub, TcrisHom.map_galAction,
      hsecM_gal]
  · change τStar (TcrisHom.map P SStar.π tAS) = tAS
    apply hSS_inj
    rw [hτStar, (hSS_exact _).mpr ⟨tAS, rfl⟩, map_zero, sub_zero]

/-- **`hExt1_RC` for all Weights (`5 ≤ p`, any Finite Field `k`, all `s < p - 1`,
all Primitive `d ≥ 1`, `r : Fin d → ℕ` with `r j < p - 1`):** -/
theorem TcrisHom.unram_ext1Injective_RC_finite.{u, w}
    (hp5 : 5 ≤ p)
    {k : Type u} [Field k] [CharP k p] [Fintype k]
    (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p))
    {Γ : Type w} [Group Γ] (ψ : Γ →* Gp p)
    (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    (hψ_K0 : ∀ g : Gp p, (∀ x : k, g • ι x = ι x) → g ∈ Set.range ψ)
    (s : ℕ) (hs : s < p - 1) (uM : (@WittMod p ⟨hp.out⟩ k _ 1)ˣ)
    {d : ℕ} (hd : 0 < d) (r : Fin d → ℕ) (hr : ∀ j, r j < p - 1)
    (hprim : IsPrimitivePeriod hd r) (uA : kˣ) :
    letI : Fact p.Prime := ⟨hp.out⟩
    TcrisHom.UnramExt1Injective.{u, u, w, 0} (AcrisModUnramTarget (p := p) ι 1 ψ hfix)
      (FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p s hs uM)
      (FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r hr uA) := by
  classical
  haveI : Fact p.Prime := ⟨hp.out⟩
  let eW := WittMod.equivModOne p hperf
  let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
  by_cases hd1 : d = 1
  · subst hd1
    let uAW : (WittMod p k 1)ˣ := Units.map eW.symm.toMonoidHom uA
    have huA_eq : Units.map eW.toMonoidHom uAW = uA := by ext; exact eW.apply_symm_apply uA.val
    let r0 : ℕ := r 0
    have hr0 : r0 < p - 1 := hr 0
    have hr_eq : (fun _ : Fin 1 => r0) = r := funext fun j => by
      have : j = 0 := Subsingleton.elim j 0; subst this; rfl
    let eIso := FLModule.rankOneUnit_iso_cyclicSimpleWittModOne (p := p) hperf r0 hr0 uAW
    have hRR := (TcrisHom.unram_base_RR_finite (p := p) hp5 ι ψ hfix hψ_K0 s r0 hs hr0 uM uAW).2
    have hIso_eq : ∀ (r' : Fin 1 → ℕ) (hr' : ∀ j, r' j < p - 1) (u' : kˣ),
        r' = r → u' = uA →
        FLModule.Iso
          (FLModule.cyclicSimpleWittModOne (p := p) k hperf 1 hd r hr uA)
          (FLModule.cyclicSimpleWittModOne (p := p) k hperf 1 (by omega) r' hr' u') := by
      rintro _ _ _ rfl rfl
      exact ⟨FLModule.Hom.id _, FLModule.Hom.id _, FLModule.Hom.ext (fun _ => rfl), FLModule.Hom.ext (fun _ => rfl)⟩
    let eEq := hIso_eq (fun _ => r0) (fun _ => hr0) (Units.map eW.toMonoidHom uAW) hr_eq huA_eq
    let eIsoSymm : FLModule.Iso
        (FLModule.cyclicSimpleWittModOne (p := p) k hperf 1 (by omega) (fun _ => r0) (fun _ => hr0)
          (Units.map eW.toMonoidHom uAW))
        (FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p r0 hr0 uAW) :=
      ⟨eIso.inv, eIso.hom, eIso.inv_hom, eIso.hom_inv⟩
    let hIsoA : FLModule.Iso
        (FLModule.cyclicSimpleWittModOne (p := p) k hperf 1 hd r hr uA)
        (FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p r0 hr0 uAW) :=
      eEq.trans eIsoSymm
    let idM : FLModule.Iso
        (FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p s hs uM)
        (FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p s hs uM) :=
      ⟨FLModule.Hom.id _, FLModule.Hom.id _, FLModule.Hom.ext (fun _ => rfl), FLModule.Hom.ext (fun _ => rfl)⟩
    exact TcrisHom.unram_ext1Injective_of_iso P idM hIsoA hRR
  -- General `d ≥ 2`: Cartier duality reduces `RC` to `TcrisHom.unram_ext1Injective_CR_finite`.
  intro E S ⟨τ, hτ_gal, hτ_sec⟩
  let M := FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p s hs uM
  let A := FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r hr uA
  have h1_fil : (1 : WittMod p k 1) ∈ M.fil s := by simp [M, FLModule.rankOneUnit]
  have hmem_e0 : (1 : WittMod p k 1) ∈ Submodule.map S.π.toLinearMap (E.fil s) := by
    rw [S.strict_π s]; exact h1_fil
  rcases hmem_e0 with ⟨e₀, he₀_fil, he₀_π⟩
  have hker_a0 : E.divFrob s ⟨e₀, he₀_fil⟩ - uM.val • e₀ ∈ LinearMap.ker S.π.toLinearMap := by
    rw [LinearMap.mem_ker, map_sub, map_smul, he₀_π]
    have hcomm := S.π.comm_divFrob s ⟨e₀, he₀_fil⟩
    change S.π.toLinearMap (E.divFrob s ⟨e₀, he₀_fil⟩) = M.divFrob s ⟨S.π.toLinearMap e₀, _⟩ at hcomm
    rw [hcomm]
    have hsub : (⟨S.π.toLinearMap e₀, S.π.map_fil s ⟨e₀, he₀_fil, rfl⟩⟩ : M.fil s) = ⟨1, h1_fil⟩ :=
      Subtype.ext he₀_π
    rw [hsub]
    simp [M, FLModule.rankOneUnit, map_one, sub_self]
  rw [← S.exact] at hker_a0
  rcases hker_a0 with ⟨a₀, ha₀⟩
  have hInertia : ∀ g ∈ inertiaGroup (Gp p) (intQpBar p), ∃ γ : Γ, ψ γ = g :=
    fun g hg => hψ_K0 g (inertia_fixes_oflat_of_finite_field ι hg)
  have hgalStar := dualRC_gal_split_of_gal_split hperf hp5 ι ψ hfix hInertia s hs uM hd r hr hprim uA
    S e₀ he₀_fil a₀ ha₀ τ hτ_gal hτ_sec
  let rStar : Fin d → ℕ := fun j => p - 2 - r j
  have hrStar : ∀ j, rStar j < p - 1 := fun j => by dsimp [rStar]; omega
  let sStar : ℕ := p - 2 - s
  have hsStar : sStar < p - 1 := by dsimp [sStar]; omega
  have hCR := TcrisHom.unram_ext1Injective_CR_finite (p := p) hp5 hperf ι ψ hfix hψ_K0
    hd rStar hrStar (isPrimitivePeriod_dual hd hr hprim) uA⁻¹ sStar hsStar uM⁻¹
  exact dualRC_split_of_dual_split hperf hp5 s hs uM hd r hr uA S e₀ he₀_fil he₀_π a₀ ha₀ (hCR _ _ hgalStar)

end UnconditionalRC

end New.Congruences.FontaineLaffaille
