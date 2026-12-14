/-
Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
-/
import New.Congruences.FontaineLaffaille.O1MixedWeightExt1

/-!
# Cartier duality for the rank-one quotient case

The explicit Cartier dual reverses a strict sequence with cyclic kernel and rank-one
quotient. A section of that dual sequence gives a section of the original by correcting
the lift of the rank-one basis.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

namespace New.Congruences.FontaineLaffaille

open New New.Period New.Variety Ideal Submodule Module Nat Polynomial

/-! ============================================================================================
## The dual filtered module and reflection of algebraic splitting
============================================================================================ -/

section UnconditionalRC

variable {p : ℕ} [hp : ThePrime p]

/-- Dualizing a primitive weight tuple `r ↦ (p - 2 - r)` preserves primitivity. -/
lemma isPrimitivePeriod_dual {d : ℕ} (hd : 0 < d) {r : Fin d → ℕ}
    (hr : ∀ j : Fin d, r j < p - 1) (hprim : IsPrimitivePeriod hd r) :
    IsPrimitivePeriod hd (fun j => p - 2 - r j) := by
  intro s hs
  apply hprim s
  intro j
  have h1 : p - 2 - r ⟨(j.val + s.val) % d, Nat.mod_lt _ hd⟩ = p - 2 - r j := hs j
  have h2 := hr j
  have h3 := hr ⟨(j.val + s.val) % d, Nat.mod_lt _ hd⟩
  omega

/-- Underlying function of the divided Frobenius `Φ^i` on the explicit dual extension
`(Fin d → k) × k` (see `dualRC_ext_k`). -/
private def dualRC_fun {k : Type*} [Field k]
    {d : ℕ} (hd : 0 < d) (rStar : Fin d → ℕ) (uAStar : kˣ)
    (sStar : ℕ) (uMStar : kˣ) (cStar : Fin d → k) (i : ℕ) (z : (Fin d → k) × k) :
    (Fin d → k) × k :=
  (fun k' => if rStar (finPrev hd k') = i then
      (if k'.val = 0 then uAStar.val else 1) * (z.1 (finPrev hd k')) ^ p else 0,
   (if sStar = i then uMStar.val * z.2 ^ p else 0) +
     ∑ j : Fin d, if rStar j = i then (z.1 j) ^ p * cStar j else 0)

private lemma dualRC_fun_add {k : Type*} [Field k] [CharP k p]
    {d : ℕ} (hd : 0 < d) (rStar : Fin d → ℕ) (uAStar : kˣ)
    (sStar : ℕ) (uMStar : kˣ) (cStar : Fin d → k) (i : ℕ) (a b : (Fin d → k) × k) :
    dualRC_fun (p := p) hd rStar uAStar sStar uMStar cStar i (a + b) =
      dualRC_fun (p := p) hd rStar uAStar sStar uMStar cStar i a +
        dualRC_fun (p := p) hd rStar uAStar sStar uMStar cStar i b := by
  haveI : Fact p.Prime := ⟨hp.out⟩
  apply Prod.ext
  · funext k'
    simp only [dualRC_fun, Prod.fst_add, Pi.add_apply]
    split_ifs <;> simp [add_pow_char, mul_add]
  · simp only [dualRC_fun, Prod.snd_add, Prod.fst_add, Pi.add_apply]
    have hsum : ∀ j : Fin d, (if rStar j = i then (a.1 j + b.1 j) ^ p * cStar j else 0) =
        (if rStar j = i then (a.1 j) ^ p * cStar j else 0) +
          (if rStar j = i then (b.1 j) ^ p * cStar j else 0) := fun j => by
      split_ifs <;> simp [add_pow_char, add_mul]
    rw [Finset.sum_congr rfl fun j _ => hsum j, Finset.sum_add_distrib]
    split_ifs
    · rw [add_pow_char]; ring
    · ring

private lemma dualRC_fun_smul {k : Type*} [Field k] [CharP k p]
    {d : ℕ} (hd : 0 < d) (rStar : Fin d → ℕ) (uAStar : kˣ)
    (sStar : ℕ) (uMStar : kˣ) (cStar : Fin d → k) (i : ℕ) (c : k) (a : (Fin d → k) × k) :
    dualRC_fun (p := p) hd rStar uAStar sStar uMStar cStar i (c • a) =
      c ^ p • dualRC_fun (p := p) hd rStar uAStar sStar uMStar cStar i a := by
  apply Prod.ext
  · funext k'
    simp only [dualRC_fun, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  · simp only [dualRC_fun, Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
    have hsum : ∀ j : Fin d, (if rStar j = i then (c * a.1 j) ^ p * cStar j else 0) =
        c ^ p * (if rStar j = i then (a.1 j) ^ p * cStar j else 0) := fun j => by
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun j _ => hsum j, ← Finset.mul_sum]
    split_ifs <;> ring

/-- Explicit dual FL module `E*` over `(k, frobenius k p)` on `(Fin d → k) × k` for an
extension `0 → A → E → M → 0` with `A = cyclicSimple d r uA`, `M = rankOneUnit s uM`,
and extension cocycle `cStar : Fin d → k`. -/
def dualRC_ext_k
    (k : Type*) [Field k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    (d : ℕ) (hd : 0 < d) (rStar : Fin d → ℕ) (hrStar : ∀ j, rStar j < p - 1) (uAStar : kˣ)
    (sStar : ℕ) (hsStar : sStar < p - 1) (uMStar : kˣ)
    (cStar : Fin d → k) :
    FLModule k (frobenius k p) p where
  Carrier := (Fin d → k) × k
  fil i :=
    { carrier := { z | (∀ j : Fin d, rStar j < i → z.1 j = 0) ∧ (sStar < i → z.2 = 0) }
      add_mem' := fun {a b} ha hb => ⟨fun j hj => by simp [ha.1 j hj, hb.1 j hj],
        fun hs => by simp [ha.2 hs, hb.2 hs]⟩
      zero_mem' := ⟨fun _ _ => rfl, fun _ => rfl⟩
      smul_mem' := fun c {a} ha => ⟨fun j hj => by simp [ha.1 j hj],
        fun hs => by simp [ha.2 hs]⟩ }
  fil_zero := by
    ext z
    simp only [Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Submodule.mem_top,
      iff_true]
    exact ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun h => absurd h (Nat.not_lt_zero _)⟩
  fil_top := by
    ext z
    simp only [Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Submodule.mem_bot]
    constructor
    · rintro ⟨hx, hy⟩
      exact Prod.ext (funext fun j => hx j (hrStar j)) (hy hsStar)
    · rintro rfl
      exact ⟨fun _ _ => rfl, fun _ => rfl⟩
  fil_antitone := fun i j hij z hz =>
    ⟨fun m hm => hz.1 m (lt_of_lt_of_le hm hij), fun hs => hz.2 (lt_of_lt_of_le hs hij)⟩
  divFrob i :=
    { toFun := fun z => dualRC_fun (p := p) hd rStar uAStar sStar uMStar cStar i z.1
      map_add' := fun a b => dualRC_fun_add (p := p) hd rStar uAStar sStar uMStar cStar i a.1 b.1
      map_smul' := fun c a => dualRC_fun_smul (p := p) hd rStar uAStar sStar uMStar cStar i c a.1 }
  divFrob_succ := fun i z => by
    haveI : Fact p.Prime := ⟨hp.out⟩
    have hp0 : ∀ v : (Fin d → k) × k, p • v = 0 := fun v => by
      rw [← Nat.cast_smul_eq_nsmul k, CharP.cast_eq_zero k p, zero_smul]
    rw [hp0]
    change dualRC_fun (p := p) hd rStar uAStar sStar uMStar cStar i z.1 = 0
    obtain ⟨hz1, hz2⟩ := z.2
    apply Prod.ext
    · funext k'
      simp only [dualRC_fun, Prod.fst_zero, Pi.zero_apply]
      by_cases h : rStar (finPrev hd k') = i
      · simp [h, hz1 (finPrev hd k') (by omega), zero_pow hp.out.ne_zero]
      · simp [h]
    · simp only [dualRC_fun, Prod.snd_zero]
      have h1 : (if sStar = i then uMStar.val * z.1.2 ^ p else 0) = 0 := by
        split_ifs with h
        · rw [hz2 (by omega), zero_pow hp.out.ne_zero, mul_zero]
        · rfl
      have h2 : (∑ j : Fin d, if rStar j = i then (z.1.1 j) ^ p * cStar j else 0) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        split_ifs with h
        · rw [hz1 j (by omega), zero_pow hp.out.ne_zero, zero_mul]
        · rfl
      rw [h1, h2, add_zero]
  span_range_divFrob := by
    haveI : Fact p.Prime := ⟨hp.out⟩
    set Sp := Submodule.span k (⋃ i : Fin (p - 1),
      Set.range (fun z : { z : (Fin d → k) × k //
          (∀ j, rStar j < i.1 → z.1 j = 0) ∧ (sStar < i.1 → z.2 = 0) } =>
        dualRC_fun (p := p) hd rStar uAStar sStar uMStar cStar i.1 z.1)) with hSp
    have hmemSp : ∀ (i : ℕ) (hi : i < p - 1) (z : (Fin d → k) × k),
        (∀ j, rStar j < i → z.1 j = 0) → (sStar < i → z.2 = 0) →
        dualRC_fun (p := p) hd rStar uAStar sStar uMStar cStar i z ∈ Sp := fun i hi z h1 h2 =>
      Submodule.subset_span (Set.mem_iUnion.mpr ⟨⟨i, hi⟩, ⟨⟨z, h1, h2⟩, rfl⟩⟩)
    have h01 : ((0 : Fin d → k), (1 : k)) ∈ Sp := by
      have himg : ((0 : Fin d → k), uMStar.val) ∈ Sp := by
        have h := hmemSp sStar hsStar ((0 : Fin d → k), (1 : k))
          (fun _ _ => rfl) (fun h => absurd h (lt_irrefl _))
        have heq : dualRC_fun (p := p) hd rStar uAStar sStar uMStar cStar sStar
            ((0 : Fin d → k), (1 : k)) = ((0 : Fin d → k), uMStar.val) := by
          apply Prod.ext
          · funext k'; simp [dualRC_fun, zero_pow hp.out.ne_zero]
          · simp [dualRC_fun, zero_pow hp.out.ne_zero]
        rwa [heq] at h
      have hsm := Submodule.smul_mem Sp uMStar.inv himg
      have heq : uMStar.inv • ((0 : Fin d → k), uMStar.val) = ((0 : Fin d → k), (1 : k)) := by
        apply Prod.ext
        · funext k'; simp
        · simp [uMStar.inv_val]
      rwa [heq] at hsm
    have hsingle : ∀ j' : Fin d, (Pi.single j' (1 : k), (0 : k)) ∈ Sp := fun j' => by
      let j := finPrev hd j'
      have himg : ((if j'.val = 0 then uAStar.val else 1) • Pi.single j' (1 : k), cStar j) ∈ Sp := by
        have h := hmemSp (rStar j) (hrStar j) (Pi.single j (1 : k), (0 : k))
          (fun m hm => Pi.single_eq_of_ne (fun h => by subst h; omega) 1) (fun _ => rfl)
        have heq : dualRC_fun (p := p) hd rStar uAStar sStar uMStar cStar (rStar j)
            (Pi.single j (1 : k), (0 : k)) =
            ((if j'.val = 0 then uAStar.val else 1) • Pi.single j' (1 : k), cStar j) := by
          apply Prod.ext
          · funext k'
            simp only [dualRC_fun, Pi.smul_apply, smul_eq_mul]
            by_cases hkj : k' = j'
            · subst hkj; simp [j]
            · have hne : finPrev hd k' ≠ j := fun h => hkj (by
                have := congrArg (finNext hd) h; rwa [finNext_finPrev, finNext_finPrev] at this)
              simp [hne, hkj, zero_pow hp.out.ne_zero]
          · simp only [dualRC_fun]
            rw [zero_pow hp.out.ne_zero, mul_zero, ite_self, zero_add, Finset.sum_eq_single j]
            · simp
            · intro b _ hbj; simp [hbj, zero_pow hp.out.ne_zero]
            · intro h; exact absurd (Finset.mem_univ j) h
        rwa [heq] at h
      have hsub : ((if j'.val = 0 then uAStar.val else 1) • Pi.single j' (1 : k), (0 : k)) ∈ Sp := by
        have h1 := Submodule.sub_mem Sp himg (Submodule.smul_mem Sp (cStar j) h01)
        have heq : ((if j'.val = 0 then uAStar.val else 1) • Pi.single j' (1 : k), cStar j) -
            cStar j • ((0 : Fin d → k), (1 : k)) =
            ((if j'.val = 0 then uAStar.val else 1) • Pi.single j' (1 : k), (0 : k)) := by
          apply Prod.ext
          · funext k'; by_cases hj : j'.val = 0 <;> simp [hj]
          · simp
        rwa [heq] at h1
      by_cases hj0 : j'.val = 0
      · simp only [hj0, ↓reduceIte] at hsub
        have h1 := Submodule.smul_mem Sp uAStar.inv hsub
        have heq : uAStar.inv • (uAStar.val • Pi.single j' (1 : k), (0 : k)) =
            (Pi.single j' (1 : k), (0 : k)) := by
          apply Prod.ext
          · funext k'; simp [smul_smul, uAStar.inv_val]
          · simp
        rwa [heq] at h1
      · simpa [hj0] using hsub
    rw [eq_top_iff]
    rintro ⟨x, y⟩ -
    have hxy : (x, y) = (∑ j : Fin d, x j • (Pi.single j (1 : k), (0 : k))) +
        y • ((0 : Fin d → k), (1 : k)) := by
      apply Prod.ext
      · funext m; simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
      · simp [Prod.snd_sum]
    rw [hxy]
    exact Submodule.add_mem Sp
      (Submodule.sum_mem Sp fun j _ => Submodule.smul_mem Sp (x j) (hsingle j))
      (Submodule.smul_mem Sp y h01)

/-- Strict short exact sequence `0 → M* → E* → A* → 0` over `WittMod p k 1` for `dualRC_ext_k`. -/
def dualRC_strictShortExact
    {k : Type*} [Field k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    {d : ℕ} (hd : 0 < d) (rStar : Fin d → ℕ) (hrStar : ∀ j, rStar j < p - 1) (uAStar : kˣ)
    (sStar : ℕ) (hsStar : sStar < p - 1) (uMStar : (@WittMod p ⟨hp.out⟩ k _ 1)ˣ)
    (cStar : Fin d → k) :
    letI : Fact p.Prime := ⟨hp.out⟩
    let eW := WittMod.equivModOne p hperf
    let EStar := (dualRC_ext_k (p := p) k hperf d hd rStar hrStar uAStar sStar hsStar
      (Units.map eW.toMonoidHom uMStar) cStar).restrictScalars
      eW.toRingHom (WittMod.equivModOne_frob p hperf) hperf
    FLModule.StrictShortExact
      (FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p sStar hsStar uMStar)
      EStar
      (FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd rStar hrStar uAStar) := by
  haveI : Fact p.Prime := ⟨hp.out⟩
  let eW := WittMod.equivModOne p hperf
  let uMStar_k : kˣ := Units.map eW.toMonoidHom uMStar
  let EStar := (dualRC_ext_k (p := p) k hperf d hd rStar hrStar uAStar sStar hsStar uMStar_k cStar).restrictScalars
    eW.toRingHom (WittMod.equivModOne_frob p hperf) hperf
  let MStar := FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p sStar hsStar uMStar
  let AStar := FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd rStar hrStar uAStar
  let ιStar : FLModule.Hom MStar EStar :=
    { toLinearMap :=
        { toFun := fun y => ((0 : Fin d → k), eW y)
          map_add' := fun a b => by
            exact Prod.ext (zero_add (0 : Fin d → k)).symm (map_add eW a b)
          map_smul' := fun c a => by
            apply Prod.ext
            · change (0 : Fin d → k) = eW c • (0 : Fin d → k); simp
            · change eW (c * a) = eW c * eW a; exact map_mul eW c a }
      map_fil := fun i => by
        rintro _ ⟨y, hy, rfl⟩
        refine ⟨fun _ _ => rfl, fun hlt => ?_⟩
        have hnot : ¬ (i ≤ sStar) := by omega
        have hy0 : y = 0 := by simpa [MStar, FLModule.rankOneUnit, hnot] using hy
        change eW y = 0
        rw [hy0, map_zero]
      comm_divFrob := fun i ⟨y, hy⟩ => by
        apply Prod.ext
        · funext k'
          change 0 = (dualRC_fun (p := p) hd rStar uAStar sStar uMStar_k cStar i (0, eW y)).1 k'
          simp [dualRC_fun, zero_pow hp.out.ne_zero]
        · change eW (MStar.divFrob i ⟨y, hy⟩) =
            (if sStar = i then uMStar_k.val * (eW y) ^ p else 0) +
              ∑ j : Fin d, if rStar j = i then (0 : k) ^ p * cStar j else 0
          simp only [zero_pow hp.out.ne_zero, zero_mul, ite_self, Finset.sum_const_zero, add_zero]
          by_cases hEq : sStar = i
          · subst hEq
            simp only [MStar, FLModule.rankOneUnit, le_refl, dite_true, ↓reduceIte, LinearMap.coe_mk,
              AddHom.coe_mk, Nat.sub_self, pow_zero, one_smul, map_mul]
            rw [WittMod.equivModOne_frob p hperf, frobenius_def]; rfl
          · by_cases hle : i ≤ sStar
            · simp only [MStar, FLModule.rankOneUnit, hle, dite_true, hEq, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk]
              have hp0 : (p : WittMod p k 1) = 0 := eW.injective (by rw [map_natCast, map_zero, CharP.cast_eq_zero])
              have hpow0 : (p : WittMod p k 1) ^ (sStar - i) = 0 := by
                rw [show sStar - i = (sStar - i - 1) + 1 by omega, pow_succ, hp0, mul_zero]
              have hsm : (p ^ (sStar - i) : ℕ) • (uMStar.val * WittMod.frob p k 1 y) =
                  ((p : WittMod p k 1) ^ (sStar - i)) • (uMStar.val * WittMod.frob p k 1 y) := by
                rw [← Nat.cast_smul_eq_nsmul (WittMod p k 1), Nat.cast_pow]
              rw [hsm, hpow0, zero_smul, map_zero]
            · simp only [MStar, FLModule.rankOneUnit, hle, dite_false, hEq, ↓reduceIte, LinearMap.zero_apply, map_zero] }
  let πStar : FLModule.Hom EStar AStar :=
    { toLinearMap :=
        { toFun := fun z => z.1
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      map_fil := fun i => by rintro _ ⟨z, hz, rfl⟩; exact hz.1
      comm_divFrob := fun i ⟨z, hz⟩ => by funext k'; rfl }
  exact
    { ι := ιStar
      π := πStar
      inj := fun a b h => eW.injective (congrArg Prod.snd h)
      surj := fun x => ⟨(x, 0), rfl⟩
      exact := by
        ext ⟨x, y⟩
        simp only [LinearMap.mem_range, LinearMap.mem_ker]
        constructor
        · rintro ⟨a, ha⟩; exact (congrArg Prod.fst ha).symm
        · intro hx; exact ⟨eW.symm y, Prod.ext hx.symm (eW.apply_symm_apply y)⟩
      strict_ι := fun i => by
        ext z
        constructor
        · rintro ⟨a, ha, rfl⟩
          exact ⟨ιStar.map_fil i ⟨_, ha, rfl⟩, a, rfl⟩
        · rintro ⟨hz, a, rfl⟩
          refine ⟨a, ?_, rfl⟩
          by_cases hle : i ≤ sStar
          · simp [MStar, FLModule.rankOneUnit, hle]
          · have h0 : eW a = 0 := hz.2 (by omega)
            have ha : a = 0 := eW.injective (h0.trans (map_zero eW).symm)
            rw [ha]; exact Submodule.zero_mem _
      strict_π := fun i => by
        ext x
        simp only [Submodule.mem_map]
        constructor
        · rintro ⟨z, hz, rfl⟩; exact hz.1
        · intro hx; exact ⟨(x, 0), ⟨hx, fun _ => rfl⟩, rfl⟩ }

/-- Converts an FL splitting `sec* : A* → E*` of `dualRC_strictShortExact` back into an FL
splitting `sec : M → E` of the original `RC` extension `0 → A → E → M → 0` via `b j := - b*_j`. -/
lemma dualRC_split_of_dual_split
    {k : Type*} [Field k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    (hp5 : 5 ≤ p)
    (s : ℕ) (hs : s < p - 1) (uM : (@WittMod p ⟨hp.out⟩ k _ 1)ˣ)
    {d : ℕ} (hd : 0 < d) (r : Fin d → ℕ) (hr : ∀ j, r j < p - 1) (uA : kˣ)
    {E : FLModule (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p}
    (S : FLModule.StrictShortExact
      (FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r hr uA) E
      (FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p s hs uM))
    (e₀ : E.Carrier) (he₀_fil : e₀ ∈ E.fil s) (he₀_π : S.π.toLinearMap e₀ = 1)
    (a₀ : Fin d → k) (ha₀ : S.ι.toLinearMap a₀ = E.divFrob s ⟨e₀, he₀_fil⟩ - uM.val • e₀) :
    letI : Fact p.Prime := ⟨hp.out⟩
    let eW := WittMod.equivModOne p hperf
    let rStar : Fin d → ℕ := fun j => p - 2 - r j
    let hrStar : ∀ j, rStar j < p - 1 := fun j => by dsimp [rStar]; omega
    let sStar : ℕ := p - 2 - s
    let hsStar : sStar < p - 1 := by dsimp [sStar]; omega
    let vA : Fin d → kˣ := fun j => if (finNext hd j).val = 0 then uA else 1
    let cStar : Fin d → k := fun j => -(vA j).inv * (Units.map eW.toMonoidHom uM).inv * a₀ (finNext hd j)
    let SStar := dualRC_strictShortExact (p := p) hperf hd rStar hrStar uA⁻¹ sStar hsStar uM⁻¹ cStar
    (∃ secStar : FLModule.Hom _ _, SStar.π.comp secStar = FLModule.Hom.id _) →
    ∃ sec : FLModule.Hom (FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p s hs uM) E,
      S.π.comp sec = FLModule.Hom.id _ := by
  haveI : Fact p.Prime := ⟨hp.out⟩
  let eW := WittMod.equivModOne p hperf
  let rStar : Fin d → ℕ := fun j => p - 2 - r j
  let hrStar : ∀ j, rStar j < p - 1 := fun j => by dsimp [rStar]; omega
  let sStar : ℕ := p - 2 - s
  let hsStar : sStar < p - 1 := by dsimp [sStar]; omega
  let uMk : kˣ := Units.map eW.toMonoidHom uM
  let vA : Fin d → kˣ := fun j => if (finNext hd j).val = 0 then uA else 1
  let cStar : Fin d → k := fun j => -(vA j).inv * uMk.inv * a₀ (finNext hd j)
  let A := FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r hr uA
  let M := FLModule.rankOneUnit (WittMod p k 1) (WittMod.frob p k 1) p s hs uM
  let SStar := dualRC_strictShortExact (p := p) hperf hd rStar hrStar uA⁻¹ sStar hsStar uM⁻¹ cStar
  letI : Module (WittMod p k 1) (Fin d → k) := A.module
  let EStar := (dualRC_ext_k (p := p) k hperf d hd rStar hrStar uA⁻¹ sStar hsStar
    (Units.map eW.toMonoidHom uM⁻¹) cStar).restrictScalars
    eW.toRingHom (WittMod.equivModOne_frob p hperf) hperf
  letI : Module (WittMod p k 1) ((Fin d → k) × k) := EStar.module
  change SStar.Splits → S.Splits
  rintro ⟨secStar, hsecStar⟩
  let bStar : Fin d → k := fun j => (secStar.toLinearMap (Pi.single j (1 : k))).2
  have hsec_fst : ∀ j : Fin d, (secStar.toLinearMap (Pi.single j (1 : k))).1 = Pi.single j (1 : k) := fun j => by
    have h := congrArg (fun h : FLModule.Hom _ _ => h.toLinearMap (Pi.single j (1 : k))) hsecStar
    exact h
  let b : A.Carrier := fun j => -bStar j
  have hb_fil : b ∈ A.fil s := by
    intro j hj
    have he_fil : (Pi.single j (1 : k) : Fin d → k) ∈
        (FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd rStar hrStar uA⁻¹).fil (rStar j) :=
      fun m hm => Pi.single_eq_of_ne (fun h => by subst h; omega) 1
    have hmem := secStar.map_fil (rStar j) ⟨Pi.single j (1 : k), he_fil, rfl⟩
    have hsr : sStar < rStar j := by dsimp [sStar, rStar]; have := hr j; omega
    have hb0 : bStar j = 0 := hmem.2 hsr
    dsimp only [b]; rw [hb0, neg_zero]
  have hp_odd : Odd p := hp.out.odd_of_ne_two (by omega)
  have hb_eq : uM.val • b - A.divFrob s ⟨b, hb_fil⟩ = a₀ := by
    funext k'
    let j := finPrev hd k'
    have hj_next : finNext hd j = k' := finNext_finPrev hd k'
    have he_fil : (Pi.single j (1 : k) : Fin d → k) ∈
        (FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd rStar hrStar uA⁻¹).fil (rStar j) :=
      fun m hm => Pi.single_eq_of_ne (fun h => by subst h; omega) 1
    have hcomm := congrArg Prod.snd (secStar.comm_divFrob (rStar j) ⟨Pi.single j (1 : k), he_fil⟩)
    -- LHS of `hcomm`: `(secStar (A*.divFrob (r* j) e_j)).2 = (vA j)⁻¹ * bStar k'`
    have hAstar_div :
        (FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd rStar hrStar uA⁻¹).divFrob (rStar j)
          ⟨Pi.single j (1 : k), he_fil⟩ =
        eW.symm (vA j).inv • (Pi.single k' (1 : k) : (FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd rStar hrStar uA⁻¹).Carrier) := by
      have h1 := FLModule.cyclicSimple_divFrob_single (p := p) k d hd rStar hrStar uA⁻¹ j
      rw [hj_next] at h1
      change (FLModule.cyclicSimple (p := p) k d hd rStar hrStar uA⁻¹).divFrob (rStar j)
        ⟨Pi.single j (1 : k), he_fil⟩ = eW (eW.symm (vA j).inv) • Pi.single k' (1 : k)
      rw [eW.apply_symm_apply]
      have hv : (vA j).inv = if k'.val = 0 then uA⁻¹.val else 1 := by
        dsimp only [vA]; rw [hj_next]; split_ifs <;> simp
      rw [hv]; exact h1
    have mapped := secStar.toLinearMap.map_smul (eW.symm (vA j).inv) (Pi.single k' (1 : k))
    have hleft := congrArg (fun z => (secStar.toLinearMap z).2) hAstar_div
    have hboth := (hleft.trans (congrArg Prod.snd mapped)).symm.trans hcomm
    have hlhs : ((eW.symm (vA j).inv • secStar.toLinearMap (Pi.single k' (1 : k))).2) =
        (vA j).inv * bStar k' := by
      change eW (eW.symm (vA j).inv) * bStar k' = (vA j).inv * bStar k'
      rw [eW.apply_symm_apply]
    have hpair := hlhs.symm.trans hboth
    -- RHS of `hcomm`: `(if sStar = rStar j then uMk⁻¹ * bStar j ^ p else 0) + cStar j`
    have hrhs :
        (if sStar = rStar j then uMk.inv * bStar j ^ p else 0) +
          ∑ m : Fin d, (if rStar m = rStar j then ((secStar.toLinearMap (Pi.single j (1 : k))).1 m) ^ p * cStar m else 0) =
        (if r j = s then uMk.inv * bStar j ^ p else 0) + cStar j := by
      have hsum : (∑ m : Fin d, if rStar m = rStar j then ((secStar.toLinearMap (Pi.single j (1 : k))).1 m) ^ p * cStar m else 0) =
          cStar j := by
        rw [Finset.sum_eq_single j]
        · rw [hsec_fst j]; simp [Pi.single_eq_same, one_pow]
        · intro m _ hmj; rw [hsec_fst j]; simp [hmj, zero_pow hp.out.ne_zero]
        · intro h; exact absurd (Finset.mem_univ j) h
      have hiff : sStar = rStar j ↔ r j = s := by dsimp [sStar, rStar]; have := hr j; omega
      rw [hsum, if_congr hiff rfl rfl]
    have hcoord := hpair.trans hrhs
    -- Compute `(uM • b - A.divFrob s b) k'`
    have hdivA : (A.divFrob s ⟨b, hb_fil⟩) k' =
        if r j = s then (vA j).val * (b j) ^ p else 0 := by
      change (if r j = s then (if k'.val = 0 then uA.val else 1) * (b j) ^ p else 0) = _
      have hv : (vA j).val = if k'.val = 0 then uA.val else 1 := by
        dsimp only [vA]; rw [hj_next]; split_ifs <;> rfl
      rw [hv]
    change uMk.val * b k' - (A.divFrob s ⟨b, hb_fil⟩) k' = a₀ k'
    rw [hdivA]
    have hneg_pow : (b j) ^ p = -(bStar j ^ p) := by
      dsimp only [b]; exact hp_odd.neg_pow (bStar j)
    rw [hneg_pow]
    have hmul := congrArg (fun x => -((vA j).val * uMk.val) * x) hcoord
    dsimp only [cStar] at hmul
    rw [hj_next] at hmul
    have hv1 : (vA j).val * (vA j).inv = 1 := (vA j).val_inv
    have hu1 : uMk.val * uMk.inv = 1 := uMk.val_inv
    have hL : -((vA j).val * uMk.val) * ((vA j).inv * bStar k') = uMk.val * (-bStar k') := by
      calc -((vA j).val * uMk.val) * ((vA j).inv * bStar k')
          = ((vA j).val * (vA j).inv) * (uMk.val * (-bStar k')) := by ring
        _ = uMk.val * (-bStar k') := by rw [hv1, one_mul]
    rw [hL] at hmul
    by_cases hEq : r j = s
    · simp only [hEq, ↓reduceIte] at hmul ⊢
      have hR : -((vA j).val * uMk.val) * (uMk.inv * bStar j ^ p + -(vA j).inv * uMk.inv * a₀ k') =
          -(vA j).val * bStar j ^ p + a₀ k' := by
        calc -((vA j).val * uMk.val) * (uMk.inv * bStar j ^ p + -(vA j).inv * uMk.inv * a₀ k')
            = -((vA j).val * (uMk.val * uMk.inv) * bStar j ^ p) +
                ((vA j).val * (vA j).inv) * (uMk.val * uMk.inv) * a₀ k' := by ring
          _ = -(vA j).val * bStar j ^ p + a₀ k' := by rw [hv1, hu1]; ring
      rw [hR] at hmul
      dsimp only [b]; linear_combination hmul
    · simp only [hEq, ↓reduceIte, zero_add, sub_zero] at hmul ⊢
      have hR : -((vA j).val * uMk.val) * (-(vA j).inv * uMk.inv * a₀ k') = a₀ k' := by
        calc -((vA j).val * uMk.val) * (-(vA j).inv * uMk.inv * a₀ k')
            = ((vA j).val * (vA j).inv) * (uMk.val * uMk.inv) * a₀ k' := by ring
          _ = a₀ k' := by rw [hv1, hu1]; ring
      rw [hR] at hmul
      exact hmul
  -- Build `sec : M → E` sending `1 ↦ e₁ := e₀ + S.ι b`.
  let e₁ : E.Carrier := e₀ + S.ι.toLinearMap b
  have he₁_fil : e₁ ∈ E.fil s := Submodule.add_mem _ he₀_fil (S.ι.map_fil s ⟨b, hb_fil, rfl⟩)
  have he₁_π : S.π.toLinearMap e₁ = 1 := by
    have hker : S.ι.toLinearMap b ∈ LinearMap.ker S.π.toLinearMap := S.exact ▸ ⟨b, rfl⟩
    dsimp only [e₁]; rw [map_add, LinearMap.mem_ker.mp hker, add_zero, he₀_π]
  have he₁_fix : E.divFrob s ⟨e₁, he₁_fil⟩ = uM.val • e₁ := by
    have hsub : (⟨e₁, he₁_fil⟩ : E.fil s) =
        ⟨e₀, he₀_fil⟩ + ⟨S.ι.toLinearMap b, S.ι.map_fil s ⟨b, hb_fil, rfl⟩⟩ := Subtype.ext rfl
    rw [hsub, map_add, ← S.ι.comm_divFrob s ⟨b, hb_fil⟩]
    have h1 : S.ι.toLinearMap (uM.val • b - A.divFrob s ⟨b, hb_fil⟩) = S.ι.toLinearMap a₀ :=
      congrArg S.ι.toLinearMap hb_eq
    rw [map_sub, map_smul, ha₀] at h1
    dsimp only [e₁]; rw [smul_add]
    have h2 : E.divFrob s ⟨e₀, he₀_fil⟩ - uM.val • e₀ =
        uM.val • S.ι.toLinearMap b - S.ι.toLinearMap (A.divFrob s ⟨b, hb_fil⟩) := h1.symm
    have h3 : E.divFrob s ⟨e₀, he₀_fil⟩ + S.ι.toLinearMap (A.divFrob s ⟨b, hb_fil⟩) =
        uM.val • e₀ + uM.val • S.ι.toLinearMap b := by
      have := congrArg (· + uM.val • e₀ + S.ι.toLinearMap (A.divFrob s ⟨b, hb_fil⟩)) h2
      simpa [sub_add_cancel, add_assoc, add_comm, add_left_comm] using this
    exact h3
  refine ⟨{
    toLinearMap :=
      { toFun := fun c => c • e₁
        map_add' := fun c₁ c₂ => add_smul c₁ c₂ e₁
        map_smul' := fun c₁ c₂ => mul_smul c₁ c₂ e₁ }
    map_fil := fun i => by
      rintro _ ⟨c, hc, rfl⟩
      by_cases hle : i ≤ s
      · exact Submodule.smul_mem _ c (E.fil_antitone hle he₁_fil)
      · have hc0 : c = 0 := by simpa [M, FLModule.rankOneUnit, hle] using hc
        change c • e₁ ∈ E.fil i
        rw [hc0, zero_smul]; exact Submodule.zero_mem _
    comm_divFrob := fun i ⟨c, hc⟩ => by
      by_cases hEq : i = s
      · subst hEq
        simp only [M, FLModule.rankOneUnit, le_refl, dite_true, LinearMap.coe_mk, AddHom.coe_mk,
          Nat.sub_self, pow_zero, one_smul]
        have hsm := map_smulₛₗ (E.divFrob i) c ⟨e₁, he₁_fil⟩
        change E.divFrob i ⟨c • e₁, _⟩ = WittMod.frob p k 1 c • E.divFrob i ⟨e₁, he₁_fil⟩ at hsm
        rw [hsm, he₁_fix, smul_smul, mul_comm (WittMod.frob p k 1 c) uM.val]
      · by_cases hle : i ≤ s
        · have hsucc : c • e₁ ∈ E.fil (i + 1) := Submodule.smul_mem _ c (E.fil_antitone (by omega) he₁_fil)
          have hE0 : E.divFrob i ⟨c • e₁, Submodule.smul_mem _ c (E.fil_antitone hle he₁_fil)⟩ = 0 := by
            rw [E.divFrob_succ i ⟨c • e₁, hsucc⟩]
            have hp0 : (p : WittMod p k 1) = 0 := eW.injective (by rw [map_natCast, map_zero, CharP.cast_eq_zero])
            rw [← Nat.cast_smul_eq_nsmul (WittMod p k 1), hp0, zero_smul]
          have hM0 : M.divFrob i ⟨c, hc⟩ = 0 := by
            simp only [M, FLModule.rankOneUnit, hle, dite_true, LinearMap.coe_mk, AddHom.coe_mk]
            have hp0 : (p : WittMod p k 1) = 0 := eW.injective (by rw [map_natCast, map_zero, CharP.cast_eq_zero])
            have hpow0 : (p : WittMod p k 1) ^ (s - i) = 0 := by
              rw [show s - i = (s - i - 1) + 1 by omega, pow_succ, hp0, mul_zero]
            have hsm : (p ^ (s - i) : ℕ) • (uM.val * WittMod.frob p k 1 c) =
                ((p : WittMod p k 1) ^ (s - i)) • (uM.val * WittMod.frob p k 1 c) := by
              rw [← Nat.cast_smul_eq_nsmul (WittMod p k 1), Nat.cast_pow]
            rw [hsm, hpow0, zero_smul]
          change M.divFrob i ⟨c, hc⟩ • e₁ = E.divFrob i ⟨c • e₁, _⟩
          rw [hE0, hM0, zero_smul]
        · have hc0 : c = 0 := by simpa [M, FLModule.rankOneUnit, hle] using hc
          have hmem : c • e₁ ∈ E.fil i := by rw [hc0, zero_smul]; exact Submodule.zero_mem _
          have hsub : (⟨c • e₁, hmem⟩ : E.fil i) = 0 := Subtype.ext (show c • e₁ = 0 by rw [hc0, zero_smul])
          have hsubM : (⟨c, hc⟩ : M.fil i) = 0 := Subtype.ext hc0
          change M.divFrob i ⟨c, hc⟩ • e₁ = E.divFrob i ⟨c • e₁, _⟩
          rw [hsub, hsubM, map_zero, map_zero, zero_smul] },
    FLModule.Hom.ext fun c => by change S.π.toLinearMap (c • e₁) = c; rw [map_smul, he₁_π, smul_eq_mul, mul_one]⟩

end UnconditionalRC

end New.Congruences.FontaineLaffaille
