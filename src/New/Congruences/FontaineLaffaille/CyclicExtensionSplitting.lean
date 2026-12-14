/-
Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
-/
import New.Congruences.FontaineLaffaille.O1MixedWeightExt1

/-!
# Splitting a cyclic Fontaine–Laffaille quotient at level one

Use lifts of the cyclic basis in their respective filtration steps. The discrepancy between
successive divided Frobenius images is a vector in the kernel of the extension.
-/

noncomputable section

namespace New.Congruences.FontaineLaffaille

open New New.Period
variable {p : ℕ} [hp : ThePrime p]

/-- Auxiliary: split a strict short exact sequence `0 → A → E → cyclicSimple d r uM → 0` given fixed lifts. -/
theorem FLModule.StrictShortExact.splits_of_cyclic_lifts
    {k : Type*} [Field k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    {d : ℕ} (hd : 0 < d) (r : Fin d → ℕ) (hr : ∀ j : Fin d, r j < p - 1) (uM : kˣ)
    {A E : FLModule (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p}
    (S : FLModule.StrictShortExact A E (FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r hr uM))
    (eL : Fin d → E.Carrier)
    (heL_fil : ∀ j : Fin d, eL j ∈ E.fil (r j))
    (heL_π : ∀ j : Fin d, S.π.toLinearMap (eL j) = Pi.single j (1 : k))
    (heL_fix : ∀ j : Fin d, E.divFrob (r j) ⟨eL j, heL_fil j⟩ =
      ((WittMod.equivModOne p hperf).symm (if (finNext hd j).val = 0 then uM.val else 1)) • eL (finNext hd j)) :
    ∃ s : FLModule.Hom (FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r hr uM) E,
      S.π.comp s = FLModule.Hom.id _ := by
  have : Fact p.Prime := ⟨hp.out⟩
  let eW := WittMod.equivModOne p hperf
  let M := FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r hr uM
  have hp_smul_E : ∀ x : E.Carrier, p • x = 0 := fun x => by
    have hp0 : (p : WittMod p k 1) = 0 := by
      apply eW.injective; rw [map_natCast, map_zero, CharP.cast_eq_zero]
    have h1 : p • x = (p : WittMod p k 1) • x := (Nat.cast_smul_eq_nsmul (WittMod p k 1) p x).symm
    rw [h1, hp0, zero_smul]
  let secLM : M.Carrier →ₗ[WittMod p k 1] E.Carrier :=
    { toFun := fun v => ∑ j : Fin d, eW.symm (v j) • eL j
      map_add' := fun v w => by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by
          change eW.symm (v j + w j) • eL j = _
          rw [map_add, add_smul]
      map_smul' := fun c v => by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ => by
          change eW.symm (eW c * v j) • eL j = c • (eW.symm (v j) • eL j)
          rw [map_mul, eW.symm_apply_apply, smul_smul] }
  have hsec_fil : ∀ i : ℕ, ∀ v : M.Carrier, v ∈ M.fil i → secLM v ∈ E.fil i := fun i v hv => by
    change ∑ j : Fin d, eW.symm (v j) • eL j ∈ E.fil i
    refine Submodule.sum_mem _ fun j _ => ?_
    by_cases hle : i ≤ r j
    · exact Submodule.smul_mem _ _ (E.fil_antitone hle (heL_fil j))
    · have hv0 : v j = 0 := hv j (by omega)
      rw [hv0, map_zero, zero_smul]; exact Submodule.zero_mem _
  refine ⟨{
    toLinearMap := secLM
    map_fil := fun i => by rintro _ ⟨v, hv, rfl⟩; exact hsec_fil i v hv
    comm_divFrob := fun i v => by
      have hterm_mem : ∀ j : Fin d, eW.symm (v.1 j) • eL j ∈ E.fil i := fun j => by
        by_cases hle : i ≤ r j
        · exact Submodule.smul_mem _ _ (E.fil_antitone hle (heL_fil j))
        · have hv0 : v.1 j = 0 := v.2 j (by omega)
          rw [hv0, map_zero, zero_smul]; exact Submodule.zero_mem _
      have hsum_eq : (⟨secLM v.1, hsec_fil i v.1 v.2⟩ : E.fil i) =
          ∑ j : Fin d, (⟨eW.symm (v.1 j) • eL j, hterm_mem j⟩ : E.fil i) := by
        apply Subtype.ext; simp [secLM]
      rw [show (⟨secLM v.1, _⟩ : E.fil i) = ⟨secLM v.1, hsec_fil i v.1 v.2⟩ from Subtype.ext rfl,
        hsum_eq, map_sum]
      have hM_sum : secLM (M.divFrob i v) =
          ∑ j : Fin d, eW.symm (if r j = i then (if (finNext hd j).val = 0 then uM.val else 1) * (v.1 j) ^ p else 0) •
            eL (finNext hd j) := by
        let eNextEquiv : Fin d ≃ Fin d :=
          { toFun := finNext hd, invFun := finPrev hd, left_inv := finPrev_finNext hd, right_inv := finNext_finPrev hd }
        have hreind := (Equiv.sum_comp eNextEquiv
          (fun m : Fin d => eW.symm (M.divFrob i v m) • eL m)).symm
        change ∑ m : Fin d, eW.symm (M.divFrob i v m) • eL m = _
        rw [hreind]
        refine Finset.sum_congr rfl fun j _ => ?_
        change eW.symm (M.divFrob i v (finNext hd j)) • eL (finNext hd j) = _
        congr 2
        change (if r (finPrev hd (finNext hd j)) = i then _ else 0) = _
        rw [finPrev_finNext]
      rw [hM_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : r j = i
      · simp only [h, ↓reduceIte]
        have hsub : (⟨eW.symm (v.1 j) • eL j, hterm_mem j⟩ : E.fil i) =
            eW.symm (v.1 j) • (⟨eL j, by rw [← h]; exact heL_fil j⟩ : E.fil i) := Subtype.ext rfl
        rw [hsub, map_smulₛₗ]
        have hfrob_symm : WittMod.frob p k 1 (eW.symm (v.1 j)) = eW.symm ((v.1 j) ^ p) := by
          apply eW.injective
          rw [WittMod.equivModOne_frob p hperf, frobenius_def, eW.apply_symm_apply, eW.apply_symm_apply]
        rw [hfrob_symm]; subst h; rw [heL_fix j, smul_smul, ← map_mul, mul_comm]
      · simp only [h, ↓reduceIte, map_zero, zero_smul]
        by_cases hlt : i < r j
        · have hmem1 : eW.symm (v.1 j) • eL j ∈ E.fil (i + 1) :=
            Submodule.smul_mem _ _ (E.fil_antitone (by omega) (heL_fil j))
          have hsucc := E.divFrob_succ i ⟨eW.symm (v.1 j) • eL j, hmem1⟩
          have hsub : (⟨eW.symm (v.1 j) • eL j, E.fil_antitone (Nat.le_succ i) hmem1⟩ : E.fil i) =
              ⟨eW.symm (v.1 j) • eL j, hterm_mem j⟩ := Subtype.ext rfl
          rw [hsub, hp_smul_E] at hsucc; exact hsucc.symm
        · have hv0 : v.1 j = 0 := v.2 j (by omega)
          have hsub0 : (⟨eW.symm (v.1 j) • eL j, hterm_mem j⟩ : E.fil i) = 0 :=
            Subtype.ext (by change eW.symm (v.1 j) • eL j = 0; rw [hv0, map_zero, zero_smul])
          rw [hsub0, map_zero]
  }, FLModule.Hom.ext fun v => by
    change S.π.toLinearMap (∑ j : Fin d, eW.symm (v j) • eL j) = v
    rw [map_sum]; funext m
    have hsum : ∀ s : Finset (Fin d),
        ((∑ j ∈ s, S.π.toLinearMap (eW.symm (v j) • eL j) : M.Carrier) : Fin d → k) m =
        ∑ j ∈ s, v j * (if m = j then 1 else 0) := by
      intro s; induction s using Finset.cons_induction with
      | empty => rfl
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        change ((S.π.toLinearMap (eW.symm (v a) • eL a) : M.Carrier) : Fin d → k) m +
          ((∑ j ∈ s, S.π.toLinearMap (eW.symm (v j) • eL j) : M.Carrier) : Fin d → k) m = _
        rw [ih, map_smul, heL_π a]; congr 1
        change eW (eW.symm (v a)) * (Pi.single a (1 : k) : Fin d → k) m = _
        rw [eW.apply_symm_apply, Pi.single_apply]
    rw [hsum]; simp only [mul_ite, mul_one, mul_zero]
    exact (Finset.sum_ite_eq Finset.univ m v).trans (by simp)⟩

/-- Given filtered lifts of the cyclic basis and their Frobenius defects in the kernel,
splitting is equivalent to solving the resulting inhomogeneous additive equations there.
This applies to overlapping weights and to nonsimple kernels. -/
theorem FLModule.StrictShortExact.splits_iff_cyclic_defect
    {k : Type*} [Field k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    {d : ℕ} (hd : 0 < d) (r : Fin d → ℕ) (hr : ∀ j, r j < p - 1) (u : kˣ)
    {A E : FLModule (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p}
    (S : StrictShortExact A E (cyclicSimpleWittModOne (p := p) k hperf d hd r hr u))
    (x : (j : Fin d) → E.fil (r j))
    (hx : ∀ j, S.π.toLinearMap (x j).val = Pi.single j (1 : k))
    (c : Fin d → A.Carrier)
    (hc : ∀ j, S.ι.toLinearMap (c j) = E.divFrob (r j) (x j) -
      (WittMod.equivModOne p hperf).symm (if (finNext hd j).val = 0 then u.val else 1) •
        (x (finNext hd j)).val) :
    S.Splits ↔ ∃ b : (j : Fin d) → A.fil (r j), ∀ j,
      (WittMod.equivModOne p hperf).symm (if (finNext hd j).val = 0 then u.val else 1) •
        (b (finNext hd j)).val - A.divFrob (r j) (b j) = c j := by
  classical
  have : Fact p.Prime := ⟨hp.out⟩
  let M := cyclicSimpleWittModOne (p := p) k hperf d hd r hr u
  let eW := WittMod.equivModOne p hperf
  let q (j : Fin d) := eW.symm (if (finNext hd j).val = 0 then u.val else 1)
  let e (j : Fin d) : M.Carrier := Pi.single j (1 : k)
  have he (j : Fin d) : e j ∈ M.fil (r j) :=
    fun l hl => Pi.single_eq_of_ne (fun h => by subst h; omega) 1
  have hφ (j : Fin d) : M.divFrob (r j) ⟨e j, he j⟩ = q j • e (finNext hd j) := by
    change (cyclicSimple (p := p) k d hd r hr u).divFrob (r j) _ =
      eW (eW.symm _) • _
    rw [eW.apply_symm_apply]
    exact cyclicSimple_divFrob_single (p := p) k d hd r hr u j
  let incl (j : Fin d) (a : A.fil (r j)) : E.fil (r j) :=
    ⟨S.ι.toLinearMap a.val, S.ι.map_fil (r j) ⟨_, a.property, rfl⟩⟩
  have incl_frob (j : Fin d) (a : A.fil (r j)) :
      E.divFrob (r j) (incl j a) = S.ι.toLinearMap (A.divFrob (r j) a) :=
    (S.ι.comm_divFrob (r j) a).symm
  constructor
  · rintro ⟨s, hs⟩
    let y (j : Fin d) : E.fil (r j) := ⟨s.toLinearMap (e j), s.map_fil _ ⟨_, he j, rfl⟩⟩
    have hsy (j : Fin d) : S.π.toLinearMap (y j).val = e j :=
      congrArg (fun f : Hom M M => f.toLinearMap (e j)) hs
    have hyφ (j : Fin d) : E.divFrob (r j) (y j) = q j • (y (finNext hd j)).val := by
      change E.divFrob (r j) ⟨s.toLinearMap (e j), _⟩ = _
      rw [← s.comm_divFrob (r j) ⟨e j, he j⟩, hφ, map_smul]
    have lift (j : Fin d) : ∃ a : A.fil (r j), incl j a = y j - x j := by
      have hker : (y j).val - (x j).val ∈ LinearMap.ker S.π.toLinearMap := by
        rw [LinearMap.mem_ker, map_sub, hsy, hx]; exact sub_self _
      rw [← S.exact] at hker
      have hm : (y j).val - (x j).val ∈ Submodule.map S.ι.toLinearMap (A.fil (r j)) := by
        rw [S.strict_ι]; exact ⟨(y j - x j).property, hker⟩
      obtain ⟨a, ha, heq⟩ := hm
      exact ⟨⟨a, ha⟩, Subtype.ext heq⟩
    choose b hb using lift
    refine ⟨b, fun j => S.inj ?_⟩
    have hv (l : Fin d) := congrArg Subtype.val (hb l)
    change S.ι.toLinearMap (q j • (b (finNext hd j)).val - A.divFrob (r j) (b j)) = _
    rw [map_sub, map_smul, ← incl_frob, hb, map_sub, hyφ, hc]
    change q j • (incl _ _).val - _ = _
    rw [hv, Submodule.coe_sub, smul_sub]; dsimp [q, eW]; abel
  · rintro ⟨b, hb⟩
    let y (j : Fin d) := x j + incl j (b j)
    have hyπ (j : Fin d) : S.π.toLinearMap (y j).val = Pi.single j (1 : k) := by
      have hker : S.ι.toLinearMap (b j).val ∈ LinearMap.ker S.π.toLinearMap := by
        rw [← S.exact]; exact ⟨_, rfl⟩
      change S.π.toLinearMap ((x j).val + S.ι.toLinearMap (b j).val) = _
      rw [map_add, LinearMap.mem_ker.mp hker, add_zero, hx]
    apply S.splits_of_cyclic_lifts hperf hd r hr u (fun j => (y j).val) (fun j => (y j).property) hyπ
    intro j
    have h := congrArg S.ι.toLinearMap (hb j)
    rw [map_sub, map_smul, hc] at h
    change E.divFrob (r j) (x j + incl j (b j)) =
      q j • ((x (finNext hd j)).val + S.ι.toLinearMap (b (finNext hd j)).val)
    rw [map_add, incl_frob, smul_add]
    dsimp only [q, eW]
    rw [← (eq_sub_iff_add_eq.mp h)]
    abel

/-- At level one an extension with cyclic quotient splits when the entire kernel lies
one filtration step above each quotient basis weight. The two units and the period
lengths of the cyclic factors need no relation. -/
theorem FLModule.StrictShortExact.splits_of_cyclic_weights_below_kernel
    {k : Type*} [Field k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    {d : ℕ} (hd : 0 < d) (r : Fin d → ℕ) (hr : ∀ j, r j < p - 1) (u : kˣ)
    {A E : FLModule (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p}
    (S : StrictShortExact A E (cyclicSimpleWittModOne (p := p) k hperf d hd r hr u))
    (hhigh : ∀ j, A.fil (r j + 1) = ⊤) : S.Splits := by
  classical
  have : Fact p.Prime := ⟨hp.out⟩
  let eW := WittMod.equivModOne p hperf
  let M := cyclicSimpleWittModOne (p := p) k hperf d hd r hr u
  let w (j : Fin d) : (WittMod p k 1)ˣ :=
    Units.map eW.symm.toMonoidHom (if (finNext hd j).val = 0 then u else 1)
  let basisVec (j : Fin d) : M.Carrier := Pi.single j (1 : k)
  have basis_mem (j : Fin d) : basisVec j ∈ M.fil (r j) :=
    fun l hl => Pi.single_eq_of_ne (fun h => by subst h; omega) 1
  have basis_frob (j : Fin d) : M.divFrob (r j) ⟨_, basis_mem j⟩ =
      (w j : WittMod p k 1) • basisVec (finNext hd j) := by
    change (cyclicSimple (p := p) k d hd r hr u).divFrob (r j) _ =
      eW (eW.symm _) • _
    rw [eW.apply_symm_apply]
    by_cases h : (finNext hd j).val = 0 <;>
      simpa [basisVec, h] using cyclicSimple_divFrob_single (p := p) k d hd r hr u j
  have ex (j : Fin d) : ∃ x ∈ E.fil (r j), S.π.toLinearMap x = basisVec j := by
    have hm := basis_mem j
    rw [← S.strict_π (r j)] at hm
    exact hm
  choose x hx hπ using ex
  -- Replacing each lift by the Frobenius image of its predecessor preserves its projection.
  let y (j : Fin d) := ((w (finPrev hd j))⁻¹ : (WittMod p k 1)ˣ).val •
    E.divFrob (r (finPrev hd j)) ⟨x _, hx _⟩
  have hyπ (j : Fin d) : S.π.toLinearMap (y j) = basisVec j := by
    let l := finPrev hd j
    have hsub : (⟨S.π.toLinearMap (x l), S.π.map_fil _ ⟨_, hx l, rfl⟩⟩ : M.fil (r l)) =
        ⟨_, basis_mem l⟩ := Subtype.ext (hπ l)
    change S.π.toLinearMap (((w l)⁻¹).val • E.divFrob _ ⟨x l, hx l⟩) = _
    rw [map_smul, S.π.comm_divFrob, hsub, basis_frob, smul_smul, Units.inv_mul, one_smul,
      finNext_finPrev]
  have hdiff (j : Fin d) : y j - x j ∈ E.fil (r j + 1) := by
    have hker : y j - x j ∈ LinearMap.ker S.π.toLinearMap := by
      rw [LinearMap.mem_ker, map_sub]
      exact sub_eq_zero.mpr ((hyπ j).trans (hπ j).symm)
    rw [← S.exact] at hker
    obtain ⟨a, ha⟩ := hker
    apply S.ι.map_fil (r j + 1)
    exact ⟨a, by rw [hhigh]; trivial, ha⟩
  have hy (j : Fin d) : y j ∈ E.fil (r j) := by
    simpa using (E.fil _).add_mem (E.fil_antitone (Nat.le_succ _) (hdiff j)) (hx j)
  apply S.splits_of_cyclic_lifts hperf hd r hr u y hy hyπ
  intro j
  have hp0 : (p : WittMod p k 1) = 0 := by
    apply eW.injective
    rw [map_natCast, map_zero, CharP.cast_eq_zero]
  have hzero := E.divFrob_succ (r j) ⟨_, hdiff j⟩
  rw [← Nat.cast_smul_eq_nsmul (WittMod p k 1), hp0, zero_smul] at hzero
  have heq : E.divFrob (r j) ⟨y j, hy j⟩ = E.divFrob (r j) ⟨x j, hx j⟩ := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact hzero
  rw [heq]
  change _ = eW.symm _ • (((w (finPrev hd (finNext hd j)))⁻¹).val • _)
  rw [finPrev_finNext]
  have hw : eW.symm (if (finNext hd j).val = 0 then u.val else 1) = (w j).val := by
    simp [w, apply_ite Units.val]
  rw [hw, smul_smul, Units.mul_inv, one_smul]

/-- Two cyclic objects of arbitrary positive degrees and unit parameters, with every
quotient weight strictly below every kernel weight, have only split extensions. -/
theorem FLModule.StrictShortExact.splits_cyclic_of_weights_lt
    {k : Type*} [Field k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    {d e : ℕ} (hd : 0 < d) (he : 0 < e)
    (r : Fin d → ℕ) (s : Fin e → ℕ) (hr : ∀ j, r j < p - 1) (hs : ∀ l, s l < p - 1)
    (u v : kˣ) (hlt : ∀ j l, r j < s l)
    {E : FLModule (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p}
    (S : StrictShortExact (cyclicSimpleWittModOne (p := p) k hperf e he s hs v) E
      (cyclicSimpleWittModOne (p := p) k hperf d hd r hr u)) : S.Splits := by
  apply S.splits_of_cyclic_weights_below_kernel hperf hd r hr u
  intro j
  apply top_unique
  intro a _ l hl
  exact False.elim (Nat.not_lt_of_ge (hlt j l) hl)

end New.Congruences.FontaineLaffaille
