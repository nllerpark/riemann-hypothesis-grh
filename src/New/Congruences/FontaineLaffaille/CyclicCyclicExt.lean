/-
Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
-/
import New.Congruences.FontaineLaffaille.O1GeneralExt1

/-!
# Extensions of a cyclic Fontaine–Laffaille object by a cyclic object at level one

The quotient is a cyclic object with weights `r` and the kernel is an arbitrary object, later a
cyclic one with weights `s`.

* `FLModule.StrictShortExact.splits_of_cyclic_weights_le_kernel`: if the whole kernel lies in
  every filtration step `r j` and one step above some `r j₀`, the extension splits. No Galois
  input is used.
* `FLModule.StrictShortExact.splits_cyclic_of_weights_le` and
  `TcrisHom.unram_ext1Injective_CC_of_weights_le`: for two cyclic objects with every quotient
  weight at most every kernel weight and a primitive quotient of period at least two, every
  extension splits.

Together with the strictly ordered region, the pairs of primitive cyclic factors not covered by
these results are exactly those in which some kernel weight is strictly below some quotient weight.
Over a finite field, `Ext¹`-injectivity for all pairs of cyclic objects is
`TcrisHom.unram_ext1Injective_CC_finite` in `CyclicCyclicFinite`.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

namespace New.Congruences.FontaineLaffaille

open New New.Period New.Variety Ideal Submodule Module Nat Polynomial

universe u w wP

variable {p : ℕ} [hp : ThePrime p]

/-- Number of cyclic successor steps from the successor of `j₀` to `j`. -/
private def cycDist {d : ℕ} (j₀ j : Fin d) : ℕ :=
  if j₀.val < j.val then j.val - j₀.val - 1 else j.val + d - 1 - j₀.val

private lemma cycDist_lt {d : ℕ} (j₀ j : Fin d) : cycDist j₀ j < d := by
  have h1 := j.isLt
  have h2 := j₀.isLt
  unfold cycDist
  split_ifs <;> omega

private lemma finPrev_val_eq {d : ℕ} (hd : 0 < d) (j : Fin d) :
    (finPrev hd j).val = if j.val = 0 then d - 1 else j.val - 1 := by
  have hj := j.isLt
  change (j.val + d - 1) % d = _
  split_ifs with h
  · rw [h, zero_add]
    exact Nat.mod_eq_of_lt (by omega)
  · have h1 : j.val + d - 1 = d + (j.val - 1) := by omega
    rw [h1, Nat.add_mod_left]
    exact Nat.mod_eq_of_lt (by omega)

private lemma finPrev_eq_of_cycDist_eq_zero {d : ℕ} (hd : 0 < d) (j₀ j : Fin d)
    (h : cycDist j₀ j = 0) : finPrev hd j = j₀ := by
  have h1 := j.isLt
  have h2 := j₀.isLt
  apply Fin.ext
  rw [finPrev_val_eq]
  unfold cycDist at h
  split_ifs at h ⊢ <;> omega

private lemma cycDist_finPrev {d : ℕ} (hd : 0 < d) (j₀ j : Fin d)
    (h : cycDist j₀ j ≠ 0) : cycDist j₀ (finPrev hd j) + 1 = cycDist j₀ j := by
  have h1 := j.isLt
  have h2 := j₀.isLt
  have h3 := finPrev_val_eq hd j
  unfold cycDist at h ⊢
  split_ifs at h h3 ⊢ <;> omega

/-- At level one an extension with cyclic quotient splits when the entire kernel lies in each
filtration step of a quotient basis weight, and one step above at least one of them. The lifts
are corrected by transporting them once around the cycle; the correction terms die when they
pass the distinguished index. -/
theorem FLModule.StrictShortExact.splits_of_cyclic_weights_le_kernel
    {k : Type*} [Field k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    {d : ℕ} (hd : 0 < d) (r : Fin d → ℕ) (hr : ∀ j, r j < p - 1) (u : kˣ)
    {A E : FLModule (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p}
    (S : StrictShortExact A E (cyclicSimpleWittModOne (p := p) k hperf d hd r hr u))
    (htop : ∀ j, A.fil (r j) = ⊤) (j₀ : Fin d) (hhigh : A.fil (r j₀ + 1) = ⊤) :
    S.Splits := by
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
  have hp0 : (p : WittMod p k 1) = 0 := by
    apply eW.injective
    rw [map_natCast, map_zero, CharP.cast_eq_zero]
  -- Elements of the kernel of the projection lie in every `Fil^{r j}` and in `Fil^{r j₀ + 1}`.
  have hker_fil (j : Fin d) (y : E.Carrier) (hy : S.π.toLinearMap y = 0) : y ∈ E.fil (r j) := by
    have hker : y ∈ LinearMap.ker S.π.toLinearMap := hy
    rw [← S.exact] at hker
    obtain ⟨a, ha⟩ := hker
    exact S.ι.map_fil (r j) ⟨a, by rw [htop]; trivial, ha⟩
  have hker_fil_high (y : E.Carrier) (hy : S.π.toLinearMap y = 0) :
      y ∈ E.fil (r j₀ + 1) := by
    have hker : y ∈ LinearMap.ker S.π.toLinearMap := hy
    rw [← S.exact] at hker
    obtain ⟨a, ha⟩ := hker
    exact S.ι.map_fil (r j₀ + 1) ⟨a, by rw [hhigh]; trivial, ha⟩
  -- The divided Frobenius at the distinguished index only sees the projection.
  have hφ_eq : ∀ i : Fin d, i = j₀ → ∀ (y y' : E.Carrier) (hy : y ∈ E.fil (r i))
      (hy' : y' ∈ E.fil (r i)), S.π.toLinearMap y = S.π.toLinearMap y' →
      E.divFrob (r i) ⟨y, hy⟩ = E.divFrob (r i) ⟨y', hy'⟩ := by
    rintro i rfl y y' hy hy' hπeq
    have hdiff : y - y' ∈ E.fil (r i + 1) :=
      hker_fil_high _ (by rw [map_sub, hπeq, sub_self])
    have hzero := E.divFrob_succ (r i) ⟨_, hdiff⟩
    rw [← Nat.cast_smul_eq_nsmul (WittMod p k 1), hp0, zero_smul] at hzero
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact hzero
  -- One transport step for a single lift.
  have step_π (j : Fin d) (y : E.Carrier) (hy : y ∈ E.fil (r (finPrev hd j)))
      (hyπ : S.π.toLinearMap y = basisVec (finPrev hd j)) :
      S.π.toLinearMap (((w (finPrev hd j))⁻¹ : (WittMod p k 1)ˣ).val •
        E.divFrob (r (finPrev hd j)) ⟨y, hy⟩) = basisVec j := by
    have hsub : (⟨S.π.toLinearMap y, S.π.map_fil _ ⟨_, hy, rfl⟩⟩ : M.fil (r (finPrev hd j))) =
        ⟨_, basis_mem (finPrev hd j)⟩ := Subtype.ext hyπ
    rw [map_smul, S.π.comm_divFrob, hsub, basis_frob, smul_smul, Units.inv_mul, one_smul,
      finNext_finPrev]
  have step_fil (j : Fin d) (y : E.Carrier) (hy : y ∈ E.fil (r (finPrev hd j)))
      (hyπ : S.π.toLinearMap y = basisVec (finPrev hd j)) :
      ((w (finPrev hd j))⁻¹ : (WittMod p k 1)ˣ).val •
        E.divFrob (r (finPrev hd j)) ⟨y, hy⟩ ∈ E.fil (r j) := by
    have h0 : S.π.toLinearMap (((w (finPrev hd j))⁻¹ : (WittMod p k 1)ˣ).val •
        E.divFrob (r (finPrev hd j)) ⟨y, hy⟩ - x j) = 0 := by
      rw [map_sub, step_π j y hy hyπ, hπ j, sub_self]
    have h1 := (E.fil (r j)).add_mem (hker_fil j _ h0) (hx j)
    rwa [sub_add_cancel] at h1
  -- Tuples of admissible lifts and the simultaneous transport step.
  let X := (j : Fin d) → {y : E.Carrier // y ∈ E.fil (r j) ∧ S.π.toLinearMap y = basisVec j}
  let step (Y : X) : X := fun j =>
    ⟨((w (finPrev hd j))⁻¹ : (WittMod p k 1)ˣ).val •
        E.divFrob (r (finPrev hd j)) ⟨(Y (finPrev hd j)).1, (Y (finPrev hd j)).2.1⟩,
      step_fil j _ (Y (finPrev hd j)).2.1 (Y (finPrev hd j)).2.2,
      step_π j _ (Y (finPrev hd j)).2.1 (Y (finPrev hd j)).2.2⟩
  let X₀ : X := fun j => ⟨x j, hx j, hπ j⟩
  have step_val (Z : X) (j : Fin d) : (step Z j).1 =
      ((w (finPrev hd j))⁻¹ : (WittMod p k 1)ˣ).val •
        E.divFrob (r (finPrev hd j)) ⟨(Z (finPrev hd j)).1, (Z (finPrev hd j)).2.1⟩ := rfl
  have step_val' (Z : X) (i : Fin d) : (step Z (finNext hd i)).1 =
      ((w i)⁻¹ : (WittMod p k 1)ˣ).val • E.divFrob (r i) ⟨(Z i).1, (Z i).2.1⟩ := by
    have key : ∀ i' : Fin d, i' = i →
        ((w i')⁻¹ : (WittMod p k 1)ˣ).val • E.divFrob (r i') ⟨(Z i').1, (Z i').2.1⟩ =
        ((w i)⁻¹ : (WittMod p k 1)ˣ).val • E.divFrob (r i) ⟨(Z i).1, (Z i).2.1⟩ := by
      rintro i' rfl; rfl
    rw [step_val]
    exact key _ (finPrev_finNext hd i)
  -- After `m` steps the lifts at cyclic distance `< m` beyond `j₀` are stationary.
  have hstat : ∀ m : ℕ, ∀ j : Fin d, cycDist j₀ j < m →
      (step^[m + 1] X₀ j).1 = (step^[m] X₀ j).1 := by
    intro m
    induction m with
    | zero => intro j hj; omega
    | succ m ih =>
      intro j hj
      rw [Function.iterate_succ_apply' step (m + 1) X₀, Function.iterate_succ_apply' step m X₀]
      refine (step_val (step (step^[m] X₀)) j).trans
        (Eq.trans ?_ (step_val (step^[m] X₀) j).symm)
      by_cases h0 : cycDist j₀ j = 0
      · have hprev : finPrev hd j = j₀ := finPrev_eq_of_cycDist_eq_zero hd j₀ j h0
        congr 1
        exact hφ_eq (finPrev hd j) hprev _ _ _ _
          (((step (step^[m] X₀)) (finPrev hd j)).2.2.trans
            ((step^[m] X₀) (finPrev hd j)).2.2.symm)
      · have hlt : cycDist j₀ (finPrev hd j) < m := by
          have := cycDist_finPrev hd j₀ j h0
          omega
        have hval := ih (finPrev hd j) hlt
        rw [Function.iterate_succ_apply' step m X₀] at hval
        have hsub : (⟨(step (step^[m] X₀) (finPrev hd j)).1,
              (step (step^[m] X₀) (finPrev hd j)).2.1⟩ : E.fil (r (finPrev hd j))) =
            ⟨(step^[m] X₀ (finPrev hd j)).1, (step^[m] X₀ (finPrev hd j)).2.1⟩ :=
          Subtype.ext hval
        rw [hsub]
  let Y : X := step^[d] X₀
  have hfix : ∀ j : Fin d, (step Y j).1 = (Y j).1 := by
    intro j
    have h := hstat d j (cycDist_lt j₀ j)
    rwa [Function.iterate_succ_apply' step d X₀] at h
  apply S.splits_of_cyclic_lifts hperf hd r hr u (fun j => (Y j).1) (fun j => (Y j).2.1)
    (fun j => (Y j).2.2)
  intro j
  have hw : eW.symm (if (finNext hd j).val = 0 then u.val else 1) = (w j).val := by
    simp [w, apply_ite Units.val]
  have h1 : (Y (finNext hd j)).1 =
      ((w j)⁻¹ : (WittMod p k 1)ˣ).val • E.divFrob (r j) ⟨(Y j).1, (Y j).2.1⟩ :=
    (hfix (finNext hd j)).symm.trans (step_val' Y j)
  change E.divFrob (r j) ⟨(Y j).1, (Y j).2.1⟩ =
    eW.symm (if (finNext hd j).val = 0 then u.val else 1) • (Y (finNext hd j)).1
  rw [hw, h1, smul_smul, Units.mul_inv, one_smul]

/-- Two cyclic objects of arbitrary positive degrees and unit parameters, with every quotient
weight at most every kernel weight and one quotient weight strictly below every kernel weight,
have only split extensions. -/
theorem FLModule.StrictShortExact.splits_cyclic_of_weights_le
    {k : Type*} [Field k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    {d e : ℕ} (hd : 0 < d) (he : 0 < e)
    (r : Fin d → ℕ) (s : Fin e → ℕ) (hr : ∀ j, r j < p - 1) (hs : ∀ l, s l < p - 1)
    (u v : kˣ) (hle : ∀ j l, r j ≤ s l) (j₀ : Fin d) (hlt₀ : ∀ l, r j₀ < s l)
    {E : FLModule (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p}
    (S : StrictShortExact (cyclicSimpleWittModOne (p := p) k hperf e he s hs v) E
      (cyclicSimpleWittModOne (p := p) k hperf d hd r hr u)) : S.Splits := by
  apply S.splits_of_cyclic_weights_le_kernel hperf hd r hr u (j₀ := j₀)
  · intro j
    apply top_unique
    intro a _ l hl
    exact absurd hl (Nat.not_lt_of_ge (hle j l))
  · apply top_unique
    intro a _ l hl
    have := hlt₀ l
    omega

/-- A primitive weight tuple of period at least two that lies weakly below a second tuple has an
entry strictly below the whole second tuple. -/
lemma exists_lt_all_of_le_all_of_isPrimitivePeriod {d e : ℕ} (hd : 2 ≤ d)
    (r : Fin d → ℕ) (s : Fin e → ℕ)
    (hprim : IsPrimitivePeriod (lt_of_lt_of_le Nat.zero_lt_two hd) r)
    (hle : ∀ j l, r j ≤ s l) : ∃ j₀, ∀ l, r j₀ < s l := by
  by_contra hne
  push Not at hne
  have hconst : ∀ j j' : Fin d, r j = r j' := by
    intro j j'
    obtain ⟨l, hl⟩ := hne j
    obtain ⟨l', hl'⟩ := hne j'
    have h1 := hle j l'
    have h2 := hle j' l
    omega
  have h1 := hprim ⟨1, by omega⟩ (fun j => hconst _ _)
  simp at h1

/-- **Mixed-weight `Ext¹`-injectivity for two cyclic factors in the weakly ordered region.**
If every quotient weight is at most every kernel weight and the quotient tuple is primitive of
period at least two, every extension splits, for any perfect residue field and period target. -/
theorem TcrisHom.unram_ext1Injective_CC_of_weights_le
    {k : Type u} [Field k] [CharP k p]
    (hperf : Function.Surjective (frobenius k p))
    {Γ : Type w} [Group Γ]
    (P : FLPeriodTarget.{u, w, wP}
      (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p Γ)
    {d₁ d₂ : ℕ} (hd₁ : 2 ≤ d₁) (hd₂ : 0 < d₂)
    (r₁ : Fin d₁ → ℕ) (r₂ : Fin d₂ → ℕ)
    (hr₁ : ∀ j, r₁ j < p - 1) (hr₂ : ∀ l, r₂ l < p - 1)
    (hprim₁ : IsPrimitivePeriod (lt_of_lt_of_le Nat.zero_lt_two hd₁) r₁)
    (u₁ u₂ : kˣ) (hle : ∀ j l, r₁ j ≤ r₂ l) :
    letI : Fact p.Prime := ⟨hp.out⟩
    TcrisHom.UnramExt1Injective.{u, u, w, wP} P
      (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₁
        (lt_of_lt_of_le Nat.zero_lt_two hd₁) r₁ hr₁ u₁)
      (FLModule.cyclicSimpleWittModOne (p := p) k hperf d₂ hd₂ r₂ hr₂ u₂) := by
  obtain ⟨j₀, hj₀⟩ := exists_lt_all_of_le_all_of_isPrimitivePeriod hd₁ r₁ r₂ hprim₁ hle
  exact fun _ S _ => S.splits_cyclic_of_weights_le hperf
    (lt_of_lt_of_le Nat.zero_lt_two hd₁) hd₂ r₁ r₂ hr₁ hr₂ u₁ u₂ hle j₀ hj₀

/-! ### From a Galois section to an equivariant period system -/

/-- A Galois-equivariant retraction of `T(B) → T(E)` gives a Galois-equivariant additive section
of the restriction `T(E) → T(A)`, when the realization sequence is exact at `T(E)` and `T(A)`.
The section takes a realization of the kernel to its unique lift killed by the retraction. -/
theorem TcrisHom.exists_equivariant_section_of_unramGaloisSplits
    {R : Type*} [CommRing R] {σ : R →+* R} {q : ℕ} {Γ : Type*} [Group Γ]
    {A E B : FLModule R σ q} (P : FLPeriodTarget R σ q Γ) (S : FLModule.StrictShortExact A E B)
    (hexact : ∀ g : TcrisHom E P, TcrisHom.map P S.ι g = 0 ↔
      ∃ h : TcrisHom B P, TcrisHom.map P S.π h = g)
    (hsurj : Function.Surjective (TcrisHom.map P S.ι))
    (hsplit : TcrisHom.UnramGaloisSplits P S) :
    ∃ θ : TcrisHom A P →+ TcrisHom E P,
      (∀ t, TcrisHom.map P S.ι (θ t) = t) ∧
      (∀ (g : Γ) (t : TcrisHom A P),
        θ (TcrisHom.galAction A P g t) = TcrisHom.galAction E P g (θ t)) := by
  obtain ⟨τ, hτ_gal, hτ_sec⟩ := hsplit
  have hkill : ∀ h : TcrisHom E P, TcrisHom.map P S.ι h = 0 → τ h = 0 → h = 0 := by
    intro h hι hτ0
    obtain ⟨g, hg⟩ := (hexact h).mp hι
    have hg0 : g = 0 := by rw [← hτ_sec g, hg, hτ0]
    rw [← hg, hg0, map_zero]
  have huniq : ∀ f f' : TcrisHom E P, TcrisHom.map P S.ι f = TcrisHom.map P S.ι f' →
      τ f = 0 → τ f' = 0 → f = f' := by
    intro f f' hι h0 h0'
    apply sub_eq_zero.mp
    apply hkill
    · rw [map_sub, hι, sub_self]
    · rw [map_sub, h0, h0', sub_self]
  have hex : ∀ t : TcrisHom A P, ∃ f : TcrisHom E P, TcrisHom.map P S.ι f = t ∧ τ f = 0 := by
    intro t
    obtain ⟨f₀, hf₀⟩ := hsurj t
    refine ⟨f₀ - TcrisHom.map P S.π (τ f₀), ?_, ?_⟩
    · rw [map_sub, hf₀, (hexact _).mpr ⟨τ f₀, rfl⟩, sub_zero]
    · rw [map_sub, hτ_sec, sub_self]
  choose θ hθι hθτ using hex
  refine ⟨AddMonoidHom.mk' θ fun a b => ?_, hθι, fun g t => ?_⟩
  · refine huniq _ _ ?_ (hθτ _) ?_
    · rw [hθι, map_add, hθι, hθι]
    · rw [map_add, hθτ, hθτ, add_zero]
  · change θ (TcrisHom.galAction A P g t) = TcrisHom.galAction E P g (θ t)
    refine huniq _ _ ?_ (hθτ _) ?_
    · rw [hθι, TcrisHom.map_galAction, hθι]
    · have h := hτ_gal g (θ t)
      rw [h, hθτ]
      ext x
      change P.galAct g (0 : P.Carrier) = 0
      exact map_zero _

/-- **Period system of a Galois-split extension with cyclic quotient.** Fix filtered lifts
`x j` of the cyclic basis and their Frobenius defects `c j` in the kernel. A Galois splitting
of the realization produces additive maps `Y j : T(A) → P` into the filtration steps `r j`
which intertwine the Galois actions and satisfy
`φ_{r j} (Y j t) = q j • Y (j + 1) t + t (c j)`. -/
theorem TcrisHom.exists_cyclic_period_system_of_unramGaloisSplits
    {k : Type*} [Field k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    {d : ℕ} (hd : 0 < d) (r : Fin d → ℕ) (hr : ∀ j, r j < p - 1) (u : kˣ)
    {Γ : Type*} [Group Γ]
    {A E : FLModule (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p}
    (P : FLPeriodTarget (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p Γ)
    (S : FLModule.StrictShortExact A E
      (FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r hr u))
    (hexact : ∀ g : TcrisHom E P, TcrisHom.map P S.ι g = 0 ↔
      ∃ h : TcrisHom (FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r hr u) P,
        TcrisHom.map P S.π h = g)
    (hsurj : Function.Surjective (TcrisHom.map P S.ι))
    (hsplit : TcrisHom.UnramGaloisSplits P S)
    (x : (j : Fin d) → E.fil (r j)) (c : Fin d → A.Carrier)
    (hc : ∀ j, S.ι.toLinearMap (c j) = E.divFrob (r j) (x j) -
      (WittMod.equivModOne p hperf).symm (if (finNext hd j).val = 0 then u.val else 1) •
        (x (finNext hd j)).val) :
    ∃ (Y : Fin d → (TcrisHom A P →+ P.Carrier)) (hY : ∀ j t, Y j t ∈ P.fil (r j)),
      (∀ j t, P.divFrob (r j) (Nat.le_of_lt (hr j)) ⟨Y j t, hY j t⟩ =
        (WittMod.equivModOne p hperf).symm (if (finNext hd j).val = 0 then u.val else 1) •
          Y (finNext hd j) t + t.toLinearMap (c j)) ∧
      (∀ (g : Γ) (j : Fin d) (t : TcrisHom A P),
        Y j (TcrisHom.galAction A P g t) = P.galAct g (Y j t)) := by
  have : Fact p.Prime := ⟨hp.out⟩
  obtain ⟨θ, hθι, hθ_gal⟩ :=
    TcrisHom.exists_equivariant_section_of_unramGaloisSplits P S hexact hsurj hsplit
  let Y : Fin d → (TcrisHom A P →+ P.Carrier) := fun j =>
    AddMonoidHom.mk' (fun t => (θ t).toLinearMap (x j).val) fun a b => by
      rw [map_add]; rfl
  have hY : ∀ j t, Y j t ∈ P.fil (r j) := fun j t =>
    (θ t).map_fil (r j) (Nat.le_of_lt (hr j)) ⟨(x j).val, (x j).property, rfl⟩
  refine ⟨Y, hY, fun j t => ?_, fun g j t => ?_⟩
  · have hcomm := (θ t).comm_divFrob (r j) (Nat.le_of_lt (hr j)) (x j)
    have hE : E.divFrob (r j) (x j) =
        (WittMod.equivModOne p hperf).symm (if (finNext hd j).val = 0 then u.val else 1) •
          (x (finNext hd j)).val + S.ι.toLinearMap (c j) := by
      rw [hc j]; abel
    have hιc : (θ t).toLinearMap (S.ι.toLinearMap (c j)) = t.toLinearMap (c j) :=
      congrArg (fun s : TcrisHom A P => s.toLinearMap (c j)) (hθι t)
    calc P.divFrob (r j) (Nat.le_of_lt (hr j)) ⟨Y j t, hY j t⟩
        = (θ t).toLinearMap (E.divFrob (r j) (x j)) := hcomm.symm
      _ = (WittMod.equivModOne p hperf).symm (if (finNext hd j).val = 0 then u.val else 1) •
            (θ t).toLinearMap (x (finNext hd j)).val +
            (θ t).toLinearMap (S.ι.toLinearMap (c j)) := by
          rw [hE, map_add, map_smul]
      _ = _ := by rw [hιc]; rfl
  · exact congrArg (fun s : TcrisHom E P => s.toLinearMap (x j).val) (hθ_gal g t)

/-- **`Ext¹`-injectivity for a cyclic quotient from an obstruction for period systems.**
Over the unramified level-one period target, an extension of a cyclic object by `A` whose
realization splits Galois-equivariantly splits as soon as every Frobenius defect tuple that
admits an equivariant period system is a coboundary. -/
theorem TcrisHom.unram_ext1Injective_cyclic_of_period_system
    {k : Type u} [Field k] [CharP k p] (hperf : Function.Surjective (frobenius k p))
    (ι : k →+* OFlat (p := p))
    {Γ : Type w} [Group Γ] (ψ : Γ →* Gp p) (hfix : ∀ (g : Γ) (x : k), ψ g • ι x = ι x)
    {d : ℕ} (hd : 0 < d) (r : Fin d → ℕ) (hr : ∀ j, r j < p - 1) (u : kˣ)
    (A : FLModule.{u, u} (@WittMod p ⟨hp.out⟩ k _ 1) (@WittMod.frob p ⟨hp.out⟩ k _ _ 1) p)
    (hobs : ∀ (c : Fin d → A.Carrier)
      (Y : Fin d → (TcrisHom A (AcrisModUnramTarget (p := p) ι 1 ψ hfix) →+
        (AcrisModUnramTarget (p := p) ι 1 ψ hfix).Carrier))
      (hY : ∀ j t, Y j t ∈ (AcrisModUnramTarget (p := p) ι 1 ψ hfix).fil (r j)),
      (∀ j t, (AcrisModUnramTarget (p := p) ι 1 ψ hfix).divFrob (r j) (Nat.le_of_lt (hr j))
          ⟨Y j t, hY j t⟩ =
        (WittMod.equivModOne p hperf).symm (if (finNext hd j).val = 0 then u.val else 1) •
          Y (finNext hd j) t + t.toLinearMap (c j)) →
      (∀ (g : Γ) (j : Fin d) (t : TcrisHom A (AcrisModUnramTarget (p := p) ι 1 ψ hfix)),
        Y j (TcrisHom.galAction A _ g t) =
          (AcrisModUnramTarget (p := p) ι 1 ψ hfix).galAct g (Y j t)) →
      ∃ b : (j : Fin d) → A.fil (r j), ∀ j,
        (WittMod.equivModOne p hperf).symm (if (finNext hd j).val = 0 then u.val else 1) •
          (b (finNext hd j)).val - A.divFrob (r j) (b j) = c j) :
    letI : Fact p.Prime := ⟨hp.out⟩
    TcrisHom.UnramExt1Injective (AcrisModUnramTarget (p := p) ι 1 ψ hfix)
      (FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r hr u) A := by
  classical
  have : Fact p.Prime := ⟨hp.out⟩
  let eW := WittMod.equivModOne p hperf
  let P := AcrisModUnramTarget (p := p) ι 1 ψ hfix
  let M := FLModule.cyclicSimpleWittModOne (p := p) k hperf d hd r hr u
  let qW (j : Fin d) := eW.symm (if (finNext hd j).val = 0 then u.val else 1)
  let e (j : Fin d) : M.Carrier := Pi.single j (1 : k)
  have he (j : Fin d) : e j ∈ M.fil (r j) :=
    fun l hl => Pi.single_eq_of_ne (fun h => by subst h; omega) 1
  have hφ (j : Fin d) : M.divFrob (r j) ⟨e j, he j⟩ = qW j • e (finNext hd j) := by
    change (FLModule.cyclicSimple (p := p) k d hd r hr u).divFrob (r j) _ =
      eW (eW.symm _) • _
    rw [eW.apply_symm_apply]
    exact FLModule.cyclicSimple_divFrob_single (p := p) k d hd r hr u j
  intro E S hsplit
  have hM_dev : FLModule.HasCyclicSimpleDevissage (p := p) hperf M :=
    FLModule.HasCyclicSimpleDevissage.cyclicSimple M d hd r hr u
      ⟨FLModule.Hom.id M, FLModule.Hom.id M, FLModule.Hom.ext (fun _ => rfl),
        FLModule.Hom.ext (fun _ => rfl)⟩
  obtain ⟨_, hSE_exact, hSE_surj⟩ :=
    TcrisHom.shortExact_unram_of_cyclicSimpleDevissage (p := p) hperf ι ψ hfix S hM_dev
  have ex (j : Fin d) : ∃ y ∈ E.fil (r j), S.π.toLinearMap y = e j := by
    have hm := he j
    rw [← S.strict_π (r j)] at hm
    exact hm
  choose x₀ hx₀ hπ₀ using ex
  let x (j : Fin d) : E.fil (r j) := ⟨x₀ j, hx₀ j⟩
  have hx (j : Fin d) : S.π.toLinearMap (x j).val = Pi.single j (1 : k) := hπ₀ j
  have hdef (j : Fin d) : ∃ a : A.Carrier, S.ι.toLinearMap a =
      E.divFrob (r j) (x j) - qW j • (x (finNext hd j)).val := by
    have hker : E.divFrob (r j) (x j) - qW j • (x (finNext hd j)).val ∈
        LinearMap.ker S.π.toLinearMap := by
      have hsub : (⟨S.π.toLinearMap (x j).val, S.π.map_fil _ ⟨_, (x j).property, rfl⟩⟩ :
          M.fil (r j)) = ⟨e j, he j⟩ := Subtype.ext (hx j)
      rw [LinearMap.mem_ker, map_sub, map_smul, S.π.comm_divFrob, hsub, hφ, hx]
      exact sub_self _
    rw [← S.exact] at hker
    exact hker
  choose c hc using hdef
  obtain ⟨Y, hY, hsys, hgal⟩ :=
    TcrisHom.exists_cyclic_period_system_of_unramGaloisSplits hperf hd r hr u P S
      hSE_exact hSE_surj hsplit x c hc
  exact (S.splits_iff_cyclic_defect hperf hd r hr u x hx c hc).mpr (hobs c Y hY hsys hgal)

/-! ### Same-character norm obstruction

For a kernel of period `d₂ > 1` the realization is an induced tame character of level `d₂`, so
the components of a period system are eigenvectors for that character and not for a power of
the cyclotomic character. The obstruction below compares such a component `z` with a reference
period `zt` carrying the same eigenvalue under every Galois element fixing the residue field:
the quotient `z / zt` is then approximately invariant, and the untwisted obstruction applies. No
explicit tame uniformizer enters the statement. -/

private lemma norm_p_Cp_eq_inv_cc : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  have : Fact p.Prime := ⟨hp.out⟩
  have h1 : ‖(p : ℚ_[p])‖ = ‖(p : ℂ_[p])‖ := by
    simpa using (norm_algebraMap' ℂ_[p] (p : ℚ_[p])).symm
  rw [← h1, Padic.norm_p]

private lemma norm_sub_le_max_Cp_cc (x y : ℂ_[p]) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg]
  simpa [norm_neg] using IsUltrametricDist.norm_add_le_max x (-y)

/-- **Same-character Ax obstruction over a finite residue field.** Let `z` and `zt` be elements
of `ℂ_p` such that every Galois element fixing `ι k` multiplies both, up to errors `δ` and `δt`,
by one common scalar. If both errors are small against the norms by the Ax constant, the
valuations of `z` and `zt` differ by an integer: there is no `N` with `‖z‖ ^ N = ‖p‖ ^ K`,
`‖zt‖ ^ N = ‖p‖ ^ Kt` and `N ∤ K + (N - 1) * Kt`. -/
theorem not_exists_same_character_norm_pow_of_smul_sub_le_finite
    {k : Type*} [Field k] [CharP k p] [Fintype k] (ι : k →+* OFlat (p := p))
    {N K Kt : ℕ} (hN : 0 < N) (hnd : ¬ (N ∣ K + (N - 1) * Kt))
    {δ δt : ℝ} (hδ_pos : 0 < δ) (hδt_pos : 0 < δt)
    (z zt : ℂ_[p]) (hnorm : ‖z‖ ^ N = ‖(p : ℂ_[p])‖ ^ K)
    (hnorm_t : ‖zt‖ ^ N = ‖(p : ℂ_[p])‖ ^ Kt)
    (hδ_bound : (p : ℝ) ^ ((p : ℝ) / ((p : ℝ) - 1) ^ 2) * δ ≤ ‖z‖)
    (hδt_bound : (p : ℝ) ^ ((p : ℝ) / ((p : ℝ) - 1) ^ 2) * δt ≤ ‖zt‖)
    (hgal : ∀ g : Gp p, (∀ x : k, g • ι x = ι x) →
      ∃ c : ℂ_[p], ‖g • z - c * z‖ ≤ δ ∧ ‖g • zt - c * zt‖ ≤ δt) : False := by
  classical
  have : Fact p.Prime := ⟨hp.out⟩
  set C : ℝ := (p : ℝ) ^ ((p : ℝ) / ((p : ℝ) - 1) ^ 2) with hC
  have hC_pos : 0 < C := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp.out.pos) _
  have hzt_pos : 0 < ‖zt‖ := lt_of_lt_of_le (mul_pos hC_pos hδt_pos) hδt_bound
  have hzt_ne : zt ≠ 0 := norm_pos_iff.mp hzt_pos
  have hzt_ne' : ‖zt‖ ≠ 0 := hzt_pos.ne'
  have hp_pos : 0 < ‖(p : ℂ_[p])‖ := by
    rw [norm_p_Cp_eq_inv_cc]
    exact inv_pos.mpr (Nat.cast_pos.mpr hp.out.pos)
  let R : ℂ_[p] := z * zt⁻¹ * (p : ℂ_[p]) ^ Kt
  let m : ℝ := max (δ * ‖zt‖) (‖z‖ * δt)
  let δ' : ℝ := ‖(p : ℂ_[p])‖ ^ Kt * (‖zt‖⁻¹ * ‖zt‖⁻¹) * m
  have hm_pos : 0 < m := lt_max_of_lt_left (mul_pos hδ_pos hzt_pos)
  have hfac_pos : 0 < ‖(p : ℂ_[p])‖ ^ Kt * (‖zt‖⁻¹ * ‖zt‖⁻¹) :=
    mul_pos (pow_pos hp_pos _) (mul_pos (inv_pos.mpr hzt_pos) (inv_pos.mpr hzt_pos))
  have hδ'_pos : 0 < δ' := mul_pos hfac_pos hm_pos
  have hR : ‖R‖ = ‖z‖ * ‖zt‖⁻¹ * ‖(p : ℂ_[p])‖ ^ Kt := by
    simp only [R, norm_mul, norm_inv, norm_pow]
  have hnormR : ‖R‖ ^ N = ‖(p : ℂ_[p])‖ ^ (K + (N - 1) * Kt) := by
    rw [hR, mul_pow, mul_pow, inv_pow, hnorm, hnorm_t, ← pow_mul]
    have hKt : Kt * N = Kt + (N - 1) * Kt := by
      obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
      rw [Nat.add_sub_cancel]; ring
    rw [hKt, pow_add, pow_add]
    have hpk : ‖(p : ℂ_[p])‖ ^ Kt ≠ 0 := (pow_pos hp_pos _).ne'
    field_simp
  have hgalR : ∀ g : Gp p, (∀ x : k, g • ι x = ι x) → ‖g • R - R‖ ≤ δ' := by
    intro g hg
    obtain ⟨c, hcz, hczt⟩ := hgal g hg
    have hgzt_norm : ‖g • zt‖ = ‖zt‖ := norm_smul_Cp g zt
    have hgzt_ne : g • zt ≠ 0 := norm_pos_iff.mp (hgzt_norm.symm ▸ hzt_pos)
    have hgp : g • ((p : ℂ_[p]) ^ Kt) = (p : ℂ_[p]) ^ Kt := by
      rw [smul_pow']
      congr 1
      exact map_natCast (MulSemiringAction.toRingHom (Gp p) ℂ_[p] g) p
    have hgR : g • R = (g • z) * (g • zt)⁻¹ * (p : ℂ_[p]) ^ Kt := by
      simp only [R]
      rw [smul_mul', smul_mul', smul_inv'', hgp]
    have hdiff : g • R - R = (p : ℂ_[p]) ^ Kt * ((g • zt)⁻¹ * zt⁻¹) *
        ((g • z - c * z) * zt - z * (g • zt - c * zt)) := by
      rw [hgR]
      simp only [R]
      field_simp
      ring
    rw [hdiff, norm_mul, norm_mul, norm_mul, norm_pow, norm_inv, norm_inv, hgzt_norm]
    refine mul_le_mul_of_nonneg_left ?_ hfac_pos.le
    refine le_trans (norm_sub_le_max_Cp_cc _ _) (max_le_max ?_ ?_)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hcz (norm_nonneg _)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left hczt (norm_nonneg _)
  have hCm : C * m ≤ ‖z‖ * ‖zt‖ := by
    simp only [m]
    rw [mul_max_of_nonneg _ _ hC_pos.le]
    refine max_le ?_ ?_
    · calc C * (δ * ‖zt‖) = (C * δ) * ‖zt‖ := by ring
        _ ≤ ‖z‖ * ‖zt‖ := mul_le_mul_of_nonneg_right hδ_bound (norm_nonneg _)
    · calc C * (‖z‖ * δt) = ‖z‖ * (C * δt) := by ring
        _ ≤ ‖z‖ * ‖zt‖ := mul_le_mul_of_nonneg_left hδt_bound (norm_nonneg _)
  have hbound : C * δ' ≤ ‖R‖ := by
    calc C * δ' = ‖(p : ℂ_[p])‖ ^ Kt * (‖zt‖⁻¹ * ‖zt‖⁻¹) * (C * m) := by
          simp only [δ']; ring
      _ ≤ ‖(p : ℂ_[p])‖ ^ Kt * (‖zt‖⁻¹ * ‖zt‖⁻¹) * (‖z‖ * ‖zt‖) :=
          mul_le_mul_of_nonneg_left hCm hfac_pos.le
      _ = ‖R‖ := by
          rw [hR]
          field_simp
  exact not_exists_norm_pow_eq_p_pow_of_smul_sub_le_delta_finite ι hN hnd hδ'_pos R hnormR
    hbound hgalR

/-! ### Shadows of `A_cris / p` in `ℂ_p`

An element of `A_cris / p` written as `ofAinf a + y` with `y` in the `p`-th divided power step
has a well defined image in `O_C / p`: the first root coordinate of the constant coefficient of
`a`. The image is compatible with the Galois action, which turns eigen-relations in
`A_cris / p` with Teichmüller scalars into norm bounds in `ℂ_p`. -/

private lemma coeff_one_smul_oflat_cc (g : Gp p) (w : OFlat (p := p)) :
    Ideal.Quotient.mk (Ideal.span {(p : OC (p := p))}) (g • w.untiltRoot 1) = (g • w).coeff 1 := by
  have : Fact p.Prime := ⟨hp.out⟩
  have hsm : g • w = tiltMap (MulSemiringAction.toRingHom (Gp p) (OC (p := p)) g) w := pow_one _
  exact ((congrArg (fun y : OFlat (p := p) => y.coeff 1) hsm).trans
    (coeff_tiltMap _ (w.mk_untiltRoot 1)).symm).symm

private lemma xi_constantCoeff_p_coeff_one_cc :
    ((WittVector.constantCoeff (xi (p := p))) ^ p).coeff 1 = 0 := by
  have : Fact p.Prime := ⟨hp.out⟩
  have h1 : ((WittVector.constantCoeff (xi (p := p))) ^ p).coeff 1 =
      (WittVector.constantCoeff (xi (p := p))).coeff 0 := by
    rw [map_pow, PreTilt.coeff_pow_p]
  rw [h1, ← OFlat.mk_untiltRoot 0, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  obtain ⟨u, hu⟩ := associated_p_xi_sub_teichmuller (p := p)
  have hth := congrArg (theta (p := p)) hu
  rw [map_mul, map_natCast, map_sub, theta_xi, zero_sub, theta_teichmuller] at hth
  refine ⟨-theta u.val, ?_⟩
  change PreTilt.untilt (WittVector.constantCoeff (xi (p := p))) = (p : OC (p := p)) * (-theta u.val)
  linear_combination hth

/-- Two presentations `ofAinf a + y` and `ofAinf a' + y'` of one class of `A_cris / p`, with
`y` and `y'` in the `p`-th divided power step, have constant coefficients congruent modulo
`ξ₀ ^ p` in the tilt. -/
lemma acrisMod_constantCoeff_sub_of_mk_eq
    {a a' : Ainf (p := p)} {y y' : Acris (p := p)}
    (hy : y ∈ Acris.pdFil (p := p) p) (hy' : y' ∈ Acris.pdFil (p := p) p)
    (h : AcrisMod.mk (p := p) 1 (Acris.ofAinf a + y) = AcrisMod.mk 1 (Acris.ofAinf a' + y')) :
    (WittVector.constantCoeff (xi (p := p))) ^ p ∣
      WittVector.constantCoeff a - WittVector.constantCoeff a' := by
  have : Fact p.Prime := ⟨hp.out⟩
  have hmk0 : AcrisMod.mk (p := p) 1 ((Acris.ofAinf a + y) - (Acris.ofAinf a' + y')) = 0 := by
    rw [map_sub, h, sub_self]
  have hmem := Ideal.Quotient.eq_zero_iff_mem.mp hmk0
  rw [Ideal.mem_span_singleton, pow_one] at hmem
  have hdiv : (p : Acris (p := p)) ∣ Acris.ofAinf (a - a') + (y - y') := by
    rcases hmem with ⟨w, hw⟩
    exact ⟨w, by rw [← hw, map_sub]; ring⟩
  have hdvd := Acris.xi_pow_p_dvd_constantCoeff_of_mem_p_add_pdFil_p
    (Submodule.sub_mem _ hy hy') hdiv
  rwa [map_sub] at hdvd

/-- **Galois shadow in `ℂ_p`.** If `g` maps the class of `ofAinf a + y` to the class of
`ofAinf a' + y'` in `A_cris / p`, with `y` and `y'` in the `p`-th divided power step, then `g`
maps the first root coordinate of the constant coefficient of `a` to that of `a'` up to an
error of norm at most `‖p‖`. -/
theorem norm_smul_untiltRoot_sub_le_p_of_acrisMod_galAct
    (g : Gp p) {a a' : Ainf (p := p)} {y y' : Acris (p := p)}
    (hy : y ∈ Acris.pdFil (p := p) p) (hy' : y' ∈ Acris.pdFil (p := p) p)
    (h : AcrisMod.galAct (p := p) 1 g (AcrisMod.mk 1 (Acris.ofAinf a + y)) =
      AcrisMod.mk 1 (Acris.ofAinf a' + y')) :
    ‖g • ((((WittVector.constantCoeff a).untiltRoot 1 : OC (p := p)) : ℂ_[p])) -
      (((WittVector.constantCoeff a').untiltRoot 1 : OC (p := p)) : ℂ_[p])‖ ≤ ‖(p : ℂ_[p])‖ := by
  have : Fact p.Prime := ⟨hp.out⟩
  set w : OFlat (p := p) := WittVector.constantCoeff a
  set w' : OFlat (p := p) := WittVector.constantCoeff a'
  have hgal_eq : AcrisMod.mk (p := p) 1 (Acris.ofAinf (g • a) + Acris.galAct g y) =
      AcrisMod.mk 1 (Acris.ofAinf a' + y') := by
    rw [← h, AcrisMod.galAct_mk]
    congr 1
    have hga : Acris.galAct g (Acris.ofAinf a) = Acris.ofAinf (g • a) :=
      Acris.act_ofAinf (1, g) a
    rw [← hga]
    exact ((Acris.galAct (p := p) g).map_add' _ _).symm
  have hdvd := acrisMod_constantCoeff_sub_of_mk_eq (Acris.galAct_mem_pdFil g p hy) hy' hgal_eq
  have hcc_g : WittVector.constantCoeff (g • a) = g • w := rfl
  rw [hcc_g] at hdvd
  have hcoeff_eq : (g • w).coeff 1 = w'.coeff 1 := by
    rcases hdvd with ⟨q, hq⟩
    have h1 := congrArg (fun u : OFlat (p := p) => u.coeff 1) hq
    rw [map_sub, map_mul (PreTilt.coeff 1) ((WittVector.constantCoeff (xi (p := p))) ^ p) q,
      xi_constantCoeff_p_coeff_one_cc, zero_mul] at h1
    exact sub_eq_zero.mp h1
  have hp_dvd_oc : (p : OC (p := p)) ∣ g • w.untiltRoot 1 - w'.untiltRoot 1 := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub,
      coeff_one_smul_oflat_cc g w, OFlat.mk_untiltRoot 1, hcoeff_eq, sub_self]
  rcases hp_dvd_oc with ⟨q, hq⟩
  have hcast : g • (((w.untiltRoot 1 : OC (p := p)) : ℂ_[p])) -
      ((w'.untiltRoot 1 : OC (p := p)) : ℂ_[p]) = (p : ℂ_[p]) * ((q : OC (p := p)) : ℂ_[p]) := by
    simpa using congrArg Subtype.val hq
  rw [hcast, norm_mul]
  calc ‖(p : ℂ_[p])‖ * ‖((q : OC (p := p)) : ℂ_[p])‖ ≤ ‖(p : ℂ_[p])‖ * 1 :=
        mul_le_mul_of_nonneg_left (mem_valRingCp.mp q.2) (norm_nonneg _)
    _ = ‖(p : ℂ_[p])‖ := mul_one _

/-- **Teichmüller eigen-relations in `A_cris / p` descend to `ℂ_p`.** If `g` multiplies the
class of `ofAinf a + y` by the Teichmüller representative of `ω` in `A_cris / p`, then `g`
multiplies the first root coordinate of the constant coefficient of `a` by that of `ω`, up to
an error of norm at most `‖p‖`. -/
theorem norm_smul_untiltRoot_sub_teichmuller_mul_le_p_of_acrisMod_galAct
    (g : Gp p) (ω : OFlat (p := p)) {a : Ainf (p := p)} {y : Acris (p := p)}
    (hy : y ∈ Acris.pdFil (p := p) p)
    (h : AcrisMod.galAct (p := p) 1 g (AcrisMod.mk 1 (Acris.ofAinf a + y)) =
      AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p ω)) *
        AcrisMod.mk 1 (Acris.ofAinf a + y)) :
    ‖g • ((((WittVector.constantCoeff a).untiltRoot 1 : OC (p := p)) : ℂ_[p])) -
      ((ω.untiltRoot 1 : OC (p := p)) : ℂ_[p]) *
        (((WittVector.constantCoeff a).untiltRoot 1 : OC (p := p)) : ℂ_[p])‖ ≤
      ‖(p : ℂ_[p])‖ := by
  have : Fact p.Prime := ⟨hp.out⟩
  have h' : AcrisMod.galAct (p := p) 1 g (AcrisMod.mk 1 (Acris.ofAinf a + y)) =
      AcrisMod.mk 1 (Acris.ofAinf (WittVector.teichmuller p ω * a) +
        Acris.ofAinf (WittVector.teichmuller p ω) * y) := by
    rw [h, ← map_mul, map_mul Acris.ofAinf, mul_add]
  have hbound := norm_smul_untiltRoot_sub_le_p_of_acrisMod_galAct g hy
    (Ideal.mul_mem_left _ _ hy) h'
  have hcc : WittVector.constantCoeff (WittVector.teichmuller p ω * a) =
      ω * WittVector.constantCoeff a := by
    rw [map_mul, WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]
  have hroot : ((ω * WittVector.constantCoeff a).untiltRoot 1 : OC (p := p)) =
      ω.untiltRoot 1 * (WittVector.constantCoeff a).untiltRoot 1 := by
    change PreTilt.untilt ((frobeniusEquiv (PreTilt (OC (p := p)) p) p).symm
        (ω * WittVector.constantCoeff a)) =
      PreTilt.untilt ((frobeniusEquiv (PreTilt (OC (p := p)) p) p).symm ω) *
        PreTilt.untilt ((frobeniusEquiv (PreTilt (OC (p := p)) p) p).symm
          (WittVector.constantCoeff a))
    rw [map_mul, map_mul]
  rw [hcc, hroot] at hbound
  simpa using hbound

/-- **Divided Frobenius on presentations.** There is a unit `u₀` of `A_inf`, with constant
coefficient of residue one, such that for every weight `r < p - 1` the divided Frobenius of
`ofAinf (ξ ^ r * b) + y`, with `y` in the `p`-th divided power step, is represented modulo `p`
by `ofAinf (u₀ ^ r * φ b)` plus an element of the `p`-th divided power step. In the tilt this
reads `u₀ ^ r * b₀ ^ p` for the constant coefficient `b₀` of `b`. -/
theorem exists_unit_acrisMod_divFrob_presentation :
    ∃ u₀ : (Ainf (p := p))ˣ,
      IsLocalRing.residue (OFlat (p := p)) (WittVector.constantCoeff u₀.val) = 1 ∧
      ∀ (r : ℕ) (hr : r < p - 1) (b : Ainf (p := p)) (y : Acris (p := p))
        (_hy : y ∈ Acris.pdFil (p := p) p)
        (hx : Acris.ofAinf (xi (p := p) ^ r * b) + y ∈ Acris.pdFil (p := p) r),
        ∃ z ∈ Acris.pdFil (p := p) p,
          AcrisMod.mk (p := p) 1 (Acris.divFrob r (Nat.le_of_lt hr)
            ⟨Acris.ofAinf (xi (p := p) ^ r * b) + y, hx⟩) =
          AcrisMod.mk 1 (Acris.ofAinf (u₀.val ^ r * frobEnd b) + z) := by
  have : Fact p.Prime := ⟨hp.out⟩
  obtain ⟨u₀, w_xi, z_xi, hz_xi, hres_u₀, hfrob_xi⟩ := acris_frob_ofAinf_xi_decomp_o1 (p := p)
  have hexp_u : ∀ m : ℕ, ∃ (w₁ z₁ : Acris (p := p)), z₁ ∈ Acris.pdFil (p := p) p ∧
      (Acris.ofAinf u₀.val + (p : Acris (p := p)) * w_xi + z_xi) ^ m =
        Acris.ofAinf (u₀.val ^ m) + (p : Acris (p := p)) * w₁ + z₁ := by
    intro m
    induction m with
    | zero => exact ⟨0, 0, Submodule.zero_mem _, by simp⟩
    | succ m ih =>
      obtain ⟨w₁, z₁, hz₁, hm⟩ := ih
      refine ⟨(Acris.ofAinf (u₀.val ^ m) + (p : Acris (p := p)) * w₁ + z₁) * w_xi +
          w₁ * (Acris.ofAinf u₀.val + z_xi),
        Acris.ofAinf (u₀.val ^ m) * z_xi + z₁ * (Acris.ofAinf u₀.val + z_xi),
        Submodule.add_mem _ (Ideal.mul_mem_left _ _ hz_xi) (Ideal.mul_mem_right _ _ hz₁), ?_⟩
      have hu1 : Acris.ofAinf (u₀.val ^ (m + 1)) =
          Acris.ofAinf (u₀.val ^ m) * Acris.ofAinf u₀.val := by
        rw [pow_succ, map_mul]
      rw [pow_succ, hm, hu1]; ring
  refine ⟨u₀, hres_u₀, fun r hr b y hy hx => ?_⟩
  have ha_pd : Acris.ofAinf (xi (p := p) ^ r * b) ∈ Acris.pdFil (p := p) r := by
    rw [map_mul, map_pow]
    have hxi : (Acris.ofAinf (xi (p := p))) ^ r ∈ Acris.pdFil (p := p) r := by
      rw [← Acris.factorial_mul_pd r (Acris.ofAinf (xi (p := p))) Acris.ofAinf_xi_mem_pdIdeal]
      exact Ideal.mul_mem_left _ _ (Acris.pd_xi_mem_pdFil r)
    exact Ideal.mul_mem_right _ _ hxi
  have hy_r : y ∈ Acris.pdFil (p := p) r := Acris.pdFil_antitone (by omega) hy
  have hdiv_x : Acris.divFrob r (Nat.le_of_lt hr) ⟨_, hx⟩ =
      Acris.divFrob r (Nat.le_of_lt hr) ⟨Acris.ofAinf (xi (p := p) ^ r * b), ha_pd⟩ +
      Acris.divFrob r (Nat.le_of_lt hr) ⟨y, hy_r⟩ := by
    have hsub : (⟨Acris.ofAinf (xi (p := p) ^ r * b) + y, hx⟩ : Acris.pdFil (p := p) r) =
        ⟨Acris.ofAinf (xi (p := p) ^ r * b), ha_pd⟩ + ⟨y, hy_r⟩ := rfl
    rw [hsub, map_add]
  have hdiv_a : Acris.divFrob r (Nat.le_of_lt hr)
      ⟨Acris.ofAinf (xi (p := p) ^ r * b), ha_pd⟩ =
      (Acris.ofAinf u₀.val + (p : Acris (p := p)) * w_xi + z_xi) ^ r *
        Acris.ofAinf (frobEnd b) := by
    apply Acris.p_pow_regular (p := p) r
    change (p : Acris (p := p)) ^ r * Acris.divFrob r (Nat.le_of_lt hr) _ = _
    rw [Acris.p_pow_mul_divFrob]
    change Acris.frob (Acris.ofAinf (xi (p := p) ^ r * b)) = _
    rw [map_mul, map_pow, map_mul, map_pow, hfrob_xi, mul_pow]
    have hf3 : Acris.frob (Acris.ofAinf b) = Acris.ofAinf (frobEnd b) := by
      rw [Acris.frob, Acris.act_ofAinf]; rfl
    rw [hf3]; ring
  obtain ⟨w₁, z₁, hz₁, hu_pow⟩ := hexp_u r
  obtain ⟨wy, hwy⟩ := Acris.p_dvd_divFrob_of_mem_pdFil_p hr hy
  refine ⟨z₁ * Acris.ofAinf (frobEnd b), Ideal.mul_mem_right _ _ hz₁, ?_⟩
  have hwy' : Acris.divFrob r (Nat.le_of_lt hr) ⟨y, hy_r⟩ = (p : Acris (p := p)) * wy := hwy
  rw [hdiv_x, hdiv_a, hu_pow, hwy', ← sub_eq_zero, ← map_sub]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw [pow_one, Ideal.mem_span_singleton]
  exact ⟨w₁ * Acris.ofAinf (frobEnd b) + wy, by rw [map_mul]; ring⟩

end New.Congruences.FontaineLaffaille
