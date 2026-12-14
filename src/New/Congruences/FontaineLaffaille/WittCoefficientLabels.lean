/-
Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
-/
import New.Congruences.FontaineLaffaille.ComparisonDataReduction

/-!
# Labelled embeddings of the unramified Witt ring and the coefficient enlargement

The conditional endpoint `dualDefect_eq_zero_of_unramFLComparisonData_wittFq` asks for

* a coefficient ring `O' ≥ O` with an algebra map `ιW : WittFq f →ₐ[ℤ_[ℓ]] O'`,
* a family of signs `ε_base : Fin f → ℤˣ` such that every embedding `γ'` of `O'` restricts on
  `WittFq f` to one of the `f` labelled embeddings `wittFqEmbAt f j`, with the sign of
  `γ'` restricted to `O` equal to `ε_base j`.

This file proves that these hypotheses hold whenever the sign of an embedding `g` of `O` is read
from the value `g ζ` at an element `ζ` of `O` with `ζ ^ (ℓ ^ f - 1) = 1`:

* `exists_wittFqEmbAt_eq`: every `ℤ_[p]`-algebra map `WittFq f → ℂ_[p]` is one of the `f`
  labelled embeddings;
* `exists_teichmuller_wittFqEmb_eq_of_pow_eq_one`: every root of unity of order dividing
  `p ^ f - 1` in `ℂ_[p]` is the image of a Teichmüller lift;
* `exists_coeffRing_ge_and_wittFq_algHom`: a coefficient ring containing `O` and the image of
  `WittFq f`;
* `dualDefect_eq_zero_of_prescribedLatticeData_of_letterRoot`: the endpoint without the coefficient
  hypotheses, with the comparison data reduced to `UnramFLPrescribedLatticeData`.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1200000

namespace New.Congruences.FontaineLaffaille

open New New.Period New.Lift New.Variety TensorProduct

variable {p : ℕ} [hp : ThePrime p]

/-! ## Rank and Teichmüller lifts -/

/-- The unramified Witt ring of degree `f` has rank `f` over `ℤ_[p]`. -/
theorem finrank_wittFq_eq (f : ℕ+) : Module.finrank ℤ_[p] (WittFq (p := p) f) = f.val := by
  have h1 : Module.finrank (Bmax (p := p)) (Bmax (p := p) ⊗[ℤ_[p]] WittFq (p := p) f) =
      Module.finrank ℤ_[p] (WittFq (p := p) f) := Module.finrank_baseChange
  have h2 := (bmaxTensorWittFqEquiv (p := p) f).toLinearEquiv.finrank_eq
  rw [h1, Module.finrank_fin_fun] at h2
  exact h2

/-- Frobenius on a Teichmüller lift. -/
theorem wittFqFrob_iterate_teichmuller (f : ℕ+) (r : ℕ) (β : flatFq (p := p) f) :
    (wittFqFrob f)^[r] (WittVector.teichmuller p β : WittFq f) =
      WittVector.teichmuller p (β ^ p ^ r) := by
  apply WittVector.ext
  intro n
  rw [wittFqFrob_iterate_apply]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero]
  · rw [WittVector.teichmuller_coeff_pos p _ n hn, WittVector.teichmuller_coeff_pos p _ n hn,
      zero_pow (pow_ne_zero _ hp.out.ne_zero)]

/-- The embedding of the Witt ring is injective on Teichmüller lifts. -/
theorem wittFqEmb_teichmuller_injective (f : ℕ+) :
    Function.Injective fun β : flatFq (p := p) f =>
      wittFqEmb f (WittVector.teichmuller p β : WittFq f) := by
  intro β β' h
  have h' : wittFqEmb f (WittVector.teichmuller p β : WittFq f) =
      wittFqEmb f (WittVector.teichmuller p β' : WittFq f) := h
  by_contra hne
  have h0 : ((WittVector.teichmuller p β : WittFq f) - WittVector.teichmuller p β').coeff 0 ≠ 0 := by
    have hc := map_sub (WittVector.constantCoeff (p := p) (R := flatFq (p := p) f))
      (WittVector.teichmuller p β) (WittVector.teichmuller p β')
    rw [WittVector.constantCoeff_apply, WittVector.constantCoeff_apply,
      WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero,
      WittVector.teichmuller_coeff_zero] at hc
    rw [hc]
    exact sub_ne_zero.mpr hne
  have hunit := WittVector.isUnit_of_coeff_zero_ne_zero _ h0
  have hne0 := (hunit.map (wittFqEmb (p := p) f)).ne_zero
  apply hne0
  rw [map_sub]
  exact sub_eq_zero.mpr h'

/-- An element of the residue field whose Frobenius conjugates of exponent below `f` are
pairwise distinct. -/
theorem exists_frobenius_conjugates_ne (f : ℕ+) :
    ∃ α : flatFq (p := p) f,
      ∀ r₁ r₂ : Fin f.val, r₁ ≠ r₂ → α ^ (p ^ r₂.val) ≠ α ^ (p ^ r₁.val) := by
  classical
  obtain ⟨ζ₀, hζ₀⟩ := IsCyclic.exists_generator (α := (flatFq (p := p) f)ˣ)
  have hord : orderOf ζ₀ = p ^ f.val - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hζ₀, Nat.card_eq_fintype_card,
      Fintype.card_units, card_flatFq_eq f]
  refine ⟨(ζ₀ : flatFq (p := p) f), ?_⟩
  intro r₁ r₂ hne heq
  wlog hlt : r₁.val < r₂.val generalizing r₁ r₂
  · exact this r₂ r₁ hne.symm heq.symm (by omega)
  have hpow_eq : ((ζ₀ : flatFq (p := p) f) ^ (p ^ (r₂.val - r₁.val))) ^ (p ^ r₁.val) =
      (ζ₀ : flatFq (p := p) f) ^ (p ^ r₁.val) := by
    rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hlt.le]; exact heq
  have h1 : (ζ₀ : flatFq (p := p) f) ^ (p ^ (r₂.val - r₁.val)) = ζ₀ := by
    have hinj : Function.Injective (fun x : flatFq (p := p) f => x ^ (p ^ r₁.val)) := by
      have hfr : (fun x : flatFq (p := p) f => x ^ (p ^ r₁.val)) =
          (frobenius (flatFq (p := p) f) p)^[r₁.val] := by
        clear hpow_eq heq hlt hne
        induction r₁.val with
        | zero => funext x; simp
        | succ k ih =>
          funext x
          rw [Function.iterate_succ_apply', ← ih, frobenius_def, pow_succ, pow_mul]
      rw [hfr]
      exact (frobenius_inj (flatFq (p := p) f) p).iterate r₁.val
    exact hinj hpow_eq
  have hα_ne : (ζ₀ : flatFq (p := p) f) ≠ 0 := ζ₀.ne_zero
  have h2 : (ζ₀ : flatFq (p := p) f) ^ (p ^ (r₂.val - r₁.val) - 1) = 1 := by
    apply mul_left_cancel₀ hα_ne
    rw [mul_one, ← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.out.pos)]
    exact h1
  have hu : ζ₀ ^ (p ^ (r₂.val - r₁.val) - 1) = 1 := Units.ext (by simpa using h2)
  have hdvd : orderOf ζ₀ ∣ p ^ (r₂.val - r₁.val) - 1 := orderOf_dvd_of_pow_eq_one hu
  rw [hord] at hdvd
  have hge : 2 ≤ p ^ (r₂.val - r₁.val) :=
    calc 2 ≤ p := hp.out.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (r₂.val - r₁.val) := Nat.pow_le_pow_right hp.out.pos (by omega)
  have hle : p ^ f.val - 1 ≤ p ^ (r₂.val - r₁.val) - 1 := Nat.le_of_dvd (by omega) hdvd
  have hlt_pow : p ^ (r₂.val - r₁.val) < p ^ f.val :=
    Nat.pow_lt_pow_right hp.out.one_lt (by omega)
  omega

/-- The `f` labelled embeddings of the Witt ring are pairwise distinct. -/
theorem wittFqEmbAt_injective (f : ℕ+) : Function.Injective (wittFqEmbAt (p := p) f) := by
  obtain ⟨α, hα⟩ := exists_frobenius_conjugates_ne (p := p) f
  intro r₁ r₂ h
  by_contra hne
  have h1 : wittFqEmbAt f r₁ (WittVector.teichmuller p α : WittFq f) =
      wittFqEmbAt f r₂ (WittVector.teichmuller p α : WittFq f) := by rw [h]
  rw [wittFqEmbAt_apply, wittFqEmbAt_apply, wittFqFrob_iterate_teichmuller,
    wittFqFrob_iterate_teichmuller] at h1
  exact hα r₁ r₂ hne (wittFqEmb_teichmuller_injective f h1).symm

/-- **Classification of the embeddings of the unramified Witt ring.** Every `ℤ_[p]`-algebra map
`WittFq f → ℂ_[p]` is one of the `f` labelled embeddings. -/
theorem exists_wittFqEmbAt_eq (f : ℕ+) (σ : WittFq (p := p) f →ₐ[ℤ_[p]] ℂ_[p]) :
    ∃ j : Fin f.val, σ = wittFqEmbAt f j := by
  classical
  by_contra hcon
  simp only [not_exists] at hcon
  let v : Option (Fin f.val) → (WittFq (p := p) f →ₐ[ℤ_[p]] ℂ_[p]) :=
    fun o => o.elim σ (wittFqEmbAt f)
  have hv : Function.Injective v := by
    rintro (_ | a) (_ | c) h
    · rfl
    · exact absurd h (hcon c)
    · exact absurd h.symm (hcon a)
    · exact congrArg some (wittFqEmbAt_injective f h)
  have hli := (linearIndependent_toLinearMap ℤ_[p] (WittFq (p := p) f) ℂ_[p]).comp v hv
  let bs := Module.finBasisOfFinrankEq ℤ_[p] (WittFq (p := p) f) (finrank_wittFq_eq f)
  let E : (WittFq (p := p) f →ₗ[ℤ_[p]] ℂ_[p]) →ₗ[ℂ_[p]] (Fin f.val → ℂ_[p]) :=
    { toFun := fun φ i => φ (bs i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hE : LinearMap.ker E = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro φ ψ h
    exact bs.ext fun i => congrFun h i
  have hcard := (hli.map' E hE).fintype_card_le_finrank
  rw [Fintype.card_option, Fintype.card_fin, Module.finrank_fin_fun] at hcard
  omega

/-- Every root of unity of order dividing `p ^ f - 1` in `ℂ_[p]` is the image of a Teichmüller
lift. -/
theorem exists_teichmuller_wittFqEmb_eq_of_pow_eq_one (f : ℕ+) {y : ℂ_[p]}
    (hy : y ^ (p ^ f.val - 1) = 1) :
    ∃ β : flatFq (p := p) f, wittFqEmb f (WittVector.teichmuller p β : WittFq f) = y := by
  classical
  have hge : 2 ≤ p ^ f.val :=
    calc 2 ≤ p := hp.out.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ f.val := Nat.pow_le_pow_right hp.out.pos f.pos
  have hq : 0 < p ^ f.val - 1 := by omega
  let g : (flatFq (p := p) f)ˣ → ℂ_[p] :=
    fun β => wittFqEmb f (WittVector.teichmuller p (β : flatFq (p := p) f) : WittFq f)
  have hg : Function.Injective g :=
    fun β β' h => Units.ext (wittFqEmb_teichmuller_injective f h)
  let S : Finset ℂ_[p] := Finset.image g Finset.univ
  have hS_card : S.card = p ^ f.val - 1 := by
    rw [Finset.card_image_of_injective _ hg, Finset.card_univ, Fintype.card_units,
      card_flatFq_eq f]
  have hS_sub : S ⊆ Polynomial.nthRootsFinset (p ^ f.val - 1) (1 : ℂ_[p]) := by
    intro z hz
    obtain ⟨β, -, rfl⟩ := Finset.mem_image.mp hz
    rw [Polynomial.mem_nthRootsFinset hq]
    show (wittFqEmb f (WittVector.teichmuller p (β : flatFq (p := p) f) : WittFq f)) ^
      (p ^ f.val - 1) = 1
    rw [← map_pow, ← map_pow]
    have hβ : (β : flatFq (p := p) f) ^ (p ^ f.val - 1) = 1 := by
      have h1 := FiniteField.pow_card_sub_one_eq_one (β : flatFq (p := p) f) β.ne_zero
      rw [card_flatFq_eq f] at h1
      exact h1
    rw [hβ, map_one, map_one]
  have hle : (Polynomial.nthRootsFinset (p ^ f.val - 1) (1 : ℂ_[p])).card ≤ S.card := by
    rw [hS_card]
    unfold Polynomial.nthRootsFinset
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  have hEq := Finset.eq_of_subset_of_card_le hS_sub hle
  have hyS : y ∈ S := by
    rw [hEq, Polynomial.mem_nthRootsFinset hq]
    exact hy
  obtain ⟨β, -, hβ⟩ := Finset.mem_image.mp hyS
  exact ⟨β, hβ⟩

/-! ## The Witt ring inside a coefficient ring -/

/-- The image of the Witt ring in `ℂ_[p]` consists of algebraic elements. -/
theorem wittFqEmb_mem_range (f : ℕ+) (w : WittFq (p := p) f) :
    wittFqEmb f w ∈ (algebraMap (PadicAlgCl p) ℂ_[p]).range := by
  apply IsAbsIntegrallyClosed.mem_range_of_isIntegralElem
  have hw : IsIntegral ℤ_[p] w := Algebra.IsIntegral.isIntegral w
  have h1 : IsIntegral ℤ_[p] (wittFqEmb f w) := hw.map (wittFqEmb f)
  exact h1.tower_top

/-- The inclusion of the algebraic closure into its completion, as a `ℤ_[p]`-algebra map. -/
def algClToCp (p : ℕ) [ThePrime p] : PadicAlgCl p →ₐ[ℤ_[p]] ℂ_[p] :=
  IsScalarTower.toAlgHom ℤ_[p] (PadicAlgCl p) ℂ_[p]

theorem algClToCp_injective : Function.Injective (algClToCp p) :=
  (algebraMap (PadicAlgCl p) ℂ_[p]).injective

/-- The embedding of the Witt ring into the algebraic closure of `ℚ_[p]`. -/
def wittFqToAlgCl (f : ℕ+) : WittFq (p := p) f →ₐ[ℤ_[p]] PadicAlgCl p :=
  ((AlgEquiv.ofInjective (algClToCp p) algClToCp_injective).symm :
      (algClToCp p).range →ₐ[ℤ_[p]] PadicAlgCl p).comp
    ((wittFqEmb f).codRestrict (algClToCp p).range (fun w => by
      obtain ⟨x, hx⟩ := wittFqEmb_mem_range f w
      exact ⟨x, hx⟩))

theorem algebraMap_wittFqToAlgCl (f : ℕ+) (w : WittFq (p := p) f) :
    algebraMap (PadicAlgCl p) ℂ_[p] (wittFqToAlgCl f w) = wittFqEmb f w := by
  have h := (AlgEquiv.ofInjective (algClToCp p) algClToCp_injective).apply_symm_apply
    ((wittFqEmb f).codRestrict (algClToCp p).range (fun w => by
      obtain ⟨x, hx⟩ := wittFqEmb_mem_range f w
      exact ⟨x, hx⟩) w)
  exact congrArg Subtype.val h

theorem norm_wittFqToAlgCl_le_one (f : ℕ+) (w : WittFq (p := p) f) :
    ‖wittFqToAlgCl f w‖ ≤ 1 := by
  rw [← norm_algebraMap' ℂ_[p] (wittFqToAlgCl f w), algebraMap_wittFqToAlgCl]
  exact norm_wittFqEmb_le_one f w

/-- **Coefficient enlargement.** Every coefficient ring is contained in one that receives the
unramified Witt ring of degree `f`, compatibly with the embeddings into `ℂ_[p]`. -/
theorem exists_coeffRing_ge_and_wittFq_algHom (O : CoeffRing p) (f : ℕ+) :
    ∃ (O' : CoeffRing p) (_hle : O ≤ O') (ιW : WittFq (p := p) f →ₐ[ℤ_[p]] (O' : Type)),
      ∀ w : WittFq (p := p) f, ((ιW w : (O' : Type)) : PadicAlgCl p) = wittFqToAlgCl f w := by
  classical
  have : Nonempty (CoeffRing p) := ⟨O⟩
  obtain ⟨S, hS⟩ := (Module.Finite.fg_top : (⊤ : Submodule ℤ_[p] (WittFq (p := p) f)).FG)
  have hev : ∀ᶠ O' : CoeffRing p in Filter.atTop,
      O ≤ O' ∧ ∀ w ∈ S, wittFqToAlgCl f w ∈ O'.val :=
    (Filter.eventually_ge_atTop O).and
      ((Filter.eventually_all_finset S).mpr fun w _ =>
        CoeffRing.eventually_mem (norm_wittFqToAlgCl_le_one f w))
  obtain ⟨O', hle, hmem⟩ := hev.exists
  have hall : ∀ w : WittFq (p := p) f, wittFqToAlgCl f w ∈ O'.val := by
    intro w
    have hw : w ∈ Submodule.span ℤ_[p] (S : Set (WittFq (p := p) f)) := by
      rw [hS]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · intro x hx
      exact hmem x hx
    · rw [map_zero]
      exact O'.val.zero_mem
    · intro x y _ _ hx hy
      rw [map_add]
      exact O'.val.add_mem hx hy
    · intro c x _ hx
      rw [map_smul]
      exact O'.val.smul_mem hx c
  exact ⟨O', hle, (wittFqToAlgCl f).codRestrict O'.val hall, fun w => rfl⟩

/-! ## The endpoint without the coefficient hypotheses -/

open scoped Classical in
/-- **The zero-allowance endpoint, reduced to the prescribed-lattice data.** Under the
hypotheses of the small-weight case (`2 b < ℓ`, unramified base of residue degree `f` whose
residue stabilizer is the image of `Γ`), assume that the sign of every embedding `g` of the
coefficient ring `O` is read from the value `g ζ` at an element `ζ` of `O` with
`ζ ^ (ℓ ^ f - 1) = 1`. Then `UnramFLPrescribedLatticeData` for the residue field `flatFq f`
implies that the dual defect vanishes. No coefficient enlargement, labelled sign family or
categorical comparison field is assumed. -/
theorem dualDefect_eq_zero_of_prescribedLatticeData_of_letterRoot
    {ℓ : ℕ} [ThePrime ℓ] [Γ : GroupOverGp ℓ] [TopologicalSpace Γ]
    {O : CoeffRing ℓ} {L : GalLattice O Γ}
    {Q m h μ G b δ η W : ℕ}
    {th : (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → Prop} {ε : (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → ℤˣ}
    {U U' : (O →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) → Finset ℤ}
    (h_sizes : ShadowCrystallineSizes Q m h G b δ η W)
    (h_seven : 7 ≤ ℓ)
    (h_open : Topology.IsOpenEmbedding Γ.overGp.toGp)
    (hL : InClass ⊤ ⊥ U' L)
    (hU : ∀ g : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ], ShadowFitsWindows η (-ε g) ((if th g then b else G) + δ) W (U g))
    (hU' : ∀ g : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ], ShadowFitsWindows η (ε g) ((if th g then b else G) + δ) W (U' g))
    (h_jumps : ShadowHasFewLowJumps L h μ η U U' ∨
      ∀ g : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ], U' g ⊆ Finset.Icc (-η : ℤ) 0)
    (h_loss : 2 * b < ℓ)
    (f : ℕ+) (hperf : Function.Surjective (frobenius (flatFq (p := ℓ) f) ℓ))
    (hfix : ∀ (g : Γ) (a : flatFq (p := ℓ) f),
      toGp g • (flatFq (p := ℓ) f).subtype a = (flatFq (p := ℓ) f).subtype a)
    (hψ_K0 : ∀ g : Gp ℓ,
      (∀ a : flatFq (p := ℓ) f,
        g • (flatFq (p := ℓ) f).subtype a = (flatFq (p := ℓ) f).subtype a) →
      g ∈ Set.range (toGp : Γ → Gp ℓ))
    (data : UnramFLPrescribedLatticeData ℓ Γ (flatFq (p := ℓ) f) hperf
      (flatFq (p := ℓ) f).subtype hfix)
    (ζ : (O : Type)) (hζ : ζ ^ (ℓ ^ f.val - 1) = 1) (s : ℂ_[ℓ] → ℤˣ)
    (hs : ∀ g : O →ₐ[ℤ_[ℓ]] ℂ_[ℓ], ε g = s (g ζ)) :
    dualDefect (InClass ⊤ ⊥ U) L = 0 := by
  -- the Witt embedding is fixed by `Γ`
  have hfix_witt : ∀ (g : Γ) (w : WittFq (p := ℓ) f),
      toGp g • wittFqEmb f w = wittFqEmb f w := by
    intro g w
    have hw : toGp g • algebraMap (WittFq (p := ℓ) f) Ainf w =
        algebraMap (WittFq (p := ℓ) f) Ainf w := by
      ext j
      exact hfix g (w.coeff j)
    change ((toGp g • theta (algebraMap (WittFq (p := ℓ) f) Ainf w) : OC) : ℂ_[ℓ]) = _
    rw [← theta_smul, hw]
    rfl
  -- the coefficient enlargement
  obtain ⟨O', hle, ιW, hιW⟩ := exists_coeffRing_ge_and_wittFq_algHom (p := ℓ) O f
  -- the letter root is a Teichmüller lift
  have hζ' : (algebraMap (PadicAlgCl ℓ) ℂ_[ℓ] (ζ : PadicAlgCl ℓ)) ^ (ℓ ^ f.val - 1) = 1 := by
    rw [← map_pow]
    have h1 := congrArg (fun x : (O : Type) => (x : PadicAlgCl ℓ)) hζ
    have h2 : ((ζ : PadicAlgCl ℓ)) ^ (ℓ ^ f.val - 1) = 1 := h1
    rw [h2, map_one]
  obtain ⟨β, hβ⟩ := exists_teichmuller_wittFqEmb_eq_of_pow_eq_one (p := ℓ) f hζ'
  have hroot : ιW (WittVector.teichmuller ℓ β : WittFq (p := ℓ) f) =
      Subalgebra.inclusion hle ζ := by
    apply Subtype.ext
    apply (algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]).injective
    rw [hιW, algebraMap_wittFqToAlgCl, hβ]
    rfl
  refine dualDefect_eq_zero_of_unramFLComparisonData_wittFq h_sizes h_seven h_open hL hU hU'
    h_jumps h_loss hperf (flatFq (p := ℓ) f).subtype hfix hψ_K0
    (data.toComparisonData (by omega) hψ_K0) hle ιW.toRingHom f hfix_witt ιW
    (fun j => s (wittFqEmbAt f j (WittVector.teichmuller ℓ β : WittFq (p := ℓ) f))) ?_
  intro γ'
  obtain ⟨j, hj⟩ := exists_wittFqEmbAt_eq (p := ℓ) f (γ'.comp ιW)
  refine ⟨j, hj, ?_⟩
  rw [hs]
  congr 1
  rw [← hj]
  change γ' (Subalgebra.inclusion hle ζ) = γ' (ιW (WittVector.teichmuller ℓ β))
  rw [hroot]

end New.Congruences.FontaineLaffaille
