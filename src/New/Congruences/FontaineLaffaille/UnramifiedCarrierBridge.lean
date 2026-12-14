/-
Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
-/
import New.Congruences.FontaineLaffaille.O4UnramifiedComparison
import New.Congruences.FontaineLaffaille.O3UnramifiedRealization

/-!
# From the fixed ring of `B_max` to Witt vectors of the residue field

The crystalline comparison for an unramified group `Γ` produces Fontaine–Laffaille modules over
the ring of integers `𝒪_{K₀}` of the fixed field of `B_max`, with realizations in `A_cris` as an
`𝒪_{K₀}`-algebra. The comparison theorems for finite Fontaine–Laffaille modules are stated over
the Witt vectors `W(k)` of a finite field `k` embedded in the tilt, with `A_cris` a `W(k)`-algebra.
When the stabilizer of `k` is the image of `Γ` the two coefficient rings are identified by
`wittEquivBmaxFixedInt`. This file transports modules, realizations and bases along that
identification, and records the rescaling of a lattice in `ℚ_p ⊗ T` into a position that contains
`T`.

* `FLModule.restrictO4ToO3`: the `W(k)`-module underlying an `𝒪_{K₀}`-module.
* `TcrisHom.acrisUnramOfWittEquiv`: the `ℤ_p`-linear identification of the two realizations, and
  its Galois equivariance `TcrisHom.acrisUnramOfWittEquiv_galAction`.
* `FLModule.restrictO4ToO3Basis`: a basis over `𝒪_{K₀}` is a basis over `W(k)`.
* `rationalRep_smul_Qp`, `rationalRep_latticeEmbedV`: the rational representation is
  `ℚ_p`-linear and extends the integral one.
* `prescribedLattice_rescaled_initialComparison`, `rescaleInitialSubmoduleEquiv`: a lattice `L₀`
  of full rank in `ℚ_p ⊗ T` has a rescaling `p^{-b} L₀` that contains `T` with
  `p^n (p^{-b} L₀) ⊆ T`.
-/

noncomputable section

set_option maxHeartbeats 400000

namespace New.Congruences.FontaineLaffaille

open New New.Period New.Lift New.Variety TensorProduct

/-! ## The rational representation -/

section Rational

variable {p : ℕ} [hp : ThePrime p] {Γ : Type*} [Group Γ]
  {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]

/-- The rational representation commutes with scalars of `ℚ_p`. -/
lemma rationalRep_smul_Qp (ρ : Representation ℤ_[p] Γ L) (g : Γ) (c : ℚ_[p])
    (v : ℚ_[p] ⊗[ℤ_[p]] L) :
    rationalRep (p := p) ρ g (c • v) = c • rationalRep (p := p) ρ g v := by
  induction v using TensorProduct.inductionOn with
  | tmul q ℓ => rfl
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]

/-- The rational representation extends the integral one. -/
lemma rationalRep_latticeEmbedV (ρ : Representation ℤ_[p] Γ L) (g : Γ) (ℓ : L) :
    rationalRep (p := p) ρ g (latticeEmbedV (p := p) ℓ) = latticeEmbedV (p := p) (ρ g ℓ) :=
  rfl

end Rational

/-! ## Rescaling a full lattice -/

/-- A finite-index sublattice containing `p^n L₀` is exactly the preimage of its image in
`L₀ / p^n L₀`. -/
theorem mem_submodule_iff_quotient_mk_mem_map_of_pow_le
    {p : ℕ} [ThePrime p] {L₀ : Type*} [AddCommGroup L₀] [Module ℤ_[p] L₀]
    (L : Submodule ℤ_[p] L₀) (n : ℕ)
    (hpn : ∀ x : L₀, ((p : ℤ_[p]) ^ n) • x ∈ L) (x : L₀) :
    let J := Ideal.span {(p : ℤ_[p]) ^ n} • (⊤ : Submodule ℤ_[p] L₀)
    let q := Submodule.mkQ J
    x ∈ L ↔ q x ∈ Submodule.map q L := by
  intro J q
  have hJL : J ≤ L := by
    rw [Submodule.smul_le]
    intro a ha y _
    rcases Ideal.mem_span_singleton.mp ha with ⟨c, rfl⟩
    rw [mul_comm, mul_smul]
    exact L.smul_mem c (hpn y)
  constructor
  · intro hx
    exact ⟨x, hx, rfl⟩
  · rintro ⟨y, hy, hq⟩
    have hdiff : y - x ∈ J := (Submodule.Quotient.eq J).mp hq
    have hxEq : x = y - (y - x) := by abel
    rw [hxEq]
    exact L.sub_mem hy (hJL hdiff)

/-- The comparison of a lattice `L₀` of full rank in `ℚ_p ⊗ L` with the lattice `L`. A basis of
`L₀` of the cardinality of a basis of `L` gives a rescaling `L₀' = p^{-b} L₀`, the image `Lsub`
of `L` inside it, the canonical equivalence `L ≃ Lsub`, and an exponent `n` with
`p^n L₀' ⊆ Lsub`. -/
theorem prescribedLattice_rescaled_initialComparison
    {p : ℕ} [hp : ThePrime p]
    {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℤ_[p] L)
    (L₀ : Submodule ℤ_[p] (TensorProduct ℤ_[p] ℚ_[p] L))
    {d : ℕ} (hd : d = Fintype.card ι)
    (b₀ : Module.Basis (Fin d) ℤ_[p] L₀) :
    ∃ (bscale n : ℕ) (L₀' : Submodule ℤ_[p] (TensorProduct ℤ_[p] ℚ_[p] L)),
      L₀' = L₀.map
        ((LinearMap.lsmul ℚ_[p] (TensorProduct ℤ_[p] ℚ_[p] L)
          (((p : ℚ_[p]) ^ bscale)⁻¹)).restrictScalars ℤ_[p]) ∧
      ∃ (Lsub : Submodule ℤ_[p] L₀'),
        Lsub = (LinearMap.range (latticeEmbedV (p := p) (L := L))).comap L₀'.subtype ∧
        ∃ (e : L ≃ₗ[ℤ_[p]] Lsub),
          (∀ x : L₀', ((p : ℤ_[p]) ^ n) • x ∈ Lsub) ∧
          (∀ ℓ : L, (e ℓ).1.1 = latticeEmbedV (p := p) ℓ) := by
  let L_in_V : Submodule ℤ_[p] (TensorProduct ℤ_[p] ℚ_[p] L) :=
    LinearMap.range (latticeEmbedV (p := p) (L := L))
  have hfg₀ : L₀.FG := by
    have hfin : Module.Finite ℤ_[p] L₀ := Module.Finite.of_basis b₀
    simpa using (Module.Finite.fg_top (R := ℤ_[p]) (M := L₀)).map L₀.subtype
  have hfg_L : L_in_V.FG := by
    rw [show L_in_V = Submodule.map (latticeEmbedV (p := p) (L := L)) ⊤ from
      LinearMap.range_eq_map _]
    exact (Module.Finite.of_basis b).fg_top.map (latticeEmbedV (p := p) (L := L))
  have hfull₀ : ∀ v : TensorProduct ℤ_[p] ℚ_[p] L, ∃ k : ℕ, ((p : ℚ_[p]) ^ k) • v ∈ L₀ :=
    full_lattice_of_basis_card_eq (p := p) b L₀ hd b₀
  have hfull_L : ∀ v : TensorProduct ℤ_[p] ℚ_[p] L,
      ∃ k : ℕ, ((p : ℚ_[p]) ^ k) • v ∈ L_in_V := by
    let bQ := b.baseChange ℚ_[p]
    intro v
    choose k z hkz using fun i : ι =>
      FilteredPhiModule.exists_pow_p_mul_mem_zp (p := p) (bQ.repr v i)
    let K : ℕ := Finset.univ.sup k
    refine ⟨K, ∑ i : ι, ((p : ℤ_[p]) ^ (K - k i) * z i) • b i, ?_⟩
    change (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]]
        (∑ i : ι, ((p : ℤ_[p]) ^ (K - k i) * z i) • b i) =
      ((p : ℚ_[p]) ^ K) • v
    conv_rhs => rw [← bQ.sum_repr v, Finset.smul_sum]
    rw [TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hle : k i ≤ K := Finset.le_sup (f := k) (Finset.mem_univ i)
    rw [TensorProduct.tmul_smul, ← algebraMap_smul ℚ_[p], Module.Basis.baseChange_apply,
      TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul, mul_one, mul_one]
    congr 1
    calc algebraMap ℤ_[p] ℚ_[p] ((p : ℤ_[p]) ^ (K - k i) * z i)
        = (p : ℚ_[p]) ^ (K - k i) * algebraMap ℤ_[p] ℚ_[p] (z i) := by
          rw [map_mul, map_pow, map_natCast]
      _ = (p : ℚ_[p]) ^ (K - k i) * ((p : ℚ_[p]) ^ (k i) * bQ.repr v i) := by
          rw [← hkz i]
      _ = (p : ℚ_[p]) ^ K * bQ.repr v i := by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
  obtain ⟨bscale, n, hpn_le, hL_le⟩ :=
    exists_rescaled_lattice_sandwich (p := p) L₀ L_in_V hfg₀ hfg_L hfull₀ hfull_L
  let L₀' : Submodule ℤ_[p] (TensorProduct ℤ_[p] ℚ_[p] L) :=
    L₀.map ((LinearMap.lsmul ℚ_[p] (TensorProduct ℤ_[p] ℚ_[p] L)
      (((p : ℚ_[p]) ^ bscale)⁻¹)).restrictScalars ℤ_[p])
  let Lsub : Submodule ℤ_[p] L₀' := L_in_V.comap L₀'.subtype
  have hpn : ∀ x : L₀', ((p : ℤ_[p]) ^ n) • x ∈ Lsub := by
    intro x
    change L₀'.subtype (((p : ℤ_[p]) ^ n) • x) ∈ L_in_V
    exact hpn_le (Submodule.smul_mem_smul (Ideal.subset_span rfl) x.2)
  let eLsub : L ≃ₗ[ℤ_[p]] Lsub :=
    LinearEquiv.ofBijective
      ({ toFun := fun ℓ => ⟨⟨latticeEmbedV (p := p) ℓ, hL_le ⟨ℓ, rfl⟩⟩, ⟨ℓ, rfl⟩⟩
         map_add' := fun ℓ₁ ℓ₂ => Subtype.ext (Subtype.ext (map_add _ ℓ₁ ℓ₂))
         map_smul' := fun c ℓ =>
           Subtype.ext (Subtype.ext (map_smul _ c ℓ)) } :
        L →ₗ[ℤ_[p]] Lsub)
      ⟨fun ℓ₁ ℓ₂ h => latticeEmbedV_inj (p := p) b
          (congrArg (fun z : Lsub => z.1.1) h),
       fun ⟨⟨_, _⟩, ⟨ℓ, hℓ⟩⟩ => ⟨ℓ, Subtype.ext (Subtype.ext hℓ)⟩⟩
  refine ⟨bscale, n, L₀', rfl, Lsub, rfl, eLsub, hpn, ?_⟩
  intro ℓ
  rfl

/-- The rescaling `x ↦ p^{-b} x` as a linear equivalence from a lattice onto its rescaling. -/
def rescaleInitialSubmoduleEquiv
    {p : ℕ} [hp : ThePrime p]
    {V : Type*} [AddCommGroup V] [Module ℚ_[p] V] [Module ℤ_[p] V]
      [IsScalarTower ℤ_[p] ℚ_[p] V]
    (L₀ : Submodule ℤ_[p] V) (bscale : ℕ) :
    L₀ ≃ₗ[ℤ_[p]]
      L₀.map ((LinearMap.lsmul ℚ_[p] V (((p : ℚ_[p]) ^ bscale)⁻¹)).restrictScalars ℤ_[p]) where
  toFun x := ⟨(((p : ℚ_[p]) ^ bscale)⁻¹) • x.1, ⟨x.1, x.2, rfl⟩⟩
  invFun y := ⟨((p : ℚ_[p]) ^ bscale) • y.1, by
    rcases y.2 with ⟨x, hx, hxy⟩
    have hxy' : (((p : ℚ_[p]) ^ bscale)⁻¹) • x = y.1 := by
      change (((p : ℚ_[p]) ^ bscale)⁻¹) • x = y.1 at hxy
      exact hxy
    change ((p : ℚ_[p]) ^ bscale) • y.1 ∈ L₀
    rw [← hxy', smul_smul, mul_inv_cancel₀ (pow_ne_zero bscale
      (Nat.cast_ne_zero.mpr hp.out.ne_zero)), one_smul]
    exact hx⟩
  left_inv x := by
    apply Subtype.ext
    change ((p : ℚ_[p]) ^ bscale) •
      (((p : ℚ_[p]) ^ bscale)⁻¹ • x.1) = x.1
    rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero bscale
      (Nat.cast_ne_zero.mpr hp.out.ne_zero)), one_smul]
  right_inv y := by
    apply Subtype.ext
    change (((p : ℚ_[p]) ^ bscale)⁻¹) •
      (((p : ℚ_[p]) ^ bscale) • y.1) = y.1
    rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero bscale
      (Nat.cast_ne_zero.mpr hp.out.ne_zero)), one_smul]
  map_add' x y := by
    apply Subtype.ext
    change (((p : ℚ_[p]) ^ bscale)⁻¹) • (x.1 + y.1) =
      (((p : ℚ_[p]) ^ bscale)⁻¹) • x.1 + (((p : ℚ_[p]) ^ bscale)⁻¹) • y.1
    rw [smul_add]
  map_smul' c x := by
    apply Subtype.ext
    change (((p : ℚ_[p]) ^ bscale)⁻¹) • (c • x.1) =
      c • (((p : ℚ_[p]) ^ bscale)⁻¹ • x.1)
    rw [smul_comm]

lemma rescaleInitialSubmoduleEquiv_symm_coe
    {p : ℕ} [hp : ThePrime p]
    {V : Type*} [AddCommGroup V] [Module ℚ_[p] V] [Module ℤ_[p] V]
      [IsScalarTower ℤ_[p] ℚ_[p] V]
    (L₀ : Submodule ℤ_[p] V) (bscale : ℕ)
    (y : L₀.map ((LinearMap.lsmul ℚ_[p] V (((p : ℚ_[p]) ^ bscale)⁻¹)).restrictScalars ℤ_[p])) :
    ((rescaleInitialSubmoduleEquiv (p := p) L₀ bscale).symm y).1 =
      ((p : ℚ_[p]) ^ bscale) • y.1 := rfl

/-! ## Witt coefficients -/

section WittCoefficients

variable {p : ℕ} [hp : ThePrime p] {k : Type*} [Field k] [CharP k p] [Fintype k]
  {Γ : Type*} [Group Γ] [OverGp Γ p]
  (ι : k →+* OFlat (p := p))
  (hfix : ∀ (g : Γ) (a : k), toGp g • ι a = ι a)
  (hψ_K0 : ∀ g : Gp p, (∀ a : k, g • ι a = ι a) →
    g ∈ Set.range (OverGp.toGp (Γ := Γ) (p := p)))
  (M : FLModule (BmaxFixedInt (p := p) Γ) (BmaxFixedInt.frobHom (p := p) Γ) p)

private abbrev asAcrisO4 (x : (AcrisPeriodTargetUnram (p := p) Γ).Carrier) : Acris (p := p) := x

/-- The `W(k)`-module underlying a Fontaine–Laffaille module over `𝒪_{K₀}`. -/
abbrev FLModule.restrictO4ToO3 : FLModule (WittVector p k) (wittFrob p k) p :=
  M.restrictScalars (wittEquivBmaxFixedInt (p := p) ι hfix hψ_K0).toRingHom
    (fun w => (wittEquivBmaxFixedInt_frob (p := p) ι hfix hψ_K0 w).symm)
    (BmaxFixedInt.frobEquiv (p := p) Γ).surjective

/-- Saturation of the filtration over `𝒪_{K₀}` gives `p`-saturation over `W(k)`. -/
theorem FLModule.restrictO4ToO3_sat_p_of_isSaturated
    (hsatO : M.toFilteredModule.IsSaturated) :
    ∀ (i : ℕ) (x : (M.restrictO4ToO3 ι hfix hψ_K0).Carrier),
      (p : WittVector p k) • x ∈ (M.restrictO4ToO3 ι hfix hψ_K0).fil i →
        x ∈ (M.restrictO4ToO3 ι hfix hψ_K0).fil i := by
  intro i x hx
  let e := wittEquivBmaxFixedInt (p := p) ι hfix hψ_K0
  let xM : M.Carrier := x
  have hpO : (p : BmaxFixedInt (p := p) Γ) ≠ 0 := by
    have hpZ : (p : ℤ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    have hinj : Function.Injective
        (algebraMap ℤ_[p] (BmaxFixedInt (p := p) Γ)) :=
      FaithfulSMul.algebraMap_injective ℤ_[p] (BmaxFixedInt (p := p) Γ)
    intro h
    apply hpZ
    apply hinj
    simpa using h
  have hpmap : e (p : WittVector p k) = (p : BmaxFixedInt (p := p) Γ) := by
    simp [e]
  have hxO : (p : BmaxFixedInt (p := p) Γ) • xM ∈ M.fil i := by
    change e (p : WittVector p k) • xM ∈ M.fil i at hx
    rw [hpmap] at hx
    exact hx
  exact hsatO i (p : BmaxFixedInt (p := p) Γ) xM hpO hxO

/-- A basis over `𝒪_{K₀}` is a basis over `W(k)`. -/
def FLModule.restrictO4ToO3Basis {ιb : Type*}
    (b : Module.Basis ιb (BmaxFixedInt (p := p) Γ) M.Carrier) :
    Module.Basis ιb (WittVector p k) (M.restrictO4ToO3 ι hfix hψ_K0).Carrier :=
  letI : Module (WittVector p k) M.Carrier := (M.restrictO4ToO3 ι hfix hψ_K0).module
  b.mapCoeffs (wittEquivBmaxFixedInt (p := p) ι hfix hψ_K0).symm (fun c x => by
    change (wittEquivBmaxFixedInt (p := p) ι hfix hψ_K0)
      ((wittEquivBmaxFixedInt (p := p) ι hfix hψ_K0).symm c) • x = c • x
    rw [RingEquiv.apply_symm_apply])

/-- A realization over `𝒪_{K₀}` as a realization over `W(k)`. -/
def TcrisHom.toAcrisUnramOfWitt (t : TcrisHom M (AcrisPeriodTargetUnram (p := p) Γ)) :
    TcrisHom (M.restrictO4ToO3 ι hfix hψ_K0)
      (AcrisUnramTarget (p := p) ι (toGp (Γ := Γ)) hfix) where
  toLinearMap :=
    { toFun := fun x : M.Carrier => t.toLinearMap x
      map_add' := fun (x y : M.Carrier) => map_add t.toLinearMap x y
      map_smul' := fun (w : WittVector p k) (x : M.Carrier) => by
        have h := t.toLinearMap.map_smul' (wittEquivBmaxFixedInt (p := p) ι hfix hψ_K0 w) x
        change asAcrisO4 (t.toLinearMap
            (wittEquivBmaxFixedInt (p := p) ι hfix hψ_K0 w • x)) =
          Acris.ofWitt (p := p) ι w * asAcrisO4 (t.toLinearMap x)
        rw [← wittEquivBmaxFixedInt_toAcris (p := p) ι hfix hψ_K0 w]
        exact h }
  map_fil := fun r hr => by
    rintro _ ⟨x, hx, rfl⟩
    exact t.map_fil r hr ⟨x, hx, rfl⟩
  comm_divFrob := fun r hr x => t.comm_divFrob r hr ⟨x.1, x.2⟩

/-- A realization over `W(k)` as a realization over `𝒪_{K₀}`. -/
def TcrisHom.ofAcrisUnramOfWitt
    (s : TcrisHom (M.restrictO4ToO3 ι hfix hψ_K0)
      (AcrisUnramTarget (p := p) ι (toGp (Γ := Γ)) hfix)) :
    TcrisHom M (AcrisPeriodTargetUnram (p := p) Γ) where
  toLinearMap :=
    { toFun := fun x : M.Carrier => s.toLinearMap x
      map_add' := fun (x y : M.Carrier) => map_add s.toLinearMap x y
      map_smul' := fun (c : BmaxFixedInt (p := p) Γ) (x : M.Carrier) => by
        obtain ⟨w, rfl⟩ := (wittEquivBmaxFixedInt (p := p) ι hfix hψ_K0).surjective c
        have h := s.toLinearMap.map_smul' w x
        change asAcrisU (s.toLinearMap
            (wittEquivBmaxFixedInt (p := p) ι hfix hψ_K0 w • x)) =
          BmaxFixedInt.toAcris (p := p) Γ (wittEquivBmaxFixedInt (p := p) ι hfix hψ_K0 w) *
            asAcrisU (s.toLinearMap x)
        rw [wittEquivBmaxFixedInt_toAcris (p := p) ι hfix hψ_K0 w]
        exact h }
  map_fil := fun r hr => by
    rintro _ ⟨x, hx, rfl⟩
    exact s.map_fil r hr ⟨x, hx, rfl⟩
  comm_divFrob := fun r hr x => s.comm_divFrob r hr ⟨x.1, x.2⟩

/-- **The realizations over `𝒪_{K₀}` and over `W(k)` agree**, `ℤ_p`-linearly. -/
def TcrisHom.acrisUnramOfWittEquiv :
    TcrisHom M (AcrisPeriodTargetUnram (p := p) Γ) ≃ₗ[ℤ_[p]]
      TcrisHom (M.restrictO4ToO3 ι hfix hψ_K0)
        (AcrisUnramTarget (p := p) ι (toGp (Γ := Γ)) hfix) where
  toFun := TcrisHom.toAcrisUnramOfWitt ι hfix hψ_K0 M
  invFun := TcrisHom.ofAcrisUnramOfWitt ι hfix hψ_K0 M
  left_inv _ := TcrisHom.ext fun _ => rfl
  right_inv _ := TcrisHom.ext fun _ => rfl
  map_add' _ _ := TcrisHom.ext fun _ => rfl
  map_smul' c t := TcrisHom.ext fun x => by
    change BmaxFixedInt.toAcris (p := p) Γ
        (algebraMap ℤ_[p] (BmaxFixedInt (p := p) Γ) c) *
        asAcrisO4 (p := p) (Γ := Γ) (t.toLinearMap x) =
      c • asAcrisO4 (p := p) (Γ := Γ) (t.toLinearMap x)
    rw [Algebra.smul_def]
    congr 1
    change (algebraMap (BmaxFixedInt (p := p) Γ) (Acris (p := p)))
        ((algebraMap ℤ_[p] (BmaxFixedInt (p := p) Γ)) c) =
      (algebraMap ℤ_[p] (Acris (p := p))) c
    exact (IsScalarTower.algebraMap_apply ℤ_[p]
      (BmaxFixedInt (p := p) Γ) (Acris (p := p)) c).symm

/-- **The identification of realizations is Galois equivariant.** -/
theorem TcrisHom.acrisUnramOfWittEquiv_galAction (g : Γ)
    (t : TcrisHom M (AcrisPeriodTargetUnram (p := p) Γ)) :
    TcrisHom.acrisUnramOfWittEquiv ι hfix hψ_K0 M
        (TcrisHom.galAction M (AcrisPeriodTargetUnram (p := p) Γ) g t) =
      TcrisHom.galAction (M.restrictO4ToO3 ι hfix hψ_K0)
        (AcrisUnramTarget (p := p) ι (toGp (Γ := Γ)) hfix) g
        (TcrisHom.acrisUnramOfWittEquiv ι hfix hψ_K0 M t) :=
  TcrisHom.ext fun _ => rfl

end WittCoefficients

end New.Congruences.FontaineLaffaille
