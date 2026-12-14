/-
Copyright (c) 2026 Park Junhu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Park Junhu
-/
import Lib.PadicComparison.Crystalline.DividedPowerEnvelope
import Lib.PadicHodge.PeriodRings.CrystallineRings

/-!
# The Crystalline Period Ring `A_cris`

Constructs Fontaine's crystalline period ring `A_cris` as the `p`-adic completion of
the divided-power envelope of `A_inf` along `ker θ = (ξ)`, using the construction
`New.Variety.Envelope` (`Lib.PadicComparison.Crystalline.DividedPowerEnvelope`):

1. `AcrisObj`: `New.Variety.Envelope ℤ_[p] ({New.Period.xi} : Set New.Period.Ainf)` (a
   `p`-torsion-free, `p`-adically complete `ℤ_[p]`-algebra).
2. `Acris.ofAinf`: the canonical `ℤ_[p]`-algebra map `Ainf →ₐ[ℤ_[p]] Acris`.
3. `Acris.act`: the `FrobGal` action (both Frobenius `φ` and `Gp p`-action) lifted
   uniquely via `Envelope.existsUnique_lift` from `New.Period.smul_xi_mem_span`.
4. `Acris.toAmax`: the canonical `ℤ_[p]`-algebra map `Acris →ₐ[ℤ_[p]] Amax` lifted
   uniquely via `Envelope.existsUnique_lift` from `p * Amax.xiDivP = xi`.
5. `Acris.toBPlus` and `Acris.toBdRPlus`: the resulting maps into `BPlus` and `BdRPlus`,
   inducing the Hodge filtration `Acris.fil r` on `A_cris`.
-/

noncomputable section

namespace New.Congruences.FontaineLaffaille

open New New.Period New.Variety Ideal Submodule

variable {p : ℕ} [hp : ThePrime p]

/-- Fontaine's crystalline period ring `A_cris`, constructed as the `p`-adic completion of the
divided-power envelope of `A_inf` along `{ξ} = ker θ`. -/
abbrev AcrisObj : CrysTest ℤ_[p] :=
  Envelope ℤ_[p] ({xi (p := p)} : Set Ainf)

/-- Underlying ring of `A_cris`. -/
abbrev Acris : Type := (AcrisObj (p := p)).obj

/-- Canonical `ℤ_[p]`-algebra map `A_inf → A_cris`. -/
def Acris.ofAinf : Ainf →ₐ[ℤ_[p]] Acris :=
  IsScalarTower.toAlgHom ℤ_[p] Ainf (Acris (p := p))

/-- `ξ` lies in the divided-power ideal `pdIdeal Acris`. -/
lemma Acris.ofAinf_xi_mem_pdIdeal : Acris.ofAinf (xi (p := p)) ∈ pdIdeal (Acris (p := p)) :=
  Envelope.algebraMap_mem_pdIdeal ℤ_[p] ({xi (p := p)} : Set Ainf) rfl

/-- `p` lies in the divided-power ideal `pdIdeal Acris`. -/
lemma Acris.p_mem_pdIdeal : (p : Acris (p := p)) ∈ pdIdeal (Acris (p := p)) :=
  (AcrisObj (p := p)).property.p_mem_pdIdeal

/-- For every `m : FrobGal`, `ofAinf (m • xi)` lies in `pdIdeal Acris`. -/
lemma Acris.ofAinf_smul_xi_mem_pdIdeal (m : FrobGal (p := p)) :
    Acris.ofAinf (m • xi (p := p)) ∈ pdIdeal (Acris (p := p)) := by
  have hspan : m • xi (p := p) ∈ Ideal.span {(p : Ainf), xi} := smul_xi_mem_span m
  have hle : Ideal.span {(p : Ainf), xi} ≤ (pdIdeal (Acris (p := p))).comap Acris.ofAinf := by
    rw [Ideal.span_le]
    rintro x (rfl | rfl)
    · simpa [Ideal.mem_comap] using Acris.p_mem_pdIdeal (p := p)
    · exact Acris.ofAinf_xi_mem_pdIdeal (p := p)
  exact hle hspan

/-- Unique `FrobGal` endomorphism of `A_cris` lifting the `FrobGal` action on `A_inf`
(simultaneously supplying Frobenius `φ` and the `Gp p`-action on `A_cris`). -/
def Acris.act (m : FrobGal (p := p)) : Acris (p := p) →ₐ[ℤ_[p]] Acris (p := p) :=
  let h : Ainf →ₐ[ℤ_[p]] Acris (p := p) :=
    Acris.ofAinf.comp (MulSemiringAction.toAlgHom ℤ_[p] Ainf m)
  have hJ : ∀ x ∈ ({xi (p := p)} : Set Ainf), h x ∈ pdIdeal (Acris (p := p)) := by
    rintro _ rfl
    exact Acris.ofAinf_smul_xi_mem_pdIdeal m
  (Envelope.existsUnique_lift ℤ_[p] ({xi (p := p)} : Set Ainf) h hJ).choose.hom.hom

lemma Acris.act_ofAinf (m : FrobGal (p := p)) (a : Ainf) :
    Acris.act m (Acris.ofAinf a) = Acris.ofAinf (m • a) := by
  let h : Ainf →ₐ[ℤ_[p]] Acris (p := p) :=
    Acris.ofAinf.comp (MulSemiringAction.toAlgHom ℤ_[p] Ainf m)
  have hJ : ∀ x ∈ ({xi (p := p)} : Set Ainf), h x ∈ pdIdeal (Acris (p := p)) := by
    rintro _ rfl
    exact Acris.ofAinf_smul_xi_mem_pdIdeal m
  have hspec := (Envelope.existsUnique_lift ℤ_[p] ({xi (p := p)} : Set Ainf) h hJ).choose_spec.1
  exact AlgHom.congr_fun hspec a

lemma Acris.act_one : Acris.act (1 : FrobGal (p := p)) = AlgHom.id ℤ_[p] (Acris (p := p)) := by
  let h : Ainf →ₐ[ℤ_[p]] Acris (p := p) :=
    Acris.ofAinf.comp (MulSemiringAction.toAlgHom ℤ_[p] Ainf (1 : FrobGal (p := p)))
  have hJ : ∀ x ∈ ({xi (p := p)} : Set Ainf), h x ∈ pdIdeal (Acris (p := p)) := by
    rintro _ rfl
    exact Acris.ofAinf_smul_xi_mem_pdIdeal 1
  have h1 : (⟨CommAlgCat.ofHom (Acris.act (1 : FrobGal (p := p)))⟩ : AcrisObj ⟶ AcrisObj) =
      ⟨CommAlgCat.ofHom (AlgHom.id ℤ_[p] (Acris (p := p)))⟩ := by
    refine (Envelope.existsUnique_lift ℤ_[p] ({xi (p := p)} : Set Ainf) h hJ).unique ?_ ?_
    · exact AlgHom.ext fun a => Acris.act_ofAinf 1 a
    · exact AlgHom.ext fun a => by
        change Acris.ofAinf a = Acris.ofAinf ((1 : FrobGal (p := p)) • a)
        rw [one_smul]
  exact congrArg (fun f => f.hom.hom) h1

lemma Acris.act_mul (m₁ m₂ : FrobGal (p := p)) :
    Acris.act (m₁ * m₂) = (Acris.act m₁).comp (Acris.act m₂) := by
  let h : Ainf →ₐ[ℤ_[p]] Acris (p := p) :=
    Acris.ofAinf.comp (MulSemiringAction.toAlgHom ℤ_[p] Ainf (m₁ * m₂))
  have hJ : ∀ x ∈ ({xi (p := p)} : Set Ainf), h x ∈ pdIdeal (Acris (p := p)) := by
    rintro _ rfl
    exact Acris.ofAinf_smul_xi_mem_pdIdeal (m₁ * m₂)
  have h1 : (⟨CommAlgCat.ofHom (Acris.act (m₁ * m₂))⟩ : AcrisObj ⟶ AcrisObj) =
      ⟨CommAlgCat.ofHom ((Acris.act m₁).comp (Acris.act m₂))⟩ := by
    refine (Envelope.existsUnique_lift ℤ_[p] ({xi (p := p)} : Set Ainf) h hJ).unique ?_ ?_
    · exact AlgHom.ext fun a => Acris.act_ofAinf (m₁ * m₂) a
    · exact AlgHom.ext fun a => by
        change Acris.act m₁ (Acris.act m₂ (Acris.ofAinf a)) = Acris.ofAinf ((m₁ * m₂) • a)
        rw [Acris.act_ofAinf, Acris.act_ofAinf, mul_smul]
  exact congrArg (fun f => f.hom.hom) h1

/-- Frobenius endomorphism `φ : A_cris →ₐ[ℤ_[p]] A_cris`. -/
def Acris.frob : Acris (p := p) →ₐ[ℤ_[p]] Acris (p := p) :=
  Acris.act (Multiplicative.ofAdd 1, 1)

/-- Galois action of `g : Gp p` on `A_cris`. -/
def Acris.galAct (g : Gp p) : Acris (p := p) →ₐ[ℤ_[p]] Acris (p := p) :=
  Acris.act (1, g)

/-- `Amax` as an object of `CrysTest ℤ_[p]` (`p`-torsion-free and `p`-adically complete). -/
def AmaxObj : CrysTest ℤ_[p] where
  obj := CommAlgCat.of ℤ_[p] (Amax (p := p))
  property :=
    { regular := by
        intro x y hxy
        have hsub : (p : Amax (p := p)) * (x - y) = 0 := by
          simpa [smul_eq_mul, mul_sub, sub_eq_zero] using hxy
        have h0 : x - y = 0 :=
          (mem_nonZeroDivisors_iff.mp (Amax.p_mem_nonZeroDivisors (p := p))).1 (x - y) hsub
        exact sub_eq_zero.mp h0
      complete := inferInstance }

/-- Canonical `ℤ_[p]`-algebra map `A_cris →ₐ[ℤ_[p]] A_max`, using `p * xiDivP = xi`
and `p ∈ pdIdeal Amax`. -/
def Acris.toAmax : Acris (p := p) →ₐ[ℤ_[p]] Amax (p := p) :=
  let h : Ainf →ₐ[ℤ_[p]] (AmaxObj (p := p)).obj := IsScalarTower.toAlgHom ℤ_[p] Ainf (Amax (p := p))
  have hJ : ∀ x ∈ ({xi (p := p)} : Set Ainf), h x ∈ pdIdeal (AmaxObj (p := p)).obj := by
    rintro _ rfl
    have hp_pd : (p : Amax (p := p)) ∈ pdIdeal (Amax (p := p)) :=
      (AmaxObj (p := p)).property.p_mem_pdIdeal
    have hxi : h (xi (p := p)) = (p : Amax (p := p)) * Amax.xiDivP :=
      (p_mul_X (p := p)).symm
    rw [hxi]
    exact Ideal.mul_mem_right _ _ hp_pd
  (Envelope.existsUnique_lift ℤ_[p] ({xi (p := p)} : Set Ainf) h hJ).choose.hom.hom

/-- Canonical `ℤ_[p]`-algebra map `A_cris →ₐ[ℤ_[p]] BPlus`. -/
def Acris.toBPlus : Acris (p := p) →ₐ[ℤ_[p]] BPlus (p := p) :=
  (IsScalarTower.toAlgHom ℤ_[p] Amax BPlus).comp Acris.toAmax

/-- Canonical `ℤ_[p]`-algebra map `A_cris →ₐ[ℤ_[p]] BdRPlus`. -/
def Acris.toBdRPlus : Acris (p := p) →ₐ[ℤ_[p]] BdRPlus (p := p) :=
  (IsScalarTower.toAlgHom ℤ_[p] BPlus BdRPlus).comp Acris.toBPlus

/-- The Hodge filtration `Fil^r A_cris = A_cris ∩ Fil^r B_dR^+` pulled back along `toBdRPlus`. -/
def Acris.fil (r : ℕ) : Ideal (Acris (p := p)) :=
  (Ideal.span {(algebraMap Ainf BdRPlus (xi (p := p))) ^ r}).comap Acris.toBdRPlus

lemma Acris.fil_zero : Acris.fil (p := p) 0 = ⊤ := by
  simp [Acris.fil]

lemma Acris.fil_antitone : Antitone (Acris.fil (p := p)) := by
  intro i j hij x hx
  simp only [Acris.fil, Ideal.mem_comap, Ideal.mem_span_singleton] at hx ⊢
  exact (pow_dvd_pow _ hij).trans hx

end New.Congruences.FontaineLaffaille
