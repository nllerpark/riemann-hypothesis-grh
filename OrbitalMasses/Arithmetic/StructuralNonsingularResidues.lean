-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Determinants.StructuralActualCorrection

/-! Nonsingular isotropic reconstruction: there are no shared columns in the
top cell. Literal isotropic residues modulo M detZ star(detZ) suffice once
X0 parts have been matched. No old numerical frame-count theorem is used. -/
noncomputable section
namespace New.Filling
open NumberField Matrix Module Fintype ENNReal Pointwise
open scoped Classical BigOperators
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

/-- The top cell has no shared-vector columns, so no shared-vector packing
factor is needed in the nonsingular reconstruction. -/
theorem a32_sharedVectors_top_zero (γ : S.G E) :
    S.sharedVectors (Fin.last (𝔰.ϱ+1)) γ=0 := by
  ext i j
  simp [sharedVectors]
  omega


/-- The class coordinate maps preserve the actual isotropic frame rows. -/
theorem a32_firstRows_translate (c c' : S.Classes) (γ : S.G E) :
    (frameImage (S.translateByClassReps c c' γ).val.val).toRows₁ =
      finAdeleMatrix (frameImage γ.val.val).toRows₁ := by
  ext i j
  simp [frameImage_translateByClassReps,classCoord_eq_fromBlocks,Matrix.mul_apply,Matrix.one_apply]

/-- Literal residue congruence gives an allowed source frame matcher after
X0 has been matched. This retains the constructive skew-unipotent theorem,
while removing the unnecessary shared-vector count in the top cell. -/
theorem a32_nonsingular_frame_match [HasPrimitiveRoot5040 E] [S.IsAdmissible]
    (c : S.Classes) {γ γ' : S.G E}
    (hZ : S.frameProducts γ'=S.frameProducts γ)
    (hZint : ∀ i j, IsIntegral ℤ (S.frameProducts γ i j))
    (hdet : (S.frameProducts γ).det ≠ 0)
    (hpart : framePartX₀ γ'=framePartX₀ γ)
    {d : (𝔸f E)ˣ}
    (hd : d.val=((S.frameModulus (Fin.last (𝔰.ϱ+1)) (S.frameProducts γ):E):𝔸f E))
    (hcongr : ∀ i : Fin 𝔰.ϱ,
      finAdeleMatrix (frameImage γ'.val.val).toRows₁ i -
      finAdeleMatrix (frameImage γ.val.val).toRows₁ i ∈ d • intVectors (Ô E) (Fin 𝔰.n)) :
    ∃ u ∈ S.classUnipotent₀ c, frameImage (u*γ).val.val=frameImage γ'.val.val := by
  have hminor : leadingMinor (S.frameProducts γ) (Fin.last (𝔰.ϱ+1)) ≠ 0 := by
    simpa [leadingMinor] using hdet
  have hd0 : S.frameModulus (Fin.last (𝔰.ϱ+1)) (S.frameProducts γ) ≠ 0 :=
    frameModulus_ne_zero hminor
  let ξ : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.n) E :=
    (frameImage γ'.val.val-frameImage γ.val.val).toRows₁
  have hξ : IsIntMatrix ((Ô E).comap (algebraMap E (𝔸f E)))
      ((S.frameModulus (Fin.last (𝔰.ϱ+1)) (S.frameProducts γ))⁻¹ • ξ) := by
    intro i j
    obtain ⟨v,hv,he⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp (hcongr i)
    have hentry : (S.frameModulus (Fin.last (𝔰.ϱ+1)) (S.frameProducts γ):𝔸f E)*v j=ξ i j := by
      simpa [← hd,ξ,map_sub,Units.smul_def,smul_eq_mul] using congrFun he j
    have heq : algebraMap E (𝔸f E)
        (((S.frameModulus (Fin.last (𝔰.ϱ+1)) (S.frameProducts γ))⁻¹ • ξ) i j)=v j := by
      rw [Matrix.smul_apply,smul_eq_mul,map_mul,← hentry,← mul_assoc,← map_mul,
        inv_mul_cancel₀ hd0,map_one,one_mul]
    rw [Subring.mem_comap,heq]
    exact hv j
  exact exists_mem_classUnipotent₀_frameImage_mul_eq c hZ hZint hminor
    ((S.a32_sharedVectors_top_zero γ').trans (S.a32_sharedVectors_top_zero γ).symm)
    (apply_inr_besselFrame_eq hZ hpart) hξ (smul_inv_smul₀ hd0 ξ).symm

/-- Exact actual nonsingular residue count at fixed base and Bessel label,
after allowed moves have matched X0. Only h*n residue coordinates occur.
There is no shared-vector packing factor. -/
theorem a32_nonsingular_isotropic_residue_count [HasPrimitiveRoot5040 E] [S.IsAdmissible]
    (c : S.Classes) (t : S.reducedImage besselS)
    (B : Set (S.Classes × S.G E))
    (hnear : ∀ p ∈ B, S.IsNearTermAt c t p)
    {Z : Matrix (Fin 𝔰.n) (Fin 𝔰.n) E}
    (hZ : ∀ p ∈ B, S.frameProducts p.2=Z) (hdet : Z.det ≠ 0)
    {u : S.Classes × S.G E → S.G E}
    (hu : ∀ p ∈ B, u p ∈ S.classUnipotent₀ c)
    (hpart : ∀ p ∈ B, ∀ q ∈ B, framePartX₀ (u p*p.2)=framePartX₀ (u q*q.2))
    {d : (𝔸f E)ˣ} (hd : d.val=((S.frameModulus (Fin.last (𝔰.ϱ+1)) Z:E):𝔸f E)) :
    B.encard ≤ ENNReal.ofReal (genIndex d.val^(𝔰.ϱ*𝔰.n)) := by
  obtain rfl | ⟨p₀,hp₀⟩ := B.eq_empty_or_nonempty
  · simp
  obtain ⟨s₀,hs₀,_⟩ := (hnear p₀ hp₀).2
  have hZint : ∀ i j, IsIntegral ℤ (Z i j) := by
    intro i j
    rw [← hZ p₀ hp₀]
    exact isIntegral_frameProducts hs₀ i j
  have hdint : d.val ∈ Ô E := by
    rw [hd]
    exact frameModulus_mem_integralAdeles_of_isIntegral hZint
  have hover : ∀ p ∈ B, ∃ s, u p*p.2 ∈ S.termsOver c s p.1 := by
    intro p hp
    obtain ⟨s,hs,_⟩ := (hnear p hp).2
    exact ⟨s,by simpa using termsOver.mul (hu p hp).1.2 hs⟩
  have hZmoved : ∀ p ∈ B, S.frameProducts (u p*p.2)=Z := by
    intro p hp
    exact (frameProducts_mul_of_mem_besselU0 (hu p hp).2 p.2).trans (hZ p hp)
  let block (p : S.Classes × S.G E) : Fin 𝔰.ϱ → Fin 𝔰.n → 𝔸f E :=
    finAdeleMatrix (frameImage (u p*p.2).val.val).toRows₁
  have hbint : ∀ p ∈ B, ∀ i : Fin 𝔰.ϱ, block p i ∈ intVectors (Ô E) (Fin 𝔰.n) := by
    intro p hp i j
    obtain ⟨s,hs⟩ := hover p hp
    have he := congrFun₂ (S.a32_firstRows_translate c p.1 (u p*p.2)) i j
    dsimp only [block]
    rw [← he]
    exact termsOver.isIntMatrix_translateByClassReps hs (.inl i) (𝔰.besselFrame j)
  have hinj : ∀ p ∈ B, ∀ q ∈ B,
      (∀ i : Fin 𝔰.ϱ, block q i-block p i ∈ d • intVectors (Ô E) (Fin 𝔰.n)) → p=q := by
    intro p hp q hq hcongr
    obtain ⟨v,hv,hframe⟩ := S.a32_nonsingular_frame_match c
      ((hZmoved q hq).trans (hZmoved p hp).symm)
      (by simpa only [hZmoved p hp] using hZint)
      (by simpa only [hZmoved p hp] using hdet)
      (hpart q hq p hp) (by simpa only [hZmoved p hp] using hd) hcongr
    rw [← mul_assoc] at hframe
    exact (hnear p hp).eq_of_frameImage_eq (mul_mem hv (hu p hp)) (hu q hq) (hnear q hq) hframe
  have hc : (∑' p : B, (1:ℝ≥0∞)) ≤ ENNReal.ofReal
      ((submoduleIndex (d • intVectors (Ô E) (Fin 𝔰.n))
        (intVectors (Ô E) (Fin 𝔰.n)))^Fintype.card (Fin 𝔰.ϱ))*1 := by
    apply tsum_le_relIndex_pow_mul block (submoduleIndex_smul_ne_zero hdint) hbint (fun _ => 1) 1
    intro C hC p₁ hp₁ hcongr
    rw [ENNReal.tsum_set_one]
    have hcard : C.encard ≤ 1 := Set.encard_le_one_iff.mpr (by
      intro p q hp hq
      exact hinj p (hC hp) q (hC hq) (hcongr q hq p hp))
    exact_mod_cast hcard
  simpa only [ENNReal.tsum_set_one,submoduleIndex_smul_intVectors hdint,
    Fintype.card_fin,mul_one,← pow_mul,Nat.mul_comm] using hc

end New.Filling
