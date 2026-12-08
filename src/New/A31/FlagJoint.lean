import New.A31.FlagArithmetic
noncomputable section
namespace New.Filling
open Finset Fintype
open scoped Classical
attribute [local instance low] Fintype.ofFinite
variable {E : Type} [Field E] [CMType E] [WeilData E] {𝔰 : Shape} {S : Filling E 𝔰} [S.IsAdmissible]

theorem failure_mass_tensor {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {u : S.ResidueGL → H} (hgram : ∀ a b : S.ResidueGL, inner ℂ (u a) (u b) =
       (secondMoment (S.amplitudeSum .full .univ) {a⁻¹*b}:ℝ))
    (hp : ∀ s : S.ResidueGL, secondMoment (S.amplitudeSum .full .univ) {s} ≤ 2*S.sourceDim) :
    (∑ s : S.ResidueGL with ¬S.JointMinorWitness s,secondMoment (S.amplitudeSum .full .univ) {s}) ≤
      (2*𝔰.n*(3/(S.levelPrime 0:ℝ))^Core.numInfPlaces E)*S.mainSecondMoment := by
  let β (s : S.ResidueGL) := secondMoment (S.amplitudeSum .full .univ) {s}
  let F (l : Fin 𝔰.n) (s : S.ResidueGL) := ∀ w : S.chosenPlaces 0,
    leadingMinor ((S.latticeMiddle (ResField w.1)).frameGram (s 0 w).val) l.castSucc = 0
  have hbad {s : S.ResidueGL} (hs : ¬ S.JointMinorWitness s) : ∃ l,F l s := by
    by_contra! h
    apply hs
    intro l
    obtain ⟨w,hw⟩ := not_forall.mp (h l)
    exact ⟨0,w,hw⟩
  calc _ ≤ ∑ l : Fin 𝔰.n, ∑ s : S.ResidueGL with F l s, β s := by
          simp only [sum_filter]
          rw [sum_comm]
          refine sum_le_sum fun s _ ↦ ?_
          split_ifs with hs
          · exact sum_nonneg fun l _ ↦ ite_nonneg secondMoment_nonneg le_rfl
          · obtain ⟨l,hl⟩ := hbad hs
            exact (le_of_eq (if_pos hl).symm).trans (single_le_sum
              (f:= fun l ↦ if F l s then β s else 0)
              (fun l _ ↦ ite_nonneg secondMoment_nonneg le_rfl) (mem_univ l))
       _ ≤ ∑ _l : Fin 𝔰.n, (3/(S.levelPrime 0:ℝ))^Core.numInfPlaces E * (2*S.mainSecondMoment) :=
            sum_le_sum fun l _ ↦ S.simultaneous_minor_mass hgram hp l
       _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin,nsmul_eq_mul]; ring

end New.Filling
namespace New.Data
open Finset Fintype Module Filling
open scoped Classical
variable {P : Parameters} (D : Data P)
theorem commonMinor_failure_tensor :
    ∑ s : D.filling.ResidueGL with ¬D.filling.JointMinorWitness s, D.residueWeight s ≤
      (2*D.shape.n*(3/(D.levelPrime 0:ℝ))^D.f)*D.filling.mainSecondMoment := by
  let β (s : D.filling.ResidueGL) := secondMoment (D.filling.amplitudeSum .full .univ) {s}
  have hβ (s : D.filling.ResidueGL) : D.residueWeight s = β s :=
    D.hasAmplitudeBlocks_scaledPoincare.hilbertSchmidtNorm_sq_eq_secondMoment s
  have hgram (s t : D.filling.ResidueGL) :
      inner ℂ (hilbertSchmidtVector ((D.levelRepresentation s ∘ₗ D.scaledPoincare) ∘ₗ
                (D.levelRepresentation s ∘ₗ D.scaledPoincare).adjoint))
              (hilbertSchmidtVector ((D.levelRepresentation t ∘ₗ D.scaledPoincare) ∘ₗ
                (D.levelRepresentation t ∘ₗ D.scaledPoincare).adjoint)) = (β (s⁻¹*t) : ℝ) := by
    rw [inner_hilbertSchmidtVector_translate D.inner_levelRepresentation]
    exact_mod_cast hβ _
  have hone : β 1 ≤ 2*D.filling.sourceDim := by
    rw [← hβ,residueWeight,map_one,Module.End.one_eq_id,LinearMap.id_comp]
    exact D.hasAmplitudeBlocks_scaledPoincare.hilbertSchmidtNorm_adjoint_comp_sq_le
  simp only [hβ]
  convert D.filling.failure_mass_tensor hgram
    (fun s ↦ (le_apply_one_of_inner_eq hgram s).trans hone) using 2
  congr 3


end New.Data
