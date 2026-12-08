import OrbitalMasses.OrbitalGeometry.Flags
import OrbitalMasses.Determinants.StructuralActualNormalizedHook

noncomputable section
namespace TrackA42.Pair
open New New.Filling New.Floors.A34Flags Matrix Finset
variable {𝔰 : Shape} {E : Type} [Field E] [CMType E] (S : Filling E 𝔰)

def edgeWeight {R : Type*} [Ring R] (N : R) (j : Fin (2*𝔰.ϱ)) : R :=
  if j.val = 𝔰.ϱ then -N else 1

private def edgeEquiv (h : ℕ) : Fin h ⊕ Fin h ≃ Fin (2*h) :=
  (Equiv.sumCongr (Equiv.refl _) Fin.revPerm).trans
    (finSumFinEquiv.trans (finCongr (by omega)))

/-- The ordered finite flag character is exactly the sum of the two source
frame functionals after the integral middle shear. -/
theorem spine_sum {K : Type} [Field K] (u : GL 𝔰.BesselIndex K) :
    (∑ j : Fin (2*𝔰.ϱ), edgeWeight (S.N : K) j *
      u (hookNode 𝔰 j.castSucc) (hookNode 𝔰 j.succ)) =
      a32LeftRoot u + S.a32NormalizedRightRoot u := by
  classical
  let h := 𝔰.ϱ
  let f (j : Fin (2*h)) := edgeWeight (S.N : K) j * u (hookNode 𝔰 j.castSucc) (hookNode 𝔰 j.succ)
  change ∑ j, f j = _
  rw [←(edgeEquiv h).sum_comp f,Fintype.sum_sum_type]
  unfold a32LeftRoot a32NormalizedRightRoot
  apply congrArg₂ (·+·)
  · apply Finset.sum_congr rfl
    intro a _
    let p := edgeEquiv h (Sum.inl a)
    have hp : p.val = a.val := rfl
    have ha : a.val < 𝔰.ϱ := a.isLt
    change edgeWeight _ p * u (hookNode 𝔰 p.castSucc) (hookNode 𝔰 p.succ) = _
    have hl : hookNode 𝔰 p.castSucc = 𝔰.besselFrame a.castSucc := by
      simp [hookNode,Fin.val_castSucc,hp,ha,Shape.besselFrame]
    have hnext : hookNode 𝔰 p.succ = 𝔰.besselFrame a.succ := by
      by_cases H : a.val+1 < h
      · have ha' : a.succ = (⟨a.val+1,H⟩ : Fin 𝔰.ϱ).castSucc := Fin.ext rfl
        rw [ha',Shape.besselFrame,Fin.snoc_castSucc]
        simp [hookNode,Fin.val_succ,hp,show a.val+1 < 𝔰.ϱ from H]
      · have ha' : a.succ = Fin.last 𝔰.ϱ := Fin.ext (by simp [h] at H ⊢; omega)
        have hz : a.val+1 = 𝔰.ϱ := by change ¬ a.val+1 < 𝔰.ϱ at H; omega
        simp [hookNode,Fin.val_succ,hp,hz,ha',Shape.besselFrame]
    simp [edgeWeight,hp,ne_of_lt ha,hl,hnext]
  · apply Finset.sum_congr rfl
    intro a _
    let p := edgeEquiv h (Sum.inr a)
    have hp : p.val = h + (h - (a.val+1)) := rfl
    have ha : a.val < h := a.isLt
    have hge : h ≤ p.val := by omega
    have hne : p.val+1 ≠ h := by omega
    have ha' : 2*h-(p.val+1) = a.val := by omega
    have rightNode : hookNode 𝔰 p.succ = eStar a := by
      unfold hookNode
      split_ifs with b1 b2
      · change p.val+1 < h at b1
        omega
      · change p.val+1 = h at b2
        omega
      · apply congrArg eStar
        exact Fin.ext ha'
    change edgeWeight _ p * u (hookNode 𝔰 p.castSucc) (hookNode 𝔰 p.succ) = _
    rw [rightNode]
    by_cases H : a.val+1 < 𝔰.ϱ
    · have hn : p.val ≠ 𝔰.ϱ := by change p.val ≠ h; change a.val+1 < h at H; omega
      have hv : 2*h - p.val = a.val+1 := by omega
      have leftNode : hookNode 𝔰 p.castSucc = eStar (⟨a.val+1,H⟩ : Fin 𝔰.ϱ) := by
        unfold hookNode
        split_ifs with b1 b2
        · change p.val < h at b1
          omega
        · change p.val = 𝔰.ϱ at b2
          contradiction
        · apply congrArg eStar
          exact Fin.ext hv
      simp [edgeWeight,hn,H,leftNode]
    · have he : p.val = 𝔰.ϱ := by change p.val = h; change ¬a.val+1 < h at H; omega
      simp [edgeWeight,hookNode,he,H]

end TrackA42.Pair
