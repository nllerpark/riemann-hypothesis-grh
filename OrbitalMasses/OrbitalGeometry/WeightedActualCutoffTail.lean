-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.OrbitalGeometry.WeightedCutoffTail
import OrbitalMasses.Determinants.StructuralActualShallowPrice

/-! Canonical source weights: no free rank profile remains in the cutoff bound. -/
noncomputable section
open scoped Classical
namespace New.Filling
open NumberField Matrix Finset
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

theorem a32_minor_direction_rank_le (w : S.chosenPlaces 0) (l : Fin 𝔰.n)
    (o : Bool) (s : S.ResidueGL) : S.a32MinorDirectionRank w l o s ≤ l.val := by
  unfold a32MinorDirectionRank a32PrefixFixedRank
  exact (Submodule.finrank_le _).trans_eq (by simp)

 theorem a32_actual_shallow_total_le (s : S.ResidueGL) :
    (∑ l : Fin 𝔰.n,∑ w : S.chosenPlaces 0,S.a32ActualShallowWeight w l s) ≤ S.b^(6*𝔰.k) := by
  have hr : 𝔰.r = 𝔰.k+2*𝔰.ϱ+1 := by
    simp [Shape.r,Shape.BesselIndex,SplitIndex,Shape.MiddleIndex,Shape.k]
    omega
  have hk : 44*𝔰.ϱ+15 ≤ 𝔰.k := by have := S.thousand_mul_le_k; omega
  have hcard : (Fintype.card (Fin 𝔰.n × S.chosenPlaces 0) : ℝ) ≤ S.b^2 := by
    simp only [Fintype.card_prod,Fintype.card_fin,S.card_chosenPlaces,Nat.cast_mul]
    have hf := S.numInfPlaces_le_div
    have hn := S.succ_le_b
    have hb := S.one_le_b
    have hprod := mul_le_mul hn hf (by positivity) (by linarith)
    dsimp [Shape.n] at *
    nlinarith
  have hq : (1 : ℝ) ≤ S.levelPrime 0 := by
    exact_mod_cast (S.levelPrime_prime_and_ne 0).1.one_le
  have hrank (j : Fin 𝔰.n × S.chosenPlaces 0) (o : Bool) :
      S.a32MinorDirectionRank j.2 j.1 o s ≤ 𝔰.ϱ :=
    (S.a32_minor_direction_rank_le j.2 j.1 o s).trans (Nat.le_of_lt_succ j.1.isLt)
  have h := A32.WeightedShallowCap.total_shallow_weight_le S.one_le_b hr hk hcard
    (fun _ : Fin 𝔰.n × S.chosenPlaces 0 => (S.levelPrime 0 : ℝ))
    (fun j => S.a32MinorDirectionRank j.2 j.1 false s)
    (fun j => S.a32MinorDirectionRank j.2 j.1 true s)
    (fun _ => hq) (fun _ => S.levelPrime_le 0) (fun j => hrank j false) (fun j => hrank j true)
  simpa only [Fintype.sum_prod_type,a32ActualShallowWeight] using h

/-- All canonical first-prime proper-minor weights can be charged to the
existing source cutoff tail, with no additional arithmetic supplier. -/
theorem a32_actual_weighted_cutoff_tail [HasPrimitiveRoot5040 E] [S.IsAdmissible]
    (U : Set (S.G E)) (Ω : Set S.ResidueGL) :
    S.a32WeightedSecondMoment
      (fun s => ∑ l : Fin 𝔰.n,∑ w : S.chosenPlaces 0,S.a32ActualShallowWeight w l s)
      (S.amplitudeSum .full U - S.amplitudeSum .cut U) Ω ≤
      S.mainSecondMoment / S.b^(5*𝔰.k+40) :=
  S.a32_weighted_cutoff_tail_main U _ Ω (fun s _ => S.a32_actual_shallow_total_le s)

end New.Filling
