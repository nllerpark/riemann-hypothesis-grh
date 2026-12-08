-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.OrbitalGeometry.Coupled

noncomputable section
open scoped Classical
open New Module Finset TrackA38.Region TrackA39
open TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data
namespace TrackA40
attribute [local instance 2000] TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.instIsAdmissibleEFilling
attribute [local instance low] Fintype.ofFinite
variable {P : Parameters} (D : Data P)
private abbrev source := Compression.Euclid D
private abbrev projected := (D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀ ∘ₗ scaledPoincare D

def lossAt (U : Submodule ℂ (source D)) : ℝ :=
  ((finrank ℂ U : ℝ) - hilbertSchmidtNorm (projected D ∘ₗ orthoProj U)^2) / finrank ℂ (source D)

def leastLoss : ℝ := sSup (Set.range (lossAt D))

private theorem dim_pos : (0 : ℝ) < finrank ℂ (source D) := by
  rw [New.Filling.finrank_source_eq_sourceDim]
  exact_mod_cast D.filling_fits.finrank_levelSpace_eq_sourceDim.2.2

private theorem loss_bdd : BddAbove (Set.range (lossAt D)) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨U,rfl⟩
  apply (div_le_iff₀ (dim_pos D)).2
  have hd : (finrank ℂ U : ℝ) ≤ finrank ℂ (source D) := by exact_mod_cast U.finrank_le
  linarith only [hd,sq_nonneg (hilbertSchmidtNorm (projected D ∘ₗ orthoProj U))]

theorem near_iff (a : ℝ) : IsNearIsometry (projected D) a ↔ leastLoss D ≤ a := by
  constructor
  · intro h
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨U,rfl⟩
    exact (div_le_iff₀ (dim_pos D)).2 (by linarith only [h U])
  · intro h U
    have hu := (le_csSup (loss_bdd D) (Set.mem_range_self U)).trans h
    have he := (div_le_iff₀ (dim_pos D)).1 hu
    linarith only [he]

def capacity (a : ℝ) : ℝ :=
  (1-a-ramification D)^2 / (1-(D.x^63)⁻¹+(D.x^63)⁻¹*overshoot D.logX)

private theorem denom_pos :
    0 < 1-(D.x^63)⁻¹+(D.x^63)⁻¹*overshoot D.logX := by
  have hv : (D.x^63)⁻¹ ≤ (1/1000 : ℝ) := D.le_of_hasLogBound
  have hx : 0 ≤ (D.x^63)⁻¹ := by positivity
  have hs : 0 ≤ overshoot D.logX := by unfold overshoot; positivity
  linarith only [hv,mul_nonneg hx hs]

theorem capacity_difference (a b : ℝ) :
    capacity D a - capacity D b =
    (b-a)*(2-2*ramification D-a-b)/(1-(D.x^63)⁻¹+(D.x^63)⁻¹*overshoot D.logX) := by
  unfold capacity
  ring

theorem capacity_antitone {a b : ℝ} (hle : a ≤ b) (hb : b + ramification D < 1) :
    capacity D b ≤ capacity D a := by
  apply sub_nonneg.mp
  rw [capacity_difference]
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr hle) (by linarith)) (denom_pos D).le

theorem feasible_iff (a m : ℝ) : Compression.Feasible D a m ↔
    0 ≤ a ∧ a + ramification D < 1 ∧ 0 ≤ m ∧ 1 + m ≤ capacity D a := by
  have aux (hm : 0 ≤ m) :
      deficit (a+ramification D) m + (D.x^63)⁻¹*overshoot D.logX ≤ (D.x^63)⁻¹ ↔
        1+m≤capacity D a := by
    unfold deficit capacity
    rw [show 1-(a+ramification D)=1-a-ramification D by ring, le_div_iff₀ (denom_pos D)]
    constructor
    · intro h
      have h' : 1-(D.x^63)⁻¹+(D.x^63)⁻¹*overshoot D.logX ≤
          (1-a-ramification D)^2/(1+m) := by linarith
      simpa only [mul_comm (1+m)] using (le_div_iff₀ (by linarith : 0<1+m)).mp h'
    · intro h
      have h' := (le_div_iff₀ (show 0<1+m by linarith)).2
        (by simpa only [mul_comm (1+m)] using h :
          (1-(D.x^63)⁻¹+(D.x^63)⁻¹*overshoot D.logX)*(1+m) ≤ (1-a-ramification D)^2)
      linarith only [h']
  exact ⟨fun h ↦ ⟨h.1,h.2,h.3,(aux h.3).1 h.4⟩,
    fun ⟨ha,hr,hm,h⟩ ↦ ⟨ha,hr,hm,(aux hm).2 h⟩⟩

def operatingLoss : ℝ := max 0 (leastLoss D)

end TrackA40
