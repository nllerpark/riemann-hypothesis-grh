import OrbitalMasses.OrbitalGeometry.FiniteFixer

noncomputable section
namespace TrackA42.FramePartition
open Finset
open scoped Classical
variable {G P V : Type*} [Fintype G] [Fintype P] [Fintype V]

/-- Slice each actual weighted atom exactly once by its polynomial tag and source vector. -/
def cell (j : G → P) (base : G → V) (wt : G → ℝ) (p : P) (v : V) : ℝ :=
  ∑ g, if p = j g ∧ v = base g then wt g else 0

omit [Fintype P] [Fintype V] in
theorem cell_nonneg (j : G → P) (base : G → V) (wt : G → ℝ) (h : ∀ g, 0 ≤ wt g) (p : P) (v : V) :
    0 ≤ cell j base wt p v := sum_nonneg (fun g _ ↦ by split <;> simp [h])

omit [Fintype V] in
theorem marginal (j : G → P) (base : G → V) (wt : G → ℝ) (v : V) :
    ∑ p, cell j base wt p v = ∑ g, if base g = v then wt g else 0 := by
  classical
  unfold cell
  rw [sum_comm]
  apply sum_congr rfl; intro g _
  rw [sum_eq_single (j g)]
  · by_cases h : v=base g <;> simp [h,eq_comm]
  · intro p _ hp; simp [hp]
  · simp

theorem pushed (j : G → P) (base dest : G → V) (wt : G → ℝ) (map : P → V → V)
    (h : ∀ g, wt g ≠ 0 → map (j g) (base g) = dest g) (v : V) :
    TrackA34.FiniteFixer.push map (cell j base wt) v =
      ∑ g, if dest g = v then wt g else 0 := by
  classical
  unfold TrackA34.FiniteFixer.push cell
  simp_rw [sum_comm (f:=fun x g ↦ if _ ∧ x = base g then wt g else 0)]
  rw [sum_comm (f:=fun p g ↦ ∑ x ∈ univ.filter (fun x ↦ map p x = v),
    if p = j g ∧ x = base g then wt g else 0)]
  apply sum_congr rfl; intro g _
  rw [sum_eq_single (j g)]
  · by_cases hg : wt g = 0
    · simp [hg]
    · by_cases hy : dest g = v
      · have hmem : base g ∈ univ.filter (fun x ↦ map (j g) x = v) := mem_filter.mpr ⟨mem_univ _,(h g hg).trans hy⟩
        rw [sum_eq_single_of_mem (base g) hmem]
        · simp [hy]
        · intro x _ hx; simp [hx]
      · rw [ite_eq_right hy]
        apply sum_eq_zero; intro x hx
        have hn : x ≠ base g := by rintro rfl; exact hy ((h g hg).symm.trans (mem_filter.mp hx).2)
        simp [hn]
  · intro p _ hp; simp [hp]
  · simp

end TrackA42.FramePartition
