-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.OrbitalGeometry.OrbitalAllowance
import New.A31.ZeroDyadic

noncomputable section
namespace TrackA37.Sieve
open Nat Finset TrackA36.Density
open scoped Classical

def pairs (I : Finset ℕ) := (I ×ˢ I).filter (fun p ↦ IsSquare (p.1*p.2))

/-- The odd-prime subfamily of Liu (37), retaining all square-related pairs. -/
def squareSieve (e C : ℝ) : Prop :=
  ∀ (V N : ℕ) (D : Finset Nat.Primes) (I : Finset ℕ) (c : ℕ → ℂ),
    1 ≤ V → 1 ≤ N → (∀ d ∈ D, d.val ≤ V ∧ d.val ≠ 2) →
    I ⊆ Icc 1 N →
    (∑ d ∈ D, ‖∑ n ∈ I, c n*(legendreSym d.val n : ℂ)‖^2) ≤
      C*(V:ℝ)^e*(N:ℝ)^e*(V+N:ℕ)*∑ p ∈ pairs I, ‖c p.1‖*‖c p.2‖

theorem square_charge {s A : ℝ} (hs : 0<s) {N : ℕ} (I : Finset ℕ) (c : ℕ → ℂ)
    (hI : I ⊆ Icc 1 N) (h : ∀ n ∈ I, ‖c n‖ ≤ A) :
    ∑ p ∈ pairs I, ‖c p.1‖*‖c p.2‖ ≤ divisorConstant s*(N:ℝ)^(1+(s+s))*A^2 := by
  classical
  have hin : pairs I ⊆ pairs (Icc 1 N) := by
    intro p hp
    obtain ⟨⟨ha,hb⟩,hc⟩ := (mem_filter.mp hp).imp_left mem_product.mp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hI ha,hI hb⟩,hc⟩
  have hnum := (card_le_card hin).trans (TrackA31.squarePair_count_le_divisor_sum N)
  have hper (r : ℕ) (hr : r ∈ Icc 1 N) :
      (((r*r).divisors.card : ℕ):ℝ) ≤ divisorConstant s*(N:ℝ)^(s+s) := by
    apply (divisor_subpower hs _).trans
    rw [Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg r) (Nat.cast_nonneg r)]
    have hr0 : 0 < (N:ℝ) := by exact_mod_cast (mem_Icc.mp hr).1.trans (mem_Icc.mp hr).2
    rw [Real.rpow_add hr0]
    have hrN : (r:ℝ)^s ≤ (N:ℝ)^s := Real.rpow_le_rpow (by positivity) (by exact_mod_cast (mem_Icc.mp hr).2) hs.le
    have hd : 0 ≤ divisorConstant s := by
      have hbase := sub_pos.2 (Real.one_lt_rpow (by norm_num : (1:ℝ)<2) hs)
      unfold divisorConstant
      positivity
    gcongr
  have hcard : ((pairs I).card:ℝ) ≤ (N:ℝ)*(divisorConstant s*(N:ℝ)^(s+s)) := by
    calc _ ≤ ∑ r ∈ Icc 1 N, (((r*r).divisors.card:ℕ):ℝ) := by exact_mod_cast hnum
      _ ≤ ∑ _r ∈ Icc 1 N, (divisorConstant s*(N:ℝ)^(s+s)) := sum_le_sum hper
      _ = _ := by simp
  calc _ ≤ ∑ _p ∈ pairs I, A^2 := by
          apply sum_le_sum
          intro p hp
          obtain ⟨h1,h2⟩ := mem_product.mp (mem_filter.mp hp).1
          rw [sq]
          exact mul_le_mul (h _ h1) (h _ h2) (norm_nonneg _) ((norm_nonneg _).trans (h _ h1))
    _ = ((pairs I).card:ℝ)*A^2 := by simp
    _ ≤ _ := by
      calc _ ≤ ((N:ℝ)*(divisorConstant s*(N:ℝ)^(s+s)))*A^2 := by gcongr
        _ = _ := by rw [Real.rpow_add_of_nonneg (Nat.cast_nonneg N) (show (0:ℝ) ≤ 1 by norm_num) (show 0 ≤ s+s by linarith),Real.rpow_one]; ring

theorem published_of_square
    (h : ∀ t : ℝ, 0<t → ∃ C : ℝ, 0≤C ∧ squareSieve t C) : TrackA36.Endpoints.PublishedSieve := by
  intro e he
  let t := e/2
  let s := e/4
  have ht : 0<t := by dsimp [t]; positivity
  have hs : 0<s := by dsimp [s]; positivity
  have hd : 0 ≤ divisorConstant s := by
      have hbase := sub_pos.2 (Real.one_lt_rpow (by norm_num : (1:ℝ)<2) hs)
      unfold divisorConstant
      positivity
  obtain ⟨C,hC,hS⟩ := h t ht
  refine ⟨C*divisorConstant s,by positivity,?_⟩
  intro V N D I c A hV hN hA hD hc
  have hi : I ⊆ Icc 1 N := fun i h ↦ mem_Icc.mpr ⟨(hc i h).1,(hc i h).2.1⟩
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hv : 1 ≤ (V:ℝ) := by exact_mod_cast hV
  have hv' : (V:ℝ)^t ≤ (V:ℝ)^e := Real.rpow_le_rpow_of_exponent_le hv (by dsimp [t]; linarith)
  have heq : (N:ℝ)^t*(N:ℝ)^(1+(s+s))=(N:ℝ)^(1+e) := by
    rw [←Real.rpow_add hn]
    congr 1
    dsimp [t,s]; ring
  apply (hS V N D I c hV hN hD hi).trans
  calc _ ≤ C*(V:ℝ)^e*(N:ℝ)^t*(V+N:ℕ)*(divisorConstant s*(N:ℝ)^(1+(s+s))*A^2) := by
          have hpair := square_charge hs I c hi (fun i h ↦ (hc i h).2.2)
          gcongr
    _ = _ := by linear_combination C*(V:ℝ)^e*(V+N:ℕ)*divisorConstant s*A^2*heq


end TrackA37.Sieve
