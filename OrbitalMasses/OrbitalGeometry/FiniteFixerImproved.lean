-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.FourierAnalysis.KrylovTail
import OrbitalMasses.FourierAnalysis.KrylovOptimization
import OrbitalMasses.OrbitalGeometry.FiniteFixer

noncomputable section
open Finset Module
open scoped Classical
namespace TrackA42.Krylov
attribute [local instance low] Fintype.ofFinite
variable (K V : Type*) [Field K] [Fintype K] [AddCommGroup V] [Module K V] [Finite V]
local instance : Finite (Module.End K V) :=
  Finite.of_injective (fun Y : Module.End K V ↦ (Y : V → V)) DFunLike.coe_injective

/-- Transfer for actual polynomial maps. Its two energy assumptions are the
aligned-vector collision bound and the full-group centered variance.
No tail, kernel-size, or per-polynomial independence assumption occurs. -/
theorem collision_price {P : Type*} [Fintype P] {k h d m : ℕ} (α : ℝ) (hm : 1 ≤ m)
    (pol : P → Polynomial K) (hnz : ∀ p, pol p ≠ 0) (hdeg : ∀ p, (pol p).natDegree ≤ d)
    (hcard : Fintype.card P ≤ Fintype.card K ^ d)
    (a : Module.End K V → P → V → ℝ) (ha : ∀ Y p v, 0 ≤ a Y p v)
    (halign : (∑ Y : Module.End K V, ∑ v, (∑ p, a Y p v)^2) / Nat.card (Module.End K V) ≤
         (1+4/(Fintype.card K:ℝ)^(k+1))/((Fintype.card K:ℝ)^(k+2*h+1)-1))
    (hvar : (∑ Y : Module.End K V, ((∑ v, ∑ p, a Y p v)-1)^2) / Nat.card (Module.End K V) ≤
         4/(Fintype.card K:ℝ)^(k+1)) :
    (∑ Y : Module.End K V, ∑ w, TrackA34.FiniteFixer.push
         (fun p v ↦ Polynomial.aeval Y (pol p) v) (a Y) w ^ 2) / Nat.card (Module.End K V) ≤
       price (Fintype.card K:ℝ) k h d m α := by
  classical
  let q : ℝ := Fintype.card K
  let N : ℝ := Nat.card (Module.End K V)
  have hq : 0 < q := by dsimp [q]; positivity
  have hN : 0 < N := by dsimp [N]; exact_mod_cast Nat.card_pos
  let B := bad K V d α
  have hgood (Y : Module.End K V) (hY : Y ∉ B) (p : P) (w : V) :
      ((univ.filter (fun v : V ↦ Polynomial.aeval Y (pol p) v = w)).card : ℝ) ≤ q^α := by
    have hh := polynomial_fiber K V Y (pol p) (hnz p) (hdeg p) w
    have hy : (Nat.card (Short K V d Y):ℝ) ≤ q^α := by
      by_contra! h'
      exact hY (mem_filter.mpr ⟨mem_univ _,h'⟩)
    exact (by exact_mod_cast hh : (_:ℝ) ≤ _).trans hy
  have H := TrackA34.FiniteFixer.sliced_exceptional_transfer
    (fun (Y : Module.End K V) p v ↦ Polynomial.aeval Y (pol p) v) a ha B
    (Real.rpow_nonneg hq.le α) hgood
  have hB := markov K V hm α (d:=d)
  let u := (∑ Y : Module.End K V, ∑ v, (∑ p, a Y p v)^2)
  let z := (∑ Y : Module.End K V, ((∑ v, ∑ p, a Y p v)-1)^2)
  let t := (d:ℝ)*(m:ℝ)^2-α*m
  change (B.card:ℝ)/N ≤ 8*q^t at hB
  change u/N ≤ (1+4/q^(k+1))/(q^(k+2*h+1)-1) at halign
  change z/N ≤ 4/q^(k+1) at hvar
  have hP : (Fintype.card P:ℝ) ≤ q^d := by dsimp [q]; exact_mod_cast hcard
  have hA : (Fintype.card P:ℝ)*q^α*(u/N) ≤
      q^((d:ℝ)+α)*((1+4/q^(k+1))/(q^(k+2*h+1)-1)) := by
    rw [Real.rpow_add hq,Real.rpow_natCast]
    apply mul_le_mul _ halign (by dsimp [u,N]; positivity) (by positivity)
    gcongr
  calc _ ≤ (((Fintype.card P:ℝ)*q^α)*u+2*B.card+2*z)/N := div_le_div_of_nonneg_right H hN.le
       _ = (Fintype.card P:ℝ)*q^α*(u/N)+2*((B.card:ℝ)/N)+2*(z/N) := by ring
       _ ≤ _ := by
         change _ ≤ q^((d:ℝ)+α)*(1+4/q^(k+1))/(q^(k+2*h+1)-1)+16*q^t+8/q^(k+1)
         simp only [div_eq_mul_inv] at hA hvar hB ⊢
         linarith only [hA,hB,hvar]


end TrackA42.Krylov

namespace New.Filling
/-- Actual level/rank substitution, retaining the stronger q-exponent. -/
theorem finite_hook_price_twenty {E : Type} [Field E] [CMType E] {𝔰 : Shape}
    (S : Filling E 𝔰) [S.IsAdmissible] (i : Fin 2) {d : ℕ} (hd : d ≤ 𝔰.ϱ) :
    TrackA42.Krylov.price (S.levelPrime i : ℝ) 𝔰.k 𝔰.ϱ d 20 ((𝔰.k:ℝ)/10) ≤
      28*(S.levelPrime i:ℝ)^(-(9:ℝ)*𝔰.k/10) ∧
    28*(S.levelPrime i:ℝ)^(-(9:ℝ)*𝔰.k/10) ≤ 28/S.b^(9*𝔰.k) := by
  have hb := S.thousand_le_b
  have hb1 : 1 ≤ S.b := by linarith
  have hq := S.le_levelPrime i
  have hq4 : 4 ≤ (S.levelPrime i:ℝ) := calc
    4 ≤ S.b := by linarith
    _ ≤ S.b^10 := le_self_pow₀ hb1 (by decide)
    _ ≤ _ := hq
  constructor
  · apply TrackA42.Krylov.price_twenty hq4 _ hd
    have ht := S.thousand_mul_le_k; omega
  · have he : -(9:ℝ)*𝔰.k/10 = -(9*(𝔰.k:ℝ)/10) := by ring
    rw [he,Real.rpow_neg (by linarith : 0 ≤ (S.levelPrime i:ℝ))]
    have hscale : S.b^(9*𝔰.k) ≤ (S.levelPrime i:ℝ)^(9*(𝔰.k:ℝ)/10) := by
      calc S.b^(9*𝔰.k) = (S.b^10)^(9*(𝔰.k:ℝ)/10) := by
             rw [←Real.rpow_natCast S.b 10,←Real.rpow_mul (by linarith)]
             norm_num only [Nat.cast_ofNat]
             rw [show (10:ℝ)*(9*𝔰.k/10) = ((9*𝔰.k:ℕ):ℝ) by push_cast; ring,Real.rpow_natCast]
           _ ≤ _ := Real.rpow_le_rpow (by positivity) hq (by positivity)
    rw [←div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hscale


open NumberField
attribute [local instance low] Fintype.ofFinite
local instance finiteEnd (K V : Type*) [Field K] [AddCommGroup V] [Module K V] [Finite V] :
    Finite (Module.End K V) :=
  Finite.of_injective (fun Y : Module.End K V ↦ (Y : V → V)) DFunLike.coe_injective

set_option maxHeartbeats 800000 in
/-- Endomorphisms and polynomial transport in the actual chosen residue space.
The only analytic inputs are the indicated aligned and full-group Fourier energies. -/
theorem chosen_place_collision {E : Type} [Field E] [CMType E] {𝔰 : Shape}
    (S : Filling E 𝔰) [S.IsAdmissible] (i : Fin 2) (w : S.chosenPlaces i)
    {d : ℕ} (hd : d ≤ 𝔰.ϱ) {P : Type*} [Fintype P]
    (pol : P → Polynomial (ResField w.val)) (hnz : ∀ p, pol p ≠ 0)
    (hdeg : ∀ p, (pol p).natDegree ≤ d) (hp : Fintype.card P ≤ S.levelPrime i ^ d) :
    let K := ResField w.val
    let V := 𝔰.BesselIndex → K
    letI : Fintype V := Fintype.ofFinite V
    let N : ℝ := Nat.card (Module.End K V)
    let q : ℝ := S.levelPrime i
    ∀ (a : Module.End K V → P → V → ℝ), (∀ Y p v, 0 ≤ a Y p v) →
      (∑ Y : Module.End K V, ∑ v, (∑ p, a Y p v)^2) / N ≤
        (1+4/q^(𝔰.k+1))/(q^(𝔰.k+2*𝔰.ϱ+1)-1) →
      (∑ Y : Module.End K V, ((∑ v, ∑ p, a Y p v)-1)^2) / N ≤ 4/q^(𝔰.k+1) →
      (∑ Y : Module.End K V, ∑ v, TrackA34.FiniteFixer.push
        (fun p u ↦ Polynomial.aeval Y (pol p) u) (a Y) v ^ 2) / N ≤
          28*q^(-(9:ℝ)*𝔰.k/10) := by
  intro K V N q a ha halign hvar
  have hq : Fintype.card K = S.levelPrime i := by
    change Fintype.card (ResField w.val) = _
    rw [Fintype.card_eq_nat_card,card_ResField,S.chosenPlaces_q i w.val w.property]
  have heq : (Fintype.card K:ℝ) = q := by dsimp [q]; exact_mod_cast hq
  rw [←heq] at halign hvar
  have H := TrackA42.Krylov.collision_price K V (k:=𝔰.k) (h:=𝔰.ϱ) (m:=20)
    ((𝔰.k:ℝ)/10) (by decide) pol hnz hdeg (by simpa only [hq] using hp) a ha halign hvar
  rw [heq] at H
  exact H.trans (S.finite_hook_price_twenty i hd).1

end New.Filling
