import OrbitalMasses.FourierAnalysis.KrylovFourierActual

noncomputable section
namespace TrackA42.MatrixFourier
open Finset
open scoped Classical
variable {G V Y : Type*} [Group G] [Fintype G] [Fintype V] [Fintype Y] [MulAction G V]
variable (τ : G →* Equiv.Perm Y) (a : V) (f : Y → ℝ)

/-- E_g f(gY) times the indicator of the specified transported marked vector. -/
def frameDensity (y : Y) (w : V) : ℝ :=
  (Fintype.card G:ℝ)⁻¹ * ∑ g : G, if g⁻¹ • a = w then f (τ g y) else 0

def stabilizerDensity (y : Y) : ℝ :=
  (Fintype.card (MulAction.stabilizer G a):ℝ)⁻¹ *
    ∑ h : MulAction.stabilizer G a, f (τ h.val y)

omit [Fintype V] [Fintype Y] in
private theorem frame_at (g : G) (y : Y) :
    frameDensity τ a f y (g⁻¹ • a) =
      ((Fintype.card (MulAction.stabilizer G a):ℝ)/Fintype.card G) *
      stabilizerDensity τ a f (τ g y) := by
  classical
  let H := MulAction.stabilizer G a
  let pred (t : G) := t⁻¹ • a = g⁻¹ • a
  have iff_mem (t : G) : pred t ↔ t*g⁻¹ ∈ H := by
    change t⁻¹ • a = g⁻¹ • a ↔ (t*g⁻¹) • a = a
    rw [inv_smul_eq_iff,mul_smul,eq_comm]
  let e : H ≃ {t : G // pred t} :=
    { toFun := fun h ↦ ⟨h.val*g, (iff_mem _).mpr (by simp [mul_assoc])⟩
      invFun := fun t ↦ ⟨t.val*g⁻¹,(iff_mem _).mp t.prop⟩
      left_inv := fun h ↦ Subtype.ext (by simp [mul_assoc])
      right_inv := fun t ↦ Subtype.ext (by simp [mul_assoc]) }
  have hsum : (∑ t : G, if pred t then f (τ t y) else 0) = ∑ h : H, f (τ h.val (τ g y)) := by
    rw [←Finset.sum_filter,Finset.sum_subtype _ (show ∀ t : G, t ∈ univ.filter pred ↔ pred t from fun _ ↦ by simp)]
    symm
    exact Fintype.sum_equiv e _ _ (fun h ↦ by change _ = f (τ (h.val*g) y); rw [map_mul]; rfl)
  have hc : (Fintype.card H:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold frameDensity stabilizerDensity
  change (Fintype.card G:ℝ)⁻¹ * (∑ t : G,if pred t then f (τ t y) else 0) = _
  rw [hsum]
  change _ = ((Fintype.card H:ℝ)/Fintype.card G) * ((Fintype.card H:ℝ)⁻¹ * _)
  field_simp
  congr 2

/-- Exact normalized collision of marked-vector fibers. It holds also for
non-transitive actions, with the orbit size as the index and zero mass off-orbit. -/
theorem frame_collision :
    (Fintype.card (MulAction.orbit G a):ℝ) * (∑ y : Y, ∑ w : V, frameDensity τ a f y w ^ 2) =
       ∑ y : Y, stabilizerDensity τ a f y ^ 2 := by
  classical
  let O := MulAction.orbit G a
  let H := MulAction.stabilizer G a
  let ratio : ℝ := Fintype.card H / (Fintype.card G:ℝ)
  let mass : ℝ := ∑ y : Y, stabilizerDensity τ a f y ^ 2
  have row (w : V) : (∑ y : Y, frameDensity τ a f y w ^ 2) =
      if w ∈ O then ratio^2*mass else 0 := by
    split
    · rename_i hw
      obtain ⟨g,rfl⟩ := hw
      have hg (y : Y) : frameDensity τ a f y (g • a) = ratio*stabilizerDensity τ a f (τ g⁻¹ y) := by
        simpa only [inv_inv] using frame_at τ a f g⁻¹ y
      simp_rw [hg,mul_pow]
      rw [← mul_sum]
      congr 1
      exact Equiv.sum_comp (τ g⁻¹) (fun y ↦ stabilizerDensity τ a f y ^ 2)
    · rename_i hw
      have hx (g : G) : g⁻¹ • a ≠ w := fun hg ↦ hw ⟨g⁻¹,hg⟩
      simp [frameDensity,hx]
  rw [sum_comm]
  simp_rw [row]
  rw [←Finset.sum_filter,Finset.sum_subtype _ (show ∀ t : V,t ∈ univ.filter (fun t ↦ t ∈ O) ↔ t ∈ O from fun _ ↦ by simp)]
  simp only [sum_const,card_univ,nsmul_eq_mul]
  have hcard : (Fintype.card O:ℝ)*Fintype.card H=Fintype.card G := by
    exact_mod_cast MulAction.card_orbit_mul_card_stabilizer_eq_card_group G a
  have hden : (Fintype.card G:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  change (Fintype.card O:ℝ)*((Fintype.card O:ℝ)*(ratio^2*mass))=mass
  dsimp only [ratio]
  field_simp
  nlinarith only [congrArg (fun t : ℝ ↦ t^2*mass) hcard]

end TrackA42.MatrixFourier

namespace TrackA42.MatrixFourier
open Finset Matrix
open scoped Classical
variable {K n : Type*} [Field K] [Fintype K] [Fintype n] [DecidableEq n]

def adAction : (M n K)ˣ →* Equiv.Perm (M n K) where
  toFun g :=
    { toFun := ad g
      invFun := ad g⁻¹
      left_inv := fun X ↦ by simp [ad,mul_assoc]
      right_inv := fun X ↦ by simp [ad,mul_assoc] }
  map_one' := by ext X : 1; simp [ad]
  map_mul' g h := by ext X : 1; simp [ad,mul_assoc]

def signal (W : Submodule K (M n K)) (N Y : M n K) : ℝ :=
  if cover W N Y then (Nat.card W:ℝ) else 0

theorem stabilized_density (a : n → K) (W : Submodule K (M n K)) (N Y : M n K) :
    stabilizerDensity adAction a (signal W N) Y = density (MulAction.stabilizer (M n K)ˣ a) W N Y := by
  unfold stabilizerDensity density
  apply congrArg₂ (·*·)
  · congr 3; exact Subsingleton.elim _ _
  · apply Finset.sum_congr (by ext; simp)
    intro h _; rfl

/-- Sum over all possible transported vectors gives the full-group positive density. -/
theorem frame_total (a : n → K) (W : Submodule K (M n K)) (N Y : M n K) :
    ∑ w, frameDensity adAction a (signal W N) Y w = density ⊤ W N Y := by
  classical
  unfold frameDensity
  rw [←mul_sum,sum_comm]
  have point (g : (M n K)ˣ) : (∑ v : n → K, @ite ℝ (g⁻¹ • a = v) (Classical.propDecidable _) (signal W N ((adAction g) Y)) 0) =
      signal W N ((adAction g) Y) := by
    rw [Finset.sum_eq_single (g⁻¹ • a)]
    · simp
    · intro v _ hv; exact ite_eq_right (Ne.symm hv)
    · simp
  change (Fintype.card (M n K)ˣ:ℝ)⁻¹ * (∑ g, ∑ v : n → K, @ite ℝ (g⁻¹ • a = v) (Classical.propDecidable _) (signal W N ((adAction g) Y)) 0) = _
  simp_rw [point]
  unfold density
  have hc := Fintype.card_congr (Subgroup.topEquiv (G:=(M n K)ˣ)).toEquiv
  rw [hc]
  congr 1
  symm
  exact Fintype.sum_equiv (Subgroup.topEquiv (G:=(M n K)ˣ)).toEquiv _ _ (fun _ ↦ rfl)

theorem marked_matrix (a : n → K) (W : Submodule K (M n K)) (N : M n K) :
    (Fintype.card (MulAction.orbit (M n K)ˣ a):ℝ) *
      ((∑ Y, ∑ v, frameDensity adAction a (signal W N) Y v^2) / Fintype.card (M n K)) =
      (∑ Y, density (MulAction.stabilizer (M n K)ˣ a) W N Y^2) / Fintype.card (M n K) := by
  rw [←mul_div_assoc, frame_collision adAction a (signal W N)]
  apply congrArg (fun z : ℝ ↦ z / Fintype.card (M n K))
  exact sum_congr rfl (fun Y _ ↦ congrArg (fun z : ℝ ↦ z^2) (stabilized_density a W N Y))

end TrackA42.MatrixFourier

namespace New.Filling
open NumberField Matrix Finset TrackA42.MatrixFourier
open A32.AnalyticConjugacyTransfer A32.StructuralFinite
open scoped Classical
attribute [local instance low] Fintype.ofFinite
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

set_option maxHeartbeats 1000000 in
/-- For every marked vector in the literal chosen residue space, the sum of
squared positive Fourier frame fibers is exactly the physical stabilizer
energy divided by the orbit index. The zero vector is allowed as well. -/
theorem a42MarkedPhysicalCollision (i : Fin 2) (w : S.chosenPlaces i) :
    let K := ResField w.val
    let V := 𝔰.BesselIndex → K
    let G := GL 𝔰.BesselIndex K
    let W := strictSpace (K:=K) (BesselIndex.level : 𝔰.BesselIndex → ℕ)
    ∀ a : V, (Fintype.card (MulAction.orbit G a):ℝ) *
      ((∑ Y : Matrix 𝔰.BesselIndex 𝔰.BesselIndex K, ∑ v : V,
        frameDensity adAction a (signal W (S.a42HookN K)) Y v^2) /
        Fintype.card (Matrix 𝔰.BesselIndex 𝔰.BesselIndex K)) =
      countingEnergy (conjugacyAverage (MulAction.stabilizer G a) (fun s ↦
        S.reducedChar (Pi.mulSingle i (Pi.mulSingle w
          (S.a32FullMiddleShear*s*(S.a32FullMiddleShear)⁻¹))))) := by
  intro K V G W a
  let H := MulAction.stabilizer G a
  exact (marked_matrix a W (S.a42HookN K)).trans (S.a42PhysicalFourierEnergy i w H).symm

end New.Filling
