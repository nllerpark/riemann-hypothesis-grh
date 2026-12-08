import OrbitalMasses.Arithmetic.DensityScale

noncomputable section
namespace TrackA43.SharpScales
open Nat Finset Real Filter TrackA36.Density
open scoped Topology

private theorem floor_bounds {a : ℝ} (ha : 0<a) :
    ∀ᶠ T : ℝ in atTop, T^(a/2) ≤ (⌊T^a⌋₊:ℝ) ∧ (⌊T^a⌋₊:ℝ) ≤ T^a := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_rpow_atTop (by linarith : 0<a/2)).eventually (eventually_ge_atTop 2)] with T hT hg
  have hs : (T^(a/2))^2 = T^a := by
    rw [sq,←Real.rpow_add hT]
    congr 1;ring
  refine ⟨?_,Nat.floor_le (by positivity)⟩
  have hf := Nat.lt_floor_add_one (T^a)
  nlinarith only [hg,hf,hs,sq_nonneg (T^(a/2)-1)]

private theorem price {T u η a z s v : ℝ} (hT : 1≤T) (hu : 0≤u) (hη : 0≤η)
    (hs : 0 ≤ s) (hv : T^z ≤ v) (hmain : a-z*u/2+2*η ≤ -η) (hrest : a-z ≤ -η) :
    T^a*(((Real.sqrt v)⁻¹)^u*(s*T^(2*η)+6)+6/v) ≤ (s+12)*T^(-η) := by
  have ht : 0<T := by linarith
  have hpos : 0<v := (Real.rpow_pos_of_pos ht z).trans_le hv
  have hroot : ((Real.sqrt v)⁻¹)^u ≤ T^(-z*u/2) := by
    calc _ = v^(-(u/2)) := by
           rw [Real.inv_rpow (Real.sqrt_nonneg _),Real.sqrt_eq_rpow,←Real.rpow_mul hpos.le,←Real.rpow_neg hpos.le]
           congr 1;ring
      _ ≤ (T^z)^(-(u/2)) := Real.rpow_le_rpow_of_nonpos (by positivity) hv (by linarith)
      _ = _ := by rw [←Real.rpow_mul ht.le];congr 1;ring
  have hrec : v⁻¹ ≤ T^(-z) := by
    rw [Real.rpow_neg ht.le]; exact inv_anti₀ (Real.rpow_pos_of_pos ht z) hv
  have hsum : s*T^(2*η)+6 ≤ (s+6)*T^(2*η) := by
    nlinarith only [Real.one_le_rpow hT (show 0≤2*η by linarith)]
  have h₁ : T^a*T^(-z*u/2)*T^(2*η) ≤ T^(-η) := by
    rw [←Real.rpow_add ht,←Real.rpow_add ht]; apply Real.rpow_le_rpow_of_exponent_le hT;linarith
  have h₂ : T^a*T^(-z) ≤ T^(-η) := by
    rw [←Real.rpow_add ht];apply Real.rpow_le_rpow_of_exponent_le hT;linarith
  calc _ ≤ T^a*(T^(-z*u/2)*((s+6)*T^(2*η))+6*T^(-z)) := by
         rw [div_eq_mul_inv];gcongr
    _ = (s+6)*(T^a*T^(-z*u/2)*T^(2*η)) + 6*(T^a*T^(-z)) := by ring
    _ ≤ (s+6)*T^(-η)+6*T^(-η) := by gcongr
    _ = _ := by ring

/-- Common finite cutoffs for the central Mellin tail and the finite sharp
Möbius product; the Gaussian lower bound g can be any fixed positive number. -/
theorem scales {u : ℝ} (hu : 0<u) (hu1 : u≤1/2) :
    ∃ η : ℝ, 0<η ∧ η<1 ∧ ∀ g : ℝ, 0<g → ∀ᶠ T : ℝ in atTop,
      ∃ L X : ℕ, ∃ A : ℝ, 0<T ∧ 1≤X ∧ X≤L ∧ ((L*X:ℕ):ℝ)≤Real.sqrt T ∧
        0<A ∧ (∀ n ∈ Finset.Ioc X (L*X), (n.divisors.card:ℝ)≤A) ∧
        (X:ℝ)*(((Real.sqrt (L:ℝ))⁻¹)^u*(3*T^(2*η)+6)+6/(L:ℝ))+
        A*(((Real.sqrt (X:ℝ))⁻¹)^u*(T^(2*η)+6)+6/(X:ℝ))<g := by
  let x := u/32
  let a := x*u/16
  let η := x*u/32
  let C := 1+|divisorConstant a|
  have hx : 0<x := by dsimp [x];positivity
  have ha : 0<a := by dsimp [a];positivity
  have hη : 0<η := by dsimp [η];positivity
  have hC : 0<C := by dsimp [C];positivity
  have hh : 0 ≤ u*(1/2-u) := mul_nonneg hu.le (sub_nonneg.mpr hu1)
  refine ⟨η,hη,by dsimp [η,x];nlinarith,?_⟩
  intro g hg
  have hend : Tendsto (fun T : ℝ ↦ (15+13*C)*T^(-η)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hη).const_mul (15+13*C)
  filter_upwards [eventually_ge_atTop (1:ℝ),floor_bounds hx,
    floor_bounds (show (0:ℝ)<1/4 by norm_num), hend.eventually_lt_const hg] with T hT hfX hfL hsmall
  have ht : 0<T := by linarith
  let X := ⌊T^x⌋₊
  let L := ⌊T^(1/4:ℝ)⌋₊
  have hX : 1≤X := Nat.le_floor (by simpa using Real.one_le_rpow hT hx.le)
  have hXL : X≤L := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hT (by dsimp [x];linarith))
  have hLX : ((L*X:ℕ):ℝ) ≤ Real.sqrt T := by
    rw [Nat.cast_mul,Real.sqrt_eq_rpow]
    calc _ ≤ T^(1/4:ℝ)*T^x := mul_le_mul hfL.2 hfX.2 (by positivity) (by positivity)
      _ ≤ _ := by rw [←Real.rpow_add ht];apply Real.rpow_le_rpow_of_exponent_le hT;dsimp [x];linarith
  refine ⟨L,X,C*T^a,ht,hX,hXL,hLX,by positivity,?_,?_⟩
  · intro n hn
    have hc : divisorConstant a ≤ C := (le_abs_self _).trans (by dsimp [C];linarith)
    have hnt : (n:ℝ) ≤ T := by
      apply (show (n:ℝ) ≤ ((L*X:ℕ):ℝ) by exact_mod_cast (mem_Ioc.mp hn).2).trans
      apply hLX.trans
      rw [Real.sqrt_eq_rpow,←Real.rpow_one T]
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hT (by norm_num : (1/2:ℝ)≤1)
    exact (divisor_subpower ha n).trans (mul_le_mul hc (Real.rpow_le_rpow (by positivity) hnt ha.le) (by positivity) hC.le)
  · have h₁ := price (u:=u) (η:=η) (a:=x) (z:=(1/4:ℝ)/2) (s:=3) (v:=(L:ℝ))
          hT hu.le hη.le (by norm_num) hfL.1 (by dsimp [x,η];nlinarith) (by dsimp [x,η];nlinarith)
    have h₂ := price (u:=u) (η:=η) (a:=a) (z:=x/2) (s:=1) (v:=(X:ℝ))
          hT hu.le hη.le (by norm_num) hfX.1 (by dsimp [a,x,η];nlinarith) (by dsimp [a,x,η];nlinarith)
    simp only [one_mul] at h₂
    apply lt_of_le_of_lt _ hsmall
    calc _ ≤ T^x*(((Real.sqrt (L:ℝ))⁻¹)^u*(3*T^(2*η)+6)+6/(L:ℝ))+
          C*(T^a*(((Real.sqrt (X:ℝ))⁻¹)^u*(T^(2*η)+6)+6/(X:ℝ))) := by
            rw [←mul_assoc];gcongr;exact hfX.2
      _ ≤ (3+12)*T^(-η)+C*((1+12)*T^(-η)) := add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ hC.le)
      _ = _ := by ring

end TrackA43.SharpScales
