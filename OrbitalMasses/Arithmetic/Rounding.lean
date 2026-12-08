-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.Nonvanishing.HybridEndpoint

noncomputable section
namespace TrackA37.Rounding
open New Real Finset Filter Data Module Submodule
attribute [local instance 2000] TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.Data.instIsAdmissibleEFilling

/-- Uniform cost after retaining the unrounded rank and the two small charges. -/
theorem determinant {P : Parameters} (D : Data P) (h : Hybrid.Mixed D) :
    D.m * D.totalRemainder ≤ (2+3/(1000000000000-1):ℝ)*(D.f*D.a*D.logB^4) := by
  let := Fintype.ofFinite D.chosenGL
  obtain ⟨_,_,ha,he,hc,hn,hm⟩ := h
  have family := Budget.family D ha he hc hn hm
  let S : ℝ := D.f*D.a*D.logB^4
  let v := (D.x^63)⁻¹
  have hv : v ≤ 1/1000000000000 := D.le_of_hasLogBound
  obtain ⟨r,hr,hr',hcost⟩ := TrackA35.Cumulative.Rebuilt.TrackA34.Repriced.New.exists_rank_collision D (66 * D.logX) v family
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hcharge : D.b + v*D.completionHeight ≤ S / 1000000000000 := by
    dsimp only [v, completionHeight, S]
    have hmain : (D.x^63)⁻¹ * (D.x^99 + D.x^75*D.b+D.b) =
        D.x^36 + D.b*D.x^12 + D.b/(D.x^63) := by field_simp
    rw [hmain]
    have h₁ : D.x^36 ≤ D.b*D.x^12 := D.le_of_hasLogBound
    have h₂ : D.b/D.x^63 ≤ D.b*D.x^12 := D.le_of_hasLogBound
    have h₃ : D.b ≤ D.b*D.x^12 := D.le_of_hasLogBound
    have h₄ : 4000000000000 * (D.b*D.x^12) ≤ D.f*D.a*D.logB^4 := D.le_of_hasLogBound
    linarith only [h₁,h₂,h₃,h₄]
  have hindex : 4*(66*D.logX)*D.errorUnit ≤ S / 1000000000000 := by
    have hrates : 264*D.logX ≤ D.logB / 1000000000000 := by
      have hx : 100 ≤ D.logX₁ := by
        linarith only [D.logX_le_logX₁,D.constantBound_le,D.mul_log_logB_le_logX,(le_constantBound (P:=P)).1]
      have hpow : D.logX₁^6 ≤ D.logB := by
        have h := Real.exp_le_exp.mpr D.log_logX₁_le_log_logB
        have hp : 0 < D.logX₁ := by linarith
        have he : (6:ℝ)*Real.log D.logX₁ = Real.log (D.logX₁^6) := (Real.log_pow _ 6).symm
        rwa [he,Real.exp_log (pow_pos hp _),Real.exp_log (Data.HasLogBound.pos D)] at h
      have h5 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤100) hx 5
      have hx6 : 264000000*D.logX₁ ≤ D.logX₁^6 := by
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_right (by norm_num at h5; linarith only [h5]) (by linarith)
      linarith only [D.logX_le_logX₁,hx6,hpow]
    calc 4*(66*D.logX)*D.errorUnit = (264*D.logX)*D.errorUnit := by ring
         _ ≤ (D.logB/1000000000000)*D.errorUnit :=
           mul_le_mul_of_nonneg_right hrates (HasLogBound.pos D).le
         _ = S/1000000000000 := by dsimp [S, Data.errorUnit]; ring
  have hH := mul_le_mul_of_nonneg_right (show 1-r ≤ v by linarith) D.completionHeight_pos.le
  have hA := mul_le_mul_of_nonneg_right hr' D.mainAmount_nonneg
  have hlow : (1-1/1000000000000:ℝ)*S ≤ r*S :=
    mul_le_mul_of_nonneg_right (by linarith only [hr,hv]) hS
  change D.mainAmount - S - D.b ≤ r*(D.mainAmount-D.m*D.totalRemainder+S)+
    4*(66*D.logX)*D.errorUnit+(1-r)*D.completionHeight at hcost
  change D.m*D.totalRemainder ≤ (2+3/(1000000000000-1):ℝ)*S
  apply le_of_mul_le_mul_left (a := r) _ (by linarith only [hr,hv])
  have hlast : (1+r)*S+2*(S/1000000000000) ≤ r*((2+3/(1000000000000-1))*S) := by
    nlinarith only [hlow]
  nlinarith only [hcost,hH,hA,hlast,hindex,hcharge]

local macro "a29Transfer%" n:ident : term =>
  pure <| Lean.mkIdent (Lean.mkPrivateNameCore `New.Reduction.OneSidedBound n.getId)

def cost : ℝ := 2+3/(1000000000000-1)
def grid : ℝ := cost*(100001/100000:ℝ)^4
def continuum : ℝ := grid*(100000/99999:ℝ)

/-- Exact fixed cutoffs of the A29 integer and real-scale transfers after the
new determinant price, retaining the additive term. -/
theorem signed_fixed (raw : Hybrid.Supply) (P : Parameters) {ε δ : ℝ}
    (hδ : 0<δ) (hδε : δ≤ε) (hε : ε<1/100) :
    ∀ᶠ y : ℝ in atTop, primeRemainder P.d P.q₀ y ≤
      (continuum*P.q₀.totient+16)*y^(-1/2+4*ε+δ) := by
  have gr : ∀ᶠ x : ℕ in atTop, primeRemainder P.d P.q₀ x ≤
      (grid*P.q₀.totient+2)*(x:ℝ)^(-1/2+4*ε+δ) := by
    apply (a29Transfer% New.integer_bound_of_cost) P (C:=cost)
      (by norm_num [cost]) (by rfl) _ hδ hδε hε
    filter_upwards [eventually_exists_separate_sparse_data P hδ hδε hε] with x ⟨D,hx,hL,hm,hX,hu⟩
    exact ⟨D,hx,hL,hm,hX,hu,determinant D (raw P D)⟩
  exact (a29Transfer% New.real_bound_of_integer) P (Q:=grid) (S:=continuum)
    (by norm_num [grid,cost]) le_rfl gr hδ hδε hε

/-- Conductor-uniform coefficient with the actual minimal totient. -/
theorem signed_uniform (raw : Hybrid.Supply) (P : Parameters) {ε δ : ℝ}
    (hδ : 0<δ) (hδε : δ≤ε) (hε : ε<1/100) :
    ∀ᶠ y : ℝ in atTop, primeRemainder P.d P.q₀ y ≤
      ((continuum+16/3840)*P.q₀.totient)*y^(-1/2+4*ε+δ) := by
  have hφ : Nat.totient 18480 = 3840 := by
    rw [show (18480:ℕ) = 16*3*5*7*11 by decide,
      Nat.totient_mul (m:=16*3*5*7) (n:=11) (by decide),
      Nat.totient_mul (m:=16*3*5) (n:=7) (by decide),
      Nat.totient_mul (m:=16*3) (n:=5) (by decide),
      Nat.totient_mul (m:=16) (n:=3) (by decide)]
    decide
  have hd := Nat.le_of_dvd (Nat.totient_pos.mpr (NeZero.pos P.q₀)) (Nat.totient_dvd_of_dvd P.dvd_q₀)
  rw [hφ] at hd
  have hq : (3840:ℝ) ≤ P.q₀.totient := by exact_mod_cast hd
  filter_upwards [signed_fixed raw P hδ hδε hε,eventually_ge_atTop (0:ℝ)] with y h hy
  apply h.trans (mul_le_mul_of_nonneg_right _ (rpow_nonneg hy _))
  linarith only [hq]


end TrackA37.Rounding
