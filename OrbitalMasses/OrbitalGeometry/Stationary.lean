-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import New.Spanning.Frames.BesselVector

noncomputable section
namespace New.Floors
open Matrix MeasureTheory FloorGroups IntegralPlace
open scoped Classical
variable {A : Type} {𝔰 : Shape} [SemilocalField A] [StarRing A] [P : IntegralPlace A]
  {T : 𝔰.Form A} (μ : Measure T.G) {g : Aˣ}

/-- The principal-level integral in the original filling measure convention. -/
abbrev levelOrbital (g : Aˣ) (x : T.G) : ℂ :=
  ∫ y in (unitaryLevel P.integers g T.splitGram : Set T.G),
    extendedBesselChar g (y*x*y⁻¹) ∂μ

theorem levelOrbital_eq_left_integral (x : T.G) :
    levelOrbital μ g x = ∫ y in (unitaryLevel P.integers g T.splitGram : Set T.G),
      extendedBesselChar g (y*x) ∂μ := by
  apply setIntegral_congr_fun unitaryLevel_open_compact.1.measurableSet
  intro y hy
  exact extendedBesselChar_mul_of_mem_unitaryLevel (inv_mem hy)

variable [μ.IsMulRightInvariant]

theorem levelOrbital_double_coset {k l : T.G}
    (hk : k ∈ unitaryLevel P.integers g T.splitGram)
    (hl : l ∈ unitaryLevel P.integers g T.splitGram) (x : T.G) :
    levelOrbital μ g (k*x*l) = levelOrbital μ g x := by
  let K : Set T.G := unitaryLevel P.integers g T.splitGram
  have hpre : (fun y : T.G ↦ y*k) ⁻¹' K = K := by
    ext y
    exact mul_mem_cancel_right hk
  have h := (measurePreserving_mul_right μ k).setIntegral_preimage_emb
    (measurableEmbedding_mulRight _) (fun y ↦ extendedBesselChar g (y*x)) K
  rw [hpre] at h
  simp only [levelOrbital_eq_left_integral]
  simpa only [← mul_assoc,extendedBesselChar_mul_of_mem_unitaryLevel hl] using h

variable [μ.IsMulLeftInvariant]

/-- Integral unipotent covariance after principal-level averaging; Haar is
preserved by conjugation and the unipotent normalizes the actual level subgroup. -/
theorem levelOrbital_besselU_left {u : T.G} (hu : u ∈ T.besselU)
    (hK : u ∈ unitaryLevel P.integers 1 T.splitGram) (x : T.G) :
    levelOrbital μ g (u*x) = P.ψ (g⁻¹.val * simpleRootSum u) * levelOrbital μ g x := by
  let K : Set T.G := unitaryLevel P.integers g T.splitGram
  let f : T.G → T.G := fun y ↦ u*y*u⁻¹
  have hpre : f ⁻¹' K = K := by
    ext y
    constructor
    · intro hy
      have h := conj_mem_unitaryLevel (inv_mem hK) (show u*y*u⁻¹ ∈ unitaryLevel P.integers g T.splitGram from hy)
      simpa [K,mul_assoc] using h
    · exact conj_mem_unitaryLevel hK
  have hm : MeasurePreserving f μ μ :=
    (measurePreserving_mul_right μ u⁻¹).comp (measurePreserving_mul_left μ u)
  have he : MeasurableEmbedding f :=
    (measurableEmbedding_mulRight _).comp (measurableEmbedding_mulLeft _)
  have h := hm.setIntegral_preimage_emb he (fun y ↦ extendedBesselChar g (y*(u*x))) K
  rw [hpre] at h
  simp only [levelOrbital_eq_left_integral]
  rw [← h]
  simp only [f,mul_assoc,inv_mul_cancel_left,extendedBesselChar_besselU_mul hu, integral_const_mul]
  rfl


/-- On the right, the integral Bessel group normalizes the principal level.
The covariance follows on the full extension by zero, including its support. -/
theorem extendedBesselChar_besselU_right_integral {u : T.G} (hu : u ∈ T.besselU)
    (hK : u ∈ unitaryLevel P.integers 1 T.splitGram) (y : T.G) :
    extendedBesselChar g (y*u) = extendedBesselChar g y * P.ψ (g⁻¹.val * simpleRootSum u) := by
  have htransfer {v z a : T.G} (h : v⁻¹*z ∈ unitaryLevel P.integers g T.splitGram)
      (ha : a ∈ unitaryLevel P.integers 1 T.splitGram) :
      (v*a)⁻¹ * (z*a) ∈ unitaryLevel P.integers g T.splitGram := by
    simpa [mul_assoc] using conj_mem_unitaryLevel (inv_mem ha) h
  by_cases hx : ∃ v ∈ T.besselU, v⁻¹*y ∈ unitaryLevel P.integers g T.splitGram
  · obtain ⟨v,hv,hk⟩ := hx
    rw [extendedBesselChar_eq (mul_mem hv hu) (htransfer hk hK),extendedBesselChar_eq hv hk,
      simpleRootSum_mul (mem_partialUnitriangularGroup_of_mem_besselU hv)
        (mem_partialUnitriangularGroup_of_mem_besselU hu),mul_add,P.ψ.map_add_eq_mul]
  · rw [extendedBesselChar_eq_zero hx,zero_mul]
    apply extendedBesselChar_eq_zero
    rintro ⟨v,hv,hv'⟩
    exact hx ⟨v*u⁻¹,mul_mem hv (inv_mem hu),by simpa using htransfer hv' (inv_mem hK)⟩

omit [μ.IsMulLeftInvariant] in
/-- The right Cartan stabilizer has the same independent obstruction. -/
theorem levelOrbital_zero_of_besselU_right_stabilizer {u k l x : T.G}
    (hu : u ∈ T.besselU) (hK : u ∈ unitaryLevel P.integers 1 T.splitGram)
    (hk : k ∈ unitaryLevel P.integers g T.splitGram)
    (hl : l ∈ unitaryLevel P.integers g T.splitGram)
    (hcoset : x*u = k*x*l) (hψ : P.ψ (g⁻¹.val * simpleRootSum u) ≠ 1) :
    levelOrbital μ g x = 0 := by
  have h : levelOrbital μ g (x*u) = levelOrbital μ g x * P.ψ (g⁻¹.val * simpleRootSum u) := by
    simp only [levelOrbital_eq_left_integral,← mul_assoc,
      extendedBesselChar_besselU_right_integral hu hK,integral_mul_const]
  rw [hcoset,levelOrbital_double_coset μ hk hl] at h
  exact (mul_eq_zero.mp (show levelOrbital μ g x * (P.ψ (g⁻¹.val * simpleRootSum u) - 1) = 0 by
    rw [mul_sub,mul_one,← h,sub_self])).resolve_right (sub_ne_zero.mpr hψ)


end New.Floors
