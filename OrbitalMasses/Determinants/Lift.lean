import OrbitalMasses.OrbitalGeometry.Flags
import Lib.LocalGL.Iwahori.ParahoricStructure
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement

noncomputable section
namespace New.Floors.A34Lift
open Matrix IsLocalRing A34Flags
open scoped Classical
variable {R K I : Type*} [CommRing R] [IsLocalRing R] [Field K] [Fintype I] [DecidableEq I]

/-- The denominator-cleared elementary transport over an actual local ring.
If either residue product vanishes, both integral transport matrices are
invertible. Their exact intertwining identity holds over the ambient field. -/
theorem lift_intertwining (D : Matrix I I R) (N : Matrix I I (ResidueField R))
    (hzero : D.map (residue R) * N = 0 ∨ N * D.map (residue R) = 0)
    (φ : R →+* K) {x : Matrix I I K} {d : K} (hd : d ≠ 0) (hx : D.map φ = d • x) :
    ∃ U V : GL I R,
      U.val.map (residue R) = 1 + D.map (residue R) * N ∧
      V.val.map (residue R) = 1 + N * D.map (residue R) ∧
      U.val.map φ * x = x * V.val.map φ := by
  choose E hE using fun i j ↦ residue_surjective (N i j)
  let B : Matrix I I R := Matrix.of E
  have hB : B.map (residue R) = N := Matrix.ext (fun i j ↦ hE i j)
  let U := 1 + D*B
  let V := 1 + B*D
  have hU : U.map (residue R) = 1+D.map (residue R)*N := by
    simp [U,Matrix.map_add,Matrix.map_mul,hB]
  have hV : V.map (residue R) = 1+N*D.map (residue R) := by
    simp [V,Matrix.map_add,Matrix.map_mul,hB]
  have hdet : U.det = V.det := det_one_add_mul_comm D B
  have hunit (M : Matrix I I R) (h : M.map (residue R) = 1) : IsUnit M.det := by
    apply (residue_ne_zero_iff_isUnit _).mp
    rw [RingHom.map_det]
    change (M.map (residue R)).det ≠ 0
    rw [h,det_one]
    exact one_ne_zero
  have hdU : IsUnit U.det := by
    rcases hzero with h | h
    · exact hunit U (by simpa [h] using hU)
    · rw [hdet]
      exact hunit V (by simpa [h] using hV)
  have hdV : IsUnit V.det := hdet ▸ hdU
  have hu := (isUnit_iff_isUnit_det U).2 hdU
  have hv := (isUnit_iff_isUnit_det V).2 hdV
  refine ⟨hu.unit,hv.unit,?_,?_,?_⟩
  · simpa only [IsUnit.unit_spec] using hU
  · simpa only [IsUnit.unit_spec] using hV
  simp only [IsUnit.unit_spec]
  have he : U*D = D*V := by simp [U,V,Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc]
  have hm := congrArg (fun M : Matrix I I R ↦ M.map φ) he
  simp only [Matrix.map_mul,hx,Matrix.mul_smul,Matrix.smul_mul] at hm
  exact (smul_right_injective _ hd) hm

private theorem dual_coordinates {k : Type*} [Field k] (f : (I → k) →ₗ[k] k) (v : I → k) :
    (fun i ↦ f (Pi.single i 1)) ⬝ᵥ v = f v := by
  have hsum : ∑ i : I, v i • Pi.single i (1:k) = v := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  rw [← hsum, map_sum]
  rw [hsum]
  exact Finset.sum_congr rfl (fun i _ ↦ by simp [mul_comm])

private theorem dual_matrix_zero {k : Type*} [Field k] (L : Matrix I I k)
    (f : (I → k) →ₗ[k] k) (hf : LinearMap.range L.mulVecLin ≤ f.ker) :
    (fun i ↦ f (Pi.single i 1)) ᵥ* L = 0 := by
  funext j
  change (fun i ↦ f (Pi.single i 1)) ⬝ᵥ L.col j = 0
  rw [dual_coordinates]
  exact hf ⟨Pi.single j 1,Matrix.mulVec_single_one L j⟩

/-- The complete residue-flag obstruction with its integral transporting
matrices. The field matrix need not be known in elementary-divisor form. -/
theorem strict_symbol_zero_of_integral_stabilizers {𝔰 : Shape}
    (D : Matrix 𝔰.BesselIndex 𝔰.BesselIndex R) (φ : R →+* K)
    {x : Matrix 𝔰.BesselIndex 𝔰.BesselIndex K} {d : K} (hd : d ≠ 0) (hx : D.map φ = d • x)
    (c : Fin (2*𝔰.ϱ) → ResidueField R) (hc : ∀ j, c j ≠ 0)
    {ψ : AddChar (ResidueField R) ℂ} (hψ : ∃ a, ψ a ≠ 1)
    (hstrict : ∀ i j, BesselIndex.level j ≤ BesselIndex.level i → D.map (residue R) i j = 0)
    (hleft : ∀ U V : GL 𝔰.BesselIndex R, U.val.map φ * x = x * V.val.map φ →
      V.val.map (residue R) = 1 →
      (∀ i j, BesselIndex.level j ≤ BesselIndex.level i →
        U.val.map (residue R) i j = (1 : Matrix _ _ (ResidueField R)) i j) →
      spineCharacter ψ (hookNode 𝔰) c (U.val.map (residue R)) = 1)
    (hright : ∀ U V : GL 𝔰.BesselIndex R, U.val.map φ * x = x * V.val.map φ →
      U.val.map (residue R) = 1 →
      (∀ i j, BesselIndex.level j ≤ BesselIndex.level i →
        V.val.map (residue R) i j = (1 : Matrix _ _ (ResidueField R)) i j) →
      spineCharacter ψ (hookNode 𝔰) c (V.val.map (residue R)) = 1) :
    D.map (residue R) = 0 := by
  let L := D.map (residue R)
  apply two_sided_hook_character_forces_zero L c hc hψ hstrict
  · intro v hv f hf hu
    let l := fun i ↦ f (Pi.single i 1)
    obtain ⟨a,ha⟩ := hv
    change L *ᵥ a = v at ha
    have hz : vecMulVec a l * L = 0 := by
      rw [vecMulVec_mul,show l ᵥ* L = 0 from dual_matrix_zero L f hf,vecMulVec_zero]
    have hother : L * vecMulVec a l = vecMulVec v l := by rw [mul_vecMulVec,ha]
    obtain ⟨U,V,hU,hV,hx'⟩ := lift_intertwining D (vecMulVec a l) (.inr hz) φ hd hx
    change U.val.map (residue R) = 1 + L * _ at hU
    rw [hother] at hU
    have h := hleft U V hx' (by simpa [L] using hV.trans (by change 1+vecMulVec a l * L=1; rw [hz,add_zero])) (by
      intro i j hij
      rw [hU]
      change _ + v i * f (Pi.single j 1) = _
      rw [hu i j hij,add_zero])
    simpa only [hU] using h
  · intro v hv f hf hu
    let l := fun i ↦ f (Pi.single i 1)
    obtain ⟨a,ha⟩ := hv
    change Lᵀ *ᵥ a = v at ha
    rw [mulVec_transpose] at ha
    have hld : L *ᵥ l = 0 := by simpa only [vecMul_transpose] using dual_matrix_zero Lᵀ f hf
    have hz : L * vecMulVec l a = 0 := by rw [mul_vecMulVec,hld,zero_vecMulVec]
    have hother : vecMulVec l a * L = vecMulVec l v := by rw [vecMulVec_mul,ha]
    obtain ⟨U,V,hU,hV,hx'⟩ := lift_intertwining D (vecMulVec l a) (.inl hz) φ hd hx
    change V.val.map (residue R) = 1 + vecMulVec l a * L at hV
    rw [hother] at hV
    have h := hright U V hx' (hU.trans (by change 1+L * vecMulVec l a=1; rw [hz,add_zero])) (by
      intro i j hij
      rw [hV]
      change _ + f (Pi.single i 1) * v j = _
      rw [mul_comm (f _),hu j i (Nat.sub_le_sub_left hij _),add_zero])
    simpa only [hV,transpose_add,transpose_one,transpose_vecMulVec] using h

/-- Replace an integral invertible lift of an upper-unitriangular residue
matrix by an actually upper-unitriangular integral element, without changing
its principal congruence class. -/
theorem upper_representative (lev : I → ℕ) (U : GL I R)
    (hupper : ∀ i j, lev j ≤ lev i → U.val.map (residue R) i j = (1 : Matrix _ _ _) i j) :
    ∃ u ∈ unitriangular lev R, u.val.map (residue R) = U.val.map (residue R) := by
  classical
  let B : Matrix I I R := Matrix.of fun i j ↦ if lev j ≤ lev i then (1 : Matrix I I R) i j else U.val i j
  have hred : B.map (residue R) = U.val.map (residue R) := by
    ext i j
    by_cases hij : lev j ≤ lev i
    · change residue R (if lev j ≤ lev i then (1 : Matrix I I R) i j else U.val i j) = _
      rw [ite_eq_left hij, hupper i j hij]
      by_cases e : i = j <;> simp [Matrix.one_apply,e]
    · simp [B,hij]
  have hu : IsUnit B := by
    apply (isUnit_iff_isUnit_det _).2
    apply (residue_ne_zero_iff_isUnit _).mp
    rw [RingHom.map_det]
    change (B.map (residue R)).det ≠ 0
    rw [hred]
    have hdet := ((isUnit_iff_isUnit_det _).1 U.isUnit).map (residue R)
    exact (show IsUnit (U.val.map (residue R)).det by simpa [RingHom.map_det] using hdet).ne_zero
  refine ⟨hu.unit,?_,?_⟩
  · intro i j hij
    change hu.unit.val i j = _
    rw [IsUnit.unit_spec]
    simp [B,hij]
  · simpa only [IsUnit.unit_spec] using hred

/-- A kernel with the actual principal-level translation law and the two
integral unipotent covariances must vanish at every nonzero strictly-upper
leading symbol. All tests below are on integral unipotents and their residue
character, including when x itself is outside the integral group. -/
theorem kernel_zero_of_strict_leading_symbol {𝔰 : Shape}
    (D : Matrix 𝔰.BesselIndex 𝔰.BesselIndex R) (φ : R →+* K)
    (x : GL 𝔰.BesselIndex K) {d : K} (hd : d ≠ 0) (hx : D.map φ = d • x.val)
    (c : Fin (2*𝔰.ϱ) → ResidueField R) (hc : ∀ j, c j ≠ 0)
    {ψ : AddChar (ResidueField R) ℂ} (hψ : ∃ a, ψ a ≠ 1)
    (hne : D.map (residue R) ≠ 0)
    (hstrict : ∀ i j, BesselIndex.level j ≤ BesselIndex.level i → D.map (residue R) i j = 0)
    (Q : GL 𝔰.BesselIndex K → ℂ)
    (hlevel : ∀ k l : GL 𝔰.BesselIndex R, GeneralLinearGroup.map (residue R) k = 1 →
      GeneralLinearGroup.map (residue R) l = 1 →
      Q (GeneralLinearGroup.map φ k * x * GeneralLinearGroup.map φ l) = Q x)
    (hleft : ∀ u ∈ unitriangular BesselIndex.level R,
      Q (GeneralLinearGroup.map φ u * x) =
        spineCharacter ψ (hookNode 𝔰) c (u.val.map (residue R)) * Q x)
    (hright : ∀ u ∈ unitriangular BesselIndex.level R,
      Q (x * GeneralLinearGroup.map φ u) =
        Q x * spineCharacter ψ (hookNode 𝔰) c (u.val.map (residue R))) : Q x = 0 := by
  classical
  by_contra hQ
  apply hne
  apply strict_symbol_zero_of_integral_stabilizers D φ hd hx c hc hψ hstrict
  · intro U V he hV htri
    obtain ⟨u,hu,hred⟩ := upper_representative BesselIndex.level U htri
    have he' : GeneralLinearGroup.map φ U*x = x*GeneralLinearGroup.map φ V := Units.ext he
    have hred' : GeneralLinearGroup.map (residue R) u = GeneralLinearGroup.map (residue R) U :=
      Units.ext hred
    have hk : GeneralLinearGroup.map (residue R) (u*U⁻¹) = 1 := by simp [hred']
    have hz := hlevel (u*U⁻¹) V hk (Units.ext hV)
    rw [mul_assoc,← he',← mul_assoc,← map_mul] at hz
    simp only [inv_mul_cancel_right] at hz
    rw [hleft u hu,hred] at hz
    exact (mul_left_inj' hQ).mp (hz.trans (one_mul _).symm)
  · intro U V he hU htri
    obtain ⟨u,hu,hred⟩ := upper_representative BesselIndex.level V htri
    have he' : GeneralLinearGroup.map φ U*x = x*GeneralLinearGroup.map φ V := Units.ext he
    have hred' : GeneralLinearGroup.map (residue R) u = GeneralLinearGroup.map (residue R) V :=
      Units.ext hred
    have hl : GeneralLinearGroup.map (residue R) (V⁻¹*u) = 1 := by simp [hred']
    have hz := hlevel U (V⁻¹*u) (Units.ext hU) hl
    rw [he',mul_assoc,← map_mul] at hz
    simp only [mul_inv_cancel_left] at hz
    rw [hright u hu,hred] at hz
    exact (mul_right_inj' hQ).mp (hz.trans (mul_one _).symm)

open Valued WithZero in
/-- Over the actual valuation ring a nonintegral upper-unitriangular matrix
has a nonzero strictly upper leading symbol: divide by an entry of maximal
valuation. No choice of Smith decomposition or a prescribed uniformizer is needed. -/
theorem exists_strict_symbol_of_nonintegral {F : Type*} [Field F] [Valued F ℤᵐ⁰]
    (lev : I → ℕ) (u : GL I F) (hu : u ∈ unitriangular lev F) (hbad : u ∉ intGL I 𝒪[F]) :
    ∃ (d : F) (D : Matrix I I 𝒪[F]), d ≠ 0 ∧ D.map 𝒪[F].subtype = d • u.val ∧
      D.map (residue 𝒪[F]) ≠ 0 ∧ ∀ i j, lev j ≤ lev i → D.map (residue 𝒪[F]) i j = 0 := by
  classical
  obtain ⟨i,j,hij⟩ : ∃ i j, 1 < v (u.val i j) := by
    by_contra! h
    apply hbad
    exact mem_intGL_iff_det.mpr ⟨h,by rw [det_eq_one_of_unitriangular hu,map_one]⟩
  let t : I × I → ℤᵐ⁰ := fun p ↦ v (u.val p.1 p.2)
  obtain ⟨p,_,hp⟩ := Finset.exists_max_image Finset.univ t ⟨(i,j), Finset.mem_univ _⟩
  let a := u.val p.1 p.2
  have ha : 1 < v a := hij.trans_le (hp (i,j) (Finset.mem_univ _))
  have ha0 : a ≠ 0 := by intro hz; simp [hz] at ha
  have hval (s t : I) : a⁻¹ * u.val s t ∈ 𝒪[F] := by
    rw [v.mem_integer_iff,map_mul,map_inv₀]
    exact (inv_mul_le_one₀ (zero_lt_one.trans ha)).2 (hp (s,t) (Finset.mem_univ _))
  let D : Matrix I I 𝒪[F] := Matrix.of fun s t ↦ ⟨a⁻¹ * u.val s t,hval s t⟩
  refine ⟨a⁻¹,D,inv_ne_zero ha0,rfl,?_,?_⟩
  · intro hz
    have h := congrFun (congrFun hz p.1) p.2
    have h1 : D p.1 p.2 = 1 := Subtype.ext (inv_mul_cancel₀ ha0)
    change residue 𝒪[F] (D p.1 p.2) = 0 at h
    simp [h1] at h
  · intro s t hle
    apply residue_eq_zero_iff_valuation_lt_one.mpr
    change v (a⁻¹ * u.val s t) < 1
    rw [hu s t hle]
    by_cases he : s = t
    · subst t
      rw [Matrix.one_apply_eq,mul_one,map_inv₀]
      exact inv_lt_one_of_one_lt₀ ha
    · simp [Matrix.one_apply_ne he]

open Valued WithZero in
/-- First-level compact-support implication on the whole noncompact unipotent
group of a split valued field, from the integral double-coset and phase laws. -/
theorem kernel_zero_on_nonintegral_hook {F : Type*} [Field F] [Valued F ℤᵐ⁰] {𝔰 : Shape}
    (x : GL 𝔰.BesselIndex F) (hx : x ∈ unitriangular BesselIndex.level F) (hn : x ∉ intGL _ 𝒪[F])
    (c : Fin (2*𝔰.ϱ) → ResidueField 𝒪[F]) (hc : ∀ j, c j ≠ 0)
    {ψ : AddChar (ResidueField 𝒪[F]) ℂ} (hψ : ∃ a, ψ a ≠ 1) (Q : GL 𝔰.BesselIndex F → ℂ)
    (hlevel : ∀ k l : GL 𝔰.BesselIndex 𝒪[F], GeneralLinearGroup.map (residue 𝒪[F]) k = 1 →
      GeneralLinearGroup.map (residue 𝒪[F]) l = 1 →
      Q (GeneralLinearGroup.map 𝒪[F].subtype k * x * GeneralLinearGroup.map 𝒪[F].subtype l) = Q x)
    (hleft : ∀ u ∈ unitriangular BesselIndex.level 𝒪[F],
      Q (GeneralLinearGroup.map 𝒪[F].subtype u * x) =
        spineCharacter ψ (hookNode 𝔰) c (u.val.map (residue 𝒪[F])) * Q x)
    (hright : ∀ u ∈ unitriangular BesselIndex.level 𝒪[F],
      Q (x * GeneralLinearGroup.map 𝒪[F].subtype u) =
        Q x * spineCharacter ψ (hookNode 𝔰) c (u.val.map (residue 𝒪[F]))) : Q x = 0 := by
  obtain ⟨d,D,hd,hD,hne,hstrict⟩ := exists_strict_symbol_of_nonintegral BesselIndex.level x hx hn
  exact kernel_zero_of_strict_leading_symbol D 𝒪[F].subtype x hd hD c hc hψ hne hstrict Q hlevel hleft hright

open Valued WithZero in
/-- The split first-level compact support criterion on all of GL. Its only
kernel inputs are support on principal double cosets meeting U, translation
invariance by that principal level, and the two integral hook phase laws. -/
theorem kernel_zero_off_integral {F : Type*} [Field F] [Valued F ℤᵐ⁰] {𝔰 : Shape}
    (c : Fin (2*𝔰.ϱ) → ResidueField 𝒪[F]) (hc : ∀ j, c j ≠ 0)
    {ψ : AddChar (ResidueField 𝒪[F]) ℂ} (hψ : ∃ a, ψ a ≠ 1) (Q : GL 𝔰.BesselIndex F → ℂ)
    (hsupp : ∀ x, Q x ≠ 0 → ∃ k l : GL 𝔰.BesselIndex 𝒪[F],
      GeneralLinearGroup.map (residue 𝒪[F]) k = 1 ∧ GeneralLinearGroup.map (residue 𝒪[F]) l = 1 ∧
      ∃ u ∈ unitriangular BesselIndex.level F,
        x = GeneralLinearGroup.map 𝒪[F].subtype k * u * GeneralLinearGroup.map 𝒪[F].subtype l)
    (hlevel : ∀ k l : GL 𝔰.BesselIndex 𝒪[F], GeneralLinearGroup.map (residue 𝒪[F]) k = 1 →
      GeneralLinearGroup.map (residue 𝒪[F]) l = 1 → ∀ x,
      Q (GeneralLinearGroup.map 𝒪[F].subtype k * x * GeneralLinearGroup.map 𝒪[F].subtype l) = Q x)
    (hleft : ∀ u ∈ unitriangular BesselIndex.level 𝒪[F], ∀ x,
      Q (GeneralLinearGroup.map 𝒪[F].subtype u * x) =
        spineCharacter ψ (hookNode 𝔰) c (u.val.map (residue 𝒪[F])) * Q x)
    (hright : ∀ u ∈ unitriangular BesselIndex.level 𝒪[F], ∀ x,
      Q (x * GeneralLinearGroup.map 𝒪[F].subtype u) =
        Q x * spineCharacter ψ (hookNode 𝔰) c (u.val.map (residue 𝒪[F])))
    (x : GL 𝔰.BesselIndex F) (hx : x ∉ intGL _ 𝒪[F]) : Q x = 0 := by
  by_contra hne
  obtain ⟨k,l,hk,hl,u,hu,rfl⟩ := hsupp x hne
  have hn : u ∉ intGL _ 𝒪[F] := fun hm ↦ hx (mul_mem (mul_mem ⟨k,rfl⟩ hm) ⟨l,rfl⟩)
  apply hne
  rw [hlevel k l hk hl]
  exact kernel_zero_on_nonintegral_hook u hu hn c hc hψ Q (fun a b ha hb ↦ hlevel a b ha hb u)
    (fun a ha ↦ hleft a ha u) (fun a ha ↦ hright a ha u)

end New.Floors.A34Lift
