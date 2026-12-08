-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.FourierAnalysis.KrylovFourierAtoms
import OrbitalMasses.FourierAnalysis.KrylovFourierPhysical
import OrbitalMasses.OrbitalGeometry.CompactOrbital

noncomputable section
namespace TrackA42.FirstSpine
open Matrix New A32.StructuralCharacters A32.StructuralAffine
open A32.AnalyticConjugacyTransfer A32.AnalyticCoinducedCharacter
open A32.AnalyticFourierIntertwiners A32.AnalyticMatrixLittleGroup
open A32.AnalyticHookAmbientConsumer A32.AnalyticMiddleRightBridge
open A32.StructuralFinite TrackA42.MatrixFourier
open scoped Classical
attribute [local instance low] Fintype.ofFinite
variable {K κ : Type} [Field K] [Fintype K] [Fintype κ] [DecidableEq κ]

omit [Fintype K] in
/-- Coordinate action on a basis vector reduces the mirabolic identification
to equality of whole matrix columns, including all rows at the middle block. -/
theorem actual_first_stabilizer (n : ℕ) (ψ : AddChar K ℂ) (hψ : ψ.IsPrimitive) :
    (MulAction.stabilizer (GL (SplitIndex (n+1) (κ ⊕ Unit)) K)
        (Pi.single (Sum.inl (0 : Fin (n+1))) 1 : SplitIndex (n+1) (κ ⊕ Unit) → K)).map (hookGLReindex (κ:=κ) (n+1)).toMonoidHom =
        initialHookP (I:=κ ⊕ Fin (n+2)) (n:=n) ψ := by
  let e := hookGLReindex (K:=K) (κ:=κ) (n+1)
  let f := hookIndexEquiv (κ:=κ) (n+1)
  let t : (κ ⊕ Fin (n+2)) ⊕ Fin (n+1) := Sum.inr 0
  have eqv (g : GL (SplitIndex (n+1) (κ ⊕ Unit)) K) :
      g ∈ MulAction.stabilizer _ (Pi.single (f t) 1 : SplitIndex (n+1) (κ ⊕ Unit) → K) ↔
       e g ∈ initialHookP (I:=κ ⊕ Fin (n+2)) (n:=n) ψ := by
    rw [mem_littleGroup_iff ψ hψ]
    change g.val *ᵥ Pi.single (f t) 1 = _ ↔ (e g).val *ᵥ Pi.single t 1 = _
    simp only [mulVec_single_one,funext_iff]
    have ec (x) : (Pi.single (f t) 1 : SplitIndex (n+1) (κ ⊕ Unit) → K) (f x) = (Pi.single t 1 : (κ ⊕ Fin (n+2)) ⊕ Fin (n+1) → K) x := by
      by_cases hx : x=t
      · subst x; simp
      · simp [hx]
    constructor
    · intro hg x
      exact (hg (f x)).trans (ec x)
    · intro hg x
      obtain ⟨z,rfl⟩ := f.surjective x
      exact (hg z).trans (ec z).symm
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    apply (eqv x).mp hx
  · intro hy
    refine ⟨e.symm y,(eqv _).mpr ?_,e.apply_symm_apply _⟩
    rwa [e.apply_symm_apply]

set_option maxHeartbeats 1100000 in
theorem ordered_first_energy (h : ℕ) (hh : 1 ≤ h) (ψ : AddChar K ℂ) (hψ : ψ.IsPrimitive)
    (c : Fin h → K) (hc : ∀ j, c j ≠ 0) :
    let f := characterZeroExtension
      (New.unitriangular (leftBlockLevel (n := h) (hookBaseLevel (κ := κ) (h := h))) K)
      (leftTowerCharacter ψ hookBaseLevel
        (fun a : Fin h => Sum.inr a.castSucc) (fun a : Fin h => Sum.inr a.succ)
        c (fun _ => rfl) (Sum.inr (0 : Fin (h+1))) rfl (fun _ => 1) h)
    countingEnergy (conjugacyAverage (MulAction.stabilizer (GL (SplitIndex h (κ ⊕ Unit)) K)
        (Pi.single (Sum.inl (⟨0,hh⟩ : Fin h)) 1 : SplitIndex h (κ ⊕ Unit) → K)) (fun g ↦ f (hookGLReindex h g))) =
      (Nat.card (New.unitriangular (New.BesselIndex.level (ϱ := h) (μ := κ ⊕ Unit)) K) : ℝ)^2 *
        Nat.card (vectorMirabolic (K:=K) (Z:=κ ⊕ Fin 0 → K)) /
        Nat.card (vectorMirabolic (K:=K) (Z:=((κ ⊕ Fin (h+1)) ⊕ Fin (h-1)) → K)) := by
  intro f
  cases h with
  | zero => omega
  | succ n =>
    let e := hookGLReindex (K:=K) (κ:=κ) (n+1)
    let H := MulAction.stabilizer (GL (SplitIndex (n+1) (κ ⊕ Unit)) K) (Pi.single (Sum.inl (0 : Fin (n+1))) 1 : SplitIndex (n+1) (κ ⊕ Unit) → K)
    have transport := reindex_subgroup_energy e H (fun g ↦ f (e g))
    have hf : (fun g ↦ f (e g)) ∘ e.symm = f := by funext y; simp
    rw [hf] at transport
    have he : H.map e.toMonoidHom = initialHookP (I:=κ ⊕ Fin (n+2)) (n:=n) ψ :=
      actual_first_stabilizer n ψ hψ
    rw [he] at transport
    have hr := TrackA33.alignedMirabolic_countingEnergy (I:=κ) ψ hψ c hc (fun _ ↦ 1) n (fun _ _ ↦ one_ne_zero)
    rw [initialHookP_card ψ hψ] at hr
    change _ = (Nat.card (New.unitriangular (leftBlockLevel (n := n+1) (hookBaseLevel (κ:=κ) (h:=n+1))) K):ℝ)^2 / _ * _ at hr
    rw [hookUnitriangular_card] at hr
    exact transport.trans (hr.trans (div_mul_eq_mul_div _ _ _))

end TrackA42.FirstSpine

namespace New.Filling
open Matrix NumberField Finset A32.StructuralCharacters A32.StructuralAffine
open TrackA42.MatrixFourier TrackA42.FirstSpine
open A32.StructuralFinite A32.AnalyticConjugacyTransfer A32.AnalyticCoinducedCharacter
open scoped Classical
attribute [local instance low] Fintype.ofFinite
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

def a42SpineStart {K : Type*} [Field K] : 𝔰.BesselIndex → K :=
  Pi.single (Sum.inl (⟨0,by have := S.ten_pow_five_le_varrho; omega⟩ : Fin 𝔰.ϱ)) 1

set_option maxHeartbeats 1000000 in
theorem a42FirstSpinePhysicalEnergy (i : Fin 2) (w : S.chosenPlaces i) :
    let K := ResField w.val
    let G := GL 𝔰.BesselIndex K
    countingEnergy (conjugacyAverage (MulAction.stabilizer G (S.a42SpineStart (K:=K))) (fun s ↦
      S.reducedChar (Pi.mulSingle i (Pi.mulSingle w
        (S.a32FullMiddleShear*s*(S.a32FullMiddleShear)⁻¹))))) ≤
        1+4/(S.levelPrime i:ℝ)^(𝔰.k+1) := by
  intro K G
  have hh : 1 ≤ 𝔰.ϱ := by have := S.ten_pow_five_le_varrho; omega
  obtain ⟨ψ,hψ,hchar⟩ := S.exists_a32PrimitiveActualTowerCharacter i w
  have he := ordered_first_energy (κ:=𝔰.κ) 𝔰.ϱ hh ψ hψ (S.a32RightCoefficient (K:=K))
    (S.a32RightCoefficient_ne_zero i w)
  have hf : (fun s : G ↦ S.reducedChar (Pi.mulSingle i (Pi.mulSingle w
      (S.a32FullMiddleShear*s*(S.a32FullMiddleShear)⁻¹)))) =
    (fun s ↦ characterZeroExtension (New.unitriangular (leftBlockLevel (n := 𝔰.ϱ)
      (hookBaseLevel (κ:=𝔰.κ) (h:=𝔰.ϱ))) K) (S.a32OrderedHookCharacter ψ) (hookGLReindex 𝔰.ϱ s)) :=
    funext hchar
  rw [hf]
  apply (le_of_eq he).trans
  have hr := A32.MirabolicIndexCard.actual_hook_ratio (K:=K) 𝔰 hh
  rw [←Nat.card_eq_fintype_card,S.card_resField_eq_levelPrime,inv_pow] at hr
  simp only [div_eq_mul_inv] at hr ⊢
  linarith only [hr]

theorem a42NonzeroOrbitCard (i : Fin 2) (w : S.chosenPlaces i)
    (a : 𝔰.BesselIndex → ResField w.val) (ha : a ≠ 0) :
    (Fintype.card (MulAction.orbit (GL 𝔰.BesselIndex (ResField w.val)) a):ℝ) =
      (S.levelPrime i:ℝ)^(𝔰.k+2*𝔰.ϱ+1)-1 := by
  have hi := New.index_stabilizer_GL_vector ha
  rw [MulAction.index_stabilizer,←Nat.card_coe_set_eq,Nat.card_eq_fintype_card,
    S.card_resField_eq_levelPrime] at hi
  have hd : Fintype.card 𝔰.BesselIndex = 𝔰.k+2*𝔰.ϱ+1 := by simp +arith
  have hq : 0 < S.levelPrime i := by rw [←S.card_resField_eq_levelPrime i w]; exact Nat.card_pos
  rw [hd] at hi
  rw [hi,Nat.cast_sub (Nat.one_le_pow _ _ hq)]
  push_cast
  rfl

set_option maxHeartbeats 1000000 in
theorem a42AlignedFramePrice (i : Fin 2) (w : S.chosenPlaces i) :
    let K := ResField w.val
    let W := strictSpace (K:=K) (BesselIndex.level : 𝔰.BesselIndex → ℕ)
    let a := S.a42SpineStart (K:=K)
    let q : ℝ := S.levelPrime i
    (∑ Y : Matrix 𝔰.BesselIndex 𝔰.BesselIndex K,
      ∑ v : 𝔰.BesselIndex → K, (frameDensity adAction a (signal W (S.a42HookN K)) Y v)^2) /
        Fintype.card (Matrix 𝔰.BesselIndex 𝔰.BesselIndex K) ≤
          (1+4/q^(𝔰.k+1))/(q^(𝔰.k+2*𝔰.ϱ+1)-1) := by
  intro K W a q
  have ha : a ≠ 0 := by
    intro hz
    have hh := congrFun hz (Sum.inl (⟨0,by have := S.ten_pow_five_le_varrho; omega⟩ : Fin 𝔰.ϱ))
    simp [a,a42SpineStart] at hh
  have hc := S.a42NonzeroOrbitCard i w a ha
  have primary := (le_of_eq (S.a42MarkedPhysicalCollision i w a)).trans (S.a42FirstSpinePhysicalEnergy i w)
  have hcpos : 0 < (Fintype.card (MulAction.orbit (GL 𝔰.BesselIndex K) a):ℝ) := by
    have : Nonempty (MulAction.orbit (GL 𝔰.BesselIndex K) a) := ⟨⟨a,MulAction.mem_orbit_self a⟩⟩
    exact_mod_cast Fintype.card_pos
  apply (le_div_iff₀ (hc ▸ hcpos)).mpr
  rw [←hc,mul_comm]
  exact primary

end New.Filling
