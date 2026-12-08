-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.OrbitalGeometry.StructuralActualSingleRoot
import New.A31.ShellLocal

/-! Exact actual local Bessel character, including its zero extension.  The
primitive additive phase is constructed from the recovered adelic self-duality,
not assumed.  This file supplies no finite character-energy inequality. -/
noncomputable section
namespace New.Filling
open NumberField Matrix Floors
open scoped Classical BigOperators
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

theorem a32ReducedChar_rootTuple (Ψ : AddChar S.A32ResidueRing ℂ)
    (hpull : ∀ r : Ô E, Ψ (S.a32ResidueMap r) =
      S.selfDualChar (S.ideleM⁻¹.val * (r : 𝔸f E)))
    {s : S.ResidueGL} (hs : s ∈ S.reducedImage besselU) :
    S.reducedChar s = Ψ (S.a32RootTuple s) := by
  obtain ⟨k,hk,rfl⟩ := hs
  rw [S.reducedChar_at_unipotent k hk]
  exact S.a32UnipotentChar_rootTuple Ψ hpull k

theorem a32SingleRoot_mem (i : Fin 2) (w : S.chosenPlaces i)
    (s : GL 𝔰.BesselIndex (ResField w.val)) :
    Pi.mulSingle i (Pi.mulSingle w s) ∈ S.reducedImage besselU ↔
      s ∈ unitriangular BesselIndex.level (ResField w.val) := by
  rw [S.reducedChar_prime_mem]
  constructor
  · intro h
    simpa using h w
  · intro h v
    by_cases hv : v=w
    · subst v
      simpa using h
    · simp [hv]

/-- Exact B1, with the source's original support and normalization. -/
theorem a32ReducedChar_single (Ψ : AddChar S.A32ResidueRing ℂ)
    (hpull : ∀ r : Ô E, Ψ (S.a32ResidueMap r) =
      S.selfDualChar (S.ideleM⁻¹.val * (r : 𝔸f E)))
    (i : Fin 2) (w : S.chosenPlaces i) (s : GL 𝔰.BesselIndex (ResField w.val)) :
    S.reducedChar (Pi.mulSingle i (Pi.mulSingle w s)) =
      if s ∈ unitriangular BesselIndex.level (ResField w.val) then
        A32.StructuralResidue.coordinateChar Ψ (⟨i,w⟩,false)
          (a32LeftRoot s - a32LeftRoot (S.invAdjoint s))
      else 0 := by
  by_cases hs : s ∈ unitriangular BesselIndex.level (ResField w.val)
  · rw [ite_eq_left hs, S.a32ReducedChar_rootTuple Ψ hpull ((S.a32SingleRoot_mem i w s).2 hs)]
    exact S.a32SingleRoot_phase Ψ hpull i w s
  · rw [ite_eq_right hs, S.reducedChar_off_unipotent]
    exact fun h => hs ((S.a32SingleRoot_mem i w s).1 h)

/-- The exact actual one-site character has an independently constructed
primitive phase. There is no hidden genericity hypothesis in this conclusion. -/
theorem exists_a32PrimitiveActualLocalCharacter (i : Fin 2) (w : S.chosenPlaces i) :
    ∃ ψ : AddChar (ResField w.val) ℂ, ψ.IsPrimitive ∧
      ∀ s : GL 𝔰.BesselIndex (ResField w.val),
        S.reducedChar (Pi.mulSingle i (Pi.mulSingle w s)) =
          if s ∈ unitriangular BesselIndex.level (ResField w.val) then
            ψ (a32LeftRoot s - a32LeftRoot (S.invAdjoint s)) else 0 := by
  obtain ⟨Ψ,hprim,hpull⟩ := S.exists_a32PrimitiveSiteCharacters
  exact ⟨A32.StructuralResidue.coordinateChar Ψ (⟨i,w⟩,false),
    hprim (⟨i,w⟩,false), S.a32ReducedChar_single Ψ hpull i w⟩

end New.Filling
