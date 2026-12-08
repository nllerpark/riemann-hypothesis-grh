-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.IntegralGeometry.AnalyticIntegralKernelReduction
import Lib.General.Measure.HaarModulus

/-! Exact bridge from an integral-coordinate matrix cokernel to the source
finite-adelic lattice index. This does not identify it with an archimedean
discriminant; that normalization remains a separate theorem. -/
noncomputable section
namespace A32.AnalyticFiniteKernel
open Matrix New
open scoped Classical
variable {A n : Type*} [CommRing A] (O : Subring A) [Fintype n] [DecidableEq n]

/-- The literal additive inclusion of integral coordinate vectors. -/
def integralVectorInclusion : (n→O)→+(n→A) where
  toFun x i := x i
  map_zero' := rfl
  map_add' _ _ := rfl

omit [Fintype n] [DecidableEq n] in
theorem integralVectorInclusion_range :
    (integralVectorInclusion (n:=n) O).range = (intVectors O n).toAddSubgroup := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact fun i => (y i).property
  · intro hx
    exact ⟨fun i=>⟨x i,hx i⟩,rfl⟩

omit [DecidableEq n] in
theorem integralVectorInclusion_comap_colLattice (G : Matrix n n O) :
    ((colLattice O (G.map O.subtype)).toAddSubgroup).comap
      (integralVectorInclusion (n:=n) O) = G.mulVecLin.range.toAddSubgroup := by
  ext x
  change (∃ y : n→A, (∀ i,y i∈O) ∧
      (G.map O.subtype).mulVec y = fun i=>(x i:A)) ↔ ∃ y : n→O, G.mulVec y=x
  constructor
  · rintro ⟨y,hy,hxy⟩
    let y' : n→O := fun i=>⟨y i,hy i⟩
    refine ⟨y',?_⟩
    funext i
    apply Subtype.ext
    exact (RingHom.map_mulVec O.subtype G y' i).trans (congrFun hxy i)
  · rintro ⟨y,rfl⟩
    refine ⟨fun i=>(y i:A),fun i=>(y i).property,?_⟩
    funext i
    exact (RingHom.map_mulVec O.subtype G y i).symm

omit [DecidableEq n] in
/-- No finiteness assumption is hidden: both sides use cardinal zero for
an infinite quotient, and are literally the same relative index. -/
theorem integral_cokernel_card_eq_index (G : Matrix n n O) :
    Nat.card ((n→O) ⧸ G.mulVecLin.range) =
      submoduleIndex (colLattice O (G.map O.subtype)) (intVectors O n) := by
  have h := AddSubgroup.index_comap (colLattice O (G.map O.subtype)).toAddSubgroup
    (integralVectorInclusion (n:=n) O)
  rw [integralVectorInclusion_range,integralVectorInclusion_comap_colLattice] at h
  exact h

section Index
variable [StarRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [LocallyCompactSpace A] [PolishSpace A] [IsAdelic O]

/-- The exact integral matrix and its ambient invertible realization are
retained. The quotient cardinal is genIndex(det), with no freeness or
saturation assumption on a separate source lattice. -/
theorem integral_cokernel_card_eq_genIndex (G : Matrix n n O) (U : GL n A)
    (hU : G.map O.subtype=U.val) :
    (Nat.card ((n→O) ⧸ G.mulVecLin.range) : ℝ)=genIndex U.val.det := by
  rw [integral_cokernel_card_eq_index,hU]
  apply submoduleIndex_colLattice_intVectors
  intro i j
  have he:=congrFun₂ hU i j
  exact he ▸ (G i j).property

/-- Invertibility over the ambient adelic ring proves finiteness of the
integral Gram cokernel, rather than requiring it as an extra assumption. -/
theorem integral_cokernel_finite (G : Matrix n n O) (U : GL n A)
    (hU : G.map O.subtype=U.val) : Finite ((n→O) ⧸ G.mulVecLin.range) := by
  apply Nat.finite_of_card_ne_zero
  intro hz
  have he:=integral_cokernel_card_eq_genIndex O G U hU
  have hp:0<genIndex U.val.det:=genIndex_pos U.det
  rw [hz,Nat.cast_zero] at he
  linarith
end Index

end A32.AnalyticFiniteKernel
