-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import OrbitalMasses.OrbitalGeometry.AnalyticAdelicKernelBound

/-! Literal integral correction quotient. Multiplication by an ambient unit
d identifies corrections modulo integral vectors with a submodule of the
finite pairing kernel. No saturation or global integer basis is assumed. -/
noncomputable section
set_option maxHeartbeats 800000
namespace A32.AnalyticFiniteKernel
open Matrix New
open scoped Classical
variable {A : Type*} [CommRing A] (O : Subring A) {k r : ℕ}

/-- Corrections η have integral dη and integral Bη. -/
def correctionModule (B : Matrix (Fin r) (Fin k) O) (d : Aˣ) :
    Submodule O (Fin k→A) where
  carrier := {η | (∀j,(d:A)*η j∈O) ∧ ∀i,(B.map O.subtype).mulVec η i∈O}
  zero_mem' := by simp
  add_mem' hx hy := by
    constructor
    · intro j
      simpa only [Pi.add_apply,mul_add] using O.add_mem (hx.1 j) (hy.1 j)
    · intro i
      simpa only [Matrix.mulVec_add,Pi.add_apply] using O.add_mem (hx.2 i) (hy.2 i)
  smul_mem' c η hη := by
    constructor
    · intro j
      simpa [mul_left_comm,O.smul_def] using O.mul_mem c.property (hη.1 j)
    · intro i
      simpa [Matrix.mulVec_smul,O.smul_def] using O.mul_mem c.property (hη.2 i)

/-- Literal integral denominator coordinates dη. -/
def correctionCoordinates (B : Matrix (Fin r) (Fin k) O) (d : Aˣ) :
    correctionModule O B d→ₗ[O](Fin k→O) where
  toFun η j := ⟨(d:A)*η.val j,η.property.1 j⟩
  map_add' x y := by ext j;change (d:A)*(x.val j+y.val j)=(d:A)*x.val j+(d:A)*y.val j;ring
  map_smul' c x := by ext j;change (d:A)*((c:A)*x.val j)=(c:A)*((d:A)*x.val j);ring

def correctionReduction (B : Matrix (Fin r) (Fin k) O) (d : Aˣ) (hd : (d:A)∈O) :
    correctionModule O B d→ₗ[O](Fin k→(O⧸Ideal.span ({⟨d,hd⟩} : Set O))) where
  toFun η := vectorReduction (R:=O) (Ideal.span ({⟨d,hd⟩} : Set O)) k
    (correctionCoordinates O B d η)
  map_add' x y := by rw [map_add,map_add]
  map_smul' c x := by rw [map_smul,map_smul];rfl

/-- The kernel of reduction is exactly the integral correction lattice. -/
theorem correctionReduction_ker (B : Matrix (Fin r) (Fin k) O)
    (d : Aˣ) (hd : (d:A)∈O) :
    (correctionReduction O B d hd).ker =
      (intVectors O (Fin k)).comap (correctionModule O B d).subtype := by
  ext η
  change correctionReduction O B d hd η=0 ↔ _
  rw [funext_iff]
  change (∀j,Ideal.Quotient.mk (Ideal.span ({⟨d,hd⟩}:Set O))
    (⟨(d:A)*η.val j,η.property.1 j⟩:O)=0) ↔ ∀j,η.val j∈O
  constructor
  · intro h j
    obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (h j))
    have he : (d:A)*η.val j=(d:A)*(b:A) := congrArg Subtype.val hb
    have he' : η.val j=(b:A) := by
      have hc:=congrArg (fun x:A => ((d⁻¹:Aˣ):A)*x) he
      simpa only [← mul_assoc,Units.inv_mul,one_mul] using hc
    simpa only [he'] using b.property
  · intro h j
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply Ideal.mem_span_singleton.mpr
    exact ⟨⟨η.val j,h j⟩,rfl⟩

/-- Reduction lands in the actual modular pairing kernel. -/
theorem correctionReduction_range_le (B : Matrix (Fin r) (Fin k) O)
    (d : Aˣ) (hd : (d:A)∈O) :
    (correctionReduction O B d hd).range ≤
      ((B.map (Ideal.Quotient.mk (Ideal.span ({⟨d,hd⟩}:Set O)))).mulVecLin.ker).restrictScalars O := by
  rintro _ ⟨η,rfl⟩
  let I : Ideal O := Ideal.span {⟨d,hd⟩}
  let z : Fin r→O := fun i=>⟨(B.map O.subtype).mulVec η.val i,η.property.2 i⟩
  have he : B.mulVec (correctionCoordinates O B d η) = (⟨d,hd⟩:O) • z := by
    funext i
    apply Subtype.ext
    change O.subtype (B.mulVec (correctionCoordinates O B d η) i) = _
    rw [RingHom.map_mulVec O.subtype B (correctionCoordinates O B d η) i]
    change (B.map O.subtype).mulVec ((d:A) • η.val) i = (d:A)*((B.map O.subtype).mulVec η.val i)
    rw [Matrix.mulVec_smul]
    rfl
  change (B.map (Ideal.Quotient.mk I)).mulVec
      (fun j=>Ideal.Quotient.mk I (correctionCoordinates O B d η j))=0
  funext i
  calc _ = Ideal.Quotient.mk I (B.mulVec (correctionCoordinates O B d η) i) :=
         (RingHom.map_mulVec (Ideal.Quotient.mk I) B (correctionCoordinates O B d η) i).symm
       _ = 0 := by
        rw [he]
        change Ideal.Quotient.mk I ((⟨d,hd⟩:O)*z i)=0
        apply Ideal.Quotient.eq_zero_iff_mem.mpr
        exact Ideal.mem_span_singleton.mpr ⟨z i,rfl⟩

/-- Exact correction quotient count is bounded by the finite modular
pairing kernel. Integral vectors are not assumed primitive in another lattice. -/
theorem correction_quotient_card_le (B : Matrix (Fin r) (Fin k) O)
    (d : Aˣ) (hd : (d:A)∈O)
    [Finite (O⧸Ideal.span ({⟨d,hd⟩}:Set O))] :
    Nat.card ((correctionModule O B d) ⧸
      (intVectors O (Fin k)).comap (correctionModule O B d).subtype) ≤
      Nat.card ((B.map (Ideal.Quotient.mk (Ideal.span ({⟨d,hd⟩}:Set O)))).mulVecLin.ker) := by
  rw [← correctionReduction_ker O B d hd,
    Nat.card_congr (correctionReduction O B d hd).quotKerEquivRange.toEquiv]
  exact Nat.card_le_card_of_injective
    (Submodule.inclusion (correctionReduction_range_le O B d hd))
    (Submodule.inclusion_injective _)

end A32.AnalyticFiniteKernel
