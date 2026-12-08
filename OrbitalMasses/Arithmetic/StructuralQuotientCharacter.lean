-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import Mathlib

/-! The actual conductor/CRT argument, abstracted only over its ambient ring.
The supplied hypotheses are self-duality, residue surjectivity, and the exact
kernel; coordinate primitive characters are not assumed. -/
namespace A32.StructuralQuotient

variable {F A : Type*} [CommRing F] [CommRing A]

theorem exists_primitive_residue_character (O : Subring F) (m : Fˣ)
    (χ : AddChar F ℂ) (red : O →+* A) (hsurj : Function.Surjective red)
    (hself : ∀ z : F, (∀ s : O, χ ((s:F)*z)=1) ↔ z ∈ O)
    (hker : ∀ r : O, red r=0 ↔ ((m⁻¹ : Fˣ) : F)*(r:F) ∈ O) :
    ∃ Ψ : AddChar A ℂ, Ψ.IsPrimitive ∧
      ∀ r : O, Ψ (red r) = χ (((m⁻¹ : Fˣ) : F)*(r:F)) := by
  classical
  let θ : AddChar O ℂ :=
    (χ.mulShift ((m⁻¹ : Fˣ) : F)).compAddMonoidHom O.subtype.toAddMonoidHom
  have hθ (r : O) : θ r = χ (((m⁻¹ : Fˣ) : F)*(r:F)) := rfl
  have hzero (r : O) (hr : red r=0) : θ r=1 := by
    have hx := ((hself _).2 ((hker r).1 hr)) 1
    simpa [hθ] using hx
  have hcong {a b : O} (hab : red a=red b) : θ a=θ b := by
    have hz : red (a-b)=0 := by simp [map_sub, hab]
    have hv := hzero (a-b) hz
    rw [AddChar.map_sub_eq_div] at hv
    exact (div_eq_one_iff_eq (θ.val_isUnit b).ne_zero).1 hv
  let lift : A → O := Function.surjInv hsurj
  have hlift (a : A) : red (lift a)=a := Function.surjInv_eq hsurj a
  let Ψ : AddChar A ℂ :=
    { toFun := fun a => θ (lift a)
      map_zero_eq_one' := by
        have hh : θ (lift 0)=θ 0 := hcong (by simp [hlift])
        simpa using hh
      map_add_eq_mul' := by
        intro a b
        have hh : θ (lift (a+b))=θ (lift a+lift b) := hcong (by simp [hlift])
        simpa [AddChar.map_add_eq_mul] using hh }
  have hpull (r : O) : Ψ (red r)=χ (((m⁻¹ : Fˣ) : F)*(r:F)) := by
    change θ (lift (red r)) = _
    rw [hcong (hlift (red r)), hθ]
  refine ⟨Ψ, ?_, hpull⟩
  intro a ha hbad
  obtain ⟨r,hr⟩ := hsurj a
  have hint : ((m⁻¹ : Fˣ) : F)*(r:F) ∈ O := (hself _).1 (by
    intro s
    have hv := congrArg (fun φ : AddChar A ℂ => φ (red s)) hbad
    have hp := hpull (r*s)
    rw [map_mul, hr] at hp
    simpa [AddChar.mulShift_apply, hp, mul_comm, mul_left_comm, mul_assoc] using hv)
  exact ha (hr.symm.trans ((hker r).2 hint))

end A32.StructuralQuotient
