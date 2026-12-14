/-
Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
-/
import New.Congruences.FontaineLaffaille.WittCoefficientLabels

/-!
# The residue stabilizer from an index equality

A subgroup of index `f` that contains the pointwise fixer of an embedded residue field with
`p ^ f` elements is equal to that fixer. For the image of `Γ` in `G_p` and the residue field
`flatFq f` this gives the invariance hypothesis `hfix` of the unramified comparison from the
index of the image and the hypothesis `hψ_K0`.
-/

noncomputable section

namespace New.Congruences.FontaineLaffaille

open New New.Period New.Lift

/-- The pointwise fixer of an embedded residue field with `p ^ f` elements has index at most
`f`. A subgroup of index `f` containing it therefore fixes every residue coefficient. -/
theorem fixes_residue_of_index (p : ℕ) [Fact p.Prime]
    {k R G : Type*} [Field k] [Finite k] [CharP k p] [CommRing R] [IsDomain R] [CharP R p]
    [Group G] [MulSemiringAction G R] (ι : k →+* R) (H : Subgroup G) (f : ℕ)
    (hcard : Nat.card k = p ^ f) (hindex : H.index = f)
    (hcontains : ∀ g : G, (∀ a : k, g • ι a = ι a) → g ∈ H) :
    ∀ g ∈ H, ∀ a : k, g • ι a = ι a := by
  classical
  let : Fintype k := Fintype.ofFinite _
  let : Algebra (ZMod p) k := ZMod.algebra k p
  let : Algebra (ZMod p) R := ZMod.algebra R p
  let E := k →ₐ[ZMod p] R
  let liftHom (v : k →+* R) : E :=
    { toRingHom := v
      commutes' := by
        intro t
        exact RingHom.congr_fun
          (Subsingleton.elim (v.comp (algebraMap (ZMod p) k)) (algebraMap (ZMod p) R)) t }
  let e : E := liftHom ι
  let : MulAction G E :=
    { smul := fun g v => liftHom ((MulSemiringAction.toRingHom G R g).comp v.toRingHom)
      one_smul := fun v => AlgHom.ext fun x => one_smul G (v x)
      mul_smul := fun g h v => AlgHom.ext fun x => mul_smul g h (v x) }
  let S := MulAction.stabilizer G e
  have memS (g : G) : g ∈ S ↔ ∀ a : k, g • ι a = ι a := by
    change g • e = e ↔ _
    exact ⟨fun h a => DFunLike.congr_fun h a, fun h => AlgHom.ext h⟩
  have hSH : S ≤ H := fun g hg => hcontains g ((memS g).mp hg)
  have hfinrank : Module.finrank (ZMod p) k = f := by
    apply Nat.pow_right_injective (Fact.out : p.Prime).one_lt
    change p ^ Module.finrank (ZMod p) k = p ^ f
    rw [← hcard, Nat.card_eq_fintype_card]
    simpa only [ZMod.card] using (Module.card_eq_pow_finrank (K := ZMod p) (V := k)).symm
  have hi : S.index = (MulAction.orbit G e).ncard := MulAction.index_stabilizer G e
  have hfin : (MulAction.orbit G e).Finite := Set.toFinite _
  let : S.FiniteIndex :=
    ⟨by rw [hi]; exact ((Set.ncard_pos hfin).mpr ⟨e, MulAction.mem_orbit_self e⟩).ne'⟩
  have hbound : S.index ≤ f := calc
    S.index = (MulAction.orbit G e).ncard := hi
    _ ≤ Nat.card E := Set.ncard_le_card _
    _ ≤ Module.finrank (ZMod p) k := card_algHom_le_finrank (ZMod p) k R
    _ = f := hfinrank
  have eq : S = H := by
    by_contra hn
    have hlt := Subgroup.index_strictAnti (lt_of_le_of_ne hSH hn)
    omega
  exact fun g hg => (memS g).mp (by rwa [eq])

variable {p : ℕ} [hp : ThePrime p]

/-- If the image of `Γ` in `G_p` has index `f` and contains every element fixing the residue
field `flatFq f` pointwise, then `Γ` fixes that residue field pointwise. -/
theorem fixes_flatFq_of_index {Γ : Type*} [Group Γ] [OverGp Γ p] (f : ℕ+)
    (h_index : (toGp : Γ →* Gp p).range.index = f.val)
    (hψ_K0 : ∀ g : Gp p,
      (∀ a : flatFq (p := p) f,
        g • (flatFq (p := p) f).subtype a = (flatFq (p := p) f).subtype a) →
      g ∈ Set.range (toGp : Γ → Gp p)) :
    ∀ (g : Γ) (a : flatFq (p := p) f),
      toGp g • (flatFq (p := p) f).subtype a = (flatFq (p := p) f).subtype a := by
  intro g a
  exact fixes_residue_of_index p (flatFq (p := p) f).subtype (toGp : Γ →* Gp p).range f.val
    (card_flatFq f) h_index hψ_K0 (toGp g) ⟨g, rfl⟩ a

end New.Congruences.FontaineLaffaille
