-- Modified for the A47 standalone edition by Park Junhu (2026): source pruning.
import New.A31.ShellEnergy

/-! Conjugacy of finite split Bessel models and the resulting one-site budget. -/
noncomputable section
namespace TrackA31
open Finset
open scoped Classical BigOperators


end TrackA31

namespace New.Filling
open Matrix Complex Finset Fintype
open scoped Classical BigOperators
attribute [local instance low] Fintype.ofFinite
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

end New.Filling

namespace New
open Matrix Finset
open scoped BigOperators
variable (𝔰 : Shape) {K : Type*} [Field K]
end New

namespace New.Filling
open Matrix
attribute [local instance low] Fintype.ofFinite
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

theorem centerNorm_residue_ne_zero (i : Fin 2) (w : S.chosenPlaces i) :
    (S.N : ResField w.val) ≠ 0 := by
  letI : Fact (S.levelPrime i).Prime := ⟨(S.levelPrime_prime_and_ne i).1⟩
  letI : CharP (ResField w.val) (S.levelPrime i) :=
    charP_of_card_eq_prime ((Nat.card_eq_fintype_card (α:=ResField w.val)).symm.trans
      (S.card_resField_eq_levelPrime i w))
  rw [ne_eq,CharP.cast_eq_zero_iff (ResField w.val) (S.levelPrime i)]
  exact fun h ↦ (S.levelPrime_prime_and_ne i).2
    ((Nat.prime_dvd_prime_iff_eq (S.levelPrime_prime_and_ne i).1 S.N_prime).mp h)

end New.Filling
