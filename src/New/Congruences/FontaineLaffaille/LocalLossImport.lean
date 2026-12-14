/-
Copyright (c) 2026 Park Junhu.
SPDX-License-Identifier: Apache-2.0
-/
import New.Congruences.FontaineLaffaille.ChartZeroAllowance

/-!
# The Fontaine–Laffaille endpoint as an import of the local estimate

This is the module to import where the local estimate at a crystalline prime is proved. It
provides `KummerChart.dualDefect_eq_zero_of_two_mul_lt` and fixes one simp normal form.

The Fontaine–Laffaille modules declare the instance `Fintype (flatFq f)`. With that instance in
scope, `simp` rewrites `Nat.card (flatFq f)` to `Fintype.card (flatFq f)`, and the lemma
`card_flatFq`, which is stated with `Nat.card`, no longer applies. Tagging `card_flatFq_eq`
gives `Fintype.card (flatFq f)` the same normal form `p ^ f`, so that a proof written without the
instance still closes when this module is imported.
-/

namespace New.Congruences.FontaineLaffaille

open New New.Lift

attribute [simp] card_flatFq_eq

/-- The order of the group of units of the residue field, by `simp`, with the `Fintype` instance
in scope. -/
example {p : ℕ} [ThePrime p] (f : ℕ+) : Nat.card (flatFq (p := p) f)ˣ = p ^ f.val - 1 := by
  simp [Nat.card_units]

end New.Congruences.FontaineLaffaille
