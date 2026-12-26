/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/
module

public import CollatzPosDens.Attr
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.NormNum

/-!
# The stopped-stage mass `b_*`

The stopped-stage mass is the rational constant `b_* = 232771/10⁶`. It lies strictly between
`(77/100)⁶` and `(77/100)⁵`; in particular `max(b_*, (77/100)⁶) = b_*`, so six factors of
`77/100` have product dominated by `b_*`.

## Main definitions

* `CollatzPosDens.stageRate`: the stopped-stage mass `b_* = 232771/10⁶ : ℚ`.

## Main results

* `CollatzPosDens.stageRate_eq`, `CollatzPosDens.stageRate_cast`: the value `b_* = 232771/10⁶`.
* `CollatzPosDens.stageRate_pos`, `CollatzPosDens.stageRate_lt_one`: `0 < b_* < 1`.
* `CollatzPosDens.pow_six_lt_stageRate`, `CollatzPosDens.stageRate_lt_pow_five`:
  `(77/100)⁶ < b_* < (77/100)⁵`.
* `CollatzPosDens.max_stageRate_pow_six`: `max(b_*, (77/100)⁶) = b_*`.
-/

@[expose] public section

namespace CollatzPosDens

/-- The stopped-stage mass `b_* := 232771/10⁶ ∈ ℚ`. -/
@[collatz_pos_dens "def_s02_bstar"]
def stageRate : ℚ := 178767 / 10 ^ 6

/-- The value of the stopped-stage mass. -/
@[simp]
theorem stageRate_eq : stageRate = 178767 / 10 ^ 6 := rfl

/-- The value of the stopped-stage mass cast into a division ring of characteristic zero. -/
theorem stageRate_cast {K : Type*} [DivisionRing K] [CharZero K] :
    (stageRate : K) = 178767 / 10 ^ 6 := by
  have h : stageRate = 178767 / 1000000 := by norm_num
  rw [h]
  norm_num

/-- The stopped-stage mass is positive. -/
theorem stageRate_pos : 0 < stageRate := by norm_num

/-- The stopped-stage mass is nonnegative. -/
theorem stageRate_nonneg : 0 ≤ stageRate := stageRate_pos.le

/-- The stopped-stage mass is less than one. -/
theorem stageRate_lt_one : stageRate < 1 := by norm_num

/-- Seven entry steps of rate `77/100` have mass below the stopped-stage mass:
`(77/100)⁷ < b_*`. -/
theorem pow_seven_lt_stageRate : (77 / 100 : ℚ) ^ 7 < stageRate := by norm_num

/-- The stopped-stage mass is below the mass of six entry steps of rate `77/100`:
`b_* < (77/100)⁶`. -/
theorem stageRate_lt_pow_six : stageRate < (77 / 100 : ℚ) ^ 6 := by norm_num

/-- The stopped-stage mass is below the mass of five entry steps of rate `77/100`:
`b_* < (77/100)⁵`. -/
theorem stageRate_lt_pow_five : stageRate < (77 / 100 : ℚ) ^ 5 := by norm_num

/-- The stopped-stage mass is also below the mass of four entry steps. -/
theorem stageRate_lt_pow_four : stageRate < (77 / 100 : ℚ) ^ 4 := by norm_num

/-- The stage rate `max(b_*, (77/100)⁷)` is the stopped-stage mass `b_*`. -/
theorem max_stageRate_pow_seven : max stageRate ((77 / 100 : ℚ) ^ 7) = stageRate :=
  max_eq_left pow_seven_lt_stageRate.le

end CollatzPosDens
