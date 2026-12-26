/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/
module

public import CollatzPosDens.Attr
public import CollatzPosDens.Recipe.Qstar

/-!
# The value of the conductor

With the generation threshold `N_* = 7353`, the conductor `q_* = ⌈1668728 · (101/100)^{N_*}⌉` is
the 38-digit integer
$$d = 9941386919783 \cdot 10^{25}
  + 189381238968578504142943.$$
Indeed the two exact integer comparisons
`(d - 1) · 100^7353 < 1668728 · 101^7353 < d · 100^7353` give
`d - 1 < 1668728 · (101/100)^7353 < d`, so the ceiling is `d`.

## Main results

* `CollatzPosDens.conductor_value`: the decimal value of `q_*`.

## Implementation notes

The two integer comparisons are checked by kernel evaluation in `ℕ` of the 38-digit literal
against `101^7353` and `100^7353` (the kernel's natural-number arithmetic is accelerated by
GMP); no rational arithmetic is evaluated by the kernel.
-/

@[expose] public section

namespace CollatzPosDens

/-- The conductor `conductor` is the 38-digit integer
`q_* = 9941386919783 · 10^25 + 189381238968578504142943`. -/
@[collatz_pos_dens "lem_ph_qstar_value"]
theorem conductor_value :
    conductor = 9941386919783 * 10 ^ 25 +
      189381238968578504142943 := by
  rw [conductor_def, generationThreshold_def, Nat.ceil_eq_iff (by norm_num), div_pow,
    ← mul_div_assoc, lt_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor
  · exact_mod_cast (by decide +kernel :
      (9941386919783 * 10 ^ 25 +
        189381238968578504142943 - 1) * 100 ^ 7353 < 1668728 * 101 ^ 7353)
  · exact_mod_cast (by decide +kernel : 1668728 * 101 ^ 7353 ≤
      (9941386919783 * 10 ^ 25 +
        189381238968578504142943) * 100 ^ 7353)

end CollatzPosDens
