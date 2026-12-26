/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/
module

public import CollatzPosDens.Attr
public import CollatzPosDens.Definitions
public import CollatzPosDens.Recipe.TargetExp
public import CollatzPosDens.Recipe.Tower
public import CollatzPosDens.Recipe.TowerConstant
public import CollatzPosDens.Recipe.TowerExp

/-!
# The endpoint density in terms of the tower constant

The sharpened endpoint density `c₁₂₇(t) = 1 / (t ^ (25/11) · 2 ^ 2 ^ 2 ^ 127)` is a real number,
where `25/11 = κ_t` is the target exponent and the real number `2 ^ 2 ^ 2 ^ 127` is a
natural-number power of the real `2`. That power is the image in `ℝ` of the natural number
`D_A = tow_3(E_tow) = 2 ^ 2 ^ 2 ^ E_tow`, the tower constant, with tower exponent `E_tow = 127`,
since the cast `ℕ → ℝ` preserves powers. Hence `c₁₂₇(t) = 1 / (t ^ κ_t · D_A)`, and in particular
`c₁₂₇(t) ≤ 1 / (t ^ κ_t · D_A)`; monotonicity in the tower exponent recovers the `E135`, `E136`,
and baseline `E163` endpoint bounds directly.

## Main results

* `CollatzPosDens.collatzDensityDepE127_eq`: `c₁₂₇(t) = 1 / (t ^ κ_t · D_A)`.
* `CollatzPosDens.collatzDensityDepE127_le`: `c₁₂₇(t) ≤ 1 / (t ^ κ_t · D_A)`.
* `CollatzPosDens.collatzDensity_lt_e127`: `1 / 2 ^ 2 ^ 2 ^ 163 < 1 / 2 ^ 2 ^ 2 ^ 127`.
* `CollatzPosDens.collatzDensityDep_le`: baseline `E163` endpoint bound via `E136 → E135 → E127`.

## Implementation notes

The inequality holds for every natural `t`, since the two sides are equal, so no hypothesis
`t ≥ 1` is imposed.
-/

@[expose] public section

namespace CollatzPosDens

/-- The sharpened endpoint density in terms of the tower constant:
`c₁₂₇(t) = 1 / (t ^ κ_t · D_A)`, with `κ_t` the target exponent and `D_A` the tower constant. -/
theorem collatzDensityDepE127_eq (t : ℕ) :
    collatzDensityDepE127 t = 1 / ((t : ℝ) ^ (targetExp : ℝ) * (towerConstant : ℝ)) := by
  have h : (towerConstant : ℝ) = (2 : ℝ) ^ 2 ^ 2 ^ 127 := by
    rw [towerConstant_def, towerExp_def, Nat.cast_pow, Nat.cast_ofNat]
  rw [h, collatzDensityDepE127, targetExp_cast]

/-- For every natural `t`, the sharpened endpoint density satisfies
`c₁₂₇(t) ≤ 1 / (t ^ κ_t · D_A)` in `ℝ`. -/
theorem collatzDensityDepE127_le (t : ℕ) :
    collatzDensityDepE127 t ≤ 1 / ((t : ℝ) ^ (targetExp : ℝ) * (towerConstant : ℝ)) :=
  (collatzDensityDepE127_eq t).le

private theorem tower2_lt (a b : ℕ) (h : a < b) :
    (2 : ℕ) ^ 2 ^ a < (2 : ℕ) ^ 2 ^ b :=
  Nat.pow_lt_pow_right (by norm_num) (Nat.pow_lt_pow_right (by norm_num) h)

private theorem rat_one_div_pow_lt_of_exp_lt (a b : ℕ) (h : a < b) :
    (1 : ℚ) / 2 ^ 2 ^ 2 ^ b < 1 / 2 ^ 2 ^ 2 ^ a := by
  have hpow : (2 : ℚ) ^ (2 ^ 2 ^ a) < (2 : ℚ) ^ (2 ^ 2 ^ b) :=
    pow_lt_pow_right₀ (by norm_num) (tower2_lt a b h)
  exact one_div_lt_one_div_of_lt (pow_pos (by norm_num) _) hpow

private theorem real_endpoint_le_of_exp_le (t a b : ℕ) (h : a ≤ b) :
    (1 : ℝ) / ((t : ℝ) ^ (25 / 11 : ℝ) * 2 ^ 2 ^ 2 ^ b) ≤
      1 / ((t : ℝ) ^ (25 / 11 : ℝ) * 2 ^ 2 ^ 2 ^ a) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have hz : ((0 : ℕ) : ℝ) ^ (25 / 11 : ℝ) = 0 := by
      rw [Nat.cast_zero, Real.zero_rpow (by norm_num)]
    rw [hz, zero_mul, zero_mul]
  · have ht_pos : (0 : ℝ) < ((t : ℕ) : ℝ) ^ (25 / 11 : ℝ) :=
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr ht) _
    have hexp : (2 : ℕ) ^ 2 ^ a ≤ (2 : ℕ) ^ 2 ^ b :=
      Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)
    have hpow : (2 : ℝ) ^ (2 ^ 2 ^ a) ≤ (2 : ℝ) ^ (2 ^ 2 ^ b) :=
      pow_le_pow_right₀ (by norm_num) hexp
    have hmul :
        (t : ℝ) ^ (25 / 11 : ℝ) * (2 : ℝ) ^ (2 ^ 2 ^ a) ≤
          (t : ℝ) ^ (25 / 11 : ℝ) * (2 : ℝ) ^ (2 ^ 2 ^ b) :=
      mul_le_mul_of_nonneg_left hpow ht_pos.le
    have hpos : (0 : ℝ) < (t : ℝ) ^ (25 / 11 : ℝ) * (2 : ℝ) ^ (2 ^ 2 ^ a) :=
      mul_pos ht_pos (pow_pos (by norm_num) _)
    exact one_div_le_one_div_of_le hpos hmul

/-- Weakening the E127 endpoint estimate recovers the E135 interface. -/
theorem collatzDensityDepE135_le (t : ℕ) :
    collatzDensityDepE135 t ≤ 1 / ((t : ℝ) ^ (targetExp : ℝ) * (towerConstant : ℝ)) :=
  (real_endpoint_le_of_exp_le t 127 135 (by decide)).trans (collatzDensityDepE127_le t)

/-- Weakening the new endpoint estimate recovers the E136 interface. -/
theorem collatzDensityDepE136_le (t : ℕ) :
    collatzDensityDepE136 t ≤ 1 / ((t : ℝ) ^ (targetExp : ℝ) * (towerConstant : ℝ)) :=
  (real_endpoint_le_of_exp_le t 135 136 (by decide)).trans (collatzDensityDepE135_le t)

theorem collatzDensity_lt_e127 : collatzDensity < collatzDensityE127 :=
  rat_one_div_pow_lt_of_exp_lt 127 163 (by decide)

theorem collatzDensity_e135_lt_e127 : collatzDensityE135 < collatzDensityE127 :=
  rat_one_div_pow_lt_of_exp_lt 127 135 (by decide)

theorem collatzDensity_lt_e135 : collatzDensity < collatzDensityE135 :=
  rat_one_div_pow_lt_of_exp_lt 135 163 (by decide)

theorem collatzDensity_e136_lt_e135 : collatzDensityE136 < collatzDensityE135 :=
  rat_one_div_pow_lt_of_exp_lt 135 136 (by decide)

/-- Strict dominance of the sharpened density constant over the baseline constant:
`1 / 2^2^2^163 < 1 / 2^2^2^136`. Proved abstractly without evaluating triple towers. -/
theorem collatzDensity_lt_e136 : collatzDensity < collatzDensityE136 :=
  rat_one_div_pow_lt_of_exp_lt 136 163 (by decide)

/-- The Round 38 density bound strictly improves the bound with tower exponent 146. -/
theorem collatzDensity_146_lt_e136 : (1 / 2 ^ 2 ^ 2 ^ 146 : ℚ) < collatzDensityE136 :=
  rat_one_div_pow_lt_of_exp_lt 136 146 (by decide)

/-- Monotonicity of the endpoint density constant from tower exponent `163` down to `136`. -/
theorem collatzDensityDep_le_e136 (t : ℕ) :
    collatzDensityDep t ≤ collatzDensityDepE136 t :=
  real_endpoint_le_of_exp_le t 136 163 (by decide)

/-- For every natural `t`, the baseline endpoint density satisfies `c_end(t) ≤ 1 / (t ^ κ_t · D_A)`
in `ℝ`, via `collatzDensityDep_le_e136` and `collatzDensityDepE136_le`. -/
@[collatz_pos_dens "lem_ph_endpoint_density_le"]
theorem collatzDensityDep_le (t : ℕ) :
    collatzDensityDep t ≤ 1 / ((t : ℝ) ^ (targetExp : ℝ) * (towerConstant : ℝ)) :=
  (collatzDensityDep_le_e136 t).trans (collatzDensityDepE136_le t)

end CollatzPosDens
