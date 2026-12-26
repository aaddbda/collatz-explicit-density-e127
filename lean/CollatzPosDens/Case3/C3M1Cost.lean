/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/
module

public import CollatzPosDens.Attr
public import CollatzPosDens.Case3.C3CapRange
public import CollatzPosDens.Case3.C3H17CapUp
public import CollatzPosDens.Case3.C3H17CapUpBound
public import CollatzPosDens.Case3.C3NarrowDeficit
public import CollatzPosDens.Case3.C3NarrowFactor
public import CollatzPosDens.Case3.C3RampPhi
public import CollatzPosDens.Case3.C3H17TablePeriod
public import CollatzPosDens.Renewal.RnPascal
public import CollatzPosDens.Renewal.RnPascalTotal
public import CollatzPosDens.StoppingTrace.TrCapFactor
public import CollatzPosDens.StoppingTrace.TrCapLipschitz

/-!
# M1 recursive smooth-ramp white-bridge future cost, Lipschitz bounds, node and cost table

Self-contained sibling module to `C3H17*` implementing the M1 smooth-ramp (`δ = 1/80`) white-bridge
recursion on closing letters `d ∈ {4, 5}` for `h + d ≤ 14`, plus the unified 135-row table
(126 non-`{4,5}` rows, 8 all-odd white-bridge rows `(4, 1..4)` + `(5, 1..4)`, and partial row
`(5, 5)` for `m % 32 ∉ {1, 31}`).
-/

@[expose] public section

namespace CollatzPosDens

open Finset

/-! ### 1. Exact smooth-ramp future cost `c3M1Cost` and range -/

/-- The M1 height-seventeen future cost with smooth-ramp white bridge for `d ∈ {4, 5}`. -/
noncomputable def c3M1Cost (h : ℤ) (z : ℝ) : ℝ :=
  if 15 ≤ h then 1
  else
    1 - ∑ d ∈ (Icc (2 : ℤ) (17 - h)).attach,
      varpi d * (1 - trCapFactor d (z / (2 : ℝ) ^ (h + d)) *
        if h + d ≤ 14 then
          if (d : ℤ) ∉ ({4, 5} : Finset ℤ) then c3M1Cost (h + d) (9 * z)
          else c3RampPhi (z / (2 : ℝ) ^ (h + d)) +
            (1 - c3RampPhi (z / (2 : ℝ) ^ (h + d))) * c3M1Cost (h + d) (9 * z)
        else 1)
termination_by (15 - h).toNat
decreasing_by
  all_goals (have := d.2; simp only [mem_Icc] at this; omega)

theorem c3M1Cost_of_le {h : ℤ} (hh : 15 ≤ h) (z : ℝ) : c3M1Cost h z = 1 := by
  rw [c3M1Cost]; simp [hh]

theorem c3M1Cost_of_lt {h : ℤ} (hh : h < 15) (z : ℝ) :
    c3M1Cost h z =
      1 - ∑ d ∈ Icc (2 : ℤ) (17 - h),
        varpi d * (1 - trCapFactor d (z / (2 : ℝ) ^ (h + d)) *
          if h + d ≤ 14 then
            if d ∉ ({4, 5} : Finset ℤ) then c3M1Cost (h + d) (9 * z)
            else c3RampPhi (z / (2 : ℝ) ^ (h + d)) +
              (1 - c3RampPhi (z / (2 : ℝ) ^ (h + d))) * c3M1Cost (h + d) (9 * z)
          else 1) := by
  rw [c3M1Cost, ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
    sum_attach _ (fun d : ℤ => varpi d * (1 - trCapFactor d (z / (2 : ℝ) ^ (h + d)) *
      if h + d ≤ 14 then
        if d ∉ ({4, 5} : Finset ℤ) then c3M1Cost (h + d) (9 * z)
        else c3RampPhi (z / (2 : ℝ) ^ (h + d)) +
          (1 - c3RampPhi (z / (2 : ℝ) ^ (h + d))) * c3M1Cost (h + d) (9 * z)
      else 1))]

theorem c3M1Cost_mem_Icc (h : ℤ) (z : ℝ) : c3M1Cost h z ∈ Set.Icc (0 : ℝ) 1 := by
  induction hn : (15 - h).toNat using Nat.strong_induction_on generalizing h z with
  | _ n ih =>
  rcases le_or_gt 15 h with hh | hh
  · rw [c3M1Cost_of_le hh]; exact ⟨zero_le_one, le_rfl⟩
  rw [c3M1Cost_of_lt hh]
  set s := Icc (2 : ℤ) (17 - h)
  set f : ℤ → ℝ := fun d => 1 - trCapFactor d (z / (2 : ℝ) ^ (h + d)) *
    if h + d ≤ 14 then
      if d ∉ ({4, 5} : Finset ℤ) then c3M1Cost (h + d) (9 * z)
      else c3RampPhi (z / (2 : ℝ) ^ (h + d)) +
        (1 - c3RampPhi (z / (2 : ℝ) ^ (h + d))) * c3M1Cost (h + d) (9 * z)
    else 1 with hf
  have hb : ∀ d ∈ s, f d ∈ Set.Icc (0 : ℝ) 1 := by
    intro d hd
    have hds := mem_Icc.mp hd
    have hR : (if h + d ≤ 14 then
        if d ∉ ({4, 5} : Finset ℤ) then c3M1Cost (h + d) (9 * z)
        else c3RampPhi (z / (2 : ℝ) ^ (h + d)) +
          (1 - c3RampPhi (z / (2 : ℝ) ^ (h + d))) * c3M1Cost (h + d) (9 * z)
      else 1) ∈ Set.Icc (0 : ℝ) 1 := by
      by_cases h14 : h + d ≤ 14
      · rw [ite_eq_left h14]
        by_cases h45 : d ∈ ({4, 5} : Finset ℤ)
        · rw [ite_eq_right (not_not_intro h45)]
          obtain ⟨hg0, hg1⟩ := ih (15 - (h + d)).toNat (by omega) (h + d) (9 * z) rfl
          obtain ⟨hp0, hp1⟩ := c3RampPhi_mem_Icc (z / (2 : ℝ) ^ (h + d))
          exact ⟨by nlinarith, by nlinarith⟩
        · rw [ite_eq_left h45]
          exact ih (15 - (h + d)).toNat (by omega) (h + d) (9 * z) rfl
      · rw [ite_eq_right h14]; exact ⟨zero_le_one, le_rfl⟩
    obtain ⟨hc0, hc1⟩ := trCapFactor_mem_Icc d (z / (2 : ℝ) ^ (h + d))
    obtain ⟨hR0, hR1⟩ := hR
    exact ⟨by simp only [hf]; nlinarith, by simp only [hf]; nlinarith⟩
  have hsum0 : 0 ≤ ∑ d ∈ s, varpi d * f d :=
    sum_nonneg fun d hd => mul_nonneg (varpi_nonneg d) (hb d hd).1
  have hsum1 : ∑ d ∈ s, varpi d * f d ≤ 1 :=
    calc ∑ d ∈ s, varpi d * f d ≤ ∑ d ∈ s, varpi d :=
          sum_le_sum fun d hd => mul_le_of_le_one_right (varpi_nonneg d) (hb d hd).2
      _ ≤ 1 := sum_le_hasSum s (fun d _ => varpi_nonneg d) hasSum_varpi
  exact ⟨by linarith, by linarith⟩

/-! ### 2. Lipschitz constants `c3M1Lip` and Lipschitz bound -/

/-- The M1 Lipschitz constants of `c3M1Cost`. -/
def c3M1Lip (h : ℤ) : ℚ :=
  if 15 ≤ h then 0
  else
    (2 : ℚ) ^ (-h) *
      (∑ d ∈ Icc (3 : ℤ) (17 - h),
          ((d : ℚ) - 1) * (2 : ℚ) ^ (-d) * trLipConst d * (2 : ℚ) ^ (-d) +
        ∑ d ∈ Icc (4 : ℤ) (min 5 (14 - h)),
          ((d : ℚ) - 1) * (2 : ℚ) ^ (-d) * (1 / c3RampDelta) * (2 : ℚ) ^ (-d)) +
      9 * ∑ d ∈ (Icc (2 : ℤ) (14 - h)).attach,
        (((d : ℤ) : ℚ) - 1) * (2 : ℚ) ^ (-(d : ℤ)) * c3M1Lip (h + d)
termination_by (15 - h).toNat
decreasing_by
  all_goals (have := d.2; simp only [mem_Icc] at this; omega)

theorem c3M1Lip_of_le {h : ℤ} (hh : 15 ≤ h) : c3M1Lip h = 0 := by
  rw [c3M1Lip]; simp [hh]

theorem c3M1Lip_of_lt {h : ℤ} (hh : h < 15) :
    c3M1Lip h =
      (2 : ℚ) ^ (-h) *
        (∑ d ∈ Icc (3 : ℤ) (17 - h),
            ((d : ℚ) - 1) * (2 : ℚ) ^ (-d) * trLipConst d * (2 : ℚ) ^ (-d) +
          ∑ d ∈ Icc (4 : ℤ) (min 5 (14 - h)),
            ((d : ℚ) - 1) * (2 : ℚ) ^ (-d) * (1 / c3RampDelta) * (2 : ℚ) ^ (-d)) +
        9 * ∑ d ∈ Icc (2 : ℤ) (14 - h),
          ((d : ℚ) - 1) * (2 : ℚ) ^ (-d) * c3M1Lip (h + d) := by
  rw [c3M1Lip, ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
    sum_attach _ (fun d : ℤ => ((d : ℚ) - 1) * (2 : ℚ) ^ (-d) * c3M1Lip (h + d))]

private theorem m1_cast_pascal {d : ℤ} (hd : 2 ≤ d) :
    ((((d : ℚ) - 1) * (2 : ℚ) ^ (-d) : ℚ) : ℝ) = varpi d := by
  rw [varpi_of_two_le hd]; push_cast; rfl

theorem c3M1Lip_cast_of_lt {h : ℤ} (hh : h < 15) :
    (c3M1Lip h : ℝ) =
      (2 : ℝ) ^ (-h) *
        (∑ d ∈ Icc (3 : ℤ) (17 - h), varpi d * trLipConst d * (2 : ℝ) ^ (-d) +
          ∑ d ∈ Icc (4 : ℤ) (min 5 (14 - h)),
            varpi d * (1 / (c3RampDelta : ℝ)) * (2 : ℝ) ^ (-d)) +
        9 * ∑ d ∈ Icc (2 : ℤ) (14 - h), varpi d * c3M1Lip (h + d) := by
  rw [c3M1Lip_of_lt hh]
  push_cast
  congr 2
  · congr 1
    · refine sum_congr rfl fun d hd => ?_
      rw [mem_Icc] at hd; rw [← m1_cast_pascal (by omega)]; push_cast; ring
    · refine sum_congr rfl fun d hd => ?_
      rw [mem_Icc] at hd; rw [← m1_cast_pascal (by omega)]; push_cast; ring
  · refine sum_congr rfl fun d hd => ?_
    rw [mem_Icc] at hd; rw [← m1_cast_pascal (by omega)]; push_cast; ring

theorem c3M1Lip_nonneg (h : ℤ) : 0 ≤ c3M1Lip h := by
  rcases le_or_gt 15 h with hh | hh
  · rw [c3M1Lip_of_le hh]
  rw [c3M1Lip_of_lt hh]
  refine add_nonneg (mul_nonneg (by positivity) (add_nonneg
    (sum_nonneg fun d hd => ?_) (sum_nonneg fun d hd => ?_)))
    (mul_nonneg (by norm_num) (sum_nonneg fun d hd => ?_))
  · rw [mem_Icc] at hd
    have : (0 : ℚ) ≤ (d : ℚ) - 1 := by
      have : (3 : ℚ) ≤ d := by exact_mod_cast hd.1
      linarith
    have := trLipConst_nonneg d; positivity
  · rw [mem_Icc] at hd
    have : (0 : ℚ) ≤ (d : ℚ) - 1 := by
      have : (4 : ℚ) ≤ d := by exact_mod_cast hd.1
      linarith
    have := c3RampDelta_pos; positivity
  · rw [mem_Icc] at hd
    have : (0 : ℚ) ≤ (d : ℚ) - 1 := by
      have : (2 : ℚ) ≤ d := by exact_mod_cast hd.1
      linarith
    have := c3M1Lip_nonneg (h + d); positivity
termination_by (15 - h).toNat
decreasing_by
  all_goals (simp only [mem_Icc] at *; omega)

theorem abs_c3M1Cost_sub_le (h : ℤ) (z z' : ℝ) :
    |c3M1Cost h z - c3M1Cost h z'| ≤ (c3M1Lip h : ℝ) * |z - z'| := by
  induction hn : (15 - h).toNat using Nat.strong_induction_on generalizing h z z' with
  | _ n ih =>
  rcases le_or_gt 15 h with hh | hh
  · rw [c3M1Cost_of_le hh, c3M1Cost_of_le hh, c3M1Lip_of_le hh]; simp
  rw [c3M1Cost_of_lt hh, c3M1Cost_of_lt hh, c3M1Lip_cast_of_lt hh]
  set s := Icc (2 : ℤ) (17 - h)
  set G : ℤ → ℝ → ℝ := fun d w =>
    if h + d ≤ 14 then
      if d ∉ ({4, 5} : Finset ℤ) then c3M1Cost (h + d) (9 * w)
      else c3RampPhi (w / (2 : ℝ) ^ (h + d)) +
        (1 - c3RampPhi (w / (2 : ℝ) ^ (h + d))) * c3M1Cost (h + d) (9 * w)
    else 1 with hG
  set A : ℤ → ℝ := fun d => varpi d * trLipConst d * (2 : ℝ) ^ (-d) * ((2 : ℝ) ^ (-h) * |z - z'|)
    with hA
  set P : ℤ → ℝ := fun d =>
    if d ∈ Icc (4 : ℤ) (min 5 (14 - h)) then
      varpi d * (1 / (c3RampDelta : ℝ)) * (2 : ℝ) ^ (-d) * ((2 : ℝ) ^ (-h) * |z - z'|)
    else 0 with hP
  set B : ℤ → ℝ := fun d =>
    if h + d ≤ 14 then varpi d * c3M1Lip (h + d) * (9 * |z - z'|) else 0 with hB
  have hterm : ∀ d ∈ s,
      |varpi d * (1 - trCapFactor d (z / (2 : ℝ) ^ (h + d)) * G d z) -
        varpi d * (1 - trCapFactor d (z' / (2 : ℝ) ^ (h + d)) * G d z')| ≤ A d + P d + B d := by
    intro d hd
    have hds := mem_Icc.mp hd
    have hw := varpi_nonneg d
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (h + d) := zpow_pos (by norm_num) _
    have hGI : ∀ w, G d w ∈ Set.Icc (0 : ℝ) 1 := by
      intro w
      simp only [hG]
      by_cases h14 : h + d ≤ 14
      · rw [ite_eq_left h14]
        by_cases h45 : d ∈ ({4, 5} : Finset ℤ)
        · rw [ite_eq_right (not_not_intro h45)]
          obtain ⟨hg0, hg1⟩ := c3M1Cost_mem_Icc (h + d) (9 * w)
          obtain ⟨hp0, hp1⟩ := c3RampPhi_mem_Icc (w / (2 : ℝ) ^ (h + d))
          exact ⟨by nlinarith, by nlinarith⟩
        · rw [ite_eq_left h45]; exact c3M1Cost_mem_Icc _ _
      · rw [ite_eq_right h14]; exact ⟨zero_le_one, le_rfl⟩
    have hGL : |G d z - G d z'| ≤
        (if d ∈ Icc (4 : ℤ) (min 5 (14 - h)) then
          (1 / (c3RampDelta : ℝ)) * (2 : ℝ) ^ (-d) * ((2 : ℝ) ^ (-h) * |z - z'|) else 0) +
        (if h + d ≤ 14 then c3M1Lip (h + d) * (9 * |z - z'|) else 0) := by
      simp only [hG]
      by_cases h14 : h + d ≤ 14
      · rw [ite_eq_left h14, ite_eq_left h14, ite_eq_left h14]
        by_cases h45 : d ∈ ({4, 5} : Finset ℤ)
        · have hd_mem : d ∈ Icc (4 : ℤ) (min 5 (14 - h)) := by
            simp only [mem_insert, mem_singleton] at h45
            simp only [mem_Icc, le_min_iff]; omega
          rw [ite_eq_right (not_not_intro h45), ite_eq_right (not_not_intro h45),
            ite_eq_left hd_mem]
          obtain ⟨hg0, hg1⟩ := c3M1Cost_mem_Icc (h + d) (9 * z)
          obtain ⟨hg0', hg1'⟩ := c3M1Cost_mem_Icc (h + d) (9 * z')
          obtain ⟨hp0, hp1⟩ := c3RampPhi_mem_Icc (z / (2 : ℝ) ^ (h + d))
          obtain ⟨hp0', hp1'⟩ := c3RampPhi_mem_Icc (z' / (2 : ℝ) ^ (h + d))
          set p := c3RampPhi (z / (2 : ℝ) ^ (h + d))
          set p' := c3RampPhi (z' / (2 : ℝ) ^ (h + d))
          set g := c3M1Cost (h + d) (9 * z)
          set g' := c3M1Cost (h + d) (9 * z')
          have hconv : |(p + (1 - p) * g) - (p' + (1 - p') * g')| ≤ |p - p'| + |g - g'| := by
            have e : (p + (1 - p) * g) - (p' + (1 - p') * g') =
                (p - p') * (1 - g) + (1 - p') * (g - g') := by ring
            rw [e]
            refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul, abs_of_nonneg (show 0 ≤ 1 - g by linarith)]
              exact mul_le_of_le_one_right (abs_nonneg _) (by linarith)
            · rw [abs_mul, abs_of_nonneg (show 0 ≤ 1 - p' by linarith)]
              exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
          have hplip : |p - p'| ≤
              (1 / (c3RampDelta : ℝ)) * (2 : ℝ) ^ (-d) * ((2 : ℝ) ^ (-h) * |z - z'|) := by
            refine (abs_c3RampPhi_sub_le _ _).trans (le_of_eq ?_)
            rw [← sub_div, abs_div, abs_of_pos hpos, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
              zpow_neg, zpow_neg]
            field_simp
          have hglip : |g - g'| ≤ c3M1Lip (h + d) * (9 * |z - z'|) := by
            have := ih (15 - (h + d)).toNat (by omega) (h + d) (9 * z) (9 * z') rfl
            rwa [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9)] at this
          exact hconv.trans (add_le_add hplip hglip)
        · have hd_nmem : d ∉ Icc (4 : ℤ) (min 5 (14 - h)) := by
            simp only [mem_insert, mem_singleton, not_or] at h45
            simp only [mem_Icc, le_min_iff]; omega
          rw [ite_eq_left h45, ite_eq_left h45, ite_eq_right hd_nmem, zero_add]
          have := ih (15 - (h + d)).toNat (by omega) (h + d) (9 * z) (9 * z') rfl
          rwa [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9)] at this
      · have hd_nmem : d ∉ Icc (4 : ℤ) (min 5 (14 - h)) := by
          simp only [mem_Icc, le_min_iff]; omega
        rw [ite_eq_right h14, ite_eq_right h14, ite_eq_right h14, ite_eq_right hd_nmem]; simp
    have hΦL : |trCapFactor d (z / (2 : ℝ) ^ (h + d)) - trCapFactor d (z' / (2 : ℝ) ^ (h + d))| ≤
        trLipConst d * (2 : ℝ) ^ (-d) * ((2 : ℝ) ^ (-h) * |z - z'|) := by
      refine (abs_trCapFactor_sub_le d _ _).trans (le_of_eq ?_)
      rw [← sub_div, abs_div, abs_of_pos hpos, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg,
        zpow_neg]
      field_simp
    obtain ⟨hΦ0, hΦ1⟩ := trCapFactor_mem_Icc d (z / (2 : ℝ) ^ (h + d))
    obtain ⟨hΦ0', hΦ1'⟩ := trCapFactor_mem_Icc d (z' / (2 : ℝ) ^ (h + d))
    obtain ⟨hG0, hG1⟩ := hGI z
    obtain ⟨hG0', hG1'⟩ := hGI z'
    set a := trCapFactor d (z / (2 : ℝ) ^ (h + d))
    set a' := trCapFactor d (z' / (2 : ℝ) ^ (h + d))
    set b := G d z
    set b' := G d z'
    have hprod : |a * b - a' * b'| ≤ |a - a'| + |b - b'| := by
      have e : a * b - a' * b' = (a - a') * b + a' * (b - b') := by ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg hG0]
        exact mul_le_of_le_one_right (abs_nonneg _) hG1
      · rw [abs_mul, abs_of_nonneg hΦ0']
        exact mul_le_of_le_one_left (abs_nonneg _) hΦ1'
    have e : varpi d * (1 - a * b) - varpi d * (1 - a' * b') = varpi d * (a' * b' - a * b) := by
      ring
    rw [e, abs_mul, abs_of_nonneg hw, abs_sub_comm]
    calc varpi d * |a * b - a' * b'| ≤ varpi d * (|a - a'| + |b - b'|) :=
          mul_le_mul_of_nonneg_left hprod hw
      _ ≤ varpi d * (trLipConst d * (2 : ℝ) ^ (-d) * ((2 : ℝ) ^ (-h) * |z - z'|) +
            ((if d ∈ Icc (4 : ℤ) (min 5 (14 - h)) then
              (1 / (c3RampDelta : ℝ)) * (2 : ℝ) ^ (-d) * ((2 : ℝ) ^ (-h) * |z - z'|) else 0) +
            (if h + d ≤ 14 then c3M1Lip (h + d) * (9 * |z - z'|) else 0))) :=
          mul_le_mul_of_nonneg_left (add_le_add hΦL hGL) hw
      _ = A d + P d + B d := by simp only [hA, hP, hB]; split_ifs <;> ring
  have hsum : |(1 - ∑ d ∈ s, varpi d * (1 - trCapFactor d (z / (2 : ℝ) ^ (h + d)) * G d z)) -
      (1 - ∑ d ∈ s, varpi d * (1 - trCapFactor d (z' / (2 : ℝ) ^ (h + d)) * G d z'))| ≤
      ∑ d ∈ s, A d + ∑ d ∈ s, P d + ∑ d ∈ s, B d := by
    rw [sub_sub_sub_cancel_left, abs_sub_comm, ← sum_sub_distrib, ← sum_add_distrib,
      ← sum_add_distrib]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum hterm)
  refine hsum.trans (le_of_eq ?_)
  have hAs : ∑ d ∈ s, A d = (2 : ℝ) ^ (-h) * ∑ d ∈ Icc (3 : ℤ) (17 - h),
      varpi d * trLipConst d * (2 : ℝ) ^ (-d) * |z - z'| := by
    rw [mul_sum]
    symm
    refine sum_subset (fun d hd => by simp only [s, mem_Icc] at hd ⊢; omega)
      (fun d hd hd' => by
        simp only [s, mem_Icc] at hd hd'
        rw [trLipConst_of_not_mem (by omega)]; simp) |>.trans
      (sum_congr rfl fun d _ => by simp only [hA]; ring)
  have hPs : ∑ d ∈ s, P d = (2 : ℝ) ^ (-h) * ∑ d ∈ Icc (4 : ℤ) (min 5 (14 - h)),
      varpi d * (1 / (c3RampDelta : ℝ)) * (2 : ℝ) ^ (-d) * |z - z'| := by
    simp only [hP]
    rw [← sum_filter, mul_sum]
    refine sum_congr ?_ fun d _ => by ring
    ext d; simp only [s, mem_filter, mem_Icc, le_min_iff]; omega
  have hBs : ∑ d ∈ s, B d = 9 * ∑ d ∈ Icc (2 : ℤ) (14 - h),
      varpi d * c3M1Lip (h + d) * |z - z'| := by
    simp only [hB]
    rw [← sum_filter, mul_sum]
    refine sum_congr ?_ fun d _ => by ring
    ext d; simp only [s, mem_filter, mem_Icc]; omega
  rw [hAs, hPs, hBs, ← sum_mul, ← sum_mul, ← sum_mul]
  ring

/-! ### 3. Rounded rational future costs `c3M1Node` -/

/-- Rounded factor `G_d = ⌈10^8 (φ⁺(k, z) + (1 - φ⁺(k, z)) g)⌉ / 10^8` for `d ∈ {4, 5}`. -/
def c3M1NodeMix (k z : ℤ) (g : ℚ) : ℚ :=
  (⌈(10 ^ 8 : ℚ) * (c3RampPhiUp k z + (1 - c3RampPhiUp k z) * g)⌉ : ℚ) / 10 ^ 8

theorem c3M1NodeMix_le_one {k z : ℤ} {g : ℚ} (hg1 : g ≤ 1) : c3M1NodeMix k z g ≤ 1 := by
  unfold c3M1NodeMix
  rw [div_le_one (by norm_num)]
  obtain ⟨hp0, hp1⟩ := c3RampPhiUp_mem_Icc k z
  have hle : c3RampPhiUp k z + (1 - c3RampPhiUp k z) * g ≤ 1 := by nlinarith
  have : ⌈(10 ^ 8 : ℚ) * (c3RampPhiUp k z + (1 - c3RampPhiUp k z) * g)⌉ ≤ 10 ^ 8 := by
    rw [Int.ceil_le]; push_cast; nlinarith
  exact_mod_cast this

theorem c3M1NodeMix_nonneg {k z : ℤ} {g : ℚ} (hg0 : 0 ≤ g) : 0 ≤ c3M1NodeMix k z g := by
  unfold c3M1NodeMix
  refine div_nonneg ?_ (by norm_num)
  obtain ⟨hp0, hp1⟩ := c3RampPhiUp_mem_Icc k z
  have hge : 0 ≤ c3RampPhiUp k z + (1 - c3RampPhiUp k z) * g := by nlinarith
  have : (0 : ℤ) ≤ ⌈(10 ^ 8 : ℚ) * (c3RampPhiUp k z + (1 - c3RampPhiUp k z) * g)⌉ :=
    Int.ceil_nonneg (by positivity)
  exact_mod_cast this

theorem le_c3M1NodeMix {k z : ℤ} {g : ℚ} :
    c3RampPhiUp k z + (1 - c3RampPhiUp k z) * g ≤ c3M1NodeMix k z g := by
  unfold c3M1NodeMix
  rw [le_div_iff₀ (by norm_num), mul_comm]
  exact Int.le_ceil _

/-- The M1 rounded future costs `cf⁺_h(z)`. -/
def c3M1Node (h z : ℤ) : ℚ :=
  if 15 ≤ h then 1
  else
    (⌈(10 ^ 8 : ℚ) * (1 - ∑ d ∈ (Icc (2 : ℤ) (17 - h)).attach,
        (((d : ℤ) : ℚ) - 1) * (2 : ℚ) ^ (-(d : ℤ)) *
          (1 - c3H17CapUp d ((z : ℚ) / 2 ^ (h + d)) *
            if h + d ≤ 14 then
              if (d : ℤ) ∉ ({4, 5} : Finset ℤ) then c3M1Node (h + d) (9 * z)
              else c3M1NodeMix (h + d) z (c3M1Node (h + d) (9 * z))
            else 1))⌉ : ℚ) / 10 ^ 8
termination_by (15 - h).toNat
decreasing_by
  all_goals (have := d.2; simp only [mem_Icc] at this; omega)

theorem c3M1Node_of_le {h : ℤ} (hh : 15 ≤ h) (z : ℤ) : c3M1Node h z = 1 := by
  rw [c3M1Node]; simp [hh]

theorem c3M1Node_of_lt {h : ℤ} (hh : h < 15) (z : ℤ) :
    c3M1Node h z =
      (⌈(10 ^ 8 : ℚ) * (1 - ∑ d ∈ Icc (2 : ℤ) (17 - h),
          ((d : ℚ) - 1) * (2 : ℚ) ^ (-d) *
            (1 - c3H17CapUp d ((z : ℚ) / 2 ^ (h + d)) *
              if h + d ≤ 14 then
                if d ∉ ({4, 5} : Finset ℤ) then c3M1Node (h + d) (9 * z)
                else c3M1NodeMix (h + d) z (c3M1Node (h + d) (9 * z))
              else 1))⌉ : ℚ) / 10 ^ 8 := by
  rw [c3M1Node, ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
    sum_attach _ (fun d : ℤ => ((d : ℚ) - 1) * (2 : ℚ) ^ (-d) *
      (1 - c3H17CapUp d ((z : ℚ) / 2 ^ (h + d)) *
        if h + d ≤ 14 then
          if d ∉ ({4, 5} : Finset ℤ) then c3M1Node (h + d) (9 * z)
          else c3M1NodeMix (h + d) z (c3M1Node (h + d) (9 * z))
        else 1))]

theorem c3M1Node_sum_cast {h : ℤ} (z : ℤ) :
    ((∑ d ∈ Icc (2 : ℤ) (17 - h),
          ((d : ℚ) - 1) * (2 : ℚ) ^ (-d) *
            (1 - c3H17CapUp d ((z : ℚ) / 2 ^ (h + d)) *
              if h + d ≤ 14 then
                if d ∉ ({4, 5} : Finset ℤ) then c3M1Node (h + d) (9 * z)
                else c3M1NodeMix (h + d) z (c3M1Node (h + d) (9 * z))
              else 1) : ℚ) : ℝ) =
      ∑ d ∈ Icc (2 : ℤ) (17 - h), varpi d *
        (1 - (c3H17CapUp d ((z : ℚ) / 2 ^ (h + d)) : ℝ) *
          if h + d ≤ 14 then
            if d ∉ ({4, 5} : Finset ℤ) then (c3M1Node (h + d) (9 * z) : ℝ)
            else (c3M1NodeMix (h + d) z (c3M1Node (h + d) (9 * z)) : ℝ)
          else 1) := by
  push_cast
  refine sum_congr rfl fun d hd => ?_
  rw [mem_Icc] at hd; rw [← m1_cast_pascal hd.1]; push_cast; split_ifs <;> simp

private theorem m1_sum_pascal_le_one (N : ℤ) :
    ∑ d ∈ Icc (2 : ℤ) N, ((d : ℚ) - 1) * (2 : ℚ) ^ (-d) ≤ 1 := by
  have key : ((∑ d ∈ Icc (2 : ℤ) N, ((d : ℚ) - 1) * (2 : ℚ) ^ (-d) : ℚ) : ℝ) ≤ 1 := by
    push_cast
    have hs : ∑ d ∈ Icc (2 : ℤ) N, ((d : ℝ) - 1) * (2 : ℝ) ^ (-d) =
        ∑ n ∈ range (N - 1).toNat, varpi ((n : ℤ) + 2) := by
      symm
      refine sum_nbij' (fun n : ℕ => (n : ℤ) + 2) (fun d => (d - 2).toNat)
        (fun _ hn => by simp only [mem_range, mem_Icc] at hn ⊢; omega)
        (fun _ hd => by simp only [mem_range, mem_Icc] at hd ⊢; omega)
        (fun _ _ => by simp)
        (fun _ hd => by simp only [mem_Icc] at hd; omega)
        (fun _ _ => by rw [varpi_of_two_le (by omega)])
    rw [hs]
    exact sum_le_hasSum _ (fun _ _ => varpi_nonneg _) hasSum_varpi_add_two
  exact_mod_cast key

theorem c3M1Node_mem_Icc (h z : ℤ) : c3M1Node h z ∈ Set.Icc (0 : ℚ) 1 := by
  induction hn : (15 - h).toNat using Nat.strong_induction_on generalizing h z with
  | _ n ih =>
  rcases le_or_gt 15 h with hh | hh
  · rw [c3M1Node_of_le hh]; exact ⟨zero_le_one, le_rfl⟩
  rw [c3M1Node_of_lt hh]
  set s := Icc (2 : ℤ) (17 - h)
  set f : ℤ → ℚ := fun d => 1 - c3H17CapUp d ((z : ℚ) / 2 ^ (h + d)) *
    if h + d ≤ 14 then
      if d ∉ ({4, 5} : Finset ℤ) then c3M1Node (h + d) (9 * z)
      else c3M1NodeMix (h + d) z (c3M1Node (h + d) (9 * z))
    else 1 with hf
  have hb : ∀ d ∈ s, f d ∈ Set.Icc (0 : ℚ) 1 := by
    intro d hd
    have hds := mem_Icc.mp hd
    have hG : (if h + d ≤ 14 then
        if d ∉ ({4, 5} : Finset ℤ) then c3M1Node (h + d) (9 * z)
        else c3M1NodeMix (h + d) z (c3M1Node (h + d) (9 * z))
      else 1) ∈ Set.Icc (0 : ℚ) 1 := by
      by_cases h14 : h + d ≤ 14
      · rw [ite_eq_left h14]
        by_cases h45 : d ∈ ({4, 5} : Finset ℤ)
        · rw [ite_eq_right (not_not_intro h45)]
          obtain ⟨hg0, hg1⟩ := ih (15 - (h + d)).toNat (by omega) (h + d) (9 * z) rfl
          exact ⟨c3M1NodeMix_nonneg hg0, c3M1NodeMix_le_one hg1⟩
        · rw [ite_eq_left h45]
          exact ih (15 - (h + d)).toNat (by omega) (h + d) (9 * z) rfl
      · rw [ite_eq_right h14]; exact ⟨zero_le_one, le_rfl⟩
    have hU0 := c3H17CapUp_nonneg d ((z : ℚ) / 2 ^ (h + d))
    have hU1 := c3H17CapUp_le_one d ((z : ℚ) / 2 ^ (h + d))
    exact ⟨by simp only [hf]; nlinarith [hG.1, hG.2], by simp only [hf]; nlinarith [hG.1, hG.2]⟩
  have hw0 : ∀ d ∈ s, (0 : ℚ) ≤ ((d : ℚ) - 1) * (2 : ℚ) ^ (-d) := fun d hd => by
    have : (2 : ℚ) ≤ d := by exact_mod_cast (mem_Icc.mp hd).1
    have : (0 : ℚ) ≤ (d : ℚ) - 1 := by linarith
    positivity
  have hsum0 : 0 ≤ ∑ d ∈ s, ((d : ℚ) - 1) * (2 : ℚ) ^ (-d) * f d :=
    sum_nonneg fun d hd => mul_nonneg (hw0 d hd) (hb d hd).1
  have hsum1 : ∑ d ∈ s, ((d : ℚ) - 1) * (2 : ℚ) ^ (-d) * f d ≤ 1 :=
    (sum_le_sum fun d hd => mul_le_of_le_one_right (hw0 d hd) (hb d hd).2).trans
      (m1_sum_pascal_le_one (17 - h))
  refine ⟨div_nonneg ?_ (by norm_num), (div_le_one (by norm_num)).2 ?_⟩
  · have : (0 : ℤ) ≤ ⌈(10 ^ 8 : ℚ) * (1 - ∑ d ∈ s, ((d : ℚ) - 1) * (2 : ℚ) ^ (-d) * f d)⌉ :=
      Int.ceil_nonneg (mul_nonneg (by norm_num) (by linarith))
    exact_mod_cast this
  · have : ⌈(10 ^ 8 : ℚ) * (1 - ∑ d ∈ s, ((d : ℚ) - 1) * (2 : ℚ) ^ (-d) * f d)⌉ ≤ 10 ^ 8 := by
      rw [Int.ceil_le]; push_cast; nlinarith
    exact_mod_cast this

theorem c3M1Node_nonneg (h z : ℤ) : 0 ≤ c3M1Node h z := (c3M1Node_mem_Icc h z).1

theorem c3M1Node_le_one (h z : ℤ) : c3M1Node h z ≤ 1 := (c3M1Node_mem_Icc h z).2

theorem c3M1Cost_le_c3M1Node (h z : ℤ) : c3M1Cost h z ≤ c3M1Node h z := by
  induction hn : (15 - h).toNat using Nat.strong_induction_on generalizing h z with
  | _ n ih =>
  rcases le_or_gt 15 h with hh | hh
  · rw [c3M1Cost_of_le hh, c3M1Node_of_le hh, Rat.cast_one]
  rw [c3M1Cost_of_lt hh, c3M1Node_of_lt hh]
  set x : ℚ := 1 - ∑ d ∈ Icc (2 : ℤ) (17 - h),
      ((d : ℚ) - 1) * (2 : ℚ) ^ (-d) *
        (1 - c3H17CapUp d ((z : ℚ) / 2 ^ (h + d)) *
          if h + d ≤ 14 then
            if d ∉ ({4, 5} : Finset ℤ) then c3M1Node (h + d) (9 * z)
            else c3M1NodeMix (h + d) z (c3M1Node (h + d) (9 * z))
          else 1) with hx
  have hceil : x ≤ (⌈(10 ^ 8 : ℚ) * x⌉ : ℚ) / 10 ^ 8 := by
    rw [le_div_iff₀ (by norm_num), mul_comm]; exact Int.le_ceil _
  refine le_trans ?_ (Rat.cast_le.mpr hceil)
  rw [hx, Rat.cast_sub, Rat.cast_one, c3M1Node_sum_cast]
  refine sub_le_sub_left (sum_le_sum fun d hd => ?_) 1
  have hds := mem_Icc.mp hd
  refine mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ 1) (varpi_nonneg d)
  have hθ : ((((z : ℚ) / 2 ^ (h + d) : ℚ)) : ℝ) = (z : ℝ) / (2 : ℝ) ^ (h + d) := by
    push_cast; rfl
  have hΦ := trCapFactor_le_c3H17CapUp d ((z : ℚ) / 2 ^ (h + d))
  have hU0 : (0 : ℝ) ≤ (c3H17CapUp d ((z : ℚ) / 2 ^ (h + d)) : ℝ) := by
    exact_mod_cast c3H17CapUp_nonneg d _
  rw [hθ] at hΦ
  by_cases h14 : h + d ≤ 14
  · rw [ite_eq_left h14, ite_eq_left h14]
    by_cases h45 : d ∈ ({4, 5} : Finset ℤ)
    · rw [ite_eq_right (not_not_intro h45), ite_eq_right (not_not_intro h45)]
      obtain ⟨hg0, hg1⟩ := c3M1Cost_mem_Icc (h + d) (9 * (z : ℝ))
      have hRG : c3M1Cost (h + d) (9 * (z : ℝ)) ≤ (c3M1Node (h + d) (9 * z) : ℝ) := by
        have := ih (15 - (h + d)).toNat (by omega) (h + d) (9 * z) rfl
        push_cast at this; exact this
      have hG1 : (c3M1Node (h + d) (9 * z) : ℝ) ≤ 1 := by
        exact_mod_cast c3M1Node_le_one (h + d) (9 * z)
      obtain ⟨hp0, hp1⟩ := c3RampPhi_mem_Icc ((z : ℝ) / (2 : ℝ) ^ (h + d))
      have hpu_le1 : (c3RampPhiUp (h + d) z : ℝ) ≤ 1 := by
        exact_mod_cast c3RampPhiUp_le_one (h + d) z
      have hmix_ge : (c3RampPhiUp (h + d) z : ℝ) +
          (1 - (c3RampPhiUp (h + d) z : ℝ)) * (c3M1Node (h + d) (9 * z) : ℝ) ≤
          (c3M1NodeMix (h + d) z (c3M1Node (h + d) (9 * z)) : ℝ) := by
        exact_mod_cast le_c3M1NodeMix (k := h + d) (z := z) (g := c3M1Node (h + d) (9 * z))
      have hcomb : c3RampPhi ((z : ℝ) / (2 : ℝ) ^ (h + d)) +
          (1 - c3RampPhi ((z : ℝ) / (2 : ℝ) ^ (h + d))) * c3M1Cost (h + d) (9 * (z : ℝ)) ≤
          (c3M1NodeMix (h + d) z (c3M1Node (h + d) (9 * z)) : ℝ) := by
        by_cases hhp : 1 ≤ h + d
        · have hphi_le := c3RampPhi_le_c3RampPhiUp hhp z
          have h1 : c3RampPhi ((z : ℝ) / (2 : ℝ) ^ (h + d)) +
              (1 - c3RampPhi ((z : ℝ) / (2 : ℝ) ^ (h + d))) * c3M1Cost (h + d) (9 * (z : ℝ)) ≤
              (c3RampPhiUp (h + d) z : ℝ) +
                (1 - (c3RampPhiUp (h + d) z : ℝ)) * (c3M1Node (h + d) (9 * z) : ℝ) := by
            nlinarith
          exact h1.trans hmix_ge
        · have hup1 : c3RampPhiUp (h + d) z = 1 := by
            unfold c3RampPhiUp; rw [ite_eq_right hhp]
          have hmix1 : (1 : ℝ) ≤ (c3M1NodeMix (h + d) z (c3M1Node (h + d) (9 * z)) : ℝ) := by
            rw [hup1, Rat.cast_one] at hmix_ge; linarith
          nlinarith
      have hR0 : 0 ≤ c3RampPhi ((z : ℝ) / (2 : ℝ) ^ (h + d)) +
          (1 - c3RampPhi ((z : ℝ) / (2 : ℝ) ^ (h + d))) * c3M1Cost (h + d) (9 * (z : ℝ)) := by
        nlinarith
      calc trCapFactor d ((z : ℝ) / 2 ^ (h + d)) *
            (c3RampPhi ((z : ℝ) / (2 : ℝ) ^ (h + d)) +
              (1 - c3RampPhi ((z : ℝ) / (2 : ℝ) ^ (h + d))) * c3M1Cost (h + d) (9 * (z : ℝ)))
          ≤ (c3H17CapUp d ((z : ℚ) / 2 ^ (h + d)) : ℝ) *
            (c3RampPhi ((z : ℝ) / (2 : ℝ) ^ (h + d)) +
              (1 - c3RampPhi ((z : ℝ) / (2 : ℝ) ^ (h + d))) * c3M1Cost (h + d) (9 * (z : ℝ))) :=
            mul_le_mul_of_nonneg_right hΦ hR0
        _ ≤ _ := mul_le_mul_of_nonneg_left hcomb hU0
    · rw [ite_eq_left h45, ite_eq_left h45]
      have hR0 := (c3M1Cost_mem_Icc (h + d) (9 * (z : ℝ))).1
      have hRG : c3M1Cost (h + d) (9 * (z : ℝ)) ≤ (c3M1Node (h + d) (9 * z) : ℝ) := by
        have := ih (15 - (h + d)).toNat (by omega) (h + d) (9 * z) rfl
        push_cast at this; exact this
      calc trCapFactor d ((z : ℝ) / 2 ^ (h + d)) * c3M1Cost (h + d) (9 * (z : ℝ))
          ≤ (c3H17CapUp d ((z : ℚ) / 2 ^ (h + d)) : ℝ) * c3M1Cost (h + d) (9 * (z : ℝ)) :=
            mul_le_mul_of_nonneg_right hΦ hR0
        _ ≤ _ := mul_le_mul_of_nonneg_left hRG hU0
  · rw [ite_eq_right h14, ite_eq_right h14]; simpa using hΦ

private theorem m1_intCast_add_mul_two_pow_div {e : ℤ} (he : e ≤ 17) (z k : ℤ) :
    ((z + k * 2 ^ 17 : ℤ) : ℚ) / 2 ^ e =
      (z : ℚ) / 2 ^ e + ((k * 2 ^ (17 - e).toNat : ℤ) : ℚ) := by
  have h2 : (2 : ℚ) ^ (17 : ℕ) = 2 ^ e * 2 ^ ((17 - e).toNat : ℕ) := by
    rw [← zpow_natCast, ← zpow_natCast, Int.toNat_of_nonneg (by omega),
      ← zpow_add₀ two_ne_zero]
    norm_num
  push_cast
  rw [show (131072 : ℚ) = 2 ^ (17 : ℕ) by norm_num, h2]
  field_simp

theorem c3M1Node_add_mul_two_pow (h z k : ℤ) :
    c3M1Node h (z + k * 2 ^ 17) = c3M1Node h z := by
  rcases le_or_gt 15 h with hh | hh
  · rw [c3M1Node_of_le hh, c3M1Node_of_le hh]
  rw [c3M1Node_of_lt hh, c3M1Node_of_lt hh]
  refine congrArg (fun s : ℚ => (⌈(10 ^ 8 : ℚ) * (1 - s)⌉ : ℚ) / 10 ^ 8)
    (sum_congr rfl fun d hd => ?_)
  have hd' := mem_Icc.mp hd
  have h9 : 9 * (z + k * 2 ^ 17) = 9 * z + 9 * k * 2 ^ 17 := by ring
  rw [m1_intCast_add_mul_two_pow_div (by omega), c3H17CapUp_add_intCast, h9]
  by_cases h14 : h + d ≤ 14
  · rw [ite_eq_left h14, ite_eq_left h14]
    by_cases h45 : d ∈ ({4, 5} : Finset ℤ)
    · rw [ite_eq_right (not_not_intro h45), ite_eq_right (not_not_intro h45)]
      unfold c3M1NodeMix
      rw [c3RampPhiUp_add_mul_two_pow (by omega) z k,
        c3M1Node_add_mul_two_pow (h + d) (9 * z) (9 * k)]
    · rw [ite_eq_left h45, ite_eq_left h45,
        c3M1Node_add_mul_two_pow (h + d) (9 * z) (9 * k)]
  · rw [ite_eq_right h14, ite_eq_right h14]
termination_by (15 - h).toNat
decreasing_by
  all_goals (simp only [mem_Icc] at *; omega)

/-! ### 4. Unified 135-row cost table (incl. 8 all-odd bridge rows + partial row `(5,5)`) -/

/-- Whether row `(c, o)` at integer `m` qualifies for the joint future-cost bound:
all `c ∉ {4, 5}`, all low closing rows `(4, 1..4)` and `(5, 1..4)`, and `(5, 5)` when
`m % 32 ∉ {1, 31}`. -/
def c3M1HasJoint (c o m : ℤ) : Prop :=
  c ∉ ({4, 5} : Finset ℤ) ∨ o ≤ 4 ∨ (c = 5 ∧ o = 5 ∧ m % 32 ≠ 1 ∧ m % 32 ≠ 31)

instance (c o m : ℤ) : Decidable (c3M1HasJoint c o m) := by
  unfold c3M1HasJoint; infer_instance

/-- The unified M1 cost table `ct^{M1}_{c,o}(m)`. -/
def c3M1Table (c o m : ℤ) : ℚ :=
  min (min 1
      (if 3 ≤ c then
        min (1 - c3NarrowDeficit c o)
          (c3H17CapUp c ((m : ℚ) / 2 ^ o) +
            (⌈(10 ^ 8 : ℚ) * ((10 ^ 6 : ℚ)⁻¹ * (trLipConst c * 2 ^ (-o)))⌉ : ℚ) / 10 ^ 8)
      else 1))
    (if c3M1HasJoint c o m then
      (⌈(10 ^ 8 : ℚ) * (c3H17CapUp c ((m : ℚ) / 2 ^ o) * c3M1Node o (9 * m))⌉ : ℚ) / 10 ^ 8 +
        (⌈(10 ^ 8 : ℚ) * ((10 ^ 6 : ℚ)⁻¹ * (trLipConst c * 2 ^ (-o) + 9 * c3M1Lip o))⌉ : ℚ) /
          10 ^ 8
    else 1)

theorem c3M1Table_le_one (c o m : ℤ) : c3M1Table c o m ≤ 1 :=
  (min_le_left _ _).trans (min_le_left _ _)

theorem le_c3M1Table {c o m : ℤ} {x : ℚ} (h₁ : x ≤ 1)
    (hp : 3 ≤ c → x ≤ 1 - c3NarrowDeficit c o)
    (hd : 3 ≤ c → x ≤ c3H17CapUp c ((m : ℚ) / 2 ^ o) +
      (⌈(10 ^ 8 : ℚ) * ((10 ^ 6 : ℚ)⁻¹ * (trLipConst c * 2 ^ (-o)))⌉ : ℚ) / 10 ^ 8)
    (hj : c3M1HasJoint c o m → x ≤
      (⌈(10 ^ 8 : ℚ) * (c3H17CapUp c ((m : ℚ) / 2 ^ o) * c3M1Node o (9 * m))⌉ : ℚ) / 10 ^ 8 +
        (⌈(10 ^ 8 : ℚ) * ((10 ^ 6 : ℚ)⁻¹ * (trLipConst c * 2 ^ (-o) + 9 * c3M1Lip o))⌉ : ℚ) /
          10 ^ 8) :
    x ≤ c3M1Table c o m := by
  unfold c3M1Table
  refine le_min (le_min h₁ ?_) ?_
  · split_ifs with hc
    · exact le_min (hp hc) (hd hc)
    · exact h₁
  · split_ifs with hc
    · exact hj hc
    · exact h₁

theorem c3M1Table_nonneg (c o m : ℤ) : 0 ≤ c3M1Table c o m := by
  have hU := c3H17CapUp_nonneg c ((m : ℚ) / 2 ^ o)
  have hℓ : 0 ≤ trLipConst c * (2 : ℚ) ^ (-o) :=
    mul_nonneg (trLipConst_nonneg c) (zpow_nonneg (by norm_num) _)
  have hceil {x : ℚ} (hx : 0 ≤ x) : 0 ≤ (⌈(10 ^ 8 : ℚ) * x⌉ : ℚ) / 10 ^ 8 := by
    have : (0 : ℤ) ≤ ⌈(10 ^ 8 : ℚ) * x⌉ := Int.ceil_nonneg (by positivity)
    have : (0 : ℚ) ≤ (⌈(10 ^ 8 : ℚ) * x⌉ : ℚ) := by exact_mod_cast this
    positivity
  refine le_c3M1Table zero_le_one (fun _ => sub_nonneg.mpr (c3NarrowDeficit_lt_one c o).le)
    (fun _ => add_nonneg hU (hceil (mul_nonneg (by norm_num) hℓ)))
    (fun _ => add_nonneg (hceil (mul_nonneg hU (c3M1Node_nonneg o (9 * m))))
      (hceil (mul_nonneg (by norm_num) (add_nonneg hℓ (mul_nonneg (by norm_num)
        (c3M1Lip_nonneg o))))))

theorem c3M1Table_mem_Icc (c o m : ℤ) : c3M1Table c o m ∈ Set.Icc (0 : ℚ) 1 :=
  ⟨c3M1Table_nonneg c o m, c3M1Table_le_one c o m⟩

theorem c3M1Table_add_mul_two_pow (c : ℤ) {o : ℤ} (ho : o ≤ 17) (m k : ℤ) :
    c3M1Table c o (m + k * 2 ^ 17) = c3M1Table c o m := by
  have h9 : 9 * (m + k * 2 ^ 17) = 9 * m + 9 * k * 2 ^ 17 := by ring
  have h32 : (m + k * 2 ^ 17) % 32 = m % 32 := by
    rw [show m + k * 2 ^ 17 = m + (k * 4096) * 32 by ring, Int.add_mul_emod_self_right]
  have hJ : c3M1HasJoint c o (m + k * 2 ^ 17) ↔ c3M1HasJoint c o m := by
    simp only [c3M1HasJoint, h32]
  unfold c3M1Table
  rw [m1_intCast_add_mul_two_pow_div ho, c3H17CapUp_add_intCast, h9, c3M1Node_add_mul_two_pow]
  by_cases hj : c3M1HasJoint c o m
  · rw [ite_eq_left (hJ.mpr hj), ite_eq_left hj]
  · rw [ite_eq_right (fun h => hj (hJ.mp h)), ite_eq_right hj]

/-! ### 5. Means, centred sums, ranges, aggregates `c3M1S`, `c3M1Delta` -/

def c3M1Mean (c o s : ℤ) : ℚ :=
  (∑ k ∈ range (2 ^ 14), c3M1Table c o (9 ^ k * s)) / 2 ^ 14

theorem c3M1Mean_mul (c o s : ℤ) :
    2 ^ 14 * c3M1Mean c o s = ∑ k ∈ range (2 ^ 14), c3M1Table c o (9 ^ k * s) := by
  unfold c3M1Mean; field_simp

def c3M1CentredSum (c o s : ℤ) (k : ℕ) : ℚ :=
  ∑ j ∈ range k, (c3M1Table c o (9 ^ j * s) - c3M1Mean c o s)

theorem c3M1CentredSum_two_pow_fourteen (c o s : ℤ) :
    c3M1CentredSum c o s (2 ^ 14) = 0 := by
  unfold c3M1CentredSum
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← c3M1Mean_mul]
  push_cast; ring

def c3M1Range (c o s : ℤ) : ℚ :=
  (range (2 ^ 14 + 1)).sup' nonempty_range_add_one (c3M1CentredSum c o s) -
    (range (2 ^ 14 + 1)).inf' nonempty_range_add_one (c3M1CentredSum c o s)

theorem c3M1CentredSum_sub_le_c3M1Range (c o s : ℤ) {k l : ℕ} (hk : k ≤ 2 ^ 14) (hl : l ≤ 2 ^ 14) :
    c3M1CentredSum c o s k - c3M1CentredSum c o s l ≤ c3M1Range c o s :=
  sub_le_sub (le_sup' _ (mem_range.2 (by omega))) (inf'_le _ (mem_range.2 (by omega)))

theorem c3M1Range_nonneg (c o s : ℤ) : 0 ≤ c3M1Range c o s := by
  have := c3M1CentredSum_sub_le_c3M1Range c o s (k := 0) (l := 0) (Nat.zero_le _) (Nat.zero_le _)
  simpa using this

def c3M1S (s : ℤ) : ℚ :=
  ∑ c ∈ Icc (2 : ℤ) 16, ((c : ℚ) - 1) * (2 : ℚ) ^ (-c) *
    ∑ o ∈ Icc (1 : ℤ) c, (1 - c3M1Mean c o s)

theorem c3M1S_cast (s : ℤ) :
    ((c3M1S s : ℚ) : ℝ) =
      ∑ c ∈ Icc (2 : ℤ) 16, varpi c * ∑ o ∈ Icc (1 : ℤ) c, ((1 - c3M1Mean c o s : ℚ) : ℝ) := by
  rw [c3M1S, Rat.cast_sum]
  refine sum_congr rfl fun c hc => ?_
  rw [Rat.cast_mul, m1_cast_pascal (mem_Icc.mp hc).1, Rat.cast_sum]

def c3M1Delta (s : ℤ) : ℚ :=
  ∑ c ∈ Icc (2 : ℤ) 16, ((c : ℚ) - 1) * (2 : ℚ) ^ (-c) * ∑ o ∈ Icc (1 : ℤ) c, c3M1Range c o s

theorem c3M1Delta_cast (s : ℤ) :
    (c3M1Delta s : ℝ) =
      ∑ c ∈ Icc (2 : ℤ) 16, varpi c * ∑ o ∈ Icc (1 : ℤ) c, (c3M1Range c o s : ℝ) := by
  rw [c3M1Delta]; push_cast
  refine sum_congr rfl fun c hc => ?_
  rw [mem_Icc] at hc; rw [← m1_cast_pascal hc.1]; push_cast; rfl

theorem c3M1Delta_nonneg (s : ℤ) : 0 ≤ c3M1Delta s := by
  rw [← Rat.cast_nonneg (K := ℝ), c3M1Delta_cast]
  exact sum_nonneg fun c _ => mul_nonneg (varpi_nonneg c)
    (sum_nonneg fun o _ => by exact_mod_cast c3M1Range_nonneg c o s)

/-! ### 6. Cell upper bound for M1 -/

private theorem m1_cast_le_ceil_div (q : ℚ) :
    (q : ℝ) ≤ (((⌈(10 ^ 8 : ℚ) * q⌉ : ℚ) / 10 ^ 8 : ℚ) : ℝ) := by
  have : q ≤ (⌈(10 ^ 8 : ℚ) * q⌉ : ℚ) / 10 ^ 8 := by
    rw [le_div_iff₀ (by norm_num), mul_comm]; exact Int.le_ceil _
  exact_mod_cast this

private theorem m1_mul_le_mul_add_abs {a a' b b' : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (ha' : a' ∈ Set.Icc (0 : ℝ) 1) :
    a * b ≤ a' * b' + |a - a'| + |b - b'| := by
  have h₁ : (a - a') * b ≤ |a - a'| :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) hb.1).trans
      ((mul_le_mul_of_nonneg_left hb.2 (abs_nonneg _)).trans_eq (mul_one _))
  have h₂ : a' * (b - b') ≤ |b - b'| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) ha'.1).trans
      ((mul_le_mul_of_nonneg_right ha'.2 (abs_nonneg _)).trans_eq (one_mul _))
  nlinarith

private theorem m1_abs_trCapFactor_sub_le_cell {c o m : ℤ} {β : ℝ} (hβ : |β| ≤ 1 / 10 ^ 6) :
    |trCapFactor c (((m : ℝ) + β) / (2 : ℝ) ^ o) - trCapFactor c ((m : ℝ) / (2 : ℝ) ^ o)| ≤
      (10 ^ 6 : ℝ)⁻¹ * ((trLipConst c : ℝ) * (2 : ℝ) ^ (-o)) := by
  set x : ℝ := m + β with hx
  have h2o : (0 : ℝ) < (2 : ℝ) ^ o := zpow_pos (by norm_num) o
  have hθ : |x / (2 : ℝ) ^ o - (m : ℝ) / (2 : ℝ) ^ o| ≤ (10 ^ 6 : ℝ)⁻¹ * (2 : ℝ) ^ (-o) := by
    rw [← sub_div, hx, add_sub_cancel_left, abs_div, abs_of_pos h2o, zpow_neg, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (by simpa [one_div] using hβ) (inv_nonneg.2 h2o.le)
  have hℓ0 : (0 : ℝ) ≤ trLipConst c := by exact_mod_cast trLipConst_nonneg c
  refine (abs_trCapFactor_sub_le c _ _).trans ?_
  calc (trLipConst c : ℝ) * |x / (2 : ℝ) ^ o - (m : ℝ) / (2 : ℝ) ^ o|
      ≤ (trLipConst c : ℝ) * ((10 ^ 6 : ℝ)⁻¹ * (2 : ℝ) ^ (-o)) :=
        mul_le_mul_of_nonneg_left hθ hℓ0
    _ = (10 ^ 6 : ℝ)⁻¹ * ((trLipConst c : ℝ) * (2 : ℝ) ^ (-o)) := by ring

theorem c3M1ProductCost_le_joint {c o m : ℤ} {β : ℝ} (hβ : |β| ≤ 1 / 10 ^ 6) :
    trCapFactor c (((m : ℝ) + β) / (2 : ℝ) ^ o) * c3M1Cost o (9 * ((m : ℝ) + β)) ≤
      (((⌈(10 ^ 8 : ℚ) * (c3H17CapUp c ((m : ℚ) / 2 ^ o) * c3M1Node o (9 * m))⌉ : ℚ) / 10 ^ 8 +
        (⌈(10 ^ 8 : ℚ) * ((10 ^ 6 : ℚ)⁻¹ * (trLipConst c * 2 ^ (-o) + 9 * c3M1Lip o))⌉ : ℚ) /
          10 ^ 8 : ℚ) : ℝ) := by
  set x : ℝ := m + β with hx
  have hA' := trCapFactor_mem_Icc c ((m : ℝ) / (2 : ℝ) ^ o)
  have hB := c3M1Cost_mem_Icc o (9 * x)
  have hU : trCapFactor c ((m : ℝ) / (2 : ℝ) ^ o) ≤ (c3H17CapUp c ((m : ℚ) / 2 ^ o) : ℝ) := by
    have := trCapFactor_le_c3H17CapUp c ((m : ℚ) / 2 ^ o); push_cast at this; exact this
  have hLa := m1_abs_trCapFactor_sub_le_cell (c := c) (o := o) (m := m) hβ
  have hLb : |c3M1Cost o (9 * x) - c3M1Cost o (9 * (m : ℝ))| ≤
      (10 ^ 6 : ℝ)⁻¹ * (9 * (c3M1Lip o : ℝ)) := by
    refine (abs_c3M1Cost_sub_le o _ _).trans ?_
    have hL0 : (0 : ℝ) ≤ c3M1Lip o := by exact_mod_cast c3M1Lip_nonneg o
    have : |9 * x - 9 * (m : ℝ)| ≤ 9 * (10 ^ 6 : ℝ)⁻¹ := by
      rw [← mul_sub, hx, add_sub_cancel_left, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9)]
      have : |β| ≤ (10 ^ 6 : ℝ)⁻¹ := by simpa [one_div] using hβ
      linarith
    calc (c3M1Lip o : ℝ) * |9 * x - 9 * (m : ℝ)| ≤ (c3M1Lip o : ℝ) * (9 * (10 ^ 6 : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left this hL0
      _ = (10 ^ 6 : ℝ)⁻¹ * (9 * (c3M1Lip o : ℝ)) := by ring
  have hG : c3M1Cost o (9 * (m : ℝ)) ≤ (c3M1Node o (9 * m) : ℝ) := by
    have := c3M1Cost_le_c3M1Node o (9 * m); push_cast at this; exact this
  have hB' := c3M1Cost_mem_Icc o (9 * (m : ℝ))
  have hcentre : trCapFactor c ((m : ℝ) / (2 : ℝ) ^ o) * c3M1Cost o (9 * (m : ℝ)) ≤
      (c3H17CapUp c ((m : ℚ) / 2 ^ o) : ℝ) * (c3M1Node o (9 * m) : ℝ) :=
    mul_le_mul hU hG hB'.1 (by exact_mod_cast c3H17CapUp_nonneg c _)
  have hmain := m1_mul_le_mul_add_abs (a := trCapFactor c (x / (2 : ℝ) ^ o))
    (b' := c3M1Cost o (9 * (m : ℝ))) hB hA'
  have hc₁ := m1_cast_le_ceil_div (c3H17CapUp c ((m : ℚ) / 2 ^ o) * c3M1Node o (9 * m))
  have hc₂ := m1_cast_le_ceil_div ((10 ^ 6 : ℚ)⁻¹ * (trLipConst c * 2 ^ (-o) + 9 * c3M1Lip o))
  push_cast at hc₁ hc₂ ⊢
  linarith

/-- The M1 first-crossing cell cost function. -/
noncomputable def c3M1FirstCost (c o m : ℤ) (x : ℝ) : ℝ :=
  if c3M1HasJoint c o m then
    trCapFactor c (x / (2 : ℝ) ^ o) * c3M1Cost o (9 * x)
  else trCapFactor c (x / (2 : ℝ) ^ o)

theorem c3M1FirstCost_le_c3M1Table {c o m : ℤ} (hc : c ≤ 16) (ho : 1 ≤ o) (hm : Odd m)
    {β : ℝ} (hβ : |β| ≤ 1 / 10 ^ 6) :
    c3M1FirstCost c o m (m + β) ≤ (c3M1Table c o m : ℝ) := by
  set x : ℝ := m + β
  have hA := trCapFactor_mem_Icc c (x / (2 : ℝ) ^ o)
  have hB := c3M1Cost_mem_Icc o (9 * x)
  have hxa : c3M1FirstCost c o m x ≤ trCapFactor c (x / (2 : ℝ) ^ o) := by
    unfold c3M1FirstCost
    split_ifs
    · exact mul_le_of_le_one_right hA.1 hB.2
    · exact le_rfl
  have hx1 : c3M1FirstCost c o m x ≤ 1 := hxa.trans hA.2
  have hU : trCapFactor c ((m : ℝ) / (2 : ℝ) ^ o) ≤ (c3H17CapUp c ((m : ℚ) / 2 ^ o) : ℝ) := by
    have := trCapFactor_le_c3H17CapUp c ((m : ℚ) / 2 ^ o); push_cast at this; exact this
  have hLa := m1_abs_trCapFactor_sub_le_cell (c := c) (o := o) (m := m) hβ
  have hpacket : 3 ≤ c → c3M1FirstCost c o m x ≤ ((1 - c3NarrowDeficit c o : ℚ) : ℝ) := by
    intro h3
    refine hxa.trans ?_
    push_cast
    exact trCapFactor_le_one_sub_c3NarrowDeficit h3 hc ho hm hβ
  have hdirect : c3M1FirstCost c o m x ≤ ((c3H17CapUp c ((m : ℚ) / 2 ^ o) +
      (⌈(10 ^ 8 : ℚ) * ((10 ^ 6 : ℚ)⁻¹ * (trLipConst c * 2 ^ (-o)))⌉ : ℚ) / 10 ^ 8 : ℚ) : ℝ) := by
    have hc' := m1_cast_le_ceil_div ((10 ^ 6 : ℚ)⁻¹ * (trLipConst c * 2 ^ (-o)))
    push_cast at hc' ⊢
    linarith [(abs_le.1 hLa).2]
  unfold c3M1Table
  rw [Rat.cast_min, Rat.cast_min]
  refine le_min (le_min (by simpa using hx1) ?_) ?_
  · split_ifs with hc3
    · push_cast
      exact le_min (by simpa using hpacket hc3) (by simpa using hdirect)
    · simpa using hx1
  · split_ifs with hj
    · unfold c3M1FirstCost
      rw [ite_eq_left hj]
      exact c3M1ProductCost_le_joint hβ
    · simpa using hx1

end CollatzPosDens
