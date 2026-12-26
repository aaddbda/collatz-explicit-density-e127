/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/
module

public import CollatzPosDens.Attr
public import CollatzPosDens.Case3.C3M1Cost
public import CollatzPosDens.Case3.C3M1DataRowSpecA
public import CollatzPosDens.Case3.C3M1DataRowSpecB

/-!
# The aggregate M1 deficits and ranges of the four phase classes

Exact certified values of `(c3M1S s, c3M1Delta s)` for `s ∈ {1, 3, 5, 7}` (`δ = 1/80`).
-/

@[expose] public section

namespace CollatzPosDens

open Finset

namespace C3M1Values

theorem m1RowMR_all {c o : ℕ} (hc2 : 2 ≤ c) (hc : c ≤ 16) (ho1 : 1 ≤ o) (hoc : o ≤ c) :
    M1RowMR c o := by
  interval_cases c
  · interval_cases o
    · exact m1RowMR_2_1
    · exact m1RowMR_2_2
  · interval_cases o
    · exact m1RowMR_3_1
    · exact m1RowMR_3_2
    · exact m1RowMR_3_3
  · interval_cases o
    · exact m1RowMR_4_1
    · exact m1RowMR_4_2
    · exact m1RowMR_4_3
    · exact m1RowMR_4_4
  · interval_cases o
    · exact m1RowMR_5_1
    · exact m1RowMR_5_2
    · exact m1RowMR_5_3
    · exact m1RowMR_5_4
    · exact m1RowMR_5_5
  · interval_cases o
    · exact m1RowMR_6_1
    · exact m1RowMR_6_2
    · exact m1RowMR_6_3
    · exact m1RowMR_6_4
    · exact m1RowMR_6_5
    · exact m1RowMR_6_6
  · interval_cases o
    · exact m1RowMR_7_1
    · exact m1RowMR_7_2
    · exact m1RowMR_7_3
    · exact m1RowMR_7_4
    · exact m1RowMR_7_5
    · exact m1RowMR_7_6
    · exact m1RowMR_7_7
  · interval_cases o
    · exact m1RowMR_8_1
    · exact m1RowMR_8_2
    · exact m1RowMR_8_3
    · exact m1RowMR_8_4
    · exact m1RowMR_8_5
    · exact m1RowMR_8_6
    · exact m1RowMR_8_7
    · exact m1RowMR_8_8
  · interval_cases o
    · exact m1RowMR_9_1
    · exact m1RowMR_9_2
    · exact m1RowMR_9_3
    · exact m1RowMR_9_4
    · exact m1RowMR_9_5
    · exact m1RowMR_9_6
    · exact m1RowMR_9_7
    · exact m1RowMR_9_8
    · exact m1RowMR_9_9
  · interval_cases o
    · exact m1RowMR_10_1
    · exact m1RowMR_10_2
    · exact m1RowMR_10_3
    · exact m1RowMR_10_4
    · exact m1RowMR_10_5
    · exact m1RowMR_10_6
    · exact m1RowMR_10_7
    · exact m1RowMR_10_8
    · exact m1RowMR_10_9
    · exact m1RowMR_10_10
  · interval_cases o
    · exact m1RowMR_11_1
    · exact m1RowMR_11_2
    · exact m1RowMR_11_3
    · exact m1RowMR_11_4
    · exact m1RowMR_11_5
    · exact m1RowMR_11_6
    · exact m1RowMR_11_7
    · exact m1RowMR_11_8
    · exact m1RowMR_11_9
    · exact m1RowMR_11_10
    · exact m1RowMR_11_11
  · interval_cases o
    · exact m1RowMR_12_1
    · exact m1RowMR_12_2
    · exact m1RowMR_12_3
    · exact m1RowMR_12_4
    · exact m1RowMR_12_5
    · exact m1RowMR_12_6
    · exact m1RowMR_12_7
    · exact m1RowMR_12_8
    · exact m1RowMR_12_9
    · exact m1RowMR_12_10
    · exact m1RowMR_12_11
    · exact m1RowMR_12_12
  · interval_cases o
    · exact m1RowMR_13_1
    · exact m1RowMR_13_2
    · exact m1RowMR_13_3
    · exact m1RowMR_13_4
    · exact m1RowMR_13_5
    · exact m1RowMR_13_6
    · exact m1RowMR_13_7
    · exact m1RowMR_13_8
    · exact m1RowMR_13_9
    · exact m1RowMR_13_10
    · exact m1RowMR_13_11
    · exact m1RowMR_13_12
    · exact m1RowMR_13_13
  · interval_cases o
    · exact m1RowMR_14_1
    · exact m1RowMR_14_2
    · exact m1RowMR_14_3
    · exact m1RowMR_14_4
    · exact m1RowMR_14_5
    · exact m1RowMR_14_6
    · exact m1RowMR_14_7
    · exact m1RowMR_14_8
    · exact m1RowMR_14_9
    · exact m1RowMR_14_10
    · exact m1RowMR_14_11
    · exact m1RowMR_14_12
    · exact m1RowMR_14_13
    · exact m1RowMR_14_14
  · interval_cases o
    · exact m1RowMR_15_1
    · exact m1RowMR_15_2
    · exact m1RowMR_15_3
    · exact m1RowMR_15_4
    · exact m1RowMR_15_5
    · exact m1RowMR_15_6
    · exact m1RowMR_15_7
    · exact m1RowMR_15_8
    · exact m1RowMR_15_9
    · exact m1RowMR_15_10
    · exact m1RowMR_15_11
    · exact m1RowMR_15_12
    · exact m1RowMR_15_13
    · exact m1RowMR_15_14
    · exact m1RowMR_15_15
  · interval_cases o
    · exact m1RowMR_16_1
    · exact m1RowMR_16_2
    · exact m1RowMR_16_3
    · exact m1RowMR_16_4
    · exact m1RowMR_16_5
    · exact m1RowMR_16_6
    · exact m1RowMR_16_7
    · exact m1RowMR_16_8
    · exact m1RowMR_16_9
    · exact m1RowMR_16_10
    · exact m1RowMR_16_11
    · exact m1RowMR_16_12
    · exact m1RowMR_16_13
    · exact m1RowMR_16_14
    · exact m1RowMR_16_15
    · exact m1RowMR_16_16

theorem c3M1S_eq_sum {s : ℤ} (hs : s ∈ ({1, 3, 5, 7} : Finset ℤ)) :
    c3M1S s = ∑ c ∈ Icc (2 : ℤ) 16, ((c : ℚ) - 1) * (2 : ℚ) ^ (-c) *
      ∑ o ∈ Icc (1 : ℤ) c, (1 - m1MeanVal s c o) := by
  unfold c3M1S
  refine sum_congr rfl fun c hc => congrArg _ (sum_congr rfl fun o ho => ?_)
  rw [mem_Icc] at hc ho
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, c = n := ⟨c.toNat, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, o = m := ⟨o.toNat, by omega⟩
  rw [(m1RowMR_all (by omega) (by omega) (by omega) (by omega) s hs).1]

theorem c3M1Delta_eq_sum {s : ℤ} (hs : s ∈ ({1, 3, 5, 7} : Finset ℤ)) :
    c3M1Delta s = ∑ c ∈ Icc (2 : ℤ) 16, ((c : ℚ) - 1) * (2 : ℚ) ^ (-c) *
      ∑ o ∈ Icc (1 : ℤ) c, m1RangeVal s c o := by
  unfold c3M1Delta
  refine sum_congr rfl fun c hc => congrArg _ (sum_congr rfl fun o ho => ?_)
  rw [mem_Icc] at hc ho
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, c = n := ⟨c.toNat, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, o = m := ⟨o.toNat, by omega⟩
  rw [(m1RowMR_all (by omega) (by omega) (by omega) (by omega) s hs).2]

theorem m1RowEntry_eq_or_mem (c o : ℕ) : m1RowEntry c o = (1, 0, 0, 0, 0, 0, 0) ∨
    ∃ e ∈ m1RowTab, e.1 = c ∧ e.2.2 = m1RowEntry c o := by
  unfold m1RowEntry
  cases h : m1RowTab.find? (fun e => e.1 == c && e.2.1 == o) with
  | none => exact Or.inl rfl
  | some e =>
    have := List.find?_some h
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact Or.inr ⟨e, List.mem_of_find?_eq_some h, this.1, rfl⟩

def m1RowDen (c o : ℤ) : ℕ := 2 ^ 14 * (10 ^ 8 * (m1RowEntry c.toNat o.toNat).1)

theorem m1RowDen_dvd : ∀ c ∈ Icc (2 : ℤ) 16, ∀ o ∈ Icc (1 : ℤ) c,
    2 ^ c.toNat * m1RowDen c o ∣ 2476375063658496000000000000000 := by
  have htab : ∀ e ∈ m1RowTab,
      2 ^ e.1 * (2 ^ 14 * (10 ^ 8 * e.2.2.1)) ∣ 2476375063658496000000000000000 := by
    decide +kernel
  intro c hc o _
  rw [m1RowDen]
  rcases m1RowEntry_eq_or_mem c.toNat o.toNat with h | ⟨e, he, hce, h⟩
  · rw [h]
    exact (Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 2 (by rw [mem_Icc] at hc; omega)) _).trans
      (by norm_num : 2 ^ 16 * (2 ^ 14 * (10 ^ 8 * 1)) ∣ 2476375063658496000000000000000)
  · rw [← h, ← hce]
    exact htab e he

def m1RowWt (c o : ℤ) : ℕ := 2476375063658496000000000000000 / (2 ^ c.toNat * m1RowDen c o)

theorem m1RowSums :
    (∑ c ∈ Icc (2 : ℤ) 16, ∑ o ∈ Icc (1 : ℤ) c,
      (c - 1) * ((m1RowDen c o : ℤ) - (m1RowEntry c.toNat o.toNat).2.1) * m1RowWt c o =
        8401782539415236950218240000000) ∧
    (∑ c ∈ Icc (2 : ℤ) 16, ∑ o ∈ Icc (1 : ℤ) c,
      (c - 1) * ((m1RowDen c o : ℤ) - (m1RowEntry c.toNat o.toNat).2.2.2.2.1) * m1RowWt c o =
        8743524770677315996016640000000) ∧
    (∑ c ∈ Icc (2 : ℤ) 16, ∑ o ∈ Icc (1 : ℤ) c,
      (c - 1) * (((m1RowEntry c.toNat o.toNat).2.2.1 : ℤ) -
        (m1RowEntry c.toNat o.toNat).2.2.2.1) * m1RowWt c o =
          20920558577276919792591360000000) ∧
    (∑ c ∈ Icc (2 : ℤ) 16, ∑ o ∈ Icc (1 : ℤ) c,
      (c - 1) * (((m1RowEntry c.toNat o.toNat).2.2.2.2.2.1 : ℤ) -
        (m1RowEntry c.toNat o.toNat).2.2.2.2.2.2) * m1RowWt c o =
          25786214524090065511065600000000) := by
  decide +kernel

theorem m1_sum_rows_eq_div (f : ℤ → ℤ → ℚ) (a : ℤ → ℤ → ℤ) (b : ℤ → ℤ → ℕ) (D : ℕ) (hD : D ≠ 0)
    (hdiv : ∀ c ∈ Icc (2 : ℤ) 16, ∀ o ∈ Icc (1 : ℤ) c, 2 ^ c.toNat * b c o ∣ D)
    (hf : ∀ c o, b c o ≠ 0 → f c o = a c o / (b c o : ℚ)) (N : ℤ)
    (hN : ∑ c ∈ Icc (2 : ℤ) 16, ∑ o ∈ Icc (1 : ℤ) c,
      (c - 1) * a c o * ((D / (2 ^ c.toNat * b c o) : ℕ) : ℤ) = N) :
    ∑ c ∈ Icc (2 : ℤ) 16, ((c : ℚ) - 1) * (2 : ℚ) ^ (-c) * ∑ o ∈ Icc (1 : ℤ) c, f c o =
      (N : ℚ) / D := by
  rw [← hN, Int.cast_sum, Finset.sum_div]
  refine sum_congr rfl fun c hc => ?_
  rw [Int.cast_sum, Finset.sum_div, Finset.mul_sum]
  refine sum_congr rfl fun o ho => ?_
  obtain ⟨k, hk⟩ := hdiv c hc o ho
  have hc0 : 0 ≤ c := by rw [mem_Icc] at hc; omega
  have hb : b c o ≠ 0 := by rintro h; rw [h, mul_zero, zero_mul] at hk; exact hD hk
  have hk0 : k ≠ 0 := by rintro rfl; rw [mul_zero] at hk; exact hD hk
  have h2 : 2 ^ c.toNat * b c o ≠ 0 := mul_ne_zero (pow_ne_zero _ two_ne_zero) hb
  rw [hf c o hb, hk, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero h2)]
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, c = n := ⟨c.toNat, by omega⟩
  rw [Int.toNat_natCast, zpow_neg, zpow_natCast]
  push_cast
  rw [mul_div_mul_right _ _ (Nat.cast_ne_zero.2 hk0)]
  ring

theorem sum_m1MeanVal_one : ∑ c ∈ Icc (2 : ℤ) 16, ((c : ℚ) - 1) * (2 : ℚ) ^ (-c) *
    ∑ o ∈ Icc (1 : ℤ) c, (1 - m1MeanVal 1 c o) = 364296404091361631 / 107374182400000000 := by
  refine (m1_sum_rows_eq_div (fun c o => 1 - m1MeanVal 1 c o)
    (fun c o => (m1RowDen c o : ℤ) - (m1RowEntry c.toNat o.toNat).2.1) m1RowDen _
    (by norm_num) m1RowDen_dvd ?_ _ m1RowSums.1).trans (by norm_num)
  intro c o hb
  rw [m1MeanVal, ite_eq_left (by decide), Int.cast_sub, Int.cast_natCast, Int.cast_natCast, sub_div,
    div_self (Nat.cast_ne_zero.2 hb), m1RowDen]
  push_cast; rfl

theorem sum_m1MeanVal_three : ∑ c ∈ Icc (2 : ℤ) 16, ((c : ℚ) - 1) * (2 : ℚ) ^ (-c) *
    ∑ o ∈ Icc (1 : ℤ) c, (1 - m1MeanVal 3 c o) = 23694634279233451 / 6710886400000000 := by
  refine (m1_sum_rows_eq_div (fun c o => 1 - m1MeanVal 3 c o)
    (fun c o => (m1RowDen c o : ℤ) - (m1RowEntry c.toNat o.toNat).2.2.2.2.1) m1RowDen _
    (by norm_num) m1RowDen_dvd ?_ _ m1RowSums.2.1).trans (by norm_num)
  intro c o hb
  rw [m1MeanVal, ite_eq_right (by decide), Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
    sub_div, div_self (Nat.cast_ne_zero.2 hb), m1RowDen]
  push_cast; rfl

theorem sum_m1RangeVal_one : ∑ c ∈ Icc (2 : ℤ) 16, ((c : ℚ) - 1) * (2 : ℚ) ^ (-c) *
    ∑ o ∈ Icc (1 : ℤ) c, m1RangeVal 1 c o = 907103251664868109 / 107374182400000000 := by
  refine (m1_sum_rows_eq_div (fun c o => m1RangeVal 1 c o)
    (fun c o => ((m1RowEntry c.toNat o.toNat).2.2.1 : ℤ) -
      (m1RowEntry c.toNat o.toNat).2.2.2.1) m1RowDen _
    (by norm_num) m1RowDen_dvd ?_ _ m1RowSums.2.2.1).trans (by norm_num)
  intro c o hb
  rw [m1RangeVal, ite_eq_left (by decide), ite_eq_left (by decide), Int.cast_sub, Int.cast_natCast,
    Int.cast_natCast, m1RowDen]
  push_cast; rfl

theorem sum_m1RangeVal_three : ∑ c ∈ Icc (2 : ℤ) 16, ((c : ℚ) - 1) * (2 : ℚ) ^ (-c) *
    ∑ o ∈ Icc (1 : ℤ) c, m1RangeVal 3 c o = 55903763172786557 / 5368709120000000 := by
  refine (m1_sum_rows_eq_div (fun c o => m1RangeVal 3 c o)
    (fun c o => ((m1RowEntry c.toNat o.toNat).2.2.2.2.2.1 : ℤ) -
      (m1RowEntry c.toNat o.toNat).2.2.2.2.2.2) m1RowDen _
    (by norm_num) m1RowDen_dvd ?_ _ m1RowSums.2.2.2).trans (by norm_num)
  intro c o hb
  rw [m1RangeVal, ite_eq_right (by decide), ite_eq_right (by decide), Int.cast_sub,
    Int.cast_natCast, Int.cast_natCast, m1RowDen]
  push_cast; rfl

end C3M1Values

open C3M1Values in
theorem c3M1S_c3M1Delta_eq {s : ℤ} (hs : s ∈ ({1, 3, 5, 7} : Finset ℤ)) :
    (c3M1S s, c3M1Delta s) =
      if s ∈ ({1, 7} : Finset ℤ) then
        (364296404091361631 / 107374182400000000, 907103251664868109 / 107374182400000000)
      else (23694634279233451 / 6710886400000000, 55903763172786557 / 5368709120000000) := by
  rw [c3M1S_eq_sum hs, c3M1Delta_eq_sum hs]
  simp only [mem_insert, mem_singleton] at hs ⊢
  rcases hs with rfl | rfl | rfl | rfl
  · rw [ite_eq_left (by norm_num), sum_m1MeanVal_one, sum_m1RangeVal_one]
  · rw [ite_eq_right (by norm_num), sum_m1MeanVal_three, sum_m1RangeVal_three]
  · rw [ite_eq_right (by norm_num)]
    simp only [m1MeanVal_five, m1RangeVal_five]
    rw [sum_m1MeanVal_three, sum_m1RangeVal_three]
  · rw [ite_eq_left (by norm_num)]
    simp only [m1MeanVal_seven, m1RangeVal_seven]
    rw [sum_m1MeanVal_one, sum_m1RangeVal_one]

end CollatzPosDens
