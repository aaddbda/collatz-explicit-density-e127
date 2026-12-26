/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/
module

public import CollatzPosDens.Attr
public import CollatzPosDens.Case3.C3M1Cost
public import CollatzPosDens.Case3.C3H17ValuesDataConst

/-!
# The M1 Lipschitz constants and row constants
-/

@[expose] public section

namespace CollatzPosDens

namespace C3M1Values

open C3H17Values (ellQ ellN ellQ_natCast trLipConst_eq_ellQ trLipConst_3 trLipConst_4
  trLipConst_5 trLipConst_6 trLipConst_7 trLipConst_8 trLipConst_9 trLipConst_10
  trLipConst_11 trLipConst_12 trLipConst_13 trLipConst_14 trLipConst_15 trLipConst_16
  ceil_natCast_div_eq)

def m1LipQ (h : ℤ) : ℚ :=
  ([(0 : ℚ),
    (768161659 / 234881024 : ℚ),
    (174996121 / 117440512 : ℚ),
    (78955579 / 117440512 : ℚ),
    (17613529 / 58720256 : ℚ),
    (1104845 / 8388608 : ℚ),
    (1670393 / 29360128 : ℚ),
    (698571 / 29360128 : ℚ),
    (143049 / 14680064 : ℚ),
    (53187 / 14680064 : ℚ),
    (10273 / 7340032 : ℚ),
    (1375 / 7340032 : ℚ),
    (253 / 3670016 : ℚ),
    (11 / 524288 : ℚ),
    (11 / 1835008 : ℚ),
    (0 : ℚ)] : List ℚ).getD h.toNat 0

def m1LipN (h : ℕ) : ℕ :=
  [0, 768161659, 349992242, 157911158, 70454116, 30935660, 13363144, 5588568,
    2288784, 850992, 328736, 44000, 16192, 4928, 1408, 0].getD h 0

theorem m1LipQ_natCast (h : ℕ) : m1LipQ h = (m1LipN h : ℚ) / 234881024 := by
  unfold m1LipQ m1LipN
  rw [Int.toNat_natCast]
  refine Eq.trans ?_ (List.getD_map _ 0 (n := h) (fun x : ℕ => (x : ℚ) / 234881024))
  norm_num

theorem c3M1Lip_14 : c3M1Lip 14 = (11 / 1835008 : ℚ) := by
  rw [c3M1Lip_of_lt (by norm_num),
    show Finset.Icc (3 : ℤ) (17 - 14) = {3} by decide,
    show Finset.Icc (4 : ℤ) (min 5 (14 - 14)) = ∅ by decide,
    show Finset.Icc (2 : ℤ) (14 - 14) = ∅ by decide]
  norm_num [c3RampDelta, trLipConst_3]

theorem c3M1Lip_13 : c3M1Lip 13 = (11 / 524288 : ℚ) := by
  rw [c3M1Lip_of_lt (by norm_num),
    show Finset.Icc (3 : ℤ) (17 - 13) = {3, 4} by decide,
    show Finset.Icc (4 : ℤ) (min 5 (14 - 13)) = ∅ by decide,
    show Finset.Icc (2 : ℤ) (14 - 13) = ∅ by decide]
  norm_num [c3RampDelta, trLipConst_3, trLipConst_4]

theorem c3M1Lip_12 : c3M1Lip 12 = (253 / 3670016 : ℚ) := by
  rw [c3M1Lip_of_lt (by norm_num),
    show Finset.Icc (3 : ℤ) (17 - 12) = {3, 4, 5} by decide,
    show Finset.Icc (4 : ℤ) (min 5 (14 - 12)) = ∅ by decide,
    show Finset.Icc (2 : ℤ) (14 - 12) = {2} by decide]
  norm_num [c3RampDelta, c3M1Lip_14, trLipConst_3, trLipConst_4, trLipConst_5]

theorem c3M1Lip_11 : c3M1Lip 11 = (1375 / 7340032 : ℚ) := by
  rw [c3M1Lip_of_lt (by norm_num),
    show Finset.Icc (3 : ℤ) (17 - 11) = {3, 4, 5, 6} by decide,
    show Finset.Icc (4 : ℤ) (min 5 (14 - 11)) = ∅ by decide,
    show Finset.Icc (2 : ℤ) (14 - 11) = {2, 3} by decide]
  norm_num [c3RampDelta, c3M1Lip_13, c3M1Lip_14, trLipConst_3, trLipConst_4, trLipConst_5,
    trLipConst_6]

theorem c3M1Lip_10 : c3M1Lip 10 = (10273 / 7340032 : ℚ) := by
  rw [c3M1Lip_of_lt (by norm_num),
    show Finset.Icc (3 : ℤ) (17 - 10) = {3, 4, 5, 6, 7} by decide,
    show Finset.Icc (4 : ℤ) (min 5 (14 - 10)) = {4} by decide,
    show Finset.Icc (2 : ℤ) (14 - 10) = {2, 3, 4} by decide]
  norm_num [c3RampDelta, c3M1Lip_12, c3M1Lip_13, c3M1Lip_14, trLipConst_3, trLipConst_4,
    trLipConst_5, trLipConst_6, trLipConst_7]

theorem c3M1Lip_9 : c3M1Lip 9 = (53187 / 14680064 : ℚ) := by
  rw [c3M1Lip_of_lt (by norm_num),
    show Finset.Icc (3 : ℤ) (17 - 9) = {3, 4, 5, 6, 7, 8} by decide,
    show Finset.Icc (4 : ℤ) (min 5 (14 - 9)) = {4, 5} by decide,
    show Finset.Icc (2 : ℤ) (14 - 9) = {2, 3, 4, 5} by decide]
  norm_num [c3RampDelta, c3M1Lip_11, c3M1Lip_12, c3M1Lip_13, c3M1Lip_14, trLipConst_3,
    trLipConst_4, trLipConst_5, trLipConst_6, trLipConst_7, trLipConst_8]

theorem c3M1Lip_8 : c3M1Lip 8 = (143049 / 14680064 : ℚ) := by
  rw [c3M1Lip_of_lt (by norm_num),
    show Finset.Icc (3 : ℤ) (17 - 8) = {3, 4, 5, 6, 7, 8, 9} by decide,
    show Finset.Icc (4 : ℤ) (min 5 (14 - 8)) = {4, 5} by decide,
    show Finset.Icc (2 : ℤ) (14 - 8) = {2, 3, 4, 5, 6} by decide]
  norm_num [c3RampDelta, c3M1Lip_10, c3M1Lip_11, c3M1Lip_12, c3M1Lip_13, c3M1Lip_14,
    trLipConst_3, trLipConst_4, trLipConst_5, trLipConst_6, trLipConst_7, trLipConst_8,
    trLipConst_9]

theorem c3M1Lip_7 : c3M1Lip 7 = (698571 / 29360128 : ℚ) := by
  rw [c3M1Lip_of_lt (by norm_num),
    show Finset.Icc (3 : ℤ) (17 - 7) = {3, 4, 5, 6, 7, 8, 9, 10} by decide,
    show Finset.Icc (4 : ℤ) (min 5 (14 - 7)) = {4, 5} by decide,
    show Finset.Icc (2 : ℤ) (14 - 7) = {2, 3, 4, 5, 6, 7} by decide]
  norm_num [c3RampDelta, c3M1Lip_9, c3M1Lip_10, c3M1Lip_11, c3M1Lip_12, c3M1Lip_13, c3M1Lip_14,
    trLipConst_3, trLipConst_4, trLipConst_5, trLipConst_6, trLipConst_7, trLipConst_8,
    trLipConst_9, trLipConst_10]

theorem c3M1Lip_6 : c3M1Lip 6 = (1670393 / 29360128 : ℚ) := by
  rw [c3M1Lip_of_lt (by norm_num),
    show Finset.Icc (3 : ℤ) (17 - 6) = {3, 4, 5, 6, 7, 8, 9, 10, 11} by decide,
    show Finset.Icc (4 : ℤ) (min 5 (14 - 6)) = {4, 5} by decide,
    show Finset.Icc (2 : ℤ) (14 - 6) = {2, 3, 4, 5, 6, 7, 8} by decide]
  norm_num [c3RampDelta, c3M1Lip_8, c3M1Lip_9, c3M1Lip_10, c3M1Lip_11, c3M1Lip_12, c3M1Lip_13,
    c3M1Lip_14, trLipConst_3, trLipConst_4, trLipConst_5, trLipConst_6, trLipConst_7,
    trLipConst_8, trLipConst_9, trLipConst_10, trLipConst_11]

theorem c3M1Lip_5 : c3M1Lip 5 = (1104845 / 8388608 : ℚ) := by
  rw [c3M1Lip_of_lt (by norm_num),
    show Finset.Icc (3 : ℤ) (17 - 5) = {3, 4, 5, 6, 7, 8, 9, 10, 11, 12} by decide,
    show Finset.Icc (4 : ℤ) (min 5 (14 - 5)) = {4, 5} by decide,
    show Finset.Icc (2 : ℤ) (14 - 5) = {2, 3, 4, 5, 6, 7, 8, 9} by decide]
  norm_num [c3RampDelta, c3M1Lip_7, c3M1Lip_8, c3M1Lip_9, c3M1Lip_10, c3M1Lip_11, c3M1Lip_12,
    c3M1Lip_13, c3M1Lip_14, trLipConst_3, trLipConst_4, trLipConst_5, trLipConst_6,
    trLipConst_7, trLipConst_8, trLipConst_9, trLipConst_10, trLipConst_11, trLipConst_12]

theorem c3M1Lip_4 : c3M1Lip 4 = (17613529 / 58720256 : ℚ) := by
  rw [c3M1Lip_of_lt (by norm_num),
    show Finset.Icc (3 : ℤ) (17 - 4) = {3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13} by decide,
    show Finset.Icc (4 : ℤ) (min 5 (14 - 4)) = {4, 5} by decide,
    show Finset.Icc (2 : ℤ) (14 - 4) = {2, 3, 4, 5, 6, 7, 8, 9, 10} by decide]
  norm_num [c3RampDelta, c3M1Lip_6, c3M1Lip_7, c3M1Lip_8, c3M1Lip_9, c3M1Lip_10, c3M1Lip_11,
    c3M1Lip_12, c3M1Lip_13, c3M1Lip_14, trLipConst_3, trLipConst_4, trLipConst_5, trLipConst_6,
    trLipConst_7, trLipConst_8, trLipConst_9, trLipConst_10, trLipConst_11, trLipConst_12,
    trLipConst_13]

theorem c3M1Lip_3 : c3M1Lip 3 = (78955579 / 117440512 : ℚ) := by
  rw [c3M1Lip_of_lt (by norm_num),
    show Finset.Icc (3 : ℤ) (17 - 3) = {3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14} by decide,
    show Finset.Icc (4 : ℤ) (min 5 (14 - 3)) = {4, 5} by decide,
    show Finset.Icc (2 : ℤ) (14 - 3) = {2, 3, 4, 5, 6, 7, 8, 9, 10, 11} by decide]
  norm_num [c3RampDelta, c3M1Lip_5, c3M1Lip_6, c3M1Lip_7, c3M1Lip_8, c3M1Lip_9, c3M1Lip_10,
    c3M1Lip_11, c3M1Lip_12, c3M1Lip_13, c3M1Lip_14, trLipConst_3, trLipConst_4, trLipConst_5,
    trLipConst_6, trLipConst_7, trLipConst_8, trLipConst_9, trLipConst_10, trLipConst_11,
    trLipConst_12, trLipConst_13, trLipConst_14]

theorem c3M1Lip_2 : c3M1Lip 2 = (174996121 / 117440512 : ℚ) := by
  rw [c3M1Lip_of_lt (by norm_num),
    show Finset.Icc (3 : ℤ) (17 - 2) = {3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15} by decide,
    show Finset.Icc (4 : ℤ) (min 5 (14 - 2)) = {4, 5} by decide,
    show Finset.Icc (2 : ℤ) (14 - 2) = {2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12} by decide]
  norm_num [c3RampDelta, c3M1Lip_4, c3M1Lip_5, c3M1Lip_6, c3M1Lip_7, c3M1Lip_8, c3M1Lip_9,
    c3M1Lip_10, c3M1Lip_11, c3M1Lip_12, c3M1Lip_13, c3M1Lip_14, trLipConst_3, trLipConst_4,
    trLipConst_5, trLipConst_6, trLipConst_7, trLipConst_8, trLipConst_9, trLipConst_10,
    trLipConst_11, trLipConst_12, trLipConst_13, trLipConst_14, trLipConst_15]

theorem c3M1Lip_1 : c3M1Lip 1 = (768161659 / 234881024 : ℚ) := by
  rw [c3M1Lip_of_lt (by norm_num),
    show Finset.Icc (3 : ℤ) (17 - 1) = {3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16} by decide,
    show Finset.Icc (4 : ℤ) (min 5 (14 - 1)) = {4, 5} by decide,
    show Finset.Icc (2 : ℤ) (14 - 1) = {2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13} by decide]
  norm_num [c3RampDelta, c3M1Lip_3, c3M1Lip_4, c3M1Lip_5, c3M1Lip_6, c3M1Lip_7, c3M1Lip_8,
    c3M1Lip_9, c3M1Lip_10, c3M1Lip_11, c3M1Lip_12, c3M1Lip_13, c3M1Lip_14, trLipConst_3,
    trLipConst_4, trLipConst_5, trLipConst_6, trLipConst_7, trLipConst_8, trLipConst_9,
    trLipConst_10, trLipConst_11, trLipConst_12, trLipConst_13, trLipConst_14, trLipConst_15,
    trLipConst_16]

theorem c3M1Lip_eq_m1LipQ {h : ℤ} (h1 : 1 ≤ h) (h15 : h ≤ 15) : c3M1Lip h = m1LipQ h := by
  interval_cases h
  · rw [c3M1Lip_1]; norm_num [m1LipQ]
  · rw [c3M1Lip_2]; norm_num [m1LipQ]
  · rw [c3M1Lip_3]; norm_num [m1LipQ]
  · rw [c3M1Lip_4]; norm_num [m1LipQ]
  · rw [c3M1Lip_5]; norm_num [m1LipQ]
  · rw [c3M1Lip_6]; norm_num [m1LipQ]
  · rw [c3M1Lip_7]; norm_num [m1LipQ]
  · rw [c3M1Lip_8]; norm_num [m1LipQ]
  · rw [c3M1Lip_9]; norm_num [m1LipQ]
  · rw [c3M1Lip_10]; norm_num [m1LipQ]
  · rw [c3M1Lip_11]; norm_num [m1LipQ]
  · rw [c3M1Lip_12]; norm_num [m1LipQ]
  · rw [c3M1Lip_13]; norm_num [m1LipQ]
  · rw [c3M1Lip_14]; norm_num [m1LipQ]
  · rw [c3M1Lip_of_le le_rfl]; norm_num [m1LipQ]

def m1ConstTabA : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (2, 1, 1, 1, 0, 2944),
  (2, 2, 1, 1, 0, 1342),
  (3, 1, 1, 65536, 158, 3101),
  (3, 2, 176777, 250000, 79, 1420),
  (3, 3, 23097, 25000, 40, 645),
  (4, 1, 16667, 50000, 315, 3258),
  (4, 2, 333337, 1000000, 158, 1499),
  (4, 3, 72169, 125000, 79, 684),
  (4, 4, 441819, 500000, 40, 310),
  (5, 1, 100001, 200000, 708, 3651),
  (5, 2, 8839, 25000, 354, 1695),
  (5, 3, 461943, 1000000, 177, 782),
  (5, 4, 120911, 200000, 89, 359),
  (5, 5, 433771, 500000, 45, 163),
  (6, 1, 150001, 250000, 1320, 4264),
  (6, 2, 15089, 31250, 660, 2002),
  (6, 3, 15089, 31250, 330, 936),
  (6, 4, 1357283593, 2560000000, 165, 435),
  (6, 5, 170911, 250000, 83, 202),
  (6, 6, 864601, 1000000, 42, 93),
  (7, 1, 66667, 100000, 2567, 5511),
  (7, 2, 7113, 12500, 1284, 2625),
  (7, 3, 7113, 12500, 642, 1247),
  (7, 4, 843953, 1500000, 321, 591),
  (7, 5, 1776741641, 3072000000, 161, 279),
  (7, 6, 1103953, 1500000, 81, 132),
  (7, 7, 868067, 1000000, 41, 62),
  (8, 1, 250001, 350000, 4715, 7658),
  (8, 2, 27589, 43750, 2358, 3699),
  (8, 3, 27589, 43750, 1179, 1784),
  (8, 4, 156279, 250000, 590, 860),
  (8, 5, 617851, 1000000, 295, 414),
  (8, 6, 442678837, 716800000, 148, 199),
  (8, 7, 1353953, 1750000, 74, 96),
  (8, 8, 874299, 1000000, 37, 46),
  (9, 1, 300001, 400000, 8840, 11783),
  (9, 2, 33839, 50000, 4420, 5761),
  (9, 3, 33839, 50000, 2210, 2815),
  (9, 4, 1343953, 2000000, 1105, 1375),
  (9, 5, 5324957, 8000000, 553, 671),
  (9, 6, 1319303, 2000000, 277, 328),
  (9, 7, 2666717449, 4096000000, 139, 160),
  (9, 8, 1603953, 2000000, 70, 78),
  (9, 9, 7120093, 8000000, 35, 38),
  (10, 1, 38889, 50000, 16239, 19182),
  (10, 2, 13363, 18750, 8120, 9461),
  (10, 3, 13363, 18750, 4060, 4665),
  (10, 4, 1593953, 2250000, 2030, 2300),
  (10, 5, 702773, 1000000, 1015, 1134),
  (10, 6, 174367, 250000, 508, 559),
  (10, 7, 1034737, 1500000, 254, 276),
  (10, 8, 3133503241, 4608000000, 127, 136),
  (10, 9, 1853953, 2250000, 64, 67),
  (10, 10, 8120093, 9000000, 32, 33)]

def m1ConstTabB : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (11, 1, 400001, 500000, 30203, 33147),
  (11, 2, 46339, 62500, 15102, 16443),
  (11, 3, 46339, 62500, 7551, 8156),
  (11, 4, 1843953, 2500000, 3776, 4046),
  (11, 5, 7324957, 10000000, 1888, 2007),
  (11, 6, 1819303, 2500000, 944, 996),
  (11, 7, 3604211, 5000000, 472, 494),
  (11, 8, 7120113, 10000000, 236, 245),
  (11, 9, 3645503241, 5120000000, 118, 122),
  (11, 10, 2103953, 2500000, 59, 61),
  (11, 11, 9120093, 10000000, 30, 30),
  (12, 1, 450001, 550000, 55800, 58744),
  (12, 2, 52589, 68750, 27900, 29242),
  (12, 3, 52589, 68750, 13950, 14556),
  (12, 4, 2093953, 2750000, 6975, 7245),
  (12, 5, 8324957, 11000000, 3488, 3607),
  (12, 6, 2069303, 2750000, 1744, 1795),
  (12, 7, 4104211, 5500000, 872, 894),
  (12, 8, 8120113, 11000000, 436, 445),
  (12, 9, 8120113, 11000000, 218, 222),
  (12, 10, 4157503241, 5632000000, 109, 111),
  (12, 11, 2353953, 2750000, 55, 55),
  (12, 12, 10120093, 11000000, 28, 28),
  (13, 1, 166667, 200000, 103950, 106894),
  (13, 2, 19613, 25000, 51975, 53317),
  (13, 3, 19613, 25000, 25988, 26593),
  (13, 4, 2343953, 3000000, 12994, 13264),
  (13, 5, 3108319, 4000000, 6497, 6616),
  (13, 6, 773101, 1000000, 3249, 3300),
  (13, 7, 1534737, 2000000, 1625, 1646),
  (13, 8, 9120113, 12000000, 813, 821),
  (13, 9, 9120113, 12000000, 407, 410),
  (13, 10, 9120113, 12000000, 204, 205),
  (13, 11, 4669503241, 6144000000, 102, 102),
  (13, 12, 2603953, 3000000, 51, 51),
  (13, 13, 11120093, 12000000, 26, 26)]

def m1ConstTabC : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (14, 1, 550001, 650000, 193431, 196375),
  (14, 2, 65089, 81250, 96716, 98057),
  (14, 3, 65089, 81250, 48358, 48963),
  (14, 4, 2593953, 3250000, 24179, 24449),
  (14, 5, 10324957, 13000000, 12090, 12208),
  (14, 6, 2569303, 3250000, 6045, 6096),
  (14, 7, 5104211, 6500000, 3023, 3044),
  (14, 8, 10120113, 13000000, 1512, 1520),
  (14, 9, 10120113, 13000000, 756, 759),
  (14, 10, 10120113, 13000000, 378, 380),
  (14, 11, 10120113, 13000000, 189, 190),
  (14, 12, 5181503241, 6656000000, 95, 95),
  (14, 13, 2853953, 3250000, 48, 48),
  (14, 14, 12120093, 13000000, 24, 24),
  (15, 1, 600001, 700000, 362080, 365023),
  (15, 2, 71339, 87500, 181040, 182381),
  (15, 3, 71339, 87500, 90520, 91125),
  (15, 4, 406279, 500000, 45260, 45530),
  (15, 5, 1617851, 2000000, 22630, 22749),
  (15, 6, 2819303, 3500000, 11315, 11367),
  (15, 7, 5604211, 7000000, 5658, 5679),
  (15, 8, 11120113, 14000000, 2829, 2838),
  (15, 9, 11120113, 14000000, 1415, 1418),
  (15, 10, 11120113, 14000000, 708, 709),
  (15, 11, 11120113, 14000000, 354, 354),
  (15, 12, 11120113, 14000000, 177, 177),
  (15, 13, 5693503241, 7168000000, 89, 89),
  (15, 14, 3103953, 3500000, 45, 45),
  (15, 15, 1874299, 2000000, 23, 23),
  (16, 1, 216667, 250000, 678543, 681487),
  (16, 2, 25863, 31250, 339272, 340613),
  (16, 3, 25863, 31250, 169636, 170241),
  (16, 4, 3093953, 3750000, 84818, 85088),
  (16, 5, 4108319, 5000000, 42409, 42528),
  (16, 6, 1023101, 1250000, 21205, 21256),
  (16, 7, 2034737, 2500000, 10603, 10624),
  (16, 8, 12120113, 15000000, 5302, 5310),
  (16, 9, 12120113, 15000000, 2651, 2654),
  (16, 10, 12120113, 15000000, 1326, 1327),
  (16, 11, 12120113, 15000000, 663, 663),
  (16, 12, 12120113, 15000000, 332, 332),
  (16, 13, 12120113, 15000000, 166, 166),
  (16, 14, 6205503241, 7680000000, 83, 83),
  (16, 15, 3353953, 3750000, 42, 42),
  (16, 16, 14120093, 15000000, 21, 21)]

def m1ConstTab : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := m1ConstTabA ++ m1ConstTabB ++ m1ConstTabC

def M1RowConstOK (e : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Prop :=
  let c := e.1; let o := e.2.1; let pn := e.2.2.1; let pd := e.2.2.2.1
  let adir := e.2.2.2.2.1; let ajo := e.2.2.2.2.2
  0 < pd ∧ (3 ≤ c → (pn : ℚ) / pd =
      1 - min (c3PacketPotential c o 0 / ((c : ℤ) - 1)) (1 - (2 ^ 16 : ℚ)⁻¹)) ∧
    (c < 3 → pn = pd) ∧
    ⌈(10 ^ 8 : ℚ) * ((10 ^ 6 : ℚ)⁻¹ * (ellQ c * 2 ^ (-(o : ℤ))))⌉ = adir ∧
    ⌈(10 ^ 8 : ℚ) * ((10 ^ 6 : ℚ)⁻¹ * (ellQ c * 2 ^ (-(o : ℤ)) + 9 * m1LipQ o))⌉ = ajo ∧
    adir ≤ ajo

def M1RowConstOKN (e : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Prop :=
  let c := e.1; let o := e.2.1; let pn := e.2.2.1; let pd := e.2.2.2.1
  let adir := e.2.2.2.2.1; let ajo := e.2.2.2.2.2
  0 < pd ∧ (3 ≤ c → pn * (1024000000 * 65536 * (c - 1)) =
      (1024000000 * 65536 * (c - 1) -
        min (65536 * c3PotN c o 0) (65535 * 1024000000 * (c - 1))) * pd) ∧
    (c < 3 → pn = pd) ∧
    100 * ellN c ≤ adir * (19110 * 2 ^ o) ∧
      adir * (19110 * 2 ^ o) < 100 * ellN c + 19110 * 2 ^ o ∧
    100 * (ellN c * 234881024 + 9 * m1LipN o * (19110 * 2 ^ o)) ≤
        ajo * (19110 * 234881024 * 2 ^ o) ∧
      ajo * (19110 * 234881024 * 2 ^ o) <
        100 * (ellN c * 234881024 + 9 * m1LipN o * (19110 * 2 ^ o)) + 19110 * 234881024 * 2 ^ o ∧
    adir ≤ ajo

instance (e : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Decidable (M1RowConstOKN e) := by
  unfold M1RowConstOKN; infer_instance

private theorem m1_packet_value_eq {c P pn pd : ℕ} (hc : 3 ≤ c) (hpd : 0 < pd)
    (h : pn * (1024000000 * 65536 * (c - 1)) =
      (1024000000 * 65536 * (c - 1) - min (65536 * P) (65535 * 1024000000 * (c - 1))) * pd) :
    (pn : ℚ) / pd =
      1 - min ((P : ℚ) / 1024000000 / (((c : ℤ) : ℚ) - 1)) (1 - (2 ^ 16 : ℚ)⁻¹) := by
  set Q := 1024000000 * 65536 * (c - 1) with hQ
  set m := min (65536 * P) (65535 * 1024000000 * (c - 1)) with hm
  have hmQ : m ≤ Q := (min_le_right _ _).trans (by rw [hQ]; omega)
  have hc1 : (((c : ℤ) : ℚ) - 1) = ((c - 1 : ℕ) : ℚ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ c), Int.cast_natCast, Nat.cast_one]
  have hpos : (0 : ℚ) < ((c - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < c - 1)
  have hQpos : (0 : ℚ) < Q := by rw [hQ]; push_cast; positivity
  have h1 : (pn : ℚ) / pd = ((Q - m : ℕ) : ℚ) / Q := by
    rw [div_eq_div_iff (by exact_mod_cast hpd.ne') hQpos.ne']
    exact_mod_cast h
  have h2 : (m : ℚ) / Q = min ((P : ℚ) / 1024000000 / ((c - 1 : ℕ) : ℚ)) (1 - (2 ^ 16 : ℚ)⁻¹) := by
    rw [hm, Nat.cast_min, ← min_div_div_right hQpos.le]
    congr 1
    · rw [hQ]; push_cast; field_simp; ring
    · rw [hQ]; push_cast; field_simp; norm_num
  rw [h1, Nat.cast_sub hmQ, sub_div, div_self hQpos.ne', h2, hc1]

theorem M1RowConstOKN.ok {e : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ} (h : M1RowConstOKN e) : M1RowConstOK e := by
  obtain ⟨c, o, pn, pd, adir, ajo⟩ := e
  dsimp only [M1RowConstOKN] at h
  dsimp only [M1RowConstOK]
  obtain ⟨h1, h2, h3, h4, h4', h5, h5', h6⟩ := h
  refine ⟨h1, fun hc => ?_, h3, ?_, ?_, h6⟩
  · rw [c3PacketPotential_eq_c3PotN]
    exact m1_packet_value_eq hc h1 (h2 hc)
  · rw [← ceil_natCast_div_eq (by positivity) h4 h4', ellQ_natCast, zpow_neg, zpow_natCast]
    push_cast; congr 1; field_simp; ring
  · rw [← ceil_natCast_div_eq (by positivity) h5 h5', ellQ_natCast, m1LipQ_natCast, zpow_neg,
      zpow_natCast]
    push_cast; congr 1; field_simp; ring

theorem m1ConstTabA_ok : ∀ e ∈ m1ConstTabA, M1RowConstOK e :=
  fun e he => M1RowConstOKN.ok ((by decide +kernel : ∀ e ∈ m1ConstTabA, M1RowConstOKN e) e he)

theorem m1ConstTabB_ok : ∀ e ∈ m1ConstTabB, M1RowConstOK e :=
  fun e he => M1RowConstOKN.ok ((by decide +kernel : ∀ e ∈ m1ConstTabB, M1RowConstOKN e) e he)

theorem m1ConstTabC_ok : ∀ e ∈ m1ConstTabC, M1RowConstOK e :=
  fun e he => M1RowConstOKN.ok ((by decide +kernel : ∀ e ∈ m1ConstTabC, M1RowConstOKN e) e he)

theorem m1ConstTab_ok : ∀ e ∈ m1ConstTab, M1RowConstOK e := by
  intro e he
  simp only [m1ConstTab, List.mem_append] at he
  rcases he with (he | he) | he
  · exact m1ConstTabA_ok e he
  · exact m1ConstTabB_ok e he
  · exact m1ConstTabC_ok e he

theorem m1RowConst_spec {c o pn pd adir ajo : ℕ} (he : (c, o, pn, pd, adir, ajo) ∈ m1ConstTab)
    (hc2 : 2 ≤ c) (hc : c ≤ 16) (ho1 : 1 ≤ o) (hoc : o ≤ c) :
    0 < pd ∧ (3 ≤ c → (pn : ℚ) / pd = 1 - c3NarrowDeficit c o) ∧ (c < 3 → pn = pd) ∧
      ⌈(10 ^ 8 : ℚ) * ((10 ^ 6 : ℚ)⁻¹ * (trLipConst c * 2 ^ (-(o : ℤ))))⌉ = adir ∧
      ⌈(10 ^ 8 : ℚ) * ((10 ^ 6 : ℚ)⁻¹ * (trLipConst c * 2 ^ (-(o : ℤ)) +
        9 * c3M1Lip o))⌉ = ajo ∧
      adir ≤ ajo := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1ConstTab_ok _ he
  have hlip : c3M1Lip o = m1LipQ o := by
    by_cases ho15 : o ≤ 15
    · exact c3M1Lip_eq_m1LipQ (by omega) (by omega)
    · have ho16 : o = 16 := by omega
      subst ho16
      rw [c3M1Lip_of_le (by norm_num)]; norm_num [m1LipQ]
  rw [trLipConst_eq_ellQ (by omega) (by omega), hlip]
  refine ⟨h1, fun h => ?_, h3, h4, h5, h6⟩
  rw [h2 h, c3NarrowDeficit, c3PacketDeficit_eq_c3PacketPotential
    (Finset.mem_Icc.2 ⟨by omega, by omega⟩) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)]

end C3M1Values
end CollatzPosDens
