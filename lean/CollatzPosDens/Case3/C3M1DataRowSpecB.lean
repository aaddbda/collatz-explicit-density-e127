/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/
module

public import CollatzPosDens.Attr
public import CollatzPosDens.Case3.C3M1DataRowTab
public import CollatzPosDens.Case3.C3M1DataNodeSpec
public import CollatzPosDens.Case3.C3M1DataConst
public import CollatzPosDens.Case3.C3M1DataRowCheck12
public import CollatzPosDens.Case3.C3M1DataRowCheck13
public import CollatzPosDens.Case3.C3M1DataRowCheck14
public import CollatzPosDens.Case3.C3M1DataRowCheck15
public import CollatzPosDens.Case3.C3M1DataRowCheck16

/-!
# The orbit means and ranges of the M1 rows with 12 ≤ c ≤ 16
-/

@[expose] public section

namespace CollatzPosDens

namespace C3M1Values

theorem m1RowMR_12_1 : M1RowMR 12 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 12) (o := 1)
    (pn := 450001) (pd := 550000) (adir := 55800) (ajo := 58744)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_12_1
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_12_2 : M1RowMR 12 2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 12) (o := 2)
    (pn := 52589) (pd := 68750) (adir := 27900) (ajo := 29242)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_12_2
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_12_3 : M1RowMR 12 3 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 12) (o := 3)
    (pn := 52589) (pd := 68750) (adir := 13950) (ajo := 14556)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_12_3
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_12_4 : M1RowMR 12 4 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 12) (o := 4)
    (pn := 2093953) (pd := 2750000) (adir := 6975) (ajo := 7245)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_12_4
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_12_5 : M1RowMR 12 5 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 12) (o := 5)
    (pn := 8324957) (pd := 11000000) (adir := 3488) (ajo := 3607)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_12_5
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_12_6 : M1RowMR 12 6 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 12) (o := 6)
    (pn := 2069303) (pd := 2750000) (adir := 1744) (ajo := 1795)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_12_6
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_12_7 : M1RowMR 12 7 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 12) (o := 7)
    (pn := 4104211) (pd := 5500000) (adir := 872) (ajo := 894)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_12_7
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_12_8 : M1RowMR 12 8 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 12) (o := 8)
    (pn := 8120113) (pd := 11000000) (adir := 436) (ajo := 445)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_12_8
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_12_9 : M1RowMR 12 9 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 12) (o := 9)
    (pn := 8120113) (pd := 11000000) (adir := 218) (ajo := 222)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_12_9
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_12_10 : M1RowMR 12 10 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 12) (o := 10)
    (pn := 4157503241) (pd := 5632000000) (adir := 109) (ajo := 111)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_12_10
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_12_11 : M1RowMR 12 11 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 12) (o := 11)
    (pn := 2353953) (pd := 2750000) (adir := 55) (ajo := 55)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_12_11
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_12_12 : M1RowMR 12 12 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 12) (o := 12)
    (pn := 10120093) (pd := 11000000) (adir := 28) (ajo := 28)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_12_12
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_13_1 : M1RowMR 13 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 13) (o := 1)
    (pn := 166667) (pd := 200000) (adir := 103950) (ajo := 106894)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_13_1
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_13_2 : M1RowMR 13 2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 13) (o := 2)
    (pn := 19613) (pd := 25000) (adir := 51975) (ajo := 53317)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_13_2
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_13_3 : M1RowMR 13 3 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 13) (o := 3)
    (pn := 19613) (pd := 25000) (adir := 25988) (ajo := 26593)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_13_3
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_13_4 : M1RowMR 13 4 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 13) (o := 4)
    (pn := 2343953) (pd := 3000000) (adir := 12994) (ajo := 13264)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_13_4
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_13_5 : M1RowMR 13 5 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 13) (o := 5)
    (pn := 3108319) (pd := 4000000) (adir := 6497) (ajo := 6616)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_13_5
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_13_6 : M1RowMR 13 6 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 13) (o := 6)
    (pn := 773101) (pd := 1000000) (adir := 3249) (ajo := 3300)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_13_6
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_13_7 : M1RowMR 13 7 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 13) (o := 7)
    (pn := 1534737) (pd := 2000000) (adir := 1625) (ajo := 1646)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_13_7
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_13_8 : M1RowMR 13 8 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 13) (o := 8)
    (pn := 9120113) (pd := 12000000) (adir := 813) (ajo := 821)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_13_8
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_13_9 : M1RowMR 13 9 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 13) (o := 9)
    (pn := 9120113) (pd := 12000000) (adir := 407) (ajo := 410)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_13_9
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_13_10 : M1RowMR 13 10 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 13) (o := 10)
    (pn := 9120113) (pd := 12000000) (adir := 204) (ajo := 205)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_13_10
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_13_11 : M1RowMR 13 11 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 13) (o := 11)
    (pn := 4669503241) (pd := 6144000000) (adir := 102) (ajo := 102)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_13_11
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_13_12 : M1RowMR 13 12 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 13) (o := 12)
    (pn := 2603953) (pd := 3000000) (adir := 51) (ajo := 51)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_13_12
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_13_13 : M1RowMR 13 13 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 13) (o := 13)
    (pn := 11120093) (pd := 12000000) (adir := 26) (ajo := 26)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_13_13
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_14_1 : M1RowMR 14 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 14) (o := 1)
    (pn := 550001) (pd := 650000) (adir := 193431) (ajo := 196375)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_14_1
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_14_2 : M1RowMR 14 2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 14) (o := 2)
    (pn := 65089) (pd := 81250) (adir := 96716) (ajo := 98057)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_14_2
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_14_3 : M1RowMR 14 3 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 14) (o := 3)
    (pn := 65089) (pd := 81250) (adir := 48358) (ajo := 48963)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_14_3
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_14_4 : M1RowMR 14 4 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 14) (o := 4)
    (pn := 2593953) (pd := 3250000) (adir := 24179) (ajo := 24449)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_14_4
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_14_5 : M1RowMR 14 5 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 14) (o := 5)
    (pn := 10324957) (pd := 13000000) (adir := 12090) (ajo := 12208)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_14_5
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_14_6 : M1RowMR 14 6 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 14) (o := 6)
    (pn := 2569303) (pd := 3250000) (adir := 6045) (ajo := 6096)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_14_6
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_14_7 : M1RowMR 14 7 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 14) (o := 7)
    (pn := 5104211) (pd := 6500000) (adir := 3023) (ajo := 3044)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_14_7
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_14_8 : M1RowMR 14 8 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 14) (o := 8)
    (pn := 10120113) (pd := 13000000) (adir := 1512) (ajo := 1520)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_14_8
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_14_9 : M1RowMR 14 9 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 14) (o := 9)
    (pn := 10120113) (pd := 13000000) (adir := 756) (ajo := 759)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_14_9
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_14_10 : M1RowMR 14 10 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 14) (o := 10)
    (pn := 10120113) (pd := 13000000) (adir := 378) (ajo := 380)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_14_10
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_14_11 : M1RowMR 14 11 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 14) (o := 11)
    (pn := 10120113) (pd := 13000000) (adir := 189) (ajo := 190)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_14_11
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_14_12 : M1RowMR 14 12 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 14) (o := 12)
    (pn := 5181503241) (pd := 6656000000) (adir := 95) (ajo := 95)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_14_12
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_14_13 : M1RowMR 14 13 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 14) (o := 13)
    (pn := 2853953) (pd := 3250000) (adir := 48) (ajo := 48)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_14_13
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_14_14 : M1RowMR 14 14 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 14) (o := 14)
    (pn := 12120093) (pd := 13000000) (adir := 24) (ajo := 24)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_14_14
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_15_1 : M1RowMR 15 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 15) (o := 1)
    (pn := 600001) (pd := 700000) (adir := 362080) (ajo := 365023)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_15_1
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_15_2 : M1RowMR 15 2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 15) (o := 2)
    (pn := 71339) (pd := 87500) (adir := 181040) (ajo := 182381)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_15_2
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_15_3 : M1RowMR 15 3 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 15) (o := 3)
    (pn := 71339) (pd := 87500) (adir := 90520) (ajo := 91125)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_15_3
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_15_4 : M1RowMR 15 4 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 15) (o := 4)
    (pn := 406279) (pd := 500000) (adir := 45260) (ajo := 45530)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_15_4
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_15_5 : M1RowMR 15 5 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 15) (o := 5)
    (pn := 1617851) (pd := 2000000) (adir := 22630) (ajo := 22749)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_15_5
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_15_6 : M1RowMR 15 6 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 15) (o := 6)
    (pn := 2819303) (pd := 3500000) (adir := 11315) (ajo := 11367)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_15_6
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_15_7 : M1RowMR 15 7 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 15) (o := 7)
    (pn := 5604211) (pd := 7000000) (adir := 5658) (ajo := 5679)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_15_7
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_15_8 : M1RowMR 15 8 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 15) (o := 8)
    (pn := 11120113) (pd := 14000000) (adir := 2829) (ajo := 2838)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_15_8
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_15_9 : M1RowMR 15 9 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 15) (o := 9)
    (pn := 11120113) (pd := 14000000) (adir := 1415) (ajo := 1418)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_15_9
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_15_10 : M1RowMR 15 10 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 15) (o := 10)
    (pn := 11120113) (pd := 14000000) (adir := 708) (ajo := 709)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_15_10
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_15_11 : M1RowMR 15 11 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 15) (o := 11)
    (pn := 11120113) (pd := 14000000) (adir := 354) (ajo := 354)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_15_11
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_15_12 : M1RowMR 15 12 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 15) (o := 12)
    (pn := 11120113) (pd := 14000000) (adir := 177) (ajo := 177)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_15_12
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_15_13 : M1RowMR 15 13 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 15) (o := 13)
    (pn := 5693503241) (pd := 7168000000) (adir := 89) (ajo := 89)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_15_13
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_15_14 : M1RowMR 15 14 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 15) (o := 14)
    (pn := 3103953) (pd := 3500000) (adir := 45) (ajo := 45)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_15_14
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_15_15 : M1RowMR 15 15 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 15) (o := 15)
    (pn := 1874299) (pd := 2000000) (adir := 23) (ajo := 23)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun ho => absurd ho (by norm_num)) m1RowCheck_15_15
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_16_1 : M1RowMR 16 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 16) (o := 1)
    (pn := 216667) (pd := 250000) (adir := 678543) (ajo := 681487)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_16_1
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_16_2 : M1RowMR 16 2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 16) (o := 2)
    (pn := 25863) (pd := 31250) (adir := 339272) (ajo := 340613)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_16_2
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_16_3 : M1RowMR 16 3 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 16) (o := 3)
    (pn := 25863) (pd := 31250) (adir := 169636) (ajo := 170241)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_16_3
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_16_4 : M1RowMR 16 4 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 16) (o := 4)
    (pn := 3093953) (pd := 3750000) (adir := 84818) (ajo := 85088)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_16_4
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_16_5 : M1RowMR 16 5 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 16) (o := 5)
    (pn := 4108319) (pd := 5000000) (adir := 42409) (ajo := 42528)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_16_5
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_16_6 : M1RowMR 16 6 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 16) (o := 6)
    (pn := 1023101) (pd := 1250000) (adir := 21205) (ajo := 21256)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_16_6
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_16_7 : M1RowMR 16 7 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 16) (o := 7)
    (pn := 2034737) (pd := 2500000) (adir := 10603) (ajo := 10624)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_16_7
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_16_8 : M1RowMR 16 8 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 16) (o := 8)
    (pn := 12120113) (pd := 15000000) (adir := 5302) (ajo := 5310)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_16_8
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_16_9 : M1RowMR 16 9 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 16) (o := 9)
    (pn := 12120113) (pd := 15000000) (adir := 2651) (ajo := 2654)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_16_9
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_16_10 : M1RowMR 16 10 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 16) (o := 10)
    (pn := 12120113) (pd := 15000000) (adir := 1326) (ajo := 1327)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_16_10
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_16_11 : M1RowMR 16 11 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 16) (o := 11)
    (pn := 12120113) (pd := 15000000) (adir := 663) (ajo := 663)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_16_11
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_16_12 : M1RowMR 16 12 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 16) (o := 12)
    (pn := 12120113) (pd := 15000000) (adir := 332) (ajo := 332)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_16_12
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_16_13 : M1RowMR 16 13 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 16) (o := 13)
    (pn := 12120113) (pd := 15000000) (adir := 166) (ajo := 166)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_16_13
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_16_14 : M1RowMR 16 14 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 16) (o := 14)
    (pn := 6205503241) (pd := 7680000000) (adir := 83) (ajo := 83)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_16_14
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_16_15 : M1RowMR 16 15 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 16) (o := 15)
    (pn := 3353953) (pd := 3750000) (adir := 42) (ajo := 42)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun ho => absurd ho (by norm_num)) m1RowCheck_16_15
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_16_16 : M1RowMR 16 16 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 16) (o := 16)
    (pn := 14120093) (pd := 15000000) (adir := 21) (ajo := 21)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun ho => absurd ho (by norm_num)) m1RowCheck_16_16
  exact m1RowMR_of_rowEntry h (by decide +kernel)

end C3M1Values
end CollatzPosDens
