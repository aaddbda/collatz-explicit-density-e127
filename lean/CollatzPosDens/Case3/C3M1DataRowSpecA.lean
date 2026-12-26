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
public import CollatzPosDens.Case3.C3M1DataRowCheck02
public import CollatzPosDens.Case3.C3M1DataRowCheck03
public import CollatzPosDens.Case3.C3M1DataRowCheck04
public import CollatzPosDens.Case3.C3M1DataRowCheck05
public import CollatzPosDens.Case3.C3M1DataRowCheck06
public import CollatzPosDens.Case3.C3M1DataRowCheck07
public import CollatzPosDens.Case3.C3M1DataRowCheck08
public import CollatzPosDens.Case3.C3M1DataRowCheck09
public import CollatzPosDens.Case3.C3M1DataRowCheck10
public import CollatzPosDens.Case3.C3M1DataRowCheck11

/-!
# The orbit means and ranges of the M1 rows with 2 ≤ c ≤ 11
-/

@[expose] public section

namespace CollatzPosDens

namespace C3M1Values

theorem m1RowMR_2_1 : M1RowMR 2 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 2) (o := 1)
    (pn := 1) (pd := 1) (adir := 0) (ajo := 2944)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_2_1
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_2_2 : M1RowMR 2 2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 2) (o := 2)
    (pn := 1) (pd := 1) (adir := 0) (ajo := 1342)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_2_2
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_3_1 : M1RowMR 3 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 3) (o := 1)
    (pn := 1) (pd := 65536) (adir := 158) (ajo := 3101)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_3_1
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_3_2 : M1RowMR 3 2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 3) (o := 2)
    (pn := 176777) (pd := 250000) (adir := 79) (ajo := 1420)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_3_2
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_3_3 : M1RowMR 3 3 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 3) (o := 3)
    (pn := 23097) (pd := 25000) (adir := 40) (ajo := 645)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_3_3
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_4_1 : M1RowMR 4 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 4) (o := 1)
    (pn := 16667) (pd := 50000) (adir := 315) (ajo := 3258)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_4_1
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_4_2 : M1RowMR 4 2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 4) (o := 2)
    (pn := 333337) (pd := 1000000) (adir := 158) (ajo := 1499)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_4_2
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_4_3 : M1RowMR 4 3 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 4) (o := 3)
    (pn := 72169) (pd := 125000) (adir := 79) (ajo := 684)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_4_3
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_4_4 : M1RowMR 4 4 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 4) (o := 4)
    (pn := 441819) (pd := 500000) (adir := 40) (ajo := 310)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_4_4
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_5_1 : M1RowMR 5 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 5) (o := 1)
    (pn := 100001) (pd := 200000) (adir := 708) (ajo := 3651)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_5_1
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_5_2 : M1RowMR 5 2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 5) (o := 2)
    (pn := 8839) (pd := 25000) (adir := 354) (ajo := 1695)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_5_2
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_5_3 : M1RowMR 5 3 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 5) (o := 3)
    (pn := 461943) (pd := 1000000) (adir := 177) (ajo := 782)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_5_3
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_5_4 : M1RowMR 5 4 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 5) (o := 4)
    (pn := 120911) (pd := 200000) (adir := 89) (ajo := 359)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_5_4
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_5_5 : M1RowMR 5 5 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 5) (o := 5)
    (pn := 433771) (pd := 500000) (adir := 45) (ajo := 163)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_5_5
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_6_1 : M1RowMR 6 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 6) (o := 1)
    (pn := 150001) (pd := 250000) (adir := 1320) (ajo := 4264)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_6_1
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_6_2 : M1RowMR 6 2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 6) (o := 2)
    (pn := 15089) (pd := 31250) (adir := 660) (ajo := 2002)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_6_2
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_6_3 : M1RowMR 6 3 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 6) (o := 3)
    (pn := 15089) (pd := 31250) (adir := 330) (ajo := 936)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_6_3
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_6_4 : M1RowMR 6 4 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 6) (o := 4)
    (pn := 1357283593) (pd := 2560000000) (adir := 165) (ajo := 435)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_6_4
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_6_5 : M1RowMR 6 5 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 6) (o := 5)
    (pn := 170911) (pd := 250000) (adir := 83) (ajo := 202)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_6_5
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_6_6 : M1RowMR 6 6 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 6) (o := 6)
    (pn := 864601) (pd := 1000000) (adir := 42) (ajo := 93)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_6_6
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_7_1 : M1RowMR 7 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 7) (o := 1)
    (pn := 66667) (pd := 100000) (adir := 2567) (ajo := 5511)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_7_1
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_7_2 : M1RowMR 7 2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 7) (o := 2)
    (pn := 7113) (pd := 12500) (adir := 1284) (ajo := 2625)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_7_2
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_7_3 : M1RowMR 7 3 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 7) (o := 3)
    (pn := 7113) (pd := 12500) (adir := 642) (ajo := 1247)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_7_3
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_7_4 : M1RowMR 7 4 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 7) (o := 4)
    (pn := 843953) (pd := 1500000) (adir := 321) (ajo := 591)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_7_4
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_7_5 : M1RowMR 7 5 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 7) (o := 5)
    (pn := 1776741641) (pd := 3072000000) (adir := 161) (ajo := 279)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_7_5
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_7_6 : M1RowMR 7 6 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 7) (o := 6)
    (pn := 1103953) (pd := 1500000) (adir := 81) (ajo := 132)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_7_6
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_7_7 : M1RowMR 7 7 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 7) (o := 7)
    (pn := 868067) (pd := 1000000) (adir := 41) (ajo := 62)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_7_7
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_8_1 : M1RowMR 8 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 8) (o := 1)
    (pn := 250001) (pd := 350000) (adir := 4715) (ajo := 7658)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_8_1
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_8_2 : M1RowMR 8 2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 8) (o := 2)
    (pn := 27589) (pd := 43750) (adir := 2358) (ajo := 3699)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_8_2
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_8_3 : M1RowMR 8 3 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 8) (o := 3)
    (pn := 27589) (pd := 43750) (adir := 1179) (ajo := 1784)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_8_3
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_8_4 : M1RowMR 8 4 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 8) (o := 4)
    (pn := 156279) (pd := 250000) (adir := 590) (ajo := 860)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_8_4
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_8_5 : M1RowMR 8 5 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 8) (o := 5)
    (pn := 617851) (pd := 1000000) (adir := 295) (ajo := 414)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_8_5
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_8_6 : M1RowMR 8 6 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 8) (o := 6)
    (pn := 442678837) (pd := 716800000) (adir := 148) (ajo := 199)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_8_6
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_8_7 : M1RowMR 8 7 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 8) (o := 7)
    (pn := 1353953) (pd := 1750000) (adir := 74) (ajo := 96)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_8_7
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_8_8 : M1RowMR 8 8 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 8) (o := 8)
    (pn := 874299) (pd := 1000000) (adir := 37) (ajo := 46)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_8_8
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_9_1 : M1RowMR 9 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 9) (o := 1)
    (pn := 300001) (pd := 400000) (adir := 8840) (ajo := 11783)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_9_1
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_9_2 : M1RowMR 9 2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 9) (o := 2)
    (pn := 33839) (pd := 50000) (adir := 4420) (ajo := 5761)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_9_2
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_9_3 : M1RowMR 9 3 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 9) (o := 3)
    (pn := 33839) (pd := 50000) (adir := 2210) (ajo := 2815)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_9_3
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_9_4 : M1RowMR 9 4 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 9) (o := 4)
    (pn := 1343953) (pd := 2000000) (adir := 1105) (ajo := 1375)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_9_4
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_9_5 : M1RowMR 9 5 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 9) (o := 5)
    (pn := 5324957) (pd := 8000000) (adir := 553) (ajo := 671)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_9_5
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_9_6 : M1RowMR 9 6 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 9) (o := 6)
    (pn := 1319303) (pd := 2000000) (adir := 277) (ajo := 328)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_9_6
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_9_7 : M1RowMR 9 7 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 9) (o := 7)
    (pn := 2666717449) (pd := 4096000000) (adir := 139) (ajo := 160)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_9_7
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_9_8 : M1RowMR 9 8 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 9) (o := 8)
    (pn := 1603953) (pd := 2000000) (adir := 70) (ajo := 78)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_9_8
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_9_9 : M1RowMR 9 9 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 9) (o := 9)
    (pn := 7120093) (pd := 8000000) (adir := 35) (ajo := 38)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_9_9
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_10_1 : M1RowMR 10 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 10) (o := 1)
    (pn := 38889) (pd := 50000) (adir := 16239) (ajo := 19182)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_10_1
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_10_2 : M1RowMR 10 2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 10) (o := 2)
    (pn := 13363) (pd := 18750) (adir := 8120) (ajo := 9461)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_10_2
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_10_3 : M1RowMR 10 3 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 10) (o := 3)
    (pn := 13363) (pd := 18750) (adir := 4060) (ajo := 4665)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_10_3
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_10_4 : M1RowMR 10 4 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 10) (o := 4)
    (pn := 1593953) (pd := 2250000) (adir := 2030) (ajo := 2300)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_10_4
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_10_5 : M1RowMR 10 5 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 10) (o := 5)
    (pn := 702773) (pd := 1000000) (adir := 1015) (ajo := 1134)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_10_5
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_10_6 : M1RowMR 10 6 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 10) (o := 6)
    (pn := 174367) (pd := 250000) (adir := 508) (ajo := 559)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_10_6
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_10_7 : M1RowMR 10 7 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 10) (o := 7)
    (pn := 1034737) (pd := 1500000) (adir := 254) (ajo := 276)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_10_7
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_10_8 : M1RowMR 10 8 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 10) (o := 8)
    (pn := 3133503241) (pd := 4608000000) (adir := 127) (ajo := 136)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_10_8
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_10_9 : M1RowMR 10 9 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 10) (o := 9)
    (pn := 1853953) (pd := 2250000) (adir := 64) (ajo := 67)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_10_9
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_10_10 : M1RowMR 10 10 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 10) (o := 10)
    (pn := 8120093) (pd := 9000000) (adir := 32) (ajo := 33)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_10_10
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_11_1 : M1RowMR 11 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 11) (o := 1)
    (pn := 400001) (pd := 500000) (adir := 30203) (ajo := 33147)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_11_1
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_11_2 : M1RowMR 11 2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 11) (o := 2)
    (pn := 46339) (pd := 62500) (adir := 15102) (ajo := 16443)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_11_2
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_11_3 : M1RowMR 11 3 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 11) (o := 3)
    (pn := 46339) (pd := 62500) (adir := 7551) (ajo := 8156)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_11_3
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_11_4 : M1RowMR 11 4 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 11) (o := 4)
    (pn := 1843953) (pd := 2500000) (adir := 3776) (ajo := 4046)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_11_4
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_11_5 : M1RowMR 11 5 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 11) (o := 5)
    (pn := 7324957) (pd := 10000000) (adir := 1888) (ajo := 2007)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_11_5
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_11_6 : M1RowMR 11 6 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 11) (o := 6)
    (pn := 1819303) (pd := 2500000) (adir := 944) (ajo := 996)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_11_6
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_11_7 : M1RowMR 11 7 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 11) (o := 7)
    (pn := 3604211) (pd := 5000000) (adir := 472) (ajo := 494)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_11_7
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_11_8 : M1RowMR 11 8 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 11) (o := 8)
    (pn := 7120113) (pd := 10000000) (adir := 236) (ajo := 245)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_11_8
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_11_9 : M1RowMR 11 9 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 11) (o := 9)
    (pn := 3645503241) (pd := 5120000000) (adir := 118) (ajo := 122)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_11_9
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_11_10 : M1RowMR 11 10 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 11) (o := 10)
    (pn := 2103953) (pd := 2500000) (adir := 59) (ajo := 61)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_11_10
  exact m1RowMR_of_rowEntry h (by decide +kernel)

theorem m1RowMR_11_11 : M1RowMR 11 11 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := 11) (o := 11)
    (pn := 9120093) (pd := 10000000) (adir := 30) (ajo := 30)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3
    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_11_11
  exact m1RowMR_of_rowEntry h (by decide +kernel)

end C3M1Values
end CollatzPosDens
