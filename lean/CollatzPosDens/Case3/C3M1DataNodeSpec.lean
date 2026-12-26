/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/
module

public import CollatzPosDens.Attr
public import CollatzPosDens.Case3.C3M1DataNodeCheck01
public import CollatzPosDens.Case3.C3M1DataNodeCheck02
public import CollatzPosDens.Case3.C3M1DataNodeCheck03
public import CollatzPosDens.Case3.C3M1DataNodeCheck04
public import CollatzPosDens.Case3.C3M1DataNodeCheck05
public import CollatzPosDens.Case3.C3M1DataNodeCheck06
public import CollatzPosDens.Case3.C3M1DataNodeCheck07
public import CollatzPosDens.Case3.C3M1DataNodeCheck08
public import CollatzPosDens.Case3.C3M1DataNodeCheck09
public import CollatzPosDens.Case3.C3M1DataNodeCheck10
public import CollatzPosDens.Case3.C3M1DataNodeCheck11
public import CollatzPosDens.Case3.C3M1DataNodeCheck12
public import CollatzPosDens.Case3.C3M1DataNodeCheck13
public import CollatzPosDens.Case3.C3M1DataNodeCheck14

/-!
# The certified M1 table of rounded future costs
-/

@[expose] public section

namespace CollatzPosDens

namespace C3M1Values

theorem m1NodeSegOK_2048 : ∀ p < 2 ^ 15 / 2048, C3H17Values.NodeSegOK (2048 * p) 2048 := by
  unfold C3H17Values.NodeSegOK
  decide

theorem m1NodeSpec_14 : ∀ (J : ℕ) (σ : ℤ), (σ = 1 ∨ σ = -1) →
    (m1NodeVal 14 (J % 2 ^ 15) : ℚ) = 10 ^ 8 * c3M1Node 14 (σ * 3 ^ J) :=
  m1NodeVal_spec_of_checks (n := 2048) (by norm_num) (by norm_num) (by norm_num) m1NodeSegOK_2048
    (fun h' h₁ h₂ => absurd h₂ (by omega))
    (fun p hp => m1NodeCheck_14 p (by norm_num at hp; exact hp))

theorem m1NodeSpec_13 : ∀ (J : ℕ) (σ : ℤ), (σ = 1 ∨ σ = -1) →
    (m1NodeVal 13 (J % 2 ^ 15) : ℚ) = 10 ^ 8 * c3M1Node 13 (σ * 3 ^ J) :=
  m1NodeVal_spec_of_checks (n := 2048) (by norm_num) (by norm_num) (by norm_num) m1NodeSegOK_2048
    (fun h' h₁ h₂ => by
      interval_cases h'
      · exact m1NodeSpec_14)
    (fun p hp => m1NodeCheck_13 p (by norm_num at hp; exact hp))

theorem m1NodeSpec_12 : ∀ (J : ℕ) (σ : ℤ), (σ = 1 ∨ σ = -1) →
    (m1NodeVal 12 (J % 2 ^ 15) : ℚ) = 10 ^ 8 * c3M1Node 12 (σ * 3 ^ J) :=
  m1NodeVal_spec_of_checks (n := 2048) (by norm_num) (by norm_num) (by norm_num) m1NodeSegOK_2048
    (fun h' h₁ h₂ => by
      interval_cases h'
      · exact m1NodeSpec_13
      · exact m1NodeSpec_14)
    (fun p hp => m1NodeCheck_12 p (by norm_num at hp; exact hp))

theorem m1NodeSpec_11 : ∀ (J : ℕ) (σ : ℤ), (σ = 1 ∨ σ = -1) →
    (m1NodeVal 11 (J % 2 ^ 15) : ℚ) = 10 ^ 8 * c3M1Node 11 (σ * 3 ^ J) :=
  m1NodeVal_spec_of_checks (n := 2048) (by norm_num) (by norm_num) (by norm_num) m1NodeSegOK_2048
    (fun h' h₁ h₂ => by
      interval_cases h'
      · exact m1NodeSpec_12
      · exact m1NodeSpec_13
      · exact m1NodeSpec_14)
    (fun p hp => m1NodeCheck_11 p (by norm_num at hp; exact hp))

theorem m1NodeSpec_10 : ∀ (J : ℕ) (σ : ℤ), (σ = 1 ∨ σ = -1) →
    (m1NodeVal 10 (J % 2 ^ 15) : ℚ) = 10 ^ 8 * c3M1Node 10 (σ * 3 ^ J) :=
  m1NodeVal_spec_of_checks (n := 2048) (by norm_num) (by norm_num) (by norm_num) m1NodeSegOK_2048
    (fun h' h₁ h₂ => by
      interval_cases h'
      · exact m1NodeSpec_11
      · exact m1NodeSpec_12
      · exact m1NodeSpec_13
      · exact m1NodeSpec_14)
    (fun p hp => m1NodeCheck_10 p (by norm_num at hp; exact hp))

theorem m1NodeSpec_9 : ∀ (J : ℕ) (σ : ℤ), (σ = 1 ∨ σ = -1) →
    (m1NodeVal 9 (J % 2 ^ 15) : ℚ) = 10 ^ 8 * c3M1Node 9 (σ * 3 ^ J) :=
  m1NodeVal_spec_of_checks (n := 2048) (by norm_num) (by norm_num) (by norm_num) m1NodeSegOK_2048
    (fun h' h₁ h₂ => by
      interval_cases h'
      · exact m1NodeSpec_10
      · exact m1NodeSpec_11
      · exact m1NodeSpec_12
      · exact m1NodeSpec_13
      · exact m1NodeSpec_14)
    (fun p hp => m1NodeCheck_9 p (by norm_num at hp; exact hp))

theorem m1NodeSpec_8 : ∀ (J : ℕ) (σ : ℤ), (σ = 1 ∨ σ = -1) →
    (m1NodeVal 8 (J % 2 ^ 15) : ℚ) = 10 ^ 8 * c3M1Node 8 (σ * 3 ^ J) :=
  m1NodeVal_spec_of_checks (n := 2048) (by norm_num) (by norm_num) (by norm_num) m1NodeSegOK_2048
    (fun h' h₁ h₂ => by
      interval_cases h'
      · exact m1NodeSpec_9
      · exact m1NodeSpec_10
      · exact m1NodeSpec_11
      · exact m1NodeSpec_12
      · exact m1NodeSpec_13
      · exact m1NodeSpec_14)
    (fun p hp => m1NodeCheck_8 p (by norm_num at hp; exact hp))

theorem m1NodeSpec_7 : ∀ (J : ℕ) (σ : ℤ), (σ = 1 ∨ σ = -1) →
    (m1NodeVal 7 (J % 2 ^ 15) : ℚ) = 10 ^ 8 * c3M1Node 7 (σ * 3 ^ J) :=
  m1NodeVal_spec_of_checks (n := 2048) (by norm_num) (by norm_num) (by norm_num) m1NodeSegOK_2048
    (fun h' h₁ h₂ => by
      interval_cases h'
      · exact m1NodeSpec_8
      · exact m1NodeSpec_9
      · exact m1NodeSpec_10
      · exact m1NodeSpec_11
      · exact m1NodeSpec_12
      · exact m1NodeSpec_13
      · exact m1NodeSpec_14)
    (fun p hp => m1NodeCheck_7 p (by norm_num at hp; exact hp))

theorem m1NodeSpec_6 : ∀ (J : ℕ) (σ : ℤ), (σ = 1 ∨ σ = -1) →
    (m1NodeVal 6 (J % 2 ^ 15) : ℚ) = 10 ^ 8 * c3M1Node 6 (σ * 3 ^ J) :=
  m1NodeVal_spec_of_checks (n := 2048) (by norm_num) (by norm_num) (by norm_num) m1NodeSegOK_2048
    (fun h' h₁ h₂ => by
      interval_cases h'
      · exact m1NodeSpec_7
      · exact m1NodeSpec_8
      · exact m1NodeSpec_9
      · exact m1NodeSpec_10
      · exact m1NodeSpec_11
      · exact m1NodeSpec_12
      · exact m1NodeSpec_13
      · exact m1NodeSpec_14)
    (fun p hp => m1NodeCheck_6 p (by norm_num at hp; exact hp))

theorem m1NodeSpec_5 : ∀ (J : ℕ) (σ : ℤ), (σ = 1 ∨ σ = -1) →
    (m1NodeVal 5 (J % 2 ^ 15) : ℚ) = 10 ^ 8 * c3M1Node 5 (σ * 3 ^ J) :=
  m1NodeVal_spec_of_checks (n := 2048) (by norm_num) (by norm_num) (by norm_num) m1NodeSegOK_2048
    (fun h' h₁ h₂ => by
      interval_cases h'
      · exact m1NodeSpec_6
      · exact m1NodeSpec_7
      · exact m1NodeSpec_8
      · exact m1NodeSpec_9
      · exact m1NodeSpec_10
      · exact m1NodeSpec_11
      · exact m1NodeSpec_12
      · exact m1NodeSpec_13
      · exact m1NodeSpec_14)
    (fun p hp => m1NodeCheck_5 p (by norm_num at hp; exact hp))

theorem m1NodeSpec_4 : ∀ (J : ℕ) (σ : ℤ), (σ = 1 ∨ σ = -1) →
    (m1NodeVal 4 (J % 2 ^ 15) : ℚ) = 10 ^ 8 * c3M1Node 4 (σ * 3 ^ J) :=
  m1NodeVal_spec_of_checks (n := 2048) (by norm_num) (by norm_num) (by norm_num) m1NodeSegOK_2048
    (fun h' h₁ h₂ => by
      interval_cases h'
      · exact m1NodeSpec_5
      · exact m1NodeSpec_6
      · exact m1NodeSpec_7
      · exact m1NodeSpec_8
      · exact m1NodeSpec_9
      · exact m1NodeSpec_10
      · exact m1NodeSpec_11
      · exact m1NodeSpec_12
      · exact m1NodeSpec_13
      · exact m1NodeSpec_14)
    (fun p hp => m1NodeCheck_4 p (by norm_num at hp; exact hp))

theorem m1NodeSpec_3 : ∀ (J : ℕ) (σ : ℤ), (σ = 1 ∨ σ = -1) →
    (m1NodeVal 3 (J % 2 ^ 15) : ℚ) = 10 ^ 8 * c3M1Node 3 (σ * 3 ^ J) :=
  m1NodeVal_spec_of_checks (n := 2048) (by norm_num) (by norm_num) (by norm_num) m1NodeSegOK_2048
    (fun h' h₁ h₂ => by
      interval_cases h'
      · exact m1NodeSpec_4
      · exact m1NodeSpec_5
      · exact m1NodeSpec_6
      · exact m1NodeSpec_7
      · exact m1NodeSpec_8
      · exact m1NodeSpec_9
      · exact m1NodeSpec_10
      · exact m1NodeSpec_11
      · exact m1NodeSpec_12
      · exact m1NodeSpec_13
      · exact m1NodeSpec_14)
    (fun p hp => m1NodeCheck_3 p (by norm_num at hp; exact hp))

theorem m1NodeSpec_2 : ∀ (J : ℕ) (σ : ℤ), (σ = 1 ∨ σ = -1) →
    (m1NodeVal 2 (J % 2 ^ 15) : ℚ) = 10 ^ 8 * c3M1Node 2 (σ * 3 ^ J) :=
  m1NodeVal_spec_of_checks (n := 2048) (by norm_num) (by norm_num) (by norm_num) m1NodeSegOK_2048
    (fun h' h₁ h₂ => by
      interval_cases h'
      · exact m1NodeSpec_3
      · exact m1NodeSpec_4
      · exact m1NodeSpec_5
      · exact m1NodeSpec_6
      · exact m1NodeSpec_7
      · exact m1NodeSpec_8
      · exact m1NodeSpec_9
      · exact m1NodeSpec_10
      · exact m1NodeSpec_11
      · exact m1NodeSpec_12
      · exact m1NodeSpec_13
      · exact m1NodeSpec_14)
    (fun p hp => m1NodeCheck_2 p (by norm_num at hp; exact hp))

theorem m1NodeSpec_1 : ∀ (J : ℕ) (σ : ℤ), (σ = 1 ∨ σ = -1) →
    (m1NodeVal 1 (J % 2 ^ 15) : ℚ) = 10 ^ 8 * c3M1Node 1 (σ * 3 ^ J) :=
  m1NodeVal_spec_of_checks (n := 2048) (by norm_num) (by norm_num) (by norm_num) m1NodeSegOK_2048
    (fun h' h₁ h₂ => by
      interval_cases h'
      · exact m1NodeSpec_2
      · exact m1NodeSpec_3
      · exact m1NodeSpec_4
      · exact m1NodeSpec_5
      · exact m1NodeSpec_6
      · exact m1NodeSpec_7
      · exact m1NodeSpec_8
      · exact m1NodeSpec_9
      · exact m1NodeSpec_10
      · exact m1NodeSpec_11
      · exact m1NodeSpec_12
      · exact m1NodeSpec_13
      · exact m1NodeSpec_14)
    (fun p hp => m1NodeCheck_1 p (by norm_num at hp; exact hp))

theorem m1NodeSpec {h : ℕ} (h₁ : 1 ≤ h) (h₁₄ : h ≤ 14) : ∀ (J : ℕ) (σ : ℤ), (σ = 1 ∨ σ = -1) →
    (m1NodeVal h (J % 2 ^ 15) : ℚ) = 10 ^ 8 * c3M1Node h (σ * 3 ^ J) := by
  interval_cases h
  · exact m1NodeSpec_1
  · exact m1NodeSpec_2
  · exact m1NodeSpec_3
  · exact m1NodeSpec_4
  · exact m1NodeSpec_5
  · exact m1NodeSpec_6
  · exact m1NodeSpec_7
  · exact m1NodeSpec_8
  · exact m1NodeSpec_9
  · exact m1NodeSpec_10
  · exact m1NodeSpec_11
  · exact m1NodeSpec_12
  · exact m1NodeSpec_13
  · exact m1NodeSpec_14

end C3M1Values
end CollatzPosDens
