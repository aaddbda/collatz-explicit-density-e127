/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/
module

public import CollatzPosDens.Attr
public import CollatzPosDens.Transfer.EpsStar
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
# Smooth-ramp white-cell transition function

For the recursive smooth-ramp white-bridge bound on Case 3 closing letters `d ∈ {4, 5}`, we define
the `1/δ`-Lipschitz ramp (`δ = 1/80`, `ε_* = 37037/10^6`, `ε_* + δ = 49537/10^6`):
`φ_δ(x) := max 0 (min 1 ((ε_* + δ - dist_ℤ(x)) / δ))`.
It satisfies `0 ≤ φ_δ(x) ≤ 1`, `φ_δ(x) = 1` whenever `dist_ℤ(x) ≤ ε_*`, and
`|φ_δ(x) - φ_δ(y)| ≤ (1/δ) |x - y| = 80 |x - y|`.

We also define its exact `10^{-8}` ceiling grid majorant `c3RampPhiUp k z`,
computed as `phiIntNat k.toNat r / 10^8` for `k ≥ 1` and `r = (z mod 2^k).toNat`, which is
computable in natural numbers, lies in `[0, 1]`, has period `2^17` for `k ≤ 17`, and satisfies
`φ_δ(z / 2^k) ≤ c3RampPhiUp k z`.
-/

@[expose] public section

namespace CollatzPosDens

/-- The ramp width `δ = 1/80`. -/
def c3RampDelta : ℚ := 1 / 80

theorem c3RampDelta_def : c3RampDelta = 1 / 80 := rfl

theorem c3RampDelta_pos : (0 : ℚ) < c3RampDelta := by norm_num [c3RampDelta]

theorem c3RampDelta_cast : (c3RampDelta : ℝ) = 1 / 80 := by norm_num [c3RampDelta]

/-- The smooth ramp transition `φ_δ(x) = max 0 (min 1 ((ε_* + δ - dist_ℤ(x)) / δ))`. -/
noncomputable def c3RampPhi (x : ℝ) : ℝ :=
  max 0 (min 1 (((epsStar : ℝ) + (c3RampDelta : ℝ) -
    Metric.infDist x (Set.range ((↑) : ℤ → ℝ))) / (c3RampDelta : ℝ)))

theorem c3RampPhi_mem_Icc (x : ℝ) : c3RampPhi x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold c3RampPhi
  refine ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem c3RampPhi_nonneg (x : ℝ) : 0 ≤ c3RampPhi x := (c3RampPhi_mem_Icc x).1

theorem c3RampPhi_le_one (x : ℝ) : c3RampPhi x ≤ 1 := (c3RampPhi_mem_Icc x).2

theorem c3RampPhi_eq_one_of_le {x : ℝ}
    (h : Metric.infDist x (Set.range ((↑) : ℤ → ℝ)) ≤ (epsStar : ℝ)) :
    c3RampPhi x = 1 := by
  unfold c3RampPhi
  have h1 : (1 : ℝ) ≤ ((epsStar : ℝ) + (c3RampDelta : ℝ) -
      Metric.infDist x (Set.range ((↑) : ℤ → ℝ))) / (c3RampDelta : ℝ) := by
    rw [c3RampDelta_cast, le_div_iff₀ (by norm_num)]
    linarith
  rw [min_eq_left h1, max_eq_right zero_le_one]

/-- `max 0 (min 1 ·)` is `1`-Lipschitz. -/
private lemma abs_clamp_sub_le (a b : ℝ) :
    |max 0 (min 1 a) - max 0 (min 1 b)| ≤ |a - b| := by
  have hmin : |min 1 a - min 1 b| ≤ |a - b| := by
    have hab := abs_le.mp (le_rfl : |a - b| ≤ |a - b|)
    rw [abs_le]
    constructor
    · rcases le_total 1 a with h1 | h1 <;> rcases le_total 1 b with h2 | h2
      · simp [min_eq_left h1, min_eq_left h2]
      · simp [min_eq_left h1, min_eq_right h2]; linarith
      · simp [min_eq_right h1, min_eq_left h2]; linarith
      · simp [min_eq_right h1, min_eq_right h2]; linarith
    · rcases le_total 1 a with h1 | h1 <;> rcases le_total 1 b with h2 | h2
      · simp [min_eq_left h1, min_eq_left h2]
      · simp [min_eq_left h1, min_eq_right h2]; linarith
      · simp [min_eq_right h1, min_eq_left h2]; linarith
      · simp [min_eq_right h1, min_eq_right h2]; linarith
  refine le_trans ?_ hmin
  set u := min 1 a
  set v := min 1 b
  have huv := abs_le.mp (le_rfl : |u - v| ≤ |u - v|)
  rw [abs_le]
  constructor
  · rcases le_total 0 u with h1 | h1 <;> rcases le_total 0 v with h2 | h2
    · simp [max_eq_right h1, max_eq_right h2]; linarith
    · simp [max_eq_right h1, max_eq_left h2]; linarith
    · simp [max_eq_left h1, max_eq_right h2]; linarith
    · simp [max_eq_left h1, max_eq_left h2]
  · rcases le_total 0 u with h1 | h1 <;> rcases le_total 0 v with h2 | h2
    · simp [max_eq_right h1, max_eq_right h2]; linarith
    · simp [max_eq_right h1, max_eq_left h2]; linarith
    · simp [max_eq_left h1, max_eq_right h2]; linarith
    · simp [max_eq_left h1, max_eq_left h2]

/-- The smooth ramp is `(1 / δ)`-Lipschitz (`80`-Lipschitz for `δ = 1/80`). -/
theorem abs_c3RampPhi_sub_le (x y : ℝ) :
    |c3RampPhi x - c3RampPhi y| ≤ (1 / (c3RampDelta : ℝ)) * |x - y| := by
  unfold c3RampPhi
  refine (abs_clamp_sub_le _ _).trans ?_
  have hd : (0 : ℝ) < (c3RampDelta : ℝ) := by rw [c3RampDelta_cast]; norm_num
  have hsub : ((epsStar : ℝ) + (c3RampDelta : ℝ) - Metric.infDist x (Set.range ((↑) : ℤ → ℝ))) /
        (c3RampDelta : ℝ) -
      ((epsStar : ℝ) + (c3RampDelta : ℝ) - Metric.infDist y (Set.range ((↑) : ℤ → ℝ))) /
        (c3RampDelta : ℝ) =
      (Metric.infDist y (Set.range ((↑) : ℤ → ℝ)) - Metric.infDist x (Set.range ((↑) : ℤ → ℝ))) /
        (c3RampDelta : ℝ) := by
    field_simp
    ring
  rw [hsub, abs_div, abs_of_pos hd]
  have hlip1 := Metric.infDist_le_infDist_add_dist (x := y) (y := x)
    (s := Set.range ((↑) : ℤ → ℝ))
  have hlip2 := Metric.infDist_le_infDist_add_dist (x := x) (y := y)
    (s := Set.range ((↑) : ℤ → ℝ))
  rw [Real.dist_eq, abs_sub_comm] at hlip1
  rw [Real.dist_eq] at hlip2
  have hdist : |Metric.infDist y (Set.range ((↑) : ℤ → ℝ)) -
      Metric.infDist x (Set.range ((↑) : ℤ → ℝ))| ≤ |x - y| := by
    rw [abs_le]; constructor <;> linarith
  calc |Metric.infDist y (Set.range ((↑) : ℤ → ℝ)) -
          Metric.infDist x (Set.range ((↑) : ℤ → ℝ))| / (c3RampDelta : ℝ)
      ≤ |x - y| / (c3RampDelta : ℝ) := div_le_div_of_nonneg_right hdist hd.le
    _ = (1 / (c3RampDelta : ℝ)) * |x - y| := by ring

/-- Exact `10^8`-scaled ceiling of `φ_{1/80}(r / 2^k)` in natural numbers. -/
def phiIntNat (k r : ℕ) : ℕ :=
  if 10 ^ 6 * min (r % 2 ^ k) (2 ^ k - r % 2 ^ k) ≤ 37037 * 2 ^ k then 10 ^ 8
  else if 49537 * 2 ^ k ≤ 10 ^ 6 * min (r % 2 ^ k) (2 ^ k - r % 2 ^ k) then 0
  else (396296000 * 2 ^ k - 8000000000 * min (r % 2 ^ k) (2 ^ k - r % 2 ^ k) + 2 ^ k - 1) / 2 ^ k

/-- Every value of `phiIntNat` is at most `10^8`. -/
theorem phiIntNat_le (k r : ℕ) : phiIntNat k r ≤ 10 ^ 8 := by
  unfold phiIntNat
  set m := 2 ^ k
  set d := min (r % m) (m - r % m)
  have hm : 0 < m := by positivity
  split_ifs with h1 h2
  · exact le_rfl
  · exact Nat.zero_le _
  · have hd : 37037 * m < 10 ^ 6 * d := by omega
    have hnum : 396296000 * m - 8000000000 * d ≤ 10 ^ 8 * m := by omega
    have hlt : 396296000 * m - 8000000000 * d + m - 1 < m * (10 ^ 8 + 1) := by
      have : m * (10 ^ 8 + 1) = 10 ^ 8 * m + m := by ring
      omega
    exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul hlt)

/-- `phiIntNat` depends only on `r mod 2^k`. -/
theorem phiIntNat_mod (k r : ℕ) : phiIntNat k (r % 2 ^ k) = phiIntNat k r := by
  simp [phiIntNat]

/-- The rational grid majorant `c3RampPhiUp k z = phiIntNat k.toNat (z mod 2^k) / 10^8` for `k ≥ 1`,
and `1` otherwise. -/
def c3RampPhiUp (k z : ℤ) : ℚ :=
  if 1 ≤ k then (phiIntNat k.toNat (z % (2 ^ k.toNat : ℕ)).toNat : ℚ) / 10 ^ 8 else 1

theorem c3RampPhiUp_nonneg (k z : ℤ) : 0 ≤ c3RampPhiUp k z := by
  unfold c3RampPhiUp
  split_ifs
  · positivity
  · exact zero_le_one

theorem c3RampPhiUp_le_one (k z : ℤ) : c3RampPhiUp k z ≤ 1 := by
  unfold c3RampPhiUp
  split_ifs
  · rw [div_le_one (by norm_num)]
    exact_mod_cast phiIntNat_le k.toNat (z % (2 ^ k.toNat : ℕ)).toNat
  · exact le_rfl

theorem c3RampPhiUp_mem_Icc (k z : ℤ) : c3RampPhiUp k z ∈ Set.Icc (0 : ℚ) 1 :=
  ⟨c3RampPhiUp_nonneg k z, c3RampPhiUp_le_one k z⟩

/-- For `k ≤ 17`, `c3RampPhiUp k` is periodic with period `2^17`. -/
theorem c3RampPhiUp_add_mul_two_pow {k : ℤ} (hk17 : k ≤ 17) (z q : ℤ) :
    c3RampPhiUp k (z + q * 2 ^ 17) = c3RampPhiUp k z := by
  unfold c3RampPhiUp
  split_ifs with hk
  · have hkn : k.toNat ≤ 17 := by omega
    have hdvd : ((2 ^ k.toNat : ℕ) : ℤ) ∣ 2 ^ 17 := by
      have : (2 : ℤ) ^ 17 = (2 ^ k.toNat : ℕ) * 2 ^ (17 - k.toNat) := by
        push_cast
        rw [← pow_add, show k.toNat + (17 - k.toNat) = 17 by omega]
        norm_num
      exact ⟨2 ^ (17 - k.toNat), this⟩
    have hmod : (z + q * 2 ^ 17) % (2 ^ k.toNat : ℕ) = z % (2 ^ k.toNat : ℕ) := by
      obtain ⟨t, ht⟩ := hdvd
      rw [show z + q * 2 ^ 17 = z + (q * t) * (2 ^ k.toNat : ℕ) by linear_combination q * ht,
        Int.add_mul_emod_self_right]
    rw [hmod]
  · rfl

/-- The grid majorant bounds the smooth ramp at every dyadic rational `z / 2^k` (`k ≥ 1`). -/
theorem c3RampPhi_le_c3RampPhiUp {k : ℤ} (hk : 1 ≤ k) (z : ℤ) :
    c3RampPhi ((z : ℝ) / (2 : ℝ) ^ k) ≤ (c3RampPhiUp k z : ℝ) := by
  set kn := k.toNat with hkn
  have hk_eq : k = (kn : ℤ) := by omega
  set m : ℕ := 2 ^ kn with hm_def
  have hm_pos : 0 < m := by positivity
  have hmR_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hpow : (2 : ℝ) ^ k = (m : ℝ) := by rw [hk_eq, zpow_natCast, hm_def]; push_cast; rfl
  set rm : ℕ := (z % (m : ℤ)).toNat with hrm_def
  have hrm_cast : (rm : ℤ) = z % (m : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg z (by positivity))
  have hrm_lt : rm < m := by
    have := Int.emod_lt_of_pos z (show (0 : ℤ) < m by positivity)
    omega
  set d : ℕ := min rm (m - rm) with hd_def
  have hd_le_inf : (d : ℝ) / (m : ℝ) ≤
      Metric.infDist ((z : ℝ) / (m : ℝ)) (Set.range ((↑) : ℤ → ℝ)) := by
    refine (Metric.le_infDist (Set.range_nonempty _)).mpr ?_
    rintro _ ⟨t, rfl⟩
    rw [Real.dist_eq]
    set q : ℤ := z / (m : ℤ)
    have hz : z = (m : ℤ) * q + (rm : ℤ) := by
      rw [hrm_cast]; exact (Int.mul_ediv_add_emod z m).symm
    have hnum : (d : ℤ) ≤ |z - (m : ℤ) * t| := by
      rw [hz]
      by_cases hqt : q = t
      · subst hqt
        have hdiff : (m : ℤ) * q + (rm : ℤ) - (m : ℤ) * q = (rm : ℤ) := by ring
        rw [hdiff, abs_of_nonneg (by positivity)]
        exact_mod_cast min_le_left rm (m - rm)
      · by_cases hlt : t ≤ q
        · have h1 : (m : ℤ) ≤ (m : ℤ) * (q - t) := by
            have : (1 : ℤ) ≤ q - t := by omega
            nlinarith
          have h2 : (m : ℤ) * q + (rm : ℤ) - (m : ℤ) * t = (m : ℤ) * (q - t) + (rm : ℤ) := by
            ring
          rw [h2, abs_of_nonneg (by omega)]
          have : d ≤ rm := min_le_left _ _
          omega
        · have h1 : (m : ℤ) ≤ (m : ℤ) * (t - q) := by
            have : (1 : ℤ) ≤ t - q := by omega
            nlinarith
          have h2 : (m : ℤ) * q + (rm : ℤ) - (m : ℤ) * t = -((m : ℤ) * (t - q) - (rm : ℤ)) := by
            ring
          rw [h2, abs_neg, abs_of_nonneg (by omega)]
          have : d ≤ m - rm := min_le_right _ _
          omega
    have hnumR : (d : ℝ) ≤ |(z : ℝ) - (m : ℝ) * (t : ℝ)| := by exact_mod_cast hnum
    have hdiv : ((z : ℝ) / (m : ℝ) - (t : ℝ)) = ((z : ℝ) - (m : ℝ) * (t : ℝ)) / (m : ℝ) := by
      field_simp
    rw [hdiv, abs_div, abs_of_pos hmR_pos]
    exact div_le_div_of_nonneg_right hnumR hmR_pos.le
  rw [hpow]
  have hphi_eq : c3RampPhiUp k z = (phiIntNat kn rm : ℚ) / 10 ^ 8 := by
    unfold c3RampPhiUp
    rw [ite_eq_left hk]
  rw [hphi_eq]
  push_cast
  unfold phiIntNat
  simp only [← hm_def, Nat.mod_eq_of_lt hrm_lt, ← hd_def]
  have hmono : c3RampPhi ((z : ℝ) / (m : ℝ)) ≤
      max 0 (min 1
        (((epsStar : ℝ) + (c3RampDelta : ℝ) - (d : ℝ) / (m : ℝ)) / (c3RampDelta : ℝ))) := by
    unfold c3RampPhi
    have hd : (0 : ℝ) < (c3RampDelta : ℝ) := by rw [c3RampDelta_cast]; norm_num
    refine max_le_max_left 0 (min_le_min_left 1 ?_)
    exact div_le_div_of_nonneg_right (by linarith) hd.le
  refine hmono.trans ?_
  rw [epsStar_cast, c3RampDelta_cast]
  split_ifs with h1 h2
  · push_cast
    norm_num
  · push_cast
    norm_num
    have h2R : (49537 : ℝ) * (m : ℝ) ≤ (10 : ℝ) ^ 6 * (d : ℝ) := by exact_mod_cast h2
    have hd_ge : (49537 / 1000000 : ℝ) ≤ (d : ℝ) / (m : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hmR_pos]; linarith
    linarith
  · have h1R : (37037 : ℝ) * (m : ℝ) < (10 : ℝ) ^ 6 * (d : ℝ) := by
      exact_mod_cast (by omega : 37037 * m < 10 ^ 6 * d)
    have h2R : (10 : ℝ) ^ 6 * (d : ℝ) < (49537 : ℝ) * (m : ℝ) := by
      exact_mod_cast (by omega : 10 ^ 6 * d < 49537 * m)
    have hnum_nonneg : 8000000000 * d ≤ 396296000 * m := by omega
    have hceil : (396296000 * (m : ℝ) - 8000000000 * (d : ℝ)) / (m : ℝ) ≤
        (((396296000 * m - 8000000000 * d + m - 1) / m : ℕ) : ℝ) := by
      rw [div_le_iff₀ hmR_pos]
      have hnat : 396296000 * m - 8000000000 * d ≤
          ((396296000 * m - 8000000000 * d + m - 1) / m) * m := by
        set N := 396296000 * m - 8000000000 * d
        have hdm := Nat.div_add_mod (N + m - 1) m
        have hlt := Nat.mod_lt (N + m - 1) hm_pos
        rw [Nat.mul_comm] at hdm
        omega
      have hreal : ((396296000 * m - 8000000000 * d : ℕ) : ℝ) ≤
          (((396296000 * m - 8000000000 * d + m - 1) / m : ℕ) : ℝ) * (m : ℝ) := by
        exact_mod_cast hnat
      rwa [Nat.cast_sub hnum_nonneg, Nat.cast_mul, Nat.cast_mul] at hreal
    have htarget : ((37037 / 10 ^ 6 : ℝ) + 1 / 80 - (d : ℝ) / (m : ℝ)) / (1 / 80) ≤
        (((396296000 * m - 8000000000 * d + m - 1) / m : ℕ) : ℝ) / 10 ^ 8 := by
      calc ((37037 / 10 ^ 6 : ℝ) + 1 / 80 - (d : ℝ) / (m : ℝ)) / (1 / 80)
          = ((396296000 * (m : ℝ) - 8000000000 * (d : ℝ)) / (m : ℝ)) / 10 ^ 8 := by
              field_simp; ring
        _ ≤ _ := div_le_div_of_nonneg_right hceil (by norm_num)
    exact max_le (by positivity) ((min_le_right _ _).trans htarget)

/-- The `ℕ` value `phiIntNat k (3^J % 2^k)` equals `10^8 * c3RampPhiUp k (σ * 3^J)` for
`1 ≤ k` and `σ ∈ {1, -1}`. -/
theorem phiIntNat_three_pow_eq (k : ℕ) (hk : 1 ≤ k) (J : ℕ) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) :
    (phiIntNat k (3 ^ J % 2 ^ k) : ℚ) = 10 ^ 8 * c3RampPhiUp k (σ * 3 ^ J) := by
  unfold c3RampPhiUp
  rw [ite_eq_left (by omega), Int.toNat_natCast, mul_div_cancel₀ _ (by norm_num)]
  congr 1
  rcases hσ with rfl | rfl
  · rw [one_mul, show ((3 ^ J : ℤ) % (2 ^ k : ℕ)).toNat = 3 ^ J % 2 ^ k by
      exact_mod_cast rfl, phiIntNat_mod]
  · simp only [neg_one_mul]
    set m : ℕ := 2 ^ k
    have hm : 0 < m := by positivity
    set rm : ℕ := 3 ^ J % m
    have hrm_lt : rm < m := Nat.mod_lt _ hm
    have hmod_neg : (-(3 ^ J : ℤ) % (m : ℤ)).toNat = (m - rm) % m := by
      have h3 : (3 ^ J : ℤ) % (m : ℤ) = (rm : ℤ) := by exact_mod_cast rfl
      by_cases h0 : rm = 0
      · have hdvd : (m : ℤ) ∣ (3 ^ J : ℤ) := Int.dvd_of_emod_eq_zero (by rw [h3, h0]; norm_num)
        have hneg : (-(3 ^ J : ℤ)) % (m : ℤ) = 0 := Int.emod_eq_zero_of_dvd (dvd_neg.mpr hdvd)
        simp [hneg, h0]
      · have hpos_lt : 0 < (3 ^ J : ℤ) % (m : ℤ) := by
          rw [h3]; exact_mod_cast Nat.pos_of_ne_zero h0
        have hneg : (-(3 ^ J : ℤ)) % (m : ℤ) = (m : ℤ) - (rm : ℤ) := by
          rw [Int.neg_emod, ite_eq_right (by omega), h3]
          simp
        rw [hneg, Nat.mod_eq_of_lt (by omega)]
        omega
    rw [hmod_neg, phiIntNat_mod, phiIntNat_mod]
    unfold phiIntNat
    by_cases h0 : rm = 0
    · have hm0 : (m - rm) % 2 ^ k = 0 := by change (m - rm) % m = 0; simp [h0]
      have hr0 : 3 ^ J % 2 ^ k = 0 := h0
      simp [hm0, hr0]
    · have h1 : (m - rm) % 2 ^ k = m - rm :=
        Nat.mod_eq_of_lt (by omega : m - rm < 2 ^ k)
      have h2 : 3 ^ J % 2 ^ k = rm := rfl
      rw [h1, h2]
      change (if 10 ^ 6 * min rm (m - rm) ≤ _ then _ else _) =
        (if 10 ^ 6 * min (m - rm) (m - (m - rm)) ≤ _ then _ else _)
      rw [show m - (m - rm) = rm by omega, min_comm]

end CollatzPosDens
