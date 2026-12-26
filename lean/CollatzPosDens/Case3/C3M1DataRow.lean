/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/
module

public import CollatzPosDens.Attr
public import CollatzPosDens.Case3.C3M1DataNode
public import CollatzPosDens.Case3.C3H17ValuesDataRow

/-!
# The rows of the M1 cost table

For `2 ≤ c ≤ 16`, `1 ≤ o ≤ c`, and `m = ± 3^J`:
* For `134` rows (`c ∉ {4, 5} ∨ o ≤ 4`), `c3M1HasJoint c o m` holds identically.
* For the single partial row `(5, 5)`, `c3M1HasJoint 5 5 (± 3^J) ↔ J % 8 ≠ 0`, since
  `3^8 ≡ 1 (mod 32)`. Replacing `g` by `10^8` when `J % 8 = 0` turns `min (u + adir) (u + ajo)`
  into `u + adir` (given `adir ≤ ajo`), matching `c3M1Table 5 5`.

Reuses `scanR`, `scan2R`, `scanMapR`, `scanZipR`, `rowQ`, `nextQ`, `splitR`, `rowU`, `rowWG`,
and the orbit rotation lemmas from `C3H17ValuesDataRow`.
-/

@[expose] public section

namespace CollatzPosDens

namespace C3M1Values

open Finset
open C3H17Values (natMin natMin_eq rangeMap zipR mapR zipR_eq mapR_eq length_rangeMap getD_rangeMap
  getD_zipR getD_mapR rowQ nextQ scanR scanOK scan2R scanMapR scanZipR scanOK_of_rowCheck
  scanMapR_eq scanZipR_eq splitR splitR_getD splitR_length rowU length_rowU rowU_getD
  rowWG rowWG_eq zipR_rangeMap_left zipR_rangeMap_right sum_take_eq_sum_getD scanR_fst scanR_snd
  scanR_thd scan2R_eq scanPairOK sum_range_add_of_periodic range_rotate_of_periodic
  seven_add_three_pow five_add_three_pow nine_pow_mul_eq_neg nine_pow_two_pow_fourteen
  uSegF uSegF_eq ceilDiv_cast ble_true)

/-! ### Masking `J % 8 = 0` for the partial row `(5, 5)` -/

/-- Replace entries at index `k` with `(i + k) % 8 = 0` by `10^8`. -/
def mask8R : ℕ → List ℕ → List ℕ
  | _, [] => []
  | i, x :: l => cond (Nat.beq i 0) 100000000 x :: mask8R (Nat.mod (Nat.add i 1) 8) l

theorem length_mask8R : ∀ (i : ℕ) (l : List ℕ), (mask8R i l).length = l.length
  | _, [] => rfl
  | i, _ :: l => by simp [mask8R, length_mask8R _ l]

theorem getD_mask8R : ∀ (i : ℕ) (l : List ℕ) (k : ℕ), i < 8 → k < l.length →
    (mask8R i l).getD k 0 = if (i + k) % 8 = 0 then 100000000 else l.getD k 0
  | _, [], _, _, hk => absurd hk (Nat.not_lt_zero _)
  | i, x :: l, 0, hi8, _ => by
    simp only [mask8R, List.getD_cons_zero, add_zero, Nat.mod_eq_of_lt hi8]
    by_cases hi0 : i = 0
    · simp [hi0]
    · simp [hi0]
  | i, x :: l, k + 1, _, hk => by
    change (mask8R ((i + 1) % 8) l).getD k 0 =
      if (i + (k + 1)) % 8 = 0 then 100000000 else l.getD k 0
    rw [getD_mask8R ((i + 1) % 8) l k (Nat.mod_lt _ (by norm_num)) (by simpa using hk)]
    have hmod : ((i + 1) % 8 + k) % 8 = (i + (k + 1)) % 8 := by omega
    rw [hmod]

theorem three_pow_eight_mod_32 : (3 : ℤ) ^ 8 % 32 = 1 := by decide +kernel

/-- For `σ ∈ {1, -1}`, `(σ * 3^J) % 32 ∈ {1, 31} ↔ J % 8 = 0`. -/
theorem mod32_mem_iff (J : ℕ) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) :
    ((σ * 3 ^ J) % 32 = 1 ∨ (σ * 3 ^ J) % 32 = 31) ↔ J % 8 = 0 := by
  have hq : ∀ q : ℕ, ((3 : ℤ) ^ 8) ^ q % 32 = 1 := by
    intro q
    induction q with
    | zero => norm_num
    | succ q ih =>
      rw [pow_succ, Int.mul_emod, ih, three_pow_eight_mod_32]
      norm_num
  have hpow : ∀ q : ℕ, (3 : ℤ) ^ (8 * q + J % 8) % 32 = (3 : ℤ) ^ (J % 8) % 32 := by
    intro q
    rw [pow_add, pow_mul, Int.mul_emod, hq q]
    simp
  have h3 : (3 : ℤ) ^ J % 32 = (3 : ℤ) ^ (J % 8) % 32 := by
    conv_lhs => rw [← Nat.div_add_mod J 8]
    exact hpow (J / 8)
  have hlt : J % 8 < 8 := Nat.mod_lt J (by norm_num)
  have h3_eq : ((3 : ℤ) ^ (J % 8) % 32 = 1 ∨ (3 : ℤ) ^ (J % 8) % 32 = 31) ↔ J % 8 = 0 := by
    generalize J % 8 = r at hlt ⊢
    interval_cases r <;> norm_num
  rcases hσ with rfl | rfl
  · rw [one_mul, h3]; exact h3_eq
  · rw [neg_one_mul, Int.neg_emod, h3]
    have hpos : 0 < (3 : ℤ) ^ (J % 8) % 32 := by
      generalize J % 8 = r at hlt ⊢
      interval_cases r <;> norm_num
    have hne : ¬ (32 : ℤ) ∣ (3 : ℤ) ^ J := by
      intro hd; have := Int.emod_eq_zero_of_dvd hd; rw [h3] at this; omega
    rw [ite_eq_right hne]
    simp only [show Int.natAbs (32 : ℤ) = 32 from rfl]
    generalize J % 8 = r at hlt h3_eq ⊢
    interval_cases r <;> norm_num

/-! ### The M1 table value at one point -/

/-- `rowW` for M1 (joint branch active everywhere except `(5, 5)` masked via `g = 10^8`). -/
def m1RowW (c pn pd adir ajo u g : ℕ) : ℕ :=
  if c < 3 then
    natMin (Nat.mul (natMin 100000000
      (Nat.add (Nat.div (Nat.sub (Nat.add (Nat.mul u g) 100000000) 1) 100000000) ajo)) pd)
      (Nat.mul 100000000 pn)
  else
    rowWG pn pd adir ajo u g

theorem c3M1Table_eq_m1RowW {c o : ℕ} (hc2 : 2 ≤ c) (hc : c ≤ 16) (m : ℤ)
    {u g pn pd adir ajo : ℕ}
    (hu : (u : ℚ) = 10 ^ 8 * c3H17CapUp c ((m : ℚ) / 2 ^ (o : ℤ)))
    (hg : (g : ℚ) = 10 ^ 8 * (if c3M1HasJoint c o m then c3M1Node o (9 * m) else 1))
    (hpd : 0 < pd)
    (hp : 3 ≤ c → (pn : ℚ) / pd = 1 - c3NarrowDeficit c o) (hp2 : c < 3 → pn = pd)
    (hadir : ⌈(10 ^ 8 : ℚ) * ((10 ^ 6 : ℚ)⁻¹ * (trLipConst c * 2 ^ (-(o : ℤ))))⌉ = adir)
    (hajo : ⌈(10 ^ 8 : ℚ) * ((10 ^ 6 : ℚ)⁻¹ * (trLipConst c * 2 ^ (-(o : ℤ)) +
      9 * c3M1Lip o))⌉ = ajo)
    (hdir_le : adir ≤ ajo) :
    c3M1Table c o m = (m1RowW c pn pd adir ajo u g : ℚ) / (10 ^ 8 * pd) := by
  have hU : c3H17CapUp c ((m : ℚ) / 2 ^ (o : ℤ)) = (u : ℚ) / 10 ^ 8 := by rw [hu]; ring
  have hpd' : (0 : ℚ) < pd := by exact_mod_cast hpd
  have h8 : (0 : ℚ) < 10 ^ 8 := by norm_num
  have hceil : ∀ g' : ℕ, (⌈(10 ^ 8 : ℚ) * ((u : ℚ) / 10 ^ 8 * ((g' : ℚ) / 10 ^ 8))⌉ : ℚ) =
      (((u * g' + 10 ^ 8 - 1) / 10 ^ 8 : ℕ) : ℚ) := fun g' => by
    rw [show (10 ^ 8 : ℚ) * ((u : ℚ) / 10 ^ 8 * ((g' : ℚ) / 10 ^ 8)) =
        ((u * g' : ℕ) : ℚ) / ((10 ^ 8 : ℕ) : ℚ) by push_cast; field_simp; ring,
      Rat.ceil_natCast_div_natCast, ← ceilDiv_cast _ _ (by norm_num)]
    push_cast; rfl
  have hrhs : ∀ V : ℕ, ((min (V * pd) (100000000 * pn) : ℕ) : ℚ) / (10 ^ 8 * pd) =
      min ((V : ℚ) / 10 ^ 8) ((pn : ℚ) / pd) := fun V => by
    push_cast; rw [← min_div_div_right (by positivity)]
    congr 1 <;> (field_simp; try ring)
  unfold c3M1Table m1RowW
  rw [hU, hadir, hajo]
  by_cases hc3 : 3 ≤ c
  · have hc3' : (3 : ℤ) ≤ c := by exact_mod_cast hc3
    rw [ite_eq_left hc3', ite_eq_right (by omega : ¬ c < 3), ← hp hc3]
    simp only [rowWG, Nat.mul_eq, Nat.add_eq, Nat.sub_eq]
    have hmin_eq : ∀ a b : ℕ, a - (a - b) = min a b := fun a b => by omega
    rw [hmin_eq, hmin_eq, hmin_eq, hrhs]
    have hA : ((u + adir : ℕ) : ℚ) / 10 ^ 8 = (u : ℚ) / 10 ^ 8 + (adir : ℚ) / 10 ^ 8 := by
      push_cast; ring
    have hB : ((((u * g + 100000000 - 1).div 100000000 + ajo : ℕ) : ℚ) / 10 ^ 8) =
        (((u * g + 10 ^ 8 - 1) / 10 ^ 8 : ℕ) : ℚ) / 10 ^ 8 + (ajo : ℚ) / 10 ^ 8 := by
      rw [← add_div]; push_cast; rfl
    have hm : ∀ X Y : ℕ, ((min 100000000 (min X Y) : ℕ) : ℚ) / 10 ^ 8 =
        min 1 (min ((X : ℚ) / 10 ^ 8) ((Y : ℚ) / 10 ^ 8)) := fun X Y => by
      push_cast; rw [← min_div_div_right h8.le, ← min_div_div_right h8.le]; norm_num
    rw [hm, hA, hB]
    by_cases hj : c3M1HasJoint c o m
    · rw [ite_eq_left hj] at hg ⊢
      have hG : c3M1Node o (9 * m) = (g : ℚ) / 10 ^ 8 := by rw [hg]; ring
      rw [hG, hceil g]
      push_cast
      simp only [min_comm, min_left_comm]
    · rw [ite_eq_right hj] at hg ⊢
      have hg1 : g = 10 ^ 8 := by
        have : (g : ℚ) = (10 ^ 8 : ℕ) := by rw [hg]; norm_num
        exact_mod_cast this
      rw [hg1, show (u * 10 ^ 8 + 10 ^ 8 - 1) / 10 ^ 8 = u by
        exact Nat.div_eq_of_lt_le (by ring_nf; omega) (by ring_nf; omega)]
      have hdir_leR : (adir : ℚ) / 10 ^ 8 ≤ (ajo : ℚ) / 10 ^ 8 :=
        div_le_div_of_nonneg_right (by exact_mod_cast hdir_le) h8.le
      push_cast
      rw [min_eq_left (by linarith : (u : ℚ) / 10 ^ 8 + (adir : ℚ) / 10 ^ 8 ≤
        (u : ℚ) / 10 ^ 8 + (ajo : ℚ) / 10 ^ 8)]
      simp only [min_comm, min_left_comm, ← min_assoc, min_self]
  · have hj : c3M1HasJoint c o m := Or.inl (by
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
    rw [ite_eq_right (by omega : ¬ (3 : ℤ) ≤ c), ite_eq_left (by omega : c < 3), ite_eq_left hj]
    rw [ite_eq_left hj] at hg
    have hG : c3M1Node o (9 * m) = (g : ℚ) / 10 ^ 8 := by rw [hg]; ring
    rw [hG, hceil g]
    simp only [natMin_eq, Nat.mul_eq, Nat.add_eq, Nat.sub_eq]
    rw [hrhs, hp2 (by omega)]
    have hpd1 : (pd : ℚ) / pd = 1 := div_self hpd'.ne'
    push_cast
    rw [hpd1, ← min_div_div_right h8.le, add_div]
    norm_num [show (u * g + 99999999).div 100000000 = (u * g + 99999999) / 100000000 from rfl]

/-! ### The M1 row sequences -/

noncomputable def m1RowG (c o : ℕ) : List ℕ :=
  if c == 5 && o == 5 then mask8R 0 (m1NodeSeg 5 2 32768)
  else if o ≤ 14 then m1NodeSeg o 2 32768
  else rangeMap (fun _ => 100000000) 32768

theorem length_m1RowG (c o : ℕ) : (m1RowG c o).length = 32768 := by
  unfold m1RowG
  split_ifs
  · rw [length_mask8R, length_m1NodeSeg]
  · exact length_m1NodeSeg _ _ _
  · exact length_rangeMap _ _

theorem m1RowG_getD {c o : ℕ} (hc2 : 2 ≤ c) (hc : c ≤ 16) (ho1 : 1 ≤ o) (hoc : o ≤ c)
    (hnode : o ≤ 14 → ∀ (J : ℕ) (σ : ℤ), (σ = 1 ∨ σ = -1) →
      (m1NodeVal o (J % 2 ^ 15) : ℚ) = 10 ^ 8 * c3M1Node o (σ * 3 ^ J))
    (J : ℕ) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) :
    ((m1RowG c o).getD (J % 2 ^ 15) 0 : ℚ) =
      10 ^ 8 * (if c3M1HasJoint c o (σ * 3 ^ J) then c3M1Node o (9 * (σ * 3 ^ J)) else 1) := by
  have hj : J % 2 ^ 15 < 32768 := Nat.mod_lt _ (by norm_num)
  unfold m1RowG
  by_cases h55 : c = 5 ∧ o = 5
  · obtain ⟨rfl, rfl⟩ := h55
    simp only [beq_self_eq_true, Bool.and_self, ite_true]
    rw [getD_mask8R 0 _ _ (by norm_num) (by rw [length_m1NodeSeg]; exact hj), zero_add]
    have hmod8 : (J % 2 ^ 15) % 8 = J % 8 :=
      Nat.mod_mod_of_dvd J (by norm_num : 8 ∣ 2 ^ 15)
    rw [hmod8]
    by_cases hj8 : J % 8 = 0
    · have hnj : ¬ c3M1HasJoint (5 : ℕ) (5 : ℕ) (σ * 3 ^ J) := by
        simp only [c3M1HasJoint, Nat.cast_ofNat, Finset.mem_insert, Finset.mem_singleton, not_or]
        have hm := (mod32_mem_iff J hσ).mpr hj8
        refine ⟨by norm_num, by norm_num, ?_⟩
        rcases hm with h | h <;> simp [h]
      rw [ite_eq_left hj8, ite_eq_right hnj]; norm_num
    · have hjj : c3M1HasJoint (5 : ℕ) (5 : ℕ) (σ * 3 ^ J) := by
        right; right; refine ⟨rfl, rfl, ?_, ?_⟩
        · intro h1; exact hj8 ((mod32_mem_iff J hσ).mp (Or.inl h1))
        · intro h31; exact hj8 ((mod32_mem_iff J hσ).mp (Or.inr h31))
      rw [ite_eq_right hj8, ite_eq_left hjj, m1NodeSeg_getD (by norm_num) hj,
        show (2 + J % 2 ^ 15) % 2 ^ 15 = (J + 2) % 2 ^ 15 by omega,
        hnode (by norm_num) (J + 2) σ hσ, pow_add]
      ring_nf
  · have hb : (c == 5 && o == 5) = false := by
      simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]; omega
    have hjj : c3M1HasJoint c o (σ * 3 ^ J) := by
      by_cases h45 : c = 4 ∨ c = 5
      · by_cases ho4 : o ≤ 4
        · exact Or.inr (Or.inl (by omega))
        · exfalso; rcases h45 with rfl | rfl <;> omega
      · left; simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    rw [hb, ite_eq_right Bool.false_ne_true, ite_eq_left hjj]
    split_ifs with ho
    · rw [m1NodeSeg_getD (by norm_num) hj,
        show (2 + J % 2 ^ 15) % 2 ^ 15 = (J + 2) % 2 ^ 15 by omega,
        hnode ho (J + 2) σ hσ, pow_add]
      ring_nf
    · rw [getD_rangeMap _ hj, c3M1Node_of_le (by omega)]; norm_num

noncomputable def m1RowList (c o pn pd adir ajo : ℕ) : List ℕ :=
  zipR (m1RowW c pn pd adir ajo) (rowU c o) (m1RowG c o)

theorem length_m1RowList (c o pn pd adir ajo : ℕ) :
    (m1RowList c o pn pd adir ajo).length = 32768 := by
  rw [m1RowList, zipR_eq, List.length_zipWith, length_rowU c o, length_m1RowG c o, min_self]

theorem c3M1Table_eq_m1RowList {c o : ℕ} (hc2 : 2 ≤ c) (hc : c ≤ 16) (ho1 : 1 ≤ o) (hoc : o ≤ c)
    {pn pd adir ajo : ℕ} (hpd : 0 < pd)
    (hp : 3 ≤ c → (pn : ℚ) / pd = 1 - c3NarrowDeficit c o) (hp2 : c < 3 → pn = pd)
    (hadir : ⌈(10 ^ 8 : ℚ) * ((10 ^ 6 : ℚ)⁻¹ * (trLipConst c * 2 ^ (-(o : ℤ))))⌉ = adir)
    (hajo : ⌈(10 ^ 8 : ℚ) * ((10 ^ 6 : ℚ)⁻¹ * (trLipConst c * 2 ^ (-(o : ℤ)) +
      9 * c3M1Lip o))⌉ = ajo)
    (hdir_le : adir ≤ ajo)
    (hnode : o ≤ 14 → ∀ (J : ℕ) (σ : ℤ), (σ = 1 ∨ σ = -1) →
      (m1NodeVal o (J % 2 ^ 15) : ℚ) = 10 ^ 8 * c3M1Node o (σ * 3 ^ J))
    (J : ℕ) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) :
    c3M1Table c o (σ * 3 ^ J) =
      ((m1RowList c o pn pd adir ajo).getD (J % 2 ^ 15) 0 : ℚ) / (10 ^ 8 * pd) := by
  have hj : J % 2 ^ 15 < 32768 := Nat.mod_lt _ (by norm_num)
  rw [m1RowList, getD_zipR (by rw [length_rowU c o]; exact hj)
    (by rw [length_m1RowG c o]; exact hj)]
  exact c3M1Table_eq_m1RowW hc2 hc _ (rowU_getD hc2 hc ho1 hoc J hσ)
    (m1RowG_getD hc2 hc ho1 hoc hnode J hσ) hpd hp hp2 hadir hajo hdir_le

/-! ### Orbit mean/range and row check -/

private theorem m1MeanRange_of_scanOK {c o s : ℤ} {l : List ℕ} (hl : l.length = 2 ^ 14) {D : ℚ}
    (hD : 0 < D) (hct : ∀ k < 2 ^ 14, c3M1Table c o (9 ^ k * s) = (l.getD k 0 : ℚ) / D)
    {T M m : ℕ} (h : scanOK T M m l = true) :
    c3M1Mean c o s = (T : ℚ) / (2 ^ 14 * D) ∧
      c3M1Range c o s = ((M : ℚ) - m) / (2 ^ 14 * D) := by
  simp only [scanOK, Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨hT, hM⟩, hm⟩ := h
  rw [scanR_fst, zero_add] at hT
  have hsum : ∑ k ∈ range (2 ^ 14), c3M1Table c o (9 ^ k * s) = (T : ℚ) / D := by
    rw [sum_congr rfl fun k hk => hct k (mem_range.1 hk), ← sum_div, ← hT, ← hl, ← Nat.cast_sum,
      ← sum_take_eq_sum_getD l _ le_rfl, List.take_length]
  have hmean : c3M1Mean c o s = (T : ℚ) / (2 ^ 14 * D) := by rw [c3M1Mean, hsum]; field_simp
  refine ⟨hmean, ?_⟩
  have hD' := hD.ne'
  have hcs : ∀ k ≤ 2 ^ 14, c3M1CentredSum c o s k =
      ((rowQ T (l.take k).sum k : ℚ) - 2 ^ 14 * T) / (2 ^ 14 * D) := by
    intro k hk
    have hk' : k ≤ 16384 := hk
    rw [c3M1CentredSum, sum_sub_distrib, sum_congr rfl fun j hj => hct j (by
      have := mem_range.1 hj; omega), ← sum_div, sum_const, card_range, hmean,
      sum_take_eq_sum_getD l k (by omega), rowQ]
    push_cast [Nat.cast_sub hk']
    field_simp; ring_nf
    rw [mul_comm D, mul_assoc, mul_assoc, ← mul_assoc D, mul_inv_cancel₀ hD', one_mul]
  have hq0 : rowQ T 0 0 = 16384 * T := by simp [rowQ]
  obtain ⟨hM1, hM2, hM3⟩ := scanR_snd T l 0 (16384 * T) (16384 * T) 0 (by rw [hl]; norm_num)
  obtain ⟨hm1, hm2, hm3⟩ := scanR_thd T l 0 (16384 * T) (16384 * T) 0 (by rw [hl]; norm_num)
  rw [hq0] at hM1 hM2 hM3 hm1 hm2 hm3
  rw [hM] at hM1 hM2 hM3
  rw [hm] at hm1 hm2 hm3
  simp only [zero_add] at hM2 hM3 hm2 hm3
  have hle : ∀ k ≤ 2 ^ 14, rowQ T (l.take k).sum k ≤ M := fun k hk => by
    rcases k with _ | k
    · simpa [hq0] using hM1
    · exact hM2 _ (by omega) (by omega)
  have hge : ∀ k ≤ 2 ^ 14, m ≤ rowQ T (l.take k).sum k := fun k hk => by
    rcases k with _ | k
    · simpa [hq0] using hm1
    · exact hm2 _ (by omega) (by omega)
  have hMa : ∃ k ≤ 2 ^ 14, rowQ T (l.take k).sum k = M := by
    rcases hM3 with h | ⟨j, -, hj, h⟩
    · exact ⟨0, by norm_num, by simp [hq0, h]⟩
    · exact ⟨j, by omega, h.symm⟩
  have hma : ∃ k ≤ 2 ^ 14, rowQ T (l.take k).sum k = m := by
    rcases hm3 with h | ⟨j, -, hj, h⟩
    · exact ⟨0, by norm_num, by simp [hq0, h]⟩
    · exact ⟨j, by omega, h.symm⟩
  have hD2 : (0 : ℚ) < 2 ^ 14 * D := by positivity
  have hsup : (range (2 ^ 14 + 1)).sup' nonempty_range_add_one (c3M1CentredSum c o s) =
      ((M : ℚ) - 2 ^ 14 * T) / (2 ^ 14 * D) := by
    refine le_antisymm (sup'_le _ _ fun k hk => ?_) ?_
    · have hk' : k ≤ 2 ^ 14 := by have := mem_range.1 hk; omega
      rw [hcs k hk']; have : (rowQ T (l.take k).sum k : ℚ) ≤ M := by exact_mod_cast hle k hk'
      gcongr
    · obtain ⟨k, hk, hkM⟩ := hMa
      rw [← hkM, ← hcs k hk]; exact le_sup' _ (mem_range.2 (by omega))
  have hinf : (range (2 ^ 14 + 1)).inf' nonempty_range_add_one (c3M1CentredSum c o s) =
      ((m : ℚ) - 2 ^ 14 * T) / (2 ^ 14 * D) := by
    refine le_antisymm ?_ (le_inf' _ _ fun k hk => ?_)
    · obtain ⟨k, hk, hkm⟩ := hma
      rw [← hkm, ← hcs k hk]; exact inf'_le _ (mem_range.2 (by omega))
    · have hk' : k ≤ 2 ^ 14 := by have := mem_range.1 hk; omega
      rw [hcs k hk']; have : (m : ℚ) ≤ rowQ T (l.take k).sum k := by exact_mod_cast hge k hk'
      gcongr
  rw [c3M1Range, hsup, hinf]; ring

private theorem m1MeanRange_rotate {c o s s' : ℤ} (r : ℕ)
    (hper : ∀ k, c3M1Table c o (9 ^ (k + 2 ^ 14) * s) = c3M1Table c o (9 ^ k * s))
    (hrot : ∀ k, c3M1Table c o (9 ^ k * s') = c3M1Table c o (9 ^ (k + r) * s)) :
    c3M1Mean c o s' = c3M1Mean c o s ∧ c3M1Range c o s' = c3M1Range c o s := by
  obtain ⟨x, hx⟩ : ∃ x : ℕ → ℚ, ∀ k, c3M1Table c o (9 ^ k * s) = x k := ⟨_, fun _ => rfl⟩
  have hxp : ∀ k, x (k + 2 ^ 14) = x k := fun k => by rw [← hx, ← hx, hper]
  have hx' : ∀ k, c3M1Table c o (9 ^ k * s') = x (k + r) := fun k => by rw [hrot, hx]
  have hmean : c3M1Mean c o s' = c3M1Mean c o s := by
    unfold c3M1Mean; simp only [hx, hx']; rw [sum_range_add_of_periodic hxp r]
  refine ⟨hmean, ?_⟩
  have h0 := c3M1CentredSum_two_pow_fourteen c o s
  unfold c3M1CentredSum at h0; simp only [hx] at h0
  have key := range_rotate_of_periodic (by norm_num) hxp (c3M1Mean c o s) h0 r
  unfold c3M1Range c3M1CentredSum; rw [hmean]; simp only [hx, hx']; exact key

noncomputable def m1RowCheck (c o pn pd adir ajo T1 M1 m1 T3 M3 m3 : ℕ) : Bool :=
  scan2R T1 M1 m1 T3 M3 m3 (m1RowList c o pn pd adir ajo) false 0 (16384 * T1) (16384 * T1)
    (16384 * T1) 0 (16384 * T3) (16384 * T3) (16384 * T3)

theorem m1RowSpec_of_rowCheck {c o : ℕ} (hc2 : 2 ≤ c) (hc : c ≤ 16) (ho1 : 1 ≤ o) (hoc : o ≤ c)
    {pn pd adir ajo : ℕ} (hpd : 0 < pd)
    (hp : 3 ≤ c → (pn : ℚ) / pd = 1 - c3NarrowDeficit c o) (hp2 : c < 3 → pn = pd)
    (hadir : ⌈(10 ^ 8 : ℚ) * ((10 ^ 6 : ℚ)⁻¹ * (trLipConst c * 2 ^ (-(o : ℤ))))⌉ = adir)
    (hajo : ⌈(10 ^ 8 : ℚ) * ((10 ^ 6 : ℚ)⁻¹ * (trLipConst c * 2 ^ (-(o : ℤ)) +
      9 * c3M1Lip o))⌉ = ajo)
    (hdir_le : adir ≤ ajo)
    (hnode : o ≤ 14 → ∀ (J : ℕ) (σ : ℤ), (σ = 1 ∨ σ = -1) →
      (m1NodeVal o (J % 2 ^ 15) : ℚ) = 10 ^ 8 * c3M1Node o (σ * 3 ^ J))
    {T1 M1 m1 T3 M3 m3 : ℕ} (h : m1RowCheck c o pn pd adir ajo T1 M1 m1 T3 M3 m3 = true) :
    (c3M1Mean c o 1 = (T1 : ℚ) / (2 ^ 14 * (10 ^ 8 * pd)) ∧
      c3M1Range c o 1 = ((M1 : ℚ) - m1) / (2 ^ 14 * (10 ^ 8 * pd))) ∧
    (c3M1Mean c o 3 = (T3 : ℚ) / (2 ^ 14 * (10 ^ 8 * pd)) ∧
      c3M1Range c o 3 = ((M3 : ℚ) - m3) / (2 ^ 14 * (10 ^ 8 * pd))) ∧
    (c3M1Mean c o 5 = (T3 : ℚ) / (2 ^ 14 * (10 ^ 8 * pd)) ∧
      c3M1Range c o 5 = ((M3 : ℚ) - m3) / (2 ^ 14 * (10 ^ 8 * pd))) ∧
    (c3M1Mean c o 7 = (T1 : ℚ) / (2 ^ 14 * (10 ^ 8 * pd)) ∧
      c3M1Range c o 7 = ((M1 : ℚ) - m1) / (2 ^ 14 * (10 ^ 8 * pd))) := by
  have hsc : scanOK T1 M1 m1 (splitR (m1RowList c o pn pd adir ajo)).1 = true ∧
      scanOK T3 M3 m3 (splitR (m1RowList c o pn pd adir ajo)).2 = true := by
    rw [m1RowCheck, (scan2R_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).1] at h
    simp only [scanPairOK, Bool.and_eq_true] at h
    simp only [scanOK, Bool.and_eq_true]; tauto
  set W := m1RowList c o pn pd adir ajo with hW
  have hWl : W.length = 32768 := length_m1RowList c o pn pd adir ajo
  have hEl : (splitR W).1.length = 2 ^ 14 := by rw [(splitR_length W).1, hWl]; norm_num
  have hOl : (splitR W).2.length = 2 ^ 14 := by rw [(splitR_length W).2, hWl]; norm_num
  have hD : (0 : ℚ) < 10 ^ 8 * pd := by positivity
  have hrow := fun (J : ℕ) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) =>
    c3M1Table_eq_m1RowList (pn := pn) (pd := pd) (adir := adir) (ajo := ajo)
      hc2 hc ho1 hoc hpd hp hp2 hadir hajo hdir_le hnode J hσ
  have hs1 : ∀ k : ℕ, (9 : ℤ) ^ k * 1 = 1 * 3 ^ (2 * k) := fun k => by rw [pow_mul]; norm_num
  have hs3 : ∀ k : ℕ, (9 : ℤ) ^ k * 3 = 1 * 3 ^ (2 * k + 1) := fun k => by
    rw [pow_succ, pow_mul]; norm_num
  have R1 := m1MeanRange_of_scanOK hEl hD (fun k hk => by
    rw [hs1, hrow (2 * k) (Or.inl rfl), (splitR_getD W k).1, Nat.mod_eq_of_lt (by omega)]) hsc.1
  have R3 := m1MeanRange_of_scanOK hOl hD (fun k hk => by
    rw [hs3, hrow (2 * k + 1) (Or.inl rfl), (splitR_getD W k).2, Nat.mod_eq_of_lt (by omega)]) hsc.2
  have hper : ∀ (s : ℤ) (k : ℕ),
      c3M1Table c o (9 ^ (k + 2 ^ 14) * s) = c3M1Table c o (9 ^ k * s) := fun s k => by
    obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero nine_pow_two_pow_fourteen
    have hsplit : (9 : ℤ) ^ (k + 2 ^ 14) * s = 9 ^ k * s + (9 ^ k * s * q) * 2 ^ 17 := by
      rw [pow_add]
      generalize (9 : ℤ) ^ 2 ^ 14 = Q at hq ⊢
      linear_combination (9 : ℤ) ^ k * s * hq
    rw [hsplit, c3M1Table_add_mul_two_pow _ (by omega)]
  have R5 := m1MeanRange_rotate (s := 3) (s' := 5) 7813 (hper 3) (fun k => by
    obtain ⟨q, hq⟩ := nine_pow_mul_eq_neg five_add_three_pow k
    rw [hq, c3M1Table_add_mul_two_pow _ (by omega), hrow (2 * k + 15627) (Or.inr rfl), hs3,
      hrow _ (Or.inl rfl), show (2 * k + 15627) % 2 ^ 15 = (2 * (k + 7813) + 1) % 2 ^ 15 by omega])
  have R7 := m1MeanRange_rotate (s := 1) (s' := 7) 599 (hper 1) (fun k => by
    obtain ⟨q, hq⟩ := nine_pow_mul_eq_neg seven_add_three_pow k
    rw [hq, c3M1Table_add_mul_two_pow _ (by omega), hrow (2 * k + 1198) (Or.inr rfl), hs1,
      hrow _ (Or.inl rfl), show (2 * k + 1198) % 2 ^ 15 = 2 * (k + 599) % 2 ^ 15 by omega])
  refine ⟨R1, R3, ?_, ?_⟩
  · rw [R5.1, R5.2]; exact R3
  · rw [R7.1, R7.2]; exact R1

/-! ### One-pass row check -/

theorem m1RowW_eq_rowWG {c : ℕ} (hc3 : 3 ≤ c) : m1RowW c = rowWG := by
  funext pn pd adir ajo u g
  simp only [m1RowW, ite_eq_right (by omega : ¬ c < 3)]

noncomputable def m1RowCheckF (c o pn pd adir ajo T1 M1 m1 T3 M3 m3 : ℕ) : Bool :=
  if c < 3 then
    scanMapR (m1RowW c pn pd adir ajo 100000000) T1 M1 m1 T3 M3 m3 (m1RowG c o) false
      0 (16384 * T1) (16384 * T1) (16384 * T1) 0 (16384 * T3) (16384 * T3) (16384 * T3)
  else if 15 ≤ o then
    scanMapR (fun u => rowWG pn pd adir ajo u 100000000) T1 M1 m1 T3 M3 m3
      (uSegF c (17 - o) 0 32768) false
      0 (16384 * T1) (16384 * T1) (16384 * T1) 0 (16384 * T3) (16384 * T3) (16384 * T3)
  else
    scanZipR (rowWG pn pd adir ajo) T1 M1 m1 T3 M3 m3 (uSegF c (17 - o) 0 32768) (m1RowG c o) false
      0 (16384 * T1) (16384 * T1) (16384 * T1) 0 (16384 * T3) (16384 * T3) (16384 * T3)

theorem m1RowCheckF_eq (c o pn pd adir ajo T1 M1 m1 T3 M3 m3 : ℕ) :
    m1RowCheckF c o pn pd adir ajo T1 M1 m1 T3 M3 m3 =
      m1RowCheck c o pn pd adir ajo T1 M1 m1 T3 M3 m3 := by
  have hU3 : 3 ≤ c → rowU c o = uSegF c (17 - o) 0 32768 := fun h => by
    rw [rowU, ite_eq_left h, uSegF_eq]
  unfold m1RowCheckF m1RowCheck m1RowList
  by_cases hc : c < 3
  · rw [ite_eq_left hc, scanMapR_eq, show rowU c o = rangeMap (fun _ => 100000000) 32768 by
      rw [rowU, ite_eq_right (by omega)], zipR_rangeMap_left _ _ (length_m1RowG c o)]
  rw [ite_eq_right hc, hU3 (by omega), m1RowW_eq_rowWG (by omega)]
  by_cases ho : 15 ≤ o
  · have h55 : (c == 5 && o == 5) = false := by
      simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]; omega
    rw [ite_eq_left ho, scanMapR_eq, show m1RowG c o = rangeMap (fun _ => 100000000) 32768 by
      unfold m1RowG; rw [h55, ite_eq_right Bool.false_ne_true, ite_eq_right (by omega)],
      zipR_rangeMap_right _ _ (by rw [← hU3 (by omega)]; exact length_rowU c o)]
  · rw [ite_eq_right ho, scanZipR_eq]

theorem m1RowCheck_of_rowCheckF {c o pn pd adir ajo T1 M1 m1 T3 M3 m3 : ℕ}
    (h : m1RowCheckF c o pn pd adir ajo T1 M1 m1 T3 M3 m3 = true) :
    m1RowCheck c o pn pd adir ajo T1 M1 m1 T3 M3 m3 = true := by
  rwa [← m1RowCheckF_eq]

end C3M1Values

end CollatzPosDens
