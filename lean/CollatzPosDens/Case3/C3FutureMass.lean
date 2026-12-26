/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/
module

public import CollatzPosDens.Attr
public import CollatzPosDens.Case3.C3CrossingMass
public import CollatzPosDens.Case3.C3CrossingPartition
public import CollatzPosDens.Case3.C3CycRow
public import CollatzPosDens.Case3.C3M1Bridge
public import CollatzPosDens.Case3.C3M1Values
public import CollatzPosDens.Case3.C3H17TablePeriod
public import CollatzPosDens.Case3.C3H17TableRange
public import CollatzPosDens.Case3.C3H17Values
public import CollatzPosDens.Case3.C3InitialMass
public import CollatzPosDens.Case3.C3NineOrbit
public import CollatzPosDens.Case3.C3NineValuation
public import CollatzPosDens.Case3.C3PaidPassage
public import CollatzPosDens.Case3.C3RowTailExp
public import CollatzPosDens.StoppingTrace.TrPassageDeficit
public import CollatzPosDens.Transfer.S02StageRate

/-!
# Future passage mass with the white-bridge discount

The first raw crossing sets carry the passage weights. For eight low closing rows the
crossing endpoint is white, so the next block contributes an additional discount to the
passage's terminal bridge. For the other rows the bridge mass is at most one.

The deficit from each row is bounded by its orbit mean, its centred partial-sum range, and
the late tail of the renewal row. The weighted deficit gives a bound for the entry kernel
through its passage and bridge decomposition.
-/

open scoped ENNReal

@[expose] public section

namespace CollatzPosDens

open Finset

/-- **The deficit of one row, with the range term.** Let `ω ≥ 680`, `o ≤ 17`,
`ω - 127 ≤ l ≤ ω`, and let `M₀`, `s` be integers with `s` odd and `M₀ ≡ s (mod 8)`. Then, with
`g = ⌊9ω/32⌋`,
`∑_{r=1}^{g} 𝖱(r - 1, l)(1 - ct_{c,o}(9^r M₀)) ≥
(1 - μʰ_{c,o,s})/4 - rg_{c,o,s}/√(2(3l - 1)) - e^{-2ω/289}`. -/
private theorem sub_le_sum_rawMass_mul_one_sub_of_tail {ω : ℕ} (hω : 680 ≤ ω)
    (table : ℤ → ℚ) (h0 : ∀ m, 0 ≤ table m)
    (hcongr : ∀ {x y}, x ≡ y [ZMOD 2 ^ 17] → table x = table y)
    (hperiod : ∀ k : ℕ, ∀ x : ℤ, table (9 ^ (k + 2 ^ 14) * x) = table (9 ^ k * x))
    (mean rangeBound : ℤ → ℚ)
    (hmean : ∀ s, 2 ^ 14 * mean s = ∑ k ∈ range (2 ^ 14), table (9 ^ k * s))
    (hcentred : ∀ s {k l : ℕ}, k ≤ 2 ^ 14 → l ≤ 2 ^ 14 →
      (∑ j ∈ range k, (table (9 ^ j * s) - mean s)) -
        (∑ j ∈ range l, (table (9 ^ j * s) - mean s)) ≤ rangeBound s)
    {l : ℤ} (hl : (ω : ℤ) - 127 ≤ l) (hlω : l ≤ ω) {M₀ s : ℤ} (hs : Odd s)
    (hMs : M₀ ≡ s [ZMOD 8]) :
    ((1 - mean s : ℚ) : ℝ) / 4 - (rangeBound s : ℝ) / √(2 * (3 * (l : ℝ) - 1)) -
        Real.exp (-(2 * (ω : ℝ) / 289)) ≤
      ∑ r ∈ Icc 1 (9 * ω / 32),
        rawMass (r - 1) l * (1 - (table (9 ^ r * M₀) : ℝ)) := by
  set f : ℕ → ℝ := fun r ↦ 1 - (table (9 ^ r * M₀) : ℝ) with hf
  have hf1 : ∀ r, f r ≤ 1 := fun r ↦ by
    simp only [hf, sub_le_self_iff]
    exact_mod_cast h0 (9 ^ r * M₀)
  -- the orbit of `s` and the shift `a`
  have hM₀ : Odd M₀ := by
    have h := hMs
    rw [Int.ModEq] at h
    obtain ⟨k, hk⟩ := hs
    rw [Int.odd_iff]
    omega
  obtain ⟨a, -, ha⟩ := exists_nine_pow_mul_modEq hM₀ hs hMs
  set h : ℕ → ℝ := fun k ↦ 1 - (table (9 ^ k * s) : ℝ) with hh
  have hshift : ∀ r, f r = h (r + a) := fun r ↦ by
    simp only [hf, hh]
    rw [hcongr (y := 9 ^ (r + a) * s)
      (by rw [pow_add, mul_assoc]; exact ha.mul_left _)]
  have hper : ∀ k, h (k + 2 ^ 14) = h k := fun k ↦ by
    simp only [hh, hperiod]
  set μ : ℝ := ((1 - mean s : ℚ) : ℝ) with hμdef
  have hμ : μ = (1 / ((2 ^ 14 : ℕ) : ℝ)) * ∑ k ∈ range (2 ^ 14), h k := by
    have hmul := hmean s
    simp only [hh, hμdef, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]
    rw [← Rat.cast_sum, ← hmul]
    push_cast
    ring
  -- the centred partial sums of `h` are the negatives of those of the cost table
  set F : ℕ → ℝ := fun k ↦ ∑ j ∈ range k, (h j - μ) with hF
  have hFP : ∀ k, F k = -((∑ j ∈ range k, (table (9 ^ j * s) - mean s) : ℚ) : ℝ) := fun k ↦ by
    simp only [hF, hh, hμdef]
    push_cast
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun j _ ↦ by ring
  set D : ℝ := (range (2 ^ 14 + 1)).sup' nonempty_range_add_one F -
    (range (2 ^ 14 + 1)).inf' nonempty_range_add_one F with hD
  have hDrg : D ≤ (rangeBound s : ℝ) := by
    obtain ⟨k, hk, hkeq⟩ := exists_mem_eq_sup' nonempty_range_add_one F
    obtain ⟨m, hm, hmeq⟩ := exists_mem_eq_inf' nonempty_range_add_one F
    rw [hD, hkeq, hmeq, hFP, hFP]
    have := hcentred s (k := m) (l := k)
      (Nat.lt_succ_iff.1 (mem_range.1 hm)) (Nat.lt_succ_iff.1 (mem_range.1 hk))
    have hc : (((∑ j ∈ range m, (table (9 ^ j * s) - mean s)) -
        (∑ j ∈ range k, (table (9 ^ j * s) - mean s)) : ℚ) : ℝ) ≤
        (rangeBound s : ℝ) := by exact_mod_cast this
    rw [Rat.cast_sub] at hc
    linarith
  -- the periodic cost against the row `l`
  obtain ⟨L, hL⟩ : ∃ L : ℕ, (L : ℤ) = l := ⟨l.toNat, Int.toNat_of_nonneg (by omega)⟩
  subst hL
  have hL2 : 2 ≤ L := by omega
  obtain ⟨-, hcyc⟩ := tsum_rawMass_mul_periodic_ge hL2 (L := 2 ^ 14) (by norm_num) a hper hμ hD
  have hcastL : ((L : ℤ) : ℝ) = (L : ℝ) := Int.cast_natCast L
  rw [hcastL]
  have hsq : 0 ≤ √(2 * (3 * (L : ℝ) - 1)) := Real.sqrt_nonneg _
  have hDdiv : D / √(2 * (3 * (L : ℝ) - 1)) ≤
      (rangeBound s : ℝ) / √(2 * (3 * (L : ℝ) - 1)) :=
    div_le_div_of_nonneg_right hDrg hsq
  -- the row as a finite sum over `1 ≤ r ≤ K`
  set g := 9 * ω / 32 with hg
  set K := g + L + 2 with hK
  have hzero : ∀ r ∉ range K, rawMass r (L : ℤ) * h (r + 1 + a) = 0 := fun r hr ↦ by
    have := rawMass_pred_eq_zero (l := L) (k := r + 1) (by simp at hr; omega)
    simp only [Nat.add_sub_cancel] at this
    rw [this, zero_mul]
  rw [tsum_eq_sum hzero] at hcyc
  have hreindex : ∑ r ∈ range K, rawMass r (L : ℤ) * h (r + 1 + a) =
      ∑ r ∈ Icc 1 K, rawMass (r - 1) (L : ℤ) * f r := by
    refine sum_nbij' (· + 1) (· - 1) (fun r hr ↦ ?_) (fun r hr ↦ ?_) (fun r _ ↦ by simp)
      (fun r hr ↦ ?_) (fun r _ ↦ ?_)
    · simp only [mem_range, mem_Icc] at hr ⊢
      omega
    · simp only [mem_range, mem_Icc] at hr ⊢
      omega
    · simp only [mem_Icc] at hr
      omega
    · simp only [Nat.add_sub_cancel, hshift]
  rw [hreindex] at hcyc
  -- the late tail
  have hsplit := sum_filter_add_sum_filter_not (Icc 1 K) (fun r ↦ r ≤ g)
    (fun r ↦ rawMass (r - 1) (L : ℤ) * f r)
  have hfilt : (Icc 1 K).filter (fun r ↦ r ≤ g) = Icc 1 g := by
    ext r
    simp only [mem_filter, mem_Icc]
    omega
  rw [hfilt] at hsplit
  have hfloor : ⌊9 * (((ω : ℤ) : ℝ)) / 32⌋₊ = g := by
    rw [hg, Int.cast_natCast, ← Nat.floor_div_eq_div (K := ℝ)]
    push_cast
    rfl
  have htail : ∑ r ∈ (Icc 1 K).filter (fun r ↦ ¬ r ≤ g), rawMass (r - 1) (L : ℤ) * f r ≤
      Real.exp (-(2 * (ω : ℝ) / 289)) := by
    have hω' : (680 : ℤ) ≤ ω := by omega
    have hexp := sum_rawMass_late_tail_le_exp hω' hl hlω ((Icc 1 K).filter (fun r ↦ ¬ r ≤ g))
      fun r hr ↦ by
        rw [hfloor]
        simp only [mem_filter] at hr
        omega
    rw [Int.cast_natCast] at hexp
    calc ∑ r ∈ (Icc 1 K).filter (fun r ↦ ¬ r ≤ g), rawMass (r - 1) (L : ℤ) * f r
        ≤ ∑ r ∈ (Icc 1 K).filter (fun r ↦ ¬ r ≤ g), rawMass (r - 1) (L : ℤ) :=
          sum_le_sum fun r _ ↦ mul_le_of_le_one_right (rawMass_nonneg _ _) (hf1 r)
      _ ≤ _ := hexp
  have hsub : ∑ r ∈ Icc 1 g, rawMass (r - 1) (L : ℤ) * f r =
      ∑ r ∈ Icc 1 g, rawMass (r - 1) (L : ℤ) * (1 - (table (9 ^ r * M₀) : ℝ)) := rfl
  rw [← hsub]
  linarith

theorem sub_le_sum_rawMass_mul_one_sub_c3H17Table_of_tail {ω : ℕ} (hω : 680 ≤ ω) {c o : ℤ}
    (ho : o ≤ 17) {l : ℤ} (hl : (ω : ℤ) - 127 ≤ l) (hlω : l ≤ ω) {M₀ s : ℤ} (hs : Odd s)
    (hMs : M₀ ≡ s [ZMOD 8]) :
    ((1 - c3H17Mean c o s : ℚ) : ℝ) / 4 - (c3H17Range c o s : ℝ) / √(2 * (3 * (l : ℝ) - 1)) -
        Real.exp (-(2 * (ω : ℝ) / 289)) ≤
      ∑ r ∈ Icc 1 (9 * ω / 32),
        rawMass (r - 1) l * (1 - (c3H17Table c o (9 ^ r * M₀) : ℝ)) :=
  sub_le_sum_rawMass_mul_one_sub_of_tail hω (c3H17Table c o) (c3H17Table_nonneg c o)
    (c3H17Table_congr_two_pow ho) (c3H17Table_nine_pow_add ho) (c3H17Mean c o)
    (c3H17Range c o) (c3H17Mean_mul c o) (c3H17CentredSum_sub_le_c3H17Range c o) hl hlω hs hMs

private theorem c3M1Table_congr_two_pow {c o x y : ℤ} (ho : o ≤ 17)
    (h : x ≡ y [ZMOD 2 ^ 17]) : c3M1Table c o x = c3M1Table c o y := by
  obtain ⟨k, hk⟩ := h.dvd
  rw [show y = x + k * 2 ^ 17 by linarith, c3M1Table_add_mul_two_pow c ho]

private theorem c3M1Table_nine_pow_add {c o : ℤ} (ho : o ≤ 17) (k : ℕ) (x : ℤ) :
    c3M1Table c o (9 ^ (k + 2 ^ 14) * x) = c3M1Table c o (9 ^ k * x) :=
  c3M1Table_congr_two_pow ho (by
    rw [pow_add, mul_comm ((9 : ℤ) ^ k), mul_assoc]
    calc (9 : ℤ) ^ 2 ^ 14 * (9 ^ k * x) ≡ 1 * (9 ^ k * x) [ZMOD 2 ^ 17] :=
          nine_pow_two_pow_fourteen_modEq_one.mul_right _
      _ = 9 ^ k * x := one_mul _)

private theorem sub_le_sum_rawMass_mul_one_sub_c3M1Table_of_tail
    {ω : ℕ} (hω : 680 ≤ ω) {c o : ℤ}
    (ho : o ≤ 17) {l : ℤ} (hl : (ω : ℤ) - 127 ≤ l) (hlω : l ≤ ω) {M₀ s : ℤ} (hs : Odd s)
    (hMs : M₀ ≡ s [ZMOD 8]) :
    ((1 - c3M1Mean c o s : ℚ) : ℝ) / 4 -
        (c3M1Range c o s : ℝ) / √(2 * (3 * (l : ℝ) - 1)) - Real.exp (-(2 * (ω : ℝ) / 289)) ≤
      ∑ r ∈ Icc 1 (9 * ω / 32),
        rawMass (r - 1) l * (1 - (c3M1Table c o (9 ^ r * M₀) : ℝ)) :=
  sub_le_sum_rawMass_mul_one_sub_of_tail hω (c3M1Table c o) (c3M1Table_nonneg c o)
    (c3M1Table_congr_two_pow ho) (c3M1Table_nine_pow_add ho) (c3M1Mean c o)
    (c3M1Range c o) (c3M1Mean_mul c o)
    (c3M1CentredSum_sub_le_c3M1Range c o) hl hlω hs hMs

/-- `e^{-2ω/289} ≤ 2^{-40}` for `ω ≥ 4096`. -/
private theorem exp_neg_two_mul_div_le_of_le {ω : ℝ} (hω : 4096 ≤ ω) :
    Real.exp (-(2 * ω / 289)) ≤ 1 / 2 ^ 40 := by
  have he : ∑ i ∈ range 6, (1 : ℝ) ^ i / i.factorial ≤ Real.exp 1 :=
    Real.sum_le_exp_of_nonneg zero_le_one 6
  norm_num [sum_range_succ, Nat.factorial] at he
  have h28 : (2 : ℝ) ^ 40 ≤ Real.exp 1 ^ 28 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) he 28)
  rw [← Real.exp_nat_mul, mul_one] at h28
  calc Real.exp (-(2 * ω / 289)) ≤ Real.exp (-((28 : ℕ) : ℝ)) :=
        Real.exp_le_exp.2 (by push_cast; linarith)
    _ = 1 / Real.exp ((28 : ℕ) : ℝ) := by rw [Real.exp_neg, one_div]
    _ ≤ 1 / 2 ^ 40 := one_div_le_one_div_of_le (by positivity) h28

private theorem exp_neg_two_mul_div_le_at_16384 {ω : ℝ} (hω : 16384 ≤ ω) :
    Real.exp (-(2 * ω / 289)) ≤ 1 / 2 ^ 160 := by
  have h := exp_neg_two_mul_div_le_of_le (ω := ω / 4) (by linarith)
  calc
    Real.exp (-(2 * ω / 289)) = Real.exp (-(2 * (ω / 4) / 289)) ^ (4 : ℕ) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    _ ≤ (1 / 2 ^ 40 : ℝ) ^ (4 : ℕ) := pow_le_pow_left₀ (Real.exp_pos _).le h 4
    _ = _ := by norm_num

private theorem tsum_c3PaidPassage_lt_of_m1_bound {n : ℕ} {ξ : ResidueGroup n}
    {e : ℤ × ℤ} (hξ : IsResidueUnit ξ) (he : e ∈ bkPoints)
    (hb : BkBlack n ξ (epsStar : ℝ) e)
    (hgap : 16384 ≤ trGap n ξ (epsStar : ℝ) e) {Ylo B : ℝ} (hYlo0 : 0 < Ylo)
    (hYloSq : Ylo ^ 2 ≤ 2 * (3 * (trGap n ξ (epsStar : ℝ) e : ℝ) - 46))
    (hB : 0 < B)
    (h17 : 1 - (364296404091361631 / 107374182400000000) / 4 +
      (907103251664868109 / 107374182400000000) / Ylo + 65459 / 16384 * (1 / 2 ^ 160) < B)
    (h35 : 1 - (23694634279233451 / 6710886400000000) / 4 +
      (55903763172786557 / 5368709120000000) / Ylo + 65459 / 16384 * (1 / 2 ^ 160) < B) :
    ENNReal.ofReal (∑' π : trPassage (trGap n ξ (epsStar : ℝ) e).toNat,
      trListWeight π.1 * c3BridgeDiscount n ξ e π.1) < ENNReal.ofReal B := by
  obtain ⟨ω, hω⟩ : ∃ ω : ℕ, (ω : ℤ) = trGap n ξ (epsStar : ℝ) e :=
    ⟨_, Int.toNat_of_nonneg (by omega)⟩
  rw [← hω, Int.toNat_natCast]
  have hω16384 : 16384 ≤ ω := by omega
  let d := c3BridgeDiscount n ξ e
  have hd0 : ∀ π, 0 ≤ d π := c3BridgeDiscount_nonneg e
  have hd1 : ∀ π, d π ≤ 1 := c3BridgeDiscount_le_one e
  refine (ENNReal.ofReal_lt_ofReal_iff hB).mpr ?_
  set θ := bkTheta n ξ (bkJ e, (bkCanonTriangle n ξ (epsStar : ℝ) e he).l) with hθ
  have hε := epsStar_mem_bkRange (K := ℝ)
  obtain ⟨N, hN, hNodd⟩ := odd_three_pow_mul_bkTheta_bkColTop hξ hε.1 hε.2 he hb
  obtain ⟨u, v, huv⟩ : IsCoprime ((3 : ℤ) ^ n) (2 ^ 17) :=
    (Int.isCoprime_iff_gcd_eq_one.2 (by norm_num)).pow
  set M₀ : ℤ := -N * u with hM₀
  have hkZ : 3 ^ n * M₀ + N = 2 ^ 17 * (N * v) := by
    rw [hM₀]
    linear_combination (-N) * huv
  have hdvd : ∃ k : ℤ, (3 : ℝ) ^ n * M₀ + 3 ^ n * θ = 2 ^ 17 * k :=
    ⟨N * v, by rw [← hN]; exact_mod_cast hkZ⟩
  have hM₀odd : Odd M₀ := by
    have h3 : Odd (3 ^ n * M₀) := by
      rw [show 3 ^ n * M₀ = 2 * (2 ^ 16 * (N * v)) - N by linarith]
      exact (even_two_mul _).sub_odd hNodd
    exact (Int.odd_mul.1 h3).2
  set s : ℤ := M₀ % 8 with hs
  have hs7 : s ∈ ({1, 3, 5, 7} : Finset ℤ) := by
    rw [Int.odd_iff] at hM₀odd
    simp only [mem_insert, mem_singleton, hs]
    omega
  have hsodd : Odd s := by
    rw [Int.odd_iff]
    simp only [mem_insert, mem_singleton] at hs7
    omega
  have hMs : M₀ ≡ s [ZMOD 8] := (Int.mod_modEq M₀ 8).symm
  set g := 9 * ω / 32 with hg
  set I : Finset (ℤ × ℤ × ℕ) := (Icc (2 : ℤ) 16 ×ˢ (Icc (1 : ℤ) 16 ×ˢ Icc 1 g)).filter
    (fun t ↦ t.2.1 ≤ t.1) with hIdef
  have hI : ∀ t ∈ I, 2 ≤ t.1 ∧ 1 ≤ t.2.1 ∧ t.2.1 ≤ t.1 ∧ 1 ≤ t.2.2 := by
    intro t ht
    simp only [hIdef, mem_filter, mem_product, mem_Icc] at ht
    omega
  set b : ℤ × ℤ × ℕ → ℝ := fun t ↦
    (c3M1Table t.1 t.2.1 (9 ^ t.2.2 * M₀) : ℝ) with hbdef
  have hbound : ∀ t ∈ I, ∑' π : c3CrossingSet ω t.1 t.2.1 t.2.2, trListWeight π.1 * d π.1 ≤
      varpi t.1 * rawMass (t.2.2 - 1) (ω + t.2.1 - t.1) * b t := by
    intro t ht
    have ht' := ht
    simp only [hIdef, mem_filter, mem_product, mem_Icc] at ht'
    exact hb.tsum_c3CrossingSet_mul_exp_le_c3M1Table hξ he hω (by omega) M₀ hdvd ht'.1.1.1
      ht'.1.1.2 ht'.1.2.1.1 ht'.2 ht'.1.2.2.1 ht'.1.2.2.2
  have hmain := tsum_trPassage_mul_le_one_sub_sum ω hd0 hd1 I b hI hbound
  set E : ℝ := Real.exp (-(2 * (ω : ℝ) / 289)) with hE
  set Y : ℝ := √(2 * (3 * (ω : ℝ) - 46)) with hY
  have hωR : (16384 : ℝ) ≤ ω := by exact_mod_cast hω16384
  have hYlo : Ylo ≤ Y := Real.le_sqrt_of_sq_le (by
    rw [← hω, Int.cast_natCast] at hYloSq
    exact hYloSq)
  have hY0 : 0 < Y := hYlo0.trans_le hYlo
  have hrow : ∀ c ∈ Icc (2 : ℤ) 16, ∀ o ∈ Icc (1 : ℤ) c,
      ((1 - c3M1Mean c o s : ℚ) : ℝ) / 4 - (c3M1Range c o s : ℝ) / Y - E ≤
        ∑ r ∈ Icc 1 g,
          rawMass (r - 1) (ω + o - c) * (1 - (c3M1Table c o (9 ^ r * M₀) : ℝ)) := by
    intro c hc o ho
    rw [mem_Icc] at hc ho
    refine le_trans ?_ (sub_le_sum_rawMass_mul_one_sub_c3M1Table_of_tail (by omega)
      (by omega) (by omega) (by omega) hsodd hMs)
    have hl : 3 * (ω : ℝ) - 46 ≤ 3 * (((ω : ℤ) + o - c : ℤ) : ℝ) - 1 := by
      have : (3 * (ω : ℤ) - 46 : ℤ) ≤ 3 * ((ω : ℤ) + o - c) - 1 := by omega
      exact_mod_cast this
    have hsqle : Y ≤ √(2 * (3 * (((ω : ℤ) + o - c : ℤ) : ℝ) - 1)) :=
      Real.sqrt_le_sqrt (by linarith)
    have hdiv : (c3M1Range c o s : ℝ) / √(2 * (3 * (((ω : ℤ) + o - c : ℤ) : ℝ) - 1)) ≤
        (c3M1Range c o s : ℝ) / Y :=
      div_le_div_of_nonneg_left (by exact_mod_cast c3M1Range_nonneg c o s) hY0 hsqle
    linarith
  have hiter : ∑ t ∈ I, (1 - b t) * (varpi t.1 * rawMass (t.2.2 - 1) (ω + t.2.1 - t.1)) =
      ∑ c ∈ Icc (2 : ℤ) 16, varpi c * ∑ o ∈ Icc (1 : ℤ) c, ∑ r ∈ Icc 1 g,
        rawMass (r - 1) (ω + o - c) * (1 - (c3M1Table c o (9 ^ r * M₀) : ℝ)) := by
    rw [hIdef, sum_filter, sum_product]
    refine sum_congr rfl fun c hc ↦ ?_
    rw [sum_product, mul_sum]
    have hc' : c ≤ 16 := (mem_Icc.mp hc).2
    have hset : Icc (1 : ℤ) c = (Icc (1 : ℤ) 16).filter fun o ↦ o ≤ c := by
      ext o
      simp only [mem_Icc, mem_filter]
      omega
    rw [hset, sum_filter]
    refine sum_congr rfl fun o _ ↦ ?_
    split_ifs
    · rw [mul_sum]
      exact sum_congr rfl fun r _ ↦ by simp only [hbdef]; ring
    · simp
  have hlow : (c3M1S s : ℝ) / 4 - (c3M1Delta s : ℝ) / Y - 65459 / 16384 * E ≤
      ∑ t ∈ I, (1 - b t) * (varpi t.1 * rawMass (t.2.2 - 1) (ω + t.2.1 - t.1)) := by
    rw [hiter]
    have hSc := c3M1S_cast s
    have hDc := c3M1Delta_cast s
    calc (c3M1S s : ℝ) / 4 - (c3M1Delta s : ℝ) / Y - 65459 / 16384 * E
        = ∑ c ∈ Icc (2 : ℤ) 16, varpi c * ∑ o ∈ Icc (1 : ℤ) c,
            (((1 - c3M1Mean c o s : ℚ) : ℝ) / 4 - (c3M1Range c o s : ℝ) / Y - E) := by
          rw [hSc, hDc, ← sum_Icc_mul_varpi_eq, sum_div, sum_div, sum_mul, ← sum_sub_distrib,
            ← sum_sub_distrib]
          refine sum_congr rfl fun c hc ↦ ?_
          have hc0 : ((c + 1 - 1).toNat : ℝ) = (c : ℝ) := by
            have : ((c + 1 - 1).toNat : ℤ) = c := by
              have := (mem_Icc.1 hc).1
              omega
            exact_mod_cast this
          rw [sum_sub_distrib, sum_sub_distrib, ← sum_div, ← sum_div, sum_const, Int.card_Icc,
            nsmul_eq_mul, hc0]
          ring
      _ ≤ _ := sum_le_sum fun c hc ↦ mul_le_mul_of_nonneg_left (sum_le_sum (hrow c hc))
            (varpi_nonneg c)
  have hE160 : E ≤ 1 / 2 ^ 160 := exp_neg_two_mul_div_le_at_16384 hωR
  have hD0 : (0 : ℝ) ≤ (c3M1Delta s : ℝ) := by exact_mod_cast c3M1Delta_nonneg s
  have hDY : (c3M1Delta s : ℝ) / Y ≤ (c3M1Delta s : ℝ) / Ylo :=
    div_le_div_of_nonneg_left hD0 hYlo0 hYlo
  have hfin : 1 - (c3M1S s : ℝ) / 4 + (c3M1Delta s : ℝ) / Ylo +
      65459 / 16384 * (1 / 2 ^ 160) < B := by
    have h := c3M1S_c3M1Delta_eq hs7
    split_ifs at h <;> rw [Prod.mk.injEq] at h <;> rw [h.1, h.2] <;> push_cast
    · exact h17
    · exact h35
  change ∑' π : trPassage ω, trListWeight π.1 * d π.1 < _
  nlinarith

/-- At gap 16384 the certified M1 smooth-ramp white-bridge rows give a mass bound of
`178767/10^6`. -/
theorem tsum_c3PaidPassage_lt_at_16384 {n : ℕ} {ξ : ResidueGroup n} {e : ℤ × ℤ}
    (hξ : IsResidueUnit ξ) (he : e ∈ bkPoints) (hb : BkBlack n ξ (epsStar : ℝ) e)
    (hgap : 16384 ≤ trGap n ξ (epsStar : ℝ) e) :
    ENNReal.ofReal (∑' π : trPassage (trGap n ξ (epsStar : ℝ) e).toNat,
      trListWeight π.1 * c3BridgeDiscount n ξ e π.1) < ENNReal.ofReal (178767 / 10 ^ 6) := by
  have hgapR : (16384 : ℝ) ≤ trGap n ξ (epsStar : ℝ) e := by exact_mod_cast hgap
  exact tsum_c3PaidPassage_lt_of_m1_bound hξ he hb hgap (Ylo := 6267 / 20)
    (by norm_num) (by nlinarith) (by norm_num) (by norm_num) (by norm_num)

/-- The certified M1 smooth-ramp white-bridge rows give the stopped-stage rate from gap 16384. -/
@[collatz_pos_dens "lem_c3_future_mass"]
theorem tsum_c3PaidPassage_lt_stageRate {n : ℕ} {ξ : ResidueGroup n} {e : ℤ × ℤ}
    (hξ : IsResidueUnit ξ) (he : e ∈ bkPoints) (hb : BkBlack n ξ (epsStar : ℝ) e)
    (hgap : 16384 ≤ trGap n ξ (epsStar : ℝ) e) :
    ENNReal.ofReal (∑' π : trPassage (trGap n ξ (epsStar : ℝ) e).toNat,
      trListWeight π.1 * c3BridgeDiscount n ξ e π.1) < ENNReal.ofReal (stageRate : ℝ) := by
  rw [stageRate_cast]
  exact tsum_c3PaidPassage_lt_at_16384 hξ he hb hgap

end CollatzPosDens
