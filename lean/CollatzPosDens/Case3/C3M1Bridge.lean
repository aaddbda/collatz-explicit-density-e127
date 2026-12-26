/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/
module

public import CollatzPosDens.Case3.C3M1Cost
public import CollatzPosDens.Case3.C3WhiteBridge

/-!
# M1 recursive smooth-ramp white-bridge bound

By unified strong induction on `(15 - h).toNat`, we simultaneously bound:
1. the open hold-word bridge mass `c3OpenBridgeMass n ξ q s h` by `c3M1Cost h (9 * (9^s * X))`, and
2. at any white point `q + (s, h)`, `trBridgeMass n ξ (q + (s, h))` by `c3M1Cost h (9 * (9^s * X))`.

Using this we obtain `BkBlack.tsum_c3CrossingSet_mul_exp_le_c3M1Table`, covering:
* all non-closing rows `c ∉ {4, 5}`,
* all 8 low closing rows `(4, 1..4)` and `(5, 1..4)` (all odd `m`), and
* the partial white-bridge row `(5, 5)` whenever `m % 32 ∉ {1, 31}`.
-/

@[expose] public section

namespace CollatzPosDens

open scoped ENNReal
open Finset

variable {n : ℕ} {ξ : ResidueGroup n}

private lemma m1_prod_varpi_nonneg (u : List ℤ) : 0 ≤ (u.map varpi).prod :=
  List.prod_nonneg fun _ hx => by
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx; exact varpi_nonneg b

private lemma m1_rewardAlong_nonneg (p : ℤ × ℤ) (v : List ℤ) : 0 ≤ rewardAlong n ξ p v := by
  induction v generalizing p with
  | nil => exact le_rfl
  | cons d v ih => exact add_nonneg (zero_le_chPaidReward _ _ _ _ _) (ih _)

private lemma m1_rewardAlong_append (p : ℤ × ℤ) (w v : List ℤ) :
    rewardAlong n ξ p (w ++ v) =
      rewardAlong n ξ p w + rewardAlong n ξ (p + ((w.length : ℤ), w.sum)) v := by
  induction w generalizing p with
  | nil =>
    change rewardAlong n ξ p v = 0 + rewardAlong n ξ (p + (0, 0)) v
    rw [zero_add, Prod.mk_zero_zero, add_zero]
  | cons d w ih =>
    change chPaidReward n ξ (epsStar : ℝ) d (p + (1, d)) +
        rewardAlong n ξ (p + (1, d)) (w ++ v) =
      (chPaidReward n ξ (epsStar : ℝ) d (p + (1, d)) + rewardAlong n ξ (p + (1, d)) w) +
        rewardAlong n ξ (p + (((d :: w).length : ℤ), (d :: w).sum)) v
    rw [ih, show p + (1, d) + ((w.length : ℤ), w.sum) =
        p + (((d :: w).length : ℤ), (d :: w).sum) by ext <;> simp <;> ring]
    ring

/-- Open hold-word bridge mass starting at `q + (s, h)`. -/
noncomputable def c3OpenBridgeMass (n : ℕ) (ξ : ResidueGroup n) (q : ℤ × ℤ) (s : ℕ) (h : ℤ) :
    ℝ≥0∞ :=
  ∑' u : c3SuffixWords 2,
    ENNReal.ofReal ((u.1.map varpi).prod *
      Real.exp (-(zStar : ℝ) * rewardAlong n ξ (q + ((s : ℤ), h)) u.1)) *
      trBridgeMass n ξ (q + ((s : ℤ) + u.1.length, h + u.1.sum))

private lemma m1_tail_mem_trFirstStopSet {y : ℤ × ℤ} {b : List ℤ × ℤ} {u : List (List ℤ × ℤ)}
    (h : b :: u ∈ trFirstStopSet n ξ (epsStar : ℝ) y) :
    u ∈ trFirstStopSet n ξ (epsStar : ℝ) (y + chBlockPoint b) := by
  refine ⟨fun a ha => h.1 a (List.mem_cons_of_mem _ ha), (trLive_cons.mp h.2.1).2, ?_, ?_⟩
  · simpa only [List.length_cons, trPath_cons_succ] using h.2.2.1
  · intro t ht
    simpa only [trPath_cons_succ] using h.2.2.2 (t + 1) (by simpa using ht)

private lemma m1_append_closing_mem {u : List ℤ} {d : ℤ}
    (hd : d ∈ ({4, 5} : Set ℤ)) (hd2 : 2 ≤ d)
    (hu : ∀ a ∈ u, 2 ≤ a ∧ a ∉ ({4, 5} : Set ℤ)) :
    u ++ [d] ∈ c3SuffixWords 2 := by
  induction u with
  | nil => exact cons_mem_c3SuffixWords_two.mpr ⟨hd2, fun _ => rfl, fun h => (h hd).elim⟩
  | cons a u ih =>
    have ha := hu a List.mem_cons_self
    exact cons_mem_c3SuffixWords_two.mpr
      ⟨ha.1, fun h => (ha.2 h).elim, fun _ => ih fun x hx => hu x (List.mem_cons_of_mem _ hx)⟩

/-- At any white point, the bridge mass is bounded by the open hold-word bridge mass. -/
theorem trBridgeMass_le_c3OpenBridgeMass_of_white (q : ℤ × ℤ) (s : ℕ) (h : ℤ)
    (hy : ¬ BkBlack n ξ (epsStar : ℝ) (q + ((s : ℤ), h))) :
    trBridgeMass n ξ (q + ((s : ℤ), h)) ≤ c3OpenBridgeMass n ξ q s h := by
  classical
  set y := q + ((s : ℤ), h)
  let B := {b : List ℤ × ℤ // b.2 ∈ ({4, 5} : Set ℤ)}
  let U (b : B) := trFirstStopSet n ξ (epsStar : ℝ) (y + chBlockPoint b)
  let g (b : B) : ℝ≥0∞ := ENNReal.ofReal (chBlockWeight b) *
    ENNReal.ofReal (Real.exp (-(zStar : ℝ) * trReward n ξ y b)) *
      trBridgeMass n ξ (y + chBlockPoint b)
  let f (a : trFirstStopSet n ξ (epsStar : ℝ) y) : Σ b : B, U b :=
    match a with
    | ⟨[], ha⟩ => (nil_not_mem_trFirstStopSet_of_white hy ha).elim
    | ⟨b :: u, ha⟩ => ⟨⟨b, ha.1 b List.mem_cons_self⟩, ⟨u, m1_tail_mem_trFirstStopSet ha⟩⟩
  have hf (a : trFirstStopSet n ξ (epsStar : ℝ) y) : (f a).1.1 :: (f a).2.1 = a.1 := by
    obtain ⟨_ | _, ha⟩ := a
    · exact (nil_not_mem_trFirstStopSet_of_white hy ha).elim
    · rfl
  have hinj : Function.Injective f := fun a b hab =>
    Subtype.ext ((hf a).symm.trans
      ((congrArg (fun p : Σ b : B, U b => p.1.1 :: p.2.1) hab).trans (hf b)))
  let F (p : Σ b : B, U b) : ℝ≥0∞ :=
    ENNReal.ofReal (chBlockWeight p.1) *
      ENNReal.ofReal (Real.exp (-(zStar : ℝ) * trReward n ξ y p.1)) *
      (ENNReal.ofReal (trListWeight p.2.1) * ENNReal.ofReal (Real.exp (-(gammaStar : ℝ) *
        trCount n ξ (y + chBlockPoint p.1) p.2.1 p.2.1.length)))
  have hz : (gammaStar : ℝ) = (zStar : ℝ) := by rw [gammaStar_cast, zStar_cast]
  have hstep1 : trBridgeMass n ξ y ≤ ∑' b : B, g b := by
    rw [trBridgeMass_def]
    calc _ = ∑' a, F (f a) := by
          apply tsum_congr
          rintro ⟨_ | ⟨b, u⟩, ha⟩
          · exact (nil_not_mem_trFirstStopSet_of_white hy ha).elim
          · simp only [F, f, List.length_cons, trListWeight_cons, trCount_cons_succ]
            rw [mul_add, Real.exp_add, ENNReal.ofReal_mul (chBlockWeight_nonneg _),
              ENNReal.ofReal_mul (Real.exp_pos _).le, hz]
            ac_rfl
      _ ≤ ∑' p, F p := ENNReal.tsum_comp_le_tsum_of_injective hinj F
      _ = ∑' b : B, g b := by
          let H (b : B) (u : U b) := F ⟨b, u⟩
          calc _ = ∑' b, ∑' u, H b u := ENNReal.tsum_sigma (f := H)
            _ = _ := by simp only [H, F, g, U, ENNReal.tsum_mul_left, trBridgeMass_def]
  let L := {b : B // chBlockWeight b.1 ≠ 0}
  have letters (b : L) (a : ℤ) (ha : a ∈ b.1.1.1) : 2 ≤ a ∧ a ∉ ({4, 5} : Set ℤ) :=
    ⟨two_le_of_chBlockWeight_ne_zero b.2 ha, fun hm => b.2 (chBlockWeight_eq_zero_of_mem ha hm)⟩
  let emb (b : L) : c3SuffixWords 2 :=
    ⟨b.1.1.1 ++ [b.1.1.2], m1_append_closing_mem b.1.2
      (two_le_snd_of_chBlockWeight_ne_zero b.2) (letters b)⟩
  have hemb : Function.Injective emb := by
    rintro ⟨⟨⟨a, d⟩, _⟩, _⟩ ⟨⟨⟨b, e⟩, _⟩, _⟩ hab
    have hw : a ++ [d] = b ++ [e] := congrArg Subtype.val hab
    have he : d = e := by simpa using congrArg (fun u : List ℤ => u.getLast?) hw
    subst e
    have := List.append_cancel_right hw; subst b; rfl
  refine hstep1.trans ?_
  calc ∑' b : B, g b = ∑' b : L, g b.1 := by
        rw [show (∑' b : L, g b.1) = ∑' b : B, ({b : B | chBlockWeight b.1 ≠ 0}).indicator g b from
          tsum_subtype {b : B | chBlockWeight b.1 ≠ 0} g]
        refine tsum_congr fun b => ?_
        by_cases hb : chBlockWeight b.1 = 0
        · rw [Set.indicator_of_notMem (by simp [hb])]; simp [g, hb]
        · exact (Set.indicator_of_mem (by simp [hb]) _).symm
    _ = ∑' b : L,
          ENNReal.ofReal (((emb b).1.map varpi).prod *
            Real.exp (-(zStar : ℝ) * rewardAlong n ξ y (emb b).1)) *
          trBridgeMass n ξ (q + ((s : ℤ) + (emb b).1.length, h + (emb b).1.sum)) := by
        refine tsum_congr fun b => ?_
        have hw : ((emb b).1.map varpi).prod = chBlockWeight b.1 := by
          change ((b.1.1.1 ++ [b.1.1.2]).map varpi).prod = _
          rw [chBlockWeight_of_forall_notMem _ (fun a ha => (letters b a ha).2)]
          simp [mul_comm]
        have hr : trReward n ξ y b.1 = rewardAlong n ξ y (emb b).1 := by
          unfold trReward
          simpa only [emb, List.length_append, List.length_singleton] using
            (sum_range_eq_rewardAlong (n := n) (ξ := ξ) y (emb b).1)
        have hpt : y + chBlockPoint b.1 = q + ((s : ℤ) + (emb b).1.length, h + (emb b).1.sum) := by
          ext <;> simp [y, emb, chBlockPoint] <;> ring
        simp only [g, hw, hr, hpt, ENNReal.ofReal_mul (chBlockWeight_nonneg _)]
    _ ≤ c3OpenBridgeMass n ξ q s h :=
        ENNReal.tsum_comp_le_tsum_of_injective hemb
          (fun u : c3SuffixWords 2 =>
            ENNReal.ofReal ((u.1.map varpi).prod *
              Real.exp (-(zStar : ℝ) * rewardAlong n ξ y u.1)) *
            trBridgeMass n ξ (q + ((s : ℤ) + u.1.length, h + u.1.sum)))

/-- Unified M1 recursive bound on `c3OpenBridgeMass`. -/
theorem c3OpenBridgeMass_le_c3M1Cost (q : ℤ × ℤ) (X : ℝ) (N : ℕ)
    (hstep : ∀ (t : ℕ) (d k : ℤ), t ≤ N → 0 ≤ k → k ≤ 17 →
      Real.exp (-(zStar : ℝ) * chPaidReward n ξ (epsStar : ℝ) d (q + ((t : ℤ), k))) ≤
        trCapFactor d (9 ^ t * X / (2 : ℝ) ^ k))
    (hangle : ∀ (t : ℕ) (k : ℤ), t ≤ N → 0 ≤ k → k ≤ 17 →
      ∃ m : ℤ, bkTheta n ξ (q + ((t : ℤ), k)) - (9 ^ t * X) / (2 : ℝ) ^ k = m)
    {s : ℕ} {h : ℤ} (hh1 : 1 ≤ h) (horizon : 2 * (s : ℤ) + 15 ≤ 2 * N + h) :
    c3OpenBridgeMass n ξ q s h ≤ ENNReal.ofReal (c3M1Cost h (9 * (9 ^ s * X))) := by
  induction hm : (15 - h).toNat using Nat.strong_induction_on generalizing s h with
  | _ m ih =>
  rcases le_or_gt 15 h with hh | hh
  · rw [c3M1Cost_of_le hh]
    unfold c3OpenBridgeMass
    have h1 : ∀ u : c3SuffixWords 2,
        ENNReal.ofReal ((u.1.map varpi).prod *
          Real.exp (-(zStar : ℝ) * rewardAlong n ξ (q + ((s : ℤ), h)) u.1)) *
          trBridgeMass n ξ (q + ((s : ℤ) + u.1.length, h + u.1.sum)) ≤
        ENNReal.ofReal (u.1.map varpi).prod := fun u => by
      have he1 : Real.exp (-(zStar : ℝ) * rewardAlong n ξ (q + ((s : ℤ), h)) u.1) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (by exact_mod_cast zStar_nonneg)) (m1_rewardAlong_nonneg _ _))
      calc _ ≤ ENNReal.ofReal ((u.1.map varpi).prod *
              Real.exp (-(zStar : ℝ) * rewardAlong n ξ (q + ((s : ℤ), h)) u.1)) * 1 :=
            mul_le_mul_right (trBridgeMass_le_one _ _ _) _
        _ = ENNReal.ofReal ((u.1.map varpi).prod *
              Real.exp (-(zStar : ℝ) * rewardAlong n ξ (q + ((s : ℤ), h)) u.1)) := mul_one _
        _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (m1_prod_varpi_nonneg _) he1)
    calc _ ≤ ∑' u : c3SuffixWords 2, ENNReal.ofReal (u.1.map varpi).prod := ENNReal.tsum_le_tsum h1
      _ = ENNReal.ofReal (∑' u : c3SuffixWords 2, (u.1.map varpi).prod) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun u => m1_prod_varpi_nonneg _)
            hasSum_prod_varpi_c3SuffixWords_two.summable).symm
      _ = ENNReal.ofReal 1 := by rw [hasSum_prod_varpi_c3SuffixWords_two.tsum_eq]
  · set z : ℝ := 9 * (9 ^ s * X) with hz_def
    have hz_eq : z = 9 ^ (s + 1) * X := by rw [hz_def, pow_succ]; ring
    have hs1N : s + 1 ≤ N := by omega
    let T : Set (ℤ × List ℤ) := {p | p.1 :: p.2 ∈ c3SuffixWords 2}
    let f : ℤ × List ℤ → ℝ≥0∞ := by
      classical
      exact fun p =>
        if p ∈ T then
          ENNReal.ofReal (((p.1 :: p.2).map varpi).prod *
            Real.exp (-(zStar : ℝ) * rewardAlong n ξ (q + ((s : ℤ), h)) (p.1 :: p.2))) *
          trBridgeMass n ξ (q + ((s : ℤ) + (p.1 :: p.2).length, h + (p.1 :: p.2).sum))
        else 0
    have hgu : ∀ u : c3SuffixWords 2, u.1.headI :: u.1.tail = u.1 := by
      rintro ⟨u, hu⟩
      cases u with
      | nil => exact absurd rfl (ne_nil_of_mem_c3SuffixWords_two hu)
      | cons a u => rfl
    let g : c3SuffixWords 2 → ℤ × List ℤ := fun u => (u.1.headI, u.1.tail)
    have hg_inj : Function.Injective g := fun u v huv => by
      simp only [g, Prod.mk.injEq] at huv
      exact Subtype.ext (by rw [← hgu u, ← hgu v, huv.1, huv.2])
    have hopen_le : c3OpenBridgeMass n ξ q s h ≤ ∑' d : ℤ, ∑' u' : List ℤ, f (d, u') := by
      unfold c3OpenBridgeMass
      calc _ = ∑' u : c3SuffixWords 2, f (g u) := by
            refine tsum_congr fun u => ?_
            have hT : g u ∈ T := by change (g u).1 :: (g u).2 ∈ c3SuffixWords 2; rw [hgu]; exact u.2
            simp only [f, hT, ↓reduceIte, g, hgu]
        _ ≤ ∑' p : ℤ × List ℤ, f p := ENNReal.tsum_comp_le_tsum_of_injective hg_inj f
        _ = ∑' d : ℤ, ∑' u' : List ℤ, f (d, u') := ENNReal.tsum_prod'
    let R : ℤ → ℝ := fun d =>
      if h + d ≤ 14 then
        if d ∉ ({4, 5} : Finset ℤ) then c3M1Cost (h + d) (9 * z)
        else c3RampPhi (z / (2 : ℝ) ^ (h + d)) +
          (1 - c3RampPhi (z / (2 : ℝ) ^ (h + d))) * c3M1Cost (h + d) (9 * z)
      else 1
    let A : ℤ → ℝ := fun d =>
      if d ≤ 17 - h then trCapFactor d (z / (2 : ℝ) ^ (h + d)) else 1
    have hfib : ∀ d : ℤ, ∑' u' : List ℤ, f (d, u') ≤ ENNReal.ofReal (varpi d * (A d * R d)) := by
      intro d
      by_cases hd2 : 2 ≤ d
      swap
      · have h0 : ∀ u', f (d, u') = 0 := fun u' => by
          simp only [f]
          exact ite_eq_right (fun hp => hd2 (cons_mem_c3SuffixWords_two.1 hp).1)
        simp [h0, varpi_of_le_one (by omega : d ≤ 1)]
      have hA_ge : Real.exp (-(zStar : ℝ) *
          chPaidReward n ξ (epsStar : ℝ) d (q + ((s : ℤ), h) + (1, d))) ≤ A d := by
        simp only [A]
        split_ifs with h17
        · have hpt : q + ((s : ℤ), h) + (1, d) = q + (((s + 1 : ℕ) : ℤ), h + d) := by
            ext <;> simp <;> ring
          rw [hpt, hz_eq]
          exact hstep (s + 1) d (h + d) hs1N (by omega) (by omega)
        · exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr (by exact_mod_cast zStar_nonneg))
            (zero_le_chPaidReward _ _ _ _ _))
      have hA0 : 0 ≤ A d := by
        simp only [A]; split_ifs
        · exact (trCapFactor_mem_Icc _ _).1
        · exact zero_le_one
      have hcons : ∀ u' : List ℤ,
          ENNReal.ofReal (((d :: u').map varpi).prod *
            Real.exp (-(zStar : ℝ) * rewardAlong n ξ (q + ((s : ℤ), h)) (d :: u'))) *
          trBridgeMass n ξ (q + ((s : ℤ) + (d :: u').length, h + (d :: u').sum)) ≤
          ENNReal.ofReal (varpi d * A d) *
            (ENNReal.ofReal ((u'.map varpi).prod *
              Real.exp (-(zStar : ℝ) * rewardAlong n ξ (q + (((s + 1 : ℕ) : ℤ), h + d)) u')) *
            trBridgeMass n ξ (q + (((s + 1 : ℕ) : ℤ) + u'.length, (h + d) + u'.sum))) := by
        intro u'
        have hrew : rewardAlong n ξ (q + ((s : ℤ), h)) (d :: u') =
            chPaidReward n ξ (epsStar : ℝ) d (q + ((s : ℤ), h) + (1, d)) +
            rewardAlong n ξ (q + (((s + 1 : ℕ) : ℤ), h + d)) u' := by
          change chPaidReward n ξ (epsStar : ℝ) d (q + ((s : ℤ), h) + (1, d)) +
            rewardAlong n ξ (q + ((s : ℤ), h) + (1, d)) u' = _
          congr 2; ext <;> simp <;> ring
        have hpt : q + ((s : ℤ) + (d :: u').length, h + (d :: u').sum) =
            q + (((s + 1 : ℕ) : ℤ) + u'.length, (h + d) + u'.sum) := by
          ext <;> simp <;> ring
        rw [List.map_cons, List.prod_cons, hrew, mul_add, Real.exp_add, hpt]
        have heq_real : varpi d * (u'.map varpi).prod *
            (Real.exp (-(zStar : ℝ) *
                chPaidReward n ξ (epsStar : ℝ) d (q + ((s : ℤ), h) + (1, d))) *
              Real.exp (-(zStar : ℝ) *
                rewardAlong n ξ (q + (((s + 1 : ℕ) : ℤ), h + d)) u')) =
            (varpi d * Real.exp (-(zStar : ℝ) *
                chPaidReward n ξ (epsStar : ℝ) d (q + ((s : ℤ), h) + (1, d)))) *
            ((u'.map varpi).prod *
              Real.exp (-(zStar : ℝ) *
                rewardAlong n ξ (q + (((s + 1 : ℕ) : ℤ), h + d)) u')) := by ring
        rw [heq_real, ENNReal.ofReal_mul (mul_nonneg (varpi_nonneg d) (Real.exp_pos _).le),
          mul_assoc]
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left hA_ge (varpi_nonneg d))) _
      by_cases hd45 : d ∈ ({4, 5} : Set ℤ)
      · have hdF : d ∈ ({4, 5} : Finset ℤ) := by simpa using hd45
        have honly : ∑' u' : List ℤ, f (d, u') = f (d, []) :=
          tsum_eq_single [] fun u' hu' => by
            simp only [f]
            exact ite_eq_right (fun hp => hu' ((cons_mem_c3SuffixWords_two.1 hp).2.1 hd45))
        rw [honly]
        have hmem : (d, ([] : List ℤ)) ∈ T :=
          cons_mem_c3SuffixWords_two.2 ⟨hd2, fun _ => rfl, fun h' => (h' hd45).elim⟩
        simp only [f, hmem, ↓reduceIte]
        have hbr : trBridgeMass n ξ (q + (((s + 1 : ℕ) : ℤ), h + d)) ≤ ENNReal.ofReal (R d) := by
          simp only [R]
          by_cases h14 : h + d ≤ 14
          · rw [ite_eq_left h14, ite_eq_right (not_not_intro hdF)]
            obtain ⟨hg0, hg1⟩ := c3M1Cost_mem_Icc (h + d) (9 * z)
            obtain ⟨hp0, hp1⟩ := c3RampPhi_mem_Icc (z / (2 : ℝ) ^ (h + d))
            by_cases hdist : Metric.infDist (z / (2 : ℝ) ^ (h + d)) (Set.range ((↑) : ℤ → ℝ)) ≤
                (epsStar : ℝ)
            · have hp1' := c3RampPhi_eq_one_of_le hdist
              rw [hp1', show 1 + (1 - 1) * c3M1Cost (h + d) (9 * z) = 1 by ring, ENNReal.ofReal_one]
              exact trBridgeMass_le_one _ _ _
            · push Not at hdist
              obtain ⟨k, hk⟩ := hangle (s + 1) (h + d) hs1N (by omega) (by omega)
              rw [← hz_eq] at hk
              have hwhite : ¬ BkBlack n ξ (epsStar : ℝ) (q + (((s + 1 : ℕ) : ℤ), h + d)) := by
                refine not_bkBlack_of_lt ?_
                have hinf := Metric.infDist_le_dist_of_mem (x := z / (2 : ℝ) ^ (h + d))
                  (y := (-k : ℤ)) (s := Set.range ((↑) : ℤ → ℝ)) ⟨-k, rfl⟩
                rw [Real.dist_eq, Int.cast_neg,
                  show z / (2 : ℝ) ^ (h + d) - -(k : ℝ) =
                    bkTheta n ξ (q + (((s + 1 : ℕ) : ℤ), h + d)) by linarith] at hinf
                exact lt_of_lt_of_le hdist hinf
              have hrec : trBridgeMass n ξ (q + (((s + 1 : ℕ) : ℤ), h + d)) ≤
                  ENNReal.ofReal (c3M1Cost (h + d) (9 * z)) :=
                (trBridgeMass_le_c3OpenBridgeMass_of_white q (s + 1) (h + d) hwhite).trans
                  (by
                    have := ih (15 - (h + d)).toNat (by omega) (s := s + 1) (h := h + d)
                      (by omega) (by omega) rfl
                    rwa [← hz_eq] at this)
              exact hrec.trans (ENNReal.ofReal_le_ofReal (by nlinarith))
          · rw [ite_eq_right h14, ENNReal.ofReal_one]; exact trBridgeMass_le_one _ _ _
        have hstep_nil : ENNReal.ofReal (((d :: ([] : List ℤ)).map varpi).prod *
              Real.exp (-(zStar : ℝ) * rewardAlong n ξ (q + ((s : ℤ), h)) (d :: []))) *
            trBridgeMass n ξ (q + ((s : ℤ) + (d :: ([] : List ℤ)).length,
              h + (d :: ([] : List ℤ)).sum)) ≤
            ENNReal.ofReal (varpi d * A d) * trBridgeMass n ξ (q + (((s + 1 : ℕ) : ℤ), h + d)) := by
          have := hcons []
          have hrew0 : rewardAlong n ξ (q + (((s + 1 : ℕ) : ℤ), h + d)) [] = 0 := rfl
          rw [hrew0] at this
          simpa using this
        calc _ ≤ ENNReal.ofReal (varpi d * A d) *
              trBridgeMass n ξ (q + (((s + 1 : ℕ) : ℤ), h + d)) := hstep_nil
          _ ≤ ENNReal.ofReal (varpi d * A d) * ENNReal.ofReal (R d) := mul_le_mul_right hbr _
          _ = ENNReal.ofReal (varpi d * (A d * R d)) := by
              rw [← ENNReal.ofReal_mul (mul_nonneg (varpi_nonneg d) hA0), mul_assoc]
      · have hdF : d ∉ ({4, 5} : Finset ℤ) := by simpa using hd45
        have hsum_le : ∑' u' : List ℤ, f (d, u') ≤
            ENNReal.ofReal (varpi d * A d) * c3OpenBridgeMass n ξ q (s + 1) (h + d) := by
          unfold c3OpenBridgeMass
          rw [← ENNReal.tsum_mul_left]
          have hind : ∑' u' : List ℤ, f (d, u') = ∑' u' : c3SuffixWords 2, f (d, u'.1) := by
            rw [tsum_subtype (c3SuffixWords 2) (fun u' => f (d, u'))]
            refine tsum_congr fun u' => ?_
            by_cases hu' : u' ∈ c3SuffixWords 2
            · exact (Set.indicator_of_mem hu' (fun u' => f (d, u'))).symm
            · rw [Set.indicator_of_notMem hu']; simp only [f]
              exact ite_eq_right (fun hp => hu' ((cons_mem_c3SuffixWords_two.1 hp).2.2 hd45))
          rw [hind]
          refine ENNReal.tsum_le_tsum fun u' => ?_
          have hmem : (d, u'.1) ∈ T :=
            cons_mem_c3SuffixWords_two.2 ⟨hd2, fun h' => (hd45 h').elim, fun _ => u'.2⟩
          simp only [f, hmem, ↓reduceIte]
          exact hcons u'.1
        have hrec : c3OpenBridgeMass n ξ q (s + 1) (h + d) ≤ ENNReal.ofReal (R d) := by
          have := ih (15 - (h + d)).toNat (by omega) (s := s + 1) (h := h + d)
            (by omega) (by omega) rfl
          rw [← hz_eq] at this
          simp only [R]
          by_cases h14 : h + d ≤ 14
          · rw [ite_eq_left h14, ite_eq_left hdF]; exact this
          · rw [ite_eq_right h14]; rwa [c3M1Cost_of_le (by omega)] at this
        calc _ ≤ ENNReal.ofReal (varpi d * A d) * c3OpenBridgeMass n ξ q (s + 1) (h + d) := hsum_le
          _ ≤ ENNReal.ofReal (varpi d * A d) * ENNReal.ofReal (R d) := mul_le_mul_right hrec _
          _ = ENNReal.ofReal (varpi d * (A d * R d)) := by
              rw [← ENNReal.ofReal_mul (mul_nonneg (varpi_nonneg d) hA0), mul_assoc]
    have hR01 : ∀ d : ℤ, R d ∈ Set.Icc (0 : ℝ) 1 := fun d => by
      simp only [R]
      by_cases h14 : h + d ≤ 14
      · rw [ite_eq_left h14]
        by_cases h45 : d ∈ ({4, 5} : Finset ℤ)
        · rw [ite_eq_right (not_not_intro h45)]
          obtain ⟨hg0, hg1⟩ := c3M1Cost_mem_Icc (h + d) (9 * z)
          obtain ⟨hp0, hp1⟩ := c3RampPhi_mem_Icc (z / (2 : ℝ) ^ (h + d))
          exact ⟨by nlinarith, by nlinarith⟩
        · rw [ite_eq_left h45]; exact c3M1Cost_mem_Icc _ _
      · rw [ite_eq_right h14]; exact ⟨zero_le_one, le_rfl⟩
    have hA01 : ∀ d : ℤ, A d ∈ Set.Icc (0 : ℝ) 1 := fun d => by
      simp only [A]; split_ifs
      · exact trCapFactor_mem_Icc _ _
      · exact ⟨zero_le_one, le_rfl⟩
    have hB0 : ∀ d : ℤ, 0 ≤ varpi d * (A d * R d) := fun d =>
      mul_nonneg (varpi_nonneg d) (mul_nonneg (hA01 d).1 (hR01 d).1)
    have hBle : ∀ d : ℤ, varpi d * (A d * R d) ≤ varpi d := fun d =>
      mul_le_of_le_one_right (varpi_nonneg d)
        (by nlinarith [(hA01 d).1, (hA01 d).2, (hR01 d).1, (hR01 d).2])
    have hBsum : HasSum (fun d : ℤ => varpi d * (A d * R d)) (c3M1Cost h z) := by
      set C : ℤ → ℝ := fun d => varpi d * (1 - A d * R d) with hC
      have hCs : HasSum C (∑ d ∈ Icc (2 : ℤ) (17 - h), C d) := by
        apply hasSum_sum_of_ne_finset_zero
        intro d hd
        rw [mem_Icc, not_and_or, not_le, not_le] at hd
        rcases hd with hd | hd
        · simp [hC, varpi_of_le_one (by omega : d ≤ 1)]
        · have hA1 : A d = 1 := by simp only [A]; rw [ite_eq_right (by omega)]
          have hR1 : R d = 1 := by simp only [R]; rw [ite_eq_right (by omega)]
          simp [hC, hA1, hR1]
      have hsub := hasSum_varpi.sub hCs
      rw [c3M1Cost_of_lt hh]
      convert hsub using 1
      · funext d; simp only [hC]; ring
      · congr 1
        refine sum_congr rfl fun d hd => ?_
        rw [mem_Icc] at hd
        simp only [hC, A, ite_eq_left hd.2, R]
    calc c3OpenBridgeMass n ξ q s h
        ≤ ∑' d : ℤ, ENNReal.ofReal (varpi d * (A d * R d)) :=
          hopen_le.trans (ENNReal.tsum_le_tsum hfib)
      _ = ENNReal.ofReal (∑' d : ℤ, varpi d * (A d * R d)) :=
          (ENNReal.ofReal_tsum_of_nonneg hB0
            (summable_varpi.of_nonneg_of_le hB0 hBle)).symm
      _ = ENNReal.ofReal (c3M1Cost h z) := by rw [hBsum.tsum_eq]

/-- Partial white-bridge distance bound for row `(5, 5)`: odd `m` with `m % 32 ∉ {1, 31}` stays
outside the black tolerance `ε_*`. -/
theorem three_div_thirtytwo_sub_le_abs_sub_of_odd_mod32 {m : ℤ} (hm : Odd m)
    (h1 : m % 32 ≠ 1) (h31 : m % 32 ≠ 31) {X : ℝ} (hX : |X - m| ≤ 1 / 10 ^ 6) (k : ℤ) :
    3 / 32 - 1 / 10 ^ 6 ≤ |X / 32 - k| := by
  have hm32 : m % 32 ∈ ({3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29} : Finset ℤ) := by
    rw [Int.odd_iff] at hm
    simp only [mem_insert, mem_singleton]; omega
  have hgapZ : (3 : ℤ) ≤ |m - 32 * k| := by
    have hmod : (m - 32 * k) % 32 = m % 32 := by
      rw [show m - 32 * k = m + (-k) * 32 by ring, Int.add_mul_emod_self_right]
    simp only [mem_insert, mem_singleton] at hm32
    rcases le_or_gt 0 (m - 32 * k) with h0 | h0
    · rw [abs_of_nonneg h0]; omega
    · rw [abs_of_neg h0]; omega
  have hgap : (3 : ℝ) ≤ |(m : ℝ) - 32 * (k : ℝ)| := by exact_mod_cast hgapZ
  have hmp : (3 / 32 : ℝ) ≤ |(m : ℝ) / 32 - (k : ℝ)| := by
    rw [show (m : ℝ) / 32 - (k : ℝ) = ((m : ℝ) - 32 * k) / 32 by ring, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 32), le_div_iff₀ (by norm_num)]
    linarith
  have hxp : |X / 32 - (m : ℝ) / 32| ≤ 1 / 10 ^ 6 := by
    rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 32)]
    linarith [abs_nonneg (X - (m : ℝ))]
  linarith [abs_sub_le ((m : ℝ) / 32) (X / 32) (k : ℝ),
    abs_sub_comm ((m : ℝ) / 32) (X / 32)]

theorem not_bkBlack_of_odd_mod32_cell {y : ℤ × ℤ} {m : ℤ} {X : ℝ} (hm : Odd m)
    (h1 : m % 32 ≠ 1) (h31 : m % 32 ≠ 31) (hX : |X - m| ≤ 1 / 10 ^ 6)
    (hangle : ∃ k : ℤ, bkTheta n ξ y - X / 32 = k) :
    ¬ BkBlack n ξ (epsStar : ℝ) y := by
  obtain ⟨k, hk⟩ := hangle
  refine not_bkBlack_of_lt ?_
  have h := three_div_thirtytwo_sub_le_abs_sub_of_odd_mod32 hm h1 h31 hX (-k)
  rw [Int.cast_neg, show X / 32 - -(k : ℝ) = bkTheta n ξ y by linarith] at h
  exact lt_of_lt_of_le (by norm_num [epsStar_cast]) h

/-- **Unified M1 crossing-set bound.** For every `2 ≤ c ≤ 16`, `1 ≤ o ≤ c`, and `1 ≤ r ≤ 9ω/32`:
`∑_{π ∈ 𝒞_ω(c,o,r)} bw^⊗(π) c3BridgeDiscount(π) ≤ ϖ(c) 𝖱(r-1, ω+o-c) ct^{M1}_{c,o}(9^r M₀)`. -/
theorem BkBlack.tsum_c3CrossingSet_mul_exp_le_c3M1Table {e : ℤ × ℤ}
    (hb : BkBlack n ξ (epsStar : ℝ) e) (hξ : IsResidueUnit ξ) (he : e ∈ bkPoints)
    {ω : ℕ} (hω : (ω : ℤ) = trGap n ξ (epsStar : ℝ) e) (hω224 : 224 ≤ ω) (M₀ : ℤ)
    (hdvd : ∃ k : ℤ, (3 : ℝ) ^ n * M₀ +
      3 ^ n * bkTheta n ξ (bkJ e, (bkCanonTriangle n ξ (epsStar : ℝ) e he).l) = 2 ^ 17 * k)
    {c o : ℤ} {r : ℕ} (hc : 2 ≤ c) (hc16 : c ≤ 16) (ho : 1 ≤ o) (hoc : o ≤ c) (hr : 1 ≤ r)
    (hrω : r ≤ 9 * ω / 32) :
    ∑' π : c3CrossingSet ω c o r, trListWeight π.1 * c3BridgeDiscount n ξ e π.1 ≤
      varpi c * rawMass (r - 1) (ω + o - c) * (c3M1Table c o (9 ^ r * M₀) : ℝ) := by
  set lΔ := (bkCanonTriangle n ξ (epsStar : ℝ) e he).l with hlΔ
  set X : ℝ := M₀ + bkTheta n ξ (bkJ e, lΔ) with hX
  set x : ℝ := 9 ^ r * X with hx_def
  set m : ℤ := 9 ^ r * M₀ with hm_def
  have hωl : bkL e + ω = lΔ := by
    rw [hlΔ, bkCanonTriangle_l, bkColTop_eq_add_trGap, ← hω]
  obtain ⟨hm_odd, hβ⟩ := hb.c3H17_odd_crossing_cell hξ he hω hω224 M₀ hdvd hrω
  have hstep := hb.exp_neg_zStar_mul_chPaidReward_le_c3H17CapFactor hξ he hω hω224 M₀ hdvd hrω
  dsimp only at hstep
  have hangle : ∀ (t : ℕ) (k : ℤ), t ≤ r + 7 → 0 ≤ k → k ≤ 17 →
      ∃ j : ℤ, bkTheta n ξ ((bkJ e, lΔ) + ((t : ℤ), k)) - (9 ^ t * X) / (2 : ℝ) ^ k = j := by
    intro t k ht hk0 hk17
    obtain ⟨j, hj⟩ := hb.exists_c3H17Angle_sub_eq_intCast he M₀ hdvd t k.toNat (by omega)
    exact ⟨j, by rwa [← zpow_natCast (2 : ℝ) k.toNat, Int.toNat_of_nonneg hk0] at hj⟩
  have hfirst : ∑' π : c3CrossingSet ω c o r, trListWeight π.1 * c3BridgeDiscount n ξ e π.1 ≤
      varpi c * rawMass (r - 1) (ω + o - c) * c3M1FirstCost c o m x := by
    have hmass := hasSum_trListWeight_c3CrossingSet ω ho hoc hr
    have hnn_d : ∀ π : c3CrossingSet ω c o r,
        0 ≤ trListWeight π.1 * c3BridgeDiscount n ξ e π.1 :=
      fun π => mul_nonneg (trListWeight_nonneg _) (c3BridgeDiscount_nonneg _ _)
    have hsum_d : Summable (fun π : c3CrossingSet ω c o r =>
        trListWeight π.1 * c3BridgeDiscount n ξ e π.1) :=
      hmass.summable.of_nonneg_of_le hnn_d fun π =>
        mul_le_of_le_one_right (trListWeight_nonneg _) (c3BridgeDiscount_le_one _ _)
    by_cases h45 : c ∈ ({4, 5} : Finset ℤ)
    · set y := (bkJ e, lΔ) + ((r : ℤ), o)
      have hbase := hb.tsum_c3CrossingSet_mul_exp_le_c3H17FirstCost
        hξ he hω hω224 M₀ hdvd hc hc16 ho hoc hr hrω
      rw [c3H17FirstCost_of_mem h45] at hbase
      have hend (π : c3CrossingSet ω c o r) : trPath e π.1 π.1.length = y := by
        rw [trPath_eq_of_mem_c3CrossingSet_of_closing π.2 ho hr (by simpa using h45)]
        unfold y; rw [← hωl]; ext <;> simp [bkJ, bkL, add_assoc]
      have hfac (π : c3CrossingSet ω c o r) :
          trListWeight π.1 * c3BridgeDiscount n ξ e π.1 =
            (trListWeight π.1 * Real.exp (-(zStar : ℝ) * trCount n ξ e π.1 π.1.length)) *
              (trBridgeMass n ξ y).toReal := by
        rw [c3BridgeDiscount, hend, ← mul_assoc]
      simp only [hfac, tsum_mul_right]
      by_cases hjoint : c3M1HasJoint c o m
      · have hwhite : ¬ BkBlack n ξ (epsStar : ℝ) y := by
          rcases hjoint with hnot | ho4 | ⟨hc5, ho5, hne1, hne31⟩
          · exact (hnot h45).elim
          · exact not_bkBlack_of_odd_cell ho ho4 hm_odd hβ
              (hangle r o (by omega) (by omega) (by omega))
          · subst hc5; subst ho5
            have ha5 := hangle r 5 (by omega) (by omega) (by omega)
            rw [show (2 : ℝ) ^ (5 : ℤ) = 32 by norm_num] at ha5
            exact not_bkBlack_of_odd_mod32_cell hm_odd hne1 hne31 hβ ha5
        have hbr : (trBridgeMass n ξ y).toReal ≤ c3M1Cost o (9 * x) := by
          have hm1 : trBridgeMass n ξ y ≤ ENNReal.ofReal (c3M1Cost o (9 * x)) :=
            (trBridgeMass_le_c3OpenBridgeMass_of_white (bkJ e, lΔ) r o hwhite).trans
              (c3OpenBridgeMass_le_c3M1Cost (bkJ e, lΔ) X (r + 7) hstep hangle ho (by omega))
          have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm1
          rwa [ENNReal.toReal_ofReal (c3M1Cost_mem_Icc _ _).1] at hto
        unfold c3M1FirstCost
        rw [ite_eq_left hjoint, ← mul_assoc]
        exact mul_le_mul hbase hbr ENNReal.toReal_nonneg
          (mul_nonneg (mul_nonneg (varpi_nonneg _) (rawMass_nonneg _ _)) (trCapFactor_pos _ _).le)
      · unfold c3M1FirstCost
        rw [ite_eq_right hjoint]
        have htr1 : (trBridgeMass n ξ y).toReal ≤ 1 := by
          simpa using ENNReal.toReal_mono ENNReal.one_ne_top (trBridgeMass_le_one n ξ y)
        exact (mul_le_of_le_one_right
          (tsum_nonneg fun π => mul_nonneg (trListWeight_nonneg _) (Real.exp_pos _).le) htr1).trans
          hbase
    · have hjoint : c3M1HasJoint c o m := Or.inl h45
      unfold c3M1FirstCost
      rw [ite_eq_left hjoint]
      have hS : c3SuffixWords c = c3SuffixWords 2 := by
        rw [c3SuffixWords_of_notMem (by simpa using h45), c3SuffixWords_of_notMem (by norm_num)]
      have hU1 : ∑' u : c3SuffixWords c, ENNReal.ofReal (u.1.map varpi).prod = 1 := by
        rw [hS, ← ENNReal.ofReal_tsum_of_nonneg (fun u => m1_prod_varpi_nonneg _)
          hasSum_prod_varpi_c3SuffixWords_two.summable,
          hasSum_prod_varpi_c3SuffixWords_two.tsum_eq, ENNReal.ofReal_one]
      have hWsum : ENNReal.ofReal (varpi c) *
          ∑' w : {w : List ℤ // w.length = r - 1 ∧ (∀ a ∈ w, 2 ≤ a) ∧ w.sum = ω + o - c},
            ENNReal.ofReal (w.1.map varpi).prod =
          ENNReal.ofReal (varpi c * rawMass (r - 1) (ω + o - c)) := by
        have h1 := tsum_c3CrossingSet_mul_eq ω hc ho hoc hr (fun _ => 1)
        simp only [mul_one] at h1
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun π => trListWeight_nonneg _) hmass.summable,
          hmass.tsum_eq] at h1
        simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, hU1, mul_one] at h1
        exact h1.symm
      have hopen := c3OpenBridgeMass_le_c3M1Cost (bkJ e, lΔ) X (r + 7) hstep hangle
        (s := r) (h := o) ho (by omega)
      have hA_le := hstep r c o (by omega) (by omega) (by omega)
      let Ψ : List ℤ → ℝ≥0∞ := fun v =>
        ENNReal.ofReal (trCapFactor c (x / (2 : ℝ) ^ o)) *
          (ENNReal.ofReal (Real.exp (-(zStar : ℝ) *
              rewardAlong n ξ ((bkJ e, lΔ) + ((r : ℤ), o)) (v.drop r))) *
            trBridgeMass n ξ ((bkJ e, lΔ) + ((r : ℤ) + (v.drop r).length, o + (v.drop r).sum)))
      have hpt_le : ∀ π : c3CrossingSet ω c o r,
          ENNReal.ofReal (trListWeight π.1 * c3BridgeDiscount n ξ e π.1) ≤
            ENNReal.ofReal (trListWeight π.1) * Ψ (c3RawWord π.1) := by
        intro π
        obtain ⟨hπ, hrM, hσ₁, hσ₂⟩ := π.2
        have h1_len : (chBlockPath π.1 π.1.length).1 = (c3RawWord π.1).length := by
          rw [length_c3RawWord, Int.toNat_of_nonneg (chBlockPath_fst_nonneg _ _)]
        have h2_sum : (chBlockPath π.1 π.1.length).2 = (c3RawWord π.1).sum := by
          rw [c3RawWord_eq_flatMap, sum_flatMap_eq_chBlockPath_snd]
        rw [h1_len] at hrM
        rw [trRawSum_eq_sum_take, ← c3RawWord_eq_flatMap] at hσ₁ hσ₂
        set w := (c3RawWord π.1).take (r - 1)
        set u := (c3RawWord π.1).drop r
        have hrz : r ≤ (c3RawWord π.1).length := by exact_mod_cast hrM
        have hlt : r - 1 < (c3RawWord π.1).length := by omega
        have hzc : (c3RawWord π.1)[r - 1] = c := by
          have := List.sum_take_succ (c3RawWord π.1) (r - 1) hlt
          rw [Nat.sub_add_cancel hr, hσ₁, hσ₂] at this
          linarith
        have hraw_eq : c3RawWord π.1 = w ++ c :: u := by
          have := List.take_append_drop (r - 1) (c3RawWord π.1)
          rw [List.drop_eq_getElem_cons hlt, hzc, show r - 1 + 1 = r by omega] at this
          exact this.symm
        have hlen_w : w.length = r - 1 := by simp [w]; omega
        have hsum_w : w.sum = ω + o - c := hσ₁
        have hsum_range_eq : ∀ (p : ℤ × ℤ) (v : List ℤ),
            ∑ i ∈ Finset.range v.length, chPaidReward n ξ (epsStar : ℝ) (v.getD i 0)
              (p + ((i : ℤ) + 1, (v.take (i + 1)).sum)) = rewardAlong n ξ p v := by
          intro p v
          induction v generalizing p with
          | nil => rfl
          | cons d v ih =>
            rw [List.length_cons, Finset.sum_range_succ',
              show rewardAlong n ξ p (d :: v) =
                chPaidReward n ξ (epsStar : ℝ) d (p + (1, d)) +
                  rewardAlong n ξ (p + (1, d)) v from rfl, ← ih]
            refine (add_comm _ _).trans (congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i _ => ?_))
            · simp
            · rw [List.getD_cons_succ, List.take_succ_cons, List.sum_cons]
              congr 1; ext <;> simp <;> ring
        have hcnt : trCount n ξ e π.1 π.1.length = rewardAlong n ξ e (w ++ c :: u) := by
          rw [trCount_eq_sum_flatMap, ← c3RawWord_eq_flatMap, hsum_range_eq, hraw_eq]
        have hrew : rewardAlong n ξ e (w ++ c :: u) =
            rewardAlong n ξ e w +
            (chPaidReward n ξ (epsStar : ℝ) c ((bkJ e, lΔ) + ((r : ℤ), o)) +
              rewardAlong n ξ ((bkJ e, lΔ) + ((r : ℤ), o)) u) := by
          rw [m1_rewardAlong_append, show rewardAlong n ξ (e + ((w.length : ℤ), w.sum)) (c :: u) =
            chPaidReward n ξ (epsStar : ℝ) c (e + ((w.length : ℤ), w.sum) + (1, c)) +
              rewardAlong n ξ (e + ((w.length : ℤ), w.sum) + (1, c)) u from rfl,
            hlen_w, hsum_w]
          have hpt : e + (((r - 1 : ℕ) : ℤ), (ω : ℤ) + o - c) + (1, c) =
              (bkJ e, lΔ) + ((r : ℤ), o) := by
            rw [← hωl]
            ext <;> simp only [bkJ, bkL, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]
              <;> push_cast [Nat.cast_sub hr] <;> ring
          rw [hpt]
        have hend_eq : trPath e π.1 π.1.length =
            (bkJ e, lΔ) + ((r : ℤ) + u.length, o + u.sum) := by
          have hl : (w ++ c :: u).length = r + u.length := by simp [hlen_w]; omega
          have hs : (w ++ c :: u).sum = ω + o + u.sum := by simp [hsum_w]; ring
          have h1 := h1_len
          have h2 := h2_sum
          rw [hraw_eq] at h1 h2
          rw [trPath_def, ← hωl]
          ext
          · simp [bkJ, h1, hl]
          · simp [bkL, h2, hs]; ring
        have hexp_le : Real.exp (-(zStar : ℝ) * trCount n ξ e π.1 π.1.length) ≤
            trCapFactor c (x / (2 : ℝ) ^ o) *
              Real.exp (-(zStar : ℝ) * rewardAlong n ξ ((bkJ e, lΔ) + ((r : ℤ), o)) u) := by
          rw [hcnt, hrew]
          have hz0 : (0 : ℝ) ≤ zStar := by exact_mod_cast zStar_nonneg
          calc _ ≤ Real.exp (-(zStar : ℝ) *
                (chPaidReward n ξ (epsStar : ℝ) c ((bkJ e, lΔ) + ((r : ℤ), o)) +
                  rewardAlong n ξ ((bkJ e, lΔ) + ((r : ℤ), o)) u)) :=
                Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left
                  (le_add_of_nonneg_left (m1_rewardAlong_nonneg e w)) (by linarith))
            _ = Real.exp (-(zStar : ℝ) *
                  chPaidReward n ξ (epsStar : ℝ) c ((bkJ e, lΔ) + ((r : ℤ), o))) *
                Real.exp (-(zStar : ℝ) * rewardAlong n ξ ((bkJ e, lΔ) + ((r : ℤ), o)) u) := by
                rw [mul_add, Real.exp_add]
            _ ≤ _ := mul_le_mul_of_nonneg_right hA_le (Real.exp_pos _).le
        rw [c3BridgeDiscount, hend_eq,
          ENNReal.ofReal_mul (trListWeight_nonneg _),
          ENNReal.ofReal_mul (Real.exp_pos _).le]
        dsimp only [Ψ]
        change ENNReal.ofReal (trListWeight π.1) *
            (ENNReal.ofReal (Real.exp (-(zStar : ℝ) * trCount n ξ e π.1 π.1.length)) *
              ENNReal.ofReal
                (trBridgeMass n ξ ((bkJ e, lΔ) + ((r : ℤ) + u.length, o + u.sum))).toReal) ≤
          ENNReal.ofReal (trListWeight π.1) *
            (ENNReal.ofReal (trCapFactor c (x / (2 : ℝ) ^ o)) *
              (ENNReal.ofReal
                (Real.exp (-(zStar : ℝ) * rewardAlong n ξ ((bkJ e, lΔ) + ((r : ℤ), o)) u)) *
                trBridgeMass n ξ ((bkJ e, lΔ) + ((r : ℤ) + u.length, o + u.sum))))
        rw [← mul_assoc (ENNReal.ofReal (trCapFactor c (x / (2 : ℝ) ^ o))),
          ← ENNReal.ofReal_mul (trCapFactor_pos _ _).le]
        exact mul_le_mul_right (mul_le_mul' (ENNReal.ofReal_le_ofReal hexp_le)
          ENNReal.ofReal_toReal_le) _
      have htot : ENNReal.ofReal
          (∑' π : c3CrossingSet ω c o r, trListWeight π.1 * c3BridgeDiscount n ξ e π.1) ≤
          ENNReal.ofReal (varpi c * rawMass (r - 1) (ω + o - c) *
            (trCapFactor c (x / (2 : ℝ) ^ o) * c3M1Cost o (9 * x))) := by
        rw [ENNReal.ofReal_tsum_of_nonneg hnn_d hsum_d]
        refine (ENNReal.tsum_le_tsum hpt_le).trans ?_
        rw [tsum_c3CrossingSet_mul_eq ω hc ho hoc hr Ψ]
        have hdrop : ∀ (w : {w : List ℤ // w.length = r - 1 ∧ (∀ a ∈ w, 2 ≤ a) ∧ w.sum = ω + o - c})
            (u : List ℤ), (w.1 ++ c :: u).drop r = u := fun w u => by
          have hwlen : w.1.length = r - 1 := w.2.1
          rw [List.drop_append, List.drop_eq_nil_of_le (by rw [hwlen]; omega),
            show r - w.1.length = 1 by rw [hwlen]; omega]
          simp
        calc ENNReal.ofReal (varpi c) *
              ∑' w : {w : List ℤ // w.length = r - 1 ∧ (∀ a ∈ w, 2 ≤ a) ∧ w.sum = ω + o - c},
                ∑' u : c3SuffixWords c, ENNReal.ofReal (w.1.map varpi).prod *
                  ENNReal.ofReal (u.1.map varpi).prod * Ψ (w.1 ++ c :: u.1)
            = ENNReal.ofReal (varpi c) *
              ∑' w : {w : List ℤ // w.length = r - 1 ∧ (∀ a ∈ w, 2 ≤ a) ∧ w.sum = ω + o - c},
                ENNReal.ofReal (w.1.map varpi).prod *
                  (ENNReal.ofReal (trCapFactor c (x / (2 : ℝ) ^ o)) *
                    ∑' u : c3SuffixWords 2,
                      ENNReal.ofReal ((u.1.map varpi).prod *
                        Real.exp (-(zStar : ℝ) *
                          rewardAlong n ξ ((bkJ e, lΔ) + ((r : ℤ), o)) u.1)) *
                      trBridgeMass n ξ ((bkJ e, lΔ) + ((r : ℤ) + u.1.length, o + u.1.sum))) := by
              congr 1; refine tsum_congr fun w => ?_
              rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left,
                show (∑' u : c3SuffixWords c, _) = ∑' u : c3SuffixWords 2, _ from
                  tsum_congr_set_coe (fun u => ENNReal.ofReal (w.1.map varpi).prod *
                    ENNReal.ofReal (u.map varpi).prod * Ψ (w.1 ++ c :: u)) hS]
              refine tsum_congr fun u => ?_
              dsimp only [Ψ]; rw [hdrop w u.1, ENNReal.ofReal_mul (m1_prod_varpi_nonneg _)]
              ac_rfl
          _ = ENNReal.ofReal (varpi c * rawMass (r - 1) (ω + o - c)) *
              (ENNReal.ofReal (trCapFactor c (x / (2 : ℝ) ^ o)) *
                c3OpenBridgeMass n ξ (bkJ e, lΔ) r o) := by
              rw [ENNReal.tsum_mul_right, ← mul_assoc, hWsum]; rfl
          _ ≤ ENNReal.ofReal (varpi c * rawMass (r - 1) (ω + o - c)) *
              (ENNReal.ofReal (trCapFactor c (x / (2 : ℝ) ^ o)) *
                ENNReal.ofReal (c3M1Cost o (9 * x))) :=
              mul_le_mul_right (mul_le_mul_right hopen _) _
          _ = _ := by
              rw [← ENNReal.ofReal_mul (trCapFactor_pos _ _).le,
                ← ENNReal.ofReal_mul (mul_nonneg (varpi_nonneg _) (rawMass_nonneg _ _))]
      exact (ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg (mul_nonneg (varpi_nonneg _) (rawMass_nonneg _ _))
          (mul_nonneg (trCapFactor_pos _ _).le (c3M1Cost_mem_Icc _ _).1))).mp htot
  have hcell := c3M1FirstCost_le_c3M1Table hc16 ho hm_odd hβ
  rw [add_sub_cancel] at hcell
  exact hfirst.trans (mul_le_mul_of_nonneg_left hcell
    (mul_nonneg (varpi_nonneg c) (rawMass_nonneg _ _)))

end CollatzPosDens
