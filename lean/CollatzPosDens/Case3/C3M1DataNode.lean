/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/
module

public import CollatzPosDens.Attr
public import CollatzPosDens.Case3.C3H17ValuesDataNode
public import CollatzPosDens.Case3.C3M1DataNodeTabA
public import CollatzPosDens.Case3.C3M1DataNodeTabB
public import CollatzPosDens.Case3.C3M1Cost

/-!
# Certifying the M1 rounded future costs

For `1 ≤ h ≤ 14` the M1 rounded future cost (`δ = 1/80`) at `z = ± 3^J` is
`10^8 cf⁺_h(z) = ⌈(2^{16} 10^{24} - 10^8 ∑_{d=2}^{17-h} (d - 1) 2^{16-d} (10^{16} - u_d G_d)) /
(2^{16} 10^{16})⌉`, where `u_d = 10^8 Ū_d(z / 2^{h+d})`, and for `h + d ≤ 14`:
* if `d ∉ {4, 5}`, `G_d = 10^8 cf⁺_{h+d}(9 z)`;
* if `d ∈ {4, 5}`, `G_d = ⌈(10^8 p + (10^8 - p) g) / 10^8⌉` with
  `p = phiIntNat (h + d) (3^J mod 2^{h+d})` and `g = 10^8 cf⁺_{h+d}(9 z)`;
and `G_d = 10^8` when `h + d ≥ 15`.

Reuses the cosine/majorant/packing infrastructure from `C3H17ValuesDataNode`.
-/

@[expose] public section

namespace CollatzPosDens

namespace C3M1Values

open Finset
open C3H17Values (packR lane getR chunksR rangeMap zipR mapR allZipR zipAdd1R zipAdd2R
  zipAdd1R_eq zipAdd2R_eq
  uSeg uSegF uSeg_spec uSeg_le nodeW nodeA nodeK NodeSegOK length_uSeg_node
  div_two_pow_eq three_pow_two_pow_fifteen sum_range'_eq_sum_range sum_Icc_two_eq
  getD_zipR getD_mapR getD_rangeMap length_rangeMap cosPer
  natMin natMin_eq packR_lt lane_lane lane_packR add_shiftLeft_eq lane_add_mul lane_div
  chunksR_eq getD_map_range getR_eq ceilDiv_cast zipR_eq mapR_eq allZipR_getD
  uSegF_eq)

/-! ### Fast modular exponentiation `3^a mod m` and stepped `phiSeg` -/

/-- Binary modular exponentiation `acc * base^n mod m` bounded by `fuel` halvings. -/
def powMod3Fuel (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, n, base, acc =>
      powMod3Fuel m fuel (Nat.div n 2) (Nat.mod (Nat.mul base base) m)
        (cond (Nat.beq (Nat.mod n 2) 1) (Nat.mod (Nat.mul acc base) m) acc)

/-- `powMod3Fuel m fuel n base acc = (acc * base ^ n) % m` for `n < 2 ^ fuel`. -/
theorem powMod3Fuel_eq (m : ℕ) : ∀ (fuel n base acc : ℕ), n < 2 ^ fuel → acc < m →
    powMod3Fuel m fuel n base acc = (acc * base ^ n) % m
  | 0, n, base, acc, hn, hacc => by
    have hn0 : n = 0 := by norm_num at hn; omega
    subst hn0; simp [powMod3Fuel, Nat.mod_eq_of_lt hacc]
  | fuel + 1, n, base, acc, hn, hacc => by
    have hm : 0 < m := by omega
    have hdiv : n / 2 < 2 ^ fuel := by
      have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
      omega
    have hsplit : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
    have hbase2 : (base * base) % m ≡ base * base [MOD m] := Nat.mod_modEq _ _
    change powMod3Fuel m fuel (n / 2) ((base * base) % m)
      (cond (Nat.beq (n % 2) 1) ((acc * base) % m) acc) = (acc * base ^ n) % m
    by_cases hodd : n % 2 = 1
    · rw [show Nat.beq (n % 2) 1 = true by simp [hodd], Bool.cond_true,
        powMod3Fuel_eq m fuel (n / 2) ((base * base) % m) ((acc * base) % m) hdiv (Nat.mod_lt _ hm)]
      rw [Nat.ModEq] at *
      calc ((acc * base) % m * ((base * base) % m) ^ (n / 2)) % m
          = (acc * base * (base * base) ^ (n / 2)) % m := by
            conv_lhs => rw [Nat.mul_mod, Nat.mod_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod,
              ← Nat.mul_mod]
        _ = (acc * base ^ n) % m := by
            congr 1
            conv_rhs => rw [hsplit, hodd, pow_add, pow_mul]
            ring
    · have heven : n % 2 = 0 := by omega
      rw [show Nat.beq (n % 2) 1 = false by rw [heven]; rfl, Bool.cond_false,
        powMod3Fuel_eq m fuel (n / 2) ((base * base) % m) acc hdiv hacc]
      calc (acc * ((base * base) % m) ^ (n / 2)) % m
          = (acc * (base * base) ^ (n / 2)) % m := by
            conv_lhs => rw [Nat.mul_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
        _ = (acc * base ^ n) % m := by
            congr 1
            conv_rhs => rw [hsplit, heven, add_zero, pow_mul]
            ring

/-- Fast `3^a mod m` for `a < 2^16` and `1 < m`. -/
def powMod3 (m a : ℕ) : ℕ := powMod3Fuel m 16 a (Nat.mod 3 m) (Nat.mod 1 m)

theorem powMod3_eq {m a : ℕ} (hm : 1 < m) (ha : a < 2 ^ 16) : powMod3 m a = 3 ^ a % m := by
  change powMod3Fuel m 16 a (3 % m) (1 % m) = 3 ^ a % m
  rw [powMod3Fuel_eq m 16 a (3 % m) (1 % m) ha (Nat.mod_lt _ (by omega)),
    Nat.mod_eq_of_lt hm, one_mul, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod]

/-- Value of `phiIntNat k r` when `m = 2^k` and `r < m`. -/
def phiValAt (m r : ℕ) : ℕ :=
  cond (Nat.ble (Nat.mul 1000000 (natMin r (Nat.sub m r))) (Nat.mul 37037 m)) 100000000
    (cond (Nat.ble (Nat.mul 49537 m) (Nat.mul 1000000 (natMin r (Nat.sub m r)))) 0
      (Nat.div (Nat.sub (Nat.add (Nat.sub (Nat.mul 396296000 m)
        (Nat.mul 8000000000 (natMin r (Nat.sub m r)))) m) 1) m))

theorem phiValAt_eq_phiIntNat {k r : ℕ} (hr : r < 2 ^ k) :
    phiValAt (2 ^ k) r = phiIntNat k r := by
  unfold phiValAt phiIntNat
  change cond (Nat.ble (1000000 * natMin r (2 ^ k - r)) (37037 * 2 ^ k)) 100000000
      (cond (Nat.ble (49537 * 2 ^ k) (1000000 * natMin r (2 ^ k - r))) 0
        ((396296000 * 2 ^ k - 8000000000 * natMin r (2 ^ k - r) + 2 ^ k - 1) / 2 ^ k)) = _
  simp only [Nat.mod_eq_of_lt hr, natMin_eq, show (10 : ℕ) ^ 6 = 1000000 by norm_num,
    show (10 : ℕ) ^ 8 = 100000000 by norm_num]
  by_cases h1 : 1000000 * min r (2 ^ k - r) ≤ 37037 * 2 ^ k
  · have hb1 : Nat.ble (1000000 * min r (2 ^ k - r)) (37037 * 2 ^ k) = true := by simpa using h1
    simp only [hb1, Bool.cond_true, h1, ite_true]
  · have hb1 : Nat.ble (1000000 * min r (2 ^ k - r)) (37037 * 2 ^ k) = false :=
      Bool.eq_false_iff.2 fun h => h1 (Nat.le_of_ble_eq_true h)
    simp only [hb1, Bool.cond_false, h1, ite_false]
    by_cases h2 : 49537 * 2 ^ k ≤ 1000000 * min r (2 ^ k - r)
    · have hb2 : Nat.ble (49537 * 2 ^ k) (1000000 * min r (2 ^ k - r)) = true := by simpa using h2
      simp only [hb2, Bool.cond_true, h2, ite_true]
    · have hb2 : Nat.ble (49537 * 2 ^ k) (1000000 * min r (2 ^ k - r)) = false :=
        Bool.eq_false_iff.2 fun h => h2 (Nat.le_of_ble_eq_true h)
      simp only [hb2, Bool.cond_false, h2, ite_false]

/-- Stepped generator for `phiValAt m ((r * 3^i) % m)`, `i < n`. -/
def phiSegLoop (m : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, r => phiValAt m r :: phiSegLoop m n (Nat.mod (Nat.mul 3 r) m)

theorem length_phiSegLoop (m : ℕ) : ∀ (n r : ℕ), (phiSegLoop m n r).length = n
  | 0, _ => rfl
  | n + 1, r => by simp [phiSegLoop, length_phiSegLoop m n]

theorem getD_phiSegLoop (m : ℕ) (hm : 0 < m) : ∀ (n r i : ℕ), r < m → i < n →
    (phiSegLoop m n r).getD i 0 = phiValAt m ((r * 3 ^ i) % m)
  | 0, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, r, 0, hr, _ => by simp [phiSegLoop, Nat.mod_eq_of_lt hr]
  | n + 1, r, i + 1, hr, hi => by
    change (phiSegLoop m n ((3 * r) % m)).getD i 0 = phiValAt m ((r * 3 ^ (i + 1)) % m)
    rw [getD_phiSegLoop m hm n ((3 * r) % m) i (Nat.mod_lt _ hm) (by omega)]
    congr 1
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, pow_succ]
    congr 1; ring

/-- The values `phiIntNat k (3^(a + i) mod 2^k)` for `i < n`, computed in `O(n)` steps. -/
def phiSeg (k a n : ℕ) : List ℕ :=
  phiSegLoop (Nat.pow 2 k) n (powMod3 (Nat.pow 2 k) a)

theorem length_phiSeg (k a n : ℕ) : (phiSeg k a n).length = n :=
  length_phiSegLoop _ _ _

theorem getD_phiSeg {k a n i : ℕ} (hk : 1 ≤ k) (ha : a < 2 ^ 16) (hi : i < n) :
    (phiSeg k a n).getD i 0 = phiIntNat k (3 ^ (a + i) % 2 ^ k) := by
  have hm : 1 < 2 ^ k := by
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    omega
  unfold phiSeg
  simp only [Nat.pow_eq]
  rw [getD_phiSegLoop (2 ^ k) (by omega) n (powMod3 (2 ^ k) a) i
    (by rw [powMod3_eq hm ha]; exact Nat.mod_lt _ (by omega)) hi,
    powMod3_eq hm ha, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← pow_add,
    phiValAt_eq_phiIntNat (Nat.mod_lt _ (by omega))]

theorem phiSeg_le {k a n i : ℕ} (hk : 1 ≤ k) (ha : a < 2 ^ 16) (hi : i < n) :
    (phiSeg k a n).getD i 0 ≤ 10 ^ 8 := by
  rw [getD_phiSeg hk ha hi]
  exact phiIntNat_le _ _

/-! ### Exact integer mixing formula `m1MixG` -/

/-- `⌈(10^8 p + (10^8 - p) g) / 10^8⌉` in natural arithmetic. -/
def m1MixG (p g : ℕ) : ℕ :=
  Nat.div (Nat.sub (Nat.add (Nat.add (Nat.mul 100000000 p)
    (Nat.mul (Nat.sub 100000000 p) g)) 100000000) 1) 100000000

theorem m1MixG_le {p g : ℕ} (hp : p ≤ 10 ^ 8) (hg : g ≤ 10 ^ 8) : m1MixG p g ≤ 10 ^ 8 := by
  change (100000000 * p + (100000000 - p) * g + 100000000 - 1) / 100000000 ≤ 10 ^ 8
  have h1 : 100000000 * p + (100000000 - p) * g ≤ 100000000 * 100000000 := by
    calc 100000000 * p + (100000000 - p) * g
        ≤ 100000000 * p + (100000000 - p) * 100000000 :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
      _ = 100000000 * 100000000 := by
          rw [Nat.sub_mul]; have := Nat.mul_le_mul_right 100000000 hp; omega
  omega

theorem c3M1NodeMix_eq_m1MixG {k z : ℤ} {p g : ℕ} {gQ : ℚ}
    (hp : p ≤ 10 ^ 8)
    (hphi : (p : ℚ) = 10 ^ 8 * c3RampPhiUp k z)
    (hg : (g : ℚ) = 10 ^ 8 * gQ) :
    (m1MixG p g : ℚ) = 10 ^ 8 * c3M1NodeMix k z gQ := by
  unfold c3M1NodeMix
  rw [mul_div_cancel₀ _ (by norm_num)]
  have hP : c3RampPhiUp k z = (p : ℚ) / 10 ^ 8 := by rw [hphi]; ring
  have hG : gQ = (g : ℚ) / 10 ^ 8 := by rw [hg]; ring
  have hcast : (10 ^ 8 : ℚ) * (c3RampPhiUp k z + (1 - c3RampPhiUp k z) * gQ) =
      ((100000000 * p + (100000000 - p) * g : ℕ) : ℚ) / ((100000000 : ℕ) : ℚ) := by
    rw [hP, hG, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : p ≤ 100000000)]
    push_cast; field_simp; ring
  rw [hcast, Rat.ceil_natCast_div_natCast, ← ceilDiv_cast _ _ (by norm_num)]
  change (((100000000 * p + (100000000 - p) * g + 100000000 - 1) / 100000000 : ℕ) : ℚ) = _
  push_cast; rfl

/-! ### The M1 node table -/

/-- The packed values of the `14` M1 levels, preceded by an empty level `0`. -/
def m1NodeLevels : List (List ℕ) :=
  [[], m1NodeLevel1, m1NodeLevel2, m1NodeLevel3, m1NodeLevel4, m1NodeLevel5, m1NodeLevel6,
    m1NodeLevel7, m1NodeLevel8, m1NodeLevel9, m1NodeLevel10, m1NodeLevel11, m1NodeLevel12,
    m1NodeLevel13, m1NodeLevel14]

def m1NodeChunk (h q : ℕ) : ℕ := (m1NodeLevels.getD h []).getD q 0

def m1NodeVal (h J : ℕ) : ℕ := lane 32 (m1NodeChunk h (J / 256)) (J % 256)

noncomputable def m1NodeBig1 : ℕ := packR (32 * 256) m1NodeLevel1
@[inherit_doc m1NodeBig1] noncomputable def m1NodeBig2 : ℕ := packR (32 * 256) m1NodeLevel2
@[inherit_doc m1NodeBig1] noncomputable def m1NodeBig3 : ℕ := packR (32 * 256) m1NodeLevel3
@[inherit_doc m1NodeBig1] noncomputable def m1NodeBig4 : ℕ := packR (32 * 256) m1NodeLevel4
@[inherit_doc m1NodeBig1] noncomputable def m1NodeBig5 : ℕ := packR (32 * 256) m1NodeLevel5
@[inherit_doc m1NodeBig1] noncomputable def m1NodeBig6 : ℕ := packR (32 * 256) m1NodeLevel6
@[inherit_doc m1NodeBig1] noncomputable def m1NodeBig7 : ℕ := packR (32 * 256) m1NodeLevel7
@[inherit_doc m1NodeBig1] noncomputable def m1NodeBig8 : ℕ := packR (32 * 256) m1NodeLevel8
@[inherit_doc m1NodeBig1] noncomputable def m1NodeBig9 : ℕ := packR (32 * 256) m1NodeLevel9
@[inherit_doc m1NodeBig1] noncomputable def m1NodeBig10 : ℕ := packR (32 * 256) m1NodeLevel10
@[inherit_doc m1NodeBig1] noncomputable def m1NodeBig11 : ℕ := packR (32 * 256) m1NodeLevel11
@[inherit_doc m1NodeBig1] noncomputable def m1NodeBig12 : ℕ := packR (32 * 256) m1NodeLevel12
@[inherit_doc m1NodeBig1] noncomputable def m1NodeBig13 : ℕ := packR (32 * 256) m1NodeLevel13
@[inherit_doc m1NodeBig1] noncomputable def m1NodeBig14 : ℕ := packR (32 * 256) m1NodeLevel14

noncomputable def m1NodeBigs : List ℕ :=
  [0, m1NodeBig1, m1NodeBig2, m1NodeBig3, m1NodeBig4, m1NodeBig5, m1NodeBig6, m1NodeBig7,
    m1NodeBig8, m1NodeBig9, m1NodeBig10, m1NodeBig11, m1NodeBig12, m1NodeBig13, m1NodeBig14]

theorem getR_m1NodeBigs (h : ℕ) :
    getR 0 m1NodeBigs h = packR (32 * 256) (m1NodeLevels.getD h []) := by
  by_cases hh : h ≤ 14
  · interval_cases h <;> rfl
  · rw [getR_eq, List.getD_eq_default _ _ (by simp [m1NodeBigs]; omega),
      List.getD_eq_default _ _ (by simp [m1NodeLevels]; omega)]
    rfl

theorem m1NodeLevels_ok : ∀ h ∈ List.range 15, (Nat.ble (m1NodeLevels.getD h []).length 128 &&
    (m1NodeLevels.getD h []).all (fun x => Nat.blt x (2 ^ (32 * 256)))) = true := by
  decide +kernel

theorem m1NodeLevels_lt (h : ℕ) {x : ℕ} (hx : x ∈ m1NodeLevels.getD h []) : x < 2 ^ (32 * 256) := by
  by_cases hh : h ≤ 14
  · have := m1NodeLevels_ok h (List.mem_range.2 (by omega))
    rw [Bool.and_eq_true, List.all_eq_true] at this
    have h' := this.2 x hx
    rwa [Nat.blt_eq] at h'
  · rw [List.getD_eq_default _ _ (by simp [m1NodeLevels]; omega)] at hx
    simp at hx

theorem length_m1NodeLevels (h : ℕ) : (m1NodeLevels.getD h []).length ≤ 128 := by
  by_cases hh : h ≤ 14
  · have := m1NodeLevels_ok h (List.mem_range.2 (by omega))
    rw [Bool.and_eq_true, Nat.ble_eq] at this
    exact this.1
  · rw [List.getD_eq_default _ _ (by simp [m1NodeLevels]; omega)]
    simp

theorem lane_getR_m1NodeBigs (h J : ℕ) : lane 32 (getR 0 m1NodeBigs h) J = m1NodeVal h J := by
  have e := lane_lane (w := 32) (packR (32 * 256) (m1NodeLevels.getD h [])) (J / 256)
    (Nat.mod_lt J (show 0 < 256 by norm_num))
  rw [Nat.div_add_mod] at e
  rw [getR_m1NodeBigs, ← e, lane_packR]
  · rfl
  · intro i _
    rw [List.getD_eq_getElem?_getD]
    rcases hx : (m1NodeLevels.getD h [])[i]? with _ | x
    · rw [Option.getD_none]; positivity
    · rw [Option.getD_some]; exact m1NodeLevels_lt h (List.mem_of_getElem? hx)

noncomputable def m1NodeDbl (h : ℕ) : ℕ :=
  getR 0 m1NodeBigs h + getR 0 m1NodeBigs h <<< (32 * 32768)

theorem lane_m1NodeDbl (h : ℕ) {J : ℕ} (hJ : J < 2 ^ 16) :
    lane 32 (m1NodeDbl h) J = m1NodeVal h (J % 2 ^ 15) := by
  have hX : getR 0 m1NodeBigs h < 2 ^ (32 * 32768) := by
    have h1 := packR_lt (w := 32 * 256) (l := m1NodeLevels.getD h [])
      fun x hx => m1NodeLevels_lt h hx
    have h3 : 32 * 256 * (m1NodeLevels.getD h []).length ≤ 32 * 32768 := by
      have := length_m1NodeLevels h; omega
    exact (getR_m1NodeBigs h).trans_lt (lt_of_lt_of_le h1 (pow_le_pow_right₀ (by norm_num) h3))
  unfold m1NodeDbl
  rw [add_shiftLeft_eq, lane_add_mul hX]
  split_ifs with hlt
  · rw [lane_getR_m1NodeBigs, Nat.mod_eq_of_lt (by omega : J < 2 ^ 15)]
  · rw [lane_getR_m1NodeBigs, show J - 32768 = J % 2 ^ 15 by omega]

noncomputable def m1NodeSeg (h s n : ℕ) : List ℕ :=
  chunksR (n / 256) (n % 256) (Nat.shiftRight (m1NodeDbl h) (Nat.mul 32 (Nat.mod s 32768)))

theorem length_m1NodeSeg (h s n : ℕ) : (m1NodeSeg h s n).length = n := by
  rw [m1NodeSeg, chunksR_eq (Nat.mod_lt _ (by norm_num)).le, List.length_map, List.length_range]
  omega

theorem m1NodeSeg_getD {h s n k : ℕ} (hn : n ≤ 2 ^ 15) (hk : k < n) :
    (m1NodeSeg h s n).getD k 0 = m1NodeVal h ((s + k) % 2 ^ 15) := by
  rw [m1NodeSeg, chunksR_eq (Nat.mod_lt _ (by norm_num)).le, getD_map_range _ (by omega)]
  change lane 32 (m1NodeDbl h >>> (32 * (s % 32768))) k = _
  rw [Nat.shiftRight_eq_div_pow, lane_div,
    lane_m1NodeDbl h (by have := Nat.mod_lt s (show 0 < 32768 by norm_num); omega)]
  congr 1; omega

/-! ### `c3M1Node` as an exact natural ceiling division -/

theorem c3M1Node_eq_ceil {h : ℕ} (h1 : 1 ≤ h) (h14 : h ≤ 14) (z : ℤ) (uu gg : ℕ → ℕ)
    (hu : ∀ d ∈ List.range' 2 (16 - h),
      (uu d : ℚ) = 10 ^ 8 * c3H17CapUp d ((z : ℚ) / 2 ^ ((h : ℤ) + d)))
    (hg : ∀ d ∈ List.range' 2 (16 - h), (gg d : ℚ) = 10 ^ 8 *
      (if (h : ℤ) + d ≤ 14 then
        if (d : ℤ) ∉ ({4, 5} : Finset ℤ) then c3M1Node ((h : ℤ) + d) (9 * z)
        else c3M1NodeMix ((h : ℤ) + d) z (c3M1Node ((h : ℤ) + d) (9 * z))
      else 1))
    (hub : ∀ d ∈ List.range' 2 (16 - h), uu d ≤ 10 ^ 8)
    (hgb : ∀ d ∈ List.range' 2 (16 - h), gg d ≤ 10 ^ 8)
    (hA : 10 ^ 8 * ((List.range' 2 (16 - h)).map fun d => nodeW d * (10 ^ 16 - uu d * gg d)).sum ≤
      nodeA) :
    (10 ^ 8 : ℚ) * c3M1Node h z =
      ((nodeA - 10 ^ 8 * ((List.range' 2 (16 - h)).map fun d =>
        nodeW d * (10 ^ 16 - uu d * gg d)).sum + nodeK - 1) / nodeK : ℕ) := by
  set S := ((List.range' 2 (16 - h)).map fun d => nodeW d * (10 ^ 16 - uu d * gg d)).sum with hS
  rw [c3M1Node_of_lt (by omega), sum_Icc_two_eq _ (by omega)]
  have hterm : ∀ d ∈ List.range' 2 (16 - h),
      (((d : ℤ) : ℚ) - 1) * (2 : ℚ) ^ (-(d : ℤ)) *
        (1 - c3H17CapUp d ((z : ℚ) / 2 ^ ((h : ℤ) + d)) *
          (if (h : ℤ) + d ≤ 14 then
            if (d : ℤ) ∉ ({4, 5} : Finset ℤ) then c3M1Node ((h : ℤ) + d) (9 * z)
            else c3M1NodeMix ((h : ℤ) + d) z (c3M1Node ((h : ℤ) + d) (9 * z))
          else 1)) =
      ((nodeW d * (10 ^ 16 - uu d * gg d) : ℕ) : ℚ) / (2 ^ 16 * 10 ^ 16) := by
    intro d hd
    rw [List.mem_range'_1] at hd
    have hug : uu d * gg d ≤ 10 ^ 16 := by
      calc uu d * gg d ≤ 10 ^ 8 * 10 ^ 8 :=
            Nat.mul_le_mul (hub d (List.mem_range'_1.2 hd)) (hgb d (List.mem_range'_1.2 hd))
        _ = 10 ^ 16 := by norm_num
    have hU : c3H17CapUp d ((z : ℚ) / 2 ^ ((h : ℤ) + d)) = (uu d : ℚ) / 10 ^ 8 := by
      rw [hu d (List.mem_range'_1.2 hd)]; ring
    have hG : (if (h : ℤ) + d ≤ 14 then
        if (d : ℤ) ∉ ({4, 5} : Finset ℤ) then c3M1Node ((h : ℤ) + d) (9 * z)
        else c3M1NodeMix ((h : ℤ) + d) z (c3M1Node ((h : ℤ) + d) (9 * z))
      else 1) = (gg d : ℚ) / 10 ^ 8 := by
      rw [hg d (List.mem_range'_1.2 hd)]; ring
    have h2 : (2 : ℚ) ^ (-(d : ℤ)) = 2 ^ (16 - d) / 2 ^ 16 := by
      rw [zpow_neg, zpow_natCast, show (2 : ℚ) ^ 16 = 2 ^ (16 - d) * 2 ^ d by
        rw [← pow_add]; congr 1; omega]
      field_simp
    have hcast : ((nodeW d * (10 ^ 16 - uu d * gg d) : ℕ) : ℚ) =
        ((d : ℚ) - 1) * 2 ^ (16 - d) * (10 ^ 16 - (uu d : ℚ) * gg d) := by
      rw [nodeW, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hug, Nat.cast_sub (show 1 ≤ d by omega)]
      push_cast; ring
    rw [hU, hG, h2, hcast]
    push_cast; field_simp
  have hsum : ((List.range' 2 (16 - h)).map fun d : ℕ =>
      (((d : ℤ) : ℚ) - 1) * (2 : ℚ) ^ (-(d : ℤ)) *
        (1 - c3H17CapUp d ((z : ℚ) / 2 ^ ((h : ℤ) + d)) *
          (if (h : ℤ) + d ≤ 14 then
            if (d : ℤ) ∉ ({4, 5} : Finset ℤ) then c3M1Node ((h : ℤ) + d) (9 * z)
            else c3M1NodeMix ((h : ℤ) + d) z (c3M1Node ((h : ℤ) + d) (9 * z))
          else 1))).sum = (S : ℚ) / (2 ^ 16 * 10 ^ 16) := by
    rw [List.map_congr_left hterm, hS, Nat.cast_list_sum, List.map_map]
    have hdiv : ∀ (l : List ℕ) (f : ℕ → ℕ) (c : ℚ),
        (l.map fun d => ((f d : ℕ) : ℚ) / c).sum = (l.map ((Nat.cast : ℕ → ℚ) ∘ f)).sum / c := by
      intro l f c
      induction l with
      | nil => simp
      | cons x l ih => simp only [List.map_cons, List.sum_cons, ih, add_div, Function.comp]
    exact hdiv _ (fun d => nodeW d * (10 ^ 16 - uu d * gg d)) _
  rw [hsum]
  have hX : (10 ^ 8 : ℚ) * (1 - (S : ℚ) / (2 ^ 16 * 10 ^ 16)) =
      ((nodeA - 10 ^ 8 * S : ℕ) : ℚ) / (nodeK : ℕ) := by
    rw [Nat.cast_sub hA]
    simp only [nodeA, nodeK]
    push_cast; field_simp; ring
  have hK : 0 < nodeK := by unfold nodeK; positivity
  rw [hX, Rat.ceil_natCast_div_natCast,
    ← Int.cast_natCast (R := ℚ) ((nodeA - 10 ^ 8 * S + nodeK - 1) / nodeK),
    ceilDiv_cast _ _ hK]
  push_cast; field_simp

/-! ### The M1 node check and one-pass kernel evaluator -/

def m1NodeHasG (h d : ℕ) : Bool := Nat.ble (h + d) 14
def m1NodeIsClose (d : ℕ) : Bool := d == 4 || d == 5

/-- `zipR` over 3 lists adding into `acc` in one pass. -/
noncomputable def zipAdd3R (f : ℕ → ℕ → ℕ → ℕ) (lu : List ℕ) :
    List ℕ → List ℕ → List ℕ → List ℕ :=
  List.rec (motive := fun _ => List ℕ → List ℕ → List ℕ → List ℕ) (fun _ _ _ => [])
    (fun u _ ih lp lg acc =>
      List.rec (motive := fun _ => List ℕ) []
        (fun p ps _ =>
          List.rec (motive := fun _ => List ℕ) []
            (fun g gs _ =>
              List.rec (motive := fun _ => List ℕ) []
                (fun a as _ => Nat.add (f u p g) a :: ih ps gs as) acc) lg) lp) lu

theorem length_zipAdd3R (f : ℕ → ℕ → ℕ → ℕ) :
    ∀ lu lp lg acc, (zipAdd3R f lu lp lg acc).length =
      min lu.length (min lp.length (min lg.length acc.length))
  | [], _, _, _ => by simp [zipAdd3R]
  | _ :: _, [], _, _ => by simp [zipAdd3R]
  | _ :: _, _ :: _, [], _ => by simp [zipAdd3R]
  | _ :: _, _ :: _, _ :: _, [] => by simp [zipAdd3R]
  | u :: lu, p :: lp, g :: lg, a :: acc => by
    change (Nat.add (f u p g) a :: zipAdd3R f lu lp lg acc).length = _
    simp only [List.length_cons, length_zipAdd3R f lu lp lg acc]
    omega

theorem getD_zipAdd3R (f : ℕ → ℕ → ℕ → ℕ) :
    ∀ (lu lp lg acc : List ℕ) (k : ℕ),
      k < lu.length → k < lp.length → k < lg.length → k < acc.length →
      (zipAdd3R f lu lp lg acc).getD k 0 =
        f (lu.getD k 0) (lp.getD k 0) (lg.getD k 0) + acc.getD k 0
  | [], _, _, _, _, h1, _, _, _ => absurd h1 (Nat.not_lt_zero _)
  | _ :: _, [], _, _, _, _, h2, _, _ => absurd h2 (Nat.not_lt_zero _)
  | _ :: _, _ :: _, [], _, _, _, _, h3, _ => absurd h3 (Nat.not_lt_zero _)
  | _ :: _, _ :: _, _ :: _, [], _, _, _, _, h4 => absurd h4 (Nat.not_lt_zero _)
  | u :: lu, p :: lp, g :: lg, a :: acc, 0, _, _, _, _ => by
    change Nat.add (f u p g) a = f u p g + a; rfl
  | u :: lu, p :: lp, g :: lg, a :: acc, k + 1, h1, h2, h3, h4 => by
    change (zipAdd3R f lu lp lg acc).getD k 0 = _
    exact getD_zipAdd3R f lu lp lg acc k (by simpa using h1) (by simpa using h2)
      (by simpa using h3) (by simpa using h4)

/-- The M1 term list at points `a, …, a + n - 1` of level `h`. -/
noncomputable def m1NodeTerm (h a n d : ℕ) : List ℕ :=
  if d = 2 then
    cond (m1NodeHasG h 2)
      (mapR (fun g => Nat.mul (nodeW 2) (Nat.sub 10000000000000000 (Nat.mul 100000000 g)))
        (m1NodeSeg (h + 2) (a + 2) n))
      (rangeMap (fun _ => 0) n)
  else
    cond (m1NodeHasG h d)
      (cond (m1NodeIsClose d)
        (zipR (fun u pg => Nat.mul (nodeW d) (Nat.sub 10000000000000000 (Nat.mul u pg)))
          (uSeg d (17 - h - d) a n)
          (zipR m1MixG (phiSeg (h + d) a n) (m1NodeSeg (h + d) (a + 2) n)))
        (zipR (fun u g => Nat.mul (nodeW d) (Nat.sub 10000000000000000 (Nat.mul u g)))
          (uSeg d (17 - h - d) a n) (m1NodeSeg (h + d) (a + 2) n)))
      (mapR (fun u => Nat.mul (nodeW d) (Nat.sub 10000000000000000 (Nat.mul u 100000000)))
        (uSeg d (17 - h - d) a n))

noncomputable def m1NodeAcc (h a n : ℕ) : List ℕ :=
  (List.range' 2 (16 - h)).foldr (fun d acc => zipR Nat.add (m1NodeTerm h a n d) acc)
    (rangeMap (fun _ => 0) n)

noncomputable def m1NodeCheck (h a n : ℕ) : Bool :=
  allZipR (fun nv acc => Nat.ble (Nat.mul 100000000 acc) nodeA &&
      Nat.beq nv
        (Nat.div (Nat.sub (Nat.add (Nat.sub nodeA (Nat.mul 100000000 acc)) nodeK) 1) nodeK))
    (m1NodeSeg h a n) (m1NodeAcc h a n)

noncomputable def m1NodeU (h a n d k : ℕ) : ℕ :=
  if d = 2 then 10 ^ 8 else (uSeg d (17 - h - d) a n).getD k 0

noncomputable def m1NodeG (h a n d k : ℕ) : ℕ :=
  if m1NodeHasG h d = true then
    if m1NodeIsClose d = true then
      m1MixG ((phiSeg (h + d) a n).getD k 0) ((m1NodeSeg (h + d) (a + 2) n).getD k 0)
    else (m1NodeSeg (h + d) (a + 2) n).getD k 0
  else 10 ^ 8

theorem length_m1NodeTerm {h a n d : ℕ} (h1 : 1 ≤ h) (hs : NodeSegOK a n) :
    (m1NodeTerm h a n d).length = n := by
  have hu := length_uSeg_node (d := d) h1 hs
  unfold m1NodeTerm
  split_ifs
  · cases m1NodeHasG h 2 <;> simp only [Bool.cond_true, Bool.cond_false]
    · exact length_rangeMap _ _
    · rw [mapR_eq, List.length_map, length_m1NodeSeg]
  · cases m1NodeHasG h d <;> simp only [Bool.cond_true, Bool.cond_false]
    · rw [mapR_eq, List.length_map, hu]
    · cases m1NodeIsClose d <;> simp only [Bool.cond_true, Bool.cond_false]
      · rw [zipR_eq, List.length_zipWith, hu, length_m1NodeSeg, min_self]
      · rw [zipR_eq, List.length_zipWith, hu, zipR_eq, List.length_zipWith,
          length_phiSeg, length_m1NodeSeg, min_self, min_self]

theorem getD_m1NodeTerm {h a n d k : ℕ} (h1 : 1 ≤ h) (hs : NodeSegOK a n) (hk : k < n) :
    (m1NodeTerm h a n d).getD k 0 =
      nodeW d * (10 ^ 16 - m1NodeU h a n d k * m1NodeG h a n d k) := by
  have hu := length_uSeg_node (d := d) h1 hs
  by_cases h2 : d = 2
  · subst h2
    have hU : m1NodeU h a n 2 k = 10 ^ 8 := by simp [m1NodeU]
    have hnc : m1NodeIsClose 2 = false := rfl
    rw [hU]
    unfold m1NodeTerm
    rw [ite_eq_left rfl]
    cases hg : m1NodeHasG h 2 <;> simp only [Bool.cond_true, Bool.cond_false]
    · rw [getD_rangeMap _ hk, m1NodeG, ite_eq_right (by simp [hg])]; norm_num
    · rw [getD_mapR (by rw [length_m1NodeSeg]; exact hk), m1NodeG, ite_eq_left hg,
        ite_eq_right (by simp [hnc])]; rfl
  · have hU : m1NodeU h a n d k = (uSeg d (17 - h - d) a n).getD k 0 := by simp [m1NodeU, h2]
    rw [hU]
    unfold m1NodeTerm
    rw [ite_eq_right h2]
    cases hg : m1NodeHasG h d <;> simp only [Bool.cond_true, Bool.cond_false]
    · rw [getD_mapR (by rw [hu]; exact hk), m1NodeG, ite_eq_right (by simp [hg])]; rfl
    · cases hc : m1NodeIsClose d <;> simp only [Bool.cond_true, Bool.cond_false]
      · rw [getD_zipR (by rw [hu]; exact hk) (by rw [length_m1NodeSeg]; exact hk), m1NodeG,
          ite_eq_left hg, ite_eq_right (by simp [hc])]; rfl
      · rw [getD_zipR (by rw [hu]; exact hk)
            (by rw [zipR_eq, List.length_zipWith, length_phiSeg, length_m1NodeSeg, min_self]
                exact hk),
          getD_zipR (by rw [length_phiSeg]; exact hk) (by rw [length_m1NodeSeg]; exact hk),
          m1NodeG, ite_eq_left hg, ite_eq_left hc]; rfl

theorem getD_m1NodeAcc {h a n k : ℕ} (h1 : 1 ≤ h) (hs : NodeSegOK a n) (hk : k < n) :
    (m1NodeAcc h a n).getD k 0 = ((List.range' 2 (16 - h)).map fun d =>
      nodeW d * (10 ^ 16 - m1NodeU h a n d k * m1NodeG h a n d k)).sum := by
  unfold m1NodeAcc
  generalize List.range' 2 (16 - h) = L
  have hlen : ∀ L : List ℕ, (L.foldr (fun d acc => zipR Nat.add (m1NodeTerm h a n d) acc)
      (rangeMap (fun _ => 0) n)).length = n := by
    intro L
    induction L with
    | nil => exact length_rangeMap _ _
    | cons d L ih =>
      rw [List.foldr_cons, zipR_eq, List.length_zipWith, length_m1NodeTerm h1 hs, ih, min_self]
  induction L with
  | nil => rw [List.foldr_nil, getD_rangeMap _ hk]; simp
  | cons d L ih =>
    rw [List.foldr_cons, getD_zipR (by rw [length_m1NodeTerm h1 hs]; exact hk)
      (by rw [hlen]; exact hk), ih, getD_m1NodeTerm h1 hs hk, List.map_cons, List.sum_cons]
    rfl

theorem m1NodeVal_le {h J : ℕ} {σ : ℤ}
    (hspec : (m1NodeVal h (J % 2 ^ 15) : ℚ) = 10 ^ 8 * c3M1Node h (σ * 3 ^ J)) :
    m1NodeVal h (J % 2 ^ 15) ≤ 10 ^ 8 := by
  have := c3M1Node_le_one h (σ * 3 ^ J)
  have : (m1NodeVal h (J % 2 ^ 15) : ℚ) ≤ 10 ^ 8 := by rw [hspec]; nlinarith
  exact_mod_cast this

theorem m1NodeVal_of_nodeCheck {h a n : ℕ} (h1 : 1 ≤ h) (h14 : h ≤ 14) (hs : NodeSegOK a n)
    (han : a + n ≤ 2 ^ 15)
    (hhigh : ∀ h', h < h' → h' ≤ 14 → ∀ (J : ℕ) (σ : ℤ), (σ = 1 ∨ σ = -1) →
      (m1NodeVal h' (J % 2 ^ 15) : ℚ) = 10 ^ 8 * c3M1Node h' (σ * 3 ^ J))
    (hcheck : m1NodeCheck h a n = true) {k : ℕ} (hk : k < n) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) :
    (m1NodeVal h (a + k) : ℚ) = 10 ^ 8 * c3M1Node h (σ * 3 ^ (a + k)) := by
  have hc := allZipR_getD hcheck (k := k) (by rw [length_m1NodeSeg]; exact hk)
    (by
      unfold m1NodeAcc
      generalize List.range' 2 (16 - h) = L
      induction L with
      | nil => rw [List.foldr_nil, length_rangeMap]; exact hk
      | cons d L ih =>
        rw [List.foldr_cons, zipR_eq, List.length_zipWith, length_m1NodeTerm h1 hs]; omega)
  rw [m1NodeSeg_getD (by omega) hk, Nat.mod_eq_of_lt (by omega), getD_m1NodeAcc h1 hs hk] at hc
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, Nat.mul_eq, Nat.sub_eq, Nat.add_eq] at hc
  have hG : ∀ d, m1NodeHasG h d = true ↔ h + d ≤ 14 := fun d => by simp [m1NodeHasG]
  have hC : ∀ d, m1NodeIsClose d = true ↔ d = 4 ∨ d = 5 := fun d => by simp [m1NodeIsClose]
  rw [hc.2]
  symm
  refine c3M1Node_eq_ceil h1 h14 (σ * 3 ^ (a + k)) (fun d => m1NodeU h a n d k)
    (fun d => m1NodeG h a n d k) ?_ ?_ ?_ ?_ hc.1
  · intro d hd
    rw [List.mem_range'_1] at hd
    by_cases h2 : d = 2
    · subst h2; simp only [m1NodeU]
      rw [c3H17CapUp_of_not_mem (by omega)]; push_cast; ring
    · simp only [m1NodeU, ite_eq_right h2]
      rcases hs.2 (17 - h - d) (by omega) with h' | h'
      · rw [uSeg_spec (by omega) (by omega) (by omega) hs.1 (Or.inl h') hk hσ,
          div_two_pow_eq (v := 17 - h - d) (by omega)]
      · rw [uSeg_spec (by omega) (by omega) (by omega) hs.1 (Or.inr h') hk hσ,
          div_two_pow_eq (v := 17 - h - d) (by omega)]
  · intro d hd
    rw [List.mem_range'_1] at hd
    simp only [m1NodeG]
    by_cases hg : m1NodeHasG h d = true
    · rw [ite_eq_left hg]
      have hd14 : h + d ≤ 14 := (hG d).1 hg
      rw [ite_eq_left (by omega : (h : ℤ) + d ≤ 14)]
      by_cases hcl : m1NodeIsClose d = true
      · rw [ite_eq_left hcl]
        have hd45 : d = 4 ∨ d = 5 := (hC d).1 hcl
        have hmem : (d : ℤ) ∈ ({4, 5} : Finset ℤ) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]; omega
        rw [ite_eq_right (not_not_intro hmem),
          getD_phiSeg (by omega) (by omega) hk, m1NodeSeg_getD (by omega) hk,
          show a + 2 + k = a + k + 2 by omega]
        refine c3M1NodeMix_eq_m1MixG (phiIntNat_le _ _) ?_ ?_
        · exact phiIntNat_three_pow_eq (h + d) (by omega) (a + k) hσ
        · rw [hhigh (h + d) (by omega) hd14 (a + k + 2) σ hσ]
          congr 2; rw [pow_add]; ring
      · rw [ite_eq_right hcl]
        have hd45 : ¬ (d = 4 ∨ d = 5) := fun hh => hcl ((hC d).2 hh)
        have hnmem : (d : ℤ) ∉ ({4, 5} : Finset ℤ) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]; omega
        rw [ite_eq_left hnmem, m1NodeSeg_getD (by omega) hk,
          show a + 2 + k = a + k + 2 by omega,
          hhigh (h + d) (by omega) hd14 (a + k + 2) σ hσ]
        push_cast; rw [pow_add]; ring_nf
    · rw [ite_eq_right hg]
      have hgt : ¬ (h : ℤ) + d ≤ 14 := fun hh => hg ((hG d).2 (by omega))
      rw [ite_eq_right hgt]; push_cast; ring
  · intro d hd
    rw [List.mem_range'_1] at hd
    simp only [m1NodeU]
    split_ifs with h2
    · exact le_rfl
    · rcases hs.2 (17 - h - d) (by omega) with h' | h'
      · exact uSeg_le (by omega) (by omega) (by omega) hs.1 (Or.inl h') hk
      · exact uSeg_le (by omega) (by omega) (by omega) hs.1 (Or.inr h') hk
  · intro d hd
    rw [List.mem_range'_1] at hd
    simp only [m1NodeG]
    split_ifs with hg hcl
    · have hd14 : h + d ≤ 14 := (hG d).1 hg
      refine m1MixG_le (phiSeg_le (by omega) (by omega) hk) ?_
      rw [m1NodeSeg_getD (by omega) hk]
      exact m1NodeVal_le (hhigh (h + d) (by omega) hd14 (a + 2 + k) 1 (Or.inl rfl))
    · have hd14 : h + d ≤ 14 := (hG d).1 hg
      rw [m1NodeSeg_getD (by omega) hk]
      exact m1NodeVal_le (hhigh (h + d) (by omega) hd14 (a + 2 + k) 1 (Or.inl rfl))
    · exact le_rfl

theorem c3M1Node_three_pow_mod (h : ℤ) (σ : ℤ) (J : ℕ) :
    c3M1Node h (σ * 3 ^ J) = c3M1Node h (σ * 3 ^ (J % 2 ^ 15)) := by
  have hd : (2 : ℤ) ^ 17 ∣ 3 ^ J - 3 ^ (J % 2 ^ 15) := by
    have h3 : (3 : ℤ) ^ J = 3 ^ (J % 2 ^ 15) * (3 ^ 2 ^ 15) ^ (J / 2 ^ 15) := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    have hQ := Int.dvd_of_emod_eq_zero three_pow_two_pow_fifteen
    rw [h3]
    generalize (3 : ℤ) ^ 2 ^ 15 = Q at hQ ⊢
    rw [show (3 : ℤ) ^ (J % 2 ^ 15) * Q ^ (J / 2 ^ 15) - 3 ^ (J % 2 ^ 15) =
      3 ^ (J % 2 ^ 15) * (Q ^ (J / 2 ^ 15) - 1) by ring]
    exact dvd_mul_of_dvd_right (dvd_trans hQ (sub_one_dvd_pow_sub_one _ _)) _
  obtain ⟨q, hq⟩ := hd
  rw [show σ * 3 ^ J = σ * 3 ^ (J % 2 ^ 15) + (σ * q) * 2 ^ 17 by linear_combination σ * hq,
    c3M1Node_add_mul_two_pow]

theorem m1NodeVal_spec_of_checks {h n : ℕ} (h1 : 1 ≤ h) (h14 : h ≤ 14) (hn : n ∣ 2 ^ 15)
    (hs : ∀ p < 2 ^ 15 / n, NodeSegOK (n * p) n)
    (hhigh : ∀ h', h < h' → h' ≤ 14 → ∀ (J : ℕ) (σ : ℤ), (σ = 1 ∨ σ = -1) →
      (m1NodeVal h' (J % 2 ^ 15) : ℚ) = 10 ^ 8 * c3M1Node h' (σ * 3 ^ J))
    (hchecks : ∀ p < 2 ^ 15 / n, m1NodeCheck h (n * p) n = true) (J : ℕ) (σ : ℤ)
    (hσ : σ = 1 ∨ σ = -1) :
    (m1NodeVal h (J % 2 ^ 15) : ℚ) = 10 ^ 8 * c3M1Node h (σ * 3 ^ J) := by
  have hn0 : 0 < n := Nat.pos_of_dvd_of_pos hn (by norm_num)
  set J' := J % 2 ^ 15 with hJ'
  have hJ'lt : J' < 2 ^ 15 := Nat.mod_lt _ (by norm_num)
  have hp : J' / n < 2 ^ 15 / n := Nat.div_lt_div_of_lt_of_dvd hn hJ'lt
  have hle : n * (J' / n) + n ≤ 2 ^ 15 := by
    have := Nat.div_mul_cancel hn
    have : (J' / n + 1) * n ≤ 2 ^ 15 / n * n := Nat.mul_le_mul_right _ hp
    nlinarith
  have := m1NodeVal_of_nodeCheck h1 h14 (hs _ hp) hle hhigh (hchecks _ hp)
    (Nat.mod_lt J' hn0) hσ
  rw [Nat.div_add_mod] at this
  rw [this]
  conv_rhs => rw [c3M1Node_three_pow_mod]

/-! ### One-pass node check -/

noncomputable def m1NodeStepF (h a n d : ℕ) (acc : List ℕ) : List ℕ :=
  if d = 2 then
    cond (m1NodeHasG h 2)
      (zipAdd1R (fun g => Nat.mul (nodeW 2) (Nat.sub 10000000000000000 (Nat.mul 100000000 g)))
        (m1NodeSeg (h + 2) (a + 2) n) acc)
      (zipR Nat.add (rangeMap (fun _ => 0) n) acc)
  else
    cond (m1NodeHasG h d)
      (cond (m1NodeIsClose d)
        (zipAdd3R (fun u p g => Nat.mul (nodeW d)
            (Nat.sub 10000000000000000 (Nat.mul u (m1MixG p g))))
          (uSegF d (17 - h - d) a n) (phiSeg (h + d) a n) (m1NodeSeg (h + d) (a + 2) n) acc)
        (zipAdd2R (fun u g => Nat.mul (nodeW d) (Nat.sub 10000000000000000 (Nat.mul u g)))
          (uSegF d (17 - h - d) a n) (m1NodeSeg (h + d) (a + 2) n) acc))
      (zipAdd1R (fun u => Nat.mul (nodeW d) (Nat.sub 10000000000000000 (Nat.mul u 100000000)))
        (uSegF d (17 - h - d) a n) acc)

private theorem zipAdd3R_eq_mix (d : ℕ) (lu lp lg acc : List ℕ) :
    zipAdd3R (fun u p g => Nat.mul (nodeW d)
        (Nat.sub 10000000000000000 (Nat.mul u (m1MixG p g)))) lu lp lg acc =
      zipR Nat.add
        (zipR (fun u pg => Nat.mul (nodeW d) (Nat.sub 10000000000000000 (Nat.mul u pg)))
          lu (zipR m1MixG lp lg)) acc := by
  induction lu generalizing lp lg acc with
  | nil => rfl
  | cons u lu ih =>
    cases lp with
    | nil => rfl
    | cons p lp =>
      cases lg with
      | nil => rfl
      | cons g lg =>
        cases acc with
        | nil => rfl
        | cons a acc =>
          change Nat.add _ a :: zipAdd3R _ lu lp lg acc = Nat.add _ a :: _
          exact congrArg _ (ih lp lg acc)

theorem m1NodeStepF_eq (h a n d : ℕ) (acc : List ℕ) :
    m1NodeStepF h a n d acc = zipR Nat.add (m1NodeTerm h a n d) acc := by
  unfold m1NodeStepF m1NodeTerm
  split_ifs <;> cases m1NodeHasG h _ <;> cases m1NodeIsClose d <;>
    simp only [Bool.cond_true, Bool.cond_false, zipAdd1R_eq, zipAdd2R_eq, uSegF_eq,
      zipAdd3R_eq_mix]

noncomputable def m1NodeAccF (h a n : ℕ) : List ℕ :=
  (List.range' 2 (16 - h)).foldr (fun d acc => m1NodeStepF h a n d acc) (rangeMap (fun _ => 0) n)

theorem m1NodeAccF_eq (h a n : ℕ) : m1NodeAccF h a n = m1NodeAcc h a n := by
  unfold m1NodeAccF m1NodeAcc
  simp only [m1NodeStepF_eq]

noncomputable def m1NodeCheckF (h a n : ℕ) : Bool :=
  allZipR (fun nv acc => Nat.ble (Nat.mul 100000000 acc) nodeA &&
      Nat.beq nv
        (Nat.div (Nat.sub (Nat.add (Nat.sub nodeA (Nat.mul 100000000 acc)) nodeK) 1) nodeK))
    (m1NodeSeg h a n) (m1NodeAccF h a n)

theorem m1NodeCheck_of_nodeCheckF {h a n : ℕ} (hc : m1NodeCheckF h a n = true) :
    m1NodeCheck h a n = true := by
  rwa [m1NodeCheckF, m1NodeAccF_eq] at hc

end C3M1Values

end CollatzPosDens
