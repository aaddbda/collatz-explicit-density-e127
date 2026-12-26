#!/usr/bin/env python3
"""
Emit all M1 (δ = 1/80) Lean 4 verified data tables, checks, specs, constants, and C3M1Values.lean
into <E127_ROOT>/CollatzPosDens/Case3/.
"""
from fractions import Fraction
import json, math, os, pathlib, sys

SCRIPT_DIR = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(SCRIPT_DIR))
import round52_m1_bridge_tables as m1

E127_ROOT = pathlib.Path(os.environ.get("E127_ROOT", SCRIPT_DIR.parent / "lean"))
OUT_DIR = E127_ROOT / "CollatzPosDens" / "Case3"

print("Running exact M1 (δ = 1/80) generator...", flush=True)
lip, node, rows_raw, S17, D17, S35, D35 = m1.run_m1(1, 80, check_baseline=False)
rows_out = {(c, o): rows_raw[f"{c}_{o}"][:7] for c in range(2, 17) for o in range(1, c + 1)}

# Cross-check against saved round52_e127_constants.json
const = json.loads((SCRIPT_DIR / "round52_e127_constants.json").read_text())
assert S17 == Fraction(int(const["S17_num"]), int(const["S17_den"]))
assert D17 == Fraction(int(const["D17_num"]), int(const["D17_den"]))
assert S35 == Fraction(int(const["S35_num"]), int(const["S35_den"]))
assert D35 == Fraction(int(const["D35_num"]), int(const["D35_den"]))
print("Matched round52_e127_constants.json exactly!", flush=True)

HEADER = """/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/
module

"""

def pack_level(arr):
    words = []
    for blk in range(0, 32768, 256):
        w = 0
        for j in range(256):
            v = arr[blk + j]
            assert 0 <= v < (1 << 32)
            w |= (v << (32 * j))
        words.append(f"0x{w:x}")
    return words

# 1. C3M1DataNodeTabA.lean (levels 1..7) & C3M1DataNodeTabB.lean (levels 8..14)
def emit_node_tab(fname, levels, doc):
    lines = [HEADER + "public import CollatzPosDens.Attr\npublic import Mathlib.Data.List.GetD\n",
             f"/-!\n# {doc}\n-/\n",
             "set_option linter.style.longLine false\n",
             "@[expose] public section\n",
             "namespace CollatzPosDens\n",
             "namespace C3M1Values\n"]
    for h in levels:
        words = pack_level(node[h])
        lines.append(f"/-- The packed M1 values `10^8 cf⁺_{h}(3^J)`, `J < 2^15`. -/")
        lines.append(f"def m1NodeLevel{h} : List ℕ := [")
        for i, w in enumerate(words):
            sep = "," if i + 1 < len(words) else "]"
            lines.append(f"  {w}{sep}")
        lines.append("")
    lines.append("end C3M1Values\nend CollatzPosDens\n")
    (OUT_DIR / fname).write_text("\n".join(lines))

emit_node_tab("C3M1DataNodeTabA.lean", range(1, 8), "M1 table of rounded future costs, levels 1 to 7")
emit_node_tab("C3M1DataNodeTabB.lean", range(8, 15), "M1 table of rounded future costs, levels 8 to 14")
print("Emitted C3M1DataNodeTabA/B.lean", flush=True)

# 2. C3M1DataNodeCheck01..14.lean
for h in range(1, 15):
    hh = f"{h:02d}"
    lines = [HEADER + "public import CollatzPosDens.Attr\npublic import CollatzPosDens.Case3.C3M1DataNode\n",
             f"/-!\n# Checks of the M1 rounded future costs at level {h}\n-/\n",
             "set_option Elab.async false\n",
             "@[expose] public section\n",
             "namespace CollatzPosDens\n",
             "namespace C3M1Values\n"]
    for p in range(16):
        a = 2048 * p
        lines.append(f"theorem m1NodeCheck_{h}_{p} : m1NodeCheck {h} {a} 2048 = true :=")
        lines.append("  m1NodeCheck_of_nodeCheckF (by decide +kernel)\n")
    lines.append(f"theorem m1NodeCheck_{h} : ∀ p < 16, m1NodeCheck {h} (2048 * p) 2048 = true := by")
    lines.append("  intro p hp")
    lines.append("  interval_cases p")
    for p in range(16):
        lines.append(f"  · exact m1NodeCheck_{h}_{p}")
    lines.append("\nend C3M1Values\nend CollatzPosDens\n")
    (OUT_DIR / f"C3M1DataNodeCheck{hh}.lean").write_text("\n".join(lines))
print("Emitted C3M1DataNodeCheck01..14.lean", flush=True)

# 3. C3M1DataNodeSpec.lean
spec_lines = [HEADER + "public import CollatzPosDens.Attr"]
for h in range(1, 15):
    spec_lines.append(f"public import CollatzPosDens.Case3.C3M1DataNodeCheck{h:02d}")
spec_lines.extend(["", "/-!\n# The certified M1 table of rounded future costs\n-/\n",
                   "@[expose] public section\n",
                   "namespace CollatzPosDens\n",
                   "namespace C3M1Values\n",
                   "theorem m1NodeSegOK_2048 : ∀ p < 2 ^ 15 / 2048, C3H17Values.NodeSegOK (2048 * p) 2048 := by",
                   "  unfold C3H17Values.NodeSegOK",
                   "  decide\n"])
for h in range(14, 0, -1):
    spec_lines.append(f"theorem m1NodeSpec_{h} : ∀ (J : ℕ) (σ : ℤ), (σ = 1 ∨ σ = -1) →")
    spec_lines.append(f"    (m1NodeVal {h} (J % 2 ^ 15) : ℚ) = 10 ^ 8 * c3M1Node {h} (σ * 3 ^ J) :=")
    if h == 14:
        ih = "(fun h' h₁ h₂ => absurd h₂ (by omega))"
    else:
        cases = "\n".join(f"      · exact m1NodeSpec_{h2}" for h2 in range(h + 1, 15))
        ih = f"(fun h' h₁ h₂ => by\n      interval_cases h'\n{cases})"
    spec_lines.append(f"  m1NodeVal_spec_of_checks (n := 2048) (by norm_num) (by norm_num) (by norm_num) m1NodeSegOK_2048")
    spec_lines.append(f"    {ih}")
    spec_lines.append(f"    (fun p hp => m1NodeCheck_{h} p (by norm_num at hp; exact hp))\n")
spec_lines.append("theorem m1NodeSpec {h : ℕ} (h₁ : 1 ≤ h) (h₁₄ : h ≤ 14) : ∀ (J : ℕ) (σ : ℤ), (σ = 1 ∨ σ = -1) →")
spec_lines.append("    (m1NodeVal h (J % 2 ^ 15) : ℚ) = 10 ^ 8 * c3M1Node h (σ * 3 ^ J) := by")
spec_lines.append("  interval_cases h")
for h in range(1, 15):
    spec_lines.append(f"  · exact m1NodeSpec_{h}")
spec_lines.append("\nend C3M1Values\nend CollatzPosDens\n")
(OUT_DIR / "C3M1DataNodeSpec.lean").write_text("\n".join(spec_lines))
print("Emitted C3M1DataNodeSpec.lean", flush=True)

# 4. C3M1DataConst.lean
# Exact common denominator for lip[1..15]: lcm of denominators
LIP_DEN = math.lcm(*(lip[h].denominator for h in range(1, 16)))
print(f"Exact M1 lipQ common denominator = {LIP_DEN}", flush=True)
lipN = [0] + [int(lip[h] * LIP_DEN) for h in range(1, 15)] + [0]
assert all(lip[h] == Fraction(lipN[h], LIP_DEN) for h in range(1, 16))

def fmt_q(q: Fraction) -> str:
    return f"({q.numerator} : ℚ)" if q.denominator == 1 else f"({q.numerator} / {q.denominator} : ℚ)"

const_entries = []
for c in range(2, 17):
    for o in range(1, c + 1):
        pn, pd, _, _ = m1.PN_PD[(c, o)]
        adir_q = 10**8 * Fraction(1, 10**6) * (m1.ELL[c] * Fraction(1, 1 << o))
        adir = (adir_q.numerator + adir_q.denominator - 1) // adir_q.denominator
        ajo_q = 10**8 * Fraction(1, 10**6) * (m1.ELL[c] * Fraction(1, 1 << o) + 9 * lip[o])
        ajo = (ajo_q.numerator + ajo_q.denominator - 1) // ajo_q.denominator
        assert adir <= ajo
        const_entries.append((c, o, pn, pd, adir, ajo))

tabA = [e for e in const_entries if e[0] <= 10]
tabB = [e for e in const_entries if 11 <= e[0] <= 13]
tabC = [e for e in const_entries if e[0] >= 14]

def fmt_const_tab(name, entries):
    lines = [f"def {name} : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := ["]
    for i, (c, o, pn, pd, adir, ajo) in enumerate(entries):
        sep = "," if i + 1 < len(entries) else "]"
        lines.append(f"  ({c}, {o}, {pn}, {pd}, {adir}, {ajo}){sep}")
    return "\n".join(lines)

cl = [HEADER +
      "public import CollatzPosDens.Attr\n"
      "public import CollatzPosDens.Case3.C3M1Cost\n"
      "public import CollatzPosDens.Case3.C3H17ValuesDataConst\n",
      "/-!\n# The M1 Lipschitz constants and row constants\n-/\n",
      "@[expose] public section\n",
      "namespace CollatzPosDens\n",
      "namespace C3M1Values\n",
      "open C3H17Values (ellQ ellN ellQ_natCast trLipConst_eq_ellQ trLipConst_3 trLipConst_4\n"
      "  trLipConst_5 trLipConst_6 trLipConst_7 trLipConst_8 trLipConst_9 trLipConst_10\n"
      "  trLipConst_11 trLipConst_12 trLipConst_13 trLipConst_14 trLipConst_15 trLipConst_16\n"
      "  c3PotN c3PacketPotential_eq_c3PotN ceil_natCast_div_eq)\n",
      "def m1LipQ (h : ℤ) : ℚ :=\n  ([" + ",\n    ".join(
          ["(0 : ℚ)"] + [fmt_q(lip[h]) for h in range(1, 15)] + ["(0 : ℚ)"]) +
      "] : List ℚ).getD h.toNat 0\n",
      f"def m1LipN (h : ℕ) : ℕ :=\n  {lipN}.getD h 0\n",
      f"theorem m1LipQ_natCast (h : ℕ) : m1LipQ h = (m1LipN h : ℚ) / {LIP_DEN} := by",
      "  unfold m1LipQ m1LipN",
      "  rw [Int.toNat_natCast]",
      f"  refine Eq.trans ?_ (List.getD_map _ 0 (n := h) (fun x : ℕ => (x : ℚ) / {LIP_DEN}))",
      "  norm_num\n"]

for h in range(14, 0, -1):
    cl.append(f"theorem c3M1Lip_{h} : c3M1Lip {h} = {fmt_q(lip[h])} := by")
    if h == 14:
        cl.append("  rw [c3M1Lip_of_lt (by norm_num)]")
        cl.append("  norm_num [c3RampDelta, c3M1Lip_of_le, Finset.sum_Icc_succ_top, trLipConst_3]")
    else:
        rewrites = ["c3RampDelta", "Finset.sum_Icc_succ_top"] + \
                   [f"c3M1Lip_{h2}" for h2 in range(h + 1, 15)] + \
                   [f"trLipConst_{d}" for d in range(3, 18 - h)]
        cl.append("  rw [c3M1Lip_of_lt (by norm_num)]")
        cl.append(f"  norm_num [{', '.join(rewrites)}]")
    cl.append("")

cl.append("theorem c3M1Lip_eq_m1LipQ {h : ℤ} (h1 : 1 ≤ h) (h15 : h ≤ 15) : c3M1Lip h = m1LipQ h := by")
cl.append("  interval_cases h")
for h in range(1, 15):
    cl.append(f"  · rw [c3M1Lip_{h}]; norm_num [m1LipQ]")
cl.append("  · rw [c3M1Lip_of_le le_rfl]; norm_num [m1LipQ]\n")

cl.append(fmt_const_tab("m1ConstTabA", tabA) + "\n")
cl.append(fmt_const_tab("m1ConstTabB", tabB) + "\n")
cl.append(fmt_const_tab("m1ConstTabC", tabC) + "\n")
cl.append("def m1ConstTab : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := m1ConstTabA ++ m1ConstTabB ++ m1ConstTabC\n")

cl.append("""def M1RowConstOK (e : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Prop :=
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
    100 * (ellN c * """ + str(LIP_DEN) + """ + 9 * m1LipN o * (19110 * 2 ^ o)) ≤
        ajo * (19110 * """ + str(LIP_DEN) + """ * 2 ^ o) ∧
      ajo * (19110 * """ + str(LIP_DEN) + """ * 2 ^ o) <
        100 * (ellN c * """ + str(LIP_DEN) + """ + 9 * m1LipN o * (19110 * 2 ^ o)) + 19110 * """ + str(LIP_DEN) + """ * 2 ^ o ∧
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
  rw [trLipConst_eq_ellQ (by omega) (by omega), c3M1Lip_eq_m1LipQ (by omega) (by omega)]
  refine ⟨h1, fun h => ?_, h3, h4, h5, h6⟩
  rw [h2 h, c3NarrowDeficit, c3PacketDeficit_eq_c3PacketPotential
    (Finset.mem_Icc.2 ⟨by omega, by omega⟩) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)]

end C3M1Values
end CollatzPosDens
""")
(OUT_DIR / "C3M1DataConst.lean").write_text("\n".join(cl))
print("Emitted C3M1DataConst.lean", flush=True)

# 5. C3M1DataRowTab.lean
rt = [HEADER + "public import CollatzPosDens.Attr\npublic import CollatzPosDens.Case3.C3M1DataRow\n",
      "/-!\n# The orbit means and ranges of the 135 M1 rows\n-/\n",
      "@[expose] public section\n",
      "namespace CollatzPosDens\n",
      "namespace C3M1Values\n",
      "def m1RowTab : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := ["]
items = []
for c in range(2, 17):
    for o in range(1, c + 1):
        pd, T1, M1, m1_, T3, M3, m3_ = rows_out[(c, o)]
        items.append(f"  ({c}, {o}, {pd},\n    {T1}, {M1}, {m1_},\n    {T3}, {M3}, {m3_})")
rt.append(",\n".join(items) + "]\n")
rt.append("""def m1RowEntry (c o : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  match m1RowTab.find? (fun e => e.1 == c && e.2.1 == o) with
  | some e => e.2.2
  | none => (1, 0, 0, 0, 0, 0, 0)

def m1MeanVal (s c o : ℤ) : ℚ :=
  let e := m1RowEntry c.toNat o.toNat
  (if s = 1 ∨ s = 7 then e.2.1 else e.2.2.2.2.1 : ℚ) / (2 ^ 14 * (10 ^ 8 * e.1))

def m1RangeVal (s c o : ℤ) : ℚ :=
  let e := m1RowEntry c.toNat o.toNat
  ((if s = 1 ∨ s = 7 then e.2.2.1 else e.2.2.2.2.2.1 : ℚ) -
    (if s = 1 ∨ s = 7 then e.2.2.2.1 else e.2.2.2.2.2.2 : ℚ)) / (2 ^ 14 * (10 ^ 8 * e.1))

theorem m1MeanVal_five (c o : ℤ) : m1MeanVal 5 c o = m1MeanVal 3 c o := by simp [m1MeanVal]
theorem m1MeanVal_seven (c o : ℤ) : m1MeanVal 7 c o = m1MeanVal 1 c o := by simp [m1MeanVal]
theorem m1RangeVal_five (c o : ℤ) : m1RangeVal 5 c o = m1RangeVal 3 c o := by simp [m1RangeVal]
theorem m1RangeVal_seven (c o : ℤ) : m1RangeVal 7 c o = m1RangeVal 1 c o := by simp [m1RangeVal]

def M1RowMR (c o : ℕ) : Prop :=
  ∀ s ∈ ({1, 3, 5, 7} : Finset ℤ),
    c3M1Mean c o s = m1MeanVal s c o ∧ c3M1Range c o s = m1RangeVal s c o

theorem m1RowMR_of_rowEntry {c o pd T1 M1 m1 T3 M3 m3 : ℕ}
    (h : (c3M1Mean c o 1 = (T1 : ℚ) / (2 ^ 14 * (10 ^ 8 * pd)) ∧
      c3M1Range c o 1 = ((M1 : ℚ) - m1) / (2 ^ 14 * (10 ^ 8 * pd))) ∧
    (c3M1Mean c o 3 = (T3 : ℚ) / (2 ^ 14 * (10 ^ 8 * pd)) ∧
      c3M1Range c o 3 = ((M3 : ℚ) - m3) / (2 ^ 14 * (10 ^ 8 * pd))) ∧
    (c3M1Mean c o 5 = (T3 : ℚ) / (2 ^ 14 * (10 ^ 8 * pd)) ∧
      c3M1Range c o 5 = ((M3 : ℚ) - m3) / (2 ^ 14 * (10 ^ 8 * pd))) ∧
    (c3M1Mean c o 7 = (T1 : ℚ) / (2 ^ 14 * (10 ^ 8 * pd)) ∧
      c3M1Range c o 7 = ((M1 : ℚ) - m1) / (2 ^ 14 * (10 ^ 8 * pd))))
    (he : m1RowEntry c o = (pd, T1, M1, m1, T3, M3, m3)) : M1RowMR c o := by
  intro s hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  obtain ⟨⟨a1, b1⟩, ⟨a3, b3⟩, ⟨a5, b5⟩, ⟨a7, b7⟩⟩ := h
  rcases hs with rfl | rfl | rfl | rfl
  · exact ⟨a1.trans (by rw [m1MeanVal, ite_eq_left (by decide), Int.toNat_natCast, Int.toNat_natCast, he]),
           b1.trans (by rw [m1RangeVal, ite_eq_left (by decide), ite_eq_left (by decide), Int.toNat_natCast, Int.toNat_natCast, he])⟩
  · exact ⟨a3.trans (by rw [m1MeanVal, ite_eq_right (by decide), Int.toNat_natCast, Int.toNat_natCast, he]),
           b3.trans (by rw [m1RangeVal, ite_eq_right (by decide), ite_eq_right (by decide), Int.toNat_natCast, Int.toNat_natCast, he])⟩
  · exact ⟨a5.trans (by rw [m1MeanVal_five, m1MeanVal, ite_eq_right (by decide), Int.toNat_natCast, Int.toNat_natCast, he]),
           b5.trans (by rw [m1RangeVal_five, m1RangeVal, ite_eq_right (by decide), ite_eq_right (by decide), Int.toNat_natCast, Int.toNat_natCast, he])⟩
  · exact ⟨a7.trans (by rw [m1MeanVal_seven, m1MeanVal, ite_eq_left (by decide), Int.toNat_natCast, Int.toNat_natCast, he]),
           b7.trans (by rw [m1RangeVal_seven, m1RangeVal, ite_eq_left (by decide), ite_eq_left (by decide), Int.toNat_natCast, Int.toNat_natCast, he])⟩

end C3M1Values
end CollatzPosDens
""")
(OUT_DIR / "C3M1DataRowTab.lean").write_text("\n".join(rt))
print("Emitted C3M1DataRowTab.lean", flush=True)

# 6. C3M1DataRowCheck02..16.lean
const_map = {(c, o): (pn, pd, adir, ajo) for c, o, pn, pd, adir, ajo in const_entries}
for c in range(2, 17):
    cc = f"{c:02d}"
    lines = [HEADER + "public import CollatzPosDens.Attr\npublic import CollatzPosDens.Case3.C3M1DataRow\n",
             f"/-!\n# Checks of the M1 rows with `c = {c}`\n-/\n",
             "set_option Elab.async false\n",
             "@[expose] public section\n",
             "namespace CollatzPosDens\n",
             "namespace C3M1Values\n"]
    for o in range(1, c + 1):
        pn, pd, adir, ajo = const_map[(c, o)]
        pd2, T1, M1, m1_, T3, M3, m3_ = rows_out[(c, o)]
        assert pd == pd2
        lines.append(f"theorem m1RowCheck_{c}_{o} :")
        lines.append(f"    m1RowCheck {c} {o} {pn} {pd} {adir} {ajo}")
        lines.append(f"      {T1} {M1} {m1_}")
        lines.append(f"      {T3} {M3} {m3_} = true :=")
        lines.append("  m1RowCheck_of_rowCheckF (by decide +kernel)\n")
    lines.append("end C3M1Values\nend CollatzPosDens\n")
    (OUT_DIR / f"C3M1DataRowCheck{cc}.lean").write_text("\n".join(lines))
print("Emitted C3M1DataRowCheck02..16.lean", flush=True)

# 7. C3M1DataRowSpecA.lean (2..11) and C3M1DataRowSpecB.lean (12..16)
def emit_row_spec(fname, cs):
    lines = [HEADER +
             "public import CollatzPosDens.Attr\n"
             "public import CollatzPosDens.Case3.C3M1DataRowTab\n"
             "public import CollatzPosDens.Case3.C3M1DataNodeSpec\n"
             "public import CollatzPosDens.Case3.C3M1DataConst"]
    for c in cs:
        lines.append(f"public import CollatzPosDens.Case3.C3M1DataRowCheck{c:02d}")
    lines.extend(["", f"/-!\n# The orbit means and ranges of the M1 rows with {cs[0]} ≤ c ≤ {cs[-1]}\n-/\n",
                  "@[expose] public section\n",
                  "namespace CollatzPosDens\n",
                  "namespace C3M1Values\n"])
    for c in cs:
        for o in range(1, c + 1):
            pn, pd, adir, ajo = const_map[(c, o)]
            lines.append(f"theorem m1RowMR_{c}_{o} : M1RowMR {c} {o} := by")
            lines.append(f"  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m1RowConst_spec (c := {c}) (o := {o})")
            lines.append(f"    (pn := {pn}) (pd := {pd}) (adir := {adir}) (ajo := {ajo})")
            lines.append("    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)")
            lines.append("  have h := m1RowSpec_of_rowCheck (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3")
            lines.append(f"    h4 h5 h6 (fun _ => m1NodeSpec (by norm_num) (by norm_num)) m1RowCheck_{c}_{o}")
            lines.append("  exact m1RowMR_of_rowEntry h (by decide +kernel)\n")
    lines.append("end C3M1Values\nend CollatzPosDens\n")
    (OUT_DIR / fname).write_text("\n".join(lines))

emit_row_spec("C3M1DataRowSpecA.lean", list(range(2, 12)))
emit_row_spec("C3M1DataRowSpecB.lean", list(range(12, 17)))
print("Emitted C3M1DataRowSpecA/B.lean", flush=True)

# 8. C3M1Values.lean
D_common = math.lcm(*((1 << c) * (1 << 14) * 10**8 * rows_out[(c, o)][0]
                      for c in range(2, 17) for o in range(1, c + 1)))
sum1 = sum((c - 1) * ((1 << 14) * 10**8 * rows_out[(c, o)][0] - rows_out[(c, o)][1]) *
           (D_common // ((1 << c) * (1 << 14) * 10**8 * rows_out[(c, o)][0]))
           for c in range(2, 17) for o in range(1, c + 1))
sum3 = sum((c - 1) * ((1 << 14) * 10**8 * rows_out[(c, o)][0] - rows_out[(c, o)][4]) *
           (D_common // ((1 << c) * (1 << 14) * 10**8 * rows_out[(c, o)][0]))
           for c in range(2, 17) for o in range(1, c + 1))
dsum1 = sum((c - 1) * (rows_out[(c, o)][2] - rows_out[(c, o)][3]) *
            (D_common // ((1 << c) * (1 << 14) * 10**8 * rows_out[(c, o)][0]))
            for c in range(2, 17) for o in range(1, c + 1))
dsum3 = sum((c - 1) * (rows_out[(c, o)][5] - rows_out[(c, o)][6]) *
            (D_common // ((1 << c) * (1 << 14) * 10**8 * rows_out[(c, o)][0]))
            for c in range(2, 17) for o in range(1, c + 1))
assert Fraction(sum1, D_common) == S17
assert Fraction(sum3, D_common) == S35
assert Fraction(dsum1, D_common) == D17
assert Fraction(dsum3, D_common) == D35

dispatch = []
for c in range(2, 17):
    dispatch.append("  · interval_cases o")
    for o in range(1, c + 1):
        dispatch.append(f"    · exact m1RowMR_{c}_{o}")

v_txt = f"""{HEADER}public import CollatzPosDens.Attr
public import CollatzPosDens.Case3.C3M1Cost
public import CollatzPosDens.Case3.C3M1DataRowSpecA
public import CollatzPosDens.Case3.C3M1DataRowSpecB

/-!
# The aggregate M1 deficits and ranges of the four phase classes

Exact certified values of `(c3M1S s, c3M1Delta s)` for `s ∈ {{1, 3, 5, 7}}` (`δ = 1/80`).
-/

@[expose] public section

namespace CollatzPosDens

open Finset

namespace C3M1Values

theorem m1RowMR_all {{c o : ℕ}} (hc2 : 2 ≤ c) (hc : c ≤ 16) (ho1 : 1 ≤ o) (hoc : o ≤ c) :
    M1RowMR c o := by
  interval_cases c
{chr(10).join(dispatch)}

theorem c3M1S_eq_sum {{s : ℤ}} (hs : s ∈ ({{1, 3, 5, 7}} : Finset ℤ)) :
    c3M1S s = ∑ c ∈ Icc (2 : ℤ) 16, ((c : ℚ) - 1) * (2 : ℚ) ^ (-c) *
      ∑ o ∈ Icc (1 : ℤ) c, (1 - m1MeanVal s c o) := by
  unfold c3M1S
  refine sum_congr rfl fun c hc => congrArg _ (sum_congr rfl fun o ho => ?_)
  rw [mem_Icc] at hc ho
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, c = n := ⟨c.toNat, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, o = m := ⟨o.toNat, by omega⟩
  rw [(m1RowMR_all (by omega) (by omega) (by omega) (by omega) s hs).1]

theorem c3M1Delta_eq_sum {{s : ℤ}} (hs : s ∈ ({{1, 3, 5, 7}} : Finset ℤ)) :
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
    2 ^ c.toNat * m1RowDen c o ∣ {D_common} := by
  have htab : ∀ e ∈ m1RowTab, 2 ^ e.1 * (2 ^ 14 * (10 ^ 8 * e.2.2.1)) ∣ {D_common} := by
    decide +kernel
  intro c hc o _
  rw [m1RowDen]
  rcases m1RowEntry_eq_or_mem c.toNat o.toNat with h | ⟨e, he, hce, h⟩
  · rw [h]
    exact (Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 2 (by rw [mem_Icc] at hc; omega)) _).trans
      (by norm_num : 2 ^ 16 * (2 ^ 14 * (10 ^ 8 * 1)) ∣ {D_common})
  · rw [← h, ← hce]
    exact htab e he

def m1RowWt (c o : ℤ) : ℕ := {D_common} / (2 ^ c.toNat * m1RowDen c o)

theorem m1RowSums :
    (∑ c ∈ Icc (2 : ℤ) 16, ∑ o ∈ Icc (1 : ℤ) c,
      (c - 1) * ((m1RowDen c o : ℤ) - (m1RowEntry c.toNat o.toNat).2.1) * m1RowWt c o = {sum1}) ∧
    (∑ c ∈ Icc (2 : ℤ) 16, ∑ o ∈ Icc (1 : ℤ) c,
      (c - 1) * ((m1RowDen c o : ℤ) - (m1RowEntry c.toNat o.toNat).2.2.2.2.1) * m1RowWt c o = {sum3}) ∧
    (∑ c ∈ Icc (2 : ℤ) 16, ∑ o ∈ Icc (1 : ℤ) c,
      (c - 1) * (((m1RowEntry c.toNat o.toNat).2.2.1 : ℤ) -
        (m1RowEntry c.toNat o.toNat).2.2.2.1) * m1RowWt c o = {dsum1}) ∧
    (∑ c ∈ Icc (2 : ℤ) 16, ∑ o ∈ Icc (1 : ℤ) c,
      (c - 1) * (((m1RowEntry c.toNat o.toNat).2.2.2.2.2.1 : ℤ) -
        (m1RowEntry c.toNat o.toNat).2.2.2.2.2.2) * m1RowWt c o = {dsum3}) := by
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
    ∑ o ∈ Icc (1 : ℤ) c, (1 - m1MeanVal 1 c o) = {S17.numerator} / {S17.denominator} := by
  refine (m1_sum_rows_eq_div (fun c o => 1 - m1MeanVal 1 c o)
    (fun c o => (m1RowDen c o : ℤ) - (m1RowEntry c.toNat o.toNat).2.1) m1RowDen _
    (by norm_num) m1RowDen_dvd ?_ _ m1RowSums.1).trans (by norm_num)
  intro c o hb
  rw [m1MeanVal, ite_eq_left (by decide), Int.cast_sub, Int.cast_natCast, Int.cast_natCast, sub_div,
    div_self (Nat.cast_ne_zero.2 hb), m1RowDen]
  push_cast; rfl

theorem sum_m1MeanVal_three : ∑ c ∈ Icc (2 : ℤ) 16, ((c : ℚ) - 1) * (2 : ℚ) ^ (-c) *
    ∑ o ∈ Icc (1 : ℤ) c, (1 - m1MeanVal 3 c o) = {S35.numerator} / {S35.denominator} := by
  refine (m1_sum_rows_eq_div (fun c o => 1 - m1MeanVal 3 c o)
    (fun c o => (m1RowDen c o : ℤ) - (m1RowEntry c.toNat o.toNat).2.2.2.2.1) m1RowDen _
    (by norm_num) m1RowDen_dvd ?_ _ m1RowSums.2.1).trans (by norm_num)
  intro c o hb
  rw [m1MeanVal, ite_eq_right (by decide), Int.cast_sub, Int.cast_natCast, Int.cast_natCast, sub_div,
    div_self (Nat.cast_ne_zero.2 hb), m1RowDen]
  push_cast; rfl

theorem sum_m1RangeVal_one : ∑ c ∈ Icc (2 : ℤ) 16, ((c : ℚ) - 1) * (2 : ℚ) ^ (-c) *
    ∑ o ∈ Icc (1 : ℤ) c, m1RangeVal 1 c o = {D17.numerator} / {D17.denominator} := by
  refine (m1_sum_rows_eq_div (fun c o => m1RangeVal 1 c o)
    (fun c o => ((m1RowEntry c.toNat o.toNat).2.2.1 : ℤ) -
      (m1RowEntry c.toNat o.toNat).2.2.2.1) m1RowDen _
    (by norm_num) m1RowDen_dvd ?_ _ m1RowSums.2.2.1).trans (by norm_num)
  intro c o hb
  rw [m1RangeVal, ite_eq_left (by decide), ite_eq_left (by decide), Int.cast_sub, Int.cast_natCast,
    Int.cast_natCast, m1RowDen]
  push_cast; rfl

theorem sum_m1RangeVal_three : ∑ c ∈ Icc (2 : ℤ) 16, ((c : ℚ) - 1) * (2 : ℚ) ^ (-c) *
    ∑ o ∈ Icc (1 : ℤ) c, m1RangeVal 3 c o = {D35.numerator} / {D35.denominator} := by
  refine (m1_sum_rows_eq_div (fun c o => m1RangeVal 3 c o)
    (fun c o => ((m1RowEntry c.toNat o.toNat).2.2.2.2.2.1 : ℤ) -
      (m1RowEntry c.toNat o.toNat).2.2.2.2.2.2) m1RowDen _
    (by norm_num) m1RowDen_dvd ?_ _ m1RowSums.2.2.2).trans (by norm_num)
  intro c o hb
  rw [m1RangeVal, ite_eq_right (by decide), ite_eq_right (by decide), Int.cast_sub, Int.cast_natCast,
    Int.cast_natCast, m1RowDen]
  push_cast; rfl

end C3M1Values

open C3M1Values in
theorem c3M1S_c3M1Delta_eq {{s : ℤ}} (hs : s ∈ ({{1, 3, 5, 7}} : Finset ℤ)) :
    (c3M1S s, c3M1Delta s) =
      if s ∈ ({{1, 7}} : Finset ℤ) then
        ({S17.numerator} / {S17.denominator}, {D17.numerator} / {D17.denominator})
      else ({S35.numerator} / {S35.denominator}, {D35.numerator} / {D35.denominator}) := by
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
"""
(OUT_DIR / "C3M1Values.lean").write_text(v_txt)
print("Emitted C3M1Values.lean", flush=True)

# 9. Print the exact list of new imports to add to CollatzPosDens.lean
mods = (
    ["C3M1DataNodeTabA", "C3M1DataNodeTabB", "C3M1DataNode"]
    + [f"C3M1DataNodeCheck{h:02d}" for h in range(1, 15)]
    + ["C3M1DataNodeSpec", "C3M1DataConst", "C3M1DataRow", "C3M1DataRowTab"]
    + [f"C3M1DataRowCheck{c:02d}" for c in range(2, 17)]
    + ["C3M1DataRowSpecA", "C3M1DataRowSpecB", "C3M1Values"]
)
print(f"Total new modules emitted: {len(mods)}", flush=True)
