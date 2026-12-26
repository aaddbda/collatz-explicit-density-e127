#!/usr/bin/env python3
"""
Exact Lean-matching integer & rational M1 smooth-ramp white-bridge generator.
Parses exact cosLevel0..16 from C3H17ValuesDataCosTab.lean (bit-for-bit identical to Lean uSeg)
and exact (c, o, pn, pd) from C3H17ValuesDataConst.lean.
Evaluates exact integer node tables (levels 1..14), exact rational c3H17Lip, exact 135-row table
(126 non-{4,5} + 8 all-odd white-bridge (4,1..4)/(5,1..4) + partial (5,5)),
and exact rational S17, D17, S35, D35 + Round 52 E_tow optimization.
"""
from fractions import Fraction
import json, math, os, pathlib, re, sys

E127_ROOT = pathlib.Path(os.environ.get("E127_ROOT", pathlib.Path(__file__).resolve().parent.parent / "lean"))
EPS_NUM = 37037
EPS_DEN = 10**6
S10_8 = 10**8
S10_16 = 10**16
S10_24 = 10**24
NODE_A = (1 << 16) * S10_24
NODE_K = (1 << 16) * S10_16

# ---- 1. Parse exact cosLevel0..16 from C3H17ValuesDataCosTab.lean ----
cos_txt = (E127_ROOT / "CollatzPosDens/Case3/C3H17ValuesDataCosTab.lean").read_text()
COS_PER = [(1 << (15 - v)) if v <= 14 else 2 for v in range(17)]
COS_LEVELS = []
MASK72 = (1 << 72) - 1
for v in range(17):
    m = re.search(rf"def cosLevel{v} : List ℕ := \[(.*?)\]", cos_txt, re.S)
    assert m, f"cosLevel{v} not found"
    nums = [int(x.strip(), 16) for x in m.group(1).split(",") if x.strip()]
    lanes = []
    for w in nums:
        for k in range(256):
            lanes.append((w >> (72 * k)) & MASK72)
    COS_LEVELS.append(lanes)

# Exact mulExp(d) for d in 1..15: odd part exponent f_d s.t. 2^d - 1 = 2^0 * (2^d - 1) -> 3^f_d ≡ 2^d - 1 (mod 2^17)
#Wait: read exact mulExp from DataU.lean or compute mod 2^17 directly:
# For odd k ≡ 3 (mod 4) or 1 (mod 4): check ± 3^f ≡ 2^d - 1 (mod 2^17)
MUL_EXP = {}
pow3_map = {}
p = 1
for f in range(1 << 15):
    pow3_map[p] = f
    p = (p * 3) % (1 << 17)
for d in range(1, 16):
    val = (1 << d) - 1
    if val in pow3_map:
        MUL_EXP[d] = pow3_map[val]
    else:
        neg_val = ((1 << 17) - val) % (1 << 17)
        assert neg_val in pow3_map, f"d={d} val={val} not in ±<3>"
        MUL_EXP[d] = pow3_map[neg_val]

# ---- 2. Compute exact u(c, o, r_odd) matching Lean uVal bit-for-bit ----
# U_c(± 2^(17-o) * 3^J / 2^17) where v = 17 - o, t = c - 1
def u_val_from_Lambda(t, rad_sum):
    # Lean uVal: (2 * Λ - t * (t - 2) * 10^18) / (100 * t^2) ceiling, then natCeilSqrt, clamp [1526, 10^8]
    # Wait: let's double check exact formula against DataU.lean!
    sub = t * (t - 2) * (10**18)
    num = 2 * rad_sum - sub
    if num <= 0:
        return 1526
    den = 100 * t * t
    q = (num + den - 1) // den
    k = math.isqrt(q)
    if k * k < q:
        k += 1
    return min(S10_8, max(k, 1526))

def get_u_table(c, o):
    # o in 1..16, returns list of length 32768 indexed by J
    t = c - 1
    v = 17 - o
    # Precompute mod 2^o -> J map! Since o <= 16, only 2^(o-1) odd residues exist!
    # Wait: for v + i <= 16, cosLevel[v+i] has period COS_PER[v+i] = 2^(o - i - 2) (or 2).
    # Computing for J in 0..max_per-1 suffices!
    if o == 1:
        max_per = 1
    elif o == 2:
        max_per = 1
    else:
        max_per = 1 << (o - 2)
    vals = []
    # Note: for pairs (i, j) with 0 <= i < j < t:
    # if v + i <= 16: cosLaneAt (v + i) ((J + mulExp(j - i)) % cosPer(v + i))
    # else: 2 * 10^18
    pairs_in = []
    rad_big = 0
    for j in range(t):
        for i in range(j):
            if v + i <= 16:
                vi = v + i
                pairs_in.append((vi, MUL_EXP[j - i], COS_PER[vi]))
            else:
                rad_big += 1
    big_contrib = rad_big * 2 * (10**18)
    for J in range(max_per):
        lam = big_contrib
        for vi, f, per in pairs_in:
            lam += COS_LEVELS[vi][(J + f) % per]
        vals.append(u_val_from_Lambda(t, lam))
    return vals, max_per

print("Precomputing exact u tables from DataCosTab...", flush=True)
U_TAB = {}
for c in range(3, 17):
    for o in range(1, 18):
        U_TAB[(c, o)] = get_u_table(c, o)

def u_at(c, o, J):
    if c == 2:
        return S10_8
    vals, per = U_TAB[(c, o)]
    return vals[J % per]

# ---- 3. Cross-verify U_TAB against existing DataU & RowTab baseline! ----
const_txt = (E127_ROOT / "CollatzPosDens/Case3/C3H17ValuesDataConst.lean").read_text()
ELL = {2: Fraction(0), 3: Fraction(22, 7), 4: Fraction(44, 7), 5: Fraction(99, 7),
       6: Fraction(132, 5), 7: Fraction(154, 3), 8: Fraction(660, 7), 9: Fraction(2475, 14),
       10: Fraction(6820, 21), 11: Fraction(21142, 35), 12: Fraction(1116), 13: Fraction(2079),
       14: Fraction(50292, 13), 15: Fraction(354838, 49), 16: Fraction(94996, 7)}

PN_PD = {}
for m in re.finditer(r"\(\s*(\d+)\s*,\s*(\d+)\s*,\s*(\d+)\s*,\s*(\d+)\s*,\s*(\d+)\s*,\s*(\d+)\s*\)", const_txt):
    c, o, pn, pd, adir, ajo = map(int, m.groups())
    if 2 <= c <= 16 and 1 <= o <= c:
        PN_PD[(c, o)] = (pn, pd, adir, ajo)
assert len(PN_PD) == 135, f"Expected 135 entries in constTab, got {len(PN_PD)}"

# Verify u_at matches existing un-upgraded (4,4) and (16,16) from RowTab!
row_txt = (E127_ROOT / "CollatzPosDens/Case3/C3H17ValuesDataRowTab.lean").read_text()
OLD_ROWS = {}
for m in re.finditer(r"\(\s*(\d+)\s*,\s*(\d+)\s*,\s*(\d+)\s*,\s*(\d+)\s*,\s*(\d+)\s*,\s*(\d+)\s*,\s*(\d+)\s*,\s*(\d+)\s*,\s*(\d+)\s*\)", row_txt):
    vals = tuple(map(int, m.groups()))
    OLD_ROWS[(vals[0], vals[1])] = vals[2:]
assert len(OLD_ROWS) == 135

def varpi(d):
    return Fraction(d - 1, 1 << d)

# Check u_at on row (16, 16) vs exact cosLevel cross-check: we check full baseline below!
POW3_MOD14 = [pow(3, J, 1 << 14) for J in range(32768)]
POW3_MOD5 = [pow(3, J, 32) for J in range(32768)]

def run_m1(delta_num, delta_den, check_baseline=False):
    delta = Fraction(delta_num, delta_den)
    inv_delta = Fraction(delta_den, delta_num)
    eps_plus_delta = Fraction(EPS_NUM, EPS_DEN) + delta
    epd_n, epd_d = eps_plus_delta.numerator, eps_plus_delta.denominator

    # Exact rational Lipschitz constants c3H17Lip h for h = 1..15
    lip = {15: Fraction(0), 16: Fraction(0)}
    if check_baseline:
        for h in range(14, 0, -1):
            s1 = sum(varpi(d) * ELL[d] * Fraction(1, 1 << d) for d in range(3, 18 - h))
            s2 = sum(varpi(d) * lip[h + d] for d in range(2, 16 - h) if d not in (4, 5))
            lip[h] = Fraction(1, 1 << h) * s1 + 9 * s2
    else:
        for h in range(14, 0, -1):
            s1 = sum(varpi(d) * ELL[d] * Fraction(1, 1 << d) for d in range(3, 18 - h))
            s_phi = sum(varpi(d) * inv_delta * Fraction(1, 1 << d)
                        for d in (4, 5) if h + d <= 14)
            s2 = sum(varpi(d) * lip[h + d] for d in range(2, 15 - h))
            lip[h] = Fraction(1, 1 << h) * (s1 + s_phi) + 9 * s2

    # Precompute phi_int[k][r] for k = 1..14, r = odd residue mod 2^k (actually dist_Z depends on min(r, 2^k - r))
    phi_tab = {}
    if not check_baseline:
        # Exact ceil(10^8 * max(0, min(1, (eps + delta - dist/2^k) / delta)))
        # = ceil(10^8 * (epd_n * 2^k - epd_d * dist) * delta_den / (delta_num * epd_d * 2^k))
        for k in range(1, 15):
            mod = 1 << k
            den = delta_num * epd_d * mod
            tab = [0] * mod
            for r in range(1, mod, 2):
                dist = r if r * 2 <= mod else mod - r
                # Check dist/mod <= eps -> 10^6 * dist <= 37037 * mod
                if EPS_DEN * dist <= EPS_NUM * mod:
                    tab[r] = S10_8
                elif epd_d * dist >= epd_n * mod:
                    tab[r] = 0
                else:
                    num = S10_8 * (epd_n * mod - epd_d * dist) * delta_den
                    v = (num + den - 1) // den
                    tab[r] = min(S10_8, max(0, v))
            phi_tab[k] = tab

    # Compute node[h][J] for h = 14..1, J = 0..32767
    NODE_W = {d: (d - 1) * (1 << (16 - d)) for d in range(2, 17)}
    node = {15: [S10_8] * 32768}
    for h in range(14, 0, -1):
        arr = [0] * 32768
        d_max = 17 - h
        # Precompute per-d info
        d_info = []
        for d in range(2, d_max + 1):
            k = h + d
            has_g = (k <= 14) if not check_baseline else (d not in (4, 5) and k <= 14)
            is_45 = (d in (4, 5)) and (k <= 14) and (not check_baseline)
            u_vals, u_per = U_TAB[(d, k)] if d >= 3 else (None, 1)
            d_info.append((d, NODE_W[d], k, has_g, is_45, u_vals, u_per, node.get(k), phi_tab.get(k)))
        for J in range(32768):
            J2 = (J + 2) & 32767
            acc = 0
            for d, wd, k, has_g, is_45, u_vals, u_per, n_k, p_k in d_info:
                u = S10_8 if d == 2 else u_vals[J % u_per]
                if not has_g:
                    g = S10_8
                elif not is_45:
                    g = n_k[J2]
                else:
                    gn = n_k[J2]
                    pk = p_k[POW3_MOD14[J] & ((1 << k) - 1)]
                    # r_int = ceil(10^8 * (pk/10^8 + (1 - pk/10^8)*(gn/10^8)))
                    # = (10^8 * pk + (10^8 - pk) * gn + 10^8 - 1) // 10^8
                    g = (S10_8 * pk + (S10_8 - pk) * gn + S10_8 - 1) // S10_8
                acc += wd * (S10_16 - u * g)
            assert S10_8 * acc <= NODE_A, f"NODE_A violated at h={h}, J={J}"
            arr[J] = (NODE_A - S10_8 * acc + NODE_K - 1) // NODE_K
        node[h] = arr

    # Compute all 135 rows & exact S17, D17, S35, D35
    S17 = Fraction(0)
    D17 = Fraction(0)
    S35 = Fraction(0)
    D35 = Fraction(0)
    rows_out = {}
    def scan(seq):
        T = sum(seq)
        Q = 16384 * T
        mx = Q
        mn = Q
        for x in seq:
            Q = Q + 16384 * x - T
            if Q > mx: mx = Q
            if Q < mn: mn = Q
        return T, mx, mn

    for c in range(2, 17):
        w = varpi(c)
        for o in range(1, c + 1):
            pn, pd, _, _ = PN_PD[(c, o)]
            adir_q = S10_8 * Fraction(1, 10**6) * (ELL[c] * Fraction(1, 1 << o))
            adir = (adir_q.numerator + adir_q.denominator - 1) // adir_q.denominator
            ajo_q = S10_8 * Fraction(1, 10**6) * (ELL[c] * Fraction(1, 1 << o) + 9 * lip[o])
            ajo = (ajo_q.numerator + ajo_q.denominator - 1) // ajo_q.denominator

            u_vals, u_per = U_TAB[(c, o)] if c >= 3 else (None, 1)
            n_o = node[o] if o <= 14 else None
            is_45 = c in (4, 5)
            all_bridge = is_45 and (o <= 4) and (not check_baseline)
            part55 = (c == 5 and o == 5) and (not check_baseline)
            no_joint_default = is_45 and (not all_bridge) and (not part55)

            xs = [0] * 32768
            for J in range(32768):
                u = S10_8 if c == 2 else u_vals[J % u_per]
                g = n_o[(J + 2) & 32767] if n_o is not None else S10_8
                x1 = (u + adir) if c >= 3 else S10_8
                if no_joint_default:
                    x2 = S10_8
                elif part55 and (POW3_MOD5[J] in (1, 31)):
                    x2 = S10_8
                else:
                    x2 = ((u * g + S10_8 - 1) // S10_8) + ajo
                V = x1 if x1 < S10_8 else S10_8
                if x2 < V: V = x2
                Vp = V * pd
                pnp = S10_8 * pn
                xs[J] = Vp if Vp < pnp else pnp

            T1, M1, m1 = scan(xs[0::2])
            T3, M3, m3 = scan(xs[1::2])
            rows_out[f"{c}_{o}"] = (pd, T1, M1, m1, T3, M3, m3, adir, ajo)
            if check_baseline:
                assert (pd, T1, M1, m1, T3, M3, m3) == OLD_ROWS[(c, o)], (
                    f"Baseline mismatch at ({c},{o}): {(pd,T1,M1,m1,T3,M3,m3)} vs {OLD_ROWS[(c,o)]}"
                )
            den = 16384 * S10_8 * pd
            S17 += w * (1 - Fraction(T1, den))
            S35 += w * (1 - Fraction(T3, den))
            D17 += w * Fraction(M1 - m1, den)
            D35 += w * Fraction(M3 - m3, den)

    return lip, node, rows_out, S17, D17, S35, D35

def eval_etow(S17, D17, S35, D35, G_gap=16384, stage_d=7):
    Y_lo = math.floor(math.sqrt(2 * (3 * G_gap - 46)) * 20) / 20.0
    sr = max(1 - float(S17)/4 + float(D17)/Y_lo, 1 - float(S35)/4 + float(D35)/Y_lo) + (65459/16384) * math.exp(-2*G_gap/289)
    eff_sr = max(sr, 0.77**stage_d)
    # Quick exact-ish N_star check at Aexp = 5/2
    tStar_b, pInit_b, Hstar_b, Hpack_b = 168, 169, 500, 33
    qMass, bAn, qPack, Gammapk = 38177/125000, 12500000000/8664339757, 1527079/5000000, 2113/500
    zStar, lc = 133/3125, 157263/100000
    devEta_b, devSigma_b = 1653/125, 383/2500
    Uo_b, Uv_b, Ud_b = 743222777209534/10**20, 27986092430721741/10**20, 13539748627993287/10**20
    Aexp, amix = 2.5, 2.25
    PW = math.exp(zStar * tStar_b - Aexp * lc)
    ccont = (400.0/83.0)**Aexp
    z0 = math.exp(amix * 76034686275/10**12)
    u_b = 1/(z0-1)
    v_b = z0 * (76034686276/10**12) / ((z0-1)**2)
    gamma_b = amix - 0.5
    hst = G_gap // 4 + tStar_b + 1
    best = None
    for k0 in [2100, 2300, 2500, 2700]:
        p1 = pInit_b + (3*k0*(pInit_b+1)+24)//25 + Hstar_b + tStar_b + 1
        u0 = pInit_b + (stage_d - 1)*hst
        if not (pInit_b < u0 <= p1): continue
        for k1 in [550, 600, 650, 700, 750]:
            p2 = p1 + (3*k1*(p1+1)+24)//25 + Hstar_b + tStar_b + 1
            S1 = k1*(p1+1)
            W1 = (3*S1+24)//25 + Hstar_b
            t1 = max(pInit_b + stage_d*hst, u0 + W1 + tStar_b + 1)
            if t1 > p2: continue
            u1 = t1 + (stage_d - 1)*hst
            if not (p1 < u1 <= p2): continue
            Vstar = p2 + 1
            for k2 in [4000, 5000, 6000, 7500]:
                p3 = p2 + (3*k2*(p2+1)+24)//25 + Hstar_b + tStar_b + 1
                S2 = k2*(p2+1)
                W2 = (3*S2+24)//25 + Hstar_b
                t2 = max(t1 + stage_d*hst, u1 + W2 + tStar_b + 1)
                if t2 > p3: continue
                Pstar = p3 + 1
                ps = [pInit_b, p1, p2]
                Ss = [k0*(pInit_b+1), S1, S2]
                tA = [182 + 1174 + devEta_b * x for x in ps]
                Xd = [102 + devSigma_b * x / 4 for x in ps]
                aS = [bAn * Ss[i] - tA[i] - 1 for i in range(3)]
                if any(a <= 0 for a in aS): continue
                cS = [127/40*(2*Xd[i]+1)+tA[i] for i in range(3)]
                Bp = [2*Xd[i]+8/25*tA[i]+1 for i in range(3)]
                rh = [127/40*(Bp[i]+Hpack_b)/aS[i] for i in range(3)]
                eta = [1.0, 0.77, eff_sr, eff_sr**2]
                piAd = sum(eta[i]*(qPack*cS[i]+127/40*(Hpack_b*qPack+Gammapk/4))/aS[i] for i in range(3))
                Esq_n = 49/120*sum(eta[i]*(4*qPack*(Bp[i]+Hpack_b)+Gammapk)*(1+rh[i]) for i in range(3))+1
                base_bud = 1/8000 + qMass/PW + (ccont - 1/PW)*(piAd + qMass*eta[3] + Uo_b + (11/16)**Hpack_b + 2161/2**127 + qMass*(Uv_b+Ud_b))
                if base_bud >= 0.999: continue
                Rm = max(10, math.ceil(Esq_n / (((0.999 - base_bud)/(ccont - 1/PW)) * Vstar)))
                ROmega = Rm * Vstar
                Dsc = 2 + Pstar + (2*ROmega*ROmega + 2)//3
                DF = 2*Dsc + 6
                logBF = Aexp * math.log2(7.5 * DF)
                lo, hi = 7250, 7500
                while lo < hi:
                    mid = (lo + hi)//2
                    lam = logBF*math.log(2) - 12*amix*math.log(2) - gamma_b*mid*math.log(1.01)
                    L_hi = u_b*(12*math.log(2) + mid*math.log(1.01)) + v_b
                    emx = 36*199*(mid**2.5)*L_hi*math.exp(lam)
                    rmx = ((1+1/mid)**3.5)*(1.01**(-gamma_b))
                    rc = ((1+1/mid)**2.5)*(100/101)
                    if lam < 0 and emx/(1-rmx) + 1e-6/(1-rc) < 6/7 - 0.005:
                        hi = mid
                    else:
                        lo = mid + 1
                E_real = math.log2(317/200 * 1668728) + lo * math.log2(1.01)
                if best is None or E_real < best[0]:
                    best = (E_real, lo, sr, Rm, [k0,k1,k2], 1 - base_bud - (ccont-1/PW)*(Esq_n/ROmega + 148/(ROmega*ROmega)))
    return best

if __name__ == "__main__":
    print("Verifying exact bit-for-bit baseline against C3H17ValuesDataRowTab...", flush=True)
    lip0, _, _, S17_0, D17_0, S35_0, D35_0 = run_m1(1, 1, check_baseline=True)
    print(f"BASELINE 135/135 ROWS EXACT BIT-FOR-BIT MATCH! S17={float(S17_0):.9f} D17={float(D17_0):.9f}", flush=True)

    for dn, dd in [(1, 100), (1, 80), (1, 64), (1, 50), (1, 20)]:
        lip, node, rows, S17, D17, S35, D35 = run_m1(dn, dd, check_baseline=False)
        print(f"\n=== delta = {dn}/{dd} === Lip[1]={float(lip[1]):.6f} Lip[4]={float(lip[4]):.6f} Lip[10]={float(lip[10]):.6f}")
        print(f"  S17 = {float(S17):.9f}, D17 = {float(D17):.9f}")
        print(f"  S35 = {float(S35):.9f}, D35 = {float(D35):.9f}")
        for G in [12288, 16384, 18432]:
            Y_lo = math.floor(math.sqrt(2 * (3 * G - 46)) * 20) / 20.0
            sr = max(1 - float(S17)/4 + float(D17)/Y_lo, 1 - float(S35)/4 + float(D35)/Y_lo) + (65459/16384) * math.exp(-2*G/289)
            b = eval_etow(S17, D17, S35, D35, G_gap=G, stage_d=7)
            print(f"  G={G:5d}: sr={sr:.7f} -> {b}")
