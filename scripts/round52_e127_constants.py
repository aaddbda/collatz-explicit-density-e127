#!/usr/bin/env python3
"""
Exact rational / natural-number pre-computation for Round 52 (CPD-7 / E_tow = 127).
Uses M1 smooth-ramp white-bridge recursion with delta = 1/80,
all 8 low closing rows (4,1..4) and (5,1..4) + partial row (5,5),
G_gap = 16384, stage_d = 7, Aexp .b = 5/2, amix .b = 9/4, cap_denom = 75.
Also dumps exact nodeLevel1..14, lipQ, constTab (adir, ajo), rowTab (135 rows),
and S17, D17, S35, D35 to JSON for Lean codegen.
"""
from fractions import Fraction
import json, math, os, pathlib, sys

SCRIPT_DIR = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(SCRIPT_DIR))
import round52_m1_bridge_tables as m1

DELTA_NUM, DELTA_DEN = 1, 80
print(f"Generating exact M1 tables for delta = {DELTA_NUM}/{DELTA_DEN}...", flush=True)
lip, node, rows_out, S17, D17, S35, D35 = m1.run_m1(DELTA_NUM, DELTA_DEN, check_baseline=False)

# ---- Base .b parameters (unchanged from E135/E146) ----
tStar_b = 168
pInit_b = 169
Hstar_b = 500
Hpack_b = 33
alpha_num, alpha_den = 3, 25
qMass = Fraction(38177, 125000)
bAn = Fraction(12500000000, 8664339757)
qPack = Fraction(1527079, 5000000)
Gammapk = Fraction(2113, 500)
zStar = Fraction(133, 3125)
lc = Fraction(157263, 100000)
devEta_b = Fraction(1653, 125)
devSigma_b = Fraction(383, 2500)
Uo_b = Fraction(743222777209534, 10**20)
Uv_b = Fraction(27986092430721741, 10**20)
Ud_b = Fraction(13539748627993287, 10**20)

# ---- New Round 52 parameters ----
G_gap = 16384
stage_d = 7
E_tow = 127
Aexp_b = Fraction(5, 2)
amix_b = Aexp_b - Fraction(1, 4)  # 9/4

# Compute exact stageRate upper bound for G_gap = 16384
Y_lo_num = math.floor(math.sqrt(2 * (3 * G_gap - 46)) * 20)
Y_lo = Fraction(Y_lo_num, 20)
assert Y_lo * Y_lo <= 2 * (3 * G_gap - 46)
assert (Y_lo + Fraction(1, 20))**2 > 2 * (3 * G_gap - 46)
E_pow = 160  # check exp(-2*16384/289) <= 2^-160: 2*16384/289 = 113.38 > 160*ln(2) = 110.9035!
assert 2 * G_gap > 289 * 111  # e^111 > (163/60)^111 > 2^160 check:
assert (Fraction(163, 60)**111) > 2**E_pow
E_hi = Fraction(1, 2**E_pow)

lhs1 = 1 - S17 / 4 + D17 / Y_lo + Fraction(65459, 16384) * E_hi
lhs3 = 1 - S35 / 4 + D35 / Y_lo + Fraction(65459, 16384) * E_hi
sr_micro = math.ceil(max(lhs1, lhs3) * 10**6)
stageRate = Fraction(sr_micro, 10**6)
assert lhs1 < stageRate and lhs3 < stageRate
assert Fraction(77, 100)**stage_d < stageRate < Fraction(77, 100)**(stage_d - 1), (
    float(Fraction(77, 100)**stage_d), float(stageRate), float(Fraction(77, 100)**(stage_d - 1))
)
print(f"stageRate = {stageRate} ({float(stageRate):.6f}), Y_lo = {Y_lo} ({float(Y_lo):.4f}), E_hi = 2^-{E_pow}")

# ---- Exact ccont_b > (400/83)^(5/2) ----
# (400/83)^(5/2) = sqrt((400/83)^5)
ccont_rhs = Fraction(400, 83)**5
ccont_den = 10**8
# need (ccont_num / ccont_den)^2 > ccont_rhs
ccont_sq_num = (ccont_rhs.numerator * ccont_den * ccont_den) // ccont_rhs.denominator + 1
ccont_num = math.isqrt(ccont_sq_num)
while ccont_num * ccont_num * ccont_rhs.denominator <= ccont_rhs.numerator * ccont_den * ccont_den:
    ccont_num += 1
ccont_b = Fraction(ccont_num, ccont_den)
assert ccont_b * ccont_b > ccont_rhs

# ---- Exact xW_b, PW_b ----
xW_b = zStar * tStar_b - Aexp_b * lc
PW_b = sum(xW_b**j / math.factorial(j) for j in range(21))
PW_b_lo = math.floor(PW_b * 10**6)
PW_b_hi = PW_b_lo + 1
assert Fraction(PW_b_lo, 10**6) < PW_b < Fraction(PW_b_hi, 10**6)
print(f"xW_b = {xW_b} ({float(xW_b):.6f}), PW_b in ({PW_b_lo}/1e6, {PW_b_hi}/1e6), ccont_b = {ccont_b}")

# ---- Optimize (Kstar_b, ROmega_mult) for minimal exact N_* ----
rStar_b = 3
hst = G_gap // 4 + tStar_b + 1  # 4265

def exp_num(a, d, n=80):
    q = 1
    for k in range(n):
        q = (k + 1) * d * q + pow(a, k + 1)
    return q

def check_schedule(Kstar_b, ROmega_mult):
    p = [pInit_b]
    for i in range(rStar_b):
        k = Kstar_b[i]
        p.append(p[-1] + (alpha_num * k * (p[-1] + 1) + alpha_den - 1) // alpha_den + Hstar_b + tStar_b + 1)
    Vstar_b = p[rStar_b - 1] + 1
    Pstar_b = p[rStar_b] + 1
    if not (Vstar_b >= 2**18 and Pstar_b < 2**94 and 2**22 <= Pstar_b + 64):
        return None
    S_b = [Kstar_b[i] * (p[i] + 1) for i in range(rStar_b)]
    W_len = [(alpha_num * S_b[i] + alpha_den - 1) // alpha_den + Hstar_b for i in range(rStar_b)]
    deadlines = [p[0]]
    t_in_list = []
    for s in range(rStar_b - 1):
        u_in = deadlines[-1] + (stage_d - 1) * hst
        if not (p[s] < u_in <= p[s + 1]):
            return None
        t_in_list.append(u_in)
        t_next = max(deadlines[-1] + stage_d * hst, u_in + W_len[s + 1] + tStar_b + 1)
        if not (t_next <= p[s + 2]):
            return None
        deadlines.append(t_next)
    ROmega_b = ROmega_mult * Vstar_b
    omegaFar_b = ROmega_b * ROmega_b
    Dsc_b = 2 + Pstar_b + (2 * omegaFar_b + 2) // 3
    DF_b = 2 * Dsc_b + 6
    Dbad_b = (2**21) * (Pstar_b + 64)
    if not (2**43 <= Dbad_b < 2**55 <= Dsc_b and 2**47 <= Dsc_b):
        return None
    # ePiece check
    for idx in range(rStar_b):
        if not (p[idx] + W_len[idx] + 1 <= Pstar_b):
            return None
    a0 = 225 * W_len[0] - 26 * S_b[0]
    d0 = 4608
    m0 = p[0] + 1
    Q0 = exp_num(a0, d0, 80)
    rhs0 = (10**24) * m0 * (d0**80) * math.factorial(80)
    c0 = (rhs0 - 1) // Q0
    if not (c0 * Q0 < rhs0 <= (c0 + 1) * Q0):
        return None
    for idx in [1, 2]:
        a_i = 225 * W_len[idx] - 26 * S_b[idx]
        if Fraction(a_i, 4608) < 600:
            return None
        n_cl = p[idx] - p[idx - 1]
        if (10**24) * n_cl * math.factorial(20) > 600**20:
            return None
    ePiece_b_num = (c0 + 1) + 1 + 1
    ePiece_b = Fraction(ePiece_b_num, 10**24)

    totalAllowance = [182 + 1174 + devEta_b * p[i] for i in range(rStar_b)]
    Xd_p = [102 + devSigma_b * p[i] / 4 for i in range(rStar_b)]
    aStar = [bAn * S_b[i] - totalAllowance[i] - 1 for i in range(rStar_b)]
    if any(a <= 0 for a in aStar):
        return None
    cStar = [Fraction(127, 40) * (2 * Xd_p[i] + 1) + totalAllowance[i] for i in range(rStar_b)]
    B_p = [2 * Xd_p[i] + Fraction(8, 25) * totalAllowance[i] + 1 for i in range(rStar_b)]
    rho_p = [Fraction(127, 40) * (B_p[i] + Hpack_b) / aStar[i] for i in range(rStar_b)]
    eta_b = [Fraction(1), Fraction(77, 100), stageRate, stageRate**2]
    piAd_b = sum(eta_b[i] * (qPack * cStar[i] + Fraction(127, 40) * (Hpack_b * qPack + Gammapk / 4)) / aStar[i] for i in range(rStar_b))
    piAdPlus_b_num = math.ceil(piAd_b * 10**16)
    piAdPlus_b = Fraction(piAdPlus_b_num, 10**16)
    Esq_b = (Fraction(49, 120) * sum(eta_b[i] * (4 * qPack * (B_p[i] + Hpack_b) + Gammapk) * (1 + rho_p[i]) for i in range(rStar_b)) + 1) / ROmega_b
    epsInit_b = Fraction(11, 16)**Hpack_b + Fraction(2161, 2**127) + Fraction(148, omegaFar_b)
    budPlus_b = Fraction(1, 8000) + qMass / PW_b + (ccont_b - 1 / PW_b) * (
        piAdPlus_b + qMass * eta_b[rStar_b] + Esq_b + Uo_b + epsInit_b + qMass * (Uv_b + Ud_b + ePiece_b)
    )
    slack_b = 1 - budPlus_b
    if slack_b <= 0:
        return None
    return {
        "Kstar_b": Kstar_b, "ROmega_mult": ROmega_mult, "p": p, "S_b": S_b, "W_len": W_len,
        "deadlines": deadlines, "t_in_list": t_in_list, "Vstar_b": Vstar_b, "Pstar_b": Pstar_b,
        "ROmega_b": ROmega_b, "omegaFar_b": omegaFar_b, "Dsc_b": Dsc_b, "DF_b": DF_b, "Dbad_b": Dbad_b,
        "a0": a0, "d0": d0, "c0": c0, "ePiece_b_num": ePiece_b_num,
        "piAd_b": float(piAd_b), "piAdPlus_b_num": piAdPlus_b_num,
        "budPlus_b": float(budPlus_b), "slack_b": slack_b,
    }

# Search smallest Dsc_b among feasible (Kstar_b, ROmega_mult)
best_sched = None
for k0 in range(2300, 2901, 100):
    for k1 in range(550, 801, 25):
        for k2 in [5500, 6000, 7500, 9000]:
            for Rm in range(70, 161, 2):
                r = check_schedule([k0, k1, k2], Rm)
                if r and r["slack_b"] > Fraction(1, 2000):
                    if best_sched is None or r["Dsc_b"] < best_sched["Dsc_b"]:
                        best_sched = r
assert best_sched is not None, "No feasible schedule found!"
print(f"Best schedule: K={best_sched['Kstar_b']}, Rm={best_sched['ROmega_mult']}, Dsc_bits={best_sched['Dsc_b'].bit_length()}, slack={float(best_sched['slack_b']):.6f}")

# ---- Exact DFHead & Log2Bstar ----
DF_b = best_sched["DF_b"]
Y15 = 15 * DF_b
e_b = (Y15 // 2).bit_length() - 1
shift = 78 - e_b
assert shift > 0
a_head = (15 * DF_b) << shift
assert Fraction(a_head, 2**shift) <= 15 * DF_b < Fraction(a_head + 1, 2**shift)
u_lo = Fraction(a_head, 2**79)
u_hi = Fraction(a_head + 1, 2**79)

def cf_convergents(frac):
    a, b = frac.numerator, frac.denominator
    convs = []
    p0, p1 = 0, 1
    q0, q1 = 1, 0
    while b:
        k = a // b
        p0, p1 = p1, k * p1 + p0
        q0, q1 = q1, k * q1 + q0
        convs.append(Fraction(p1, q1))
        a, b = b, a - k * b
    return convs

cl = max(c for c in cf_convergents(u_lo) if c <= u_lo and c.denominator < 10**9)
cu = min(c for c in cf_convergents(u_hi) if c >= u_hi and c.denominator < 10**9)

def atanh_bounds(y, n):
    t = (y - 1) / (y + 1)
    s = 2 * sum(Fraction(1, 2*j + 1) * (t**(2*j + 1)) for j in range(n))
    err = Fraction(2) / ((2*n + 1) * (1 - t*t)) * (t**(2*n + 1))
    return s, s + err

lu_lo, _ = atanh_bounds(cl, 11)
_, lu_hi = atanh_bounds(cu, 11)
lu_lo_16 = math.floor(lu_lo * 10**16)
lu_hi_16 = math.ceil(lu_hi * 10**16)
l2_m = Fraction(6931471805599452, 10**16)
l2_p = Fraction(6931471805599454, 10**16)
logBF_lo = Aexp_b * (e_b + Fraction(lu_lo_16, 10**16) / l2_p)
logBF_hi = Aexp_b * (e_b + Fraction(lu_hi_16, 10**16) / l2_m)
logBF_10_lo = math.floor(logBF_lo * 10**10)
logBF_10_hi = math.ceil(logBF_hi * 10**10)
assert Fraction(logBF_10_lo, 10**10) < logBF_lo and logBF_hi < Fraction(logBF_10_hi, 10**10)
assert logBF_10_hi - logBF_10_lo <= 2

# ---- PhBootPowerLower, bootU, bootV for amix_b = 9/4 ----
cbt_log_lo = Fraction(76034686275, 10**12)
cbt_log_hi = Fraction(76034686276, 10**12)
x_boot = amix_b * cbt_log_lo
boot_exp_sum = sum(x_boot**i / math.factorial(i) for i in range(9))
z0_num = math.floor(boot_exp_sum * 10**9)
z0 = Fraction(z0_num, 10**9)
assert z0 > 1
u_b_hi_num = math.ceil((Fraction(1) / (z0 - 1)) * 10**8)
u_b_hi = Fraction(u_b_hi_num, 10**8)
v_b_hi_num = math.ceil((z0 * cbt_log_hi / ((z0 - 1)**2)) * 10**8)
v_b_hi = Fraction(v_b_hi_num, 10**8)

# ---- Exact minimal N_* with cap_denom = 75, d_wd = 59, H_hist = 199 (check 25*wd_total <= 64*75*199) ----
cap_denom = 75
d_wd = 59
K_wd = math.ceil(math.sqrt(32 * 16644 * 10**4 / d_wd))
assert 32 * 16644 * 10**4 <= d_wd * (K_wd**2)
wd_total_coeff = math.ceil(Fraction(K_wd * 401, 100) + Fraction(3, 7))
assert Fraction(K_wd * 401, 100) + Fraction(3, 7) < wd_total_coeff
H_hist = math.ceil(Fraction(25 * wd_total_coeff, 64 * cap_denom))
assert 25 * wd_total_coeff <= 64 * cap_denom * H_hist
assert H_hist <= 5 * cap_denom
bootW = Fraction(15000000, 164241)
assert H_hist * (2 * bootW / (2**24) + Fraction(1, 2)) < 256
assert H_hist <= 512
print(f"Seed constants: cap_denom={cap_denom}, d_wd={d_wd}, K_wd={K_wd}, wd_total={wd_total_coeff}, H_hist={H_hist}")

l2_d15_lo = Fraction(693147180559945, 10**15)
l2_d15_hi = Fraction(693147180559946, 10**15)
lg_d15_lo = Fraction(9950330853168, 10**15)
lg_d15_hi = Fraction(9950330853169, 10**15)

N_star = None
for N_cand in range(7300, 7450):
    gamma_b = amix_b - Fraction(1, 2)  # 7/4
    lam_hi = Fraction(logBF_10_hi, 10**10) * l2_d15_hi - 12 * amix_b * l2_d15_lo - gamma_b * N_cand * lg_d15_lo
    x0_num = math.floor(-lam_hi * 1000)
    x0 = Fraction(x0_num, 1000)
    if not (x0 < -lam_hi): continue
    ex64_sum = sum((x0 / 64)**k / math.factorial(k) for k in range(21))
    ex64_num = math.floor(ex64_sum * 10**6)
    sigma_e16 = math.floor((Fraction(ex64_num, 10**6)**64) / 10**16)
    sigma_val = sigma_e16 * 10**16
    if sigma_val <= 0: continue

    L_hi_raw = u_b_hi * (12 * l2_d15_hi + N_cand * lg_d15_hi) + v_b_hi
    aff_num = math.ceil(L_hi_raw * 10**4) + 1
    sqN_num = math.ceil(math.sqrt(N_cand) * 10**4)
    assert Fraction(sqN_num, 10**4)**2 >= N_cand
    N52_ub = Fraction(N_cand**2 * sqN_num, 10**4)
    emx_ub = 36 * H_hist * N52_ub * Fraction(aff_num, 10**4) / sigma_val
    emx_micro = math.ceil(emx_ub * 10**6)

    ratio_mx = ((1 + 1/N_cand)**3.5) * (1.01**(-float(gamma_b)))
    rho_mx_num = math.ceil((ratio_mx + 1e-6) * 10**6)
    y0_bound = gamma_b * lg_d15_lo - Fraction(7, 2 * N_cand)
    y0_num = math.floor(y0_bound * 10**6)
    S_y0 = sum(Fraction(y0_num, 10**6)**k / math.factorial(k) for k in range(5))
    if not (Fraction(rho_mx_num, 10**6) * S_y0 >= 1): continue

    rho_central_num = math.ceil((((N_cand + 1) / N_cand)**2.5 * (100 / 101) + 1e-6) * 10**6)
    k_cap = N_cand // 56
    cap_pow_neg = 78
    cap_tail_pow = cap_pow_neg + 20 - 34  # 64
    if (101**(28 * k_cap)) * (2**cap_pow_neg) > (2**k_cap) * (100**(28 * k_cap)): continue

    rho_mx_frac = Fraction(rho_mx_num, 10**6)
    rho_central_frac = Fraction(rho_central_num, 10**6)
    tail_main_rat = Fraction(emx_micro, 10**6) / (1 - rho_mx_frac) + Fraction(1, 10**6) / (1 - rho_central_frac)
    gap_to_6_7 = Fraction(6, 7) - tail_main_rat
    if gap_to_6_7 > 0 and Fraction(200) * gap_to_6_7.denominator < gap_to_6_7.numerator * (2**cap_tail_pow):
        # Also verify FcCapSumProp & S05WidthSumBound!
        if cap_denom * (1 + sum(29 + j // 56 + 3 for j in range(N_cand))) < N_cand**2 and \
           16 * d_wd * 69 <= (69 - d_wd) * N_cand:
            N_star = N_cand
            break

assert N_star is not None, "N_star not found!"
k_70 = N_star // 70
assert 70 * k_70 <= N_star and k_70 >= 68 and N_star**5 < 2**68
assert Fraction(1, 2**(k_70 - 42)) <= Fraction(1, 10**6)
c_rat_rhs = 101 * rho_central_num
assert (N_star + 1)**5 * (10**16) < (N_star**5) * (c_rat_rhs**2)
assert (N_star + 1)**140 * (101**28 * 200**56) < (N_star**140) * (2 * 100**28 * 199**56)
assert 39 * cap_denom <= (cap_denom - 1) * 40
scale_N = 16544 + 166 * N_star
assert 16546 < scale_N // 5
k_div5 = N_star // 5
assert 49 * (5 * k_div5 + 4) * (100**5) <= (k_div5**5)

# Exact conductor q_* & TowerExp = 127!
num_q = 1668728 * (101 ** N_star)
den_q = 100 ** N_star
q_star = (num_q + den_q - 1) // den_q
assert (q_star - 1) * den_q < num_q <= q_star * den_q
assert 800 + 317 * q_star < 200 * (2 ** E_tow), (
    f"E_tow={E_tow} FAILED: ratio = {float(Fraction(800 + 317*q_star, 200*2**E_tow)):.8f}"
)

ratio_etow = float(Fraction(800 + 317 * q_star, 200 * (2 ** E_tow)))
print(f"SUCCESS!! N_* = {N_star}, E_tow = {E_tow}, (800+317q_*)/(200*2^{E_tow}) = {ratio_etow:.8f}")
print(f"q_* = {q_star}")
print(f"tail_main_rat = {float(tail_main_rat):.8f}, gap_to_6_7 = {float(gap_to_6_7):.8f}")

# Check c3H17Lip exact rationals!
lip_str = {str(h): f"{lip[h].numerator}/{lip[h].denominator}" for h in range(1, 16)}

res = {
    "delta": f"{DELTA_NUM}/{DELTA_DEN}",
    "G_gap": G_gap,
    "stage_d": stage_d,
    "hst": hst,
    "E_pow": E_pow,
    "Y_lo": f"{Y_lo.numerator}/{Y_lo.denominator}",
    "S17_num": str(S17.numerator), "S17_den": str(S17.denominator),
    "D17_num": str(D17.numerator), "D17_den": str(D17.denominator),
    "S35_num": str(S35.numerator), "S35_den": str(S35.denominator),
    "D35_num": str(D35.numerator), "D35_den": str(D35.denominator),
    "S17_float": float(S17), "D17_float": float(D17),
    "S35_float": float(S35), "D35_float": float(D35),
    "stageRate": f"{stageRate.numerator}/{stageRate.denominator}",
    "Aexp_b": f"{Aexp_b.numerator}/{Aexp_b.denominator}",
    "amix_b": f"{amix_b.numerator}/{amix_b.denominator}",
    "ccont_b": f"{ccont_b.numerator}/{ccont_b.denominator}",
    "xW_b": f"{xW_b.numerator}/{xW_b.denominator}",
    "PW_b_lo": PW_b_lo, "PW_b_hi": PW_b_hi,
    "rStar_b": rStar_b,
    "Kstar_b": best_sched["Kstar_b"],
    "schedule_b": best_sched["p"],
    "sStar_b": best_sched["S_b"],
    "windowLength_b": best_sched["W_len"],
    "stage_deadlines_b": best_sched["deadlines"],
    "stage_t_in_b": best_sched["t_in_list"],
    "Vstar_b": best_sched["Vstar_b"],
    "Pstar_b": best_sched["Pstar_b"],
    "ROmega_mult": best_sched["ROmega_mult"],
    "ROmega_b": best_sched["ROmega_b"],
    "omegaFar_b": best_sched["omegaFar_b"],
    "Dsc_b": best_sched["Dsc_b"],
    "DF_b": best_sched["DF_b"],
    "Dbad_b": best_sched["Dbad_b"],
    "ePiece_a0": best_sched["a0"],
    "ePiece_c0": best_sched["c0"],
    "ePiece_b_num": best_sched["ePiece_b_num"],
    "piAd_b_float": best_sched["piAd_b"],
    "piAdPlus_b_num": best_sched["piAdPlus_b_num"],
    "budPlus_b_float": best_sched["budPlus_b"],
    "one_sub_budPlus_b_float": float(best_sched["slack_b"]),
    "slack_b_15_lo": math.floor(best_sched["slack_b"] * 10**15),
    "slack_b_15_hi": math.floor(best_sched["slack_b"] * 10**15) + 1,
    "DF_head_e": e_b, "DF_head_shift": shift, "DF_head_a": a_head,
    "cl": f"{cl.numerator}/{cl.denominator}", "cu": f"{cu.numerator}/{cu.denominator}",
    "lu_lo_16": lu_lo_16, "lu_hi_16": lu_hi_16,
    "logBF_10_lo": logBF_10_lo, "logBF_10_hi": logBF_10_hi,
    "boot_x_num": x_boot.numerator, "boot_x_den": x_boot.denominator,
    "boot_z0_e9": z0_num, "bootU_hi_e8": u_b_hi_num, "bootV_hi_e8": v_b_hi_num,
    "N_star": N_star,
    "x0_milli": x0_num, "ex64_micro": ex64_num, "sigma_e16": sigma_e16,
    "sqN_e4": sqN_num, "aff_e4": aff_num, "emx_micro": emx_micro,
    "tail_main_rat": float(tail_main_rat), "gap_to_6_7": float(gap_to_6_7),
    "y0_micro": y0_num, "rho_mx_micro": rho_mx_num, "rho_central_micro": rho_central_num,
    "c_rat_rhs": c_rat_rhs, "k_70": k_70, "k_cap": k_cap, "cap_rem": N_star - 56 * k_cap,
    "cap_pow_neg": cap_pow_neg, "cap_tail_pow": cap_tail_pow,
    "cap_denom": cap_denom, "H_hist": H_hist,
    "S05_wd_denom": d_wd, "scale_N_div_5": scale_N // 5,
    "S05_wd_K": K_wd, "S05_k_div5": k_div5, "S05_wd_total_coeff": wd_total_coeff,
    "q_star_str": str(q_star), "E_tow": E_tow, "ratio_to_2powE": ratio_etow,
    "lipQ": lip_str,
}

out_path = SCRIPT_DIR / "round52_e127_constants.json"
serialized = json.dumps(res, indent=2) + "\n"
if "--check" in sys.argv[1:]:
    saved = json.loads(out_path.read_text())
    assert saved == json.loads(serialized), f"Mismatch with {out_path}"
    print(f"Verified exact match with {out_path}")
else:
    out_path.write_text(serialized)
    print(f"Saved {out_path}")
