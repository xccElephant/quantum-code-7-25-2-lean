#!/usr/bin/env python3
"""
ZERO-SHARED-CODE, PURE PYTHON STDLIB (fractions.Fraction ONLY!) INDEPENDENT VERIFIER
for the UNCONDITIONAL, ZERO-FLOAT PROOF of:

    THEOREM: Every ((7, K, 2))_2 quantum error-correcting code (pure or impure,
             degenerate, non-additive, non-CWS) satisfies K <= 25.
             Combined with Rains's ((7, 24, 2))_2 code, 24 <= K_max^(2)(7, 2) <= 25.

Imports ONLY Python standard library: gzip, json, math, fractions, pathlib, time.
ZERO numpy, ZERO scipy, ZERO cvxpy, ZERO sympy, ZERO imports from our solver codebase!

Verifies ALL FOUR pillars from first principles over Q and Q(i):
  1. Lower bound K >= 24: exact Q(i) Pauli-algebra check of Rains's ((7, 24, 2))_2 projector.
  2. Rains Theorem 2 domain bound: sum_{j=1}^7 r_j^2 <= 1/31 < (18/100)^2 at K = 26.
  3. Exact 2D rational zero-gap tiling of {0 <= r_2 <= r_1, r_1^2 + r_2^2 <= 1/31} by:
       - Phase-1 Cert A: r_1 in [0, 3/100]         (56-var LDL^T)
       - Phase-1 Cert B: r_1 in [16/100, 18/100]   (56-var LDL^T)
       - 38 Phase-2 Box Certs: covering ALL of {3/100 <= r_1 <= 16/100, 0 <= r_2 <= r_1, r_1^2 + r_2^2 <= 1/31}
  4. Independent pure-Fraction LDL^T & exact 0/1 stationarity replay of ALL 40 main general-code
     proof certificates (2 x 56-variable + 38 x 375-variable, 34,123 strictly positive pivots),
     plus the 1 standalone pure-code certificate (120 pivots; 41 certificates / 34,243 pivots total),
     plus the auxiliary K = 80/3 3-copy wall witness (31/31 exact equalities, 360/360 exact Q PSD blocks).
"""
import argparse
import gzip
import json
import time
from fractions import Fraction
from itertools import combinations
from math import comb, factorial
from pathlib import Path

Q0 = Fraction(0)
Q1 = Fraction(1)


class VerificationError(RuntimeError):
    """Raised on any failed certificate, schema, tiling, or mathematical verification check."""


def require(cond: bool, msg: str) -> None:
    """Explicit verification check immune to Python -O / -OO assertion stripping."""
    if not cond:
        raise VerificationError(msg)


# ---------------------------------------------------------------------------
# 1. Pure Q(i) arithmetic & 8x8 single-qubit Pauli algebra from scratch
# ---------------------------------------------------------------------------
def c_add(a, b): return (a[0] + b[0], a[1] + b[1])
def c_mul(a, b): return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])
def c_conj(a):   return (a[0], -a[1])
def c_scale(a, s): return (a[0] * s, a[1] * s)


def pauli_2x2(ch):
    Z = (Q0, Q0); O = (Q1, Q0); M = (-Q1, Q0); I = (Q0, Q1); MI = (Q0, -Q1)
    if ch == 'I': return [[O, Z], [Z, O]]
    if ch == 'X': return [[Z, O], [O, Z]]
    if ch == 'Y': return [[Z, MI], [I, Z]]
    if ch == 'Z': return [[O, Z], [Z, M]]
    raise ValueError(ch)


def kron_q(A, B):
    rA, cA = len(A), len(A[0]); rB, cB = len(B), len(B[0])
    out = [[(Q0, Q0)] * (cA * cB) for _ in range(rA * rB)]
    for i in range(rA):
        for j in range(cA):
            aij = A[i][j]
            if aij == (Q0, Q0): continue
            for p in range(rB):
                for q in range(cB):
                    bpq = B[p][q]
                    if bpq != (Q0, Q0):
                        out[i * rB + p][j * cB + q] = c_mul(aij, bpq)
    return out


def matmul_q(A, B):
    n, m, k = len(A), len(B), len(B[0])
    out = [[(Q0, Q0)] * k for _ in range(n)]
    for i in range(n):
        rowA = A[i]
        for t in range(m):
            ait = rowA[t]
            if ait == (Q0, Q0): continue
            rowB = B[t]
            for j in range(k):
                btj = rowB[j]
                if btj != (Q0, Q0):
                    out[i][j] = c_add(out[i][j], c_mul(ait, btj))
    return out


def compute_single_qubit_tables():
    I, X, Y, Z = pauli_2x2('I'), pauli_2x2('X'), pauli_2x2('Y'), pauli_2x2('Z')
    S = [X, Y, Z]
    def k3(a, b, c): return kron_q(kron_q(a, b), c)
    def m_add(A, B, sc=(Q1, Q0)):
        return [[c_add(A[r][c], c_mul(B[r][c], sc)) for c in range(8)] for r in range(8)]
    def z8(): return [[(Q0, Q0)] * 8 for _ in range(8)]
    E0 = k3(I, I, I)
    E1, E2, E3 = z8(), z8(), z8()
    for s in S:
        E1 = m_add(E1, k3(s, s, I))
        E2 = m_add(E2, k3(s, I, s))
        E3 = m_add(E3, k3(I, s, s))
    E4 = z8()
    for a, b, c, sgn in [(0,1,2,1),(1,2,0,1),(2,0,1,1),(0,2,1,-1),(2,1,0,-1),(1,0,2,-1)]:
        E4 = m_add(E4, k3(S[a], S[b], S[c]), (Fraction(sgn), Q0))
    Es = [E0, E1, E2, E3, E4]
    norms = [Fraction(8), Fraction(24), Fraction(24), Fraction(24), Fraction(48)]
    SW12 = m_add(z8(), m_add(E0, E1), (Fraction(1, 2), Q0))
    SW23 = m_add(z8(), m_add(E0, E3), (Fraction(1, 2), Q0))
    CY123 = matmul_q(SW12, SW23)
    def tr_in(A, B):
        acc = (Q0, Q0)
        for i in range(8):
            for j in range(8): acc = c_add(acc, c_mul(c_conj(A[i][j]), B[i][j]))
        return acc
    def expd(M): return [c_scale(tr_in(Es[k], M), Fraction(1, norms[k])) for k in range(5)]
    return [expd(matmul_q(Es[a], SW12)) for a in range(5)], [expd(matmul_q(Es[a], CY123)) for a in range(5)]


def mult_int(*args):
    r = factorial(sum(args))
    for a in args: r //= factorial(a)
    return r


def kraw(j, i, n):
    s = 0
    for a in range(max(0, j - (n - i)), min(i, j) + 1):
        s += ((-1) ** a) * (3 ** (j - a)) * comb(i, a) * comb(n - i, j - a)
    return s


def beta_fn(i, j, k, m, t):
    s = 0
    for u in range(m + 1):
        if t > u or m - k - u < 0 or i - u < 0 or j - u < 0: continue
        if m - 2 * k < m - k - u or m - k - u < i - u or m - k - u < j - u: continue
        s += ((-1) ** (u - t)) * comb(u, t) * comb(m - 2 * k, m - k - u) * comb(m - k - u, i - u) * comb(m - k - u, j - u)
    return s


def independent_ldlt_check(M):
    require(isinstance(M, list) and len(M) > 0, "Empty or non-list matrix in LDL^T check")
    n = len(M)
    for i in range(n):
        require(isinstance(M[i], list) and len(M[i]) == n, f"Ragged row {i} in {n}x{n} matrix")
    for i in range(n):
        for j in range(i + 1, n):
            require(M[i][j] == M[j][i], f"Asymmetric Z at ({i},{j})")
    L = [[Q0] * n for _ in range(n)]
    D = [Q0] * n
    for j in range(n):
        s = M[j][j]
        for k in range(j):
            s -= L[j][k] * L[j][k] * D[k]
        require(s > 0, f"LDL^T pivot <= 0 at {j}: {s}")
        D[j] = s
        L[j][j] = Q1
        for i in range(j + 1, n):
            t = M[i][j]
            for k in range(j):
                t -= L[i][k] * L[j][k] * D[k]
            L[i][j] = t / D[j]
    return D


def exact_rational_psd_check(M, label=""):
    """Exact rational PSD check over Q via rank-revealing Schur-complement congruence (allows rank deficiency)."""
    require(isinstance(M, list) and len(M) > 0, f"{label}: empty or non-list matrix")
    n = len(M)
    for i in range(n):
        require(isinstance(M[i], list) and len(M[i]) == n, f"{label}: ragged row {i}")
    for i in range(n):
        for j in range(i + 1, n):
            require(M[i][j] == M[j][i], f"{label}: asymmetric at ({i},{j})")
    A = [row[:] for row in M]
    active = list(range(n))
    rank = 0
    while active:
        piv = None
        for i in active:
            if A[i][i] < 0:
                raise VerificationError(f"{label}: negative rational pivot {A[i][i]} at index {i}")
            if A[i][i] > 0 and piv is None:
                piv = i
        if piv is None:
            for i in active:
                for j in active:
                    require(A[i][j] == 0, f"{label}: zero diagonal with nonzero off-diagonal {A[i][j]} at ({i},{j})")
            break
        d_val = A[piv][piv]
        active.remove(piv)
        rank += 1
        for i in active:
            ai = A[i][piv]
            if ai == 0:
                continue
            fac = ai / d_val
            for j in active:
                aj = A[piv][j]
                if aj != 0:
                    A[i][j] -= fac * aj
    return rank


def validate_and_parse_dual_cert(data, eq_map, ineq_map, blk_map, label):
    """Strictly validate parallel fields, uniqueness, full matrix shapes, and positive-definite LDL^T.

    Returns (verified_eqs, verified_ineqs, verified_blocks, n_pivots, min_pivot), where
    verified_blocks is the SINGLE validated list reused for stationarity summation.
    """
    require(isinstance(data, dict), f"{label}: certificate root must be a JSON object")
    required_lists = ("eq_names", "nu", "ineq_names", "lam", "block_names", "block_sizes", "Z_blocks")
    for key in required_lists:
        require(key in data and isinstance(data[key], list), f"{label}: missing or non-list field '{key}'")

    eq_names = data["eq_names"]
    nu_raw = data["nu"]
    ineq_names = data["ineq_names"]
    lam_raw = data["lam"]
    block_names = data["block_names"]
    block_sizes = data["block_sizes"]
    z_blocks_raw = data["Z_blocks"]

    require(len(eq_names) == len(nu_raw), f"{label}: len(eq_names)={len(eq_names)} != len(nu)={len(nu_raw)}")
    require(len(ineq_names) == len(lam_raw), f"{label}: len(ineq_names)={len(ineq_names)} != len(lam)={len(lam_raw)}")
    require(
        len(block_names) == len(block_sizes) == len(z_blocks_raw),
        f"{label}: block array length mismatch: names={len(block_names)}, sizes={len(block_sizes)}, Z_blocks={len(z_blocks_raw)}",
    )

    seen_eqs = set()
    verified_eqs = []
    for en, nv_s in zip(eq_names, nu_raw, strict=True):
        require(isinstance(en, str), f"{label}: non-string eq_name {en!r}")
        require(en not in seen_eqs, f"{label}: duplicate eq_name '{en}'")
        require(en in eq_map, f"{label}: unknown eq_name '{en}'")
        seen_eqs.add(en)
        verified_eqs.append((en, Fraction(nv_s)))

    seen_ineqs = set()
    verified_ineqs = []
    for iname, lv_s in zip(ineq_names, lam_raw, strict=True):
        require(isinstance(iname, str), f"{label}: non-string ineq_name {iname!r}")
        require(iname not in seen_ineqs, f"{label}: duplicate ineq_name '{iname}'")
        require(iname in ineq_map, f"{label}: unknown ineq_name '{iname}'")
        seen_ineqs.add(iname)
        lv = Fraction(lv_s)
        require(lv >= 0, f"{label}: negative inequality multiplier lam['{iname}'] = {lv}")
        verified_ineqs.append((iname, lv))

    seen_blks = set()
    verified_blocks = []
    total_pivs = 0
    min_piv = None
    for bname, sz_c, zm_raw in zip(block_names, block_sizes, z_blocks_raw, strict=True):
        require(isinstance(bname, str), f"{label}: non-string block_name {bname!r}")
        require(bname not in seen_blks, f"{label}: duplicate block_name '{bname}'")
        require(bname in blk_map, f"{label}: unknown block_name '{bname}'")
        seen_blks.add(bname)
        sz_m, _ = blk_map[bname]
        require(
            isinstance(sz_c, int) and not isinstance(sz_c, bool) and sz_c == sz_m,
            f"{label}: block '{bname}' declared size {sz_c!r} != model size {sz_m}",
        )
        require(
            isinstance(zm_raw, list) and len(zm_raw) == sz_m,
            f"{label}: block '{bname}' row count != {sz_m}",
        )
        zm = []
        for r_idx, row_raw in enumerate(zm_raw):
            require(
                isinstance(row_raw, list) and len(row_raw) == sz_m,
                f"{label}: block '{bname}' row {r_idx} length != {sz_m}",
            )
            zm.append([Fraction(s) for s in row_raw])
        pivs = independent_ldlt_check(zm)
        total_pivs += len(pivs)
        for pv in pivs:
            if min_piv is None or pv < min_piv:
                min_piv = pv
        verified_blocks.append((bname, sz_m, zm))

    return verified_eqs, verified_ineqs, verified_blocks, total_pivs, min_piv


def lin_comb(terms):
    out = {}
    for cf, d in terms:
        if cf == 0: continue
        for k, v in d.items(): out[k] = out.get(k, Q0) + cf * v
    return {k: v for k, v in out.items() if v != 0}


# ---------------------------------------------------------------------------
# 2. Exact Q(i) lower bound verification: Rains ((7, 24, 2))_2
# ---------------------------------------------------------------------------
def verify_rains_lower_bound():
    t0 = time.time()
    PM = {'I': 0, 'X': 1, 'Y': 2, 'Z': 3}
    PH = {}
    for a in range(4):
        for b in range(4):
            if a == 0 or b == 0 or a == b: PH[(a, b)] = (Q1, Q0)
            elif (a, b) in ((1, 2), (2, 3), (3, 1)): PH[(a, b)] = (Q0, Q1)
            else: PH[(a, b)] = (Q0, -Q1)
    def pmul(s1, s2):
        ph = (Q1, Q0); res = []
        for a, b in zip(s1, s2, strict=True): ph = c_mul(ph, PH[(a, b)]); res.append(a ^ b)
        return ph, tuple(res)
    def amul(d1, d2):
        out = {}
        for k1, v1 in d1.items():
            for k2, v2 in d2.items():
                ph, k3 = pmul(k1, k2)
                pr = c_mul(c_mul(v1, v2), ph)
                nv = c_add(out.get(k3, (Q0, Q0)), pr)
                if nv == (Q0, Q0): out.pop(k3, None)
                else: out[k3] = nv
        return out
    def s2t(s): return tuple(PM[c] for c in s)
    def cyc(s): return [s2t(s[k:] + s[:k]) for k in range(5)]
    P5 = {}
    def addp(d, t, cf):
        nv = c_add(d.get(t, (Q0, Q0)), (cf, Q0))
        if nv == (Q0, Q0): d.pop(t, None)
        else: d[t] = nv
    addp(P5, s2t('IIIII'), Fraction(3, 16))
    for t in cyc('IZYYZ'): addp(P5, t, Fraction(1, 16))
    for t in cyc('IXZZX'): addp(P5, t, Fraction(1, 16))
    for t in cyc('IYXXY'): addp(P5, t, Fraction(-1, 16))
    for t in cyc('ZXYYX'): addp(P5, t, Fraction(2, 16))
    addp(P5, s2t('ZZZZZ'), Fraction(-2, 16))
    Phi = {(0,0):(Fraction(1,4),Q0),(1,1):(Fraction(1,4),Q0),(2,2):(Fraction(-1,4),Q0),(3,3):(Fraction(1,4),Q0)}
    Pb = {k5 + k2: c_mul(v5, v2) for k5, v5 in P5.items() for k2, v2 in Phi.items()}
    P7 = {}
    for U in [(0,0,0,0,0,0,0),(1,0,0,0,0,1,0),(2,0,0,0,0,2,0),(3,0,0,0,0,3,0)]:
        for k7, v7 in Pb.items():
            anti = sum(1 for a, b in zip(U, k7, strict=True) if a != 0 and b != 0 and a != b)
            sgn = -Q1 if (anti % 2 == 1) else Q1
            nv = c_add(P7.get(k7, (Q0, Q0)), c_scale(v7, sgn))
            if nv == (Q0, Q0): P7.pop(k7, None)
            else: P7[k7] = nv
    require(all(v[1] == 0 for v in P7.values()), "Rains P7 has nonzero imaginary coefficient")
    require(P7[(0,) * 7][0] * 128 == 24, "Rains P7 trace != 24")
    require(amul(P7, P7) == P7, "Rains P7 is not idempotent")
    for site in range(7):
        for p in (1, 2, 3):
            E = {tuple(p if q == site else 0 for q in range(7)): (Q1, Q0)}
            require(len(amul(amul(P7, E), P7)) == 0, f"Rains P7 weight-1 KL failed at site {site}, p={p}")
    print(f"[1. LOWER BOUND K >= 24] Rains ((7,24,2))_2 verified in exact Q(i) Pauli algebra ({time.time()-t0:.2f}s)")


# ---------------------------------------------------------------------------
# 2B. Auxiliary Exact Q Verification of the 3-Copy Wall at K = 80/3 (Theorem 3.1)
#     NOTE: The main K = 26 exclusion proof does NOT depend on this auxiliary check.
# ---------------------------------------------------------------------------
DEFAULT_WALL_80_3_WITNESS = {
    (7, 0, 0, 0, 0): Q1,
    (1, 0, 0, 6, 0): Fraction(1, 5),
    (0, 0, 0, 7, 0): Fraction(12, 5),
    (0, 1, 1, 1, 4): Fraction(1, 125),
    (0, 0, 0, 1, 6): Fraction(-12, 25),
    (1, 0, 0, 0, 6): Fraction(4, 25),
}


def verify_auxiliary_3copy_wall_80_3(R_SW, R_CY, witness_terms=None):
    """Verify the 6-term exact rational K=80/3 witness over Q in the raw orbit-averaged
    trace-moment convention x_7(n0,n1,n2,n3,n4) = (1/multinom) sum_f Tr(P^{otimes 3} E_f):
      - Exact idempotency sum_w A_w/K^2 = 1 + 7/5 + 12/5 = 24/5 = 128/K;
      - All 31/31 linear equalities (idempotency, lifted 1- and 2-error KL, purity) = 0/1;
      - All 200/200 Schur-Weyl spin-J operator/complementary/Theta_3-PPT blocks exact Q PSD;
      - All 160/160 Terwilliger Gamma and shadow-Gamma blocks exact Q PSD.
    """
    t0 = time.time()
    K = Fraction(80, 3)
    K3 = K ** 3
    if witness_terms is None:
        witness_terms = DEFAULT_WALL_80_3_WITNESS

    c7_list = []
    for n4 in range(0, 8, 2):
        for n0 in range(8 - n4):
            rem = 7 - n4 - n0
            for n1 in range(rem + 1):
                for n2 in range(n1, rem - n1 + 1):
                    n3 = rem - n1 - n2
                    if n3 >= n2:
                        c7_list.append((n0, n1, n2, n3, n4))
    c7_idx = {t: i for i, t in enumerate(c7_list)}
    require(len(c7_list) == 56, "Expected 56 canonical 7-qubit tuples")

    def to_c7(t):
        s1, s2, s3 = sorted((t[1], t[2], t[3]))
        return c7_idx[(t[0], s1, s2, s3, t[4])]

    x_vec = [Q0] * 56
    for tup, cf in witness_terms.items():
        require(tup in c7_idx, f"Unknown 7-qubit tuple in wall witness: {tup}")
        x_vec[c7_idx[tup]] = K3 * Fraction(cf)

    # Check exact Shor-Laflamme idempotency sum_w A_w/K^2 = 128/K = 24/5
    aw_sum = sum(Fraction(comb(7, w)) * x_vec[c7_idx[(7 - w, 0, 0, w, 0)]] / K3 for w in range(8))
    require(aw_sum == Fraction(128, 1) / K and aw_sum == Fraction(24, 5),
            f"Wall witness sum(A_w/K^2) = {aw_sum}, expected 24/5")

    # Build and verify all 31 linear equalities
    def pprod(vecs):
        poly = {(0, 0, 0, 0, 0): (Q1, Q0)}
        for vq in vecs:
            nz = [(a, vq[a]) for a in range(5) if vq[a] != (Q0, Q0)]
            np_ = {}
            for k, pv in poly.items():
                for a, vv in nz:
                    nk = (k[0] + (a == 0), k[1] + (a == 1), k[2] + (a == 2), k[3] + (a == 3), k[4] + (a == 4))
                    np_[nk] = c_add(np_.get(nk, (Q0, Q0)), c_mul(pv, vv))
            poly = {k: val for k, val in np_.items() if val != (Q0, Q0)}
        re_d, im_d = {}, {}
        for k, (pr, pi) in poly.items():
            if k[4] % 2 != 0:
                continue
            c = to_c7(k)
            if pr != 0:
                re_d[c] = re_d.get(c, Q0) + pr
            if pi != 0:
                im_d[c] = im_d.get(c, Q0) + pi
        return {k: val for k, val in re_d.items() if val != 0}, {k: val for k, val in im_d.items() if val != 0}

    def ev(a):
        return [(Q1 if b == a else Q0, Q0) for b in range(5)]

    eq_map = {"trace_K3": ({c7_idx[(7, 0, 0, 0, 0)]: Q1}, K3)}
    for w in range(8):
        sr, _ = pprod([R_SW[0]] * (7 - w) + [R_SW[3]] * w)
        ir, _ = pprod([ev(0)] * (7 - w) + [ev(3)] * w)
        r = {c: K * sr.get(c, Q0) - ir.get(c, Q0) for c in set(sr) | set(ir)}
        r = {c: val for c, val in r.items() if val != 0}
        if r:
            eq_map[f"idem_w{w}"] = (r, Q0)
    for an, aa in [("E1", 1), ("E2", 2), ("E4", 4)]:
        for w in range(7):
            sr, si = pprod([R_SW[aa]] + [R_SW[0]] * (6 - w) + [R_SW[3]] * w)
            ir, ii = pprod([ev(aa)] + [ev(0)] * (6 - w) + [ev(3)] * w)
            for pn, sd, id_ in [("re", sr, ir), ("im", si, ii)]:
                r = {c: K * sd.get(c, Q0) - id_.get(c, Q0) for c in set(sd) | set(id_)}
                r = {c: val for c, val in r.items() if val != 0}
                if r:
                    eq_map[f"kl1_{an}_w{w}_{pn}"] = (r, Q0)
    sr, si = pprod([R_CY[2], R_CY[3]] + [R_CY[0]] * 5)
    ir, ii = pprod([ev(2), ev(3)] + [ev(0)] * 5)
    for pn, sd, id_ in [("re", sr, ir), ("im", si, ii)]:
        r = {c: (K ** 2) * sd.get(c, Q0) - id_.get(c, Q0) for c in set(sd) | set(id_)}
        r = {c: val for c, val in r.items() if val != 0}
        if r:
            eq_map[f"kl2_diff_{pn}"] = (r, Q0)
    for c, t in enumerate(c7_list):
        if t[1] + t[2] + t[4] == 1 or t[1] + t[3] + t[4] == 1 or t[2] + t[3] + t[4] == 1:
            eq_map[f"pure_{t[0]}_{t[1]}_{t[2]}_{t[3]}_{t[4]}"] = ({c: Q1}, Q0)

    require(len(eq_map) == 31, f"Expected 31 wall equalities, got {len(eq_map)}")
    for ename, (row, rhs) in eq_map.items():
        res = sum(cf * x_vec[c] for c, cf in row.items()) - rhs
        require(res == 0, f"Wall equality '{ename}' failed: residual={res}")

    # Verify all 160 Terwilliger Gamma & shadow-Gamma blocks (8 families x 20 blocks)
    def parse_op(s):
        if s == "P": return [(Q1, "P")]
        if s == "Pt": return [(Q1, "Pt")]
        if s == "Q": return [(Q1, "I"), (-Q1, "P")]
        if s == "Qt": return [(Q1, "I"), (-Q1, "Pt")]
        raise VerificationError(f"Unknown operator tag {s}")

    terw_fams = [
        ("P", "P", "P"), ("P", "P", "Pt"),
        ("P", "P", "Q"), ("P", "P", "Qt"),
        ("Q", "Q", "P"), ("Q", "Q", "Pt"),
        ("Q", "Q", "Q"), ("Q", "Q", "Qt"),
    ]
    n_terw = 0
    for ct in terw_fams:
        terms_ct = [
            (s1 * s2 * s3, (b1, b2, b3))
            for s1, b1 in parse_op(ct[0])
            for s2, b2 in parse_op(ct[1])
            for s3, b3 in parse_op(ct[2])
        ]
        for a in range(8):
            for k in range(a, (7 + a) // 2 + 1):
                ilo, ihi = k, 7 + a - k
                sz = ihi - ilo + 1
                M = [[Q0] * sz for _ in range(sz)]
                for i in range(ilo, ihi + 1):
                    for j in range(ilo, ihi + 1):
                        val = Q0
                        for t in range(max(a, i + j - 7), min(i, j) + 1):
                            bv = beta_fn(i - a, j - a, k - a, 7 - a, t - a)
                            if bv == 0:
                                continue
                            for p in range(0, t + 1):
                                if (t - p) % 2 != 0:
                                    continue
                                sv = sum(
                                    ((-1) ** (a - g)) * comb(a, g) * comb(t - a, p - g) * (2 ** (t - a - p + g))
                                    for g in range(max(0, p - (t - a)), min(a, p) + 1)
                                )
                                if sv == 0:
                                    continue
                                n0, n1, n2, n3, n4 = 7 - (i + j - t), p, i - t, j - t, t - p
                                cc = (n1 + n2 + n4, n1 + n3 + n4, n2 + n3 + n4)
                                c = to_c7((n0, n1, n2, n3, n4))
                                sgn4 = -1 if (n4 // 2) % 2 == 1 else 1
                                tal = Fraction(bv * sv, 3 ** t) * Fraction(sgn4, (3 ** (n1 + n2 + n3)) * (6 ** n4))
                                tot_cf = Q0
                                for sgn, bs in terms_ct:
                                    if any(bs[q] == "I" and cc[q] > 0 for q in range(3)):
                                        continue
                                    pt_s = 1
                                    for q in range(3):
                                        if bs[q] == "Pt" and (cc[q] % 2 == 1):
                                            pt_s = -pt_s
                                    nI = sum(1 for b_ in bs if b_ == "I")
                                    tot_cf += sgn * pt_s * ((Fraction(128) / K) ** nI)
                                val += tal * tot_cf * x_vec[c]
                        M[i - ilo][j - ilo] = val
                exact_rational_psd_check(M, f"Wall TERW {ct} a={a} k={k}")
                n_terw += 1
    require(n_terw == 160, f"Expected 160 Terwilliger blocks, checked {n_terw}")

    # Verify all 200 Schur-Weyl spin-J operator, complementary, and Theta_3-PPT blocks (10 families x 20 blocks)
    def poly_binom_diff(n_plus, n_minus, k_minus):
        s = 0
        for r in range(max(0, k_minus - n_plus), min(n_minus, k_minus) + 1):
            s += ((-1) ** r) * comb(n_minus, r) * comb(n_plus, k_minus - r)
        return s

    def build_vj_basis(L, J2):
        s = (L - J2) // 2
        singlet_part = {0: 1}
        for pair in range(s):
            b0, b1 = 2 * pair, 2 * pair + 1
            nxt = {}
            for mask, cf in singlet_part.items():
                nxt[mask | (1 << b1)] = nxt.get(mask | (1 << b1), 0) + cf
                nxt[mask | (1 << b0)] = nxt.get(mask | (1 << b0), 0) - cf
            singlet_part = nxt
        basis = []
        tail_qubits = list(range(2 * s, L))
        for t in range(J2 + 1):
            vec = {}
            for comb_q in combinations(tail_qubits, t):
                tmask = 0
                for q in comb_q:
                    tmask |= (1 << q)
                for smask, scf in singlet_part.items():
                    vec[smask | tmask] = scf
            basis.append(vec)
        return basis

    vec_P32 = [Fraction(1, 2), Fraction(1, 6), Fraction(1, 6), Fraction(1, 6), Q0]
    vec_I2 = [Fraction(1, 2), Fraction(-1, 6), Fraction(-1, 6), Fraction(-1, 6), Q0]
    vec_Z2 = [Q0, Fraction(1, 3), Fraction(-1, 6), Fraction(-1, 6), Q0]
    vec_Xh = [Q0, Q0, Fraction(1, 2), Fraction(-1, 2), Q0]
    vec_E4 = [Q0, Q0, Q0, Q0, Q1]

    def poly_real_prod(site_vecs):
        poly = {(0, 0, 0, 0, 0): Q1}
        for vq in site_vecs:
            nz = [(idx, cf) for idx, cf in enumerate(vq) if cf != 0]
            np_ = {}
            for k, pv in poly.items():
                for idx, cf in nz:
                    nk = (k[0] + (idx == 0), k[1] + (idx == 1), k[2] + (idx == 2), k[3] + (idx == 3), k[4] + (idx == 4))
                    np_[nk] = np_.get(nk, Q0) + pv * cf
            poly = {k: val for k, val in np_.items() if val != 0}
        return poly

    exp_polys = {}
    for L in range(8):
        kP = 7 - L
        for d in range(0, L + 1, 2):
            for a in range(L - d + 1):
                for b in range(L - d - a + 1):
                    c = L - d - a - b
                    exp_polys[(kP, a, b, c, d)] = poly_real_prod(
                        [vec_P32] * kP + [vec_I2] * a + [vec_Z2] * b + [vec_Xh] * c + [vec_E4] * d
                    )

    sw_tables = {}
    for L in range(8):
        for J2 in range(L % 2, L + 1, 2):
            basis = build_vj_basis(L, J2)
            sz = J2 + 1
            pair_wt = [[{} for _ in range(sz)] for _ in range(sz)]
            for t in range(sz):
                for tp in range(sz):
                    pw = pair_wt[t][tp]
                    for m1, cf1 in basis[t].items():
                        for m2, cf2 in basis[tp].items():
                            n01 = ((~m1) & m2).bit_count()
                            n10 = (m1 & (~m2)).bit_count()
                            n11 = (m1 & m2).bit_count()
                            n00 = L - n01 - n10 - n11
                            key = (n00, n11, n01, n10)
                            pw[key] = pw.get(key, 0) + cf1 * cf2
            tbl = {}
            for d in range(0, L + 1, 2):
                for a in range(L - d + 1):
                    for b in range(L - d - a + 1):
                        c = L - d - a - b
                        mat = [[0] * sz for _ in range(sz)]
                        nz = False
                        for t in range(sz):
                            for tp in range(sz):
                                acc = 0
                                for (n00, n11, n01, n10), wt in pair_wt[t][tp].items():
                                    if n00 + n11 != a + b or n01 + n10 != c + d:
                                        continue
                                    cz = poly_binom_diff(n00, n11, b)
                                    if cz == 0:
                                        continue
                                    cy = ((-1) ** (d // 2)) * poly_binom_diff(n10, n01, d)
                                    if cy == 0:
                                        continue
                                    acc += wt * cz * cy
                                if acc != 0:
                                    mat[t][tp] = acc
                                    nz = True
                        if nz:
                            tbl[(a, b, c, d)] = mat
            sw_tables[(L, J2)] = tbl

    sw_families = [
        ("PPP", ("P", "P", "P"), None),
        ("PPQ", ("P", "P", "Q"), None),
        ("PQQ", ("P", "Q", "Q"), None),
        ("QQQ", ("Q", "Q", "Q"), None),
        ("PPP_T3", ("P", "P", "P"), 2),
        ("PPQ_T3", ("P", "P", "Q"), 2),
        ("PPQ_T1", ("P", "P", "Q"), 0),
        ("PQQ_T3", ("P", "Q", "Q"), 2),
        ("PQQ_T1", ("P", "Q", "Q"), 0),
        ("QQQ_T3", ("Q", "Q", "Q"), 2),
    ]

    def eval_x_fam(tup, op_triple, th):
        n0, n1, n2, n3, n4 = tup
        cc = (n1 + n2 + n4, n1 + n3 + n4, n2 + n3 + n4)
        tsgn = -1 if (th is not None and cc[th] % 2 == 1) else 1
        def exp(o):
            return [(1, "P")] if o == "P" else [(1, "I"), (-1, "P")]
        val = Q0
        xp = x_vec[to_c7(tup)]
        for s1, b1 in exp(op_triple[0]):
            for s2, b2 in exp(op_triple[1]):
                for s3, b3 in exp(op_triple[2]):
                    bs = (b1, b2, b3)
                    if any(bs[q] == "I" and cc[q] > 0 for q in range(3)):
                        continue
                    nI = sum(1 for b_ in bs if b_ == "I")
                    val += Fraction(s1 * s2 * s3 * tsgn) * ((Fraction(128) / K) ** nI) * xp
        return val

    n_sw = 0
    for fname, op_tr, th in sw_families:
        mfam = {key: sum(cf * eval_x_fam(tup, op_tr, th) for tup, cf in poly.items()) for key, poly in exp_polys.items()}
        for (L, J2), tbl in sw_tables.items():
            kP = 7 - L
            sz = J2 + 1
            M = [[Q0] * sz for _ in range(sz)]
            for (a, b, c, d), imat in tbl.items():
                mv = mfam[(kP, a, b, c, d)]
                if mv == 0:
                    continue
                for t in range(sz):
                    for tp in range(sz):
                        iv = imat[t][tp]
                        if iv == 0:
                            continue
                        exp3_2 = (t % 2) + (tp % 2) - c - d
                        require(exp3_2 % 2 == 0, f"Wall SW {fname} L={L} 2J={J2}: odd sqrt(3) power")
                        exp3 = exp3_2 // 2
                        fac3 = Fraction(3 ** exp3) if exp3 >= 0 else Fraction(1, 3 ** (-exp3))
                        M[t][tp] += mv * fac3 * Fraction(iv, 2 ** d)
            exact_rational_psd_check(M, f"Wall SW {fname} L={L} 2J={J2}")
            n_sw += 1
    require(n_sw == 200, f"Expected 200 Schur-Weyl blocks, checked {n_sw}")
    print(
        f"[2B. AUXILIARY 3-COPY WALL K=80/3] 6-term witness verified in exact Q: "
        f"sum(A_w/K^2)=24/5=128/K, 31/31 equalities=0/1, 360/360 PSD blocks "
        f"(200 Schur-Weyl + 160 Terwilliger) exact PSD ({time.time()-t0:.2f}s)"
    )


# ---------------------------------------------------------------------------
# 3. Independent 375-variable Box Model Reconstructor (100% Pure Fraction!)
# ---------------------------------------------------------------------------
class IndependentBoxModel:
    """From-scratch pure-Fraction reconstruction of all 375-var equations, inequalities, and PSD blocks."""
    def __init__(self, R_SW, R_CY):
        self.R_SW = R_SW
        self.R_CY = R_CY
        self.K = Fraction(26)
        self.K2 = Fraction(52)

        # Canonical 7-qubit tuples (56)
        self.c7_list = []
        for n4 in range(0, 8, 2):
            for n0 in range(8 - n4):
                rem = 7 - n4 - n0
                for n1 in range(rem + 1):
                    for n2 in range(n1, rem - n1 + 1):
                        n3 = rem - n1 - n2
                        if n3 >= n2: self.c7_list.append((n0, n1, n2, n3, n4))
        self.c7_idx = {t: i for i, t in enumerate(self.c7_list)}
        require(len(self.c7_list) == 56, "Expected 56 canonical 7-qubit tuples")

        # 6-qubit tuples: all even-n4 (all6), S3 (39), (12)-sym even-n4 (74), (12)-sym odd-n4 (55)
        self.all6 = []
        self.s3_6 = []
        self.s12_6 = []
        self.mxx6 = []
        self.mxy6 = []
        for n4 in range(0, 7):
            for n0 in range(7 - n4):
                for n1 in range(7 - n4 - n0):
                    rem = 6 - n4 - n0 - n1
                    for n2 in range(rem + 1):
                        n3 = rem - n2
                        tup = (n0, n1, n2, n3, n4)
                        if n4 % 2 == 0:
                            self.all6.append(tup)
                            if n1 <= n2 <= n3: self.s3_6.append(tup)
                            if n2 <= n3:
                                self.s12_6.append(tup)
                                self.mxx6.append(tup)
                        else:
                            if n2 <= n3: self.mxy6.append(tup)
        # Careful: preserve exact canonical ordering matching Qubit1SplitEngine/Qubit1FullGammaEngine!
        # Check: in ThreeCopyQubitEngine(6), canon_tuples loops n4 (even), n0, n1, n2>=n1, n3>=n2!
        self.s3_6 = []
        for n4 in range(0, 7, 2):
            for n0 in range(7 - n4):
                rem = 6 - n4 - n0
                for n1 in range(rem + 1):
                    for n2 in range(n1, rem - n1 + 1):
                        n3 = rem - n1 - n2
                        if n3 >= n2: self.s3_6.append((n0, n1, n2, n3, n4))
        self.all6_idx = {t: i for i, t in enumerate(self.all6)}
        self.s3_idx = {t: i for i, t in enumerate(self.s3_6)}
        self.s12_idx = {t: i for i, t in enumerate(self.s12_6)}
        self.mxx_idx = {t: i for i, t in enumerate(self.mxx6)}
        self.mxy_idx = {t: i for i, t in enumerate(self.mxy6)}

        # Global 375-var offsets
        self.off_000 = 0
        self.off_001 = len(self.s3_6)                          # 39
        self.off_110 = self.off_001 + len(self.s12_6)          # 119
        self.off_111 = self.off_110 + len(self.s12_6)          # 199
        self.off_xy  = self.off_111 + len(self.s3_6)           # 238
        self.off_xx  = self.off_xy + 7                         # 245
        self.off_xym = self.off_xx + len(self.mxx6)            # 325
        self.num_vars = self.off_xym + len(self.mxy6)          # 375
        require(self.num_vars == 375, f"Expected 375 variables, got {self.num_vars}")

        # Precompute Terwilliger specs on 6 and 7 qubits
        self.terw7_even = self._build_terw_specs(7, even_only=True)
        self.terw6_even = self._build_terw_specs(6, even_only=True)
        self.terw6_all  = self._build_terw_specs(6, even_only=False)

        # Precompute r1/r2-independent equalities, inequalities, maps, and base blocks
        self._precompute_base()

    def _build_terw_specs(self, m, even_only=True):
        specs = {}
        for a in range(m + 1):
            for k in range(a, (m + a) // 2 + 1):
                ilo, ihi = k, m + a - k
                sz = ihi - ilo + 1
                entries = {}
                for i in range(ilo, ihi + 1):
                    for j in range(ilo, ihi + 1):
                        terms = []
                        for t in range(max(a, i + j - m), min(i, j) + 1):
                            bv = beta_fn(i - a, j - a, k - a, m - a, t - a)
                            if bv == 0: continue
                            for p in range(0, t + 1):
                                if even_only and (t - p) % 2 != 0: continue
                                sv = sum(((-1) ** (a - g)) * comb(a, g) * comb(t - a, p - g) * (2 ** (t - a - p + g))
                                         for g in range(max(0, p - (t - a)), min(a, p) + 1))
                                if sv == 0: continue
                                tup = (m - (i + j - t), p, i - t, j - t, t - p)
                                terms.append((tup, Fraction(bv * sv, 3 ** t)))
                        if terms: entries[(i - ilo, j - ilo)] = terms
                specs[(a, k)] = (sz, entries)
        return specs

    def gmult(self, n0, n1, n2, n3, n4):
        return mult_int(n0, n1, n2, n3, n4) * (3 ** (n1 + n2 + n3)) * (6 ** n4)

    def v_triple(self, b1, b2, b3, tup):
        n0, n1, n2, n3, n4 = tup
        c1 = (b1 == '1') + (b2 == '1') + (b3 == '1')
        if c1 == 0:
            s1, s2, s3 = sorted((n1, n2, n3))
            return self.off_000 + self.s3_idx[(n0, s1, s2, s3, n4)]
        if c1 == 3:
            s1, s2, s3 = sorted((n1, n2, n3))
            return self.off_111 + self.s3_idx[(n0, s1, s2, s3, n4)]
        if c1 == 1:
            if b3 == '1': nn1, oth = n1, sorted((n2, n3))
            elif b2 == '1': nn1, oth = n2, sorted((n1, n3))
            else: nn1, oth = n3, sorted((n1, n2))
            return self.off_001 + self.s12_idx[(n0, nn1, oth[0], oth[1], n4)]
        else:
            if b3 == '0': nn1, oth = n1, sorted((n2, n3))
            elif b2 == '0': nn1, oth = n2, sorted((n1, n3))
            else: nn1, oth = n3, sorted((n1, n2))
            return self.off_110 + self.s12_idx[(n0, nn1, oth[0], oth[1], n4)]

    def v_xx(self, tup):
        n0, n1, n2, n3, n4 = tup
        s2, s3 = (n2, n3) if n2 <= n3 else (n3, n2)
        return self.off_xx + self.mxx_idx[(n0, n1, s2, s3, n4)]

    def v_xy(self, tup):
        n0, n1, n2, n3, n4 = tup
        s2, s3 = (n2, n3) if n2 <= n3 else (n3, n2)
        return self.off_xym + self.mxy_idx[(n0, n1, s2, s3, n4)]

    def _poly_prod(self, site_vecs):
        poly = {(0, 0, 0, 0, 0): (Q1, Q0)}
        for vq in site_vecs:
            nz = [(a, vq[a]) for a in range(5) if vq[a] != (Q0, Q0)]
            np_ = {}
            for k, pv in poly.items():
                for a, vv in nz:
                    nk = (k[0]+(a==0), k[1]+(a==1), k[2]+(a==2), k[3]+(a==3), k[4]+(a==4))
                    np_[nk] = c_add(np_.get(nk, (Q0, Q0)), c_mul(pv, vv))
            poly = {k: v for k, v in np_.items() if v != (Q0, Q0)}
        return poly

    def _y_iz_row(self, a1, a2, a3, tup):
        def ts(s): return ((1, '0'), (1, '1')) if s == 'T1' else ((1, '0'), (-1, '1'))
        out = {}
        for c1, b1 in ts(a1):
            for c2, b2 in ts(a2):
                for c3, b3 in ts(a3):
                    g = self.v_triple(b1, b2, b3, tup)
                    out[g] = out.get(g, Q0) + Fraction(c1 * c2 * c3)
        return out

    def _precompute_base(self):
        K = self.K; K2 = self.K2
        def e_vec(a): return [(Q1 if b == a else Q0, Q0) for b in range(5)]

        # 1. Exact x7_map (56 rows), xT1_map (39 rows), xT_rest_map (39 rows)
        self.x7_map = []
        for (n0, n1, n2, n3, n4) in self.c7_list:
            acc = {}
            def adds(d, sc):
                for k, v in d.items(): acc[k] = acc.get(k, Q0) + sc * v
            if n0 >= 1:
                m = (n0 - 1, n1, n2, n3, n4)
                adds(self._y_iz_row('T1', 'T1', 'T1', m), Fraction(mult_int(*m), 8))
            if n1 >= 1:
                m = (n0, n1 - 1, n2, n3, n4)
                adds(self._y_iz_row('S1', 'S1', 'T1', m), Fraction(mult_int(*m), 8))
                sgn = -1 if (n4 // 2) % 2 == 1 else 1
                g = self.v_xx(m); acc[g] = acc.get(g, Q0) + Fraction(2 * sgn * self.gmult(*m))
            if n2 >= 1:
                m = (n0, n1, n2 - 1, n3, n4)
                adds(self._y_iz_row('S1', 'T1', 'S1', m), Fraction(mult_int(*m), 8))
                msw = (m[0], m[2], m[1], m[3], m[4])
                sgn = -1 if (n4 // 2) % 2 == 1 else 1
                g = self.v_xx(msw); acc[g] = acc.get(g, Q0) + Fraction(2 * sgn * self.gmult(*msw))
            if n3 >= 1:
                m = (n0, n1, n2, n3 - 1, n4)
                adds(self._y_iz_row('T1', 'S1', 'S1', m), Fraction(mult_int(*m), 8))
                msw = (m[0], m[3], m[2], m[1], m[4])
                sgn = -1 if (n4 // 2) % 2 == 1 else 1
                g = self.v_xx(msw); acc[g] = acc.get(g, Q0) + Fraction(2 * sgn * self.gmult(*msw))
            if n4 >= 1:
                m4 = n4 - 1
                sgn = -1 if ((m4 + 1) // 2) % 2 == 1 else 1
                for mrot in [(n0, n1, n2, n3, m4), (n0, n3, n1, n2, m4), (n0, n2, n3, n1, m4)]:
                    g = self.v_xy(mrot); acc[g] = acc.get(g, Q0) + Fraction(2 * sgn * self.gmult(*mrot))
            den = Fraction(mult_int(n0, n1, n2, n3, n4))
            self.x7_map.append({k: v / den for k, v in acc.items() if v != 0})

        self.xT1_map = [self._y_iz_row('T1', 'T1', 'T1', tup) for tup in self.s3_6]
        self.xT_rest_map = []
        for cm, (m0, m1, m2, m3, m4) in enumerate(self.s3_6):
            c7 = self.c7_idx[(m0 + 1, m1, m2, m3, m4)]
            acc = {}
            for g, v in self.x7_map[c7].items(): acc[g] = acc.get(g, Q0) + Fraction(56, 6) * v
            for g, v in self.xT1_map[cm].items(): acc[g] = acc.get(g, Q0) - Fraction(1, 6) * v
            self.xT_rest_map.append({k: v for k, v in acc.items() if v != 0})

        # 2. Bivariate rows AI, AZ, AXY, unit_row
        self.AI_rows, self.AZ_rows, self.AXY_rows = [], [], []
        for i in range(7):
            ti = (6 - i, i, 0, 0, 0); sc = Fraction(comb(6, i), 8 * K)
            self.AI_rows.append({k: sc * v for k, v in self._y_iz_row('T1', 'T1', 'T1', ti).items() if v != 0})
            self.AZ_rows.append({k: sc * v for k, v in self._y_iz_row('S1', 'S1', 'T1', ti).items() if v != 0})
            self.AXY_rows.append({self.off_xy + i: Q1})
        self.unit_row = {col: v / (K ** 2) for col, v in self.AI_rows[0].items()}

        # 3. ALL named equalities (homogenized against tr_T1_3!)
        raw_eqs = {}
        raw_eqs["tr_T1_3"] = (self.AI_rows[0], K ** 2)
        raw_eqs["A_XY_0"] = ({self.off_xy: Q1}, Q0)

        # Orthogonality Y_0 Y_1 = 0
        for w in range(7):
            poly = self._poly_prod([self.R_SW[0]] * (6 - w) + [self.R_SW[3]] * w)
            for tag, bs in [("ortho_010", ('0','1','0')), ("ortho_011", ('0','1','1'))]:
                row = {}
                for key, (pr, pi) in poly.items():
                    if key[4] % 2 != 0: continue
                    require(pi == 0, f"Nonzero imaginary part in orthogonality row {tag}_w{w}")
                    g = self.v_triple(*bs, key)
                    row[g] = row.get(g, Q0) + pr
                row = {k: v for k, v in row.items() if v != 0}
                if row: raw_eqs[f"{tag}_w{w}"] = (row, Q0)

        # Bivariate MacWilliams, Shadow, KL
        self.base_ineqs = {}
        for i in range(1, 7): self.base_ineqs[f"A_XY_nn_{i}"] = {self.off_xy + i: Q1}
        dn, dm = Fraction(1, 128), Fraction(1, 64)
        for j in range(7):
            tB0, tBZ, tBXY, tS0, tSZ, tSXY = [], [], [], [], [], []
            for i in range(7):
                kj = Fraction(kraw(j, i, 6)); sg = Fraction((-1) ** i)
                tB0.extend([(dn*kj, self.AI_rows[i]), (dn*kj, self.AZ_rows[i]), (dn*kj, self.AXY_rows[i])])
                tBZ.extend([(dn*kj, self.AI_rows[i]), (dn*kj, self.AZ_rows[i]), (-dn*kj, self.AXY_rows[i])])
                tBXY.extend([(dm*kj, self.AI_rows[i]), (-dm*kj, self.AZ_rows[i])])
                tS0.extend([(dn*sg*kj, self.AI_rows[i]), (-dn*sg*kj, self.AZ_rows[i]), (-dn*sg*kj, self.AXY_rows[i])])
                tSZ.extend([(dn*sg*kj, self.AI_rows[i]), (-dn*sg*kj, self.AZ_rows[i]), (dn*sg*kj, self.AXY_rows[i])])
                tSXY.extend([(dm*sg*kj, self.AI_rows[i]), (dm*sg*kj, self.AZ_rows[i])])
            B0, BZ, BXY = lin_comb(tB0), lin_comb(tBZ), lin_comb(tBXY)
            self.base_ineqs[f"S0_{j}"] = lin_comb(tS0)
            self.base_ineqs[f"SZ_{j}"] = lin_comb(tSZ)
            self.base_ineqs[f"SXY_{j}"] = lin_comb(tSXY)
            self.base_ineqs[f"AI_nn_{j}"] = self.AI_rows[j]
            self.base_ineqs[f"AZ_nn_{j}"] = self.AZ_rows[j]
            d0 = lin_comb([(K, B0), (-Q1, self.AI_rows[j])])
            dZ = lin_comb([(K, BZ), (-Q1, self.AZ_rows[j])])
            dXY = lin_comb([(K, BXY), (-Q1, self.AXY_rows[j])])
            if j == 0:
                raw_eqs["KL_0_0"] = (d0, Q0); raw_eqs["KL_Z_0"] = (dZ, Q0); raw_eqs["KL_XY_0"] = (dXY, Q0)
            elif j == 1:
                raw_eqs["KL_0_1"] = (d0, Q0)
                self.base_ineqs[f"KB_A_Z_{j}"] = dZ; self.base_ineqs[f"KB_A_XY_{j}"] = dXY
            else:
                self.base_ineqs[f"KB_A_0_{j}"] = d0; self.base_ineqs[f"KB_A_Z_{j}"] = dZ; self.base_ineqs[f"KB_A_XY_{j}"] = dXY

        # XY diag, wt0, unsimplified idem7
        for w in range(7):
            tup = (6 - w, w, 0, 0, 0)
            raw_eqs[f"xy_diag_w{w}"] = ({self.v_xx(tup): Fraction(self.gmult(*tup)), self.off_xy + w: -K / Fraction(2)}, Q0)
        for tup in self.mxx6:
            if tup[1]+tup[2]+tup[4] == 0 or tup[1]+tup[3]+tup[4] == 0:
                raw_eqs[f"xy_wt0_xx_{tup}"] = ({self.v_xx(tup): Q1}, Q0)
        for tup in self.mxy6:
            if tup[1]+tup[2]+tup[4] == 0 or tup[1]+tup[3]+tup[4] == 0:
                raw_eqs[f"xy_wt0_xy_{tup}"] = ({self.v_xy(tup): Q1}, Q0)
        for w in range(7):
            rX = {self.off_xy + w: -Fraction(64)}
            for tups, vfn in [(self.mxx6, self.v_xx), (self.mxy6, self.v_xy)]:
                for tup in tups:
                    n0, n1, n2, n3, n4 = tup; gm = self.gmult(*tup); g = vfn(tup)
                    if n1+n2+n4 == w: rX[g] = rX.get(g, Q0) + Fraction(2 * gm)
                    if n2 < n3 and n1+n3+n4 == w: rX[g] = rX.get(g, Q0) + Fraction(2 * gm)
            rX = {k: v for k, v in rX.items() if v != 0}
            if rX: raw_eqs[f"idem7_X_w{w}"] = (rX, Q0)

            rI = {k: -Fraction(128) * v for k, v in self.AI_rows[w].items()}
            for tup in self.all6:
                n0, n1, n2, n3, n4 = tup
                if n1+n2+n4 != w: continue
                sgn4 = -1 if (n4 // 2) % 2 == 1 else 1
                cf = Fraction(sgn4 * mult_int(*tup), 8)
                for k, v in self._y_iz_row('T1','T1','T1', tup).items(): rI[k] = rI.get(k, Q0) + cf * v
                for k, v in self._y_iz_row('T1','S1','S1', tup).items(): rI[k] = rI.get(k, Q0) + cf * v
            for tup in self.mxx6:
                if tup[2]+tup[3]+tup[4] == w:
                    ms = 2 if tup[2] < tup[3] else 1
                    g = self.v_xx(tup); rI[g] = rI.get(g, Q0) + Fraction(2 * ms * self.gmult(*tup))
            rI = {k: v for k, v in rI.items() if v != 0}
            if rI: raw_eqs[f"idem7_I_unsimp_w{w}"] = (rI, Q0)

            rZ = {k: -Fraction(128) * v for k, v in self.AZ_rows[w].items()}
            for tup in self.all6:
                n0, n1, n2, n3, n4 = tup
                if n1+n2+n4 != w: continue
                sgn4 = -1 if (n4 // 2) % 2 == 1 else 1
                cf = Fraction(sgn4 * mult_int(*tup), 8)
                for k, v in self._y_iz_row('S1','T1','S1', tup).items(): rZ[k] = rZ.get(k, Q0) + cf * v
                for k, v in self._y_iz_row('S1','S1','T1', tup).items(): rZ[k] = rZ.get(k, Q0) + cf * v
            for tup in self.mxy6:
                if tup[2]+tup[3]+tup[4] == w:
                    ms = 2 if tup[2] < tup[3] else 1
                    g = self.v_xy(tup); rZ[g] = rZ.get(g, Q0) + Fraction(2 * ms * self.gmult(*tup))
            rZ = {k: v for k, v in rZ.items() if v != 0}
            if rZ: raw_eqs[f"idem7_Z_unsimp_w{w}"] = (rZ, Q0)

        # 7-qubit lifted KL & idem equalities mapped through x7_map
        def to_c7(t): s1, s2, s3 = sorted((t[1], t[2], t[3])); return self.c7_idx[(t[0], s1, s2, s3, t[4])]
        def poly_c7(vecs):
            p = self._poly_prod(vecs)
            re_d, im_d = {}, {}
            for k, (pr, pi) in p.items():
                if k[4] % 2 != 0: continue
                c = to_c7(k)
                if pr != 0: re_d[c] = re_d.get(c, Q0) + pr
                if pi != 0: im_d[c] = im_d.get(c, Q0) + pi
            return {k: v for k, v in re_d.items() if v != 0}, {k: v for k, v in im_d.items() if v != 0}
        def map_eq7(name, r7, rhs7):
            acc = {}
            for c7, v7 in r7.items():
                for g, vg in self.x7_map[c7].items(): acc[g] = acc.get(g, Q0) + v7 * vg
            acc = {k: v for k, v in acc.items() if v != 0}
            if acc: raw_eqs["eq7_" + name] = (acc, rhs7)

        map_eq7("trace_K3", {self.c7_idx[(7,0,0,0,0)]: Q1}, K ** 3)
        for w in range(8):
            sr, si = poly_c7([self.R_SW[0]]*(7-w) + [self.R_SW[3]]*w)
            ir, _  = poly_c7([e_vec(0)]*(7-w) + [e_vec(3)]*w)
            require(not si, f"Unexpected imaginary part in idem_w{w}")
            r7 = {c: K*sr.get(c, Q0) - ir.get(c, Q0) for c in set(sr)|set(ir)}
            r7 = {c: v for c, v in r7.items() if v != 0}
            if r7: map_eq7(f"idem_w{w}", r7, Q0)
        for aname, aa in [("E1",1),("E2",2),("E4",4)]:
            for w in range(7):
                sr, si = poly_c7([self.R_SW[aa]] + [self.R_SW[0]]*(6-w) + [self.R_SW[3]]*w)
                ir, ii = poly_c7([e_vec(aa)] + [e_vec(0)]*(6-w) + [e_vec(3)]*w)
                for pn, sd, id_ in [("re",sr,ir),("im",si,ii)]:
                    r7 = {c: K*sd.get(c, Q0) - id_.get(c, Q0) for c in set(sd)|set(id_)}
                    r7 = {c: v for c, v in r7.items() if v != 0}
                    if r7: map_eq7(f"kl1_{aname}_w{w}_{pn}", r7, Q0)
        sr, si = poly_c7([self.R_CY[2], self.R_CY[3]] + [self.R_CY[0]]*5)
        ir, ii = poly_c7([e_vec(2), e_vec(3)] + [e_vec(0)]*5)
        for pn, sd, id_ in [("re",sr,ir),("im",si,ii)]:
            r7 = {c: (K**2)*sd.get(c, Q0) - id_.get(c, Q0) for c in set(sd)|set(id_)}
            r7 = {c: v for c, v in r7.items() if v != 0}
            if r7: map_eq7(f"kl2_diff_{pn}", r7, Q0)

        # Exact Tr(T^2), Tr(T^3) on T1 and T_rest
        def trace_row6(pwr):
            p = self._poly_prod([self.R_SW[0]]*6 if pwr == 2 else [self.R_CY[0]]*6)
            out = {}
            for k, (pr, pi) in p.items():
                if k[4] % 2 != 0: continue
                require(pi == 0, f"Unexpected imaginary part in trace_row6({pwr})")
                s1, s2, s3 = sorted((k[1], k[2], k[3]))
                cm = self.s3_idx[(k[0], s1, s2, s3, k[4])]
                out[cm] = out.get(cm, Q0) + pr
            return {k: v for k, v in out.items() if v != 0}
        rt2, rt3 = trace_row6(2), trace_row6(3)
        for tag_t, map_t, a_row, dk in [("T1", self.xT1_map, self.AZ_rows[0], Q1),
                                         ("Trest", self.xT_rest_map, self.AI_rows[1], Fraction(6))]:
            for pwr, rt, rhs_v, ac in [(2, rt2, Fraction(4)*(K**2), Fraction(4)/dk),
                                        (3, rt3, Fraction(2)*K, Fraction(6)/(dk*K))]:
                acc = {}
                for cm, vm in rt.items():
                    for g, vg in map_t[cm].items(): acc[g] = acc.get(g, Q0) + vm * vg
                for g, va in a_row.items(): acc[g] = acc.get(g, Q0) - ac * va
                raw_eqs[f"exact_Tr{tag_t}_{pwr}"] = ({k: v for k, v in acc.items() if v != 0}, rhs_v)

        # Homogenize all equalities except tr_T1_3!
        self.eq_map = {}
        for ename, (row, rhs) in raw_eqs.items():
            if ename == "tr_T1_3":
                self.eq_map[ename] = (row, rhs)
            elif rhs != 0:
                nr = dict(row)
                for col, uv in self.unit_row.items(): nr[col] = nr.get(col, Q0) - rhs * uv
                self.eq_map[ename] = ({k: v for k, v in nr.items() if v != 0}, Q0)
            else:
                self.eq_map[ename] = (row, Q0)

        # 4. Precompute r1/r2-independent PSD blocks!
        self.base_blk_map = {}
        # B7_TERW_P_P_P & B7_TERW_P_P_Ptilde
        for tag7, is_sh in [("B7_TERW_P_P_P", False), ("B7_TERW_P_P_Ptilde", True)]:
            for (a, k), (sz, entries) in self.terw7_even.items():
                vm = {}
                for (ir, jr), terms in entries.items():
                    for tup, al in terms:
                        n0, n1, n2, n3, n4 = tup
                        c7 = to_c7(tup)
                        sgn4 = -1 if (n4 // 2) % 2 == 1 else 1
                        sh = ((-1) ** (n2 + n3 + n4)) if is_sh else 1
                        cf = al * Fraction(sgn4 * sh, (3 ** (n1 + n2 + n3)) * (6 ** n4))
                        for g, vg in self.x7_map[c7].items():
                            if g not in vm: vm[g] = [[Q0]*sz for _ in range(sz)]
                            vm[g][ir][jr] += cf * vg
                self.base_blk_map[f"{tag7}_a{a}_k{k}"] = (sz, vm)

        # Pure Y0, Y1, Pp 6q Terwilliger blocks
        for fam_tag, b_spec, is_sh in [
            ("TERW_P0_P0_P0", ('0','0','0'), False),
            ("TERW_P0_P0_P1", ('0','0','1'), False),
            ("TERW_P1_P1_P0", ('1','1','0'), False),
            ("TERW_P1_P1_P1", ('1','1','1'), False),
            ("TERW_Pp_Pp_Pp", ('T1','T1','T1'), False),
            ("TERW_Pp_Pp_Ppt", ('T1','T1','T1'), True),
        ]:
            for (a, k), (sz, entries) in self.terw6_even.items():
                vm = {}
                for (ir, jr), terms in entries.items():
                    for tup, al in terms:
                        n0, n1, n2, n3, n4 = tup
                        sgn4 = -1 if (n4 // 2) % 2 == 1 else 1
                        sh = ((-1) ** (n2 + n3 + n4)) if is_sh else 1
                        cf = al * Fraction(sgn4 * sh, (3 ** (n1 + n2 + n3)) * (6 ** n4))
                        if b_spec[0] == 'T1':
                            rdict = self._y_iz_row('T1', 'T1', 'T1', tup)
                        else:
                            rdict = {self.v_triple(*b_spec, tup): Q1}
                        for g, vg in rdict.items():
                            if g not in vm: vm[g] = [[Q0]*sz for _ in range(sz)]
                            vm[g][ir][jr] += cf * vg
                self.base_blk_map[f"{fam_tag}_a{a}_k{k}"] = (sz, vm)

        # XY 7q Terwilliger blocks (P, Ptilde, I-P) x (+1, -1)
        for tc in ('P', 'Ptilde', 'I-P'):
            for sgn in (+1, -1):
                tag = f"TERW_XY_{tc}_s{'p' if sgn > 0 else 'm'}"
                for (a, k), (sz, entries) in self.terw6_all.items():
                    vm = {}
                    for (ir, jr), terms in entries.items():
                        for tup, al in terms:
                            n0, n1, n2, n3, n4 = tup
                            wc = n2 + n3 + n4
                            if n4 % 2 == 0:
                                g = self.v_xx(tup)
                                if tc == 'P': cf = Q1
                                elif tc == 'Ptilde': cf = Fraction((-1) ** wc)
                                else: cf = Fraction(128, K) - Q1 if wc == 0 else -Q1
                            else:
                                g = self.v_xy(tup)
                                if tc == 'P': cf = Fraction(sgn)
                                elif tc == 'Ptilde': cf = Fraction(sgn * ((-1) ** (1 + wc)))
                                else: cf = Fraction(-sgn)
                            if g not in vm: vm[g] = [[Q0]*sz for _ in range(sz)]
                            vm[g][ir][jr] += al * cf
                    self.base_blk_map[f"{tag}_a{a}_k{k}"] = (sz, vm)

    def build_box_specific(self, a, b, c, d):
        """Return (ineq_map, blk_map) for box [a, b] x [c, d] in pure Fraction!"""
        K, K2 = self.K, self.K2
        d_eff = min(b, d)
        alpha2 = Q1 + d_eff
        ineqs = dict(self.base_ineqs)

        def hom(row, rhs):
            if rhs == 0: return dict(row)
            out = dict(row)
            for col, uv in self.unit_row.items(): out[col] = out.get(col, Q0) - rhs * uv
            return {k: v for k, v in out.items() if v != 0}

        ineqs["box_A0Z_lo"] = hom(self.AZ_rows[0], (K**2)*(a**2))
        ineqs["box_A0Z_hi"] = lin_comb([((K**2)*(b**2), self.unit_row), (-Q1, self.AZ_rows[0])])
        if c > 0:
            ineqs["box_A1I_lo"] = hom(self.AI_rows[1], (K**2)*(c**2))
        ineqs["box_A1I_hi"] = lin_comb([(Fraction(6)*(K**2)*(d_eff**2), self.unit_row), (-Q1, self.AI_rows[1])])

        t0 = (6, 0, 0, 0, 0); K3 = K ** 3
        g000, g001 = self.v_triple('0','0','0', t0), self.v_triple('0','0','1', t0)
        g110, g111 = self.v_triple('1','1','0', t0), self.v_triple('1','1','1', t0)
        ineqs["box_tr000_lo"] = hom({g000: Q1}, K3 * ((1+a)**3))
        ineqs["box_tr000_hi"] = lin_comb([(K3*((1+b)**3), self.unit_row), (-Q1, {g000: Q1})])
        ineqs["box_tr001_lo"] = hom({g001: Q1}, K3 * ((1+a)**2)*(1-a))
        ineqs["box_tr001_hi"] = lin_comb([(K3*((1+b)**2)*(1-b), self.unit_row), (-Q1, {g001: Q1})])
        ineqs["box_tr110_lo"] = hom({g110: Q1}, K3 * (1+b)*((1-b)**2))
        ineqs["box_tr110_hi"] = lin_comb([(K3*(1+a)*((1-a)**2), self.unit_row), (-Q1, {g110: Q1})])
        ineqs["box_tr111_lo"] = hom({g111: Q1}, K3 * ((1-b)**3))
        ineqs["box_tr111_hi"] = lin_comb([(K3*((1-a)**3), self.unit_row), (-Q1, {g111: Q1})])

        r01_lo, r01_hi = Fraction(1-b, 1+b), Fraction(1-a, 1+a)
        r10_lo, r10_hi = Fraction(1+a, 1-a), Fraction(1+b, 1-b)
        for w in range(1, 7):
            tw = (6-w, w, 0, 0, 0)
            i000, i001 = self.v_triple('0','0','0', tw), self.v_triple('0','0','1', tw)
            i110, i111 = self.v_triple('1','1','0', tw), self.v_triple('1','1','1', tw)
            ineqs[f"pt_01_lo_w{w}"] = {i001: Q1, i000: -r01_lo}
            ineqs[f"pt_01_hi_w{w}"] = {i000: r01_hi, i001: -Q1}
            ineqs[f"pt_10_lo_w{w}"] = {i110: Q1, i111: -r10_lo}
            ineqs[f"pt_10_hi_w{w}"] = {i111: r10_hi, i110: -Q1}

        TrR2 = Fraction(64)*alpha2 - K2
        AR2 = [{col: (TrR2**2)*v for col, v in self.unit_row.items()}]
        for w in range(1, 7):
            cm = self.s3_idx[(6-w, 0, 0, w, 0)]
            AR2.append({g: Fraction(comb(6, w), K2)*vg for g, vg in self.xT_rest_map[cm].items()})
        for j in range(7):
            ineqs[f"B6Rrest_{j}"] = lin_comb([(Fraction(kraw(j,i,6), 64), AR2[i]) for i in range(7)])
            ineqs[f"S6Rrest_{j}"] = lin_comb([(Fraction(((-1)**i)*kraw(j,i,6), 64), AR2[i]) for i in range(7)])

        c0, c1 = Fraction(1, 1+b), Fraction(1, 1-a)
        TrQt_max = Fraction(64) - K*(1+a)*c0 - K*(1-b)*c1
        AQt = [{col: (TrQt_max**2)*v for col, v in self.unit_row.items()}]
        for w in range(1, 7):
            tw = (6-w, w, 0, 0, 0); scw = Fraction(comb(6, w), K2); rw = {}
            for cf1, b1 in ((c0,'0'),(c1,'1')):
                for cf2, b2 in ((c0,'0'),(c1,'1')):
                    for b3 in ('0','1'):
                        g = self.v_triple(b1, b2, b3, tw)
                        rw[g] = rw.get(g, Q0) + cf1*cf2*scw
            AQt.append({k: v for k, v in rw.items() if v != 0})
        for j in range(7):
            ineqs[f"B6Qt_{j}"] = lin_comb([(Fraction(kraw(j,i,6), 64), AQt[i]) for i in range(7)])
            ineqs[f"S6Qt_{j}"] = lin_comb([(Fraction(((-1)**i)*kraw(j,i,6), 64), AQt[i]) for i in range(7)])

        # Box-dependent PSD blocks
        blks = dict(self.base_blk_map)
        # 1) Q_tilde blocks (T1_T1_Qt, T1_T1_Qt_shad, Y0_Y0_Qt, Y1_Y1_Qt)
        for knd in ("T1_T1_Qt", "T1_T1_Qt_shad", "Y0_Y0_Qt", "Y1_Y1_Qt"):
            is_sh = knd.endswith("_shad")
            for (aa, kk), (sz, entries) in self.terw6_even.items():
                vm = {}
                for (ir, jr), terms in entries.items():
                    for tup, al in terms:
                        n0, n1, n2, n3, n4 = tup; wc = n2 + n3 + n4
                        sgn4 = -1 if (n4 // 2) % 2 == 1 else 1
                        tal = al * Fraction(sgn4, (3**(n1+n2+n3))*(6**n4))
                        sh = Fraction((-1)**wc) if is_sh else Q1
                        rdict = {}
                        if knd in ("T1_T1_Qt", "T1_T1_Qt_shad"):
                            if wc == 0:
                                fI = Fraction(64, K2)
                                for b1 in ('0','1'):
                                    for b2 in ('0','1'):
                                        for b3 in ('0','1'):
                                            g = self.v_triple(b1, b2, b3, tup)
                                            rdict[g] = rdict.get(g, Q0) + fI
                            for b1 in ('0','1'):
                                for b2 in ('0','1'):
                                    for b3, cf3 in (('0', -c0), ('1', -c1)):
                                        g = self.v_triple(b1, b2, b3, tup)
                                        rdict[g] = rdict.get(g, Q0) + sh * cf3
                        elif knd == "Y0_Y0_Qt":
                            g0, g1 = self.v_triple('0','0','0', tup), self.v_triple('0','0','1', tup)
                            if wc == 0: rdict[g0] = rdict.get(g0, Q0) + Fraction(64, (1+a)*K)
                            rdict[g0] = rdict.get(g0, Q0) - c0
                            rdict[g1] = rdict.get(g1, Q0) - c1
                        else:  # Y1_Y1_Qt
                            g0, g1 = self.v_triple('1','1','0', tup), self.v_triple('1','1','1', tup)
                            if wc == 0: rdict[g1] = rdict.get(g1, Q0) + Fraction(64, (1-b)*K)
                            rdict[g0] = rdict.get(g0, Q0) - c0
                            rdict[g1] = rdict.get(g1, Q0) - c1
                        for g, vg in rdict.items():
                            if vg == 0: continue
                            if g not in vm: vm[g] = [[Q0]*sz for _ in range(sz)]
                            vm[g][ir][jr] += tal * vg
                blks[f"TERW_QT_{knd}_a{aa}_k{kk}"] = (sz, vm)

        # 2) QtQtQt & QtQtQt_shad principal minor blocks (i, j >= 1)
        for is_sh in (False, True):
            tag = "TERW_QtQtQt_shad" if is_sh else "TERW_QtQtQt"
            for (aa, kk), (sz_f, entries) in self.terw6_even.items():
                drop0 = (aa == 0 and kk == 0)
                sz = sz_f - 1 if drop0 else sz_f
                vm = {}
                for (ir, jr), terms in entries.items():
                    if drop0 and (ir == 0 or jr == 0): continue
                    ri, rj = (ir - 1 if drop0 else ir), (jr - 1 if drop0 else jr)
                    for tup, al in terms:
                        n0, n1, n2, n3, n4 = tup; wc = n2 + n3 + n4
                        if n1+n2+n4 == 0 or n1+n3+n4 == 0: continue
                        sgn4 = -1 if (n4 // 2) % 2 == 1 else 1
                        tal = al * Fraction(sgn4, (3**(n1+n2+n3))*(6**n4))
                        rdict = {}
                        if wc == 0:
                            fac = TrQt_max / K2
                            for cf1, b1 in ((c0,'0'),(c1,'1')):
                                for cf2, b2 in ((c0,'0'),(c1,'1')):
                                    for b3 in ('0','1'):
                                        g = self.v_triple(b1, b2, b3, tup)
                                        rdict[g] = rdict.get(g, Q0) + fac * cf1 * cf2
                        else:
                            sh = Fraction((-1)**wc) if is_sh else Q1
                            for cf1, b1 in ((c0,'0'),(c1,'1')):
                                for cf2, b2 in ((c0,'0'),(c1,'1')):
                                    for cf3, b3 in ((c0,'0'),(c1,'1')):
                                        g = self.v_triple(b1, b2, b3, tup)
                                        rdict[g] = rdict.get(g, Q0) - sh * cf1 * cf2 * cf3
                        for g, vg in rdict.items():
                            if vg == 0: continue
                            if g not in vm: vm[g] = [[Q0]*sz for _ in range(sz)]
                            vm[g][ri][rj] += tal * vg
                blks[f"{tag}_a{aa}_k{kk}"] = (sz, vm)

        # 3) BREST_TERW6_(TTR, TTRt, RRR, RRRt) mapped via xT_rest_map!
        def parse_ct(s):
            if s == 'T':      return [(Q1, 'T')]
            if s == 'R':      return [(alpha2, 'I'), (-Q1, 'T')]
            if s == 'Rtilde': return [(alpha2, 'I'), (-Q1, 'Tt')]
            raise ValueError(s)

        for ct in [('T','T','R'), ('T','T','Rtilde'), ('R','R','R'), ('R','R','Rtilde')]:
            terms_ct = [(s1*s2*s3, (b1, b2, b3))
                        for s1, b1 in parse_ct(ct[0])
                        for s2, b2 in parse_ct(ct[1])
                        for s3, b3 in parse_ct(ct[2])]
            tag = "BREST_TERW6_" + "_".join(ct)
            for (aa, kk), (sz, entries) in self.terw6_even.items():
                vm = {}
                for (ir, jr), terms in entries.items():
                    for tup, al in terms:
                        n0, n1, n2, n3, n4 = tup
                        cc = (n1+n2+n4, n1+n3+n4, n2+n3+n4)
                        sgn4 = -1 if (n4 // 2) % 2 == 1 else 1
                        tal = al * Fraction(sgn4, (3**(n1+n2+n3))*(6**n4))
                        tot_cf = Q0
                        for sgn, bs in terms_ct:
                            if any(bs[q] == 'I' and cc[q] > 0 for q in range(3)): continue
                            pt_s = 1
                            for q in range(3):
                                if bs[q] == 'Tt' and (cc[q] % 2 == 1): pt_s = -pt_s
                            nI = sum(1 for b_ in bs if b_ == 'I')
                            tot_cf += sgn * pt_s * (Fraction(64, K2) ** nI)
                        if tot_cf == 0: continue
                        s1_, s2_, s3_ = sorted((n1, n2, n3))
                        cm = self.s3_idx[(n0, s1_, s2_, s3_, n4)]
                        for g, vg in self.xT_rest_map[cm].items():
                            if g not in vm: vm[g] = [[Q0]*sz for _ in range(sz)]
                            vm[g][ir][jr] += tal * tot_cf * vg
                blks[f"{tag}_a{aa}_k{kk}"] = (sz, vm)

        return ineqs, blks


def verify_phase1_56var_cert(
    cert_path: Path,
    R_SW,
    R_CY,
    *,
    expected_K: Fraction,
    expected_pure: bool,
    expected_rho_lo: Fraction,
    expected_rho_hi: Fraction,
):
    """Independent replay of a 56-var Phase-1 certificate with explicit target/schema binding."""
    label = cert_path.name
    data = json.loads(cert_path.read_text(encoding="utf-8"))
    require(isinstance(data, dict), f"{label}: root must be a JSON object")
    require(
        isinstance(data.get("n"), int) and not isinstance(data.get("n"), bool) and data["n"] == 7,
        f"{label}: expected n=7, got {data.get('n')!r}",
    )
    require("K" in data and "pure" in data and "rho_lo" in data and "rho_hi" in data and "dual_obj" in data,
            f"{label}: missing required header field")
    require(isinstance(data["pure"], bool), f"{label}: 'pure' must be a boolean")
    K = Fraction(data["K"])
    rho_lo = Fraction(data["rho_lo"])
    rho_hi = Fraction(data["rho_hi"])
    pure = data["pure"]
    require(K == expected_K, f"{label}: expected K={expected_K}, got {K}")
    require(pure is expected_pure, f"{label}: expected pure={expected_pure}, got {pure}")
    require(rho_lo == expected_rho_lo, f"{label}: expected rho_lo={expected_rho_lo}, got {rho_lo}")
    require(rho_hi == expected_rho_hi, f"{label}: expected rho_hi={expected_rho_hi}, got {rho_hi}")
    require(Q0 <= rho_lo <= rho_hi, f"{label}: invalid interval [{rho_lo}, {rho_hi}]")
    # Build 56-var model from scratch
    c7_list = []
    for n4 in range(0, 8, 2):
        for n0 in range(8 - n4):
            rem = 7 - n4 - n0
            for n1 in range(rem + 1):
                for n2 in range(n1, rem - n1 + 1):
                    n3 = rem - n1 - n2
                    if n3 >= n2: c7_list.append((n0, n1, n2, n3, n4))
    c7_idx = {t: i for i, t in enumerate(c7_list)}
    def to_c7(t): s1,s2,s3 = sorted((t[1],t[2],t[3])); return c7_idx[(t[0],s1,s2,s3,t[4])]
    def pprod(vecs):
        poly = {(0,0,0,0,0): (Q1, Q0)}
        for vq in vecs:
            nz = [(a, vq[a]) for a in range(5) if vq[a] != (Q0, Q0)]
            np_ = {}
            for k, pv in poly.items():
                for a, vv in nz:
                    nk = (k[0]+(a==0),k[1]+(a==1),k[2]+(a==2),k[3]+(a==3),k[4]+(a==4))
                    np_[nk] = c_add(np_.get(nk, (Q0, Q0)), c_mul(pv, vv))
            poly = {k: v for k, v in np_.items() if v != (Q0, Q0)}
        re_d, im_d = {}, {}
        for k, (pr, pi) in poly.items():
            if k[4] % 2 != 0: continue
            c = to_c7(k)
            if pr != 0: re_d[c] = re_d.get(c, Q0) + pr
            if pi != 0: im_d[c] = im_d.get(c, Q0) + pi
        return {k: v for k, v in re_d.items() if v != 0}, {k: v for k, v in im_d.items() if v != 0}
    def ev(a): return [(Q1 if b == a else Q0, Q0) for b in range(5)]
    eq_map = {}
    c0, ca1 = c7_idx[(7,0,0,0,0)], c7_idx[(6,0,0,1,0)]
    eq_map["trace_K3"] = ({c0: Q1}, K**3)
    for w in range(8):
        sr, si = pprod([R_SW[0]]*(7-w) + [R_SW[3]]*w); ir, _ = pprod([ev(0)]*(7-w)+[ev(3)]*w)
        r = {c: K*sr.get(c,Q0)-ir.get(c,Q0) for c in set(sr)|set(ir)}
        r = {c: v for c, v in r.items() if v != 0}
        if r: eq_map[f"idem_w{w}"] = (r, Q0)
    for an, aa in [("E1",1),("E2",2),("E4",4)]:
        for w in range(7):
            sr, si = pprod([R_SW[aa]]+[R_SW[0]]*(6-w)+[R_SW[3]]*w)
            ir, ii = pprod([ev(aa)]+[ev(0)]*(6-w)+[ev(3)]*w)
            for pn, sd, id_ in [("re",sr,ir),("im",si,ii)]:
                r = {c: K*sd.get(c,Q0)-id_.get(c,Q0) for c in set(sd)|set(id_)}
                r = {c: v for c, v in r.items() if v != 0}
                if r: eq_map[f"kl1_{an}_w{w}_{pn}"] = (r, Q0)
    sr, si = pprod([R_CY[2],R_CY[3]]+[R_CY[0]]*5); ir, ii = pprod([ev(2),ev(3)]+[ev(0)]*5)
    for pn, sd, id_ in [("re",sr,ir),("im",si,ii)]:
        r = {c: (K**2)*sd.get(c,Q0)-id_.get(c,Q0) for c in set(sd)|set(id_)}
        r = {c: v for c, v in r.items() if v != 0}
        if r: eq_map[f"kl2_diff_{pn}"] = (r, Q0)
    if pure:
        for c, t in enumerate(c7_list):
            if t[1]+t[2]+t[4]==1 or t[1]+t[3]+t[4]==1 or t[2]+t[3]+t[4]==1:
                eq_map[f"pure_{t[0]}_{t[1]}_{t[2]}_{t[3]}_{t[4]}"] = ({c: Q1}, Q0)
    for pwr, bv, c1c, c0c in [(2, R_SW[0], Fraction(4,K), Fraction(4,K)), (3, R_CY[0], Fraction(6,K**2), Fraction(2,K**2))]:
        sr, _ = pprod([ev(0)]+[bv]*6)
        r = {c: Fraction(8)*v for c, v in sr.items()}
        r[ca1] = r.get(ca1,Q0)-c1c; r[c0] = r.get(c0,Q0)-c0c
        eq_map[f"exact_TrT{pwr}"] = ({c:v for c,v in r.items() if v!=0}, Q0)

    ineq_map = {}
    A7 = [{c7_idx[(7-w,0,0,w,0)]: Fraction(comb(7,w), K)} for w in range(8)]
    for j in range(8):
        ineq_map[f"A7_{j}"] = A7[j]
        ineq_map[f"S7_{j}"] = lin_comb([(Fraction(((-1)**i)*kraw(j,i,7),128), A7[i]) for i in range(8)])
        if j >= 2:
            B7j = lin_comb([(Fraction(kraw(j,i,7),128), A7[i]) for i in range(8)])
            ineq_map[f"KBA7_{j}"] = lin_comb([(K, B7j), (-Q1, A7[j])])
    al = Q1 + rho_hi; K2 = 2*K; TrR = Fraction(64)*al - K2
    AR = [{c0: (TrR**2)/(K**3)}] + [{k: Fraction(4*(7-w),7)*v for k,v in A7[w].items()} for w in range(1,7)]
    for j in range(7):
        ineq_map[f"B6R_{j}"] = lin_comb([(Fraction(kraw(j,i,6),64), AR[i]) for i in range(7)])
        ineq_map[f"S6R_{j}"] = lin_comb([(Fraction(((-1)**i)*kraw(j,i,6),64), AR[i]) for i in range(7)])
    if rho_lo > 0: ineq_map["A1_lo"] = lin_comb([(Q1, A7[1]), (-(rho_lo**2)/K, {c0: Q1})])
    if not pure: ineq_map["A1_hi"] = lin_comb([(Fraction(7)*(rho_hi**2)/K, {c0: Q1}), (-Q1, A7[1])])

    blk_map = {}
    for a in range(8):
        for k in range(a, (7+a)//2+1):
            ilo, ihi = k, 7+a-k; sz = ihi-ilo+1; vm = {}
            for i in range(ilo, ihi+1):
                for j in range(ilo, ihi+1):
                    for t in range(max(a, i+j-7), min(i,j)+1):
                        bv = beta_fn(i-a, j-a, k-a, 7-a, t-a)
                        if bv == 0: continue
                        for p in range(0, t+1):
                            if (t-p)%2 != 0: continue
                            sv = sum(((-1)**(a-g))*comb(a,g)*comb(t-a,p-g)*(2**(t-a-p+g)) for g in range(max(0,p-(t-a)), min(a,p)+1))
                            if sv == 0: continue
                            n0,n1,n2,n3,n4 = 7-(i+j-t), p, i-t, j-t, t-p
                            c = to_c7((n0,n1,n2,n3,n4)); sgn4 = -1 if (n4//2)%2==1 else 1
                            cf = Fraction(bv*sv, 3**t)*Fraction(sgn4, (3**(n1+n2+n3))*(6**n4))
                            if c not in vm: vm[c] = [[Q0]*sz for _ in range(sz)]
                            vm[c][i-ilo][j-ilo] += cf
            blk_map[f"TERW_P_P_P_a{a}_k{k}"] = (sz, vm)
    for a in range(7):
        for k in range(a, (6+a)//2+1):
            ilo, ihi = k, 6+a-k; sz = ihi-ilo+1; vm = {}
            for i in range(ilo, ihi+1):
                for j in range(ilo, ihi+1):
                    for t in range(max(a, i+j-6), min(i,j)+1):
                        bv = beta_fn(i-a, j-a, k-a, 6-a, t-a)
                        if bv == 0: continue
                        for p in range(0, t+1):
                            if (t-p)%2 != 0: continue
                            sv = sum(((-1)**(a-g))*comb(a,g)*comb(t-a,p-g)*(2**(t-a-p+g)) for g in range(max(0,p-(t-a)), min(a,p)+1))
                            if sv == 0: continue
                            m0,m1,m2,m3,m4 = 6-(i+j-t), p, i-t, j-t, t-p
                            c = to_c7((m0+1,m1,m2,m3,m4)); sgn4 = -1 if (m4//2)%2==1 else 1
                            trf = al*Fraction(64, K2) - Q1 if (m2==0 and m3==0 and m4==0) else -Q1
                            cf = Fraction(8)*trf*Fraction(bv*sv, 3**t)*Fraction(sgn4, (3**(m1+m2+m3))*(6**m4))
                            if c not in vm: vm[c] = [[Q0]*sz for _ in range(sz)]
                            vm[c][i-ilo][j-ilo] += cf
            blk_map[f"TERW6_T_T_R_a{a}_k{k}"] = (sz, vm)

    verified_eqs, verified_ineqs, verified_blocks, n_piv, _ = validate_and_parse_dual_cert(
        data, eq_map, ineq_map, blk_map, label
    )
    obj = sum((nv * eq_map[en][1] for en, nv in verified_eqs), Q0)
    require(obj == Fraction(data["dual_obj"]) and obj > 0, f"{label}: dual objective check failed ({obj})")
    for c in range(56):
        acc = Q0
        for en, nv in verified_eqs:
            if c in eq_map[en][0]: acc += nv * eq_map[en][0][c]
        for iname, lv in verified_ineqs:
            if c in ineq_map[iname]: acc += lv * ineq_map[iname][c]
        for bname, sz, Zm in verified_blocks:
            _, vm = blk_map[bname]
            if c in vm:
                fm = vm[c]
                for r in range(sz):
                    for col in range(sz):
                        if fm[r][col] != 0: acc += Zm[r][col] * fm[r][col]
        require(acc == 0, f"{label}: 56-var stationarity fail at {c}: {acc}")
    return rho_lo, rho_hi, float(obj), n_piv


def verify_single_box_cert(cf: Path, model: IndependentBoxModel):
    """Strictly verify a single Phase-2 375-variable box certificate with zero silent truncation."""
    label = cf.name
    with gzip.open(cf, "rt", encoding="utf-8") as gz:
        data = json.load(gz)
    require(isinstance(data, dict), f"{label}: certificate root must be a JSON object")
    require(
        isinstance(data.get("n"), int) and not isinstance(data.get("n"), bool) and data["n"] == 7,
        f"{label}: expected n=7, got {data.get('n')!r}",
    )
    require("K" in data and Fraction(data["K"]) == Fraction(26), f"{label}: expected K=26")
    for key in ("a", "b", "c", "d", "dual_obj"):
        require(key in data, f"{label}: missing required field '{key}'")
    a, b, c, d = Fraction(data["a"]), Fraction(data["b"]), Fraction(data["c"]), Fraction(data["d"])
    require(Q0 <= a <= b <= Fraction(1, 3), f"{label}: monotonicity precondition b <= 1/3 violated!")
    require(Q0 <= c <= d <= b, f"{label}: box ordering violated!")
    ineq_map, blk_map = model.build_box_specific(a, b, c, d)

    verified_eqs, verified_ineqs, verified_blocks, box_pivs, min_p = validate_and_parse_dual_cert(
        data, model.eq_map, ineq_map, blk_map, label
    )
    obj = sum((nv * model.eq_map[en][1] for en, nv in verified_eqs), Q0)
    require(obj == Fraction(data["dual_obj"]) and obj > 0, f"{label}: obj fail ({obj})")

    for col in range(375):
        acc = Q0
        for en, nv in verified_eqs:
            row, _ = model.eq_map[en]
            if col in row: acc += nv * row[col]
        for iname, lv in verified_ineqs:
            row = ineq_map[iname]
            if col in row: acc += lv * row[col]
        for bname, sz, Zm in verified_blocks:
            _, vm = blk_map[bname]
            if col in vm:
                fm = vm[col]
                for r in range(sz):
                    for cc in range(sz):
                        if fm[r][cc] != 0: acc += Zm[r][cc] * fm[r][cc]
        require(acc == 0, f"{label}: stationarity fail at col {col}: {acc}")

    return (a, b, c, d), obj, len(verified_blocks), box_pivs, min_p


def verify_all(base_dir: Path | None = None, verify_wall: bool = True):
    t_all = time.time()
    if base_dir is None:
        base_dir = Path(__file__).resolve().parent
    certs_dir = base_dir / "k26_general_certs"

    print("=== ZERO-SHARED-CODE PURE-STDLIB FRACTION FULL-DOMAIN VERIFICATION ===")
    # 1. Lower bound K >= 24
    verify_rains_lower_bound()

    # 2. Exact Rains Thm 2 domain bound at K = 26
    max_sum_r2 = -(Fraction(5, 26) - Fraction(3, 16)) / (Fraction(1, 26) - Fraction(3, 16))
    require(max_sum_r2 == Fraction(1, 31) and max_sum_r2 < Fraction(18, 100) ** 2,
            f"Rains Thm 2 bound check failed: {max_sum_r2}")
    print(f"[2. RAINS THM 2] sum_j r_j^2 <= {max_sum_r2} < (18/100)^2 = {Fraction(18,100)**2} VERIFIED!")

    # 3. Single-qubit 8x8 algebra from scratch
    R_SW, R_CY = compute_single_qubit_tables()

    # 2B. Auxiliary K = 80/3 3-copy wall verification (independent of the main K = 26 exclusion proof)
    if verify_wall:
        verify_auxiliary_3copy_wall_80_3(R_SW, R_CY)

    # 4. Replay Phase-1 56-var certificates with explicit K=26, purity, and interval binding
    r0_lo, r0_hi, obj0, p0 = verify_phase1_56var_cert(
        base_dir / "exact_ldlt_cert_general_7_26_2_rho_0p03.json",
        R_SW,
        R_CY,
        expected_K=Fraction(26),
        expected_pure=False,
        expected_rho_lo=Fraction(0),
        expected_rho_hi=Fraction(3, 100),
    )
    print(f"[3A. PHASE-1 CERT] r1 in [0, 3/100]       PASS | obj={obj0:.6e} > 0, {p0} LDL^T pivots > 0, 56/56 exact 0/1!")
    r1_lo, r1_hi, obj1, p1 = verify_phase1_56var_cert(
        base_dir / "exact_ldlt_cert_general_7_26_2_rho_0p16_0p18.json",
        R_SW,
        R_CY,
        expected_K=Fraction(26),
        expected_pure=False,
        expected_rho_lo=Fraction(16, 100),
        expected_rho_hi=Fraction(18, 100),
    )
    print(f"[3B. PHASE-1 CERT] r1 in [16/100, 18/100] PASS | obj={obj1:.6e} > 0, {p1} LDL^T pivots > 0, 56/56 exact 0/1!")
    _, _, objp, pp = verify_phase1_56var_cert(
        base_dir / "exact_ldlt_cert_pure_7_26_2.json",
        R_SW,
        R_CY,
        expected_K=Fraction(26),
        expected_pure=True,
        expected_rho_lo=Fraction(0),
        expected_rho_hi=Fraction(0),
    )
    print(f"[3C. PURE CONTROL] pure ((7,26,2))_2      PASS | obj={objp:.6e} > 0, {pp} LDL^T pivots > 0, 56/56 exact 0/1!")

    # 5. Replay ALL 38 Phase-2 375-variable Box Certificates!
    t_mod = time.time()
    model = IndependentBoxModel(R_SW, R_CY)
    print(f"[4. 375-VAR MODEL] Reconstructed from scratch over Q in {time.time()-t_mod:.2f}s")

    expected_box_names = [f"box_{i:02d}.json.gz" for i in range(38)]
    cert_files = sorted(certs_dir.glob("box_*.json.gz"))
    require(
        [cf.name for cf in cert_files] == expected_box_names,
        f"Expected exact 38 box certs box_00..box_37, found {[cf.name for cf in cert_files]}",
    )

    verified_boxes = []
    phase1_general_pivots = p0 + p1
    phase2_box_pivots = 0
    for cf in cert_files:
        tb = time.time()
        (a, b, c, d), obj, n_blks, box_pivs, min_p = verify_single_box_cert(cf, model)
        verified_boxes.append((a, b, c, d))
        phase2_box_pivots += box_pivs
        print(f"  [PASS {cf.name}] [{float(a):.4f},{float(b):.4f}]x[{float(c):.4f},{float(d):.4f}] | "
              f"obj={float(obj):.3e}>0 | {n_blks:3d} blks / {box_pivs:4d} pivs (min={float(min_p):.2e}) | "
              f"375/375 exact 0/1 ({time.time()-tb:.2f}s)")

    main_proof_pivots = phase1_general_pivots + phase2_box_pivots
    all_replayed_pivots = main_proof_pivots + pp

    # 6. EXACT 2D RATIONAL ZERO-GAP TILING PROOF OF ENTIRE DOMAIN!
    xs = sorted(set([Fraction(3,100), Fraction(16,100)] + [bx[0] for bx in verified_boxes] + [bx[1] for bx in verified_boxes]))
    ys = sorted(set([Fraction(0), Fraction(16,100)] + [bx[2] for bx in verified_boxes] + [bx[3] for bx in verified_boxes]))
    n_dom_cells = 0
    for i in range(len(xs) - 1):
        x0, x1 = xs[i], xs[i + 1]
        for j in range(len(ys) - 1):
            y0, y1 = ys[j], ys[j + 1]
            if y0 >= x1:
                continue
            if x0 * x0 + y0 * y0 > Fraction(1, 31):
                continue
            n_dom_cells += 1
            covered = any(a <= x0 and x1 <= b and c <= y0 and y1 <= d for (a, b, c, d) in verified_boxes)
            require(covered, f"UNCOVERED CELL: [{x0}, {x1}] x [{y0}, {y1}]!")

    require(n_dom_cells == 283, f"Expected 283 elementary domain cells, got {n_dom_cells}")
    print(f"\n[5. ZERO-GAP 2D TILING] ALL {n_dom_cells}/{n_dom_cells} elementary rational cells covering "
          f"{{3/100 <= r1 <= 16/100, 0 <= r2 <= r1, r1^2 + r2^2 <= 1/31}} are 100% covered (ZERO holes)!")
    print(f"\n========================================================================")
    print(f"UNCONDITIONAL THEOREM CERTIFIED IN PURE STDLIB FRACTION ({time.time()-t_all:.1f}s):")
    print(f"  NO GENERAL ((7, 26, 2))_2 QUANTUM CODE EXISTS (24 <= K_max^(2)(7,2) <= 25)")
    print(f"  Main general-code proof : 40 exact rational LDL^T certs (2 Phase-1 + 38 boxes) | {main_proof_pivots} pivots ({phase1_general_pivots} + {phase2_box_pivots})")
    print(f"  Standalone pure control :  1 exact rational LDL^T cert  (pure ((7,26,2))_2)    | {pp} pivots")
    print(f"  All replayed total      : 41 exact rational LDL^T certs                        | {all_replayed_pivots} strictly positive pivots | 0 floats!")
    print(f"========================================================================")


def main():
    parser = argparse.ArgumentParser(description="Independent pure-stdlib Fraction verifier for A49 ((7, 26, 2))_2 exclusion.")
    parser.add_argument("--base-dir", type=Path, default=None, help="Directory containing Phase-1 certs and k26_general_certs/")
    parser.add_argument("--skip-wall", action="store_true", help="Skip the auxiliary K=80/3 3-copy wall verification")
    args = parser.parse_args()
    verify_all(base_dir=args.base_dir, verify_wall=not args.skip_wall)


if __name__ == '__main__':
    main()
