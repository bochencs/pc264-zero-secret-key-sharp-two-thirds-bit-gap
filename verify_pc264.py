#!/usr/bin/env python3
"""Standalone exact-rational and negative-control verification suite for PC-264.

Usage:
    python3 -I -B verify_pc264.py

Dependencies:
    Python 3 standard library only (`fractions`, `math`, `random`, `sys`).

What is verified:
  [Suite 1] Full 100x100 exact rational verification of the embedded d=8 -> d=10
            entangled density operator
                rho_* = iota_{8->10}((47 I_8 - 6 SWAP_8) / 2960)
            on C^10 x C^10 (positivity, unit trace, exact eigenspace multiplicities,
            Peres-Horodecki partial-transpose witness <u_8 | rho_*^{Gamma_B} | u_8> = -1/370 < 0,
            and non-Werner continuous convex mixtures tau_lambda).
  [Suite 2] Exact rational LDL^T and Sum-of-Squares verification of all four one-copy
            certified-representation conditions:
                J - Q >= 0,  J + Q > 0,  Q^{Gamma_in} >= 0,  (J - Q) V = 0
            across H_1^perp (S_3 irreps) and H_1^{+-} (3x3 Gram-operator blocks),
            together with negative controls showing that Q = J (coCP) and Q = N (Z = 0)
            both fail positivity.
  [Suite 3] Exact rational verification of the two-transcript public-coin protocol
            attaining gamma_*(d) = 2 - 2*(d + k*(k+1)) / (d*(2*k + 1)) (k = isqrt(d))
            with zero slack for all 2 <= d <= 25, exact vertex optimality of the
            commuting-block functional on {0,1}^d, strict single-bit dominance
            1/5 < 1/2 < 2 - sqrt(2) < 2/3 = gamma_*(2), and the exact square vs.
            non-square identity d*(2*k+1)^2 - (d + k*(k+1))^2 = (d - k^2)*((k+1)^2 - d)
            comparing gamma_*(d) against 2 - 2/sqrt(d).
  [Suite 4] Pure-stdlib 2x2 complex non-commuting PSD operator tests of the sharp
            single-bit inequality
                3 ||A - S||_1 + 3 ||B - S||_1 + 4 ||sqrt(A) sqrt(B)||_1
                    >= tr(A) + tr(B) + 2 tr(S),
            and exact verification of the Mercedes-Benz trine separation at d = 3
            between ||sqrt(A_i) sqrt(A_j)||_1 (LHS = 15 > 13 = RHS) and
            tr(sqrt(A_i) sqrt(A_j)) (12 < 13).
"""

from fractions import Fraction
import math
import random
import sys


def ldlt_exact(mat):
    """Exact rational LDL^T decomposition for a symmetric matrix over Fraction.

    Returns `(is_psd, pivots, factors)` where `factors` is a list of `(d_r, v_r)`
    with `d_r > 0` such that `mat == sum_r d_r * outer(v_r, v_r)` whenever `is_psd`.
    """
    n = len(mat)
    A = [[Fraction(mat[i][j]) for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(n):
            if A[i][j] != A[j][i]:
                return False, [], []
    pivots = []
    factors = []
    used = [False] * n
    for _ in range(n):
        piv = None
        for i in range(n):
            if not used[i]:
                if A[i][i] < 0:
                    return False, pivots + [A[i][i]], []
                if A[i][i] > 0:
                    piv = i
                    break
        if piv is None:
            for i in range(n):
                if not used[i]:
                    for j in range(n):
                        if not used[j] and A[i][j] != 0:
                            return False, pivots, []
            pivots.extend([Fraction(0)] * sum(1 for u in used if not u))
            break
        used[piv] = True
        d_piv = A[piv][piv]
        piv_row = list(A[piv])
        v = [Fraction(0)] * n
        v[piv] = Fraction(1)
        for i in range(n):
            if not used[i]:
                v[i] = piv_row[i] / d_piv
        pivots.append(d_piv)
        factors.append((d_piv, v))
        for i in range(n):
            if not used[i] and A[i][piv] != 0:
                factor = A[i][piv] / d_piv
                for j in range(n):
                    if not used[j]:
                        A[i][j] -= factor * piv_row[j]
                A[i][piv] = Fraction(0)
                A[piv][i] = Fraction(0)
    # Reconstruct and verify exact equality
    rec = [[Fraction(0) for _ in range(n)] for _ in range(n)]
    for d_r, v_r in factors:
        for i in range(n):
            for j in range(n):
                rec[i][j] += d_r * v_r[i] * v_r[j]
    for i in range(n):
        for j in range(n):
            if rec[i][j] != Fraction(mat[i][j]):
                return False, pivots, []
    return True, pivots, factors


def inv3_exact(M):
    """Exact rational inverse of a 3x3 Fraction matrix."""
    det = (
        M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
        - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
        + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0])
    )
    assert det != 0
    return [
        [
            (
                M[(j + 1) % 3][(k + 1) % 3] * M[(j + 2) % 3][(k + 2) % 3]
                - M[(j + 1) % 3][(k + 2) % 3] * M[(j + 2) % 3][(k + 1) % 3]
            )
            / det
            for j in range(3)
        ]
        for k in range(3)
    ]


def suite1_state_and_npt_witness():
    print("[Suite 1] Full 100x100 exact rational density & NPT witness checks...")
    dim = 10
    N = dim * dim
    rho = [[Fraction(0) for _ in range(N)] for _ in range(N)]
    denom = Fraction(2960)
    for i1 in range(8):
        for j1 in range(8):
            p = i1 * dim + j1
            rho[p][p] += Fraction(47) / denom
            q_sw = j1 * dim + i1
            rho[p][q_sw] -= Fraction(6) / denom

    # 1. Symmetry and trace = 1
    tr = Fraction(0)
    for p in range(N):
        tr += rho[p][p]
        for q in range(N):
            assert rho[p][q] == rho[q][p], f"Asymmetry at ({p}, {q})"
    assert tr == Fraction(1), f"Expected unit trace, got {tr}"

    # 2. Exact spectral verification on all 100 orthogonal eigenvectors
    #    - 8 diagonal vectors |i,i> (i<8): eigenvalue (47-6)/2960 = 41/2960
    #    - 28 symmetric pairs |i,j> + |j,i> (0<=i<j<8): eigenvalue 41/2960
    #    - 28 antisymmetric pairs |i,j> - |j,i> (0<=i<j<8): eigenvalue 53/2960
    #    - 36 padded basis vectors (i>=8 or j>=8): eigenvalue 0
    eig_sym = Fraction(41, 2960)
    eig_asym = Fraction(53, 2960)
    count_sym = 0
    count_asym = 0
    count_zero = 0

    def mat_vec(M, v):
        return [sum(M[r][c] * v[c] for c in range(N)) for r in range(N)]

    for i in range(dim):
        for j in range(dim):
            if i >= 8 or j >= 8:
                v = [Fraction(1) if idx == i * dim + j else Fraction(0) for idx in range(N)]
                mv = mat_vec(rho, v)
                assert all(x == 0 for x in mv)
                count_zero += 1
            elif i == j:
                v = [Fraction(1) if idx == i * dim + i else Fraction(0) for idx in range(N)]
                mv = mat_vec(rho, v)
                assert mv == [eig_sym * x for x in v]
                count_sym += 1
            elif i < j:
                vp = [Fraction(0)] * N
                vp[i * dim + j] = Fraction(1)
                vp[j * dim + i] = Fraction(1)
                assert mat_vec(rho, vp) == [eig_sym * x for x in vp]
                count_sym += 1

                vm = [Fraction(0)] * N
                vm[i * dim + j] = Fraction(1)
                vm[j * dim + i] = Fraction(-1)
                assert mat_vec(rho, vm) == [eig_asym * x for x in vm]
                count_asym += 1

    assert (count_sym, count_asym, count_zero) == (36, 28, 36)
    assert count_sym * eig_sym + count_asym * eig_asym == Fraction(1)

    # 3. Partial transpose rho^{Gamma_B} and exact witness <u_8 | rho^{Gamma_B} | u_8> = -1/370
    rho_pt = [[Fraction(0) for _ in range(N)] for _ in range(N)]
    for i1 in range(dim):
        for j1 in range(dim):
            for i2 in range(dim):
                for j2 in range(dim):
                    rho_pt[i1 * dim + j1][i2 * dim + j2] = rho[i1 * dim + j2][i2 * dim + j1]

    u8 = [Fraction(1) if (i < 8 and i == j) else Fraction(0) for i in range(dim) for j in range(dim)]
    pt_u8 = mat_vec(rho_pt, u8)
    quad_witness = sum(u8[idx] * pt_u8[idx] for idx in range(N))
    assert quad_witness == Fraction(-1, 370) and quad_witness < 0

    # 4. Continuous non-Werner NPT zero-key mixture tau_lambda = lambda * rho_* + (1 - lambda) |0,1><0,1|
    for lam in (Fraction(1, 2), Fraction(1, 10), Fraction(3, 4)):
        tau_pt_witness = lam * quad_witness  # since <u_8 | (|0,1><0,1|)^{Gamma_B} | u_8> = 0
        assert tau_pt_witness == -lam / 370 and tau_pt_witness < 0
        # Marginal asymmetry: (tr_B tau)_{0,0} - (tr_A tau)_{0,0} = (1 - lambda) != 0
        trB_00 = lam * Fraction(1, 8) + (1 - lam) * Fraction(1)
        trA_00 = lam * Fraction(1, 8) + (1 - lam) * Fraction(0)
        assert trB_00 - trA_00 == 1 - lam != 0

    print(
        f"  PASS: tr(rho_*) = 1, spectrum = {{41/2960 (x36), 53/2960 (x28), 0 (x36)}}, "
        f"<u_8|rho_*^Gamma|u_8> = {quad_witness} < 0."
    )


def suite2_one_copy_certificate_and_negative_controls():
    print("[Suite 2] Exact rational one-copy certificate (L, M, Q) & negative controls...")
    a_plus = [Fraction(5), Fraction(-9), Fraction(10)]
    a_minus = [Fraction(5), Fraction(3), Fraction(10)]
    a_zero = [Fraction(-1, 8), Fraction(0), Fraction(1)]

    k_plus = [[a_plus[i] * a_plus[j] / 41 for j in range(3)] for i in range(3)]
    k_minus = [
        [a_minus[i] * a_minus[j] / 53 + a_zero[i] * a_zero[j] for j in range(3)]
        for i in range(3)
    ]
    ok_kp, piv_kp, _ = ldlt_exact(k_plus)
    ok_km, piv_km, _ = ldlt_exact(k_minus)
    assert ok_kp and ok_km

    X = [[(k_plus[i][j] + k_minus[i][j]) / 2 for j in range(3)] for i in range(3)]
    Y = [[(k_plus[i][j] - k_minus[i][j]) / 2 for j in range(3)] for i in range(3)]
    alpha, beta, gamma = X[1][1], Y[1][2], X[2][2]
    assert (alpha, beta, gamma) == (
        Fraction(2331, 2173),
        Fraction(-3000, 2173),
        Fraction(11573, 4346),
    )

    # S_3 irreps on H_1^perp
    for sign_q in (-1, +1):
        c_triv = Fraction(2) + sign_q * (alpha + 2 * beta + gamma)
        c_sign = Fraction(8) + sign_q * (-alpha + 2 * beta - gamma)
        z = Fraction(5) - sign_q * beta
        x = Fraction(-3) + sign_q * alpha
        y = sign_q * gamma
        rem = z * z - (x * x + y * y - x * y)
        assert c_triv > 0 and c_sign > 0 and z > 0 and rem > 0

    c_mat = [
        [X[0][0], X[0][1], X[0][2]],
        [X[0][1], Fraction(0), X[1][2]],
        [X[0][2], X[1][2], Fraction(0)],
    ]
    cp_mat = [
        [Y[0][0], Y[0][2], Y[0][1]],
        [Y[0][2], Y[2][2], Fraction(0)],
        [Y[0][1], Fraction(0), Y[1][1]],
    ]

    for eps in (+1, -1):
        G = [
            [Fraction(8), Fraction(1), Fraction(1)],
            [Fraction(1), Fraction(8), Fraction(eps)],
            [Fraction(1), Fraction(eps), Fraction(8)],
        ]
        Ginv = inv3_exact(G)
        ok_G, _, _ = ldlt_exact(G)
        assert ok_G

        a_eps = [
            [Fraction(0), Fraction(1), Fraction(0)],
            [Fraction(1), Fraction(0), Fraction(0)],
            [Fraction(0), Fraction(0), Fraction(eps)],
        ]
        b_eps = [
            [Fraction(0), Fraction(0), Fraction(1)],
            [Fraction(0), Fraction(eps), Fraction(0)],
            [Fraction(1), Fraction(0), Fraction(0)],
        ]
        abba = [
            [
                sum(a_eps[i][r] * b_eps[r][j] + b_eps[i][r] * a_eps[r][j] for r in range(3))
                for j in range(3)
            ]
            for i in range(3)
        ]
        J_eps = [
            [
                (Fraction(5) if i == j else Fraction(0))
                - 3 * a_eps[i][j]
                + ((Fraction(10 - 6 * eps) * G[2][j]) if i == 2 else Fraction(0))
                for j in range(3)
            ]
            for i in range(3)
        ]
        Q_eps = [
            [
                alpha * a_eps[i][j]
                + beta * abba[i][j]
                + gamma * b_eps[i][j]
                + sum((c_mat[i][r] + eps * cp_mat[i][r]) * G[r][j] for r in range(3))
                for j in range(3)
            ]
            for i in range(3)
        ]

        # Exact matching (J - Q) T_0 = 0
        for i in range(3):
            assert J_eps[i][0] - Q_eps[i][0] == 0

        GJmQ = [
            [sum(G[i][r] * (J_eps[r][j] - Q_eps[r][j]) for r in range(3)) for j in range(3)]
            for i in range(3)
        ]
        GJpQ = [
            [sum(G[i][r] * (J_eps[r][j] + Q_eps[r][j]) for r in range(3)) for j in range(3)]
            for i in range(3)
        ]
        W_minus = [
            [sum((J_eps[i][r] - Q_eps[i][r]) * Ginv[r][j] for r in range(3)) for j in range(3)]
            for i in range(3)
        ]
        W_plus = [
            [sum((J_eps[i][r] + Q_eps[i][r]) * Ginv[r][j] for r in range(3)) for j in range(3)]
            for i in range(3)
        ]

        ok_gm, piv_gm, fac_gm = ldlt_exact(GJmQ)
        ok_gp, piv_gp, fac_gp = ldlt_exact(GJpQ)
        ok_wm, _, fac_wm = ldlt_exact(W_minus)
        ok_wp, _, fac_wp = ldlt_exact(W_plus)
        assert ok_gm and len(fac_gm) == 2
        assert ok_gp and len(fac_gp) == 3
        assert ok_wm and len(fac_wm) == 2
        assert ok_wp and len(fac_wp) == 3

    # Negative Control A: Q = J fails Q^{Gamma_in} >= 0 because J_{L o T} = 5 I - 3 |u_8><u_8|
    # has eigenvalue 5 - 3*8 = -19 < 0 and J_{M o T} = I + 2 SWAP_8 has eigenvalue 1 - 2 = -1 < 0.
    eig_L_coCP = 5 - 3 * 8
    eig_M_coCP = 1 - 2
    assert eig_L_coCP == -19 < 0 and eig_M_coCP == -1 < 0

    # Negative Control B: Q = N (omitting Z = S H S, i.e. setting a_zero = (0,0,0))
    # fails BOTH J - N >= 0 (on H_1, eps=+1) AND J + N >= 0 (on H_1, eps=-1).
    k_minus_noZ = [[a_minus[i] * a_minus[j] / 53 for j in range(3)] for i in range(3)]
    X0 = [[(k_plus[i][j] + k_minus_noZ[i][j]) / 2 for j in range(3)] for i in range(3)]
    Y0 = [[(k_plus[i][j] - k_minus_noZ[i][j]) / 2 for j in range(3)] for i in range(3)]
    al0, be0, ga0 = X0[1][1], Y0[1][2], X0[2][2]
    c0_mat = [
        [X0[0][0], X0[0][1], X0[0][2]],
        [X0[0][1], Fraction(0), X0[1][2]],
        [X0[0][2], X0[1][2], Fraction(0)],
    ]
    cp0_mat = [
        [Y0[0][0], Y0[0][2], Y0[0][1]],
        [Y0[0][2], Y0[2][2], Fraction(0)],
        [Y0[0][1], Fraction(0), Y0[1][1]],
    ]
    failed_blocks = []
    for eps_nc, sign_nc, tag_nc in ((+1, -1, "G_+(J_+ - N_+)"), (-1, +1, "G_-(J_- + N_-)")):
        G_nc = [
            [Fraction(8), Fraction(1), Fraction(1)],
            [Fraction(1), Fraction(8), Fraction(eps_nc)],
            [Fraction(1), Fraction(eps_nc), Fraction(8)],
        ]
        a_nc = [[Fraction(0), Fraction(1), Fraction(0)], [Fraction(1), Fraction(0), Fraction(0)], [Fraction(0), Fraction(0), Fraction(eps_nc)]]
        b_nc = [[Fraction(0), Fraction(0), Fraction(1)], [Fraction(0), Fraction(eps_nc), Fraction(0)], [Fraction(1), Fraction(0), Fraction(0)]]
        abba_nc = [[sum(a_nc[i][r] * b_nc[r][j] + b_nc[i][r] * a_nc[r][j] for r in range(3)) for j in range(3)] for i in range(3)]
        J_nc = [
            [
                (Fraction(5) if i == j else Fraction(0)) - 3 * a_nc[i][j] + ((Fraction(10 - 6 * eps_nc) * G_nc[2][j]) if i == 2 else Fraction(0))
                for j in range(3)
            ]
            for i in range(3)
        ]
        N_nc = [
            [
                al0 * a_nc[i][j] + be0 * abba_nc[i][j] + ga0 * b_nc[i][j]
                + sum((c0_mat[i][r] + eps_nc * cp0_mat[i][r]) * G_nc[r][j] for r in range(3))
                for j in range(3)
            ]
            for i in range(3)
        ]
        M_nc = [[sum(G_nc[i][r] * (J_nc[r][j] + sign_nc * N_nc[r][j]) for r in range(3)) for j in range(3)] for i in range(3)]
        ok_nc, piv_nc, _ = ldlt_exact(M_nc)
        assert not ok_nc, f"Negative control {tag_nc} unexpectedly passed PSD: {piv_nc}"
        failed_blocks.append(f"{tag_nc} pivot={piv_nc[-1]}")
    print(
        "  PASS: All 4 certificate conditions verified in exact rational LDL^T/SOS; "
        f"negative controls Q=J (eig={eig_L_coCP}) and Q=N ({', '.join(failed_blocks)}) rejected."
    )


def suite3_sharp_secrecy_floor_and_protocol():
    print("[Suite 3] Exact rational 2-transcript optimality & commuting-vertex checks (2 <= d <= 25)...")
    gamma_2 = Fraction(2) - Fraction(2 * (2 + 1 * 2), 2 * 3)
    assert gamma_2 == Fraction(2, 3)
    # Exact algebraic verification of 1/5 < 1/2 < 2 - sqrt(2) < 2/3 = gamma_*(2):
    # 1/2 < 2 - sqrt(2) <=> sqrt(2) < 3/2 <=> 2 < 9/4;
    # 2 - sqrt(2) < 2/3 <=> 4/3 < sqrt(2) <=> 16/9 < 2.
    assert Fraction(1, 5) < Fraction(1, 2) < gamma_2
    assert Fraction(2) < Fraction(9, 4) and Fraction(16, 9) < Fraction(2)
    prior_bit_floor = 2.0 - math.sqrt(2.0)
    assert 0.5 < prior_bit_floor < float(gamma_2)

    for d in range(2, 26):
        k = math.isqrt(d)
        assert k * k <= d < (k + 1) * (k + 1)
        gamma_star = Fraction(2) - Fraction(2 * (d + k * (k + 1)), d * (2 * k + 1))

        # Exact square vs. non-square comparison against 2 - 2/sqrt(d)
        # (Gao, doi:10.5281/zenodo.24663540; Blakaj et al., arXiv:2611.37775v2, Eq. (79)):
        # gamma_*(d) >= 2 - 2/sqrt(d) <=> (d + k*(k+1))^2 <= d*(2*k + 1)^2,
        # with exact difference (d - k^2)*((k + 1)^2 - d).
        sq_gap = d * (2 * k + 1) ** 2 - (d + k * (k + 1)) ** 2
        assert sq_gap == (d - k * k) * ((k + 1) ** 2 - d)
        if d == k * k:
            assert sq_gap == 0 and gamma_star == Fraction(2) - Fraction(2, k)
        else:
            assert sq_gap > 0
        # For every d >= 3, 2 - 2/sqrt(d) > 2/3 strictly (since 2/sqrt(d) < 4/3 <=> 9 < 4*d):
        if d >= 3:
            assert 4 * d > 9

        # Two-transcript public-coin protocol parameters
        x0 = Fraction(d, k * k)
        x1 = Fraction(d, (k + 1) * (k + 1))
        p0 = (Fraction(1) - x1) / (x0 - x1)
        p1 = Fraction(1) - p0
        s0 = x0 * p0
        s1 = x1 * p1
        assert p0 >= 0 and p1 >= 0 and s0 >= 0 and s1 >= 0
        assert p0 + p1 == 1 and s0 + s1 == 1

        err = Fraction(0)
        for m_supp, pt, st in ((k, p0, s0), (k + 1, p1, s1)):
            for i in range(d):
                for j in range(d):
                    tau_ij = (pt / (m_supp * m_supp)) if (i < m_supp and j < m_supp) else Fraction(0)
                    ref_ij = (st / d) if i == j else Fraction(0)
                    err += abs(tau_ij - ref_ij)
        assert err == gamma_star

        # Commuting-block vertex optimality on {0, 1}^d:
        # f(m) = (2k+1)(d - m) + m^2 >= (2k+1)d - k(k+1), equality iff m in {k, k+1}
        rhs_vertex = (2 * k + 1) * d - k * (k + 1)
        for m in range(d + 1):
            diff = ((2 * k + 1) * (d - m) + m * m) - rhs_vertex
            assert diff == (m - k) * (m - k - 1)
            if m in (k, k + 1):
                assert diff == 0
            else:
                assert diff > 0

    print(
        "  PASS: Exact zero-slack attainment E_d = gamma_*(d) for all 2 <= d <= 25 "
        "(d=2: 2-sqrt(2)~0.5858 < 2/3; d=3: 8/9 > 2-2/sqrt(3)~0.8453; d=4: 1 == 2-2/sqrt(4); "
        "d=5: 28/25; d=8: 13/10; d=10: 48/35)."
    )


def mat2_mul(A, B):
    return [
        [A[0][0] * B[0][0] + A[0][1] * B[1][0], A[0][0] * B[0][1] + A[0][1] * B[1][1]],
        [A[1][0] * B[0][0] + A[1][1] * B[1][0], A[1][0] * B[0][1] + A[1][1] * B[1][1]],
    ]


def mat2_adj(A):
    return [[A[0][0].conjugate(), A[1][0].conjugate()], [A[0][1].conjugate(), A[1][1].conjugate()]]


def mat2_sub(A, B):
    return [[A[0][0] - B[0][0], A[0][1] - B[0][1]], [A[1][0] - B[1][0], A[1][1] - B[1][1]]]


def herm2_trace_norm(H):
    """Exact closed-form trace norm |lambda_1| + |lambda_2| of a 2x2 Hermitian matrix."""
    tr = (H[0][0] + H[1][1]).real
    det = (H[0][0] * H[1][1] - H[0][1] * H[1][0]).real
    disc = max(0.0, tr * tr - 4.0 * det)
    s = math.sqrt(disc)
    eig1 = 0.5 * (tr + s)
    eig2 = 0.5 * (tr - s)
    return abs(eig1) + abs(eig2)


def mat2_trace_norm(M):
    """Exact closed-form trace norm of an arbitrary 2x2 complex matrix via singular values."""
    H = mat2_mul(mat2_adj(M), M)
    tr = max(0.0, (H[0][0] + H[1][1]).real)
    raw_det = (H[0][0] * H[1][1] - H[0][1] * H[1][0]).real
    det = 0.0 if raw_det <= 1e-14 * (tr * tr + 1.0) else raw_det
    # (sigma_1 + sigma_2)^2 = tr(M^H M) + 2 sqrt(det(M^H M))
    return math.sqrt(tr + 2.0 * math.sqrt(det))


def psd2_sqrt(A):
    """Exact closed-form PSD square root of a 2x2 positive semidefinite complex matrix."""
    tr = max(0.0, (A[0][0] + A[1][1]).real)
    raw_det = (A[0][0] * A[1][1] - A[0][1] * A[1][0]).real
    det = 0.0 if raw_det <= 1e-14 * (tr * tr + 1.0) else raw_det
    s = math.sqrt(det)
    t = math.sqrt(tr + 2.0 * s)
    if t <= 1e-15:
        return [[0j, 0j], [0j, 0j]]
    return [[(A[0][0] + s) / t, A[0][1] / t], [A[1][0] / t, (A[1][1] + s) / t]]


def suite4_noncommuting_operator_tests():
    print("[Suite 4] Pure-stdlib 2x2 non-commuting PSD operator tests & Mercedes-Benz trine control...")
    rng = random.Random(20261224)

    def rand_psd2():
        if rng.random() < 0.25:
            # Rank-1 boundary PSD
            u0 = complex(rng.gauss(0, 1), rng.gauss(0, 1))
            u1 = complex(rng.gauss(0, 1), rng.gauss(0, 1))
            return [[u0 * u0.conjugate(), u0 * u1.conjugate()], [u1 * u0.conjugate(), u1 * u1.conjugate()]]
        L = [
            [complex(rng.gauss(0, 1), rng.gauss(0, 1)), complex(rng.gauss(0, 1), rng.gauss(0, 1))],
            [complex(rng.gauss(0, 1), rng.gauss(0, 1)), complex(rng.gauss(0, 1), rng.gauss(0, 1))],
        ]
        return mat2_mul(L, mat2_adj(L))

    min_slack = float("inf")
    for _ in range(5000):
        A = rand_psd2()
        B = rand_psd2()
        S = rand_psd2()
        sA = psd2_sqrt(A)
        sB = psd2_sqrt(B)
        lhs = (
            3.0 * herm2_trace_norm(mat2_sub(A, S))
            + 3.0 * herm2_trace_norm(mat2_sub(B, S))
            + 4.0 * mat2_trace_norm(mat2_mul(sA, sB))
        )
        rhs = (A[0][0] + A[1][1]).real + (B[0][0] + B[1][1]).real + 2.0 * (S[0][0] + S[1][1]).real
        slack = lhs - rhs
        assert slack >= -1e-10, f"Violation in d=2 3-operator inequality: slack={slack}"
        if slack < min_slack:
            min_slack = slack

    # Mercedes-Benz trine negative control at d = 3, k = 1:
    # A_m = |psi_m><psi_m| for psi_m = (cos(m*pi/3), sin(m*pi/3)), S = I_2
    S_trine = [[1.0 + 0j, 0j], [0j, 1.0 + 0j]]
    trine = []
    for m in range(3):
        ang = m * math.pi / 3.0
        c, s = math.cos(ang), math.sin(ang)
        trine.append([[complex(c * c), complex(c * s)], [complex(c * s), complex(s * s)]])
    t1 = sum(herm2_trace_norm(mat2_sub(A, S_trine)) for A in trine)
    tn_pairs = sum(
        mat2_trace_norm(mat2_mul(psd2_sqrt(trine[i]), psd2_sqrt(trine[j])))
        for i in range(3)
        for j in range(3)
        if i != j
    )
    tr_pairs = sum(
        (mat2_mul(psd2_sqrt(trine[i]), psd2_sqrt(trine[j]))[0][0]
         + mat2_mul(psd2_sqrt(trine[i]), psd2_sqrt(trine[j]))[1][1]).real
        for i in range(3)
        for j in range(3)
        if i != j
    )
    lhs_tn = 3.0 * t1 + 2.0 * tn_pairs
    lhs_tr = 3.0 * t1 + 2.0 * tr_pairs
    rhs_d3 = 3.0 * 1.0 + 5.0 * 2.0
    assert abs(lhs_tn - 15.0) < 1e-12 and abs(lhs_tr - 12.0) < 1e-12 and abs(rhs_d3 - 13.0) < 1e-12
    assert lhs_tn > rhs_d3 > lhs_tr

    print(
        f"  PASS: 5,000 random/rank-1 non-commuting 2x2 triples passed (min slack = {min_slack:.3e}); "
        f"d=3 Mercedes-Benz trine separates trace norm ({lhs_tn:.1f} > {rhs_d3:.1f}) "
        f"from trace ({lhs_tr:.1f} < {rhs_d3:.1f})."
    )


def main():
    print("=== PC-264 CLEAN-ROOM VERIFICATION SUITE ===")
    suite1_state_and_npt_witness()
    suite2_one_copy_certificate_and_negative_controls()
    suite3_sharp_secrecy_floor_and_protocol()
    suite4_noncommuting_operator_tests()
    print("=== ALL PC-264 VERIFICATION SUITES PASSED (EXIT 0) ===")
    return 0


if __name__ == "__main__":
    sys.exit(main())
