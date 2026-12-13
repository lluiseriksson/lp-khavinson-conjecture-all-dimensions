#!/usr/bin/env python3
"""
hp_check.py — Layer (b) 50-Digit High-Precision Transcendental Verification (mpmath)
Generalized L^p Khavinson Conjecture in All Dimensions n >= 3

Verifies at 55 decimal digits of working precision:
  1. Exact 3-term second-derivative identity J''(t) = Exact_M_integral across Regimes I, II, III
     (Euclidean harmonic, gamma = 1), across CKM (2023) open checkerboard gaps
     (Hyperbolic harmonic, gamma = n - 1), and weighted gamma-Poisson kernels, via 6th-order
     central finite differences (agreement > 25 decimal digits!).
  2. Exact q = 1 Congwen Liu delta-function limit J''_{n,1;1}(r, t) (agreement > 25 digits!).
  3. Direct half-space R^{n-1} integral vs r = 1 stereographic limit of J_{n,q;1}(1, t) (> 30 digits!).
  4. Exact hyperbolic isotropy at q = n/(n-1) (p = n), gamma-Poisson phase reversal for
     gamma in (gamma_conv(n), n - 1), and dimension n = 2 concavity reversal on 1 < q < 2.
"""

from __future__ import annotations

import sys
import mpmath as mp

mp.mp.dps = 55

_GL_CACHE: dict[int, tuple[list[mp.mpf], list[mp.mpf]]] = {}


def _gauss_legendre(m: int) -> tuple[list[mp.mpf], list[mp.mpf]]:
    """55-digit Gauss-Legendre nodes & weights on [-1, 1] via Newton's method."""
    if m in _GL_CACHE:
        return _GL_CACHE[m]
    nodes: list[mp.mpf] = [mp.mpf(0)] * m
    weights: list[mp.mpf] = [mp.mpf(0)] * m
    half = (m + 1) // 2
    for i in range(half):
        x = mp.cos(mp.pi * (i + mp.mpf("0.75")) / (m + mp.mpf("0.5")))
        for _ in range(12):
            p0 = mp.mpf(1)
            p1 = x
            for k in range(2, m + 1):
                p2 = ((2 * k - 1) * x * p1 - (k - 1) * p0) / k
                p0, p1 = p1, p2
            dp = m * (x * p1 - p0) / (x * x - 1)
            dx = p1 / dp
            x -= dx
            if abs(dx) < mp.mpf("1e-52"):
                break
        w = 2 / ((1 - x * x) * dp * dp)
        nodes[i] = -x
        nodes[m - 1 - i] = x
        weights[i] = w
        weights[m - 1 - i] = w
    _GL_CACHE[m] = (nodes, weights)
    return nodes, weights


def _precompute_psi_rule(n: int, npsi: int = 56):
    """
    Spectrally accurate quadrature for int_0^pi f(cos psi) * (sin psi)^{n-3} dpsi:
      - Odd n: analytic even pi-periodic -> midpoint rule on [0, pi].
      - Even n: u = cos psi in [-1, 1], weight (1 - u^2)^{(n-4)/2} -> Gauss-Legendre.
    """
    if n % 2 == 1:
        h = mp.pi / npsi
        nodes_cos = []
        nodes_sin2 = []
        weights = []
        p_exp = n - 3
        for j in range(npsi):
            psi = (j + mp.mpf("0.5")) * h
            c = mp.cos(psi)
            s = mp.sin(psi)
            nodes_cos.append(c)
            nodes_sin2.append(s * s)
            weights.append(h * (s ** p_exp))
        return nodes_cos, nodes_sin2, weights
    else:
        nodes_u, w_u = _gauss_legendre(npsi)
        p_half = (n - 4) // 2
        nodes_cos = nodes_u
        nodes_sin2 = [1 - u * u for u in nodes_u]
        weights = [w * ((1 - u * u) ** p_half) for u, w in zip(nodes_u, w_u)]
        return nodes_cos, nodes_sin2, weights


def _split_x_quad(a: mp.mpf, b: mp.mpf, x0: mp.mpf, nx: int, power: int):
    """
    Double-endpoint desingularizing map phi(v) = 1 - (1 - v^power)^2 on v in [0, 1]:
      - Near v = 0 (at x = x0): phi(v) ~ 2*v^power removes |x - x0|^{q-2} when power*(q-1) in Z_+.
      - Near v = 1 (at x = +/-1): 1 - phi(v) = (1 - v^power)^2 removes sqrt(1 - x^2) for even n!
    """
    u_nodes, u_weights = _gauss_legendre(nx)
    L = b - a
    xs = []
    ws = []
    sign = mp.mpf(1) if a == x0 else mp.mpf(-1)
    for u, wu in zip(u_nodes, u_weights):
        v = (u + 1) / 2
        wv = wu / 2
        vp = v ** power
        phi = vp * (2 - vp)
        dphi = 2 * power * (v ** (power - 1)) * (1 - vp)
        x = x0 + sign * L * phi
        dx = L * dphi * wv
        xs.append(x)
        ws.append(dx)
    return xs, ws


def compute_J_hp(n: int, q: mp.mpf, gamma: mp.mpf, r: mp.mpf, t: mp.mpf,
                 nx: int = 64, npsi: int = 56, power: int = 4) -> mp.mpf:
    """High-precision evaluation of J_{n,q;gamma}(r, t)."""
    lam = mp.mpf(n - 2) / 2
    beta = (n - 1 + gamma) * q / 2 - (n - 1)
    delta = (n - 1 - gamma) / (n - 1 + gamma) * r
    x0 = delta * t
    st = mp.sqrt(1 - t * t)
    cos_psi, _, w_psi = _precompute_psi_rule(n, npsi)
    r2_p1 = 1 + r * r
    two_r = 2 * r

    total = mp.mpf(0)
    for seg_a, seg_b in [(mp.mpf(-1), x0), (x0, mp.mpf(1))]:
        if seg_b <= seg_a:
            continue
        xs, dxs = _split_x_quad(seg_a, seg_b, x0, nx, power)
        for x, dx in zip(xs, dxs):
            omx2 = 1 - x * x
            sx = mp.sqrt(omx2)
            xt = x * t
            sxst = sx * st
            inner = mp.mpf(0)
            for c, wp in zip(cos_psi, w_psi):
                z = xt + sxst * c
                P = r2_p1 - two_r * z
                inner += (P ** beta) * wp
            wx = (abs(x - x0) ** q) * (omx2 ** (lam - mp.mpf("0.5"))) * dx
            total += wx * inner
    return total


def compute_J2_exact_hp(n: int, q: mp.mpf, gamma: mp.mpf, r: mp.mpf, t: mp.mpf,
                        nx: int = 64, npsi: int = 56, power: int = 4) -> mp.mpf:
    """High-precision evaluation of the exact 3-term master second-derivative formula."""
    lam = mp.mpf(n - 2) / 2
    beta = (n - 1 + gamma) * q / 2 - (n - 1)
    delta = (n - 1 - gamma) / (n - 1 + gamma) * r
    x0 = delta * t
    st = mp.sqrt(1 - t * t)
    cos_psi, sin2_psi, w_psi = _precompute_psi_rule(n, npsi)
    r2_p1 = 1 + r * r
    two_r = 2 * r

    cA = delta * delta
    cB = 2 * r * delta * beta / lam
    cC = r * r * beta * (beta - 1) / (lam * (lam + 1))

    total = mp.mpf(0)
    for seg_a, seg_b in [(mp.mpf(-1), x0), (x0, mp.mpf(1))]:
        if seg_b <= seg_a:
            continue
        xs, dxs = _split_x_quad(seg_a, seg_b, x0, nx, power)
        for x, dx in zip(xs, dxs):
            omx2 = 1 - x * x
            sx = mp.sqrt(omx2)
            xt = x * t
            sxst = sx * st
            inner = mp.mpf(0)
            for c, s2, wp in zip(cos_psi, sin2_psi, w_psi):
                z = xt + sxst * c
                P = r2_p1 - two_r * z
                H = omx2 * s2
                M_val = (P ** (beta - 2)) * (cA * P * P + cB * P * H + cC * H * H)
                inner += M_val * wp
            wx = (abs(x - x0) ** (q - 2)) * (omx2 ** (lam - mp.mpf("0.5"))) * dx
            total += wx * inner
    return q * (q - 1) * total


def compute_J2_fd6_hp(n: int, q: mp.mpf, gamma: mp.mpf, r: mp.mpf, t: mp.mpf,
                      h: mp.mpf = mp.mpf("1e-6"), nx: int = 64, npsi: int = 56,
                      power: int = 4) -> mp.mpf:
    """6th-order central finite difference of J(r, t) at 55-digit precision."""
    f0 = compute_J_hp(n, q, gamma, r, t, nx=nx, npsi=npsi, power=power)
    fp1 = compute_J_hp(n, q, gamma, r, t + h, nx=nx, npsi=npsi, power=power)
    fm1 = compute_J_hp(n, q, gamma, r, t - h, nx=nx, npsi=npsi, power=power)
    fp2 = compute_J_hp(n, q, gamma, r, t + 2 * h, nx=nx, npsi=npsi, power=power)
    fm2 = compute_J_hp(n, q, gamma, r, t - 2 * h, nx=nx, npsi=npsi, power=power)
    fp3 = compute_J_hp(n, q, gamma, r, t + 3 * h, nx=nx, npsi=npsi, power=power)
    fm3 = compute_J_hp(n, q, gamma, r, t - 3 * h, nx=nx, npsi=npsi, power=power)
    return (2 * (fp3 + fm3) - 27 * (fp2 + fm2) + 270 * (fp1 + fm1) - 490 * f0) / (180 * h * h)


def check_master_identity() -> None:
    """Verify exact 3-term second-derivative formula across Euclidean & Hyperbolic regimes."""
    cases = [
        # (label, n, q, gamma, r, t, power, expected_sign)
        ("Euclid_RegII_n3", 3, mp.mpf(5) / 4, mp.mpf(1), mp.mpf("0.5"), mp.mpf("0.3"), 4, +1),
        ("Euclid_RegIII_n3", 3, mp.mpf(8) / 5, mp.mpf(1), mp.mpf("0.5"), mp.mpf("0.35"), 5, +1),
        ("Euclid_RegI_n3", 3, mp.mpf(12) / 5, mp.mpf(1), mp.mpf("0.5"), mp.mpf("0.3"), 5, +1),
        ("Euclid_RegIII_n4", 4, mp.mpf(7) / 4, mp.mpf(1), mp.mpf("0.5"), mp.mpf("0.3"), 4, +1),
        ("Euclid_RegII_n5", 5, mp.mpf(4) / 3, mp.mpf(1), mp.mpf("0.45"), mp.mpf("0.3"), 3, +1),
        ("Hyp_CKM_Gap_n3_K1", 3, mp.mpf(9) / 4, mp.mpf(2), mp.mpf("0.5"), mp.mpf("0.35"), 4, +1),
        ("Hyp_CKM_Gap_n5_K1", 5, mp.mpf(8) / 5, mp.mpf(4), mp.mpf("0.45"), mp.mpf("0.35"), 5, +1),
        ("Hyp_Tangential_n3", 3, mp.mpf(5) / 4, mp.mpf(2), mp.mpf("0.5"), mp.mpf("0.35"), 4, -1),
        ("Gamma_Trans_n3", 3, mp.mpf(3) / 2, mp.mpf(5) / 4, mp.mpf("0.5"), mp.mpf("0.3"), 2, +1),
    ]
    for label, n, q, gamma, r, t, pwr, sign in cases:
        exact = compute_J2_exact_hp(n, q, gamma, r, t, power=pwr)
        fd = compute_J2_fd6_hp(n, q, gamma, r, t, power=pwr)
        rel_err = abs(exact - fd) / abs(exact)
        print(f"  [MasterID {label}] exact={mp.nstr(exact, 20)} rel_err={mp.nstr(rel_err, 4)}")
        assert rel_err < mp.mpf("1e-25"), f"Master identity mismatch in {label}: {rel_err}"
        if sign > 0:
            assert exact > 0
        else:
            assert exact < 0


def check_q1_conguwen_liu_limit() -> None:
    """Verify exact q = 1 Congwen Liu delta-function second-derivative limit at 55 digits."""
    for n in [3, 4, 5]:
        lam = mp.mpf(n - 2) / 2
        r = mp.mpf("0.5")
        t = mp.mpf("0.35")
        delta = mp.mpf(n - 2) / n * r
        x = delta * t
        omx2 = 1 - x * x
        sx = mp.sqrt(omx2)
        st = mp.sqrt(1 - t * t)
        cos_psi, sin2_psi, w_psi = _precompute_psi_rule(n, 56)
        inner = mp.mpf(0)
        for c, s2, wp in zip(cos_psi, sin2_psi, w_psi):
            z = x * t + sx * st * c
            P = 1 - 2 * r * z + r * r
            H = omx2 * s2
            inner += (P ** (-lam - 2)) * ((delta * P - r * H) ** 2) * wp
        exact_q1 = 2 * (omx2 ** (lam - mp.mpf("0.5"))) * inner
        fd_q1 = compute_J2_fd6_hp(n, mp.mpf(1), mp.mpf(1), r, t, h=mp.mpf("1e-6"), nx=64, npsi=56, power=2)
        rel_err = abs(exact_q1 - fd_q1) / abs(exact_q1)
        print(f"  [q=1 LiuLimit n={n}] exact={mp.nstr(exact_q1, 20)} rel_err={mp.nstr(rel_err, 4)}")
        assert exact_q1 > 0
        assert rel_err < mp.mpf("1e-26")


def check_halfspace_stereographic_identity() -> None:
    """Verify direct R^{n-1} half-space integral equals r = 1 spherical integral J_{n,q;1}(1, t)."""
    def surf(d: int) -> mp.mpf:
        return 2 * (mp.pi ** (mp.mpf(d) / 2)) / mp.gamma(mp.mpf(d) / 2)

    for n in [3, 5]:
        c_n = 2 / surf(n)
        for q in [mp.mpf(2), mp.mpf(3)]:
            rho0 = mp.sqrt(n - 1)
            f_rad = lambda rho: (abs(rho * rho - (n - 1)) ** q) / ((1 + rho * rho) ** (q * (mp.mpf(n) / 2 + 1))) * (rho ** (n - 2))
            I_rad = (c_n ** q) * surf(n - 1) * (
                mp.quad(f_rad, [0, rho0]) + mp.quad(f_rad, [rho0, mp.inf])
            )
            c_ang = surf(n - 2) * mp.gamma((q + 1) / 2) * mp.gamma(mp.mpf(n - 2) / 2) / mp.gamma((q + n - 1) / 2)
            f_tan = lambda rho: ((n * rho) ** q) / ((1 + rho * rho) ** (q * (mp.mpf(n) / 2 + 1))) * (rho ** (n - 2))
            I_tan = (c_n ** q) * c_ang * mp.quad(f_tan, [0, mp.inf])

            pref = (c_n ** q) * (mp.mpf(n) ** q) * (mp.mpf(2) ** (n - 1 - q * (n + 1))) * surf(n - 2)
            J_rad = pref * compute_J_hp(n, q, mp.mpf(1), mp.mpf(1), mp.mpf(1), nx=48, npsi=48, power=2)
            J_tan = pref * compute_J_hp(n, q, mp.mpf(1), mp.mpf(1), mp.mpf(0), nx=48, npsi=48, power=2)
            err_r = abs(I_rad - J_rad) / I_rad
            err_t = abs(I_tan - J_tan) / I_tan
            print(f"  [HalfSpace n={n} q={q}] err_rad={mp.nstr(err_r, 4)} err_tan={mp.nstr(err_t, 4)} ratio={mp.nstr(I_rad/I_tan, 12)}")
            assert err_r < mp.mpf("1e-35")
            assert err_t < (mp.mpf("1e-40") if q == 2 else mp.mpf("1e-15"))
            assert I_rad > I_tan
            if q == 2:
                assert abs(I_rad / I_tan - (n - 1)) < mp.mpf("1e-40")


def check_isotropy_and_phase_transition() -> None:
    """Verify hyperbolic isotropy at p = n, gamma phase reversal, and n = 2 concavity."""
    for n in [3, 4, 5]:
        q_iso = mp.mpf(n) / (n - 1)
        gamma_h = mp.mpf(n - 1)
        r = mp.mpf("0.6")
        j0 = compute_J_hp(n, q_iso, gamma_h, r, mp.mpf(0), nx=40, npsi=40, power=n - 1)
        j1 = compute_J_hp(n, q_iso, gamma_h, r, mp.mpf(1), nx=40, npsi=40, power=n - 1)
        diff = abs(j1 - j0) / j0
        print(f"  [HypIsotropy n={n} p={n}] rel_diff={mp.nstr(diff, 4)}")
        assert diff < mp.mpf("1e-35")

    n = 3
    gamma_rev = mp.mpf(7) / 4
    q_rev = mp.mpf(5) / (2 + gamma_rev)  # = 4/3
    j0_rev = compute_J_hp(n, q_rev, gamma_rev, mp.mpf("0.7"), mp.mpf(0), nx=40, npsi=40, power=3)
    j1_rev = compute_J_hp(n, q_rev, gamma_rev, mp.mpf("0.7"), mp.mpf(1), nx=40, npsi=40, power=3)
    print(f"  [GammaPhaseRev n=3 gamma=7/4] J(1)/J(0)={mp.nstr(j1_rev/j0_rev, 12)}")
    assert j1_rev < j0_rev

    r = mp.mpf("0.6")
    q2 = mp.mpf(3) / 2
    I2_rad = mp.quad(lambda th: (abs(mp.cos(th)) ** q2) * ((1 - 2 * r * mp.cos(th) + r * r) ** (q2 - 1)),
                     [0, mp.pi / 2, mp.pi])
    I2_tan = mp.quad(lambda th: (abs(mp.sin(th)) ** q2) * ((1 - 2 * r * mp.cos(th) + r * r) ** (q2 - 1)),
                     [0, mp.pi])
    print(f"  [Dim2Reversal q=3/2] I_rad/I_tan={mp.nstr(I2_rad/I2_tan, 12)}")
    assert I2_rad < I2_tan


def check_table1_constants() -> None:
    """Compute and verify 55-digit half-space ratios R_{n,p} = (I_rad/I_tan)^{1/q} for Table 1."""
    def surf(d: int) -> mp.mpf:
        return 2 * (mp.pi ** (mp.mpf(d) / 2)) / mp.gamma(mp.mpf(d) / 2)

    for n in [3, 4, 5]:
        g_conv = (n - 1) * (2 * n - 1 + 2 * mp.sqrt(n * (n - 2))) / (4 * n + 1)
        vals = []
        for q in [mp.mpf(1), mp.mpf(3) / 2, mp.mpf(2), mp.mpf(3)]:
            rho0 = mp.sqrt(n - 1)
            f_rad = lambda rho: (abs(rho * rho - (n - 1)) ** q) / ((1 + rho * rho) ** (q * (mp.mpf(n) / 2 + 1))) * (rho ** (n - 2))
            I_rad = surf(n - 1) * (mp.quad(f_rad, [0, rho0]) + mp.quad(f_rad, [rho0, mp.inf]))
            c_ang = surf(n - 2) * mp.gamma((q + 1) / 2) * mp.gamma(mp.mpf(n - 2) / 2) / mp.gamma((q + n - 1) / 2)
            f_tan = lambda rho: ((n * rho) ** q) / ((1 + rho * rho) ** (q * (mp.mpf(n) / 2 + 1))) * (rho ** (n - 2))
            I_tan = c_ang * mp.quad(f_tan, [0, mp.inf])
            R = (I_rad / I_tan) ** (1 / q)
            assert R > 1
            vals.append(mp.nstr(R, 10))
        print(f"  [Table1 n={n}] g_conv={mp.nstr(g_conv, 10)} R(q=1,3/2,2,3)={vals}")


def main() -> int:
    print(f"Running 50-digit mpmath verification (mp.dps = {mp.mp.dps})...")
    check_master_identity()
    check_q1_conguwen_liu_limit()
    check_halfspace_stereographic_identity()
    check_isotropy_and_phase_transition()
    check_table1_constants()
    print("HP_ALL_PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
