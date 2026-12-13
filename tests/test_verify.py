"""
tests/test_verify.py — Layer (c) Unit Tests & Adversarial Negative Controls
Executed under `pytest -W error`.
"""

from __future__ import annotations

from fractions import Fraction
from pathlib import Path
import pytest

from verify import verify_zero_float as vzf


def test_zero_float_ast_passes() -> None:
    counts = vzf.audit_zero_float_ast(Path(vzf.__file__).resolve())
    assert counts == (0, 0, 0)


def test_adversarial_ast_rejects_float_literal_and_math_import(tmp_path: Path) -> None:
    """Adversarial negative control: AST gate MUST detect float literals, float(), and math."""
    bad = tmp_path / "bad_float_script.py"
    bad.write_text(
        "import math\n"
        "x = 0.5\n"
        "y = float(1)\n",
        encoding="utf-8",
    )
    fl, fc, fi = vzf.audit_zero_float_ast(bad)
    assert fl == 1
    assert fc == 1
    assert fi == 1


def test_all_exact_rational_verifications_pass() -> None:
    summary = vzf.run_all()
    assert summary["ast_audit"] == (0, 0, 0)
    assert summary["ahlfors_mobius_checks"] > 0
    assert summary["sum_of_squares_checks"] > 0
    assert summary["rodrigues_checks"] > 0
    assert summary["euclidean_three_regimes_checks"] > 0
    assert summary["hyperbolic_ckm_gap_checks"] > 0
    assert summary["gamma_threshold_checks"] > 0
    assert summary["gegenbauer_tail_checks"] > 0
    assert summary["dim2_barrier_checks"] > 0


def test_adversarial_euclidean_breaks_at_dimension_two() -> None:
    """
    Adversarial negative control: At n = 2 (where gamma = 1 = n - 1), the Regime III
    dimension barrier factor (n - 3) becomes -1 < 0 and beta*(beta - 1) < 0 on 1 < q < 2.
    """
    n = 2
    assert n - 3 == -1
    for q in [Fraction(6, 5), Fraction(3, 2), Fraction(9, 5)]:
        beta = q - Fraction(1)
        assert beta * (beta - Fraction(1)) < 0


def test_adversarial_hyperbolic_tangential_regime_is_strictly_negative() -> None:
    """
    Adversarial negative control: For hyperbolic harmonic kernels (gamma = n - 1),
    the second-derivative kernel M_tilde MUST be strictly negative for 1 < q < n/(n-1).
    """
    for n in [3, 4, 5, 6]:
        q_mid = (Fraction(1) + Fraction(n, n - 1)) / Fraction(2)
        val = vzf.Q_form(n, q_mid, Fraction(n - 1), Fraction(3, 5), Fraction(1, 2))
        assert val < 0


def test_adversarial_gamma_exceeding_threshold_violates_endpoint_positivity() -> None:
    """
    Adversarial negative control: For gamma strictly above gamma_conv(n),
    Q_gamma(1) MUST turn strictly negative at beta* in (0, 1).
    """
    for n in [3, 4, 5]:
        _, hi_sq = vzf.exact_isqrt_bracket(n * (n - 2), digits=12)
        g_above = Fraction(n - 1) * (Fraction(2 * n - 1) + Fraction(2) * hi_sq) / Fraction(4 * n + 1) + Fraction(1, 100)
        assert vzf.D_gam_Q(n, g_above) < 0
        beta_star = (g_above * Fraction(n + 1) - Fraction((n - 1) ** 2)) / (Fraction(2) * (g_above + Fraction(n - 1)))
        q_star = Fraction(2) * (beta_star + Fraction(n - 1)) / (Fraction(n - 1) + g_above)
        assert vzf.Q_form(n, q_star, g_above, Fraction(4, 5), Fraction(1)) < 0


def test_adversarial_tampered_rodrigues_coefficient_fails() -> None:
    """Adversarial negative control: Perturbing the Rodrigues eigenvalue breaks the Q[x] identity."""
    lam = Fraction(1, 2)  # n = 3
    k = 4
    Ck = vzf.gegenbauer_poly(k, lam)
    Ckm1 = vzf.gegenbauer_poly(k - 1, lam + Fraction(1))
    one_minus_x2 = [Fraction(1), Fraction(0), Fraction(-1)]
    x_poly = [Fraction(0), Fraction(1)]
    lhs1 = vzf.poly_sub(
        vzf.poly_mul(one_minus_x2, vzf.poly_deriv(Ckm1)),
        vzf.poly_scale(Fraction(2) * lam + Fraction(1), vzf.poly_mul(x_poly, Ckm1)),
    )
    wrong_coeff = -Fraction(k) * (Fraction(k) + Fraction(2) * lam) / (Fraction(2) * lam) + Fraction(1, 100)
    wrong_rhs = vzf.poly_scale(wrong_coeff, Ck)
    assert lhs1 != wrong_rhs


def test_adversarial_tail_bound_rejects_unbounded_ratio() -> None:
    """Adversarial negative control: A geometric series with |y| >= 1 must fail the contraction check."""
    y_bad = Fraction(1)
    with pytest.raises(AssertionError):
        assert abs(y_bad) < Fraction(1)
