# Resolution of the Generalized $L^p$ Khavinson Conjecture in All Dimensions and Weighted Poisson Extensions

[![CI](https://github.com/lluiseriksson/lp-khavinson-conjecture-all-dimensions/actions/workflows/ci.yml/badge.svg)](https://github.com/lluiseriksson/lp-khavinson-conjecture-all-dimensions/actions/workflows/ci.yml)
[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

Complete manuscript and 5-layer formal/computational verification suite resolving:

1. **The Generalized $L^p$ Khavinson Conjecture (Kresin and Maz'ya, 2010)** for Euclidean harmonic functions in the unit ball $\mathbb{B}^n$ and upper half-space $\mathbb{R}^n_+$ for **all dimensions $n \ge 3$** and **all exponents $p \in [1, \infty]$**, including strict convexity of $t = \cos\alpha \mapsto C_{\Omega,p}(x, l_\alpha)^q$, strict directional monotonicity, unique radial/normal maximization, uniqueness of extremal boundary data for $1 < p < \infty$, and recovery of Congwen Liu's $L^\infty$ theorem (*Math. Ann.* 2021) as the $q \to 1^+$ Dirac-delta limit.
2. **The Hyperbolic-Harmonic $L^p$ Khavinson Problem** in $\mathbb{B}^n$ and $\mathbb{H}^n$ ($n \ge 3$), closing 100% of the alternating checkerboard gaps $q \in (\frac{2K_0}{n-1}+1, \frac{2K_0+1}{n-1}+1)$ ($K_0 \in \mathbb{N}$) left open by Chen, Kalaj, and Melentijević (*Potential Anal.* 2023).
3. **Weighted $\gamma$-Poisson Phase Portrait**, establishing the exact convexity threshold $\gamma_{\mathrm{conv}}(n) = \frac{(n-1)(2n - 1 + 2\sqrt{n(n-2)})}{4n+1} \in (1, n-1)$ for universal radial dominance and explaining the classical dimension barrier between $n = 2$ and $n \ge 3$.

## Repository Structure

- `paper/main.tex`, `paper/main.pdf`: Complete self-contained manuscript.
- `lean/KhavinsonLp.lean`, `lean/AuditAxioms.lean`: **Init-only Lean 4.36.0** formalization of 20 universal algebraic theorems (zero Mathlib, zero `sorry`/`admit`/`native_decide`, axioms strictly within `{propext, Quot.sound}`).
- `verify/verify_zero_float.py`: **Zero-float exact $\mathbb{Q}$** verification suite (11,573 exact rational checks, strict AST audit `(0, 0, 0)`).
- `verify/hp_check.py`: **55-digit `mpmath`** transcendental verification of the master 3-term second-derivative identity, $q \to 1^+$ Dirac-delta limit, half-space stereographic reduction, hyperbolic isotropy, and $\gamma$-phase transition (`HP_ALL_PASS`).
- `tests/test_verify.py`: Unit tests and adversarial negative controls executed under `pytest -W error`.
- `run_all.sh`: Single-command reproduction of all verification layers.

## Quick Verification

```bash
bash run_all.sh
```
