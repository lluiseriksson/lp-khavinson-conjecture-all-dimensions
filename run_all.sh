#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$ROOT_DIR"

PYTHON_BIN="${PYTHON_BIN:-python3}"
LEAN_BIN="${LEAN_BIN:-lean}"

echo "=== Layer (a): Zero-Float Exact Rational Verification ==="
"$PYTHON_BIN" verify/verify_zero_float.py

echo "=== Layer (b): 55-Digit Transcendental Verification (mpmath) ==="
"$PYTHON_BIN" verify/hp_check.py

echo "=== Layer (c): Unit Tests & Adversarial Negative Controls (pytest -W error) ==="
PYTHONPATH=. "$PYTHON_BIN" -m pytest -W error -v tests/test_verify.py

echo "=== Layer (d): Lean 4.36.0 Init-Only Formalization & Axiom Audit ==="
if grep -qE '\bsorry\b|\badmit\b|\bnative_decide\b' lean/KhavinsonLp.lean; then
  echo "ERROR: Forbidden proof token found in lean/KhavinsonLp.lean"
  exit 1
fi
(
  cd lean
  "$LEAN_BIN" -DwarningAsError=true -o KhavinsonLp.olean KhavinsonLp.lean
  AXIOM_OUT="$(LEAN_PATH=. "$LEAN_BIN" -DwarningAsError=true AuditAxioms.lean)"
  echo "$AXIOM_OUT"
  if echo "$AXIOM_OUT" | grep -qE 'Classical\.choice|sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler'; then
    echo "ERROR: Forbidden axiom detected in Lean audit"
    exit 1
  fi
  COUNT="$(echo "$AXIOM_OUT" | grep -c 'depends on axioms:')"
  if [ "$COUNT" -lt 20 ]; then
    echo "ERROR: Expected 20 audited theorems, found $COUNT"
    exit 1
  fi
)

echo "=== Layer (e): LaTeX Compilation & Quality Gates ==="
if grep -qE -- '--|—|–' paper/main.tex; then
  echo "ERROR: Forbidden dash (--, —, or –) found in paper/main.tex"
  exit 1
fi
(
  cd paper
  pdflatex -interaction=nonstopmode -halt-on-error main.tex >/dev/null
  pdflatex -interaction=nonstopmode -halt-on-error main.tex > pdflatex.log
  if grep -qE 'LaTeX Warning|Overfull \\hbox|Underfull \\hbox|Overfull \\vbox|Underfull \\vbox' main.log; then
    echo "ERROR: LaTeX warning or overfull/underfull box detected:"
    grep -nE 'LaTeX Warning|Overfull \\hbox|Underfull \\hbox|Overfull \\vbox|Underfull \\vbox' main.log
    exit 1
  fi
  rm -f pdflatex.log main.aux main.log main.out
)

echo "ALL_FIVE_LAYERS_PASS"
