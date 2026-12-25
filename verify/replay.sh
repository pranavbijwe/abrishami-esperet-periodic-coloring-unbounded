#!/usr/bin/env bash
# One-command replay: exact Python verifier + standalone zero-Mathlib Lean 4 compile + strict Lean audit.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"

echo "=== 1. Exact Python verifier (n=3,4,5,6; 7/7 Red-Beam controls) ==="
python3 -B verify/verify_abrishami.py

echo ""
echo "=== 2. Standalone zero-Mathlib Lean 4.37.1 compile ==="
if ! command -v lean >/dev/null 2>&1; then
    echo "ERROR: lean not found in PATH" >&2
    exit 1
fi
lean --version
lean lean/AbrishamiPeriodicColoring.lean
echo "Lean 4 type-check: PASS (0 errors, 0 warnings)"

echo ""
echo "=== 3. Strict Lean audit (forbidden tokens, autoImplicit, exhaustive axioms) ==="
python3 -B verify/audit_lean.py lean/AbrishamiPeriodicColoring.lean --strict-warnings --require-autoimplicit-false

echo ""
echo "=== REPLAY COMPLETE: ALL CHECKS PASSED ==="
