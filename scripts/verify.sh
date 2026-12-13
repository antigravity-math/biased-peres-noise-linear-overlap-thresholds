#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
MODULES=("Standalone/BiasedPeresNoise.lean" "Standalone/WeightedBiasedPeres.lean" "Standalone/LinearOverlapOR.lean")

echo "==> Static audit (rejecting sorry, admit, native_decide, custom axiom)..."
for rel in "${MODULES[@]}"; do
  f="$ROOT/$rel"
  if [ ! -f "$f" ]; then
    echo "ERROR: Missing file: $f" >&2
    exit 1
  fi
  if grep -En '(^|[^A-Za-z0-9_])(sorry|admit|native_decide)([^A-Za-z0-9_]|$)' "$f" | grep -v '^[0-9]*:[[:space:]]*--'; then
    echo "ERROR: Forbidden token detected in $rel" >&2
    exit 1
  fi
  if grep -En '^[[:space:]]*axiom[[:space:]]' "$f"; then
    echo "ERROR: Custom axiom declaration detected in $rel" >&2
    exit 1
  fi
done
echo "Static audit passed."

if [ -n "${LEAN_MATHLIB_ROOT:-}" ]; then
  echo "==> Checking Lean modules against LEAN_MATHLIB_ROOT=$LEAN_MATHLIB_ROOT..."
  BASE_PATH="$(cd "$LEAN_MATHLIB_ROOT" && lake env sh -c 'printf "%s" "$LEAN_PATH"')"
  BUILD_DIR="$ROOT/build"
  mkdir -p "$BUILD_DIR"
  export LEAN_PATH="$BUILD_DIR:$BASE_PATH"
  for rel in "${MODULES[@]}"; do
    mod="${rel%.lean}"
    mod="${mod//\//.}"
    olean="$BUILD_DIR/${rel%.lean}.olean"
    mkdir -p "$(dirname "$olean")"
    echo "  -> Checking $rel"
    (cd "$LEAN_MATHLIB_ROOT" && lake env lean -R "$ROOT" -o "$olean" "$ROOT/$rel")
  done
else
  echo "==> Running lake build..."
  (cd "$ROOT" && lake build)
fi

if [ -f "$ROOT/scripts/verify_constants.py" ]; then
  echo "==> Running Python companion verification script..."
  python3 "$ROOT/scripts/verify_constants.py"
fi

echo "ALL CHECKS PASSED."
