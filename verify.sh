#!/usr/bin/env bash
# Reproduce the machine checks for the Hilbert–Pólya "spectral reduction" files.
#
# Usage:  ./verify.sh
set -u

HERE="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "$HERE/.." && pwd)"

export ELAN_HOME="$ROOT/.elan"
export PATH="$ELAN_HOME/bin:$PATH"
export MATHLIB_CACHE_DIR="$ROOT/.mathlib-cache"

cd "$HERE" || exit 1

echo "### Lean: $(lean --version 2>/dev/null || echo 'not found')"
echo
echo "### 1) Original pasted file (expected to FAIL) ###"
lake build RiemannVerification
echo "exit=$?"
echo
echo "### 2) Corrected file ###"
lake build RiemannFixed
echo "exit=$?"
echo
echo "### 3) Bridge is equivalent to RH ###"
lake build BridgeEquivFixed
echo "exit=$?"
echo
echo "### 4) Genuine spectral reduction (symmetric LinearMap) ###"
lake build SpectralReduction
echo "exit=$?"
echo
echo "### 5) Genuine spectral reduction (unbounded self-adjoint LinearPMap) ###"
lake build SpectralReductionUnbounded
echo "exit=$?"
echo
echo "### 6) Converse direction + existential equivalence (diagonal model) ###"
lake build ExistentialReverse
echo "exit=$?"
echo
echo "### 7) Bridge to Mathlib's _root_.RiemannHypothesis ###"
lake build RiemannHypothesisBridge
echo "exit=$?"
