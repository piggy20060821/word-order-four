#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
cd "$here/../.."
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
# This check does not require Lean.
(
 cd "$tmp"
 "${CXX:-c++}" -std=c++17 -O3 "$here/outer.cpp" -o outer
 ./outer | tee run.log
 cmp run.log "$here/outer.log"
 for n in 6 24; do cmp "coefficients$n.csv" "$here/coefficients$n.csv"; done
 cmp coefficients24.csv "$here/../../audit/coefficients.csv"
)
python3 "$here/triples.py" | tee "$tmp/triples.log"
cmp "$tmp/triples.log" "$here/triples.log"
python3 "$here/witness.py" | tee "$tmp/witness.log"
cmp "$tmp/witness.log" "$here/witness.log"
if [[ "${1:-}" == "--tables" ]]; then exit 0; fi
# Run 'lake exe cache get' first to make the pinned Mathlib available.
lake env lean -j1 -DwarningAsError=true WordOrderFour/Stability.lean | tee "$tmp/stability.log"
cmp "$tmp/stability.log" "$here/stability.log"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
lake build WordOrderFour.Exact
lake env lean -j1 -DwarningAsError=true audit/Exact.lean | tee "$tmp/exact.log"
if grep -q "sorryAx" "$tmp/exact.log"; then exit 1; fi
cmp "$tmp/exact.log" "$here/exact.log"
