#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

lean proof/Proof.lean
"${CXX:-c++}" -std=c++17 -O3 -ffp-contract=off -Wall -Wextra -Wpedantic -Werror check.cpp -o "$work/check"
"$work/check" | python3 -I check_integration.py
python3 -I summarize.py
