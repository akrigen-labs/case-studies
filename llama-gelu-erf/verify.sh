#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

lean proof.lean
"${CC:-cc}" -std=c99 -O3 -ffp-contract=off -Wall -Wextra -Wpedantic -Werror check.c -lm -o "$work/test"
"$work/test"
