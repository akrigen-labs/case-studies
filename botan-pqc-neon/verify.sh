#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

lean --version
for name in mlkem mldsa; do
    lean "$name.lean"
    lean --run "$name.lean" > "$work/$name.h"
    cmp "$name.h" "$work/$name.h"
    echo "$name proof checked and reference header reproduced exactly."
done

for mode in default portable; do
    flags=()
    if [[ $mode == portable ]]; then flags+=(-DCC_NO_INTRINSICS); fi
    echo "C++20 test ($mode)"
    "${CXX:-c++}" -std=c++20 -O3 -Wall -Wextra -Wpedantic -Wold-style-cast \
        -Wshadow -Wconversion -Wsign-conversion -Werror "${flags[@]}" check.cpp -o "$work/test"
    "$work/test"
done
