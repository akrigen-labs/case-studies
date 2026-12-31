"""Check the reviewed inputs and compare generated C++ fragments in the patch."""

import json
import struct
import sys
from hashlib import sha256
from pathlib import Path
from textwrap import dedent

ROOT = Path(__file__).resolve().parent
DIGESTS = {
    "quantlib.patch": "c20e642be26ed62b4c37338c9f2fa0beb689edc0bb2b744854cf8228d4f9e67c",
    "rounds.csv": "dc35f7a52dac2af7d5310594a3422c3fd9bd67a5ecc1d298db45386792caaf6f",
    "junction.csv": "ecc8330aa7b1ffba35a635d9dfa8fc2e3d13a5bf3cb63492391fa3473724e29c",
}


def section(source, start, end):
    before, marker, rest = source.partition(start)
    body, stop, _ = rest.partition(end)
    if not marker or not stop or start in rest:
        raise ValueError(f"Missing or ambiguous section starting at {start!r}")
    return dedent(before.split("\n")[-1] + marker + body + stop)


def main():
    for name, digest in DIGESTS.items():
        if sha256((ROOT / name).read_bytes()).hexdigest() != digest:
            raise ValueError(f"Unexpected bytes in {name}")

    # C prints exact hexadecimal doubles, independent of host endianness.
    table = [float.fromhex(line) for line in sys.stdin]
    raw = struct.pack("<776d", *table)
    if sha256(raw).hexdigest() != "f2857238a693da708a32d5717c95bba39c9de0c6eb4f26e5ce374c29a30afcce":
        raise ValueError("Compiled CDF table differs from the recorded 6,208 bytes")
    proof = (ROOT / "proof/Proof.lean").read_text(encoding="utf-8")
    knots = json.loads(section(proof, "def knots : List Nat := [", "]").split(" := ")[1])
    if [x * 2**62 for x in table[::8]] != knots:
        raise ValueError("Lean knots differ from compiled table")
    print("All 97 coefficient rows match the reference digest and Lean knots.")

    kernel = (ROOT / "proof/kernel.hpp").read_text(encoding="utf-8")
    patch = (ROOT / "quantlib.patch").read_text(encoding="utf-8")
    path = "ql/math/distributions/standardnormalcdf.hpp"
    diff = patch.split(f"diff --git a/{path} b/{path}\n")[1].split("\ndiff --git ")[0]
    header = "\n".join(line[1:] for line in diff.splitlines() if line.startswith("+"))
    for start, end in [
        ("constexpr int degree", "return result;"),
        ("if (x < left && p", "return p;"),
        (
            "const double z = std::fma",
            "return std::fma(std::fma(high, power, low), t, c[0]);",
        ),
    ]:
        if section(header, start, end) != section(kernel, start, end):
            raise ValueError(f"Patched C++ differs at {start!r}")
    print(
        "Patch and timing files match. Recurrence, endpoint tests and FMA code agree."
    )


if __name__ == "__main__":
    main()
