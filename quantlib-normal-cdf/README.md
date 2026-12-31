# Faster scalar normal probabilities in QuantLib

The [C++ patch](quantlib.patch) accelerated individual normal CDF calls by **3.19–3.23× on Windows x86-64** and **2.34–2.39× on Linux Arm**. In the QD American engine, the same API priced **16–25% more puts per second**. The patch also changes surrounding Black pricing arithmetic, so the CDF alone cannot account for all of the application gains.

| Workload | Windows MSVC | Windows clang-cl | Linux GCC | Linux Clang |
|---|---:|---:|---:|---:|
| Normal CDF, 4,096 calls | 3.20–3.23× | 3.19× | 2.39× | 2.34× |
| Shuffled Black quotes, 8,608 prices | 1.85× | 1.66–1.68× | 1.76× | 1.50× |
| QD American puts, 64 repricings | 1.24–1.25× | 1.23–1.24× | 1.21× | 1.16× |
| European calls, 512 repricings | 1.03× | 1.03–1.04× | 1.16× | 1.06× |

## Measurements

The baseline was [QuantLib 9e995ba](https://github.com/lballabio/QuantLib/commit/9e995ba5dd561efac84c52935e3418df62ce23b4). Values divide the original median time by the patched median for the same workload and build. Each run excluded setup. The instruments and inputs are synthetic. QD measured eight American puts at eight spot prices, including spot updates.

- **Windows 11** used one Intel Core i7-14700HX performance core, MSVC 19.44 with AVX2 and precise floating point, or clang-cl 19.1 with native targeting and contraction disabled. Both used `/O2` and two runs of 31 randomized rounds.
- **Linux AArch64** used one pinned core, GCC 13.3 or Clang 18.1, C++17 and `-O3` without fast math. The driver and changed objects linked to a common GCC Release library. Runs used 31 randomized rounds, or 25 for shuffled quotes.
- **Input sensitivity** mattered. On Arm, widening the input distribution reduced the CDF speedup to 1.67× for GCC and 1.45× for Clang.

Run `python3 -I summarize.py` to recompute the medians from [1,166 paired timings](rounds.csv) and the [endpoint comparison](junction.csv). This reads the recorded data without running QuantLib.

## What you can check

Run `bash verify.sh` here with Bash, Lean 4.37.1, Python 3.10+ and a C++17 compiler. The [standalone evaluator](proof/kernel.hpp) uses explicit fused multiply-adds. Use binary64 round-to-nearest, gradual underflow and disabled implicit contraction. Supply a tail callback for inputs outside [−3, 3].

1. [Proof.lean](proof/Proof.lean) checks strict ordering of the 97 stored knot values and the two endpoints. It proves that for arbitrary finite callback results the guard keeps each exterior value on the correct side of its endpoint.
2. [check.cpp](check.cpp) checks order and accuracy on a 196,609-point grid and at each knot and its immediate binary64 neighbors. It tests both guards with deliberately out-of-order callbacks. Its numerical reference uses the host math library.
3. [check_integration.py](check_integration.py) compares the compiled 6,208-byte table with its recorded SHA-256 digest and all 97 knots with the Lean file. It also checks the timing files and compares the table construction, guard and evaluation statements with the integration patch.

These checks do not prove monotonicity between every pair of knots, tail accuracy, or a uniform floating-point error bound. They do not verify the full pricing engines. The tests measure a specific build and input sample.
