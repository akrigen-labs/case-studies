# Faster polynomial arithmetic in Botan on Arm

On one AArch64 core, Botan performed **50.5% more ML-KEM-768 encapsulations** and **47.4% more ML-DSA-44 signatures** per second with the C++ changes. These are application measurements. The speedups for individual transforms were larger.

| Operation | Original Botan | With NEON | Throughput gain |
|---|---:|---:|---:|
| ML-KEM-768 encapsulation | 141,167/s | 212,519/s | 50.5% |
| ML-KEM-768 decapsulation | 89,737/s | 132,943/s | 48.1% |
| ML-DSA-44 signing | 13,632/s | 20,087/s | 47.4% |
| ML-DSA-44 verification | 93,133/s | 138,722/s | 49.0% |

We used GCC 13.3, `-O3` and `botan speed --msec=500` on a pinned core. The baseline allowed compiler vectorization. The [ML-KEM patch](pr_ml_kem.patch) and [ML-DSA patch](pr_ml_dsa.patch) correspond to the integrations discussed in [Botan #6285](https://github.com/randombit/botan/pull/6285) and [#6290](https://github.com/randombit/botan/pull/6290). Both patches target [Botan 009bb54](https://github.com/randombit/botan/commit/009bb540cb129c5d956a7e6acb2c3a45cc6d9afd). Later upstream versions can differ.

The [website](https://www.akrigen.com/case-studies/botan-pqc-neon/) reports a separate run with the earlier reference implementation. It measured 51.1% more encapsulations and 51.9% more signatures. The table above uses the revised C++ implementations throughout.

## What you can check

Run `bash verify.sh` here with Lean 4.37.1, Bash and a C++20 compiler. Set `CXX` to select the compiler. No Botan checkout is needed.

1. [mlkem.lean](mlkem.lean) and [mldsa.lean](mldsa.lean) check the reference transforms, inverse transforms and pointwise products against the specified modular recurrences. The proofs include signed ranges, modeled buffer accesses and lane order. The listed theorem checks allow at most Lean’s standard `propext` and `Quot.sound`.
2. Running each proof prints its standalone reference header. The script compares every byte with [mlkem.h](mlkem.h) or [mldsa.h](mldsa.h).
3. [check.cpp](check.cpp) checks round trips, ranges and products against direct polynomial multiplication. It runs the default build and a forced portable build. Use AArch64 with NEON enabled to exercise both implementations.

The byte comparison covers the reference headers. The hand-edited Botan patches are separate C++ integrations. These checks do not establish compiled binary equivalence, hardware behavior, constant-time execution or the security of a complete protocol. Reproducing application timings requires separate Botan builds.
