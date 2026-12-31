# Akrigen case studies

[Akrigen](https://www.akrigen.com/) helps engineering teams make expensive calculations faster. These studies pair application benchmarks with small, independently runnable checks. Each directory includes the relevant source, an upstream patch and an explanation of what the evidence covers.

| Study | Measured application result | What you can check locally |
|---|---|---|
| [Botan](botan-pqc-neon/) | 50.5% more ML-KEM-768 encapsulations and 47.4% more ML-DSA-44 signatures per second on one Arm core | Reference transform proofs, byte-for-byte header reproduction and polynomial products |
| [llama.cpp](llama-gelu-erf/) | 17.2% more tokens per second on Pythia-160M with eight Arm threads | Exact polynomial coefficients and sampled C99 accuracy |
| [QuantLib](quantlib-normal-cdf/) | Up to 3.23× scalar normal CDF speedup and 1.25× QD American put throughput on Windows | Recorded benchmark medians, coefficient table, boundary guards and sampled C++ accuracy |

## Run the checks

From the repository root, run any of the following commands in a Bash environment with Lean 4.37.1 and a C or C++ compiler. QuantLib's study also uses Python 3.10 or later. The Lean files import only `Init`. No Akrigen software is required.

```sh
bash botan-pqc-neon/verify.sh
bash llama-gelu-erf/verify.sh
bash quantlib-normal-cdf/verify.sh
```

Each script checks the standalone example. The measurements above came from separate application builds. The studies distinguish formal proofs, numerical tests and benchmark observations. Performance depends on hardware, compiler settings and inputs.
