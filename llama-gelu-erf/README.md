# GELU on the llama.cpp CPU backend

On eight Arm CPU threads, Pythia-160M generated **674.4 tokens/s**, up from **575.3 tokens/s**. The same change helped less on a single thread. Models that spend little time in GELU will see less benefit.

| Workload | Original | With patch | Result |
|---|---:|---:|---:|
| GELU, one thread | 843.5 µs | 198.7 µs | 4.25× |
| Split GEGLU, one thread | 850.6 µs | 179.2 µs | 4.75× |
| GELU, one negative tail per row | 852.1 µs | 244.8 µs | 3.48× |
| Pythia-160M, prompt processing, eight threads | 3,894.4 tokens/s | 4,196.1 tokens/s | +7.7% |
| Pythia-160M, generation, one thread | 234.6 tokens/s | 242.3 tokens/s | +3.3% |
| Pythia-160M, generation, eight threads | 575.3 tokens/s | 674.4 tokens/s | +17.2% |

We compared [llama.cpp at 9835ebd](https://github.com/ggml-org/llama.cpp/commit/9835ebd03ce75497e8c6ab04397d1ef4a5c47ebe) with the [CPU patch](ggml_cpu_gelu_erf.patch) on AArch64 with GCC 13.3 and `-O3 -mcpu=native`. The operator tests used 16 × 11,008 binary32 values. Prompt processing used 512 tokens and generation used 128. On 51,200 WikiText-2 tokens, measured perplexity was 31.0179 ± 0.5844 before and 30.9925 ± 0.5838 after. This sample does not establish equivalent quality across models.

## What you can check

Run `bash verify.sh` here with Lean 4.37.1, Bash and a C99 compiler. The checks need neither a model nor a llama.cpp checkout.

- [proof.lean](proof.lean) checks the exact Chebyshev coefficient identity of this degree-32 fit in the normalized coordinate. It compares every coefficient with the target and rules out higher terms, using no axioms. It models exact coefficients before binary32 conversion.
- [check.c](check.c) runs [kernel.c](kernel.c) at 200,001 points on [−5.5, 5.5] with contraction off. It compares with a double-precision reference, compares in-place and disjoint results, and tests signed zeros, NaN and tails.
- The [integration](https://github.com/ggml-org/llama.cpp/pull/35976) has additional negative-tail handling. The standalone kernel returns zero below the interval and the input above it. Use the patch for application behavior.

The coefficient proof does not establish the fit error against GELU, the translation to C or floating-point accuracy. The numerical checks are empirical. The separate application timings require a model and upstream build.
