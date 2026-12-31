#include "mlkem.h"
#include "mldsa.h"
#include <array>
#include <cstdint>
#include <cstdio>
#include <random>

template <size_t N, int64_t Q, int64_t R, typename T, typename Fwd, typename Inv, typename Pw>
int check_ring(const char* name, Fwd fwd, Inv inv, Pw pw, bool fwd_canonical) {
    std::mt19937 rng(2026);
    auto modq = [](int64_t x) { return ((x % Q) + Q) % Q; };
    for (int t = 0; t < 50; ++t) {
        std::array<T, N> a{}, b{};
        for (size_t i = 0; i < N; ++i) {
            if (t == 0) { a[i] = static_cast<T>(Q - 1); b[i] = static_cast<T>(Q - 1); }
            else if (t == 1) { a[i] = static_cast<T>(-(Q - 1)); b[i] = static_cast<T>(-(Q - 1)); }
            else if (t == 2) { a[i] = static_cast<T>((i & 1U) ? (Q - 1) : -(Q - 1)); b[i] = static_cast<T>(Q - 1); }
            else {
                a[i] = static_cast<T>(static_cast<int64_t>(rng() % static_cast<uint32_t>(2 * Q - 1)) - (Q - 1));
                b[i] = static_cast<T>(static_cast<int64_t>(rng() % static_cast<uint32_t>(2 * Q - 1)) - (Q - 1));
            }
        }
        std::array<int64_t, N> exp{};
        for (size_t i = 0; i < N; ++i) {
            for (size_t j = 0; j < N; ++j) {
                int64_t p = static_cast<int64_t>(a[i]) * static_cast<int64_t>(b[j]);
                if (i + j < N) exp[i + j] += p;
                else exp[i + j - N] -= p;
            }
        }
        auto na = a, nb = b;
        fwd(na.data());
        fwd(nb.data());
        for (size_t i = 0; i < N; ++i) {
            if (fwd_canonical ? (na[i] < 0 || na[i] >= Q) : (na[i] <= -Q || na[i] >= Q)) {
                printf("FAIL %s fwd range\n", name); return 1;
            }
        }
        auto rt = na;
        inv(rt.data());
        for (size_t i = 0; i < N; ++i) {
            if (rt[i] < 0 || rt[i] >= Q || modq(rt[i]) != modq(static_cast<int64_t>(a[i]) * R)) {
                printf("FAIL %s roundtrip\n", name); return 1;
            }
        }
        std::array<T, N> c{};
        pw(c.data(), na.data(), nb.data());
        inv(c.data());
        for (size_t i = 0; i < N; ++i) {
            if (c[i] < 0 || c[i] >= Q || modq(c[i]) != modq(exp[i])) {
                printf("FAIL %s schoolbook\n", name); return 1;
            }
        }
    }
    return 0;
}

int main() {
    if (check_ring<256, 3329, 65536 % 3329, int16_t>("ML-KEM", mlkem_ntt, mlkem_inv_ntt, mlkem_pointwise, true)) return 1;
    if (check_ring<256, 8380417, (1LL << 32) % 8380417, int32_t>("ML-DSA", mldsa_ntt, mldsa_inv_ntt, mldsa_pointwise, false)) return 1;
    printf("All ML-KEM & ML-DSA round-trip, range, and schoolbook checks PASSED.\n");
    return 0;
}
