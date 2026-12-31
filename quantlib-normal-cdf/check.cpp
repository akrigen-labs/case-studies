#include "proof/kernel.hpp"
#include <algorithm>
#include <cstdio>
#include <cstdlib>

static double reference(double x) {
    return static_cast<double>(0.5L * std::erfc(-static_cast<long double>(x) / std::sqrt(2.0L)));
}

int main() {
    using namespace cc_monotone;
    static_assert(std::numeric_limits<double>::is_iec559 && sizeof(double) == 8);
    for (const auto& row : table.row) {
        for (double c : row) std::printf("%a\n", c);
    }

    double peak = 0;
    const auto check = [&](double x, double previous) {
        const double y = evaluate(x, reference);
        const double error = std::abs(y - reference(x));
        if (!std::isfinite(y) || y < previous || error > 1e-15) {
            std::fprintf(stderr, "CDF check failed at %a, got %a, previous %a, error %g\n",
                         x, y, previous, error);
            std::exit(1);
        }
        peak = std::max(peak, error);
        return y;
    };
    double previous = 0;
    for (int i = 0; i <= 196608; ++i) {
        previous = check(-3.0 + i / 32768.0, previous);
    }
    for (unsigned i = 0; i <= cells; ++i) {
        const double x = left + i / 16.0;
        if (evaluate(x) != table.row[i][0]) return 1;
        const double lo = check(std::nextafter(x, -INFINITY), 0.0);
        const double mid = check(x, lo);
        check(std::nextafter(x, INFINITY), mid);
    }
    // Force an inversion from either callback at the two exterior joins.
    const auto above = [](double) { return 1.0; };
    const auto below = [](double) { return 0.0; };
    const double l = std::nextafter(left, -INFINITY);
    const double r = std::nextafter(right, INFINITY);
    if (evaluate(l, above) != evaluate(left) || evaluate(r, below) != evaluate(right) ||
        evaluate(l, below) != 0.0 || evaluate(r, above) != 1.0) return 1;
    std::fprintf(stderr, "196,609 grid points and 97 knot neighborhoods passed. Max error %.4g\n", peak);
}
