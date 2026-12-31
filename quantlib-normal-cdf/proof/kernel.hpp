// Standalone binary64 normal CDF on [-3, 3]. Supply a callback for the tails.
#include <cmath>
#include <cstddef>
#include <limits>
#include <float.h>
#if defined(__FAST_MATH__) || FLT_RADIX != 2 || FLT_EVAL_METHOD != 0 || DBL_MANT_DIG != 53 || DBL_MAX_EXP != 1024 || DBL_MIN_EXP != -1021
#error "requires strict IEEE binary arithmetic in the declared format"
#endif


namespace {
namespace cc_monotone {
static_assert(std::numeric_limits<unsigned>::digits >= 32);
constexpr int degree = 7;
constexpr unsigned cells = 96;
constexpr double left = -3.0;
constexpr double right = 3.0;
struct Table {
    double row[cells + 1][degree + 1];
};

constexpr Table makeTable() {
    constexpr double h = 0.0625;
    double y = 0.0013498980316300928; // f(left)
    double slope = 0.0044318484119380075; // inferred f'(left)
    Table result{};
    for (unsigned i = 0; i < cells; ++i) {
        auto& row = result.row[i];
        row[0] = y;
        const double x = left + i * h;
        double previous = 0.0;
        double term = slope, mass = 0.0, change = 0.0;
        // Integrate the local series for f'(x + h*t) term by term.
        // Use extra terms for the step to the next cell.
        for (int k = 1; k <= 14; ++k) {
            const double u = h * term / k;
            mass += u;
            if (k < degree)
                row[k] = u;
            // Subtract u*t^4*(t-1)^4, then match the right endpoint below.
            if (k == 8) {
                row[6] -= 6 * u;
                row[5] += 4 * u;
                row[4] -= u;
            }
            const double next = h * (-x * term - h * previous) / k;
            previous = term;
            term = next;
            change += term;
        }
        slope += change;
        y += mass;
        if (left + (i + 1) * h == 0.0)
            y = 0.5; // f(0)
        if (i + 1 == cells)
            y = 0.9986501019683699; // f(right)

        // Interpolate the rounded endpoint shared with the next row.
        row[degree] = y - row[0];
        for (int k = 1; k < degree; ++k)
            row[degree] -= row[k];
    }
    result.row[cells][0] = y;
    return result;
}

constexpr auto table = makeTable();

static inline double evaluate(double x, double (*outside)(double) = nullptr) {
    if (!(x >= left && x <= right)) {
        const double p = outside && x == x ? outside(x) : std::numeric_limits<double>::quiet_NaN();
        // Keep each tail on its side of the shared rounded endpoint.
        if (x < left && p > table.row[0][0])
            return table.row[0][0];
        if (x > right && p < table.row[cells][0])
            return table.row[cells][0];
        return p;
    }
    const double z = std::fma(x, 16.0, 64.0);
    const auto index = static_cast<unsigned>(z);
    const double t = z - std::floor(z);
    const auto& c = table.row[index - 16U];
    const double low = std::fma(std::fma(std::fma(c[4], t, c[3]), t, c[2]), t, c[1]);
    const double high = std::fma(std::fma(c[7], t, c[6]), t, c[5]);
    const double power = t * t * t * t;
    return std::fma(std::fma(high, power, low), t, c[0]);
}
} // namespace cc_monotone
} // namespace
