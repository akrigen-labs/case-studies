#include <assert.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "kernel.c"

static double ref_gelu_erf(double x) {
    return 0.5 * x * erfc(-x * 0.70710678118654752440084436210484);
}

int main(void) {
    const int n = 200001;
    float * x = (float *) malloc((size_t) n * sizeof(float));
    float * y = (float *) malloc((size_t) n * sizeof(float));
    float * y_ip = (float *) malloc((size_t) n * sizeof(float));
    assert(x && y && y_ip);

    for (int i = 0; i < n; ++i) {
        x[i] = -5.5f + 11.0f * ((float) i / (float) (n - 1));
    }
    akrigen_gelu_erf_auto_f32(n, y, x);
    memcpy(y_ip, x, (size_t) n * sizeof(float));
    akrigen_gelu_erf_auto_f32(n, y_ip, y_ip);

    double max_abs = 0.0;
    double max_near0 = 0.0;
    double sq_err = 0.0;
    double sq_ref = 0.0;
    for (int i = 0; i < n; ++i) {
        assert(memcmp(&y[i], &y_ip[i], sizeof(float)) == 0);
        const double r = ref_gelu_erf((double) x[i]);
        const double e = fabs((double) y[i] - r);
        assert(e <= 1e-6 + 1e-6 * fabs(r));
        if (e > max_abs) max_abs = e;
        if (fabs((double) x[i]) <= 1e-4 && e > max_near0) max_near0 = e;
        sq_err += e * e;
        sq_ref += r * r;
    }

    // Check signed zeros, NaN, and clamped tails
    float special_in[6]  = { -0.0f, 0.0f, -10.0f, 10.0f, INFINITY, NAN };
    float special_out[6] = { 0 };
    akrigen_gelu_erf_auto_f32(6, special_out, special_in);
    assert(special_out[0] == 0.0f && signbit(special_out[0]) != 0);
    assert(special_out[1] == 0.0f && signbit(special_out[1]) == 0);
    assert(special_out[2] == 0.0f);
    assert(special_out[3] == 10.0f);
    assert(isinf(special_out[4]) && special_out[4] > 0.0f);
    assert(isnan(special_out[5]));

    const double nmse = sq_err / sq_ref;
    printf("200,001 points on [-5.5, 5.5]: max_abs=%.3e  max_near0=%.3e  NMSE=%.3e\n",
           max_abs, max_near0, nmse);
    assert(max_abs <= 1.5e-6);
    assert(max_near0 <= 1e-11);
    assert(nmse <= 1e-13);

    free(x);
    free(y);
    free(y_ip);
    printf("All C99 accuracy, signed-zero, tail, and in-place checks PASSED.\n");
    return 0;
}
