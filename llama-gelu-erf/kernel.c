/* GELU, binary32. Use round-to-nearest with gradual underflow, no
 * reassociation and -ffp-contract=off. Buffers must coincide or be disjoint.
 * Outside [-5.5,5.5] the standalone kernel returns zero or its input.
 */
#include <float.h>
#if defined(__FAST_MATH__) || FLT_RADIX != 2 || FLT_EVAL_METHOD != 0 || FLT_MANT_DIG != 24 || FLT_MAX_EXP != 128 || FLT_MIN_EXP != -125
#error "requires strict IEEE binary arithmetic in the declared format"
#endif

#include <stdint.h>
#include <string.h>
typedef char cc_size_check[sizeof(uint32_t) == sizeof(float) ? 1 : -1];

/* Bit selection keeps strict IEEE comparisons independent of the DAG. */
static inline float cc_select(int test, float yes, float no) {
    uint32_t y, n, mask = -(uint32_t)test;
    memcpy(&y, &yes, sizeof y);
    memcpy(&n, &no, sizeof n);
    y = (mask & y) | (~mask & n);
    memcpy(&yes, &y, sizeof y);
    return yes;
}

#include <stddef.h>

static inline float cc_lane(float cc_raw) {
    const float cc_lo = -0x1.6000000000000p+2f /* -5.5 */;
    const float cc_hi = 0x1.6000000000000p+2f /* 5.5 */;
    const float cc_x = cc_select(cc_raw < cc_lo, cc_lo, cc_select(cc_raw > cc_hi, cc_hi, cc_raw));
    (void)cc_x;
    const float x = cc_x;
    /* Domain map */
    const float coeff1 = 0x1.745d180000000p-3f /* 0.181818187 */;
    const float u = x * coeff1;
    /* Basis */
    const float coeff2 = 0x1.0000000000000p+0f /* 1 */;
    const float square1 = u * u;
    const float twice1 = square1 + square1;
    const float t2 = twice1 - coeff2;
    /* Shared contractions */
    const float square2 = t2 * t2;
    const float twice2 = square2 + square2;
    const float t4 = twice2 - coeff2;
    const float square3 = t4 * t4;
    const float twice3 = square3 + square3;
    const float t8 = twice3 - coeff2;
    const float square4 = t8 * t8;
    const float twice4 = square4 + square4;
    const float t16 = twice4 - coeff2;
    const float coeff3 = -0x1.0f80000000000p-18f /* -4.04566526e-06 */;
    const float scaled1 = t2 * coeff3;
    const float coeff4 = 0x1.44c0000000000p-17f /* 9.6783042e-06 */;
    const float sum1 = scaled1 + coeff4;
    const float product1 = t4 * sum1;
    const float coeff5 = -0x1.50e0000000000p-15f /* -4.01586294e-05 */;
    const float scaled2 = t2 * coeff5;
    const float coeff6 = 0x1.6be0000000000p-14f /* 8.67545605e-05 */;
    const float sum2 = scaled2 + coeff6;
    const float sum3 = product1 + sum2;
    const float product2 = t8 * sum3;
    const float coeff7 = -0x1.4a92800000000p-11f /* -0.000630516559 */;
    const float scaled3 = t2 * coeff7;
    const float coeff8 = 0x1.4020800000000p-10f /* 0.00122118741 */;
    const float sum4 = scaled3 + coeff8;
    const float product3 = t4 * sum4;
    const float coeff9 = -0x1.fbd2100000000p-9f /* -0.00387436338 */;
    const float scaled4 = t2 * coeff9;
    const float coeff10 = 0x1.b702440000000p-8f /* 0.00669874344 */;
    const float sum5 = scaled4 + coeff10;
    const float sum6 = product3 + sum5;
    const float sum7 = product2 + sum6;
    const float product4 = t16 * sum7;
    const float coeff11 = -0x1.251cc40000000p-4f /* -0.0715606362 */;
    const float scaled5 = t2 * coeff11;
    const float coeff12 = 0x1.c20bce0000000p-4f /* 0.109874539 */;
    const float sum8 = scaled5 + coeff12;
    const float product5 = t4 * sum8;
    const float coeff13 = -0x1.0179b00000000p-2f /* -0.251440763 */;
    const float scaled6 = t2 * coeff13;
    const float coeff14 = 0x1.6370760000000p-2f /* 0.347108692 */;
    const float sum9 = scaled6 + coeff14;
    const float sum10 = product5 + sum9;
    const float product6 = t8 * sum10;
    const float coeff15 = -0x1.4965220000000p+0f /* -1.28669941 */;
    const float scaled7 = t2 * coeff15;
    const float coeff16 = 0x1.a627fc0000000p+0f /* 1.64904761 */;
    const float sum11 = scaled7 + coeff16;
    const float product7 = t4 * sum11;
    const float coeff17 = -0x1.85ba700000000p+1f /* -3.04475212 */;
    const float scaled8 = t2 * coeff17;
    const float coeff18 = 0x1.52e08a0000000p+2f /* 5.29495478 */;
    const float sum12 = scaled8 + coeff18;
    const float sum13 = product7 + sum12;
    const float sum14 = product6 + sum13;
    const float sum15 = product4 + sum14;
    const float coeff19 = 0x1.6000000000000p+1f /* 2.75 */;
    const float product8 = u * sum15;
    const float sum16 = coeff19 + product8;
    const float val = u * sum16;
    return cc_select(cc_raw != cc_raw, cc_raw, cc_select(cc_raw < cc_lo, 0x0.0p+0f /* 0 */, cc_select(cc_raw > cc_hi, cc_raw, val))); /* val */
}

static inline void cc_separate(const float *restrict in, float *restrict out, size_t count) {
    for (size_t i = 0; i < count; ++i) out[i] = cc_lane(in[i]);
}

static inline void cc_kernel(const float *in, float *out, size_t count) {
    if (in == out) {
        for (size_t i = 0; i < count; ++i) out[i] = cc_lane(out[i]);
    } else {
        cc_separate(in, out, count);
    }
}

static inline void akrigen_gelu_erf_auto_f32(int n, float *y, const float *x) {
    if (n <= 0) return;
    cc_kernel(x, y, (size_t)n);
}

/* Replay metadata (JSON)
{
  "abi": {
    "by_value": false,
    "count": "n",
    "count_type": "int",
    "in_place": true,
    "inputs": [
      "x"
    ],
    "io_signed": false,
    "linkage": "static inline",
    "memory_layout": "soa",
    "order": [
      "n",
      "y",
      "x"
    ],
    "outputs": [
      "y"
    ],
    "return_value": false
  },
  "arithmetic": "floating_point",
  "baseline": {
    "cost": 115,
    "depth": 79,
    "engine": "symmetry",
    "features": {
      "add": 17,
      "alloc": 79,
      "const_mul": 2,
      "depth_weight": 79,
      "mul": 31,
      "peak": 5,
      "sub": 29
    },
    "index": 0,
    "mul_depth": 31,
    "multiplications": 31,
    "operations": 79,
    "rns": 496,
    "route": "symmetry",
    "scalar_multiplications": 2
  },
  "batch": true,
  "block_lanes": 1,
  "certificate": "b546d68e47e8a3b54b1fa86c97fea8cbd73049cfadc32f8255f37260614ad6cc",
  "clamp": [
    "0",
    "x"
  ],
  "compiler_flags": [],
  "family": "chebyshev",
  "field": null,
  "input_bits": 16,
  "input_limit": null,
  "input_shapes": [
    []
  ],
  "inputs": [
    "x"
  ],
  "montgomery_io": false,
  "name": "akrigen_gelu_erf_auto_f32",
  "objective": "tariff",
  "output_names": [
    "val"
  ],
  "output_shape": [
    1
  ],
  "precision": {
    "error_bounds": [
      "57026004892425291174745859551\u002f10384593717069655257060992658440192"
    ],
    "formats": {
      "float": {
        "error_bounds": [
          "57026004892425291174745859551\u002f10384593717069655257060992658440192"
        ],
        "peak_before_rounding": "501286308340404479333397576673409345\u002f41538374868278621028243970633760768",
        "safe": true
      }
    },
    "input_domain": [
      [
        "-11\u002f2",
        "11\u002f2"
      ]
    ],
    "max_error": null,
    "requested": "float"
  },
  "scalar": "float",
  "simd": "auto",
  "tariff": {
    "add": 1,
    "alloc": 0,
    "bit_scale": 0,
    "const_mul": 1,
    "dense": 0,
    "depth_weight": 0,
    "field_op": 2,
    "grid_inverse": 64,
    "input_bits": 30,
    "mod": 8,
    "mul": 2,
    "neg": 1,
    "peak": 1,
    "setup": 0,
    "sparse": 0,
    "sub": 1
  },
  "translation": "3142a5cb89dccb84e6430134e86f0f9aa52910e5d61e30424b119a9e4baa852c",
  "winner": {
    "cost": 67,
    "depth": 18,
    "engine": "symmetry",
    "features": {
      "add": 20,
      "alloc": 46,
      "const_mul": 9,
      "depth_weight": 18,
      "mul": 13,
      "peak": 8,
      "sub": 4
    },
    "index": 1,
    "mul_depth": 7,
    "multiplications": 13,
    "operations": 46,
    "rns": 56,
    "route": "symmetry",
    "scalar_multiplications": 9
  }
}
*/
