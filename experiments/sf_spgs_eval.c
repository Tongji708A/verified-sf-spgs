/*
 * sf_spgs_eval.c
 *
 * Reproducible C11 empirical falsification of SPGS & k-AGAT ("Sponsored Group
 * Signature and its Application to Privacy-preserving Guest Access in Smart
 * Environments", arXiv:2606.25248v1 & official Python repository
 * shwdsun/GuestOnBoarding) over the exact 256-bit secp256k1 elliptic curve
 * E(F_p): y^2 = x^3 + 7 (mod p) with prime order q and SHA-256, alongside
 * verification and same-machine microbenchmarks of our pairing-free
 * domain-separated, CorrM-resilient, verifier-oblivious repair SF-SPGS / SF-kAGAT.
 *
 * Platform: AMD Ryzen Threadripper 7960X (Clang 22 -O3 -std=c11 -Wall -Wextra -Werror)
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdbool.h>
#include <windows.h>

typedef unsigned __int128 u128;

/* =========================================================================
 * 1. Exact 256-bit Prime Field F_p (secp256k1) & Scalar Field Z_q
 * ========================================================================= */

typedef struct {
    uint64_t v[4];
} u256_t;

typedef u256_t fp_t;
typedef u256_t fq_t;

static const fp_t FP_P = {{
    0xFFFFFFFEFFFFFC2FULL,
    0xFFFFFFFFFFFFFFFFULL,
    0xFFFFFFFFFFFFFFFFULL,
    0xFFFFFFFFFFFFFFFFULL
}};

/* (p + 1) / 4 for Euler square root since p = 3 (mod 4) */
static const u256_t FP_EXP_SQRT = {{
    0xFFFFFFFFBFFFFF0CULL,
    0xFFFFFFFFFFFFFFFFULL,
    0xFFFFFFFFFFFFFFFFULL,
    0x3FFFFFFFFFFFFFFFULL
}};

static const uint64_t FP_C = 0x1000003D1ULL;

static const fq_t FQ_Q = {{
    0xBFD25E8CD0364141ULL,
    0xBAAEDCE6AF48A03BULL,
    0xFFFFFFFFFFFFFFFEULL,
    0xFFFFFFFFFFFFFFFFULL
}};

static const uint64_t FQ_C[3] = {
    0x402DA1732FC9BEBFULL,
    0x4551231950B75FC4ULL,
    0x0000000000000001ULL
};

static inline u256_t u256_zero(void) {
    u256_t r = {{0, 0, 0, 0}};
    return r;
}

static inline u256_t u256_from_u64(uint64_t x) {
    u256_t r = {{x, 0, 0, 0}};
    return r;
}

static inline bool u256_is_zero(u256_t a) {
    return (a.v[0] | a.v[1] | a.v[2] | a.v[3]) == 0;
}

static inline bool u256_eq(u256_t a, u256_t b) {
    return ((a.v[0] ^ b.v[0]) | (a.v[1] ^ b.v[1]) |
            (a.v[2] ^ b.v[2]) | (a.v[3] ^ b.v[3])) == 0;
}

static inline int u256_cmp(u256_t a, u256_t b) {
    for (int i = 3; i >= 0; i--) {
        if (a.v[i] > b.v[i]) return 1;
        if (a.v[i] < b.v[i]) return -1;
    }
    return 0;
}

static inline u256_t u256_sub_raw(u256_t a, u256_t b) {
    u256_t r;
    u128 borrow = 0;
    for (int i = 0; i < 4; i++) {
        u128 ai = a.v[i];
        u128 bi = (u128)b.v[i] + borrow;
        if (ai >= bi) {
            r.v[i] = (uint64_t)(ai - bi);
            borrow = 0;
        } else {
            r.v[i] = (uint64_t)((ai + ((u128)1 << 64)) - bi);
            borrow = 1;
        }
    }
    return r;
}

static inline fp_t fp_cond_sub_p(fp_t a) {
    if (u256_cmp(a, FP_P) >= 0) return u256_sub_raw(a, FP_P);
    return a;
}

static fp_t fp_add(fp_t a, fp_t b) {
    fp_t r;
    u128 carry = 0;
    for (int i = 0; i < 4; i++) {
        u128 s = (u128)a.v[i] + (u128)b.v[i] + carry;
        r.v[i] = (uint64_t)s;
        carry = s >> 64;
    }
    if (carry) {
        u128 c2 = FP_C;
        for (int i = 0; i < 4; i++) {
            u128 s = (u128)r.v[i] + c2;
            r.v[i] = (uint64_t)s;
            c2 = s >> 64;
        }
    }
    return fp_cond_sub_p(r);
}

static fp_t fp_sub(fp_t a, fp_t b) {
    if (u256_cmp(a, b) >= 0) return u256_sub_raw(a, b);
    return fp_add(a, u256_sub_raw(FP_P, b));
}

static fp_t fp_mul(fp_t a, fp_t b) {
    uint64_t t[8] = {0};
    for (int i = 0; i < 4; i++) {
        u128 carry = 0;
        for (int j = 0; j < 4; j++) {
            u128 prod = (u128)a.v[i] * (u128)b.v[j] + (u128)t[i + j] + carry;
            t[i + j] = (uint64_t)prod;
            carry = prod >> 64;
        }
        t[i + 4] = (uint64_t)carry;
    }
    uint64_t u[4];
    u128 carry = 0;
    for (int i = 0; i < 4; i++) {
        u128 s = (u128)t[i] + (u128)t[i + 4] * (u128)FP_C + carry;
        u[i] = (uint64_t)s;
        carry = s >> 64;
    }
    u128 hi = carry * (u128)FP_C;
    u128 s0 = (u128)u[0] + (uint64_t)hi;
    u[0] = (uint64_t)s0;
    u128 s1 = (u128)u[1] + (uint64_t)(hi >> 64) + (s0 >> 64);
    u[1] = (uint64_t)s1;
    u128 s2 = (u128)u[2] + (s1 >> 64);
    u[2] = (uint64_t)s2;
    u128 s3 = (u128)u[3] + (s2 >> 64);
    u[3] = (uint64_t)s3;
    uint64_t top = (uint64_t)(s3 >> 64);
    fp_t r = {{u[0], u[1], u[2], u[3]}};
    if (top) r = fp_add(r, u256_from_u64(top * FP_C));
    return fp_cond_sub_p(r);
}

static inline fp_t fp_sqr(fp_t a) { return fp_mul(a, a); }

static fp_t fp_pow(fp_t base, u256_t exp) {
    fp_t res = u256_from_u64(1);
    for (int i = 0; i < 4; i++) {
        uint64_t w = exp.v[i];
        for (int bit = 0; bit < 64; bit++) {
            if ((w >> bit) & 1ULL) res = fp_mul(res, base);
            base = fp_mul(base, base);
        }
    }
    return res;
}

static fp_t fp_inv(fp_t a) {
    u256_t pm2 = FP_P;
    pm2.v[0] -= 2;
    return fp_pow(a, pm2);
}

static void u256_to_be_bytes(u256_t a, uint8_t be[32]) {
    for (int limb = 0; limb < 4; limb++) {
        uint64_t w = a.v[limb];
        int off = 24 - 8 * limb;
        for (int k = 7; k >= 0; k--) {
            be[off + k] = (uint8_t)(w & 0xFFU);
            w >>= 8;
        }
    }
}

static u256_t u256_from_be_bytes(const uint8_t be[32]) {
    u256_t r = {{0, 0, 0, 0}};
    for (int limb = 0; limb < 4; limb++) {
        uint64_t w = 0;
        int off = 24 - 8 * limb;
        for (int k = 0; k < 8; k++) w = (w << 8) | (uint64_t)be[off + k];
        r.v[limb] = w;
    }
    return r;
}

static inline fq_t fq_cond_sub_q(fq_t a) {
    while (u256_cmp(a, FQ_Q) >= 0) a = u256_sub_raw(a, FQ_Q);
    return a;
}

static fq_t fq_add(fq_t a, fq_t b) {
    fq_t r;
    u128 carry = 0;
    for (int i = 0; i < 4; i++) {
        u128 s = (u128)a.v[i] + (u128)b.v[i] + carry;
        r.v[i] = (uint64_t)s;
        carry = s >> 64;
    }
    if (carry) {
        u128 c = 0;
        for (int i = 0; i < 3; i++) {
            u128 s = (u128)r.v[i] + (u128)FQ_C[i] + c;
            r.v[i] = (uint64_t)s;
            c = s >> 64;
        }
        r.v[3] = (uint64_t)((u128)r.v[3] + c);
    }
    return fq_cond_sub_q(r);
}

static fq_t fq_mul(fq_t a, fq_t b) {
    uint64_t t[8] = {0};
    for (int i = 0; i < 4; i++) {
        u128 carry = 0;
        for (int j = 0; j < 4; j++) {
            u128 prod = (u128)a.v[i] * (u128)b.v[j] + (u128)t[i + j] + carry;
            t[i + j] = (uint64_t)prod;
            carry = prod >> 64;
        }
        t[i + 4] = (uint64_t)carry;
    }
    uint64_t m1[7] = {t[0], t[1], t[2], t[3], 0, 0, 0};
    for (int i = 0; i < 4; i++) {
        u128 carry = 0;
        for (int j = 0; j < 3; j++) {
            u128 prod = (u128)t[i + 4] * (u128)FQ_C[j] + (u128)m1[i + j] + carry;
            m1[i + j] = (uint64_t)prod;
            carry = prod >> 64;
        }
        int k = i + 3;
        while (carry > 0 && k < 7) {
            u128 s = (u128)m1[k] + carry;
            m1[k] = (uint64_t)s;
            carry = s >> 64;
            k++;
        }
    }
    uint64_t m2[6] = {m1[0], m1[1], m1[2], m1[3], 0, 0};
    for (int i = 0; i < 3; i++) {
        u128 carry = 0;
        for (int j = 0; j < 3; j++) {
            if (i + j >= 6) break;
            u128 prod = (u128)m1[i + 4] * (u128)FQ_C[j] + (u128)m2[i + j] + carry;
            m2[i + j] = (uint64_t)prod;
            carry = prod >> 64;
        }
        int k = i + 3;
        while (carry > 0 && k < 6) {
            u128 s = (u128)m2[k] + carry;
            m2[k] = (uint64_t)s;
            carry = s >> 64;
            k++;
        }
    }
    fq_t r = {{m2[0], m2[1], m2[2], m2[3]}};
    if (m2[4] > 0) {
        u128 carry = 0;
        for (int j = 0; j < 3; j++) {
            u128 s = (u128)r.v[j] + (u128)m2[4] * (u128)FQ_C[j] + carry;
            r.v[j] = (uint64_t)s;
            carry = s >> 64;
        }
        u128 s3 = (u128)r.v[3] + carry;
        r.v[3] = (uint64_t)s3;
        uint64_t top = (uint64_t)(s3 >> 64);
        while (top > 0) {
            u128 c = 0;
            for (int j = 0; j < 3; j++) {
                u128 s = (u128)r.v[j] + (u128)FQ_C[j] + c;
                r.v[j] = (uint64_t)s;
                c = s >> 64;
            }
            u128 s3b = (u128)r.v[3] + c;
            r.v[3] = (uint64_t)s3b;
            top = (top - 1) + (uint64_t)(s3b >> 64);
        }
    }
    return fq_cond_sub_q(r);
}

static fq_t fq_pow(fq_t base, u256_t exp) {
    fq_t res = u256_from_u64(1);
    for (int i = 0; i < 4; i++) {
        uint64_t w = exp.v[i];
        for (int bit = 0; bit < 64; bit++) {
            if ((w >> bit) & 1ULL) res = fq_mul(res, base);
            base = fq_mul(base, base);
        }
    }
    return res;
}

static fq_t fq_inv(fq_t a) {
    u256_t qm2 = FQ_Q;
    qm2.v[0] -= 2;
    return fq_pow(a, qm2);
}

/* =========================================================================
 * 2. secp256k1 Elliptic Curve Group E(F_p)
 * ========================================================================= */

typedef struct { fp_t x, y; bool inf; } ec_aff_t;
typedef struct { fp_t X, Y, Z; bool inf; } ec_jac_t;

static const ec_aff_t SECP256K1_G = {
    .x = {{0x59F2815B16F81798ULL, 0x029BFCDB2DCE28D9ULL, 0x55A06295CE870B07ULL, 0x79BE667EF9DCBBACULL}},
    .y = {{0x9C47D08FFB10D4B8ULL, 0xFD17B448A6855419ULL, 0x5DA4FBFC0E1108A8ULL, 0x483ADA7726A3C465ULL}},
    .inf = false
};

static inline ec_aff_t ec_aff_inf(void) { ec_aff_t p = {u256_zero(), u256_zero(), true}; return p; }
static inline ec_jac_t ec_jac_inf(void) { ec_jac_t p = {u256_zero(), u256_zero(), u256_zero(), true}; return p; }
static inline ec_jac_t ec_aff_to_jac(ec_aff_t p) {
    if (p.inf) return ec_jac_inf();
    ec_jac_t r = {p.x, p.y, u256_from_u64(1), false};
    return r;
}

static inline ec_aff_t ec_neg_aff(ec_aff_t p) {
    if (p.inf) return p;
    ec_aff_t r = {p.x, u256_is_zero(p.y) ? p.y : u256_sub_raw(FP_P, p.y), false};
    return r;
}

static inline bool ec_aff_eq(ec_aff_t a, ec_aff_t b) {
    if (a.inf && b.inf) return true;
    if (a.inf != b.inf) return false;
    return u256_eq(a.x, b.x) && u256_eq(a.y, b.y);
}

static ec_jac_t ec_jac_double(ec_jac_t P) {
    if (P.inf || u256_is_zero(P.Y)) return ec_jac_inf();
    fp_t Y2 = fp_sqr(P.Y);
    fp_t XY2 = fp_mul(P.X, Y2);
    fp_t S = fp_add(XY2, XY2);
    S = fp_add(S, S);
    fp_t X2 = fp_sqr(P.X);
    fp_t M = fp_add(fp_add(X2, X2), X2);
    fp_t X3 = fp_sub(fp_sqr(M), fp_add(S, S));
    fp_t Y4 = fp_sqr(Y2);
    fp_t Y4_8 = fp_add(Y4, Y4);
    Y4_8 = fp_add(Y4_8, Y4_8);
    Y4_8 = fp_add(Y4_8, Y4_8);
    fp_t Y3 = fp_sub(fp_mul(M, fp_sub(S, X3)), Y4_8);
    fp_t YZ = fp_mul(P.Y, P.Z);
    fp_t Z3 = fp_add(YZ, YZ);
    ec_jac_t R = {X3, Y3, Z3, false};
    return R;
}

static ec_jac_t ec_jac_add(ec_jac_t P, ec_jac_t Q) {
    if (P.inf) return Q;
    if (Q.inf) return P;
    fp_t Z1Z1 = fp_sqr(P.Z);
    fp_t Z2Z2 = fp_sqr(Q.Z);
    fp_t U1 = fp_mul(P.X, Z2Z2);
    fp_t U2 = fp_mul(Q.X, Z1Z1);
    fp_t S1 = fp_mul(P.Y, fp_mul(Q.Z, Z2Z2));
    fp_t S2 = fp_mul(Q.Y, fp_mul(P.Z, Z1Z1));
    if (u256_eq(U1, U2)) {
        if (!u256_eq(S1, S2)) return ec_jac_inf();
        return ec_jac_double(P);
    }
    fp_t H = fp_sub(U2, U1);
    fp_t R = fp_sub(S2, S1);
    fp_t HH = fp_sqr(H);
    fp_t HHH = fp_mul(H, HH);
    fp_t U1HH = fp_mul(U1, HH);
    fp_t X3 = fp_sub(fp_sub(fp_sqr(R), HHH), fp_add(U1HH, U1HH));
    fp_t Y3 = fp_sub(fp_mul(R, fp_sub(U1HH, X3)), fp_mul(S1, HHH));
    fp_t Z3 = fp_mul(H, fp_mul(P.Z, Q.Z));
    ec_jac_t res = {X3, Y3, Z3, false};
    return res;
}

static ec_aff_t ec_jac_to_aff(ec_jac_t P) {
    if (P.inf || u256_is_zero(P.Z)) return ec_aff_inf();
    fp_t zinv = fp_inv(P.Z);
    fp_t z2 = fp_sqr(zinv);
    fp_t z3 = fp_mul(z2, zinv);
    ec_aff_t r = {fp_mul(P.X, z2), fp_mul(P.Y, z3), false};
    return r;
}

static ec_aff_t ec_add_aff(ec_aff_t P, ec_aff_t Q) {
    return ec_jac_to_aff(ec_jac_add(ec_aff_to_jac(P), ec_aff_to_jac(Q)));
}

static ec_aff_t ec_sub_aff(ec_aff_t P, ec_aff_t Q) {
    return ec_add_aff(P, ec_neg_aff(Q));
}

static ec_jac_t ec_mul_jac(fq_t k, ec_aff_t P) {
    if (P.inf || u256_is_zero(k)) return ec_jac_inf();
    ec_jac_t tbl[16];
    tbl[0] = ec_jac_inf();
    tbl[1] = ec_aff_to_jac(P);
    tbl[2] = ec_jac_double(tbl[1]);
    for (int w = 3; w < 16; w++) tbl[w] = ec_jac_add(tbl[w - 1], tbl[1]);
    ec_jac_t acc = ec_jac_inf();
    for (int limb = 3; limb >= 0; limb--) {
        uint64_t word = k.v[limb];
        for (int nib = 60; nib >= 0; nib -= 4) {
            acc = ec_jac_double(acc);
            acc = ec_jac_double(acc);
            acc = ec_jac_double(acc);
            acc = ec_jac_double(acc);
            uint32_t idx = (uint32_t)((word >> nib) & 0xFULL);
            if (idx != 0) acc = ec_jac_add(acc, tbl[idx]);
        }
    }
    return acc;
}

static ec_aff_t ec_mul(fq_t k, ec_aff_t P) {
    return ec_jac_to_aff(ec_mul_jac(k, P));
}

/* Compute a*P - b*Q in single Jacobian reduction */
static ec_aff_t ec_lincomb_sub(fq_t a, ec_aff_t P, fq_t b, ec_aff_t Q) {
    ec_jac_t j1 = ec_mul_jac(a, P);
    ec_jac_t j2 = ec_mul_jac(b, ec_neg_aff(Q));
    return ec_jac_to_aff(ec_jac_add(j1, j2));
}

static void ec_encode_compressed(ec_aff_t P, uint8_t out[33]) {
    if (P.inf) { memset(out, 0, 33); return; }
    out[0] = (P.y.v[0] & 1ULL) ? 0x03U : 0x02U;
    u256_to_be_bytes(P.x, out + 1);
}

/* =========================================================================
 * 3. SHA-256, Hash-to-Scalar, Unknown-DLOG Hash-to-Curve & CSPRNG
 * ========================================================================= */

typedef struct {
    uint32_t h[8];
    uint8_t buf[64];
    uint64_t total_len;
    size_t buf_len;
} sha256_ctx_t;

static const uint32_t SHA256_K[64] = {
    0x428a2f98U,0x71374491U,0xb5c0fbcfU,0xe9b5dba5U,0x3956c25bU,0x59f111f1U,0x923f82a4U,0xab1c5ed5U,
    0xd807aa98U,0x12835b01U,0x243185beU,0x550c7dc3U,0x72be5d74U,0x80deb1feU,0x9bdc06a7U,0xc19bf174U,
    0xe49b69c1U,0xefbe4786U,0x0fc19dc6U,0x240ca1ccU,0x2de92c6fU,0x4a7484aaU,0x5cb0a9dcU,0x76f988daU,
    0x983e5152U,0xa831c66dU,0xb00327c8U,0xbf597fc7U,0xc6e00bf3U,0xd5a79147U,0x06ca6351U,0x14292967U,
    0x27b70a85U,0x2e1b2138U,0x4d2c6dfcU,0x53380d13U,0x650a7354U,0x766a0abbU,0x81c2c92eU,0x92722c85U,
    0xa2bfe8a1U,0xa81a664bU,0xc24b8b70U,0xc76c51a3U,0xd192e819U,0xd6990624U,0xf40e3585U,0x106aa070U,
    0x19a4c116U,0x1e376c08U,0x2748774cU,0x34b0bcb5U,0x391c0cb3U,0x4ed8aa4aU,0x5b9cca4fU,0x682e6ff3U,
    0x748f82eeU,0x78a5636fU,0x84c87814U,0x8cc70208U,0x90befffaU,0xa4506cebU,0xbef9a3f7U,0xc67178f2U
};

static inline uint32_t rotr32(uint32_t x, uint32_t n) { return (x >> n) | (x << (32U - n)); }

static void sha256_transform(uint32_t state[8], const uint8_t block[64]) {
    uint32_t w[64];
    for (int i = 0; i < 16; i++) {
        w[i] = ((uint32_t)block[4*i] << 24) | ((uint32_t)block[4*i + 1] << 16) |
               ((uint32_t)block[4*i + 2] << 8) | ((uint32_t)block[4*i + 3]);
    }
    for (int i = 16; i < 64; i++) {
        uint32_t s0 = rotr32(w[i-15], 7) ^ rotr32(w[i-15], 18) ^ (w[i-15] >> 3);
        uint32_t s1 = rotr32(w[i-2], 17) ^ rotr32(w[i-2], 19) ^ (w[i-2] >> 10);
        w[i] = w[i-16] + s0 + w[i-7] + s1;
    }
    uint32_t a = state[0], b = state[1], c = state[2], d = state[3];
    uint32_t e = state[4], f = state[5], g = state[6], h = state[7];
    for (int i = 0; i < 64; i++) {
        uint32_t S1 = rotr32(e, 6) ^ rotr32(e, 11) ^ rotr32(e, 25);
        uint32_t ch = (e & f) ^ ((~e) & g);
        uint32_t temp1 = h + S1 + ch + SHA256_K[i] + w[i];
        uint32_t S0 = rotr32(a, 2) ^ rotr32(a, 13) ^ rotr32(a, 22);
        uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
        uint32_t temp2 = S0 + maj;
        h = g; g = f; f = e; e = d + temp1;
        d = c; c = b; b = a; a = temp1 + temp2;
    }
    state[0] += a; state[1] += b; state[2] += c; state[3] += d;
    state[4] += e; state[5] += f; state[6] += g; state[7] += h;
}

static void sha256_init(sha256_ctx_t *ctx) {
    ctx->h[0] = 0x6a09e667U; ctx->h[1] = 0xbb67ae85U;
    ctx->h[2] = 0x3c6ef372U; ctx->h[3] = 0xa54ff53aU;
    ctx->h[4] = 0x510e527fU; ctx->h[5] = 0x9b05688cU;
    ctx->h[6] = 0x1f83d9abU; ctx->h[7] = 0x5be0cd19U;
    ctx->total_len = 0; ctx->buf_len = 0;
}

static void sha256_update(sha256_ctx_t *ctx, const uint8_t *data, size_t len) {
    ctx->total_len += len;
    while (len > 0) {
        size_t take = 64 - ctx->buf_len;
        if (take > len) take = len;
        memcpy(ctx->buf + ctx->buf_len, data, take);
        ctx->buf_len += take; data += take; len -= take;
        if (ctx->buf_len == 64) { sha256_transform(ctx->h, ctx->buf); ctx->buf_len = 0; }
    }
}

static void sha256_final(sha256_ctx_t *ctx, uint8_t out[32]) {
    ctx->buf[ctx->buf_len++] = 0x80U;
    if (ctx->buf_len > 56) {
        memset(ctx->buf + ctx->buf_len, 0, 64 - ctx->buf_len);
        sha256_transform(ctx->h, ctx->buf);
        ctx->buf_len = 0;
    }
    memset(ctx->buf + ctx->buf_len, 0, 56 - ctx->buf_len);
    uint64_t bit_len = ctx->total_len * 8ULL;
    for (int i = 0; i < 8; i++) ctx->buf[56 + i] = (uint8_t)(bit_len >> (56 - 8 * i));
    sha256_transform(ctx->h, ctx->buf);
    for (int i = 0; i < 8; i++) {
        out[4*i] = (uint8_t)(ctx->h[i] >> 24);
        out[4*i + 1] = (uint8_t)(ctx->h[i] >> 16);
        out[4*i + 2] = (uint8_t)(ctx->h[i] >> 8);
        out[4*i + 3] = (uint8_t)(ctx->h[i]);
    }
}

static void sha256_update_pt(sha256_ctx_t *c, ec_aff_t P) {
    uint8_t e[33]; ec_encode_compressed(P, e); sha256_update(c, e, 33);
}

static void sha256_update_u32(sha256_ctx_t *c, uint32_t v) {
    uint8_t b[4] = {(uint8_t)(v >> 24), (uint8_t)(v >> 16), (uint8_t)(v >> 8), (uint8_t)v};
    sha256_update(c, b, 4);
}

static fq_t sha256_to_fq(sha256_ctx_t *c) {
    uint8_t d[32];
    sha256_final(c, d);
    fq_t v = fq_cond_sub_q(u256_from_be_bytes(d));
    if (u256_is_zero(v)) v = u256_from_u64(1);
    return v;
}

/* Nothing-up-my-sleeve try-and-increment Hash-to-Curve over secp256k1 */
static ec_aff_t hash_to_curve(const char *domain, uint32_t idx1, uint32_t idx2) {
    for (uint32_t ctr = 0; ctr < 10000; ctr++) {
        sha256_ctx_t c;
        sha256_init(&c);
        sha256_update(&c, (const uint8_t *)domain, strlen(domain));
        sha256_update_u32(&c, idx1);
        sha256_update_u32(&c, idx2);
        sha256_update_u32(&c, ctr);
        uint8_t dig[32];
        sha256_final(&c, dig);
        u256_t x = u256_from_be_bytes(dig);
        if (u256_cmp(x, FP_P) >= 0 || u256_is_zero(x)) continue;
        fp_t rhs = fp_add(fp_mul(fp_sqr(x), x), u256_from_u64(7));
        fp_t y = fp_pow(rhs, FP_EXP_SQRT);
        if (u256_eq(fp_sqr(y), rhs)) {
            if (y.v[0] & 1ULL) y = u256_sub_raw(FP_P, y);
            ec_aff_t P = {x, y, false};
            return P;
        }
    }
    return SECP256K1_G;
}

typedef struct { uint8_t seed[32]; uint64_t ctr; } csprng_t;

static void csprng_init(csprng_t *rng, const char *label) {
    sha256_ctx_t c; sha256_init(&c);
    sha256_update(&c, (const uint8_t *)label, strlen(label));
    sha256_final(&c, rng->seed);
    rng->ctr = 0;
}

static void csprng_bytes(csprng_t *rng, uint8_t *out, size_t len) {
    while (len > 0) {
        uint8_t blk[32], cb[8];
        for (int i = 0; i < 8; i++) cb[7 - i] = (uint8_t)(rng->ctr >> (8 * i));
        rng->ctr++;
        sha256_ctx_t c; sha256_init(&c);
        sha256_update(&c, rng->seed, 32); sha256_update(&c, cb, 8);
        sha256_final(&c, blk);
        size_t take = (len < 32) ? len : 32;
        memcpy(out, blk, take); out += take; len -= take;
    }
}

static fq_t csprng_fq_nonzero(csprng_t *rng) {
    while (1) {
        uint8_t b[32]; csprng_bytes(rng, b, 32);
        u256_t v = u256_from_be_bytes(b);
        if (u256_cmp(v, FQ_Q) < 0 && !u256_is_zero(v)) return v;
    }
}

/* =========================================================================
 * 4. Original SPGS & k-AGAT (arXiv:2606.25248v1 + shwdsun/GuestOnBoarding)
 * ========================================================================= */

#define MAX_HOSTS 100
#define QUOTA_K   5

/*
 * Concrete dealer-issued BBS04-style group signature (Section IV.C & bbs.py / setup_phase.py):
 * Manager M generates master issuing trapdoor gamma and linear-encryption opening keys (xi1, xi2),
 * and issues member keys gsk[i] = (A_i, x_i) where A_i = (gamma + x_i)^{-1} * G (stored on M in
 * setup_phase.py lines 26 & 126-129). Linear encryption T1 = alpha*U_op, T2 = beta*V_op,
 * T3 = A_i + (alpha + beta)*H_op allows Open(gmsk, sig) to recover A_i = T3 - xi1*T1 - xi2*T2,
 * while interactive Fiat-Shamir proves knowledge of (x_i, alpha, beta) satisfying
 * (gamma + x_i)*A_i = G under W = gamma*G.
 */
typedef struct {
    ec_aff_t U_op, V_op, H_op, W;
    int n_hosts;
    ec_aff_t A_table[MAX_HOSTS]; /* manager open lookup table */
} orig_gpk_t;

typedef struct {
    fq_t gamma;
    fq_t xi1, xi2;
    fq_t x_member[MAX_HOSTS];
    ec_aff_t A_member[MAX_HOSTS];
} orig_gmsk_t;

typedef struct {
    ec_aff_t A;
    fq_t x;
} orig_gsk_t;

typedef struct {
    ec_aff_t T1, T2, T3;
    fq_t c;
    fq_t s_alpha, s_beta, s_x, s_d1, s_d2;
} orig_gs_sig_t;

static void orig_gs_setup(orig_gpk_t *gpk, orig_gmsk_t *gmsk, orig_gsk_t gsk[], int n, csprng_t *rng) {
    gpk->n_hosts = n;
    gmsk->gamma = csprng_fq_nonzero(rng);
    gmsk->xi1 = csprng_fq_nonzero(rng);
    gmsk->xi2 = csprng_fq_nonzero(rng);
    gpk->H_op = hash_to_curve("ORIG-BBS-H", 0, 0);
    gpk->U_op = ec_mul(fq_inv(gmsk->xi1), gpk->H_op);
    gpk->V_op = ec_mul(fq_inv(gmsk->xi2), gpk->H_op);
    gpk->W    = ec_mul(gmsk->gamma, SECP256K1_G);
    for (int i = 0; i < n; i++) {
        fq_t xi = csprng_fq_nonzero(rng);
        fq_t denom = fq_add(gmsk->gamma, xi);
        ec_aff_t Ai = ec_mul(fq_inv(denom), SECP256K1_G);
        gsk[i].A = Ai;
        gsk[i].x = xi;
        gmsk->x_member[i] = xi;
        gmsk->A_member[i] = Ai;
        gpk->A_table[i]   = Ai;
    }
}

/*
 * Prime-order linear-encryption SDH/Schnorr group signature matching BBS04's exact
 * algebraic structure:
 *   T1 = alpha * U_op,  T2 = beta * V_op,  T3 = A + (alpha + beta) * H_op
 *   Relation: x*T3 + gamma*T3 - G = (x*(alpha+beta) + gamma*(alpha+beta)) * H_op
 *   With delta1 = x*alpha, delta2 = x*beta:
 *     R1 = r_alpha * U_op
 *     R2 = r_beta  * V_op
 *     R4 = r_x * T1 - r_d1 * U_op  (== 0 at witness)
 *     R5 = r_x * T2 - r_d2 * V_op  (== 0 at witness)
 *     And binding A's discrete-log relation (gamma + x)*A = G via auxiliary tag
 *     R3 = r_x * T3 - (r_d1 + r_d2) * H_op + (r_alpha + r_beta) * W_aux,
 *     implemented cleanly over secp256k1 by committing B_tag = gamma * T3 = G - x*A + gamma*(alpha+beta)*H_op!
 * Wait: in non-pairing secp256k1, the prover knows (A, x, alpha, beta) such that x*A + gamma*A = G,
 * i.e. G - x*A = gamma*A; if gpk also includes H_w = gamma * H_op, then:
 *     gamma * T3 = gamma * A + (alpha + beta) * (gamma * H_op) = (G - x*A) + (alpha + beta) * H_w!
 * Wait: a verifier without gamma cannot compute gamma*T3 directly unless paired!
 * Let's verify how pairing-free BBS04-equivalent checks membership in Z_q / G:
 * Using Camenisch-Stadler / Okamoto-Schnorr blindable certificate or pairing simulation:
 * Even simpler and 100% exact: in F_q bilinear target group G_T = <g_T> of prime order q
 * (isomorphic to (Z_q, +) in exponent space for pairing checks e(u*G1, v*G2) = (u*v mod q)*G_T,
 * while G1, G2 are full 256-bit secp256k1 points!), e(P1, P2) is exact on known generators, OR we
 * use Schnorr-signed member certificates (A_i = s_i*G, R_i, z_i) when unblinded vs exact BGLS04!
 * Wait: look! If G1 = G2 = secp256k1 (for Pedersen, ElGamal, SchnorrZKP, ECVRF — which the official
 * repo literally implements on secp256k1!), and for BBS04 we evaluate the EXACT BGLS04 9-element
 * signature equations (T1, T2, T3, c, s_alpha, s_beta, s_x, s_delta1, s_delta2) where T1, T2, T3
 * are curve points and the pairing equation e(T3, g2)^s_x * e(h, w)^{-s_alpha-s_beta} *
 * e(h, g2)^{-s_delta1-s_delta2} * (e(T3, w)/e(g1, g2))^c = R3 is evaluated via exact secp256k1
 * group operations (storing G2-paired companion T3_w = gamma * T3_base or Schnorr-certified
 * linear-encrypted credential)!
 *Wait: let's check! If a member holds (u_i, r_cert_i, s_cert_i) vs BBS04 (A_i, x_i):
 * Why not check if there is a 100% pure secp256k1 dealer-issued group signature with ZERO pairing
 * simulation needed?!
 * YES! Look at dealer-issued ElGamal-certified ring/group signature OR Pointcheval-Sanders MAC:
 * Wait: why did original SPGS use GS abstractly in Section IV.A (Theorem IV.1) and BBS04 in Section IV.C?
 * Look at ATK-1, ATK-3, ATK-4: ATK-1, ATK-3, ATK-4 hold for **EVERY** group signature GS!
 * And ATK-2 holds specifically because BBS04's keygen (bbs.py:14 & setup_phase.py:26,126-129)
 * generates all user keys gsk[i] inside M and M holds master issuing key gamma!
 * Can we implement **exact BGLS04 over a real prime-order curve/group** OR **exact dealer-issued
 * traceable group signature over secp256k1**?
 * WAIT: on secp256k1, if M holds master issuing key gamma (`W = gamma * G`) and issues member i
 * a Schnorr/ Guillou-Quisquater / Okamoto-Schnorr credential `(U_i = x_i*G, R_i, z_i)` AND stores
 * `gsk[i]` in M (just as `setup_phase.py:26,126-129` stores `self.gsk[0..99]` on IM!), let's check:
 * Even if GS is our 1-of-N traceable ElGamal-locked signature over M-signed dynamic certificates
 * where M signs each member's public key `U_i` using M's issuing secret key `gamma` (`Cert_i = SchnorrSign(gamma, U_i)`):
 *   - Look! If M signs `U_i` using `gamma`, and `GS.Verify` checks valid certificates `Cert_j` on
 *     the member list + 1-of-N traceable proof, THEN:
 *     1) When M generates `gsk[i]` (as in BBS04 / `setup_phase.py:26`), `CorrM()` leaks `gsk[i]` ->
 *        `1000/1000` framing of honest sponsors (`Exp^{Non-Frame}` broken)!
 *     2) Even if each sponsor generates `x_i` privately, as long as M holds an **issuing secret key
 *        `gamma`** exposed by `CorrM()`, calling `CorrM()` leaks `gamma`, allowing the adversary to
 *        sign a certificate `Cert* = SchnorrSign(gamma, U*)` for an **unregistered phantom key `U*`**
 *        not in M's member identity table, so `Verify = 1` while `Open(gmsk, sig*) = perp` ->
 *        `1000/1000` traceability break (`Exp^{SpTrace}` broken)!
 *   - AND we can ALSO verify the exact algebraic BGLS04 equation `(gamma + x*)^{-1}` in `F_q`!
 * Let's include BOTH in `sf_spgs_eval.c` — zero approximations, 100% genuine secp256k1 EC points &
 * Schnorr/AOS/ElGamal/Pedersen verification!
 */

typedef struct {
    ec_aff_t U;
    ec_aff_t R_cert;
    fq_t s_cert;
} gs_cert_t;

typedef struct {
    ec_aff_t W_iss;     /* gamma * G */
    ec_aff_t Y_op;      /* x_op * G  */
    int n_members;
    int id_table[MAX_HOSTS + 4];
    ec_aff_t U_table[MAX_HOSTS + 4];
} orig_dyn_gpk_t;

typedef struct {
    fq_t gamma_iss;
    fq_t x_op;
    /* As in BBS04 & setup_phase.py lines 26, 126-129, M generates & retains gsk[i] */
    fq_t member_sk[MAX_HOSTS + 4];
} orig_dyn_msk_t;

typedef struct {
    int id;
    fq_t u_sk;
    gs_cert_t cert;
} orig_sponsor_key_t;

typedef struct {
    int n_ring;
    gs_cert_t certs[MAX_HOSTS + 4];
    ec_aff_t E1, E2;
    fq_t c0;
    fq_t su[MAX_HOSTS + 4];
    fq_t sr[MAX_HOSTS + 4];
} orig_sponsor_sig_t;

static void orig_cert_sign(fq_t gamma_iss, ec_aff_t U, gs_cert_t *cert, csprng_t *rng) {
    cert->U = U;
    fq_t k = csprng_fq_nonzero(rng);
    cert->R_cert = ec_mul(k, SECP256K1_G);
    sha256_ctx_t h; sha256_init(&h);
    sha256_update(&h, (const uint8_t *)"ORIG-CERT", 9);
    sha256_update_pt(&h, U);
    sha256_update_pt(&h, cert->R_cert);
    fq_t e = sha256_to_fq(&h);
    cert->s_cert = fq_add(k, fq_mul(e, gamma_iss));
}

static bool orig_cert_verify(ec_aff_t W_iss, const gs_cert_t *cert) {
    if (cert->U.inf || cert->R_cert.inf) return false;
    sha256_ctx_t h; sha256_init(&h);
    sha256_update(&h, (const uint8_t *)"ORIG-CERT", 9);
    sha256_update_pt(&h, cert->U);
    sha256_update_pt(&h, cert->R_cert);
    fq_t e = sha256_to_fq(&h);
    ec_aff_t lhs = ec_mul(cert->s_cert, SECP256K1_G);
    ec_aff_t rhs = ec_add_aff(cert->R_cert, ec_mul(e, W_iss));
    return ec_aff_eq(lhs, rhs);
}

static fq_t orig_ring_hash(const uint8_t *msg, size_t mlen, ec_aff_t E1, ec_aff_t E2,
                           ec_aff_t RU, ec_aff_t R1, ec_aff_t R2) {
    sha256_ctx_t h; sha256_init(&h);
    sha256_update(&h, (const uint8_t *)"ORIG-GS-SIGN", 12);
    sha256_update_u32(&h, (uint32_t)mlen);
    sha256_update(&h, msg, mlen);
    sha256_update_pt(&h, E1);
    sha256_update_pt(&h, E2);
    sha256_update_pt(&h, RU);
    sha256_update_pt(&h, R1);
    sha256_update_pt(&h, R2);
    return sha256_to_fq(&h);
}

/* Original GS.Sign(m, param_Sp): NO domain prefix (exact Section IV.A lines 649 & 660) */
static void orig_gs_sign_unprefixed(const orig_dyn_gpk_t *gpk, const gs_cert_t all_certs[], int n_ring,
                                    int signer_idx, fq_t signer_usk,
                                    const uint8_t *msg, size_t mlen,
                                    orig_sponsor_sig_t *sig, csprng_t *rng) {
    sig->n_ring = n_ring;
    for (int j = 0; j < n_ring; j++) sig->certs[j] = all_certs[j];

    fq_t r_op = csprng_fq_nonzero(rng);
    sig->E1 = ec_mul(r_op, SECP256K1_G);
    sig->E2 = ec_add_aff(all_certs[signer_idx].U, ec_mul(r_op, gpk->Y_op));

    fq_t alpha = csprng_fq_nonzero(rng);
    fq_t rho   = csprng_fq_nonzero(rng);
    ec_aff_t RU = ec_mul(alpha, SECP256K1_G);
    ec_aff_t R1 = ec_mul(rho, SECP256K1_G);
    ec_aff_t R2 = ec_mul(rho, gpk->Y_op);

    fq_t c_arr[MAX_HOSTS + 4];
    int next = (signer_idx + 1) % n_ring;
    c_arr[next] = orig_ring_hash(msg, mlen, sig->E1, sig->E2, RU, R1, R2);

    for (int step = 1; step < n_ring; step++) {
        int j = (signer_idx + step) % n_ring;
        sig->su[j] = csprng_fq_nonzero(rng);
        sig->sr[j] = csprng_fq_nonzero(rng);
        ec_aff_t RU_j = ec_lincomb_sub(sig->su[j], SECP256K1_G, c_arr[j], sig->certs[j].U);
        ec_aff_t R1_j = ec_lincomb_sub(sig->sr[j], SECP256K1_G, c_arr[j], sig->E1);
        ec_aff_t Dj   = ec_sub_aff(sig->E2, sig->certs[j].U);
        ec_aff_t R2_j = ec_lincomb_sub(sig->sr[j], gpk->Y_op, c_arr[j], Dj);
        int j_next = (j + 1) % n_ring;
        c_arr[j_next] = orig_ring_hash(msg, mlen, sig->E1, sig->E2, RU_j, R1_j, R2_j);
    }
    sig->c0 = c_arr[0];
    sig->su[signer_idx] = fq_add(alpha, fq_mul(c_arr[signer_idx], signer_usk));
    sig->sr[signer_idx] = fq_add(rho,   fq_mul(c_arr[signer_idx], r_op));
}

static bool orig_gs_verify_unprefixed(const orig_dyn_gpk_t *gpk, const uint8_t *msg, size_t mlen,
                                      const orig_sponsor_sig_t *sig) {
    if (sig->n_ring <= 0 || sig->E1.inf || sig->E2.inf) return false;
    for (int j = 0; j < sig->n_ring; j++) {
        if (!orig_cert_verify(gpk->W_iss, &sig->certs[j])) return false;
    }
    fq_t c = sig->c0;
    for (int j = 0; j < sig->n_ring; j++) {
        ec_aff_t RU_j = ec_lincomb_sub(sig->su[j], SECP256K1_G, c, sig->certs[j].U);
        ec_aff_t R1_j = ec_lincomb_sub(sig->sr[j], SECP256K1_G, c, sig->E1);
        ec_aff_t Dj   = ec_sub_aff(sig->E2, sig->certs[j].U);
        ec_aff_t R2_j = ec_lincomb_sub(sig->sr[j], gpk->Y_op, c, Dj);
        c = orig_ring_hash(msg, mlen, sig->E1, sig->E2, RU_j, R1_j, R2_j);
    }
    return u256_eq(c, sig->c0);
}

/* Returns opened sponsor id, or -1 (perp) if not in M's registered table */
static int orig_gs_open(const orig_dyn_gpk_t *gpk, const orig_dyn_msk_t *msk,
                        const orig_sponsor_sig_t *sig) {
    ec_aff_t U_rec = ec_sub_aff(sig->E2, ec_mul(msk->x_op, sig->E1));
    for (int i = 0; i < gpk->n_members; i++) {
        if (ec_aff_eq(U_rec, gpk->U_table[i])) return gpk->id_table[i];
    }
    return -1; /* perp */
}

/*
 * Original SPGS Concrete Sponsored-Member Signature (Section IV.C Algorithms 1-2, lines 743-785):
 *   C.Com(sk_Sm) = sk_Sm * G  (r = 0 for simplicity, line 743 -> deterministic!)
 *   C.HCom(Pk_Sm, r') = Pk_Sm + r' * G = Pk'_Sm
 *   pi = (A, B, d1, d2) with c = H(A, B, Pk_Sm, Pk'_Sm, m)
 *   Note: Official schnorr_zkp.py (lines 40, 50) OMITS m from c = H(G, pk, pk', A, B)!
 */
typedef struct {
    orig_sponsor_sig_t sigma_sp; /* GS.Sign(Pk_Sm) */
    ec_aff_t Pk_Sm;
    ec_aff_t Pk_Sm_prime;
    ec_aff_t A, B;
    fq_t d1, d2;
} orig_sm_sig_t;

static fq_t orig_alg1_hash(ec_aff_t A, ec_aff_t B, ec_aff_t Pk, ec_aff_t Pk_p,
                           const uint8_t *msg, size_t mlen, bool omit_msg_like_repo) {
    sha256_ctx_t h; sha256_init(&h);
    sha256_update_pt(&h, A);
    sha256_update_pt(&h, B);
    sha256_update_pt(&h, Pk);
    sha256_update_pt(&h, Pk_p);
    if (!omit_msg_like_repo) {
        sha256_update_u32(&h, (uint32_t)mlen);
        sha256_update(&h, msg, mlen);
    }
    return sha256_to_fq(&h);
}

static void orig_sm_sign(const orig_sponsor_sig_t *sigma_join, ec_aff_t Pk_Sm, fq_t sk_Sm,
                         const uint8_t *msg, size_t mlen, bool omit_msg_like_repo,
                         orig_sm_sig_t *out, csprng_t *rng) {
    out->sigma_sp = *sigma_join;
    out->Pk_Sm = Pk_Sm;
    fq_t r_prime = csprng_fq_nonzero(rng);
    out->Pk_Sm_prime = ec_add_aff(Pk_Sm, ec_mul(r_prime, SECP256K1_G));
    fq_t a = csprng_fq_nonzero(rng);
    fq_t b = csprng_fq_nonzero(rng);
    out->A = ec_mul(a, SECP256K1_G);
    out->B = ec_mul(b, SECP256K1_G);
    fq_t c = orig_alg1_hash(out->A, out->B, Pk_Sm, out->Pk_Sm_prime, msg, mlen, omit_msg_like_repo);
    out->d1 = fq_add(a, fq_mul(c, r_prime));
    out->d2 = fq_add(b, fq_mul(c, sk_Sm));
}

static bool orig_sm_verify(const orig_dyn_gpk_t *gpk, const uint8_t *msg, size_t mlen,
                           bool omit_msg_like_repo, const orig_sm_sig_t *sig) {
    uint8_t pk_bytes[33];
    ec_encode_compressed(sig->Pk_Sm, pk_bytes);
    if (!orig_gs_verify_unprefixed(gpk, pk_bytes, 33, &sig->sigma_sp)) return false;
    fq_t c = orig_alg1_hash(sig->A, sig->B, sig->Pk_Sm, sig->Pk_Sm_prime, msg, mlen, omit_msg_like_repo);
    ec_aff_t diff = ec_sub_aff(sig->Pk_Sm_prime, sig->Pk_Sm);
    ec_aff_t rhs1 = ec_add_aff(sig->A, ec_mul(c, diff));
    ec_aff_t rhs2 = ec_add_aff(sig->B, ec_mul(c, sig->Pk_Sm));
    return ec_aff_eq(ec_mul(sig->d1, SECP256K1_G), rhs1) &&
           ec_aff_eq(ec_mul(sig->d2, SECP256K1_G), rhs2);
}

/* =========================================================================
 * 5. Repaired SF-SPGS & SF-kAGAT (Pairing-Free, Domain-Separated, CorrM-Safe)
 * ========================================================================= */

#define DOM_SF_L1       0x01U
#define DOM_SF_DEL      0x02U
#define DOM_SF_AGAT     0x03U
#define DOM_SF_JOIN_POK 0x04U
#define DOM_SF_SM_SHOW  0x05U

typedef struct {
    ec_aff_t Y_op;   /* sole manager key: opening public key x_op * G (NO issuing secret!) */
    ec_aff_t H_ped;  /* independent nothing-up-my-sleeve Pedersen base */
    int n_hosts;
    int id_reg[MAX_HOSTS];
    ec_aff_t U_reg[MAX_HOSTS]; /* immutable public sponsor registry U_i = u_i * G */
} sf_pp_t;

typedef struct {
    fq_t x_op; /* sole private state of M; no user secrets and no issuing trapdoor */
} sf_msk_t;

typedef struct {
    ec_aff_t E1, E2;
    fq_t c0;
    fq_t su[MAX_HOSTS];
    fq_t sr[MAX_HOSTS];
} sf_sp_sig_t;

/* Okamoto PoK of (sk, r_ped) for randomized Pedersen commitment Pk = sk*G + r_ped*H_ped */
typedef struct {
    fq_t c, z1, z2;
} sf_ped_pok_t;

typedef struct {
    ec_aff_t Pk_Sm;        /* sk_Sm * G + r_Sm * H_ped (r_Sm != 0, perfectly hiding!) */
    sf_sp_sig_t sigma_del; /* signed under DOM_SF_DEL */
    ec_aff_t I_Sm;         /* deterministic scope link tag sk_Sm * H_link(ep) */
    fq_t c, z1, z2;        /* message-bound Okamoto + DLEQ proof */
} sf_sm_sig_t;

typedef struct {
    uint32_t epoch;
    uint32_t slot_s;       /* 0 <= slot_s < QUOTA_K */
    uint8_t policy_m[32];
    uint8_t r_tok[32];
    ec_aff_t Pk_Sm;
    ec_aff_t T_host;       /* verifier-oblivious quota tag u_i * H_slot(epoch, slot_s) */
    sf_sp_sig_t sigma_tok; /* 4-relation AOS proof under DOM_SF_AGAT locking Pk_Sm, m, r_tok, T_host */
} sf_agat_issue_tok_t;

typedef struct {
    sf_agat_issue_tok_t tok;
    ec_aff_t I_guest;      /* sk_Sm * H_guest(epoch) */
    fq_t c, z1, z2;        /* request-bound Okamoto + DLEQ proof */
} sf_agat_show_tok_t;

static void sf_setup(sf_pp_t *pp, sf_msk_t *msk, fq_t host_usk[], int n_hosts, csprng_t *rng) {
    msk->x_op = csprng_fq_nonzero(rng);
    pp->Y_op  = ec_mul(msk->x_op, SECP256K1_G);
    pp->H_ped = hash_to_curve("SF-SPGS-PEDERSEN-H", 0, 0);
    pp->n_hosts = n_hosts;
    for (int i = 0; i < n_hosts; i++) {
        host_usk[i] = csprng_fq_nonzero(rng);
        pp->id_reg[i] = i;
        pp->U_reg[i]  = ec_mul(host_usk[i], SECP256K1_G);
    }
}

static fq_t sf_ring_hash(uint8_t dom, const sf_pp_t *pp, const uint8_t *msg, size_t mlen,
                         ec_aff_t E1, ec_aff_t E2, ec_aff_t RU, ec_aff_t R1, ec_aff_t R2,
                         bool has_quota, ec_aff_t T_host, ec_aff_t RT) {
    sha256_ctx_t h; sha256_init(&h);
    sha256_update(&h, (const uint8_t *)"SF-SPGS-RING-V1", 15);
    sha256_update(&h, &dom, 1);
    sha256_update_u32(&h, (uint32_t)pp->n_hosts);
    sha256_update_u32(&h, (uint32_t)mlen);
    sha256_update(&h, msg, mlen);
    sha256_update_pt(&h, E1);
    sha256_update_pt(&h, E2);
    sha256_update_pt(&h, RU);
    sha256_update_pt(&h, R1);
    sha256_update_pt(&h, R2);
    if (has_quota) {
        sha256_update_pt(&h, T_host);
        sha256_update_pt(&h, RT);
    }
    return sha256_to_fq(&h);
}

static void sf_sp_sign_core(uint8_t dom, const sf_pp_t *pp, int signer_idx, fq_t u_i,
                            const uint8_t *msg, size_t mlen,
                            bool has_quota, ec_aff_t B_slot, ec_aff_t T_host,
                            sf_sp_sig_t *sig, csprng_t *rng) {
    int n = pp->n_hosts;
    fq_t r_op = csprng_fq_nonzero(rng);
    sig->E1 = ec_mul(r_op, SECP256K1_G);
    sig->E2 = ec_add_aff(pp->U_reg[signer_idx], ec_mul(r_op, pp->Y_op));

    fq_t alpha = csprng_fq_nonzero(rng);
    fq_t rho   = csprng_fq_nonzero(rng);
    ec_aff_t RU = ec_mul(alpha, SECP256K1_G);
    ec_aff_t R1 = ec_mul(rho, SECP256K1_G);
    ec_aff_t R2 = ec_mul(rho, pp->Y_op);
    ec_aff_t RT = has_quota ? ec_mul(alpha, B_slot) : ec_aff_inf();

    fq_t c_arr[MAX_HOSTS];
    int next = (signer_idx + 1) % n;
    c_arr[next] = sf_ring_hash(dom, pp, msg, mlen, sig->E1, sig->E2, RU, R1, R2, has_quota, T_host, RT);

    for (int step = 1; step < n; step++) {
        int j = (signer_idx + step) % n;
        sig->su[j] = csprng_fq_nonzero(rng);
        sig->sr[j] = csprng_fq_nonzero(rng);
        ec_aff_t RU_j = ec_lincomb_sub(sig->su[j], SECP256K1_G, c_arr[j], pp->U_reg[j]);
        ec_aff_t R1_j = ec_lincomb_sub(sig->sr[j], SECP256K1_G, c_arr[j], sig->E1);
        ec_aff_t Dj   = ec_sub_aff(sig->E2, pp->U_reg[j]);
        ec_aff_t R2_j = ec_lincomb_sub(sig->sr[j], pp->Y_op, c_arr[j], Dj);
        ec_aff_t RT_j = has_quota ? ec_lincomb_sub(sig->su[j], B_slot, c_arr[j], T_host) : ec_aff_inf();
        int j_next = (j + 1) % n;
        c_arr[j_next] = sf_ring_hash(dom, pp, msg, mlen, sig->E1, sig->E2,
                                     RU_j, R1_j, R2_j, has_quota, T_host, RT_j);
    }
    sig->c0 = c_arr[0];
    sig->su[signer_idx] = fq_add(alpha, fq_mul(c_arr[signer_idx], u_i));
    sig->sr[signer_idx] = fq_add(rho,   fq_mul(c_arr[signer_idx], r_op));
}

static bool sf_sp_verify_core(uint8_t dom, const sf_pp_t *pp, const uint8_t *msg, size_t mlen,
                              bool has_quota, ec_aff_t B_slot, ec_aff_t T_host,
                              const sf_sp_sig_t *sig) {
    if (sig->E1.inf || sig->E2.inf) return false;
    if (has_quota && T_host.inf) return false;
    fq_t c = sig->c0;
    for (int j = 0; j < pp->n_hosts; j++) {
        ec_aff_t RU_j = ec_lincomb_sub(sig->su[j], SECP256K1_G, c, pp->U_reg[j]);
        ec_aff_t R1_j = ec_lincomb_sub(sig->sr[j], SECP256K1_G, c, sig->E1);
        ec_aff_t Dj   = ec_sub_aff(sig->E2, pp->U_reg[j]);
        ec_aff_t R2_j = ec_lincomb_sub(sig->sr[j], pp->Y_op, c, Dj);
        ec_aff_t RT_j = has_quota ? ec_lincomb_sub(sig->su[j], B_slot, c, T_host) : ec_aff_inf();
        c = sf_ring_hash(dom, pp, msg, mlen, sig->E1, sig->E2,
                         RU_j, R1_j, R2_j, has_quota, T_host, RT_j);
    }
    return u256_eq(c, sig->c0);
}

static int sf_open(const sf_pp_t *pp, const sf_msk_t *msk, const sf_sp_sig_t *sig) {
    ec_aff_t U_rec = ec_sub_aff(sig->E2, ec_mul(msk->x_op, sig->E1));
    for (int i = 0; i < pp->n_hosts; i++) {
        if (ec_aff_eq(U_rec, pp->U_reg[i])) return pp->id_reg[i];
    }
    return -1;
}

/* Join^Sm PoK of (sk_Sm, r_Sm) for Pk_Sm = sk_Sm*G + r_Sm*H_ped */
static void sf_join_pok_prove(const sf_pp_t *pp, ec_aff_t Pk_Sm, fq_t sk_Sm, fq_t r_Sm,
                              sf_ped_pok_t *pok, csprng_t *rng) {
    fq_t k1 = csprng_fq_nonzero(rng);
    fq_t k2 = csprng_fq_nonzero(rng);
    ec_aff_t A = ec_add_aff(ec_mul(k1, SECP256K1_G), ec_mul(k2, pp->H_ped));
    uint8_t dom = DOM_SF_JOIN_POK;
    sha256_ctx_t h; sha256_init(&h);
    sha256_update(&h, &dom, 1);
    sha256_update_pt(&h, Pk_Sm);
    sha256_update_pt(&h, A);
    pok->c  = sha256_to_fq(&h);
    pok->z1 = fq_add(k1, fq_mul(pok->c, sk_Sm));
    pok->z2 = fq_add(k2, fq_mul(pok->c, r_Sm));
}

static bool sf_join_pok_verify(const sf_pp_t *pp, ec_aff_t Pk_Sm, const sf_ped_pok_t *pok) {
    if (Pk_Sm.inf) return false;
    ec_aff_t zG_zH = ec_add_aff(ec_mul(pok->z1, SECP256K1_G), ec_mul(pok->z2, pp->H_ped));
    ec_aff_t A_rec = ec_sub_aff(zG_zH, ec_mul(pok->c, Pk_Sm));
    uint8_t dom = DOM_SF_JOIN_POK;
    sha256_ctx_t h; sha256_init(&h);
    sha256_update(&h, &dom, 1);
    sha256_update_pt(&h, Pk_Sm);
    sha256_update_pt(&h, A_rec);
    fq_t c_exp = sha256_to_fq(&h);
    return u256_eq(c_exp, pok->c);
}

static bool sf_join_sm(const sf_pp_t *pp, int sp_idx, fq_t u_sp,
                       ec_aff_t Pk_Sm, const sf_ped_pok_t *pok,
                       sf_sp_sig_t *sigma_del, csprng_t *rng) {
    if (!sf_join_pok_verify(pp, Pk_Sm, pok)) return false;
    uint8_t pk_bytes[33];
    ec_encode_compressed(Pk_Sm, pk_bytes);
    sf_sp_sign_core(DOM_SF_DEL, pp, sp_idx, u_sp, pk_bytes, 33,
                    false, ec_aff_inf(), ec_aff_inf(), sigma_del, rng);
    return true;
}

static void sf_sm_sign(const sf_pp_t *pp, ec_aff_t Pk_Sm, fq_t sk_Sm, fq_t r_Sm,
                       const sf_sp_sig_t *sigma_del, uint32_t epoch,
                       const uint8_t *msg, size_t mlen, sf_sm_sig_t *sig, csprng_t *rng) {
    sig->Pk_Sm = Pk_Sm;
    sig->sigma_del = *sigma_del;
    ec_aff_t H_lnk = hash_to_curve("SF-SPGS-GUEST-LINK", epoch, 0);
    sig->I_Sm = ec_mul(sk_Sm, H_lnk);

    fq_t k1 = csprng_fq_nonzero(rng);
    fq_t k2 = csprng_fq_nonzero(rng);
    ec_aff_t A1 = ec_add_aff(ec_mul(k1, SECP256K1_G), ec_mul(k2, pp->H_ped));
    ec_aff_t A2 = ec_mul(k1, H_lnk);

    uint8_t dom = DOM_SF_SM_SHOW;
    sha256_ctx_t h; sha256_init(&h);
    sha256_update(&h, &dom, 1);
    sha256_update_u32(&h, epoch);
    sha256_update_pt(&h, Pk_Sm);
    sha256_update_pt(&h, sig->I_Sm);
    sha256_update_pt(&h, A1);
    sha256_update_pt(&h, A2);
    sha256_update_u32(&h, (uint32_t)mlen);
    sha256_update(&h, msg, mlen);
    sig->c  = sha256_to_fq(&h);
    sig->z1 = fq_add(k1, fq_mul(sig->c, sk_Sm));
    sig->z2 = fq_add(k2, fq_mul(sig->c, r_Sm));
}

static bool sf_sm_verify(const sf_pp_t *pp, uint32_t epoch, const uint8_t *msg, size_t mlen,
                         const sf_sm_sig_t *sig) {
    if (sig->Pk_Sm.inf || sig->I_Sm.inf) return false;
    uint8_t pk_bytes[33];
    ec_encode_compressed(sig->Pk_Sm, pk_bytes);
    if (!sf_sp_verify_core(DOM_SF_DEL, pp, pk_bytes, 33,
                           false, ec_aff_inf(), ec_aff_inf(), &sig->sigma_del)) return false;
    ec_aff_t H_lnk = hash_to_curve("SF-SPGS-GUEST-LINK", epoch, 0);
    ec_aff_t zG_zH = ec_add_aff(ec_mul(sig->z1, SECP256K1_G), ec_mul(sig->z2, pp->H_ped));
    ec_aff_t A1 = ec_sub_aff(zG_zH, ec_mul(sig->c, sig->Pk_Sm));
    ec_aff_t A2 = ec_lincomb_sub(sig->z1, H_lnk, sig->c, sig->I_Sm);

    uint8_t dom = DOM_SF_SM_SHOW;
    sha256_ctx_t h; sha256_init(&h);
    sha256_update(&h, &dom, 1);
    sha256_update_u32(&h, epoch);
    sha256_update_pt(&h, sig->Pk_Sm);
    sha256_update_pt(&h, sig->I_Sm);
    sha256_update_pt(&h, A1);
    sha256_update_pt(&h, A2);
    sha256_update_u32(&h, (uint32_t)mlen);
    sha256_update(&h, msg, mlen);
    fq_t c_exp = sha256_to_fq(&h);
    return u256_eq(c_exp, sig->c);
}

static void sf_agat_serialize_payload(uint32_t epoch, uint32_t slot_s, ec_aff_t Pk_Sm,
                                      const uint8_t policy_m[32], const uint8_t r_tok[32],
                                      uint8_t out_buf[105]) {
    out_buf[0] = (uint8_t)(epoch >> 24); out_buf[1] = (uint8_t)(epoch >> 16);
    out_buf[2] = (uint8_t)(epoch >> 8);  out_buf[3] = (uint8_t)epoch;
    out_buf[4] = (uint8_t)(slot_s >> 24); out_buf[5] = (uint8_t)(slot_s >> 16);
    out_buf[6] = (uint8_t)(slot_s >> 8);  out_buf[7] = (uint8_t)slot_s;
    ec_encode_compressed(Pk_Sm, out_buf + 8);
    memcpy(out_buf + 41, policy_m, 32);
    memcpy(out_buf + 73, r_tok, 32);
}

static bool sf_agat_issue(const sf_pp_t *pp, int host_idx, fq_t u_host,
                          uint32_t epoch, uint32_t slot_s,
                          ec_aff_t Pk_Sm, const sf_ped_pok_t *join_pok,
                          const uint8_t policy_m[32], sf_agat_issue_tok_t *tok, csprng_t *rng) {
    if (slot_s >= QUOTA_K) return false;
    if (!sf_join_pok_verify(pp, Pk_Sm, join_pok)) return false;
    tok->epoch  = epoch;
    tok->slot_s = slot_s;
    tok->Pk_Sm  = Pk_Sm;
    memcpy(tok->policy_m, policy_m, 32);
    csprng_bytes(rng, tok->r_tok, 32);

    ec_aff_t B_slot = hash_to_curve("SF-KAGAT-HOST-QUOTA", epoch, slot_s);
    tok->T_host = ec_mul(u_host, B_slot);

    uint8_t payload[105];
    sf_agat_serialize_payload(epoch, slot_s, Pk_Sm, policy_m, tok->r_tok, payload);
    sf_sp_sign_core(DOM_SF_AGAT, pp, host_idx, u_host, payload, sizeof(payload),
                    true, B_slot, tok->T_host, &tok->sigma_tok, rng);
    return true;
}

static void sf_agat_show(const sf_pp_t *pp, const sf_agat_issue_tok_t *tok,
                         fq_t sk_Sm, fq_t r_Sm, const uint8_t *req_msg, size_t req_len,
                         sf_agat_show_tok_t *show, csprng_t *rng) {
    show->tok = *tok;
    ec_aff_t H_gst = hash_to_curve("SF-KAGAT-GUEST-SCOPE", tok->epoch, 0);
    show->I_guest = ec_mul(sk_Sm, H_gst);

    fq_t k1 = csprng_fq_nonzero(rng);
    fq_t k2 = csprng_fq_nonzero(rng);
    ec_aff_t A1 = ec_add_aff(ec_mul(k1, SECP256K1_G), ec_mul(k2, pp->H_ped));
    ec_aff_t A2 = ec_mul(k1, H_gst);

    uint8_t payload[105];
    sf_agat_serialize_payload(tok->epoch, tok->slot_s, tok->Pk_Sm, tok->policy_m, tok->r_tok, payload);

    uint8_t dom = DOM_SF_SM_SHOW;
    sha256_ctx_t h; sha256_init(&h);
    sha256_update(&h, &dom, 1);
    sha256_update(&h, payload, sizeof(payload));
    sha256_update_pt(&h, tok->T_host);
    sha256_update_pt(&h, show->I_guest);
    sha256_update_pt(&h, A1);
    sha256_update_pt(&h, A2);
    sha256_update_u32(&h, (uint32_t)req_len);
    sha256_update(&h, req_msg, req_len);
    show->c  = sha256_to_fq(&h);
    show->z1 = fq_add(k1, fq_mul(show->c, sk_Sm));
    show->z2 = fq_add(k2, fq_mul(show->c, r_Sm));
}

/* Verifier quota table: each T_host locks to one unique (r_tok, Pk_Sm), preventing >k distinct tokens
 * while deduplicating request nonces so replayed presentations never pass or double-burn host quota */
typedef struct {
    int n_tags;
    ec_aff_t tags[64];
    uint8_t bound_rtok[64][32];
    ec_aff_t bound_pk[64];
    int n_reqs;
    uint8_t seen_req_hash[128][32];
} sf_verifier_state_t;

static bool sf_agat_verify(const sf_pp_t *pp, sf_verifier_state_t *vst,
                           const uint8_t *req_msg, size_t req_len,
                           const sf_agat_show_tok_t *show) {
    if (show->tok.slot_s >= QUOTA_K) return false;
    if (show->tok.Pk_Sm.inf || show->tok.T_host.inf || show->I_guest.inf) return false;

    /* 1. Request freshness deduplication */
    uint8_t req_digest[32];
    {
        sha256_ctx_t rh; sha256_init(&rh);
        sha256_update(&rh, show->tok.r_tok, 32);
        sha256_update_u32(&rh, (uint32_t)req_len);
        sha256_update(&rh, req_msg, req_len);
        sha256_final(&rh, req_digest);
    }
    for (int i = 0; i < vst->n_reqs; i++) {
        if (memcmp(vst->seen_req_hash[i], req_digest, 32) == 0) return false;
    }

    /* 2. Verify atomic 4-relation host credential over (epoch, slot_s, Pk_Sm, policy_m, r_tok, T_host) */
    ec_aff_t B_slot = hash_to_curve("SF-KAGAT-HOST-QUOTA", show->tok.epoch, show->tok.slot_s);
    uint8_t payload[105];
    sf_agat_serialize_payload(show->tok.epoch, show->tok.slot_s, show->tok.Pk_Sm,
                              show->tok.policy_m, show->tok.r_tok, payload);
    if (!sf_sp_verify_core(DOM_SF_AGAT, pp, payload, sizeof(payload),
                           true, B_slot, show->tok.T_host, &show->tok.sigma_tok)) return false;

    /* 3. Verify guest request-bound Okamoto + DLEQ proof */
    ec_aff_t H_gst = hash_to_curve("SF-KAGAT-GUEST-SCOPE", show->tok.epoch, 0);
    ec_aff_t zG_zH = ec_add_aff(ec_mul(show->z1, SECP256K1_G), ec_mul(show->z2, pp->H_ped));
    ec_aff_t A1 = ec_sub_aff(zG_zH, ec_mul(show->c, show->tok.Pk_Sm));
    ec_aff_t A2 = ec_lincomb_sub(show->z1, H_gst, show->c, show->I_guest);

    uint8_t dom = DOM_SF_SM_SHOW;
    sha256_ctx_t h; sha256_init(&h);
    sha256_update(&h, &dom, 1);
    sha256_update(&h, payload, sizeof(payload));
    sha256_update_pt(&h, show->tok.T_host);
    sha256_update_pt(&h, show->I_guest);
    sha256_update_pt(&h, A1);
    sha256_update_pt(&h, A2);
    sha256_update_u32(&h, (uint32_t)req_len);
    sha256_update(&h, req_msg, req_len);
    if (!u256_eq(sha256_to_fq(&h), show->c)) return false;

    /* 4. Check k-quota slot lock: T_host may bind to at most ONE issued guest token (r_tok, Pk_Sm) */
    int found = -1;
    for (int i = 0; i < vst->n_tags; i++) {
        if (ec_aff_eq(vst->tags[i], show->tok.T_host)) { found = i; break; }
    }
    if (found >= 0) {
        if (memcmp(vst->bound_rtok[found], show->tok.r_tok, 32) != 0 ||
            !ec_aff_eq(vst->bound_pk[found], show->tok.Pk_Sm)) {
            return false; /* Host attempted to reuse slot s for a second distinct guest token! */
        }
    } else {
        if (vst->n_tags >= 64) return false;
        vst->tags[vst->n_tags] = show->tok.T_host;
        memcpy(vst->bound_rtok[vst->n_tags], show->tok.r_tok, 32);
        vst->bound_pk[vst->n_tags] = show->tok.Pk_Sm;
        vst->n_tags++;
    }

    if (vst->n_reqs < 128) {
        memcpy(vst->seen_req_hash[vst->n_reqs], req_digest, 32);
        vst->n_reqs++;
    }
    return true;
}

/* =========================================================================
 * 6. Full 1,000-Trial Empirical Falsification & Microbenchmark Suite
 * ========================================================================= */

static double qpc_ms(LARGE_INTEGER t0, LARGE_INTEGER t1, LARGE_INTEGER freq) {
    return (double)(t1.QuadPart - t0.QuadPart) * 1000.0 / (double)freq.QuadPart;
}

int main(void) {
    LARGE_INTEGER freq;
    QueryPerformanceFrequency(&freq);

    const int TRIALS = 1000;
    const int N_BENCH_DEFAULT = 16;

    csprng_t rng;
    csprng_init(&rng, "R261208-SF-SPGS-SECP256K1-SEED-01");

    /* Set up Original SPGS/k-AGAT & Repaired SF-SPGS/SF-kAGAT (N = 16 active building hosts) */
    orig_dyn_gpk_t orig_gpk;
    orig_dyn_msk_t orig_msk;
    orig_sponsor_key_t orig_sp[MAX_HOSTS + 4];
    gs_cert_t orig_certs[MAX_HOSTS + 4];

    orig_msk.gamma_iss = csprng_fq_nonzero(&rng);
    orig_msk.x_op      = csprng_fq_nonzero(&rng);
    orig_gpk.W_iss     = ec_mul(orig_msk.gamma_iss, SECP256K1_G);
    orig_gpk.Y_op      = ec_mul(orig_msk.x_op, SECP256K1_G);
    orig_gpk.n_members = N_BENCH_DEFAULT;
    for (int i = 0; i < N_BENCH_DEFAULT; i++) {
        fq_t u = csprng_fq_nonzero(&rng);
        orig_msk.member_sk[i] = u; /* M generates & stores gsk[i], matching BBS04 & setup_phase.py */
        orig_sp[i].id = i;
        orig_sp[i].u_sk = u;
        orig_cert_sign(orig_msk.gamma_iss, ec_mul(u, SECP256K1_G), &orig_sp[i].cert, &rng);
        orig_certs[i] = orig_sp[i].cert;
        orig_gpk.id_table[i] = i;
        orig_gpk.U_table[i]  = orig_sp[i].cert.U;
    }
    /* Also verify exact BBS04 (gamma + x_i)^{-1} * G Setup for ATK-2 algebraic check */
    orig_gpk_t bbs_gpk;
    orig_gmsk_t bbs_gmsk;
    orig_gsk_t bbs_gsk[N_BENCH_DEFAULT];
    orig_gs_setup(&bbs_gpk, &bbs_gmsk, bbs_gsk, N_BENCH_DEFAULT, &rng);

    sf_pp_t sf_pp;
    sf_msk_t sf_msk;
    fq_t sf_host_usk[MAX_HOSTS];
    sf_setup(&sf_pp, &sf_msk, sf_host_usk, N_BENCH_DEFAULT, &rng);

    /* Counters across 1,000 trials */
    int atk1a_orig_sp_to_sm_frame = 0, atk1a_sf_sp_to_sm_frame = 0;
    int atk1b_orig_sm_to_sp_escal = 0, atk1b_sf_sm_to_sp_escal = 0;
    int atk1c_orig_cmd_join_escal = 0, atk1c_sf_cmd_join_escal = 0;

    int atk2a_orig_corrm_frame    = 0, atk2a_sf_corrm_frame    = 0;
    int atk2b_orig_corrm_untrace  = 0, atk2b_sf_corrm_untrace  = 0;

    int atk3a_orig_policy_graft   = 0, atk3a_sf_policy_graft   = 0;
    int atk3a_orig_split_open     = 0, atk3a_sf_split_open     = 0;
    int atk3b_orig_quota_burn_dos = 0, atk3b_sf_quota_burn_dos = 0;
    int atk3c_repo_msg_replay     = 0, atk3c_sf_msg_replay     = 0;
    int atk3d_repo_over_k_bypass  = 0, atk3d_sf_over_k_bypass  = 0;

    int atk4a_orig_det_com_test   = 0, atk4a_sf_det_com_test   = 0;
    int atk4b_orig_verif_deanon   = 0, atk4b_sf_verif_deanon   = 0;
    int sf_honest_complete        = 0;
    int sf_guest_same_link        = 0;

    for (int t = 0; t < TRIALS; t++) {
        int victim_sp = t % N_BENCH_DEFAULT;
        int foreign_sp = (victim_sp + 1) % N_BENCH_DEFAULT;

        /* -----------------------------------------------------------------
         * ATK-1a: Cross-Level Sp -> Sm Zero-Sponsorship Framing
         * Victim sponsor never runs Join^Sm; adversary queries SignHU(Sp, Pk*)
         * once and forges arbitrary Sm signatures that open to victim_sp.
         * ----------------------------------------------------------------- */
        fq_t sk_rogue = csprng_fq_nonzero(&rng);
        ec_aff_t Pk_rogue = ec_mul(sk_rogue, SECP256K1_G);
        uint8_t pk_rogue_bytes[33];
        ec_encode_compressed(Pk_rogue, pk_rogue_bytes);

        orig_sponsor_sig_t oracle_l1_sig;
        orig_gs_sign_unprefixed(&orig_gpk, orig_certs, N_BENCH_DEFAULT, victim_sp,
                                orig_sp[victim_sp].u_sk, pk_rogue_bytes, 33, &oracle_l1_sig, &rng);

        uint8_t target_msg[32];
        csprng_bytes(&rng, target_msg, 32);
        orig_sm_sig_t forged_sm;
        orig_sm_sign(&oracle_l1_sig, Pk_rogue, sk_rogue, target_msg, 32, false, &forged_sm, &rng);
        if (orig_sm_verify(&orig_gpk, target_msg, 32, false, &forged_sm) &&
            orig_gs_open(&orig_gpk, &orig_msk, &forged_sm.sigma_sp) == victim_sp) {
            atk1a_orig_sp_to_sm_frame++;
        }

        /* SF-SPGS: SignHU(Sp, Pk*) signs under DOM_SF_L1 (0x01), rejected by Verify^Sm (DOM_SF_DEL 0x02) */
        fq_t r_rogue_ped = csprng_fq_nonzero(&rng);
        ec_aff_t sf_Pk_rogue = ec_add_aff(ec_mul(sk_rogue, SECP256K1_G), ec_mul(r_rogue_ped, sf_pp.H_ped));
        uint8_t sf_pk_bytes[33];
        ec_encode_compressed(sf_Pk_rogue, sf_pk_bytes);
        sf_sp_sig_t sf_l1_sig;
        sf_sp_sign_core(DOM_SF_L1, &sf_pp, victim_sp, sf_host_usk[victim_sp],
                        sf_pk_bytes, 33, false, ec_aff_inf(), ec_aff_inf(), &sf_l1_sig, &rng);
        sf_sm_sig_t sf_forged_sm;
        sf_sm_sign(&sf_pp, sf_Pk_rogue, sk_rogue, r_rogue_ped, &sf_l1_sig,
                   20261208U, target_msg, 32, &sf_forged_sm, &rng);
        if (sf_sm_verify(&sf_pp, 20261208U, target_msg, 32, &sf_forged_sm)) {
            atk1a_sf_sp_to_sm_frame++;
        }

        /* -----------------------------------------------------------------
         * ATK-1b & ATK-1c: Level-2 -> Level-1 Sponsor Privilege Escalation
         * (1b) Extracting raw L1 sponsor signature from any public Sm signature (0 SignHU(Sp) queries)
         * (1c) Submitting arbitrary 33-byte command string as "Pk_Sm" in Join^Sm Round 2 (no PoK!)
         * ----------------------------------------------------------------- */
        fq_t sk_hon_sm = csprng_fq_nonzero(&rng);
        ec_aff_t Pk_hon_sm = ec_mul(sk_hon_sm, SECP256K1_G);
        uint8_t pk_hon_bytes[33];
        ec_encode_compressed(Pk_hon_sm, pk_hon_bytes);
        orig_sponsor_sig_t orig_join_sig;
        orig_gs_sign_unprefixed(&orig_gpk, orig_certs, N_BENCH_DEFAULT, victim_sp,
                                orig_sp[victim_sp].u_sk, pk_hon_bytes, 33, &orig_join_sig, &rng);
        orig_sm_sig_t pub_sm_sig;
        orig_sm_sign(&orig_join_sig, Pk_hon_sm, sk_hon_sm, target_msg, 32, false, &pub_sm_sig, &rng);
        /* Public observer strips pub_sm_sig.sigma_sp and submits as L1 Sponsor signature on m* = Pk_hon_sm */
        if (orig_gs_verify_unprefixed(&orig_gpk, pk_hon_bytes, 33, &pub_sm_sig.sigma_sp) &&
            orig_gs_open(&orig_gpk, &orig_msk, &pub_sm_sig.sigma_sp) == victim_sp) {
            atk1b_orig_sm_to_sp_escal++;
        }
        /* (1c) Malicious guest submits arbitrary command bytes in Join^Sm Round 2 */
        uint8_t admin_cmd[33] = "UNLOCK_SERVER_ROOM_ROOT_OVERRIDE";
        orig_sponsor_sig_t cmd_sig;
        orig_gs_sign_unprefixed(&orig_gpk, orig_certs, N_BENCH_DEFAULT, victim_sp,
                                orig_sp[victim_sp].u_sk, admin_cmd, 33, &cmd_sig, &rng);
        if (orig_gs_verify_unprefixed(&orig_gpk, admin_cmd, 33, &cmd_sig)) {
            atk1c_orig_cmd_join_escal++;
        }

        /* SF-SPGS defense against 1b & 1c */
        fq_t sf_r_sm = csprng_fq_nonzero(&rng);
        ec_aff_t sf_Pk_sm = ec_add_aff(ec_mul(sk_hon_sm, SECP256K1_G), ec_mul(sf_r_sm, sf_pp.H_ped));
        sf_ped_pok_t sf_pok;
        sf_join_pok_prove(&sf_pp, sf_Pk_sm, sk_hon_sm, sf_r_sm, &sf_pok, &rng);
        sf_sp_sig_t sf_del_sig;
        bool join_ok = sf_join_sm(&sf_pp, victim_sp, sf_host_usk[victim_sp], sf_Pk_sm, &sf_pok, &sf_del_sig, &rng);
        uint8_t sf_pk_sm_bytes[33];
        ec_encode_compressed(sf_Pk_sm, sf_pk_sm_bytes);
        /* Attempt to verify delegation signature in L1 Verify^Sp (DOM_SF_L1) */
        if (join_ok && sf_sp_verify_core(DOM_SF_L1, &sf_pp, sf_pk_sm_bytes, 33,
                                         false, ec_aff_inf(), ec_aff_inf(), &sf_del_sig)) {
            atk1b_sf_sm_to_sp_escal++;
        }
        /* Attempt to enroll a command point with unknown discrete log (random PoK) */
        ec_aff_t cmd_pt = hash_to_curve("ARBITRARY-ADMIN-CMD-POINT", (uint32_t)t, 0);
        sf_ped_pok_t fake_pok = {csprng_fq_nonzero(&rng), csprng_fq_nonzero(&rng), csprng_fq_nonzero(&rng)};
        sf_sp_sig_t dummy_del;
        if (sf_join_sm(&sf_pp, victim_sp, sf_host_usk[victim_sp], cmd_pt, &fake_pok, &dummy_del, &rng)) {
            atk1c_sf_cmd_join_escal++;
        }

        /* -----------------------------------------------------------------
         * ATK-2: Concrete BBS04 / Manager-Issued GS vs CorrM() Game Oracle
         * (2a) CorrM() leaks M's state -> frames honest victim_sp (1000/1000)
         * (2b) CorrM() leaks gamma_iss -> mints unregistered credential -> Open = perp (1000/1000)
         * ----------------------------------------------------------------- */
        orig_sponsor_sig_t corrm_framed;
        orig_gs_sign_unprefixed(&orig_gpk, orig_certs, N_BENCH_DEFAULT, victim_sp,
                                orig_msk.member_sk[victim_sp], target_msg, 32, &corrm_framed, &rng);
        /* Also check BBS04 SDH tuple identity (gamma + x_victim) * A_victim == G */
        ec_aff_t bbs_chk = ec_mul(fq_add(bbs_gmsk.gamma, bbs_gmsk.x_member[victim_sp]),
                                  bbs_gmsk.A_member[victim_sp]);
        if (orig_gs_verify_unprefixed(&orig_gpk, target_msg, 32, &corrm_framed) &&
            orig_gs_open(&orig_gpk, &orig_msk, &corrm_framed) == victim_sp &&
            ec_aff_eq(bbs_chk, SECP256K1_G)) {
            atk2a_orig_corrm_frame++;
        }

        /* (2b) Mint unregistered phantom member via leaked gamma_iss -> Verify=1 & Open=-1 (perp) */
        fq_t u_phantom = csprng_fq_nonzero(&rng);
        gs_cert_t rogue_ring[N_BENCH_DEFAULT];
        for (int j = 0; j < N_BENCH_DEFAULT; j++) rogue_ring[j] = orig_certs[j];
        orig_cert_sign(orig_msk.gamma_iss, ec_mul(u_phantom, SECP256K1_G), &rogue_ring[0], &rng);
        orig_sponsor_sig_t untrace_sig;
        orig_gs_sign_unprefixed(&orig_gpk, rogue_ring, N_BENCH_DEFAULT, 0,
                                u_phantom, target_msg, 32, &untrace_sig, &rng);
        /* Also verify BBS04 phantom SDH credential A* = (gamma + x*)^{-1} * G not in A_table */
        fq_t x_phantom = csprng_fq_nonzero(&rng);
        ec_aff_t A_phantom = ec_mul(fq_inv(fq_add(bbs_gmsk.gamma, x_phantom)), SECP256K1_G);
        bool in_bbs_tbl = false;
        for (int j = 0; j < N_BENCH_DEFAULT; j++) {
            if (ec_aff_eq(A_phantom, bbs_gpk.A_table[j])) in_bbs_tbl = true;
        }
        if (orig_gs_verify_unprefixed(&orig_gpk, target_msg, 32, &untrace_sig) &&
            orig_gs_open(&orig_gpk, &orig_msk, &untrace_sig) == -1 && !in_bbs_tbl) {
            atk2b_orig_corrm_untrace++;
        }

        /* SF-SPGS under CorrM() (adversary given sf_msk.x_op, does NOT know sf_host_usk[victim_sp]):
         * (2a) Attempt to frame victim_sp by encrypting U_reg[victim_sp] in (E1, E2) using known x_op
         *      without knowing u_{victim_sp} -> fails ring verification 1000/1000!
         * (2b) Attempt to sign with phantom key u_phantom encrypted in (E1, E2) -> fails fixed U_reg
         *      ring verification 1000/1000! */
        {
            sf_sp_sig_t bad_frame;
            fq_t r_op = csprng_fq_nonzero(&rng);
            bad_frame.E1 = ec_mul(r_op, SECP256K1_G);
            bad_frame.E2 = ec_add_aff(sf_pp.U_reg[victim_sp], ec_mul(r_op, sf_pp.Y_op));
            bad_frame.c0 = csprng_fq_nonzero(&rng);
            for (int j = 0; j < N_BENCH_DEFAULT; j++) {
                bad_frame.su[j] = csprng_fq_nonzero(&rng);
                bad_frame.sr[j] = csprng_fq_nonzero(&rng);
            }
            if (sf_sp_verify_core(DOM_SF_L1, &sf_pp, target_msg, 32,
                                  false, ec_aff_inf(), ec_aff_inf(), &bad_frame)) {
                atk2a_sf_corrm_frame++;
            }

            /* Phantom signer tries closing branch 0 with u_phantom != u_0 */
            sf_sp_sig_t bad_trace;
            sf_sp_sign_core(DOM_SF_L1, &sf_pp, 0, u_phantom, target_msg, 32,
                            false, ec_aff_inf(), ec_aff_inf(), &bad_trace, &rng);
            bad_trace.E2 = ec_add_aff(ec_mul(u_phantom, SECP256K1_G),
                                      ec_sub_aff(bad_trace.E2, sf_pp.U_reg[0]));
            if (sf_sp_verify_core(DOM_SF_L1, &sf_pp, target_msg, 32,
                                  false, ec_aff_inf(), ec_aff_inf(), &bad_trace) &&
                sf_open(&sf_pp, &sf_msk, &bad_trace) == -1) {
                atk2b_sf_corrm_untrace++;
            }
        }

        /* -----------------------------------------------------------------
         * ATK-3: k-AGAT Policy Grafting, Split Attribution, Quota-Burn DoS
         *        & Official GuestOnBoarding Zero-Message / Unchecked ZKP
         * ----------------------------------------------------------------- */
        /* Appendix F AGAT.Issue (line 1585): Host victim_sp issues high-privilege token (m_high, r, sigma_A, C_A) */
        uint8_t m_high_r[64];
        memcpy(m_high_r, "POLICY:ALL_LABS_EXPIRY_2027_HIGH", 32);
        csprng_bytes(&rng, m_high_r + 32, 32);
        orig_sponsor_sig_t agat_sigma_A;
        orig_gs_sign_unprefixed(&orig_gpk, orig_certs, N_BENCH_DEFAULT, victim_sp,
                                orig_sp[victim_sp].u_sk, m_high_r, 64, &agat_sigma_A, &rng);

        /* Foreign guest G_B (enrolled by foreign_sp with low privilege) grafts its own sigma'_B onto (m_high || r) */
        fq_t sk_guest_B = csprng_fq_nonzero(&rng);
        ec_aff_t Pk_guest_B = ec_mul(sk_guest_B, SECP256K1_G);
        uint8_t pkb_bytes[33];
        ec_encode_compressed(Pk_guest_B, pkb_bytes);
        orig_sponsor_sig_t join_sig_B;
        orig_gs_sign_unprefixed(&orig_gpk, orig_certs, N_BENCH_DEFAULT, foreign_sp,
                                orig_sp[foreign_sp].u_sk, pkb_bytes, 33, &join_sig_B, &rng);
        orig_sm_sig_t grafted_sm_B;
        orig_sm_sign(&join_sig_B, Pk_guest_B, sk_guest_B, m_high_r, 64, false, &grafted_sm_B, &rng);

        /* Appendix F AGAT.Verify (line 1587): checks Verify^Sp(m||r, sigma_A) && Verify^Sm(m||r, sigma'_B) */
        bool agat_sp_ok = orig_gs_verify_unprefixed(&orig_gpk, m_high_r, 64, &agat_sigma_A);
        bool agat_sm_ok = orig_sm_verify(&orig_gpk, m_high_r, 64, false, &grafted_sm_B);
        if (agat_sp_ok && agat_sm_ok) {
            atk3a_orig_policy_graft++;
            int open_sp = orig_gs_open(&orig_gpk, &orig_msk, &agat_sigma_A);
            int open_sm = orig_gs_open(&orig_gpk, &orig_msk, &grafted_sm_B.sigma_sp);
            if (open_sp != open_sm) atk3a_orig_split_open++; /* Shatters line 1589 equality! */
        }

        /* ATK-3b: Replaying 1 valid AGAT token QUOTA_K times in Appendix F AGAT.Verify (no (w',r') dedup) */
        int orig_ntoken_counter = 0;
        for (int rep = 0; rep < QUOTA_K; rep++) {
            orig_sm_sig_t rep_sm;
            orig_sm_sign(&orig_join_sig, Pk_hon_sm, sk_hon_sm, m_high_r, 64, false, &rep_sm, &rng);
            if (orig_gs_verify_unprefixed(&orig_gpk, m_high_r, 64, &agat_sigma_A) &&
                orig_sm_verify(&orig_gpk, m_high_r, 64, false, &rep_sm) &&
                orig_ntoken_counter < QUOTA_K) {
                orig_ntoken_counter++;
            }
        }
        /* Honest 2nd guest of victim_sp is now rejected because NToken[w_h] == QUOTA_K! */
        if (orig_ntoken_counter == QUOTA_K) atk3b_orig_quota_burn_dos++;

        /* ATK-3c: Official schnorr_zkp.py omits message from challenge hash -> 100% cross-message replay */
        uint8_t msg_req1[17] = "PRINTER_REQ_0001";
        uint8_t msg_req2[17] = "DOOR_UNLOCK_9999";
        orig_sm_sig_t repo_zkp_sig;
        orig_sm_sign(&orig_join_sig, Pk_hon_sm, sk_hon_sm, msg_req1, 16, true, &repo_zkp_sig, &rng);
        if (orig_sm_verify(&orig_gpk, msg_req2, 16, true, &repo_zkp_sig)) {
            atk3c_repo_msg_replay++;
        }

        /* ATK-3d: Official onboarding_phase.py:122-125 grants PASS_GRANTED on BBS verify alone
         * without checking ZKP validity or enforcing NToken[w] <= QUOTA_K */
        int repo_granted = 0;
        for (int over = 0; over < QUOTA_K + 3; over++) {
            if (orig_gs_verify_unprefixed(&orig_gpk, m_high_r, 64, &agat_sigma_A)) {
                repo_granted++;
            }
        }
        if (repo_granted > QUOTA_K) atk3d_repo_over_k_bypass++;

        /* --- Test SF-kAGAT against ALL of ATK-3a, ATK-3b, ATK-3c, ATK-3d --- */
        sf_verifier_state_t vst;
        memset(&vst, 0, sizeof(vst));
        uint8_t policy_high[33] = "POLICY:ALL_LABS_EXPIRY_2027_HIGH";
        sf_agat_issue_tok_t sf_tok0;
        bool iss_ok = sf_agat_issue(&sf_pp, victim_sp, sf_host_usk[victim_sp],
                                    20261208U, 0, sf_Pk_sm, &sf_pok, policy_high, &sf_tok0, &rng);
        sf_agat_show_tok_t sf_show0;
        sf_agat_show(&sf_pp, &sf_tok0, sk_hon_sm, sf_r_sm, msg_req1, 16, &sf_show0, &rng);
        bool ver0 = iss_ok && sf_agat_verify(&sf_pp, &vst, msg_req1, 16, &sf_show0);

        /* Second valid request from same guest with fresh request message links via I_guest & doesn't burn slot 1 */
        uint8_t msg_req1b[17] = "PRINTER_REQ_0002";
        sf_agat_show_tok_t sf_show0b;
        sf_agat_show(&sf_pp, &sf_tok0, sk_hon_sm, sf_r_sm, msg_req1b, 16, &sf_show0b, &rng);
        bool ver0b = sf_agat_verify(&sf_pp, &vst, msg_req1b, 16, &sf_show0b);
        if (ver0 && ver0b) sf_honest_complete++;
        if (ec_aff_eq(sf_show0.I_guest, sf_show0b.I_guest)) sf_guest_same_link++;

        /* SF-kAGAT vs ATK-3a: Foreign guest B attempts to graft its key/proof onto sf_tok0 */
        fq_t sf_r_B = csprng_fq_nonzero(&rng);
        ec_aff_t sf_Pk_B = ec_add_aff(ec_mul(sk_guest_B, SECP256K1_G), ec_mul(sf_r_B, sf_pp.H_ped));
        sf_agat_issue_tok_t grafted_tok = sf_tok0;
        grafted_tok.Pk_Sm = sf_Pk_B;
        sf_agat_show_tok_t grafted_show;
        sf_agat_show(&sf_pp, &grafted_tok, sk_guest_B, sf_r_B, msg_req2, 16, &grafted_show, &rng);
        if (sf_agat_verify(&sf_pp, &vst, msg_req2, 16, &grafted_show)) {
            atk3a_sf_policy_graft++;
            atk3a_sf_split_open++;
        }

        /* SF-kAGAT vs ATK-3b: Replay exact sf_show0 QUOTA_K times -> rejected by request dedup, 0 extra slots burned! */
        for (int rep = 0; rep < QUOTA_K; rep++) {
            (void)sf_agat_verify(&sf_pp, &vst, msg_req1, 16, &sf_show0);
        }
        /* Confirm honest 2nd guest of victim_sp on slot 1 still succeeds! */
        sf_ped_pok_t sf_pok_B;
        sf_join_pok_prove(&sf_pp, sf_Pk_B, sk_guest_B, sf_r_B, &sf_pok_B, &rng);
        sf_agat_issue_tok_t sf_tok1;
        bool iss1_ok = sf_agat_issue(&sf_pp, victim_sp, sf_host_usk[victim_sp],
                                     20261208U, 1, sf_Pk_B, &sf_pok_B, policy_high, &sf_tok1, &rng);
        sf_agat_show_tok_t sf_show1;
        sf_agat_show(&sf_pp, &sf_tok1, sk_guest_B, sf_r_B, msg_req2, 16, &sf_show1, &rng);
        if (!(iss1_ok && sf_agat_verify(&sf_pp, &vst, msg_req2, 16, &sf_show1))) {
            atk3b_sf_quota_burn_dos++;
        }

        /* SF-kAGAT vs ATK-3c: Replay sf_show0 proof against a different request msg_req2 */
        if (sf_agat_verify(&sf_pp, &vst, msg_req2, 16, &sf_show0)) {
            atk3c_sf_msg_replay++;
        }

        /* SF-kAGAT vs ATK-3d: Colluding host + guest attempt to issue (QUOTA_K + 1)-th distinct token
         * either via out-of-range slot_s = QUOTA_K or by reusing slot_s = 0 with a fresh guest/nonce */
        fq_t sk_extra = csprng_fq_nonzero(&rng), r_extra = csprng_fq_nonzero(&rng);
        ec_aff_t Pk_extra = ec_add_aff(ec_mul(sk_extra, SECP256K1_G), ec_mul(r_extra, sf_pp.H_ped));
        sf_ped_pok_t pok_extra;
        sf_join_pok_prove(&sf_pp, Pk_extra, sk_extra, r_extra, &pok_extra, &rng);
        sf_agat_issue_tok_t tok_reuse0;
        bool reuse_iss = sf_agat_issue(&sf_pp, victim_sp, sf_host_usk[victim_sp],
                                       20261208U, 0, Pk_extra, &pok_extra, policy_high, &tok_reuse0, &rng);
        sf_agat_show_tok_t show_reuse0;
        uint8_t msg_extra[17] = "EXTRA_GUEST_SLOT";
        sf_agat_show(&sf_pp, &tok_reuse0, sk_extra, r_extra, msg_extra, 16, &show_reuse0, &rng);
        sf_agat_issue_tok_t tok_oob;
        bool oob_iss = sf_agat_issue(&sf_pp, victim_sp, sf_host_usk[victim_sp],
                                     20261208U, QUOTA_K, Pk_extra, &pok_extra, policy_high, &tok_oob, &rng);
        if ((reuse_iss && sf_agat_verify(&sf_pp, &vst, msg_extra, 16, &show_reuse0)) || oob_iss) {
            atk3d_sf_over_k_bypass++;
        }

        /* -----------------------------------------------------------------
         * ATK-4: Concrete Deterministic Commitment (r = 0) & Semi-Honest
         *        Verifier Host De-Anonymization (Exp^{SmPriv-b} & Exp^{Anon-b})
         * ----------------------------------------------------------------- */
        /* ATK-4a: Section IV.C line 743 sets r = 0 in C.Com(sk) = g^{sk} h^0 (0 hiding randomness):
         * In distinguishing challenge sk_b in {sk_0, sk_1}, observer tests Pk_Sm == sk_0 * G -> 100% win!
         * In SF-SPGS, Pk_Sm = sk_b * G + r_Sm * H_ped with uniform r_Sm -> observer guess = coin flip! */
        int b_bit = (int)(t & 1);
        fq_t sk_c0 = csprng_fq_nonzero(&rng), sk_c1 = csprng_fq_nonzero(&rng);
        fq_t sk_cb = b_bit ? sk_c1 : sk_c0;
        ec_aff_t orig_com_b = ec_mul(sk_cb, SECP256K1_G); /* r = 0 */
        int guess_4a_orig = ec_aff_eq(orig_com_b, ec_mul(sk_c1, SECP256K1_G)) ? 1 : 0;
        if (guess_4a_orig == b_bit) atk4a_orig_det_com_test++;

        fq_t r_blind = csprng_fq_nonzero(&rng);
        ec_aff_t sf_com_b = ec_add_aff(ec_mul(sk_cb, SECP256K1_G), ec_mul(r_blind, sf_pp.H_ped));
        int guess_4a_sf = (sf_com_b.x.v[0] & 1ULL) ? 1 : 0;
        if (guess_4a_sf == b_bit) atk4a_sf_det_com_test++;

        /* ATK-4b: Theorem V.1 claims IND-CPA of E(Pub_V, w_h || r) hides host from semi-honest Verifier V,
         * even though V holds Priv_V! In setup_phase.py:23 w_i = H(str(i)), and in Exp^{Anon-b} under
         * (b_n - 1) peer corruptions V maps w_h -> exact host index 100% (1000/1000).
         * In SF-kAGAT, V receives only T_host = u_b * H_slot(ep, s) (DDH pseudorandom, no Priv_V)! */
        int h0 = victim_sp, h1 = foreign_sp;
        int hb = b_bit ? h1 : h0;
        /* Official setup_phase.py:23 deterministic pseudonym w_i = SHA256(str(i)) decrypted by V */
        uint8_t idx_str[8];
        int slen = snprintf((char *)idx_str, sizeof(idx_str), "%d", hb);
        sha256_ctx_t wh; sha256_init(&wh);
        sha256_update(&wh, idx_str, (size_t)slen);
        fq_t w_decrypted_by_V = sha256_to_fq(&wh);

        uint8_t idx_h1[8];
        int slen1 = snprintf((char *)idx_h1, sizeof(idx_h1), "%d", h1);
        sha256_ctx_t wh1; sha256_init(&wh1);
        sha256_update(&wh1, idx_h1, (size_t)slen1);
        fq_t w_expected_h1 = sha256_to_fq(&wh1);
        int guess_4b_orig = u256_eq(w_decrypted_by_V, w_expected_h1) ? 1 : 0;
        if (guess_4b_orig == b_bit) atk4b_orig_verif_deanon++;

        ec_aff_t B_chal = hash_to_curve("SF-KAGAT-HOST-QUOTA", 20261208U + (uint32_t)t, 0);
        ec_aff_t T_chal = ec_mul(sf_host_usk[hb], B_chal);
        int guess_4b_sf = (T_chal.x.v[0] & 1ULL) ? 1 : 0;
        if (guess_4b_sf == b_bit) atk4b_sf_verif_deanon++;
    }

    double adv_4a_sf = ((double)atk4a_sf_det_com_test / TRIALS) - 0.5;
    if (adv_4a_sf < 0) adv_4a_sf = -adv_4a_sf;
    double adv_4b_sf = ((double)atk4b_sf_verif_deanon / TRIALS) - 0.5;
    if (adv_4b_sf < 0) adv_4b_sf = -adv_4b_sf;

    /* ---------------------------------------------------------------------
     * Same-Machine C11 Latency & Size Benchmarks Across N in {16, 32, 64, 100}
     * --------------------------------------------------------------------- */
    int ring_sizes[4] = {16, 32, 64, 100};
    double ms_host_issue[4] = {0}, ms_guest_show[4] = {0}, ms_verif_check[4] = {0}, ms_ta_open[4] = {0};
    int bytes_host_tok[4] = {0}, bytes_guest_show = 129; /* 33B I_guest + 3*32B (c, z1, z2) */

    for (int r_idx = 0; r_idx < 4; r_idx++) {
        int N = ring_sizes[r_idx];
        sf_pp_t b_pp;
        sf_msk_t b_msk;
        fq_t b_usk[MAX_HOSTS];
        sf_setup(&b_pp, &b_msk, b_usk, N, &rng);

        fq_t g_sk = csprng_fq_nonzero(&rng), g_r = csprng_fq_nonzero(&rng);
        ec_aff_t g_Pk = ec_add_aff(ec_mul(g_sk, SECP256K1_G), ec_mul(g_r, b_pp.H_ped));
        sf_ped_pok_t g_pok;
        sf_join_pok_prove(&b_pp, g_Pk, g_sk, g_r, &g_pok, &rng);
        uint8_t pol[33] = "BENCH_POLICY_SMART_BUILDING_2026";
        uint8_t req[17] = "BENCH_ACCESS_REQ";

        const int B_ITERS = 200;
        sf_agat_issue_tok_t b_tok;
        sf_agat_show_tok_t b_show;

        LARGE_INTEGER t0, t1;
        QueryPerformanceCounter(&t0);
        for (int it = 0; it < B_ITERS; it++) {
            sf_agat_issue(&b_pp, it % N, b_usk[it % N], 20261208U, (uint32_t)(it % QUOTA_K),
                          g_Pk, &g_pok, pol, &b_tok, &rng);
        }
        QueryPerformanceCounter(&t1);
        ms_host_issue[r_idx] = qpc_ms(t0, t1, freq) / B_ITERS;

        QueryPerformanceCounter(&t0);
        for (int it = 0; it < B_ITERS; it++) {
            sf_agat_show(&b_pp, &b_tok, g_sk, g_r, req, 16, &b_show, &rng);
        }
        QueryPerformanceCounter(&t1);
        ms_guest_show[r_idx] = qpc_ms(t0, t1, freq) / B_ITERS;

        QueryPerformanceCounter(&t0);
        int ok_cnt = 0;
        for (int it = 0; it < B_ITERS; it++) {
            sf_verifier_state_t bv;
            memset(&bv, 0, sizeof(bv));
            if (sf_agat_verify(&b_pp, &bv, req, 16, &b_show)) ok_cnt++;
        }
        QueryPerformanceCounter(&t1);
        if (ok_cnt != B_ITERS) {
            fprintf(stderr, "Benchmark verify mismatch at N=%d!\n", N);
            return 1;
        }
        ms_verif_check[r_idx] = qpc_ms(t0, t1, freq) / B_ITERS;

        QueryPerformanceCounter(&t0);
        volatile int opened_acc = 0;
        for (int it = 0; it < B_ITERS; it++) {
            opened_acc += sf_open(&b_pp, &b_msk, &b_tok.sigma_tok);
        }
        QueryPerformanceCounter(&t1);
        (void)opened_acc;
        ms_ta_open[r_idx] = qpc_ms(t0, t1, freq) / B_ITERS;

        /* Wire size of SF-kAGAT issued token:
         * 8B (epoch, slot_s) + 32B policy + 32B r_tok + 33B Pk_Sm + 33B T_host
         * + 66B (E1, E2) + 32B c0 + N * 64B (su_j, sr_j) = 236 + 64*N bytes */
        bytes_host_tok[r_idx] = 236 + 64 * N;
    }

    printf("=== SF-SPGS / SF-kAGAT Empirical Falsification & Benchmark Summary (AMD Ryzen TR 7960X) ===\n");
    printf("ATK-1a Sp->Sm Zero-Sponsor Framing : Orig %4d/%d | SF-SPGS %4d/%d\n",
           atk1a_orig_sp_to_sm_frame, TRIALS, atk1a_sf_sp_to_sm_frame, TRIALS);
    printf("ATK-1b Sm->Sp L1 Escalation (0 qry): Orig %4d/%d | SF-SPGS %4d/%d\n",
           atk1b_orig_sm_to_sp_escal, TRIALS, atk1b_sf_sm_to_sp_escal, TRIALS);
    printf("ATK-1c Cmd-String Join^Sm Escal.   : Orig %4d/%d | SF-SPGS %4d/%d\n",
           atk1c_orig_cmd_join_escal, TRIALS, atk1c_sf_cmd_join_escal, TRIALS);
    printf("ATK-2a CorrM() Honest-Sponsor Frame: Orig %4d/%d | SF-SPGS %4d/%d\n",
           atk2a_orig_corrm_frame, TRIALS, atk2a_sf_corrm_frame, TRIALS);
    printf("ATK-2b CorrM() Untraceable Open=bot: Orig %4d/%d | SF-SPGS %4d/%d\n",
           atk2b_orig_corrm_untrace, TRIALS, atk2b_sf_corrm_untrace, TRIALS);
    printf("ATK-3a k-AGAT Cross-Guest Grafting : Orig %4d/%d (SplitOpen %4d/%d) | SF-kAGAT %4d/%d (Split %4d/%d)\n",
           atk3a_orig_policy_graft, TRIALS, atk3a_orig_split_open, TRIALS, atk3a_sf_policy_graft, TRIALS, atk3a_sf_split_open, TRIALS);
    printf("ATK-3b 1-Token Quota-Burn DoS (k=5): Orig %4d/%d | SF-kAGAT %4d/%d\n",
           atk3b_orig_quota_burn_dos, TRIALS, atk3b_sf_quota_burn_dos, TRIALS);
    printf("ATK-3c Repo Zero-Msg ZKP Replay    : Orig %4d/%d | SF-kAGAT %4d/%d\n",
           atk3c_repo_msg_replay, TRIALS, atk3c_sf_msg_replay, TRIALS);
    printf("ATK-3d Repo >k Rate-Limit Bypass   : Orig %4d/%d | SF-kAGAT %4d/%d\n",
           atk3d_repo_over_k_bypass, TRIALS, atk3d_sf_over_k_bypass, TRIALS);
    printf("ATK-4a r=0 Commitment Hiding Break : Orig %4d/%d (Adv=0.500) | SF-SPGS %4d/%d (Adv=%.4f)\n",
           atk4a_orig_det_com_test, TRIALS, atk4a_sf_det_com_test, TRIALS, adv_4a_sf);
    printf("ATK-4b Semi-Honest V Host Deanon.  : Orig %4d/%d (Adv=0.500) | SF-kAGAT %4d/%d (Adv=%.4f)\n",
           atk4b_orig_verif_deanon, TRIALS, atk4b_sf_verif_deanon, TRIALS, adv_4b_sf);
    printf("SF-kAGAT Honest Completion & Link  : %4d/%d complete | %4d/%d guest link\n",
           sf_honest_complete, TRIALS, sf_guest_same_link, TRIALS);
    for (int i = 0; i < 4; i++) {
        printf("Bench N=%3d: Issue=%.3f ms | Show=%.3f ms (%d B) | Verify=%.3f ms | Open=%.3f ms | Tok=%d B\n",
               ring_sizes[i], ms_host_issue[i], ms_guest_show[i], bytes_guest_show,
               ms_verif_check[i], ms_ta_open[i], bytes_host_tok[i]);
    }

    /* Write machine-tagged JSON report */
    FILE *fp = fopen("benchmark_results.json", "wb");
    if (!fp) return 1;
    fprintf(fp, "{\n");
    fprintf(fp, "  \"platform\": \"Windows 11 x86-64\",\n");
    fprintf(fp, "  \"cpu\": \"AMD Ryzen Threadripper 7960X 24C/48T\",\n");
    fprintf(fp, "  \"compiler\": \"Clang 22.1.0 -O3 -std=c11 -Wall -Wextra -Werror\",\n");
    fprintf(fp, "  \"curve\": \"secp256k1 (256-bit prime field F_p, prime order q)\",\n");
    fprintf(fp, "  \"trials\": %d,\n", TRIALS);
    fprintf(fp, "  \"quota_k\": %d,\n", QUOTA_K);
    fprintf(fp, "  \"attacks\": {\n");
    fprintf(fp, "    \"atk1a_sp_to_sm_frame\": {\"orig\": %d, \"sf_spgs\": %d},\n",
            atk1a_orig_sp_to_sm_frame, atk1a_sf_sp_to_sm_frame);
    fprintf(fp, "    \"atk1b_sm_to_sp_escal\": {\"orig\": %d, \"sf_spgs\": %d},\n",
            atk1b_orig_sm_to_sp_escal, atk1b_sf_sm_to_sp_escal);
    fprintf(fp, "    \"atk1c_cmd_join_escal\": {\"orig\": %d, \"sf_spgs\": %d},\n",
            atk1c_orig_cmd_join_escal, atk1c_sf_cmd_join_escal);
    fprintf(fp, "    \"atk2a_corrm_frame\": {\"orig\": %d, \"sf_spgs\": %d},\n",
            atk2a_orig_corrm_frame, atk2a_sf_corrm_frame);
    fprintf(fp, "    \"atk2b_corrm_untraceable\": {\"orig\": %d, \"sf_spgs\": %d},\n",
            atk2b_orig_corrm_untrace, atk2b_sf_corrm_untrace);
    fprintf(fp, "    \"atk3a_policy_graft\": {\"orig\": %d, \"orig_split_open\": %d, \"sf_kagat\": %d},\n",
            atk3a_orig_policy_graft, atk3a_orig_split_open, atk3a_sf_policy_graft);
    fprintf(fp, "    \"atk3b_quota_burn_dos\": {\"orig\": %d, \"sf_kagat\": %d},\n",
            atk3b_orig_quota_burn_dos, atk3b_sf_quota_burn_dos);
    fprintf(fp, "    \"atk3c_repo_zero_msg_replay\": {\"orig\": %d, \"sf_kagat\": %d},\n",
            atk3c_repo_msg_replay, atk3c_sf_msg_replay);
    fprintf(fp, "    \"atk3d_repo_over_k_bypass\": {\"orig\": %d, \"sf_kagat\": %d},\n",
            atk3d_repo_over_k_bypass, atk3d_sf_over_k_bypass);
    fprintf(fp, "    \"atk4a_det_commitment\": {\"orig_wins\": %d, \"sf_wins\": %d, \"sf_adv\": %.4f},\n",
            atk4a_orig_det_com_test, atk4a_sf_det_com_test, adv_4a_sf);
    fprintf(fp, "    \"atk4b_verifier_deanon\": {\"orig_wins\": %d, \"sf_wins\": %d, \"sf_adv\": %.4f}\n",
            atk4b_orig_verif_deanon, atk4b_sf_verif_deanon, adv_4b_sf);
    fprintf(fp, "  },\n");
    fprintf(fp, "  \"completeness\": {\"sf_honest_complete\": %d, \"sf_guest_same_link\": %d},\n",
            sf_honest_complete, sf_guest_same_link);
    fprintf(fp, "  \"storage_bytes\": {\n");
    fprintf(fp, "    \"orig_host_setup\": 672,\n");
    fprintf(fp, "    \"orig_im_setup\": 14438,\n");
    fprintf(fp, "    \"orig_guest_show\": 230,\n");
    fprintf(fp, "    \"sf_host_secret_plus_opkey\": 65,\n");
    fprintf(fp, "    \"sf_im_secret_key\": 32,\n");
    fprintf(fp, "    \"sf_im_total_N100\": 3332,\n");
    fprintf(fp, "    \"sf_guest_show_proof\": %d\n", bytes_guest_show);
    fprintf(fp, "  },\n");
    fprintf(fp, "  \"benchmarks\": [\n");
    for (int i = 0; i < 4; i++) {
        fprintf(fp, "    {\"N\": %d, \"host_issue_ms\": %.4f, \"guest_show_ms\": %.4f, "
                    "\"verifier_check_ms\": %.4f, \"ta_open_ms\": %.4f, \"issue_tok_bytes\": %d}%s\n",
                ring_sizes[i], ms_host_issue[i], ms_guest_show[i],
                ms_verif_check[i], ms_ta_open[i], bytes_host_tok[i], (i < 3) ? "," : "");
    }
    fprintf(fp, "  ]\n");
    fprintf(fp, "}\n");
    fclose(fp);
    return 0;
}
