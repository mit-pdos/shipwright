#include <stdlib.h>
#include <string.h>
#include "blst/bindings/blst.h"
#include "tsig.h"

static const byte DST[] = TSIG_DST;
#define DST_LEN (sizeof(TSIG_DST) - 1)

struct tsig_key {
    blst_p2_affine pk;
};

static void coef(blst_scalar *out, const uint8_t seed[TSIG_SEED_LEN],
                 uint32_t k) {
    byte info[17 + 4];
    memcpy(info, "livebft-tsig-coef", 17);
    info[17] = (byte)(k >> 24);
    info[18] = (byte)(k >> 16);
    info[19] = (byte)(k >> 8);
    info[20] = (byte)k;
    blst_keygen(out, seed, TSIG_SEED_LEN, info, sizeof info);
}

static void poly_at(blst_fr *out, const uint8_t seed[TSIG_SEED_LEN], size_t t,
                    uint64_t x) {
    blst_scalar s;
    blst_fr acc, xf, c;
    uint64_t xs[4] = {x, 0, 0, 0};
    blst_fr_from_uint64(&xf, xs);
    coef(&s, seed, (uint32_t)(t - 1));
    blst_fr_from_scalar(&acc, &s);
    for (size_t k = t - 1; k-- > 0;) {
        coef(&s, seed, (uint32_t)k);
        blst_fr_from_scalar(&c, &s);
        blst_fr_mul(&acc, &acc, &xf);
        blst_fr_add(&acc, &acc, &c);
    }
    *out = acc;
}

static int setup_ok(const uint8_t *seed, size_t seedlen, size_t t, size_t n) {
    return seed && seedlen == TSIG_SEED_LEN && t > 0 && t <= n &&
           n < 0xffffffffu;
}

static int sk_of(blst_scalar *out, const uint8_t *sk, size_t sklen) {
    if (!sk || sklen != TSIG_SK_LEN) return 0;
    blst_scalar_from_bendian(out, sk);
    return blst_sk_check(out) ? 1 : 0;
}

int tsig_share_secret(uint8_t out[TSIG_SK_LEN], const uint8_t *seed,
                      size_t seedlen, size_t t, size_t n, size_t i) {
    if (!setup_ok(seed, seedlen, t, n) || i >= n) return 0;
    blst_fr v;
    blst_scalar s;
    poly_at(&v, seed, t, (uint64_t)i + 1);
    blst_scalar_from_fr(&s, &v);
    if (!blst_sk_check(&s)) return 0;
    blst_bendian_from_scalar(out, &s);
    return 1;
}

int tsig_group_key(uint8_t out[TSIG_PK_LEN], const uint8_t *seed,
                   size_t seedlen, size_t t, size_t n) {
    if (!setup_ok(seed, seedlen, t, n)) return 0;
    blst_scalar s;
    blst_p2 pk;
    coef(&s, seed, 0);
    if (!blst_sk_check(&s)) return 0;
    blst_sk_to_pk_in_g2(&pk, &s);
    blst_p2_compress(out, &pk);
    return 1;
}

int tsig_public_key(uint8_t out[TSIG_PK_LEN], const uint8_t *sk,
                    size_t sklen) {
    blst_scalar s;
    blst_p2 pk;
    if (!sk_of(&s, sk, sklen)) return 0;
    blst_sk_to_pk_in_g2(&pk, &s);
    blst_p2_compress(out, &pk);
    return 1;
}

int tsig_sign(uint8_t out[TSIG_SIG_LEN], const uint8_t *sk, size_t sklen,
              const uint8_t *msg, size_t msglen) {
    blst_scalar s;
    blst_p1 h, sig;
    if (!sk_of(&s, sk, sklen)) return 0;
    blst_hash_to_g1(&h, msg, msglen, DST, DST_LEN, NULL, 0);
    blst_sign_pk_in_g2(&sig, &h, &s);
    blst_p1_compress(out, &sig);
    return 1;
}

tsig_key *tsig_key_new(const uint8_t *pub, size_t publen) {
    blst_p2_affine pk;
    if (!pub || publen != TSIG_PK_LEN) return NULL;
    if (blst_p2_uncompress(&pk, pub) != BLST_SUCCESS) return NULL;
    if (blst_p2_affine_is_inf(&pk) || !blst_p2_affine_in_g2(&pk)) return NULL;
    tsig_key *k = malloc(sizeof *k);
    if (!k) return NULL;
    k->pk = pk;
    return k;
}

void tsig_key_free(tsig_key *k) { free(k); }

static int sig_of(blst_p1_affine *out, const uint8_t *sig, size_t siglen) {
    if (!sig || siglen != TSIG_SIG_LEN) return 0;
    if (blst_p1_uncompress(out, sig) != BLST_SUCCESS) return 0;
    if (blst_p1_affine_is_inf(out) || !blst_p1_affine_in_g1(out)) return 0;
    return 1;
}

int tsig_verify(const tsig_key *k, const uint8_t *msg, size_t msglen,
                const uint8_t *sig, size_t siglen) {
    blst_p1_affine s;
    if (!k || !sig_of(&s, sig, siglen)) return 0;
    return blst_core_verify_pk_in_g2(&k->pk, &s, 1, msg, msglen, DST, DST_LEN,
                                     NULL, 0) == BLST_SUCCESS;
}

int tsig_combine(uint8_t out[TSIG_SIG_LEN], size_t t, const uint64_t *ids,
                 const uint8_t *const *shares, const size_t *sharelens,
                 size_t count) {
    if (t == 0 || count < t || !ids || !shares || !sharelens) return 0;
    for (size_t j = 0; j < t; j++) {
        if (ids[j] >= 0xffffffffu) return 0;
        for (size_t k = 0; k < j; k++)
            if (ids[j] == ids[k]) return 0;
    }
    blst_p1 acc;
    int have = 0;
    for (size_t j = 0; j < t; j++) {
        blst_p1_affine sa;
        if (!sig_of(&sa, shares[j], sharelens[j])) return 0;
        blst_fr num, den, xj, xk, d, l;
        uint64_t v[4] = {ids[j] + 1, 0, 0, 0};
        blst_fr_from_uint64(&xj, v);
        v[0] = 1;
        blst_fr_from_uint64(&num, v);
        den = num;
        for (size_t k = 0; k < t; k++) {
            if (k == j) continue;
            v[0] = ids[k] + 1;
            blst_fr_from_uint64(&xk, v);
            blst_fr_mul(&num, &num, &xk);
            blst_fr_sub(&d, &xk, &xj);
            blst_fr_mul(&den, &den, &d);
        }
        blst_fr_inverse(&den, &den);
        blst_fr_mul(&l, &num, &den);
        blst_scalar ls;
        blst_scalar_from_fr(&ls, &l);
        blst_p1 p, q;
        blst_p1_from_affine(&p, &sa);
        blst_p1_mult(&q, &p, ls.b, 255);
        if (!have) {
            acc = q;
            have = 1;
        } else {
            blst_p1_add_or_double(&acc, &acc, &q);
        }
    }
    blst_p1_compress(out, &acc);
    return 1;
}
