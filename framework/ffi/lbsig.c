#include "lbsig.h"
#include <stdlib.h>
#include <string.h>
#include <openssl/sha.h>

#define ED25519_SUFFIX _lbdonna
#include "ed25519.c"

struct lb_key {
    uint8_t pub[32];
    int ok;
    ge25519_pniels pre[S1_TABLE_SIZE];
};

static int s_canonical(const uint8_t *s) {
    static const uint8_t l_low[16] = {
        0xED, 0xD3, 0xF5, 0x5C, 0x1A, 0x63, 0x12, 0x58, 0xD6, 0x9C, 0xF7, 0xA2,
        0xDE, 0xF9, 0xDE, 0x14 };
    int i;
    if (s[31] > 0x10) return 0;
    if (s[31] == 0x10) {
        for (i = 16; i < 31; i++) if (s[i]) return 0;
        for (i = 15; i >= 0; i--) {
            if (s[i] < l_low[i]) break;
            if (s[i] > l_low[i]) return 0;
        }
        if (i < 0) return 0;
    }
    return 1;
}

static void make_table(ge25519_pniels pre[S1_TABLE_SIZE], const ge25519 *p) {
    ge25519 d;
    int i;
    ge25519_double(&d, p);
    ge25519_full_to_pniels(pre, p);
    for (i = 0; i < S1_TABLE_SIZE - 1; i++)
        ge25519_pnielsadd(&pre[i + 1], &d, &pre[i]);
}

static void dsm_pre(ge25519 *r, const ge25519_pniels pre1[S1_TABLE_SIZE],
                    const bignum256modm s1, const bignum256modm s2) {
    signed char slide1[256], slide2[256];
    ge25519_p1p1 t;
    int32_t i;
    contract256_slidingwindow_modm(slide1, s1, S1_SWINDOWSIZE);
    contract256_slidingwindow_modm(slide2, s2, S2_SWINDOWSIZE);
    memset(r, 0, sizeof(ge25519));
    r->y[0] = 1;
    r->z[0] = 1;
    i = 255;
    while ((i >= 0) && !(slide1[i] | slide2[i])) i--;
    for (; i >= 0; i--) {
        ge25519_double_p1p1(&t, r);
        if (slide1[i]) {
            ge25519_p1p1_to_full(r, &t);
            ge25519_pnielsadd_p1p1(&t, r, &pre1[abs(slide1[i]) / 2],
                                   (unsigned char)slide1[i] >> 7);
        }
        if (slide2[i]) {
            ge25519_p1p1_to_full(r, &t);
            ge25519_nielsadd2_p1p1(&t, r,
                &ge25519_niels_sliding_multiples[abs(slide2[i]) / 2],
                (unsigned char)slide2[i] >> 7);
        }
        ge25519_p1p1_to_partial(r, &t);
    }
}

lb_key *lb_key_new(const uint8_t *pub, size_t len) {
    lb_key *k;
    ge25519 negA;
    if (len != 32) return NULL;
    k = aligned_alloc(64, (sizeof(lb_key) + 63) & ~(size_t)63);
    if (!k) return NULL;
    memset(k, 0, sizeof *k);
    memcpy(k->pub, pub, 32);
    k->ok = ge25519_unpack_negative_vartime(&negA, pub);
    if (k->ok) make_table(k->pre, &negA);
    return k;
}

void lb_key_free(lb_key *k) { free(k); }

static void hram_of(bignum256modm h, const uint8_t *sig, const uint8_t *pub,
                    const uint8_t *m, size_t mlen) {
    hash_512bits hash;
    SHA512_CTX c;
    SHA512_Init(&c);
    SHA512_Update(&c, sig, 32);
    SHA512_Update(&c, pub, 32);
    SHA512_Update(&c, m, mlen);
    SHA512_Final(hash, &c);
    expand256_modm(h, hash, 64);
}

int lb_verify(const lb_key *k, const uint8_t *m, size_t mlen,
              const uint8_t *sig, size_t siglen) {
    bignum256modm h, s;
    ge25519 R;
    unsigned char check[32];
    if (!k || !k->ok || siglen != 64 || !s_canonical(sig + 32)) return 0;
    hram_of(h, sig, k->pub, m, mlen);
    expand256_modm(s, sig + 32, 32);
    dsm_pre(&R, k->pre, h, s);
    ge25519_pack(check, &R);
    return memcmp(check, sig, 32) == 0;
}

void lb_sign(const uint8_t *seed, const uint8_t *pub, const uint8_t *m,
             size_t mlen, uint8_t sig[64]) {
    ed25519_sign_lbdonna(m, mlen, seed, pub, sig);
}
