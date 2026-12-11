#ifndef TSIG_H
#define TSIG_H
#include <stddef.h>
#include <stdint.h>

#define TSIG_SEED_LEN 32
#define TSIG_SK_LEN 32
#define TSIG_PK_LEN 96
#define TSIG_SIG_LEN 48

#define TSIG_DST "LIVEBFT-TSIG-BLS12381G1_XMD:SHA-256_SSWU_RO_"

int tsig_share_secret(uint8_t out[TSIG_SK_LEN], const uint8_t *seed,
                      size_t seedlen, size_t t, size_t n, size_t i);

int tsig_group_key(uint8_t out[TSIG_PK_LEN], const uint8_t *seed,
                   size_t seedlen, size_t t, size_t n);

int tsig_public_key(uint8_t out[TSIG_PK_LEN], const uint8_t *sk,
                    size_t sklen);

int tsig_sign(uint8_t out[TSIG_SIG_LEN], const uint8_t *sk, size_t sklen,
              const uint8_t *msg, size_t msglen);

typedef struct tsig_key tsig_key;
tsig_key *tsig_key_new(const uint8_t *pub, size_t publen);
void tsig_key_free(tsig_key *k);

int tsig_verify(const tsig_key *k, const uint8_t *msg, size_t msglen,
                const uint8_t *sig, size_t siglen);

int tsig_combine(uint8_t out[TSIG_SIG_LEN], size_t t, const uint64_t *ids,
                 const uint8_t *const *shares, const size_t *sharelens,
                 size_t count);

#endif
