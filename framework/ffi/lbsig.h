#ifndef LBSIG_H
#define LBSIG_H
#include <stddef.h>
#include <stdint.h>

typedef struct lb_key lb_key;

lb_key *lb_key_new(const uint8_t *pub, size_t len);
void lb_key_free(lb_key *k);

int lb_verify(const lb_key *k, const uint8_t *m, size_t mlen,
              const uint8_t *sig, size_t siglen);

void lb_sign(const uint8_t *seed, const uint8_t *pub, const uint8_t *m,
             size_t mlen, uint8_t sig[64]);

#endif
