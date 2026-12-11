#include <lean/lean.h>
#include <openssl/evp.h>
#include <pthread.h>
#include <string.h>

static lean_obj_res mk_bytes(const unsigned char *p, size_t n) {
    lean_object *r = lean_alloc_sarray(1, n, n);
    if (n) memcpy(lean_sarray_cptr(r), p, n);
    return r;
}

static lean_obj_res empty_bytes(void) { return lean_alloc_sarray(1, 0, 0); }

static const EVP_MD *sha512_md;
static pthread_once_t sha512_once = PTHREAD_ONCE_INIT;
static void sha512_init(void) {
    sha512_md = EVP_MD_fetch(NULL, "SHA512", NULL);
    if (!sha512_md) sha512_md = EVP_sha512();
}

lean_obj_res livebft_sha512(b_lean_obj_arg msg) {
    pthread_once(&sha512_once, sha512_init);
    unsigned char out[64];
    unsigned int len = 0;
    if (!EVP_Digest(lean_sarray_cptr(msg), lean_sarray_size(msg), out, &len,
                    sha512_md, NULL) || len != 64)
        return empty_bytes();
    return mk_bytes(out, 64);
}

static EVP_PKEY *priv_of_seed(b_lean_obj_arg seed) {
    if (lean_sarray_size(seed) != 32) return NULL;
    return EVP_PKEY_new_raw_private_key(EVP_PKEY_ED25519, NULL,
                                        lean_sarray_cptr(seed), 32);
}

lean_obj_res livebft_ed25519_keypair_from_seed(b_lean_obj_arg seed) {
    EVP_PKEY *k = priv_of_seed(seed);
    if (!k) return empty_bytes();
    unsigned char pub[32];
    size_t len = sizeof pub;
    int ok = EVP_PKEY_get_raw_public_key(k, pub, &len) && len == 32;
    EVP_PKEY_free(k);
    return ok ? mk_bytes(pub, 32) : empty_bytes();
}

lean_obj_res livebft_ed25519_sign(b_lean_obj_arg seed, b_lean_obj_arg digest) {
    EVP_PKEY *k = priv_of_seed(seed);
    if (!k) return empty_bytes();
    EVP_MD_CTX *ctx = EVP_MD_CTX_new();
    unsigned char sig[64];
    size_t len = sizeof sig;
    int ok = ctx
        && EVP_DigestSignInit(ctx, NULL, NULL, NULL, k) == 1
        && EVP_DigestSign(ctx, sig, &len, lean_sarray_cptr(digest),
                          lean_sarray_size(digest)) == 1
        && len == 64;
    EVP_MD_CTX_free(ctx);
    EVP_PKEY_free(k);
    return ok ? mk_bytes(sig, 64) : empty_bytes();
}

uint8_t livebft_ed25519_verify(b_lean_obj_arg pub, b_lean_obj_arg digest,
                               b_lean_obj_arg sig) {
    if (lean_sarray_size(pub) != 32 || lean_sarray_size(sig) != 64) return 0;
    EVP_PKEY *k = EVP_PKEY_new_raw_public_key(EVP_PKEY_ED25519, NULL,
                                              lean_sarray_cptr(pub), 32);
    if (!k) return 0;
    EVP_MD_CTX *ctx = EVP_MD_CTX_new();
    int ok = ctx
        && EVP_DigestVerifyInit(ctx, NULL, NULL, NULL, k) == 1
        && EVP_DigestVerify(ctx, lean_sarray_cptr(sig), 64,
                            lean_sarray_cptr(digest),
                            lean_sarray_size(digest)) == 1;
    EVP_MD_CTX_free(ctx);
    EVP_PKEY_free(k);
    return ok ? 1 : 0;
}

#include <openssl/bn.h>
#include <openssl/x509.h>

static EVP_MD *md_of[2];
static pthread_once_t md_once = PTHREAD_ONCE_INIT;
static void md_init(void) {
    md_of[0] = EVP_MD_fetch(NULL, "MD5", NULL);
    md_of[1] = EVP_MD_fetch(NULL, "SHA1", NULL);
}

lean_obj_res livebft_md5(b_lean_obj_arg msg) {
    pthread_once(&md_once, md_init);
    unsigned char out[EVP_MAX_MD_SIZE];
    unsigned int len = 0;
    if (!md_of[0] || !EVP_Digest(lean_sarray_cptr(msg), lean_sarray_size(msg),
                                 out, &len, md_of[0], NULL))
        return empty_bytes();
    return mk_bytes(out, len);
}

lean_obj_res livebft_hmac(uint8_t alg, b_lean_obj_arg key, b_lean_obj_arg msg) {
    pthread_once(&md_once, md_init);
    if (alg > 1 || !md_of[alg]) return empty_bytes();
    const EVP_MD *md = md_of[alg];
    unsigned char k[64] = {0}, pad[64], inner[EVP_MAX_MD_SIZE], out[EVP_MAX_MD_SIZE];
    unsigned int ilen = 0, olen = 0;
    size_t klen = lean_sarray_size(key);
    if (klen > 64) {
        unsigned int hl = 0;
        if (!EVP_Digest(lean_sarray_cptr(key), klen, k, &hl, md, NULL))
            return empty_bytes();
    } else {
        memcpy(k, lean_sarray_cptr(key), klen);
    }
    EVP_MD_CTX *ctx = EVP_MD_CTX_new();
    int ok = ctx != NULL;
    for (int i = 0; i < 64; i++) pad[i] = k[i] ^ 0x36;
    ok = ok && EVP_DigestInit_ex(ctx, md, NULL)
            && EVP_DigestUpdate(ctx, pad, 64)
            && EVP_DigestUpdate(ctx, lean_sarray_cptr(msg), lean_sarray_size(msg))
            && EVP_DigestFinal_ex(ctx, inner, &ilen);
    for (int i = 0; i < 64; i++) pad[i] = k[i] ^ 0x5c;
    ok = ok && EVP_DigestInit_ex(ctx, md, NULL)
            && EVP_DigestUpdate(ctx, pad, 64)
            && EVP_DigestUpdate(ctx, inner, ilen)
            && EVP_DigestFinal_ex(ctx, out, &olen);
    EVP_MD_CTX_free(ctx);
    return ok ? mk_bytes(out, olen) : empty_bytes();
}

static lean_external_class *rsa_class;
static void rsa_finalize(void *p) { if (p) EVP_PKEY_free((EVP_PKEY *)p); }
static void rsa_foreach(void *p, b_lean_obj_arg f) { (void)p; (void)f; }
static pthread_once_t rsa_once = PTHREAD_ONCE_INIT;
static void rsa_class_init(void) {
    rsa_class = lean_register_external_class(rsa_finalize, rsa_foreach);
}

lean_obj_res livebft_rsa_priv(b_lean_obj_arg der) {
    pthread_once(&rsa_once, rsa_class_init);
    const unsigned char *p = lean_sarray_cptr(der);
    EVP_PKEY *k = d2i_AutoPrivateKey(NULL, &p, (long)lean_sarray_size(der));
    return lean_alloc_external(rsa_class, k);
}

lean_obj_res livebft_rsa_pub(b_lean_obj_arg der) {
    pthread_once(&rsa_once, rsa_class_init);
    const unsigned char *p = lean_sarray_cptr(der);
    EVP_PKEY *k = d2i_PUBKEY(NULL, &p, (long)lean_sarray_size(der));
    return lean_alloc_external(rsa_class, k);
}

uint8_t livebft_rsa_valid(b_lean_obj_arg key) {
    return lean_get_external_data(key) != NULL;
}

static const EVP_MD *sha1_md(void) { return md_of[1] ? md_of[1] : EVP_sha1(); }

lean_obj_res livebft_rsa_sign_sha1(b_lean_obj_arg key, b_lean_obj_arg msg) {
    EVP_PKEY *k = (EVP_PKEY *)lean_get_external_data(key);
    if (!k) return empty_bytes();
    unsigned char sig[512];
    size_t len = sizeof sig;
    pthread_once(&md_once, md_init);
    EVP_MD_CTX *ctx = EVP_MD_CTX_new();
    int ok = ctx
        && EVP_DigestSignInit(ctx, NULL, sha1_md(), NULL, k) == 1
        && EVP_DigestSign(ctx, sig, &len, lean_sarray_cptr(msg),
                          lean_sarray_size(msg)) == 1;
    EVP_MD_CTX_free(ctx);
    return ok ? mk_bytes(sig, len) : empty_bytes();
}

uint8_t livebft_rsa_verify_sha1(b_lean_obj_arg key, b_lean_obj_arg msg,
                                b_lean_obj_arg sig) {
    EVP_PKEY *k = (EVP_PKEY *)lean_get_external_data(key);
    if (!k) return 0;
    pthread_once(&md_once, md_init);
    EVP_MD_CTX *ctx = EVP_MD_CTX_new();
    int ok = ctx
        && EVP_DigestVerifyInit(ctx, NULL, sha1_md(), NULL, k) == 1
        && EVP_DigestVerify(ctx, lean_sarray_cptr(sig), lean_sarray_size(sig),
                            lean_sarray_cptr(msg), lean_sarray_size(msg)) == 1;
    EVP_MD_CTX_free(ctx);
    return ok ? 1 : 0;
}

static const char *DH_P_HEX =
    "FFFFFFFFFFFFFFFFC90FDAA22168C234C4C6628B80DC1CD1"
    "29024E088A67CC74020BBEA63B139B22514A08798E3404DD"
    "EF9519B3CD3A431B302B0A6DF25F14374FE1356D6D51C245"
    "E485B576625E7EC6F44C42E9A637ED6B0BFF5CB6F406B7ED"
    "EE386BFB5A899FA5AE9F24117C4B1FE649286651ECE65381"
    "FFFFFFFFFFFFFFFF";

lean_obj_res livebft_dh_shared_dec(b_lean_obj_arg priv, b_lean_obj_arg remote) {
    BIGNUM *p = NULL, *x = BN_bin2bn(lean_sarray_cptr(priv),
                                     (int)lean_sarray_size(priv), NULL);
    BIGNUM *y = BN_bin2bn(lean_sarray_cptr(remote), (int)lean_sarray_size(remote),
                          NULL);
    BIGNUM *r = BN_new();
    BN_CTX *ctx = BN_CTX_new();
    lean_obj_res out = empty_bytes();
    if (x && y && r && ctx && BN_hex2bn(&p, DH_P_HEX) && BN_mod_exp(r, y, x, p, ctx)) {
        char *dec = BN_bn2dec(r);
        if (dec) {
            lean_dec_ref(out);
            out = mk_bytes((const unsigned char *)dec, strlen(dec));
            OPENSSL_free(dec);
        }
    }
    BN_free(p); BN_free(x); BN_free(y); BN_free(r); BN_CTX_free(ctx);
    return out;
}
