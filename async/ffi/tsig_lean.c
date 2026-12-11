#include <lean/lean.h>
#include <pthread.h>
#include <stdlib.h>
#include "tsig.h"

static lean_obj_res empty_bytes(void) { return lean_alloc_sarray(1, 0, 0); }

static size_t nat_of(b_lean_obj_arg n) {
    return lean_is_scalar(n) ? lean_unbox(n) : (size_t)-1;
}

static lean_external_class *key_class;

static void key_finalize(void *p) { tsig_key_free((tsig_key *)p); }
static void key_foreach(void *p, b_lean_obj_arg f) { (void)p; (void)f; }

static pthread_once_t key_class_once = PTHREAD_ONCE_INIT;
static void key_class_init(void) {
    key_class = lean_register_external_class(key_finalize, key_foreach);
}

lean_obj_res livebft_tsig_share_secret(b_lean_obj_arg seed, b_lean_obj_arg t,
                                       b_lean_obj_arg n, b_lean_obj_arg i) {
    lean_object *r = lean_alloc_sarray(1, TSIG_SK_LEN, TSIG_SK_LEN);
    if (!tsig_share_secret(lean_sarray_cptr(r), lean_sarray_cptr(seed),
                           lean_sarray_size(seed), nat_of(t), nat_of(n),
                           nat_of(i))) {
        lean_dec(r);
        return empty_bytes();
    }
    return r;
}

lean_obj_res livebft_tsig_group_key(b_lean_obj_arg seed, b_lean_obj_arg t,
                                    b_lean_obj_arg n) {
    lean_object *r = lean_alloc_sarray(1, TSIG_PK_LEN, TSIG_PK_LEN);
    if (!tsig_group_key(lean_sarray_cptr(r), lean_sarray_cptr(seed),
                        lean_sarray_size(seed), nat_of(t), nat_of(n))) {
        lean_dec(r);
        return empty_bytes();
    }
    return r;
}

lean_obj_res livebft_tsig_public_key(b_lean_obj_arg sk) {
    lean_object *r = lean_alloc_sarray(1, TSIG_PK_LEN, TSIG_PK_LEN);
    if (!tsig_public_key(lean_sarray_cptr(r), lean_sarray_cptr(sk),
                         lean_sarray_size(sk))) {
        lean_dec(r);
        return empty_bytes();
    }
    return r;
}

lean_obj_res livebft_tsig_sign(b_lean_obj_arg sk, b_lean_obj_arg digest) {
    lean_object *r = lean_alloc_sarray(1, TSIG_SIG_LEN, TSIG_SIG_LEN);
    if (!tsig_sign(lean_sarray_cptr(r), lean_sarray_cptr(sk),
                   lean_sarray_size(sk), lean_sarray_cptr(digest),
                   lean_sarray_size(digest))) {
        lean_dec(r);
        return empty_bytes();
    }
    return r;
}

lean_obj_res livebft_tsig_prepare(b_lean_obj_arg pub) {
    pthread_once(&key_class_once, key_class_init);
    tsig_key *k = tsig_key_new(lean_sarray_cptr(pub), lean_sarray_size(pub));
    return lean_alloc_external(key_class, k);
}

uint8_t livebft_tsig_verify_prepared(b_lean_obj_arg key, b_lean_obj_arg digest,
                                     b_lean_obj_arg sig) {
    return (uint8_t)tsig_verify((const tsig_key *)lean_get_external_data(key),
                                lean_sarray_cptr(digest),
                                lean_sarray_size(digest), lean_sarray_cptr(sig),
                                lean_sarray_size(sig));
}

lean_obj_res livebft_tsig_combine(b_lean_obj_arg t, b_lean_obj_arg ids,
                                  b_lean_obj_arg shares) {
    size_t tt = nat_of(t);
    size_t count = lean_array_size(ids);
    if (tt == 0 || tt == (size_t)-1 || count != lean_array_size(shares) ||
        count < tt || count > 0x10000)
        return empty_bytes();
    uint64_t *idv = malloc(tt * sizeof *idv);
    const uint8_t **sv = malloc(tt * sizeof *sv);
    size_t *lv = malloc(tt * sizeof *lv);
    lean_object *r = NULL;
    if (!idv || !sv || !lv) goto out;
    for (size_t j = 0; j < tt; j++) {
        lean_object *id = lean_array_get_core(ids, j);
        if (!lean_is_scalar(id)) goto out;
        idv[j] = (uint64_t)lean_unbox(id);
        lean_object *s = lean_array_get_core(shares, j);
        sv[j] = lean_sarray_cptr(s);
        lv[j] = lean_sarray_size(s);
    }
    r = lean_alloc_sarray(1, TSIG_SIG_LEN, TSIG_SIG_LEN);
    if (!tsig_combine(lean_sarray_cptr(r), tt, idv, sv, lv, tt)) {
        lean_dec(r);
        r = NULL;
    }
out:
    free(idv);
    free(sv);
    free(lv);
    return r ? r : empty_bytes();
}
