#include <lean/lean.h>
#include <pthread.h>
#include "lbsig.h"

static lean_external_class *key_class;

static void key_finalize(void *p) { lb_key_free((lb_key *)p); }
static void key_foreach(void *p, b_lean_obj_arg f) { (void)p; (void)f; }

static pthread_once_t key_class_once = PTHREAD_ONCE_INIT;
static void key_class_init(void) {
    key_class = lean_register_external_class(key_finalize, key_foreach);
}

lean_obj_res livebft_ed25519_prepare(b_lean_obj_arg pub) {
    pthread_once(&key_class_once, key_class_init);
    lb_key *k = lb_key_new(lean_sarray_cptr(pub), lean_sarray_size(pub));
    return lean_alloc_external(key_class, k);
}

uint8_t livebft_ed25519_verify_prepared(b_lean_obj_arg key, b_lean_obj_arg digest,
                                        b_lean_obj_arg sig) {
    return (uint8_t)lb_verify((const lb_key *)lean_get_external_data(key),
                              lean_sarray_cptr(digest), lean_sarray_size(digest),
                              lean_sarray_cptr(sig), lean_sarray_size(sig));
}

lean_obj_res livebft_ed25519_sign_fast(b_lean_obj_arg seed, b_lean_obj_arg pub,
                                       b_lean_obj_arg digest) {
    if (lean_sarray_size(seed) != 32 || lean_sarray_size(pub) != 32)
        return lean_alloc_sarray(1, 0, 0);
    lean_object *r = lean_alloc_sarray(1, 64, 64);
    lb_sign(lean_sarray_cptr(seed), lean_sarray_cptr(pub), lean_sarray_cptr(digest),
            lean_sarray_size(digest), lean_sarray_cptr(r));
    return r;
}
