#include <lean/lean.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

void lean_initialize_runtime_module(void);
lean_obj_res livebft_md5(b_lean_obj_arg msg);
lean_obj_res livebft_hmac(uint8_t alg, b_lean_obj_arg key, b_lean_obj_arg msg);
lean_obj_res livebft_rsa_priv(b_lean_obj_arg der);
lean_obj_res livebft_rsa_pub(b_lean_obj_arg der);
uint8_t livebft_rsa_valid(b_lean_obj_arg key);
lean_obj_res livebft_rsa_sign_sha1(b_lean_obj_arg key, b_lean_obj_arg msg);
uint8_t livebft_rsa_verify_sha1(b_lean_obj_arg key, b_lean_obj_arg msg,
                                b_lean_obj_arg sig);
lean_obj_res livebft_dh_shared_dec(b_lean_obj_arg priv, b_lean_obj_arg remote);

static int hexval(int c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    return -1;
}
static lean_object *unhex(const char *s) {
    if (!s || !strcmp(s, "-")) return lean_alloc_sarray(1, 0, 0);
    size_t n = strlen(s) / 2;
    lean_object *o = lean_alloc_sarray(1, n, n);
    uint8_t *p = lean_sarray_cptr(o);
    for (size_t i = 0; i < n; i++) p[i] = (uint8_t)(hexval(s[2 * i]) << 4 | hexval(s[2 * i + 1]));
    return o;
}
static void puthex(lean_object *o) {
    size_t n = lean_sarray_size(o);
    if (!n) { puts("-"); return; }
    const uint8_t *p = lean_sarray_cptr(o);
    for (size_t i = 0; i < n; i++) printf("%02x", p[i]);
    putchar('\n');
}

int main(void) {
    lean_initialize_runtime_module();
    size_t cap = 1 << 24;
    char *line = malloc(cap);
    while (fgets(line, (int)cap, stdin)) {
        line[strcspn(line, "\n")] = 0;
        char *save = NULL, *op = strtok_r(line, " ", &save);
        if (!op) continue;
        char *a = strtok_r(NULL, " ", &save), *b = strtok_r(NULL, " ", &save),
             *c = strtok_r(NULL, " ", &save);
        if (!strcmp(op, "md5")) {
            lean_object *m = unhex(a), *r = livebft_md5(m);
            puthex(r); lean_dec(r); lean_dec(m);
        } else if (!strcmp(op, "hmac")) {
            lean_object *k = unhex(b), *m = unhex(c);
            lean_object *r = livebft_hmac((uint8_t)atoi(a), k, m);
            puthex(r); lean_dec(r); lean_dec(k); lean_dec(m);
        } else if (!strcmp(op, "dh")) {
            lean_object *x = unhex(a), *y = unhex(b), *r = livebft_dh_shared_dec(x, y);
            puthex(r); lean_dec(r); lean_dec(x); lean_dec(y);
        } else if (!strcmp(op, "rsasign")) {
            lean_object *d = unhex(a), *k = livebft_rsa_priv(d), *m = unhex(b);
            lean_object *r = livebft_rsa_sign_sha1(k, m);
            puthex(r); lean_dec(r); lean_dec(m); lean_dec(k); lean_dec(d);
        } else if (!strcmp(op, "rsaverify")) {
            lean_object *d = unhex(a), *k = livebft_rsa_pub(d), *m = unhex(b), *s = unhex(c);
            printf("%u\n", livebft_rsa_verify_sha1(k, m, s));
            lean_dec(s); lean_dec(m); lean_dec(k); lean_dec(d);
        } else if (!strcmp(op, "rsavalid")) {
            lean_object *d = unhex(a);
            lean_object *k = b && !strcmp(b, "priv") ? livebft_rsa_priv(d) : livebft_rsa_pub(d);
            printf("%u\n", livebft_rsa_valid(k));
            lean_dec(k); lean_dec(d);
        } else {
            printf("? %s\n", op);
        }
        fflush(stdout);
    }
    free(line);
    return 0;
}
