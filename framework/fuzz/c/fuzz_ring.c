#include "common.h"
#include <openssl/evp.h>
#include <openssl/rsa.h>
#include <openssl/x509.h>

#define now_ns pr_now_ns
static _Atomic uint64_t g_jobs_allocated;
static void *ring_counted_alloc(size_t a, size_t s) {
    atomic_fetch_add(&g_jobs_allocated, 1);
    return aligned_alloc(a, s);
}
#define aligned_alloc(a, s) ring_counted_alloc(a, s)
#ifndef POOLRING_C
#define POOLRING_C "../../ffi/poolring.c"
#endif
#include POOLRING_C
#undef aligned_alloc
#undef now_ns
#undef ADD
#undef LD

lean_obj_res livebft_ed25519_prepare(b_lean_obj_arg pub);
lean_obj_res livebft_sha512(b_lean_obj_arg msg);
lean_obj_res livebft_ed25519_keypair_from_seed(b_lean_obj_arg seed);
lean_obj_res livebft_ed25519_sign(b_lean_obj_arg seed, b_lean_obj_arg digest);
uint8_t livebft_ed25519_verify(b_lean_obj_arg pub, b_lean_obj_arg digest,
                               b_lean_obj_arg sig);
lean_obj_res livebft_rsa_pub(b_lean_obj_arg der);
lean_obj_res livebft_rsa_priv(b_lean_obj_arg der);
lean_obj_res livebft_rsa_sign_sha1(b_lean_obj_arg key, b_lean_obj_arg msg);

static lean_object *mk(const uint8_t *p, size_t n) {
    lean_object *r = lean_alloc_sarray(1, n, n);
    if (n) memcpy(lean_sarray_cptr(r), p, n);
    return r;
}
static int bytes_eq(b_lean_obj_arg a, b_lean_obj_arg b) {
    return lean_sarray_size(a) == lean_sarray_size(b) &&
           !memcmp(lean_sarray_cptr(a), lean_sarray_cptr(b), lean_sarray_size(a));
}
static int rc_is_one(lean_object *o) {
    int rc = o->m_rc;
    return rc == 1 || rc == -1;
}

enum { NKEYS = 4, NRSA = 2 };
static lean_object *g_seed[NKEYS], *g_pub[NKEYS], *g_pkey[NKEYS];
static lean_object *g_badseed, *g_badpub, *g_badpkey;
static lean_object *g_rpub[NRSA], *g_rpriv[NRSA], *g_rbad;

static lean_object *der_obj(EVP_PKEY *k, int pub) {
    unsigned char *der = NULL;
    int n = pub ? i2d_PUBKEY(k, &der) : i2d_PrivateKey(k, &der);
    if (n <= 0) fail("DER encoding failed");
    lean_object *o = mk(der, (size_t)n);
    OPENSSL_free(der);
    return o;
}

static void keys_init(void) {
    for (int i = 0; i < NKEYS; i++) {
        uint8_t s[32];
        for (int j = 0; j < 32; j++) s[j] = (uint8_t)(i * 37 + j * 11 + 1);
        g_seed[i] = mk(s, 32);
        g_pub[i] = livebft_ed25519_keypair_from_seed(g_seed[i]);
        CHECK(lean_sarray_size(g_pub[i]) == 32, "keypair");
        g_pkey[i] = livebft_ed25519_prepare(g_pub[i]);
        lean_mark_mt(g_pkey[i]);
        lean_mark_mt(g_seed[i]);
        lean_mark_mt(g_pub[i]);
    }
    uint8_t z[31] = {7};
    g_badseed = mk(z, 31); lean_mark_mt(g_badseed);
    g_badpub = mk(z, 31); lean_mark_mt(g_badpub);
    g_badpkey = livebft_ed25519_prepare(g_badpub); lean_mark_mt(g_badpkey);
    for (int i = 0; i < NRSA; i++) {
        EVP_PKEY *k = EVP_RSA_gen(1024);
        if (!k) fail("EVP_RSA_gen");
        lean_object *dp = der_obj(k, 1), *dq = der_obj(k, 0);
        g_rpub[i] = livebft_rsa_pub(dp);
        g_rpriv[i] = livebft_rsa_priv(dq);
        lean_dec(dp); lean_dec(dq);
        EVP_PKEY_free(k);
        lean_mark_mt(g_rpub[i]);
        lean_mark_mt(g_rpriv[i]);
    }
    uint8_t junk[40] = {0x30, 0x01};
    lean_object *dj = mk(junk, sizeof junk);
    g_rbad = livebft_rsa_pub(dj);
    lean_dec(dj);
    lean_mark_mt(g_rbad);
}

enum { JV = 0, JS = 1, JR = 2 };
typedef struct {
    lean_object *h;
    int kind;
    uint8_t want_ok;
    lean_object *want_sig;
} held;

static held *g_held;
static size_t g_nheld, g_capheld;
static lean_object **g_kept;
static size_t g_nkept, g_capkept;
static pthread_mutex_t g_keptmu = PTHREAD_MUTEX_INITIALIZER;

static void keep(lean_object *o) {
    pthread_mutex_lock(&g_keptmu);
    if (g_nkept == g_capkept) {
        g_capkept = g_capkept ? 2 * g_capkept : 1024;
        g_kept = realloc(g_kept, g_capkept * sizeof *g_kept);
    }
    g_kept[g_nkept++] = o;
    pthread_mutex_unlock(&g_keptmu);
}
static void hold(held x) {
    if (g_nheld == g_capheld) {
        g_capheld = g_capheld ? 2 * g_capheld : 256;
        g_held = realloc(g_held, g_capheld * sizeof *g_held);
    }
    g_held[g_nheld++] = x;
}
static held take(size_t i) {
    held x = g_held[i];
    g_held[i] = g_held[--g_nheld];
    return x;
}

enum { NWD = 8 };
static _Atomic uint64_t g_wdl[NWD];
static const char *_Atomic g_wdw[NWD];
static _Atomic int g_wdn;
static __thread int t_wd = -1;
static void *ring_wd(void *a) {
    (void)a;
    for (;;) {
        usleep(50000);
        for (int i = 0; i < NWD; i++) {
            uint64_t d = atomic_load(&g_wdl[i]);
            if (d && now_ns() > d) {
                fprintf(stderr, "\n*** HANG: %s did not return in time\n",
                        atomic_load(&g_wdw[i]));
                fflush(stderr);
                abort();
            }
        }
    }
    return NULL;
}
static void twd_arm(const char *what, unsigned ms) {
    if (t_wd < 0) t_wd = atomic_fetch_add(&g_wdn, 1);
    if (t_wd >= NWD) fail("more threads than watchdog slots");
    atomic_store(&g_wdw[t_wd], what);
    atomic_store(&g_wdl[t_wd], now_ns() + (uint64_t)ms * 1000000ull);
}
static void twd_disarm(void) { atomic_store(&g_wdl[t_wd], 0); }

static void check_answer(const held *x, const char *who) {
    twd_arm(who, 5000);
    if (x->kind == JS) {
        lean_object *b = livebft_ring_get_bytes(x->h);
        CHECK(bytes_eq(b, x->want_sig), "%s: signature of %zu bytes differs from "
              "the direct one (%zu bytes)", who, lean_sarray_size(b),
              lean_sarray_size(x->want_sig));
        lean_dec(b);
    } else {
        uint8_t ok = livebft_ring_get_bool(x->h);
        CHECK(ok == x->want_ok, "%s: %s check answered %u, the direct one %u",
              who, x->kind == JR ? "RSA" : "ed25519", ok, x->want_ok);
    }
    twd_disarm();
    CHECK(livebft_ring_is_done(x->h), "%s: not done after a force", who);
}
#ifdef __SANITIZE_THREAD__
void __tsan_acquire(void *addr);
void __tsan_release(void *addr);
#endif
static void drop_handle(lean_object *h) {
#ifdef __SANITIZE_THREAD__
    __tsan_release(h);
    __tsan_acquire(h);
#endif
    lean_dec(h);
}
static void drop_held(held *x) {
    drop_handle(x->h);
    if (x->want_sig) lean_dec(x->want_sig);
}

enum { NEGRESS = 2 };
static held g_eq[1024];
static size_t g_eqn;
static int g_ebusy;
static pthread_mutex_t g_emu = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t g_ecv = PTHREAD_COND_INITIALIZER, g_eidle = PTHREAD_COND_INITIALIZER;
static lean_object **g_late;
static size_t g_laten, g_latecap;

static void *egress(void *a) {
    (void)a;
    for (;;) {
        pthread_mutex_lock(&g_emu);
        while (!g_eqn) pthread_cond_wait(&g_ecv, &g_emu);
        held x = g_eq[--g_eqn];
        g_ebusy++;
        pthread_mutex_unlock(&g_emu);
        if (((uintptr_t)x.h >> 6) & 1) {
            uint64_t t0 = now_ns();
            while (!livebft_ring_is_done(x.h) && now_ns() - t0 < 2000000) sched_yield();
        }
        check_answer(&x, "egress force");
        drop_handle(x.h);
        pthread_mutex_lock(&g_emu);
        if (x.want_sig) {
            if (g_laten == g_latecap) {
                g_latecap = g_latecap ? 2 * g_latecap : 1024;
                g_late = realloc(g_late, g_latecap * sizeof *g_late);
            }
            g_late[g_laten++] = x.want_sig;
        }
        g_ebusy--;
        if (!g_eqn && !g_ebusy) pthread_cond_broadcast(&g_eidle);
        pthread_mutex_unlock(&g_emu);
    }
    return NULL;
}
static void egress_give(held x) {
    lean_mark_mt(x.h);
    if (x.want_sig) lean_mark_mt(x.want_sig);
    pthread_mutex_lock(&g_emu);
    while (g_eqn == sizeof g_eq / sizeof g_eq[0]) {
        pthread_mutex_unlock(&g_emu);
        sched_yield();
        pthread_mutex_lock(&g_emu);
    }
    g_eq[g_eqn++] = x;
    pthread_cond_signal(&g_ecv);
    pthread_mutex_unlock(&g_emu);
}
static void egress_wait_idle(void) {
    pthread_mutex_lock(&g_emu);
    while (g_eqn || g_ebusy) pthread_cond_wait(&g_eidle, &g_emu);
    for (size_t i = 0; i < g_laten; i++) lean_dec(g_late[i]);
    g_laten = 0;
    pthread_mutex_unlock(&g_emu);
}

typedef struct { uint32_t n, seed; int done; int drain; } ing_req;
static ing_req g_ireq;
static int g_ipending;
static held g_iout[64];
static size_t g_iout_n;
static pthread_mutex_t g_imu = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t g_icv = PTHREAD_COND_INITIALIZER;
static uint64_t g_q1_free_len;

static uint64_t free_len(pr_q *q) {
    uint64_t n = 0;
    for (pr_job *j = q->free_list; j; j = j->next)
        if (++n > (1u << 26)) fail("free list of queue %s has a cycle",
                                   q == &Q0 ? "Q0" : "Q1");
    return n;
}

static uint32_t xs(uint32_t *s) { *s ^= *s << 13; *s ^= *s >> 17; *s ^= *s << 5; return *s; }

static held rsa_job(uint32_t *s, int ingress) {
    size_t len = xs(s) % 600;
    uint8_t *buf = malloc(len + 1);
    for (size_t i = 0; i < len; i++) buf[i] = (uint8_t)xs(s);
    lean_object *msg = mk(buf, len);
    free(buf);
    int k = xs(s) % NRSA, how = xs(s) % 6;
    lean_object *key = how == 5 ? g_rbad : g_rpub[k];
    lean_object *sig = livebft_rsa_sign_sha1(g_rpriv[k], msg);
    if (how == 1 && lean_sarray_size(sig)) {
        lean_object *c = mk(lean_sarray_cptr(sig), lean_sarray_size(sig));
        lean_sarray_cptr(c)[xs(s) % lean_sarray_size(c)] ^= (uint8_t)(1 + xs(s) % 255);
        lean_dec(sig);
        sig = c;
    } else if (how == 2) {
        lean_object *c = mk(lean_sarray_cptr(sig), xs(s) % (lean_sarray_size(sig) + 1));
        lean_dec(sig);
        sig = c;
    }
    held x = { NULL, JR, livebft_rsa_verify_sha1(key, msg, sig), NULL };
    x.h = livebft_ring_rsa_verify(key, msg, sig, (uint8_t)ingress);
    keep(msg);
    keep(sig);
    return x;
}

static void *ingress(void *a) {
    (void)a;
    for (;;) {
        pthread_mutex_lock(&g_imu);
        while (!g_ipending) pthread_cond_wait(&g_icv, &g_imu);
        ing_req r = g_ireq;
        pthread_mutex_unlock(&g_imu);
        if (r.drain) {
            livebft_ring_flush_ingress();
            g_q1_free_len = free_len(&Q1);
        } else {
            uint32_t s = r.seed | 1;
            for (uint32_t i = 0; i < r.n; i++) g_iout[g_iout_n++] = rsa_job(&s, 1);
            livebft_ring_flush_ingress();
        }
        pthread_mutex_lock(&g_imu);
        g_ipending = 0;
        pthread_cond_broadcast(&g_icv);
        pthread_mutex_unlock(&g_imu);
    }
    return NULL;
}
static void ingress_run(ing_req r) {
    pthread_mutex_lock(&g_imu);
    g_ireq = r;
    g_ipending = 1;
    pthread_cond_broadcast(&g_icv);
    while (g_ipending) pthread_cond_wait(&g_icv, &g_imu);
    pthread_mutex_unlock(&g_imu);
}

static int g_ingress_allowed = 1;
static void setup(void) {
    static int done;
    if (done) return;
    done = 1;
    const char *e;
    uint32_t threads = (e = getenv("RINGFUZZ_THREADS")) ? (uint32_t)atoi(e) : 3;
    uint32_t spin = (e = getenv("RINGFUZZ_SPIN_US")) ? (uint32_t)atoi(e) : 0;
    uint32_t grace = (e = getenv("RINGFUZZ_GRACE_US")) ? (uint32_t)atoi(e) : 20;
    uint32_t spinners = (e = getenv("RINGFUZZ_SPINNERS")) ? (uint32_t)atoi(e) : 0;
    if ((e = getenv("RINGFUZZ_INGRESS")) && *e == '0') g_ingress_allowed = 0;
    livebft_pool_mark_producer();
    livebft_ring_start(threads, spin, grace, spinners, 1, 1);
    keys_init();
    pthread_t t;
    pthread_create(&t, NULL, ring_wd, NULL);
    pthread_detach(t);
    for (int i = 0; i < NEGRESS; i++) {
        pthread_create(&t, NULL, egress, NULL);
        pthread_detach(t);
    }
    pthread_create(&t, NULL, ingress, NULL);
    pthread_detach(t);
}

static size_t msg_len(inbuf *in) {
    uint8_t c = in_u8(in);
    switch (c % 8) {
    case 0: return 0;
    case 1: case 2: case 3: return c % 64;
    case 4: case 5: return in_u16(in) % 4096;
    case 6: return in_u16(in);
    default: return (c & 0xf0) == 0xf0 ? (1u << 20) : in_u16(in) % 20000;
    }
}
static lean_object *mk_msg(inbuf *in, size_t len) {
    lean_object *m = lean_alloc_sarray(1, len, len);
    uint32_t s = in_u32(in) | 1;
    uint8_t *p = lean_sarray_cptr(m);
    for (size_t i = 0; i < len; i++) p[i] = (uint8_t)(i < 16 ? xs(&s) : p[i - 16] ^ (uint8_t)i);
    return m;
}
static void churn(size_t len) {
    lean_object *g[4];
    for (int i = 0; i < 4; i++) {
        g[i] = lean_alloc_sarray(1, len, len);
        memset(lean_sarray_cptr(g[i]), 0xa5 + i, len);
    }
    for (int i = 0; i < 4; i++) lean_dec(g[i]);
}

static held verify_job(inbuf *in, int *dropped_own) {
    size_t len = msg_len(in);
    lean_object *msg = mk_msg(in, len);
    uint8_t how = in_u8(in);
    int k = how % NKEYS, kk = (how >> 2) % NKEYS;
    lean_object *dg = livebft_sha512(msg);
    lean_object *sig;
    switch ((how >> 4) % 8) {
    case 0: {
        lean_object *o = mk((const uint8_t *)"other", 5), *od = livebft_sha512(o);
        sig = livebft_ed25519_sign(g_seed[k], od);
        lean_dec(o); lean_dec(od);
        break;
    }
    case 1: {
        lean_object *s0 = livebft_ed25519_sign(g_seed[k], dg);
        sig = mk(lean_sarray_cptr(s0), 64);
        lean_sarray_cptr(sig)[in_u8(in) % 64] ^= (uint8_t)(1 + in_u8(in) % 255);
        lean_dec(s0);
        break;
    }
    case 2: {
        lean_object *s0 = livebft_ed25519_sign(g_seed[k], dg);
        size_t n = in_u8(in) % 2 ? in_u8(in) % 64 : 65 + in_u8(in) % 8;
        uint8_t tmp[80] = {0};
        memcpy(tmp, lean_sarray_cptr(s0), 64);
        sig = mk(tmp, n);
        lean_dec(s0);
        break;
    }
    default:
        sig = livebft_ed25519_sign(g_seed[k], dg);
    }
    int bad = (how >> 7) & 1 && (in_u8(in) & 7) == 0;
    lean_object *pkey = bad ? g_badpkey : g_pkey[(how & 0x40) ? kk : k];
    lean_object *pub = bad ? g_badpub : g_pub[(how & 0x40) ? kk : k];
    held x = { NULL, JV, livebft_ed25519_verify(pub, dg, sig), NULL };
    lean_dec(dg);
    x.h = livebft_ring_verify(pkey, msg, sig);
    if (in_u8(in) % 3 == 0) {
        lean_dec(msg);
        lean_dec(sig);
        churn(len);
        *dropped_own = 1;
    } else {
        keep(msg);
        keep(sig);
    }
    return x;
}

static held sign_job(inbuf *in, int *dropped_own) {
    size_t len = msg_len(in);
    lean_object *msg = mk_msg(in, len);
    uint8_t how = in_u8(in);
    int k = how % NKEYS;
    uint8_t hash = (how >> 2) & 1;
    lean_object *seed = g_seed[k], *pub = g_pub[k];
    if ((how >> 3) % 16 == 0) seed = g_badseed;
    if ((how >> 3) % 16 == 1) pub = g_badpub;
    held x = { NULL, JS, 0, NULL };
    if (lean_sarray_size(seed) != 32 || lean_sarray_size(pub) != 32)
        x.want_sig = lean_alloc_sarray(1, 0, 0);
    else if (hash) {
        lean_object *dg = livebft_sha512(msg);
        x.want_sig = livebft_ed25519_sign(seed, dg);
        lean_dec(dg);
    } else
        x.want_sig = livebft_ed25519_sign(seed, msg);
    x.h = livebft_ring_sign(seed, pub, msg, hash);
    if (in_u8(in) % 3 == 0) {
        lean_dec(msg);
        churn(len);
        *dropped_own = 1;
    } else
        keep(msg);
    return x;
}

static int g_ingress_used;

int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size) {
    setup();
    inbuf in = { data, size, 0 };
    uint8_t cfg = in_u8(&in);
    help_on = cfg & 1;
    eager_wake = (cfg >> 1) & 1;
    int use_ingress = g_ingress_allowed && ((cfg >> 2) & 1);
    if (use_ingress && !q1_on) livebft_ring_ingress_on();
    if (use_ingress) g_ingress_used = 1;
    uint64_t ops = 0;
    int dropped_own = 0;
    while (!in_done(&in) && ops++ < 400) {
        uint8_t op = in_u8(&in);
        switch (op % 16) {
        case 0: case 1: case 2:
            hold(verify_job(&in, &dropped_own));
            break;
        case 3: case 4:
            hold(sign_job(&in, &dropped_own));
            break;
        case 5: {
            uint32_t s = in_u32(&in) | 1;
            hold(rsa_job(&s, 0));
            break;
        }
        case 6: case 7:
            if (g_nheld) {
                held x = take(in_u16(&in) % g_nheld);
                check_answer(&x, "protocol force");
                if (in_u8(&in) & 1) check_answer(&x, "protocol force, again");
                drop_held(&x);
            }
            break;
        case 8:
            if (g_nheld) {
                held *x = &g_held[in_u16(&in) % g_nheld];
                if (livebft_ring_is_done(x->h)) check_answer(x, "force of a done job");
            }
            break;
        case 9:
            if (g_nheld) { held x = take(in_u16(&in) % g_nheld); drop_held(&x); }
            break;
        case 10:
            if (g_nheld) {
                held x = take(in_u16(&in) % g_nheld);
                int both = in_u8(&in) & 1;
                if (both) {
                    lean_inc(x.h);
                    if (x.want_sig) lean_inc(x.want_sig);
                }
                egress_give(x);
                if (both) { check_answer(&x, "protocol force (racing egress)"); drop_held(&x); }
            }
            break;
        case 11:
            livebft_ring_flush();
            break;
        case 12: {
            uint32_t n = in_u8(&in) % 4 == 0 ? 4000 + in_u16(&in) % 5000 : in_u8(&in) % 64;
            uint32_t s = in_u32(&in) | 1;
            for (uint32_t i = 0; i < n; i++) {
                uint8_t b[16];
                for (int j = 0; j < 16; j++) b[j] = (uint8_t)xs(&s);
                inbuf bi = { b, 16, 0 };
                int d = 0;
                hold((b[15] & 1) ? sign_job(&bi, &d) : verify_job(&bi, &d));
            }
            if (in_u8(&in) & 1) livebft_ring_flush();
            break;
        }
        case 13:
            if (use_ingress) {
                g_iout_n = 0;
                ingress_run((ing_req){ 1 + in_u8(&in) % 40, in_u32(&in), 0, 0 });
                for (size_t i = 0; i < g_iout_n; i++) {
                    lean_mark_mt(g_iout[i].h);
                    hold(g_iout[i]);
                }
            }
            break;
        case 14:
            usleep(in_u8(&in) * 20);
            break;
        default:
            while (g_nheld) {
                held x = take(g_nheld - 1);
                if (in_u8(&in) % 4 == 0) egress_give(x);
                else { check_answer(&x, "protocol force (all)"); drop_held(&x); }
            }
        }
    }
    while (g_nheld) {
        held x = take(g_nheld - 1);
        if (g_nheld & 1) check_answer(&x, "protocol force (end)");
        drop_held(&x);
    }
    egress_wait_idle();
    uint64_t t0 = now_ns();
    for (;;) {
        livebft_ring_flush();
        uint64_t f0 = free_len(&Q0), f1 = 0;
        if (g_ingress_used) {
            ingress_run((ing_req){ 0, 0, 0, 1 });
            f1 = g_q1_free_len;
        }
        uint64_t all = atomic_load(&g_jobs_allocated);
        if (f0 + f1 == all) break;
        CHECK(f0 + f1 < all, "more jobs on the free lists (%lu + %lu) than were "
              "ever allocated (%lu): a job reclaimed twice", f0, f1, all);
        if (now_ns() - t0 > 5000000000ull)
            fail("jobs not reclaimed 5 s after every handle was dropped: %lu "
                 "allocated, %lu on Q0's free list, %lu on Q1's; Q0 %s, Q1 %s",
                 all, f0, f1, q_empty(&Q0) ? "empty" : "not empty",
                 q_empty(&Q1) ? "empty" : "not empty");
        usleep(200);
    }
    for (size_t i = 0; i < g_nkept; i++) {
        CHECK(rc_is_one(g_kept[i]), "kept object %zu: reference count %d, not "
              "the harness's one (a borrowed reference %s)", i, g_kept[i]->m_rc,
              g_kept[i]->m_rc > 1 || g_kept[i]->m_rc < -1 ? "leaked" : "dropped twice");
        lean_dec(g_kept[i]);
    }
    g_nkept = 0;
    for (int i = 0; i < NKEYS; i++)
        CHECK(rc_is_one(g_pkey[i]), "prepared key %d: reference count %d", i, g_pkey[i]->m_rc);
    for (int i = 0; i < NRSA; i++)
        CHECK(rc_is_one(g_rpub[i]), "RSA key %d: reference count %d", i, g_rpub[i]->m_rc);
    CHECK(rc_is_one(g_badpkey) && rc_is_one(g_rbad), "bad keys' reference counts");
    (void)dropped_own;
    return 0;
}
