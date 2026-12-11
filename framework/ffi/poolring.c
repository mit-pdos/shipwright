#define _GNU_SOURCE
#include <lean/lean.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <limits.h>
#include <unistd.h>
#include <linux/futex.h>
#include <sys/syscall.h>
#include <openssl/evp.h>
#include <immintrin.h>
#include "lbsig.h"

enum { K_VERIFY = 0, K_SIGN = 1, K_SIGN_MSG = 2, K_RSA_VERIFY = 3 };
enum { S_QUEUED = 0, S_RUNNING = 1, S_DONE = 2, S_WAITERS = 4 };

typedef struct pr_job {
    _Atomic uint32_t state;
    _Atomic uint32_t refs;
    uint8_t kind;
    uint8_t ok;
    uint8_t out_len;
    lean_object *msg;
    lean_object *key;
    lean_object *sig;
    struct pr_q *q;
    const uint8_t *m;
    size_t mlen;
    uint8_t in[64];
    uint8_t out[64];
    _Atomic uint64_t queued_ns;
    struct pr_job *next;
} pr_job;

static _Atomic uint64_t st_jobs, st_full, st_by_worker, st_by_forcer,
    st_by_forcer_prod, st_wait_prod, st_wait_prod_ns, st_park_prod,
    st_wait_other, st_wait_other_ns, st_wakes, st_parks, st_lean_wait_prod,
    st_lean_wait_prod_ns, st_reclaimed, st_lean_claim_prod, st_lean_force_prod,
    st_helped, st_help_ns, st_eager,
    st_rsa, st_rsa_ingress;
static int stats_on = -1;
static pthread_once_t stats_once = PTHREAD_ONCE_INIT;
static const EVP_MD *sha512md;
static __thread int is_producer;

static inline uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000u + (uint64_t)ts.tv_nsec;
}
#define ADD(c, v) atomic_fetch_add_explicit(&(c), (v), memory_order_relaxed)
#define LD(c) atomic_load_explicit(&(c), memory_order_relaxed)

static void print_stats(void) {
    fprintf(stderr,
            "POOLRING stats: t_ms=%lu jobs=%lu ring_full=%lu by_worker=%lu "
            "by_forcer=%lu (protocol %lu) protocol_waits=%lu protocol_wait_us=%lu "
            "protocol_parks=%lu other_waits=%lu other_wait_us=%lu wakes=%lu "
            "worker_parks=%lu reclaimed=%lu lean_pool_protocol_waits=%lu "
            "lean_pool_protocol_wait_us=%lu lean_pool_protocol_forces=%lu "
            "lean_pool_protocol_claims=%lu protocol_helped=%lu protocol_help_us=%lu eager_wakes=%lu "
            "rsa_jobs=%lu rsa_ingress_jobs=%lu\n",
            now_ns() / 1000000, LD(st_jobs), LD(st_full), LD(st_by_worker), LD(st_by_forcer),
            LD(st_by_forcer_prod), LD(st_wait_prod), LD(st_wait_prod_ns) / 1000,
            LD(st_park_prod), LD(st_wait_other), LD(st_wait_other_ns) / 1000,
            LD(st_wakes), LD(st_parks), LD(st_reclaimed), LD(st_lean_wait_prod),
            LD(st_lean_wait_prod_ns) / 1000, LD(st_lean_force_prod),
            LD(st_lean_claim_prod), LD(st_helped), LD(st_help_ns) / 1000, LD(st_eager),
            LD(st_rsa), LD(st_rsa_ingress));
}

static void *stats_thread(void *arg) {
    (void)arg;
    pthread_setname_np(pthread_self(), "poolstats");
    for (;;) {
        struct timespec ts = {1, 0};
        nanosleep(&ts, NULL);
        print_stats();
    }
    return NULL;
}

static void stats_init_once(void) {
    const char *e = getenv("LIVEBFT_POOL_STATS");
    stats_on = e && *e == '1';
    if (stats_on) {
        atexit(print_stats);
        pthread_t th;
        pthread_attr_t a;
        pthread_attr_init(&a);
        pthread_attr_setdetachstate(&a, PTHREAD_CREATE_DETACHED);
        pthread_create(&th, &a, stats_thread, NULL);
        pthread_attr_destroy(&a);
    }
}
static void stats_init(void) { pthread_once(&stats_once, stats_init_once); }

lean_obj_res livebft_pool_mark_producer(void) {
    stats_init();
    is_producer = 1;
    return lean_box(0);
}

uint8_t livebft_pool_stats_on(void) { return stats_on == 1 && is_producer; }
uint64_t livebft_pool_now_ns(void) { return now_ns(); }
lean_obj_res livebft_pool_lean_force(uint8_t claim) {
    ADD(st_lean_force_prod, 1);
    if (claim) ADD(st_lean_claim_prod, 1);
    return lean_box(0);
}
lean_obj_res livebft_pool_lean_wait(uint64_t ns) {
    ADD(st_lean_wait_prod, 1);
    ADD(st_lean_wait_prod_ns, ns);
    return lean_box(0);
}

uint8_t livebft_rsa_verify_sha1(b_lean_obj_arg key, b_lean_obj_arg msg,
                                b_lean_obj_arg sig);

static void compute(pr_job *j) {
    switch (j->kind) {
    case K_VERIFY: {
        uint8_t d[64];
        unsigned int len = 0;
        if (!EVP_Digest(j->m, j->mlen, d, &len, sha512md, NULL) || len != 64)
            len = 0;
        j->ok = (uint8_t)lb_verify((const lb_key *)lean_get_external_data(j->key),
                                   d, len, j->in, 64);
        break;
    }
    case K_RSA_VERIFY:
        j->ok = livebft_rsa_verify_sha1(j->key, j->msg, j->sig);
        break;
    case K_SIGN:
        lb_sign(j->in, j->in + 32, j->m, j->mlen, j->out);
        j->out_len = 64;
        break;
    case K_SIGN_MSG: {
        uint8_t d[64];
        unsigned int len = 0;
        if (!EVP_Digest(j->m, j->mlen, d, &len, sha512md, NULL) || len != 64)
            len = 0;
        lb_sign(j->in, j->in + 32, d, len, j->out);
        j->out_len = 64;
        break;
    }
    }
}

static inline void futex_wait(_Atomic uint32_t *w, uint32_t v) {
    syscall(SYS_futex, (uint32_t *)w, FUTEX_WAIT_PRIVATE, v, NULL, NULL, 0);
}
static inline void futex_wake(_Atomic uint32_t *w, int n) {
    syscall(SYS_futex, (uint32_t *)w, FUTEX_WAKE_PRIVATE, n, NULL, NULL, 0);
}

static inline void finish(pr_job *j) {
    uint32_t old = atomic_exchange_explicit(&j->state, S_DONE, memory_order_acq_rel);
    if (old & S_WAITERS) futex_wake(&j->state, INT_MAX);
}

#define RING 4096
#define FORCE_SPIN_NS 30000
typedef struct {
    _Atomic uint64_t seq;
    _Atomic(pr_job *) job;
} __attribute__((aligned(16))) slot_t;
typedef struct pr_q {
    slot_t ring[RING];
    _Atomic uint64_t head __attribute__((aligned(64)));
    _Atomic uint64_t tail __attribute__((aligned(64)));
    _Atomic(pr_job *) reclaim_top __attribute__((aligned(64)));
    pr_job *free_list;
    uint64_t pushed_since_flush;
} pr_q;
static pr_q Q0, Q1;
static _Atomic int q1_on;
#define Q1_ON() atomic_load_explicit(&q1_on, memory_order_relaxed)

static void unref(pr_job *j) {
    if (atomic_fetch_sub_explicit(&j->refs, 1, memory_order_acq_rel) != 1) return;
    pr_q *q = j->q;
    pr_job *top = atomic_load_explicit(&q->reclaim_top, memory_order_relaxed);
    do j->next = top;
    while (!atomic_compare_exchange_weak_explicit(&q->reclaim_top, &top, j,
                                                  memory_order_release,
                                                  memory_order_relaxed));
}

static void reclaim(pr_q *q) {
    if (!atomic_load_explicit(&q->reclaim_top, memory_order_relaxed)) return;
    pr_job *j = atomic_exchange_explicit(&q->reclaim_top, NULL, memory_order_acquire);
    uint64_t n = 0;
    while (j) {
        pr_job *next = j->next;
        if (j->msg) lean_dec(j->msg);
        if (j->key) lean_dec(j->key);
        if (j->sig) lean_dec(j->sig);
        j->msg = j->key = j->sig = NULL;
        j->next = q->free_list;
        q->free_list = j;
        j = next;
        n++;
    }
    if (stats_on == 1) ADD(st_reclaimed, n);
}

static pr_job *job_alloc(pr_q *q) {
    pr_job *j = q->free_list;
    if (j) q->free_list = j->next;
    else {
        j = aligned_alloc(64, (sizeof(pr_job) + 63) & ~(size_t)63);
        if (!j) abort();
    }
    j->q = q;
    j->sig = NULL;
    return j;
}

static lean_external_class *job_class;
static void job_finalize(void *p) { unref((pr_job *)p); }
static void job_foreach(void *p, b_lean_obj_arg f) { (void)p; (void)f; }

static _Atomic uint32_t sleepers __attribute__((aligned(64)));
static _Atomic uint32_t evcount __attribute__((aligned(64)));
static _Atomic uint32_t spinning __attribute__((aligned(64)));
static uint32_t max_spinners;
static uint64_t spin_ns = 0;
static uint64_t grace_ns = 20000;
static int help_on = 1;
static int eager_wake = 1;
static int started;

static int push(pr_q *q, pr_job *j) {
    uint64_t h = atomic_load_explicit(&q->head, memory_order_relaxed);
    slot_t *s = &q->ring[h % RING];
    if (atomic_load_explicit(&s->seq, memory_order_acquire) != h) return 0;
    atomic_store_explicit(&s->job, j, memory_order_relaxed);
    atomic_store_explicit(&s->seq, h + 1, memory_order_release);
    atomic_store_explicit(&q->head, h + 1, memory_order_relaxed);
    return 1;
}

static pr_job *pop_q(pr_q *q, int grace) {
    uint64_t t = atomic_load_explicit(&q->tail, memory_order_relaxed);
    for (;;) {
        slot_t *s = &q->ring[t % RING];
        uint64_t seq = atomic_load_explicit(&s->seq, memory_order_acquire);
        if (seq == t + 1) {
            pr_job *peek = atomic_load_explicit(&s->job, memory_order_relaxed);
            if (grace && grace_ns && now_ns() - atomic_load_explicit(&peek->queued_ns,
                    memory_order_relaxed) < grace_ns)
                return NULL;
            if (atomic_compare_exchange_weak_explicit(&q->tail, &t, t + 1,
                                                      memory_order_relaxed,
                                                      memory_order_relaxed)) {
                pr_job *j = atomic_load_explicit(&s->job, memory_order_relaxed);
                atomic_store_explicit(&s->seq, t + RING, memory_order_release);
                return j;
            }
        } else if (seq < t + 1) {
            return NULL;
        } else {
            t = atomic_load_explicit(&q->tail, memory_order_relaxed);
        }
    }
}

static inline pr_job *pop_g(int grace) { return pop_q(&Q0, grace); }

static inline pr_job *pop(void) {
    pr_job *j = pop_g(1);
    if (!j && Q1_ON()) j = pop_q(&Q1, 0);
    return j;
}

static int q_empty(pr_q *q) {
    uint64_t t = atomic_load_explicit(&q->tail, memory_order_seq_cst);
    uint64_t h = atomic_load_explicit(&q->head, memory_order_seq_cst);
    return t >= h;
}

static int ring_empty(void) {
    return q_empty(&Q0) && (!Q1_ON() || q_empty(&Q1));
}

static void *worker(void *arg) {
    (void)arg;
    pthread_setname_np(pthread_self(), "pool");
    uint64_t idle_since = 0;
    uint32_t polls = 0;
    int spin = 0;
    for (;;) {
        pr_job *j = pop();
        if (j) {
            if (spin) { atomic_fetch_sub_explicit(&spinning, 1, memory_order_seq_cst); spin = 0; }
            uint32_t q = S_QUEUED;
            if (atomic_compare_exchange_strong_explicit(&j->state, &q, S_RUNNING,
                                                        memory_order_acquire,
                                                        memory_order_relaxed)) {
                compute(j);
                finish(j);
                if (stats_on == 1) ADD(st_by_worker, 1);
            }
            unref(j);
            idle_since = 0;
            continue;
        }
        if (idle_since == 0) {
            idle_since = now_ns();
            polls = 0;
            uint32_t n = atomic_fetch_add_explicit(&spinning, 1, memory_order_seq_cst);
            spin = 1;
            if (max_spinners && n >= max_spinners) { idle_since = 1; polls = 63; }
        }
        if ((++polls & 63) != 0 || now_ns() - idle_since < spin_ns) {
            _mm_pause();
            continue;
        }
        if (spin) { atomic_fetch_sub_explicit(&spinning, 1, memory_order_seq_cst); spin = 0; }
        uint32_t e = atomic_load_explicit(&evcount, memory_order_seq_cst);
        atomic_fetch_add_explicit(&sleepers, 1, memory_order_seq_cst);
        if (ring_empty()) {
            if (stats_on == 1) ADD(st_parks, 1);
            futex_wait(&evcount, e);
        }
        atomic_fetch_sub_explicit(&sleepers, 1, memory_order_seq_cst);
        idle_since = 0;
    }
    return NULL;
}

lean_obj_res livebft_ring_start(uint32_t threads, uint32_t spin_us,
                                uint32_t grace_us, uint32_t spinners,
                                uint8_t help, uint8_t eager) {
    stats_init();
    if (started) return lean_box(0);
    started = 1;
    job_class = lean_register_external_class(job_finalize, job_foreach);
    sha512md = EVP_MD_fetch(NULL, "SHA512", NULL);
    if (!sha512md) sha512md = EVP_sha512();
    for (uint64_t i = 0; i < RING; i++) {
        atomic_store(&Q0.ring[i].seq, i);
        atomic_store(&Q1.ring[i].seq, i);
    }
    spin_ns = (uint64_t)spin_us * 1000u;
    grace_ns = (uint64_t)grace_us * 1000u;
    max_spinners = spinners;
    help_on = help;
    eager_wake = eager;
    for (uint32_t i = 0; i < threads; i++) {
        pthread_t th;
        pthread_attr_t a;
        pthread_attr_init(&a);
        pthread_attr_setdetachstate(&a, PTHREAD_CREATE_DETACHED);
        if (pthread_create(&th, &a, worker, NULL) != 0) abort();
        pthread_attr_destroy(&a);
    }
    return lean_box(0);
}

static lean_obj_res submit(pr_job *j) {
    if (stats_on == 1) ADD(st_jobs, 1);
    atomic_store_explicit(&j->queued_ns, grace_ns ? now_ns() : 0, memory_order_relaxed);
    if (push(j->q, j)) {
        j->q->pushed_since_flush++;
        if (eager_wake && atomic_load_explicit(&spinning, memory_order_relaxed) == 0) {
            atomic_thread_fence(memory_order_seq_cst);
            if (atomic_load_explicit(&sleepers, memory_order_seq_cst) > 0 &&
                atomic_load_explicit(&spinning, memory_order_seq_cst) == 0) {
                atomic_fetch_add_explicit(&evcount, 1, memory_order_seq_cst);
                futex_wake(&evcount, 1);
                if (stats_on == 1) ADD(st_eager, 1);
            }
        }
    } else {
        atomic_store_explicit(&j->refs, 1, memory_order_relaxed);
        if (stats_on == 1) ADD(st_full, 1);
    }
    return lean_alloc_external(job_class, j);
}

lean_obj_res livebft_ring_verify(b_lean_obj_arg key, b_lean_obj_arg msg,
                                 b_lean_obj_arg sig) {
    pr_job *j = job_alloc(&Q0);
    j->kind = K_VERIFY;
    j->ok = 0;
    j->out_len = 0;
    j->msg = NULL;
    j->key = NULL;
    atomic_store_explicit(&j->refs, 2, memory_order_relaxed);
    if (lean_sarray_size(sig) != 64) {
        atomic_store_explicit(&j->state, S_DONE, memory_order_relaxed);
        atomic_store_explicit(&j->refs, 1, memory_order_relaxed);
        return lean_alloc_external(job_class, j);
    }
    lean_inc(msg);
    lean_inc(key);
    j->msg = (lean_object *)msg;
    j->key = (lean_object *)key;
    j->m = lean_sarray_cptr(msg);
    j->mlen = lean_sarray_size(msg);
    memcpy(j->in, lean_sarray_cptr(sig), 64);
    atomic_store_explicit(&j->state, S_QUEUED, memory_order_relaxed);
    return submit(j);
}

lean_obj_res livebft_ring_sign(b_lean_obj_arg seed, b_lean_obj_arg pub,
                               b_lean_obj_arg msg, uint8_t hash) {
    pr_job *j = job_alloc(&Q0);
    j->kind = hash ? K_SIGN_MSG : K_SIGN;
    j->ok = 0;
    j->out_len = 0;
    j->msg = NULL;
    j->key = NULL;
    atomic_store_explicit(&j->refs, 2, memory_order_relaxed);
    if (lean_sarray_size(seed) != 32 || lean_sarray_size(pub) != 32) {
        atomic_store_explicit(&j->state, S_DONE, memory_order_relaxed);
        atomic_store_explicit(&j->refs, 1, memory_order_relaxed);
        return lean_alloc_external(job_class, j);
    }
    lean_inc(msg);
    j->msg = (lean_object *)msg;
    j->m = lean_sarray_cptr(msg);
    j->mlen = lean_sarray_size(msg);
    memcpy(j->in, lean_sarray_cptr(seed), 32);
    memcpy(j->in + 32, lean_sarray_cptr(pub), 32);
    atomic_store_explicit(&j->state, S_QUEUED, memory_order_relaxed);
    return submit(j);
}

static void await_done(pr_job *j) {
    uint32_t s = atomic_load_explicit(&j->state, memory_order_acquire);
    if (s == S_DONE) return;
    if (s == S_QUEUED) {
        uint32_t q = S_QUEUED;
        if (atomic_compare_exchange_strong_explicit(&j->state, &q, S_RUNNING,
                                                    memory_order_acquire,
                                                    memory_order_acquire)) {
            compute(j);
            finish(j);
            if (stats_on == 1) {
                ADD(st_by_forcer, 1);
                if (is_producer) ADD(st_by_forcer_prod, 1);
            }
            return;
        }
        s = q;
        if (s == S_DONE) return;
    }
    if (is_producer && help_on) {
        uint64_t h0 = stats_on == 1 ? now_ns() : 0;
        uint64_t nh = 0;
        while (atomic_load_explicit(&j->state, memory_order_acquire) != S_DONE) {
            pr_job *k = pop_g(0);
            if (!k) break;
            uint32_t q = S_QUEUED;
            if (atomic_compare_exchange_strong_explicit(&k->state, &q, S_RUNNING,
                                                        memory_order_acquire,
                                                        memory_order_relaxed)) {
                compute(k);
                finish(k);
                nh++;
            }
            unref(k);
        }
        if (stats_on == 1 && nh) { ADD(st_helped, nh); ADD(st_help_ns, now_ns() - h0); }
        if (atomic_load_explicit(&j->state, memory_order_acquire) == S_DONE) return;
    }
    uint64_t t0 = stats_on == 1 ? now_ns() : 0;
    int parked = 0;
    uint64_t s0 = now_ns();
    for (uint32_t i = 1;; i++) {
        if (atomic_load_explicit(&j->state, memory_order_acquire) == S_DONE) goto done;
        _mm_pause();
        if ((i & 31) == 0 && now_ns() - s0 > FORCE_SPIN_NS) break;
    }
    for (;;) {
        s = atomic_load_explicit(&j->state, memory_order_acquire);
        if (s == S_DONE) break;
        if (!(s & S_WAITERS)) {
            if (!atomic_compare_exchange_weak_explicit(&j->state, &s, s | S_WAITERS,
                                                       memory_order_acquire,
                                                       memory_order_acquire))
                continue;
            s |= S_WAITERS;
        }
        parked = 1;
        futex_wait(&j->state, s);
    }
done:
    if (stats_on == 1) {
        uint64_t dt = now_ns() - t0;
        if (is_producer) {
            ADD(st_wait_prod, 1);
            ADD(st_wait_prod_ns, dt);
            if (parked) ADD(st_park_prod, 1);
        } else {
            ADD(st_wait_other, 1);
            ADD(st_wait_other_ns, dt);
        }
    }
}

uint8_t livebft_ring_get_bool(b_lean_obj_arg h) {
    pr_job *j = (pr_job *)lean_get_external_data(h);
    await_done(j);
    return j->ok;
}

lean_obj_res livebft_ring_get_bytes(b_lean_obj_arg h) {
    pr_job *j = (pr_job *)lean_get_external_data(h);
    await_done(j);
    lean_object *r = lean_alloc_sarray(1, j->out_len, j->out_len);
    if (j->out_len) memcpy(lean_sarray_cptr(r), j->out, j->out_len);
    return r;
}

uint8_t livebft_ring_is_done(b_lean_obj_arg h) {
    pr_job *j = (pr_job *)lean_get_external_data(h);
    return atomic_load_explicit(&j->state, memory_order_acquire) == S_DONE;
}

static void flush_q(pr_q *q) {
    if (q->pushed_since_flush) {
        uint64_t n = q->pushed_since_flush;
        q->pushed_since_flush = 0;
        atomic_thread_fence(memory_order_seq_cst);
        uint32_t sl = atomic_load_explicit(&sleepers, memory_order_seq_cst);
        uint32_t sp = atomic_load_explicit(&spinning, memory_order_seq_cst);
        uint64_t want = n > sp ? n - sp : 0;
        if (sl > 0 && want > 0) {
            atomic_fetch_add_explicit(&evcount, 1, memory_order_seq_cst);
            futex_wake(&evcount, want < sl ? (int)want : (int)sl);
            if (stats_on == 1) ADD(st_wakes, 1);
        }
    }
    reclaim(q);
}

lean_obj_res livebft_ring_flush(void) {
    flush_q(&Q0);
    return lean_box(0);
}

lean_obj_res livebft_ring_ingress_on(void) {
    atomic_store_explicit(&q1_on, 1, memory_order_relaxed);
    return lean_box(0);
}

lean_obj_res livebft_ring_rsa_verify(b_lean_obj_arg key, b_lean_obj_arg msg,
                                     b_lean_obj_arg sig, uint8_t ingress) {
    pr_job *j = job_alloc(ingress ? &Q1 : &Q0);
    j->kind = K_RSA_VERIFY;
    j->ok = 0;
    j->out_len = 0;
    atomic_store_explicit(&j->refs, 2, memory_order_relaxed);
    lean_inc(msg);
    lean_inc(key);
    lean_inc(sig);
    j->msg = (lean_object *)msg;
    j->key = (lean_object *)key;
    j->sig = (lean_object *)sig;
    j->m = lean_sarray_cptr(msg);
    j->mlen = lean_sarray_size(msg);
    atomic_store_explicit(&j->state, S_QUEUED, memory_order_relaxed);
    if (stats_on == 1) { ADD(st_rsa, 1); if (ingress) ADD(st_rsa_ingress, 1); }
    return submit(j);
}

lean_obj_res livebft_ring_flush_ingress(void) {
    flush_q(&Q1);
    return lean_box(0);
}
