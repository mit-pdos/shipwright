#ifndef NETFUZZ_COMMON_H
#define NETFUZZ_COMMON_H
#define _GNU_SOURCE
#include <lean/lean.h>
#include <dirent.h>
#include <errno.h>
#include <pthread.h>
#include <signal.h>
#include <stdarg.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/resource.h>
#include <sys/stat.h>
#include <time.h>
#include <unistd.h>

void lean_initialize_runtime_module(void);

typedef struct { const uint8_t *p; size_t n, i; } inbuf;
static inline uint8_t in_u8(inbuf *b) { return b->i < b->n ? b->p[b->i++] : 0; }
static inline uint16_t in_u16(inbuf *b) { uint16_t a = in_u8(b); return (uint16_t)(a | in_u8(b) << 8); }
static inline uint32_t in_u32(inbuf *b) { uint32_t a = in_u16(b); return a | (uint32_t)in_u16(b) << 16; }
static inline int in_done(inbuf *b) { return b->i >= b->n; }

#define NOCOV __attribute__((no_sanitize("coverage")))
NOCOV static inline uint64_t pat_word(uint32_t c, uint64_t w) {
    uint64_t x = ((uint64_t)c << 40) ^ w ^ 0x9e3779b97f4a7c15ull;
    x ^= x >> 31; x *= 0xbf58476d1ce4e5b9ull; x ^= x >> 29;
    x *= 0x94d049bb133111ebull; x ^= x >> 32;
    return x;
}
NOCOV static inline uint8_t pat(uint32_t c, uint64_t k) {
    return (uint8_t)(pat_word(c, k >> 3) >> (8 * (k & 7)));
}
NOCOV static void fill_pat(uint8_t *dst, uint32_t c, uint64_t k, size_t n) {
    size_t i = 0;
    while (i < n && ((k + i) & 7)) { dst[i] = pat(c, k + i); i++; }
    for (; i + 8 <= n; i += 8) {
        uint64_t x = pat_word(c, (k + i) >> 3);
        memcpy(dst + i, &x, 8);
    }
    for (; i < n; i++) dst[i] = pat(c, k + i);
}
NOCOV static size_t diff_pat(const uint8_t *p, uint32_t c, uint64_t k, size_t n) {
    uint8_t tmp[4096];
    for (size_t i = 0; i < n; i += sizeof tmp) {
        size_t m = n - i < sizeof tmp ? n - i : sizeof tmp;
        fill_pat(tmp, c, k + i, m);
        if (memcmp(tmp, p + i, m))
            for (size_t j = 0; j < m; j++) if (tmp[j] != p[i + j]) return i + j;
    }
    return n;
}

static int g_verbose = 0;
__attribute__((noreturn, format(printf, 1, 2)))
static void fail(const char *fmt, ...) {
    va_list ap;
    va_start(ap, fmt);
    fprintf(stderr, "\n*** CHECK FAILED: ");
    vfprintf(stderr, fmt, ap);
    fprintf(stderr, "\n");
    va_end(ap);
    fflush(stderr);
    abort();
}
#define CHECK(c, ...) do { if (!(c)) fail(__VA_ARGS__); } while (0)
#define VLOG(...) do { if (g_verbose) fprintf(stderr, __VA_ARGS__); } while (0)

static inline uint64_t now_ns(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (uint64_t)t.tv_sec * 1000000000ull + (uint64_t)t.tv_nsec;
}

static volatile uint64_t g_wd_deadline;
static const char *volatile g_wd_what;
static void *wd_thread(void *a) {
    (void)a;
    for (;;) {
        usleep(50000);
        uint64_t d = __atomic_load_n(&g_wd_deadline, __ATOMIC_ACQUIRE);
        if (d && now_ns() > d) {
            fprintf(stderr, "\n*** HANG: %s did not return in time\n",
                    g_wd_what ? g_wd_what : "?");
            fflush(stderr);
            abort();
        }
    }
    return NULL;
}
static inline void wd_arm(const char *what, unsigned ms) {
    g_wd_what = what;
    __atomic_store_n(&g_wd_deadline, now_ns() + (uint64_t)ms * 1000000ull, __ATOMIC_RELEASE);
}
static inline void wd_disarm(void) { __atomic_store_n(&g_wd_deadline, 0, __ATOMIC_RELEASE); }

static int count_fds(void) {
    DIR *d = opendir("/proc/self/fd");
    if (!d) return -1;
    int n = 0;
    struct dirent *e;
    while ((e = readdir(d))) if (e->d_name[0] != '.') n++;
    closedir(d);
    return n - 1;
}

static void common_init(void) {
    static int done;
    if (done) return;
    done = 1;
    lean_initialize_runtime_module();
    signal(SIGPIPE, SIG_DFL);
    struct rlimit rl;
    getrlimit(RLIMIT_NOFILE, &rl);
    rl.rlim_cur = rl.rlim_max;
    setrlimit(RLIMIT_NOFILE, &rl);
    pthread_t t;
    pthread_create(&t, NULL, wd_thread, NULL);
    pthread_detach(t);
    if (getenv("NETFUZZ_VERBOSE")) g_verbose = 1;
}

int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size);

#ifdef REPLAY_MAIN
int main(int argc, char **argv) {
    common_init();
    if (argc >= 3 && !strcmp(argv[1], "-seeds")) {
        long n = atol(argv[2]), len = 512, start = 1, secs = 0;
        for (int i = 3; i + 1 < argc; i += 2) {
            if (!strcmp(argv[i], "-len")) len = atol(argv[i + 1]);
            if (!strcmp(argv[i], "-start")) start = atol(argv[i + 1]);
            if (!strcmp(argv[i], "-time")) secs = atol(argv[i + 1]);
        }
        uint8_t *buf = malloc((size_t)len);
        uint64_t t_end = secs ? now_ns() + (uint64_t)secs * 1000000000ull : 0;
        long s;
        for (s = start; s < start + n; s++) {
            if (t_end && now_ns() > t_end) break;
            srandom((unsigned)s);
            size_t l = (size_t)(random() % len) + 1;
            for (size_t i = 0; i < l; i++) buf[i] = (uint8_t)random();
            if (g_verbose) fprintf(stderr, "seed %ld len %zu\n", s, l);
            if (getenv("NETFUZZ_DUMP")) {
                char path[4096];
                snprintf(path, sizeof path, "%s/seed-%ld", getenv("NETFUZZ_DUMP"), s);
                FILE *f = fopen(path, "wb");
                if (f) { fwrite(buf, 1, l, f); fclose(f); }
            }
            LLVMFuzzerTestOneInput(buf, l);
        }
        free(buf);
        printf("ok: %ld seeds\n", s - start);
        return 0;
    }
    for (int i = 1; i < argc; i++) {
        FILE *f = fopen(argv[i], "rb");
        if (!f) { perror(argv[i]); return 2; }
        struct stat st;
        fstat(fileno(f), &st);
        uint8_t *buf = malloc((size_t)st.st_size + 1);
        size_t l = fread(buf, 1, (size_t)st.st_size, f);
        fclose(f);
        LLVMFuzzerTestOneInput(buf, l);
        free(buf);
        printf("ok: %s\n", argv[i]);
    }
    return 0;
}
#else
int LLVMFuzzerInitialize(int *argc, char ***argv) {
    (void)argc; (void)argv;
    common_init();
    return 0;
}
#endif
#endif
