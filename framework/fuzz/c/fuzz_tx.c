#include "common.h"
#include <fcntl.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <poll.h>
#include <sys/ioctl.h>
#include <sys/socket.h>
#include <linux/sockios.h>
#include "../../ffi/net.c"

static int connect_retry(int fd, const struct sockaddr *sa, socklen_t len) {
    if (connect(fd, sa, len) == 0) return 0;
    if (errno != EINTR) return -1;
    struct pollfd p = { .fd = fd, .events = POLLOUT };
    while (poll(&p, 1, -1) < 0 && errno == EINTR) {}
    int e = 0;
    socklen_t el = sizeof e;
    getsockopt(fd, SOL_SOCKET, SO_ERROR, &e, &el);
    errno = e;
    return e ? -1 : 0;
}
static int accept_retry(int l) {
    int fd;
    do fd = accept4(l, NULL, NULL, SOCK_CLOEXEC);
    while (fd < 0 && errno == EINTR);
    return fd;
}

enum { MAXC = 80 };
static size_t MAXSTREAM = 8u << 20;

typedef struct {
    int fd, peer, tcp, dead;
    uint8_t *exp; size_t explen, expcap;
    int exact;
    uint8_t *rcv; size_t rcvlen, rcvcap, checked;
    size_t budget;
} conn;

static conn g_c[MAXC];
static int g_n;
static pthread_mutex_t g_mu = PTHREAD_MUTEX_INITIALIZER;
static int g_rd_on, g_rd_stop;
static pthread_t g_rd;
static uint64_t g_frame_seq;
static size_t g_ring;

static void *reader(void *a) {
    (void)a;
    static uint8_t tmp[1 << 16];
    struct pollfd p[MAXC];
    int idx[MAXC];
    for (;;) {
        pthread_mutex_lock(&g_mu);
        int stop = g_rd_stop, on = g_rd_on, k = 0;
        for (int i = 0; i < g_n; i++)
            if (g_c[i].peer >= 0) {
                p[k].fd = g_c[i].peer; p[k].events = POLLIN; p[k].revents = 0;
                idx[k++] = i;
            }
        pthread_mutex_unlock(&g_mu);
        if (stop) return NULL;
        if (!on || !k) { usleep(100); continue; }
        if (poll(p, (nfds_t)k, 5) <= 0) continue;
        for (int j = 0; j < k; j++) {
            if (!p[j].revents) continue;
            conn *c = &g_c[idx[j]];
            pthread_mutex_lock(&g_mu);
            if (c->peer != p[j].fd) { pthread_mutex_unlock(&g_mu); continue; }
            size_t want = sizeof tmp;
            if (c->budget != (size_t)-1 && c->budget - c->rcvlen < want)
                want = c->budget - c->rcvlen;
            ssize_t n = want ? recv(c->peer, tmp, want, MSG_DONTWAIT) : 0;
            if (n > 0) {
                if (c->rcvlen + (size_t)n > c->rcvcap) {
                    c->rcvcap = (c->rcvlen + (size_t)n) * 2;
                    c->rcv = realloc(c->rcv, c->rcvcap);
                }
                memcpy(c->rcv + c->rcvlen, tmp, (size_t)n);
                c->rcvlen += (size_t)n;
            }
            if (c->budget != (size_t)-1 && c->rcvlen >= c->budget) {
                c->dead = 1;
                close(c->peer);
                c->peer = -1;
            }
            pthread_mutex_unlock(&g_mu);
        }
    }
}

static int is_dead(conn *c) {
    pthread_mutex_lock(&g_mu);
    int d = c->dead;
    pthread_mutex_unlock(&g_mu);
    return d;
}

static void exp_append(conn *c, const uint8_t *p, size_t n) {
    if (!n) return;
    if (c->explen + n > c->expcap) {
        c->expcap = (c->explen + n) * 2 + 4096;
        c->exp = realloc(c->exp, c->expcap);
    }
    memcpy(c->exp + c->explen, p, n);
    c->explen += n;
}

static void check_prefix(conn *c) {
    pthread_mutex_lock(&g_mu);
    size_t n = c->rcvlen;
    int ci = (int)(c - g_c);
    if (c->exact)
        CHECK(n <= c->explen, "conn %d: received %zu bytes, only %zu reported written",
              ci, n, c->explen);
    size_t m = n < c->explen ? n : c->explen;
    for (size_t i = c->checked; i < m; i++)
        if (c->rcv[i] != c->exp[i]) {
            pthread_mutex_unlock(&g_mu);
            fail("conn %d: stream byte %zu: received %#x, expected %#x (received %zu, "
                 "committed %zu)", ci, i, c->rcv[i], c->exp[i], n, c->explen);
        }
    c->checked = m;
    pthread_mutex_unlock(&g_mu);
}

static void reader_on(int on) {
    pthread_mutex_lock(&g_mu);
    g_rd_on = on;
    pthread_mutex_unlock(&g_mu);
}

static void sync_all(void) {
    reader_on(1);
    for (int i = 0; i < g_n; i++) {
        conn *c = &g_c[i];
        uint64_t t0 = now_ns();
        for (;;) {
            check_prefix(c);
            pthread_mutex_lock(&g_mu);
            size_t n = c->rcvlen;
            int dead = c->dead, peer = c->peer;
            int outq = 0, inq = 0;
            ioctl(c->fd, SIOCOUTQ, &outq);
            if (peer >= 0) ioctl(peer, FIONREAD, &inq);
            pthread_mutex_unlock(&g_mu);
            if (dead) break;
            if (n == c->explen && outq == 0 && inq == 0) break;
            CHECK(now_ns() - t0 < 5000000000ull,
                  "sync: conn %d received %zu of %zu committed bytes after 5 s "
                  "(sender queue %d, receiver queue %d)", i, n, c->explen, outq, inq);
            usleep(100);
        }
        check_prefix(c);
    }
}

static int io_err_is(lean_object *res, const int *errs, int n) {
    lean_object *e = lean_io_result_get_error(res);
    for (int i = 0; i < n; i++) {
        lean_object *ref = lean_decode_io_error(errs[i], NULL);
        int same = lean_ptr_tag(e) == lean_ptr_tag(ref) &&
                   lean_ctor_num_objs(e) == lean_ctor_num_objs(ref) &&
                   *(uint32_t *)lean_ctor_scalar_cptr(e) ==
                   *(uint32_t *)lean_ctor_scalar_cptr(ref);
        lean_dec(ref);
        if (same) return errs[i];
    }
    return 0;
}
static const int k_gone[] = { EPIPE, ECONNRESET };

static size_t frame_size(inbuf *b) {
    uint8_t x = in_u8(b);
    switch (x & 7) {
    case 0: case 1: case 2: return 0;
    case 3: case 4: return x >> 3;
    case 5: return (size_t)(x >> 3) * 128 + in_u8(b);
    case 6: return (size_t)(x >> 3) * 2048 + in_u16(b) % 2048;
    default: return (size_t)(x >> 3) * 6400 + in_u16(b) % 6400;
    }
}

static lean_object *make_frames(inbuf *b, size_t room, uint8_t **cat, size_t *catlen) {
    uint8_t c = in_u8(b);
    size_t n;
    if ((c & 0xc0) == 0xc0) n = 1000 + (c & 0x3f) * 8;
    else if (c & 0x80) n = 64 + (c & 0x3f) * 2;
    else n = (c & 0x7f) % 70;
    lean_object *a = lean_mk_empty_array_with_capacity(lean_box(n));
    size_t total = 0, cap = 0;
    uint8_t *buf = NULL;
    lean_object *last = NULL;
    for (size_t j = 0; j < n; j++) {
        lean_object *f;
        uint8_t alias = in_u8(b);
        if (last && (alias & 15) == 0 && total + lean_sarray_size(last) <= room) {
            f = last;
            lean_inc(f);
        } else {
            size_t sz = n > 900 ? (size_t)(alias >> 4) : frame_size(b);
            if (total + sz > room) sz = 0;
            f = lean_alloc_sarray(1, sz, sz + (alias >> 4) * 7);
            fill_pat(lean_sarray_cptr(f), (uint32_t)(g_frame_seq++), 0, sz);
            last = f;
        }
        size_t sz = lean_sarray_size(f);
        if (total + sz > cap) { cap = (total + sz) * 2 + 64; buf = realloc(buf, cap); }
        if (sz) memcpy(buf + total, lean_sarray_cptr(f), sz);
        total += sz;
        a = lean_array_push(a, f);
    }
    *cat = buf;
    *catlen = total;
    return a;
}

static lean_object *unwritten(lean_object *frames, size_t w) {
    size_t n = lean_array_size(frames), skip = w;
    lean_object *rest = lean_mk_empty_array();
    for (size_t j = 0; j < n; j++) {
        lean_object *f = lean_array_get_core(frames, j);
        size_t sz = lean_sarray_size(f);
        if (skip >= sz) { skip -= sz; continue; }
        lean_object *g;
        if (skip == 0) { g = f; lean_inc(g); }
        else {
            g = lean_alloc_sarray(1, sz - skip, sz - skip);
            memcpy(lean_sarray_cptr(g), lean_sarray_cptr(f) + skip, sz - skip);
        }
        skip = 0;
        rest = lean_array_push(rest, g);
    }
    return rest;
}

static void writer_send(conn *c, lean_object *frames, const uint8_t *cat, size_t catlen) {
    reader_on(1);
    wd_arm("livebft_tcp_send (writer)", 15000);
    uint64_t t0 = now_ns();
    lean_object *res = livebft_tcp_send((uint32_t)c->fd, frames);
    VLOG("writer send of %zu bytes on conn %d: %.3f ms\n", catlen, (int)(c - g_c),
         (now_ns() - t0) / 1e6);
    wd_disarm();
    if (lean_io_result_is_ok(res)) {
        lean_dec(res);
        if (c->exact) exp_append(c, cat, catlen);
        return;
    }
    int e = io_err_is(res, k_gone, 2);
    lean_dec(res);
    CHECK(is_dead(c), "writer's tcp_send failed (errno %d) with the other end there", e);
    CHECK(e, "writer's tcp_send failed with an error not EPIPE/ECONNRESET");
    if (c->exact) { exp_append(c, cat, catlen); c->exact = 0; }
}

static void op_tx(inbuf *b, int ring) {
    uint8_t f = in_u8(b);
    int k = 1 + in_u8(b) % g_n;
    int follow = f & 1;
    int perm[MAXC];
    for (int i = 0; i < g_n; i++) perm[i] = i;
    for (int i = 0; i < k; i++) {
        int j = i + in_u8(b) % (g_n - i);
        int t = perm[i]; perm[i] = perm[j]; perm[j] = t;
    }
    size_t room = (6u << 20) / (size_t)k;
    lean_object *fds = lean_mk_empty_array_with_capacity(lean_box(k));
    lean_object *framess = lean_mk_empty_array_with_capacity(lean_box(k));
    uint8_t *cats[MAXC];
    size_t catlens[MAXC];
    for (int i = 0; i < k; i++) {
        conn *c = &g_c[perm[i]];
        size_t r = c->explen < MAXSTREAM ? MAXSTREAM - c->explen : 0;
        lean_object *fs = make_frames(b, r < room ? r : room, &cats[i], &catlens[i]);
        fds = lean_array_push(fds, lean_box_uint32((uint32_t)c->fd));
        framess = lean_array_push(framess, fs);
    }
    wd_arm("livebft_tx_send", 5000);
    uint64_t t0 = now_ns();
    lean_object *res = livebft_tx_send(ring ? g_ring : 0, fds, framess);
    VLOG("tx_send ring=%d peers=%d: %.3f ms\n", ring, k, (now_ns() - t0) / 1e6);
    wd_disarm();
    CHECK(lean_io_result_is_ok(res), "tx_send failed as a whole");
    lean_object *out = lean_io_result_get_value(res);
    CHECK(lean_array_size(out) == (size_t)k, "tx_send answered %zu results for %d peers",
          lean_array_size(out), k);
    for (int i = 0; i < k; i++) {
        conn *c = &g_c[perm[i]];
        uint64_t r = lean_unbox_uint64(lean_array_get_core(out, i));
        lean_object *fs = lean_array_get_core(framess, i);
        if (r & TX_ERR) {
            int e = (int)(r & ~TX_ERR);
            CHECK(is_dead(c), "conn %d: tx_send's write failed (errno %d) with the other "
                  "end there", perm[i], e);
            CHECK(e == EPIPE || e == ECONNRESET, "conn %d: tx_send errno %d, not "
                  "EPIPE/ECONNRESET", perm[i], e);
            if (c->exact) { exp_append(c, cats[i], catlens[i]); c->exact = 0; }
        } else {
            CHECK(r <= catlens[i], "conn %d: tx_send answered %lu of %zu bytes", perm[i],
                  (unsigned long)r, catlens[i]);
            if (c->exact) exp_append(c, cats[i], (size_t)r);
            check_prefix(c);
            if (follow && r < catlens[i]) {
                lean_object *rest = unwritten(fs, (size_t)r);
                writer_send(c, rest, cats[i] + r, catlens[i] - (size_t)r);
                lean_dec(rest);
                check_prefix(c);
            }
        }
        free(cats[i]);
    }
    lean_dec(res);
    lean_dec(fds);
    lean_dec(framess);
}

static void make_pair(conn *c, int tcp, int sndbuf);
static void make_pair(conn *c, int tcp, int sndbuf) {
    int a, b;
    if (tcp) {
        int l = socket(AF_INET, SOCK_STREAM | SOCK_CLOEXEC, 0);
        struct sockaddr_in sa = { .sin_family = AF_INET, .sin_addr.s_addr = htonl(INADDR_LOOPBACK) };
        bind(l, (struct sockaddr *)&sa, sizeof sa);
        socklen_t sl = sizeof sa;
        getsockname(l, (struct sockaddr *)&sa, &sl);
        listen(l, 1);
        a = socket(AF_INET, SOCK_STREAM | SOCK_CLOEXEC, 0);
        if (sndbuf) setsockopt(a, SOL_SOCKET, SO_SNDBUF, &sndbuf, sizeof sndbuf);
        if (connect_retry(a, (struct sockaddr *)&sa, sizeof sa) != 0) {
            close(a);
            close(l);
            make_pair(c, 0, sndbuf);
            return;
        }
        b = accept_retry(l);
        close(l);
        int one = 1;
        setsockopt(a, IPPROTO_TCP, TCP_NODELAY, &one, sizeof one);
    } else {
        int sv[2];
        CHECK(socketpair(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC, 0, sv) == 0, "socketpair");
        a = sv[0];
        b = sv[1];
        if (sndbuf) setsockopt(a, SOL_SOCKET, SO_SNDBUF, &sndbuf, sizeof sndbuf);
    }
    memset(c, 0, sizeof *c);
    c->fd = a;
    c->peer = b;
    c->tcp = tcp;
    c->exact = 1;
    c->budget = (size_t)-1;
}

int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size) {
    static int ringmade;
    if (!ringmade) {
        ringmade = 1;
        lean_object *r = livebft_tx_new(lean_box(0));
        g_ring = lean_unbox_usize(lean_io_result_get_value(r));
        lean_dec(r);
        CHECK(g_ring != 0, "tx_new made no ring (io_uring unavailable?)");
    }
    int fds0 = count_fds();
    inbuf b = { data, size, 0 };
    uint8_t h = in_u8(&b);
    uint8_t h2 = in_u8(&b);
    static const int bufs[] = { 0, 2048, 4608, 16384, 65536, 0, 8192, 1 };
    g_n = h2 & 0x80 ? 60 + (h2 & 0x7f) % 21 : 1 + (h2 & 7);
    MAXSTREAM = g_n > 16 ? (1u << 20) : (8u << 20);
    for (int i = 0; i < g_n; i++) {
        int tcp = (h & 3) == 3 ? (int)(i & 1) : (h & 1);
        int sb = bufs[(h >> 2) & 7];
        if (sb && sb <= 16384 && tcp) MAXSTREAM = 2u << 20;
        make_pair(&g_c[i], tcp, sb);
    }
    g_rd_on = (h & 0x20) != 0;
    g_rd_stop = 0;
    g_frame_seq = 0;
    pthread_create(&g_rd, NULL, reader, NULL);
    int ops = 0;
    while (!in_done(&b) && ops++ < 200) {
        uint8_t op = in_u8(&b);
        switch (op % 9) {
        case 0: case 1: case 2: op_tx(&b, 1); break;
        case 3: op_tx(&b, 0); break;
        case 4: reader_on(in_u8(&b) & 1); break;
        case 5: sync_all(); break;
        case 6: {
            conn *c = &g_c[in_u8(&b) % g_n];
            size_t k = in_u16(&b);
            pthread_mutex_lock(&g_mu);
            if (c->budget == (size_t)-1) c->budget = c->rcvlen + k;
            pthread_mutex_unlock(&g_mu);
            break;
        }
        case 7: {
            uint8_t x = in_u8(&b);
            conn *c = &g_c[x % g_n];
            pthread_mutex_lock(&g_mu);
            if (c->peer >= 0) {
                if (x & 0x80 && c->tcp) {
                    struct linger lg = { 1, 0 };
                    setsockopt(c->peer, SOL_SOCKET, SO_LINGER, &lg, sizeof lg);
                }
                close(c->peer);
                c->peer = -1;
                c->dead = 1;
            }
            pthread_mutex_unlock(&g_mu);
            break;
        }
        case 8: check_prefix(&g_c[in_u8(&b) % g_n]); break;
        }
    }
    sync_all();
    pthread_mutex_lock(&g_mu);
    g_rd_stop = 1;
    pthread_mutex_unlock(&g_mu);
    pthread_join(g_rd, NULL);
    for (int i = 0; i < g_n; i++) {
        conn *c = &g_c[i];
        if (c->peer >= 0) close(c->peer);
        if (c->tcp) {
            struct linger lg = { 1, 0 };
            setsockopt(c->fd, SOL_SOCKET, SO_LINGER, &lg, sizeof lg);
        }
        close(c->fd);
        free(c->exp);
        free(c->rcv);
        memset(c, 0, sizeof *c);
    }
    int fds1 = count_fds();
    CHECK(fds0 == fds1, "fd leak: %d before, %d after", fds0, fds1);
    return 0;
}
