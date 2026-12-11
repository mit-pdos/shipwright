#include "common.h"
#include <fcntl.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <poll.h>
#include <sys/ioctl.h>
#include <sys/socket.h>
#include <linux/sockios.h>
#include "../../ffi/net.c"

#include <poll.h>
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

static size_t MAXSTREAM = 48u << 20;

static int g_fd = -1;
static int g_peer = -1;
static int g_tcp;
static int g_dead;
static uint8_t *g_exp;
static size_t g_explen, g_expcap;
static int g_exp_exact = 1;

static pthread_mutex_t g_mu = PTHREAD_MUTEX_INITIALIZER;
static uint8_t *g_rcv;
static size_t g_rcvlen, g_rcvcap, g_checked;
static int g_rd_on, g_rd_stop, g_rd_eof;
static size_t g_rd_budget;
static pthread_t g_rd;

static uint64_t g_rev_written, g_rev_read;
static int g_rev_eof;

static uint64_t g_frame_seq;
static uint64_t g_stat_nb_short, g_stat_nb_eagain, g_stat_errs, g_stat_recvs;

static void *reader(void *a) {
    (void)a;
    static uint8_t tmp[1 << 16];
    for (;;) {
        pthread_mutex_lock(&g_mu);
        int stop = g_rd_stop, on = g_rd_on, fd = g_peer;
        size_t budget = g_rd_budget, have = g_rcvlen;
        pthread_mutex_unlock(&g_mu);
        if (stop) return NULL;
        if (!on || fd < 0) { usleep(100); continue; }
        struct pollfd p = { .fd = fd, .events = POLLIN };
        if (poll(&p, 1, 5) <= 0) continue;
        size_t want = sizeof tmp;
        if (budget != (size_t)-1 && budget - have < want) want = budget - have;
        ssize_t n = want ? recv(fd, tmp, want, MSG_DONTWAIT) : 0;
        pthread_mutex_lock(&g_mu);
        if (n > 0) {
            if (g_rcvlen + (size_t)n > g_rcvcap) {
                g_rcvcap = (g_rcvlen + (size_t)n) * 2;
                g_rcv = realloc(g_rcv, g_rcvcap);
            }
            memcpy(g_rcv + g_rcvlen, tmp, (size_t)n);
            g_rcvlen += (size_t)n;
        } else if (n == 0 && want) {
            g_rd_eof = 1;
        }
        if (g_rd_budget != (size_t)-1 && g_rcvlen >= g_rd_budget && g_peer >= 0) {
            g_dead = 1;
            close(g_peer);
            g_peer = -1;
        }
        pthread_mutex_unlock(&g_mu);
    }
}

static int is_dead(void) {
    pthread_mutex_lock(&g_mu);
    int d = g_dead;
    pthread_mutex_unlock(&g_mu);
    return d;
}

static void exp_append(const uint8_t *p, size_t n) {
    if (!n) return;
    if (g_explen + n > g_expcap) {
        g_expcap = (g_explen + n) * 2 + 4096;
        g_exp = realloc(g_exp, g_expcap);
    }
    memcpy(g_exp + g_explen, p, n);
    g_explen += n;
}

static void check_prefix(void) {
    pthread_mutex_lock(&g_mu);
    size_t n = g_rcvlen;
    if (g_exp_exact)
        CHECK(n <= g_explen, "the other end received %zu bytes, only %zu were reported written",
              n, g_explen);
    size_t m = n < g_explen ? n : g_explen;
    for (size_t i = g_checked; i < m; i++)
        if (g_rcv[i] != g_exp[i]) {
            pthread_mutex_unlock(&g_mu);
            fail("stream byte %zu: received %#x, expected %#x (received %zu, committed %zu)",
                 i, g_rcv[i], g_exp[i], n, g_explen);
        }
    g_checked = m;
    pthread_mutex_unlock(&g_mu);
}

static void sync_all(void) {
    if (is_dead()) { check_prefix(); return; }
    pthread_mutex_lock(&g_mu);
    g_rd_on = 1;
    pthread_mutex_unlock(&g_mu);
    uint64_t t0 = now_ns();
    for (;;) {
        check_prefix();
        pthread_mutex_lock(&g_mu);
        size_t n = g_rcvlen;
        int dead = g_dead;
        pthread_mutex_unlock(&g_mu);
        if (dead) return;
        int outq = 0, inq = 0;
        ioctl(g_fd, SIOCOUTQ, &outq);
        ioctl(g_peer, FIONREAD, &inq);
        if (n == g_explen && outq == 0 && inq == 0) break;
        CHECK(now_ns() - t0 < 5000000000ull,
              "sync: received %zu of %zu committed bytes after 5 s (sender queue %d, "
              "receiver queue %d)", n, g_explen, outq, inq);
        usleep(100);
    }
    check_prefix();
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

static lean_object *make_frames(inbuf *b, uint8_t **cat, size_t *catlen) {
    uint8_t c = in_u8(b);
    size_t n = c & 0x80 ? 64 + (c & 0x7f) * 2 : (c & 0x7f) % 70;
    lean_object *a = lean_mk_empty_array_with_capacity(lean_box(n));
    size_t total = 0, cap = 0;
    uint8_t *buf = NULL;
    lean_object *last = NULL;
    for (size_t j = 0; j < n; j++) {
        lean_object *f;
        uint8_t alias = in_u8(b);
        if (last && (alias & 15) == 0) {
            f = last;
            lean_inc(f);
        } else {
            size_t sz = frame_size(b);
            if (total + sz > (4u << 20)) sz = 0;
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

static const int k_gone[] = { EPIPE, ECONNRESET };

static void reader_on(int on) {
    pthread_mutex_lock(&g_mu);
    g_rd_on = on;
    pthread_mutex_unlock(&g_mu);
}

static int do_send(lean_object *frames, const uint8_t *cat, size_t catlen) {
    reader_on(1);
    wd_arm("livebft_tcp_send", 15000);
    lean_object *res = livebft_tcp_send((uint32_t)g_fd, frames);
    wd_disarm();
    if (lean_io_result_is_ok(res)) {
        lean_dec(res);
        if (g_exp_exact) exp_append(cat, catlen);
        return 0;
    }
    g_stat_errs++;
    int e = io_err_is(res, k_gone, 2);
    lean_dec(res);
    CHECK(is_dead(), "tcp_send failed (errno %d) with the other end still there", e);
    CHECK(e, "tcp_send failed with an error not EPIPE/ECONNRESET");
    if (g_exp_exact) { exp_append(cat, catlen); g_exp_exact = 0; }
    return e;
}

static void op_send_nb(inbuf *b, int follow) {
    uint8_t *cat;
    size_t catlen;
    lean_object *frames = make_frames(b, &cat, &catlen);
    if (g_explen + catlen > MAXSTREAM) { lean_dec(frames); free(cat); return; }
    lean_object *res = livebft_tcp_send_nb((uint32_t)g_fd, frames);
    if (lean_io_result_is_ok(res)) {
        size_t w = lean_unbox_usize(lean_io_result_get_value(res));
        lean_dec(res);
        CHECK(w <= catlen, "send_nb answered %zu of %zu bytes", w, catlen);
        if (w < catlen) g_stat_nb_short++;
        if (w == 0 && catlen) g_stat_nb_eagain++;
        if (g_exp_exact) exp_append(cat, w);
        check_prefix();
        if (follow && w < catlen) {
            lean_object *rest = unwritten(frames, w);
            do_send(rest, cat + w, catlen - w);
            lean_dec(rest);
            check_prefix();
        }
    } else {
        g_stat_errs++;
        int e = io_err_is(res, k_gone, 2);
        lean_dec(res);
        CHECK(is_dead(), "send_nb failed (errno %d) with the other end still there", e);
        CHECK(e, "send_nb failed with an error not EPIPE/ECONNRESET");
        if (g_exp_exact) { exp_append(cat, catlen); g_exp_exact = 0; }
    }
    lean_dec(frames);
    free(cat);
}

static void op_send(inbuf *b) {
    uint8_t *cat;
    size_t catlen;
    lean_object *frames = make_frames(b, &cat, &catlen);
    if (g_explen + catlen <= MAXSTREAM) do_send(frames, cat, catlen);
    lean_dec(frames);
    free(cat);
    check_prefix();
}

static void op_rev_write(inbuf *b) {
    if (is_dead() || g_rev_eof) return;
    size_t k = 1 + in_u16(b) % 40000;
    static uint8_t tmp[40001];
    fill_pat(tmp, 0xfffff, g_rev_written, k);
    pthread_mutex_lock(&g_mu);
    ssize_t w = g_peer >= 0 ? send(g_peer, tmp, k, MSG_DONTWAIT | MSG_NOSIGNAL) : -1;
    pthread_mutex_unlock(&g_mu);
    if (w > 0) g_rev_written += (uint64_t)w;
}

static void op_recv(inbuf *b) {
    uint8_t f = in_u8(b);
    size_t sz = f & 0x80 ? in_u16(b) % 3000 : in_u8(b) % 64;
    size_t cap = sz + (f & 1 ? 0 : in_u16(b) % 70000);
    size_t pos = f & 2 ? in_u16(b) % (sz + 40) : (f & 4 ? sz : 0);
    size_t max;
    switch ((f >> 3) & 3) {
    case 0: max = in_u8(b) % 33; break;
    case 1: max = in_u16(b); break;
    case 2: max = 0; break;
    default: max = (size_t)in_u16(b) * 16; break;
    }
    int shared = f & 0x40;
    if (is_dead()) return;
    if (g_rev_read == g_rev_written && !g_rev_eof) return;
    lean_object *buf = lean_alloc_sarray(1, sz, cap);
    for (size_t i = 0; i < sz; i++) lean_sarray_cptr(buf)[i] = (uint8_t)(i * 7 + f);
    uint8_t *orig = malloc(sz + 1);
    memcpy(orig, lean_sarray_cptr(buf), sz);
    if (shared) lean_inc(buf);
    size_t keep = pos > sz ? 0 : sz - pos;
    size_t from = sz - keep;
    wd_arm("livebft_tcp_recv", 5000);
    lean_object *res = livebft_tcp_recv((uint32_t)g_fd, buf, pos, max);
    wd_disarm();
    g_stat_recvs++;
    if (!lean_io_result_is_ok(res) && is_dead()) {
        if (shared) {
            CHECK(lean_sarray_size(buf) == sz && memcmp(lean_sarray_cptr(buf), orig, sz) == 0,
                  "tcp_recv changed a shared buffer");
            lean_dec(buf);
        }
        lean_dec(res);
        free(orig);
        return;
    }
    CHECK(lean_io_result_is_ok(res), "tcp_recv failed");
    lean_object *r = lean_io_result_get_value(res);
    size_t rs = lean_sarray_size(r);
    CHECK(rs >= keep, "tcp_recv answered %zu bytes, fewer than the %zu kept", rs, keep);
    size_t got = rs - keep;
    CHECK(got <= max, "tcp_recv took %zu bytes, max %zu", got, max);
    CHECK(lean_sarray_capacity(r) >= rs, "capacity %zu < size %zu", lean_sarray_capacity(r), rs);
    CHECK(memcmp(lean_sarray_cptr(r), orig + from, keep) == 0, "tcp_recv: kept bytes differ");
    CHECK(g_rev_read + got <= g_rev_written, "tcp_recv: more bytes than were written");
    size_t d = diff_pat(lean_sarray_cptr(r) + keep, 0xfffff, g_rev_read, got);
    CHECK(d == got, "tcp_recv: received byte %zu (stream offset %lu) differs", d,
          (unsigned long)(g_rev_read + d));
    if (got == 0 && max && g_rev_read < g_rev_written)
        fail("tcp_recv answered nothing with bytes waiting");
    g_rev_read += got;
    if (shared) {
        CHECK(r != buf, "tcp_recv reused a shared buffer");
        CHECK(lean_sarray_size(buf) == sz && memcmp(lean_sarray_cptr(buf), orig, sz) == 0,
              "tcp_recv changed a shared buffer");
        lean_dec(buf);
    }
    lean_dec(res);
    free(orig);
}

static void make_pair(int tcp, int sndbuf, int rcvbuf) {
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
        CHECK(connect_retry(a, (struct sockaddr *)&sa, sizeof sa) == 0, "connect");
        b = accept_retry(l);
        close(l);
        int one = 1;
        setsockopt(a, IPPROTO_TCP, TCP_NODELAY, &one, sizeof one);
        if (rcvbuf) setsockopt(b, SOL_SOCKET, SO_RCVBUF, &rcvbuf, sizeof rcvbuf);
    } else {
        int sv[2];
        CHECK(socketpair(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC, 0, sv) == 0, "socketpair");
        a = sv[0];
        b = sv[1];
        if (sndbuf) setsockopt(a, SOL_SOCKET, SO_SNDBUF, &sndbuf, sizeof sndbuf);
    }
    g_fd = a;
    g_peer = b;
    g_tcp = tcp;
}

int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size) {
    static int selftest;
    if (!selftest) {
        selftest = 1;
        static const int one[] = { ECONNRESET }, two[] = { EPIPE };
        lean_object *r = io_errno(EPIPE);
        CHECK(io_err_is(r, k_gone, 2) == EPIPE && !io_err_is(r, one, 1), "io_err_is EPIPE");
        lean_dec(r);
        r = io_errno(ECONNRESET);
        CHECK(io_err_is(r, k_gone, 2) == ECONNRESET && !io_err_is(r, two, 1), "io_err_is ECONNRESET");
        lean_dec(r);
    }
    int fds0 = count_fds();
    inbuf b = { data, size, 0 };
    uint8_t h = in_u8(&b);
    static const int bufs[] = { 0, 2048, 4608, 16384, 65536, 0, 8192, 1 };
    make_pair(h & 1, bufs[(h >> 1) & 7], h & 0x10 ? 16384 : 0);
    MAXSTREAM = bufs[(h >> 1) & 7] && bufs[(h >> 1) & 7] <= 16384 ? 3u << 20 : 48u << 20;
    g_dead = 0;
    g_explen = 0;
    g_exp_exact = 1;
    g_rcvlen = g_checked = 0;
    g_rd_on = (h & 0x20) != 0;
    g_rd_stop = g_rd_eof = 0;
    g_rd_budget = (size_t)-1;
    g_rev_written = g_rev_read = 0;
    g_rev_eof = 0;
    g_frame_seq = 0;
    pthread_create(&g_rd, NULL, reader, NULL);
    int ops = 0;
    while (!in_done(&b) && ops++ < 300) {
        uint8_t op = in_u8(&b);
        switch (op % 12) {
        case 0: case 1: op_send_nb(&b, 1); break;
        case 2: op_send_nb(&b, 0); break;
        case 3: op_send(&b); break;
        case 4: reader_on(in_u8(&b) & 1); break;
        case 5: sync_all(); break;
        case 6: op_rev_write(&b); break;
        case 7: op_recv(&b); break;
        case 8: {
            size_t k = in_u16(&b);
            pthread_mutex_lock(&g_mu);
            if (g_rd_budget == (size_t)-1) g_rd_budget = g_rcvlen + k;
            pthread_mutex_unlock(&g_mu);
            break;
        }
        case 9:
            pthread_mutex_lock(&g_mu);
            if (g_peer >= 0 && !g_rev_eof) { shutdown(g_peer, SHUT_WR); g_rev_eof = 1; }
            pthread_mutex_unlock(&g_mu);
            break;
        case 10: {
            pthread_mutex_lock(&g_mu);
            if (g_peer >= 0) {
                if (in_u8(&b) & 1 && g_tcp) {
                    struct linger lg = { 1, 0 };
                    setsockopt(g_peer, SOL_SOCKET, SO_LINGER, &lg, sizeof lg);
                }
                close(g_peer);
                g_peer = -1;
                g_dead = 1;
            }
            pthread_mutex_unlock(&g_mu);
            break;
        }
        case 11: check_prefix(); break;
        }
    }
    sync_all();
    pthread_mutex_lock(&g_mu);
    g_rd_stop = 1;
    pthread_mutex_unlock(&g_mu);
    pthread_join(g_rd, NULL);
    if (g_peer >= 0) close(g_peer);
    close(g_fd);
    g_peer = g_fd = -1;
    int fds1 = count_fds();
    CHECK(fds0 == fds1, "fd leak: %d before, %d after", fds0, fds1);
    return 0;
}
