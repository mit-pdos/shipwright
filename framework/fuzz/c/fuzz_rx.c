#include "common.h"
#include <fcntl.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <sys/mman.h>
#include <sys/socket.h>
#include <sys/ioctl.h>
#include <linux/sockios.h>

static struct { void *p; size_t n; } g_maps[8];
static int g_nmaps;
static void *harness_mmap(void *a, size_t n, int prot, int fl, int fd, off_t off) {
    void *p = mmap(a, n, prot, fl, fd, off);
    if (p != MAP_FAILED && g_nmaps < 8) { g_maps[g_nmaps].p = p; g_maps[g_nmaps].n = n; g_nmaps++; }
    return p;
}
#define mmap harness_mmap
#include "../../ffi/net.c"
#undef mmap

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

enum { MAXCONN = 1200 };
#define MAXBYTES (24u << 20)
static uint64_t g_in_bytes;
static unsigned ENDWAIT_MS = 2000;

typedef struct {
    int tcp;
    int peer;
    int rxfd;
    int failed;
    uint64_t written, delivered;
    int peer_eof;
    int reset;
    int rxclosed;
    int ended;
    uint32_t id;
    uint64_t closed_in;
} conn;

static conn *g_c;
static uint32_t g_n;
static uint64_t g_npolls;
#define SLOT(id) ((id) & 0xffffu)
static uint32_t g_owner[0x10000];
static rx *g_rx;
static waker *g_w;
static int g_sleeping;
static int g_kicks;
static uint64_t g_nkicks, g_nwoken;
static int g_lfd = -1;
static struct sockaddr_in g_laddr;
static uint8_t g_wbuf[65536];
static uint64_t g_stat_events, g_stat_bytes, g_stat_enobufs_paths, g_reused;

static void make_listener(void) {
    if (g_lfd >= 0) return;
    g_lfd = socket(AF_INET, SOCK_STREAM | SOCK_CLOEXEC, 0);
    memset(&g_laddr, 0, sizeof g_laddr);
    g_laddr.sin_family = AF_INET;
    g_laddr.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
    CHECK(bind(g_lfd, (struct sockaddr *)&g_laddr, sizeof g_laddr) == 0, "bind");
    socklen_t l = sizeof g_laddr;
    getsockname(g_lfd, (struct sockaddr *)&g_laddr, &l);
    CHECK(listen(g_lfd, 4096) == 0, "listen");
}

static void set_nb(int fd) { fcntl(fd, F_SETFL, fcntl(fd, F_GETFL) | O_NONBLOCK); }

static int live(conn *c) { return !c->failed && !c->rxclosed && !c->ended; }

static int in_rearm(uint32_t id) {
    for (unsigned i = 0; i < g_rx->nrearm; i++) if (g_rx->rearm[i] == SLOT(id)) return 1;
    return 0;
}

static conn *conn_of(uint32_t id, uint32_t *kp) {
    if (!g_n) return NULL;
    uint32_t k = g_owner[SLOT(id)];
    if (k >= g_n || g_c[k].id != id || g_c[k].failed) {
        for (k = 0; k < g_n; k++)
            if (!g_c[k].failed && g_c[k].id == id)
                fail("event for id %u, of connection %u (closed %d), whose slot is "
                     "connection %u's now", id, k, g_c[k].rxclosed, g_owner[SLOT(id)]);
        return NULL;
    }
    *kp = k;
    return &g_c[k];
}

static void check_invariants(void) {
    rx *r = g_rx;
#ifdef RX_SLOT_BITS
    CHECK(r->nready <= r->nfree && r->nfree <= r->nids, "nready %u nfree %u nids %u",
          r->nready, r->nfree, r->nids);
    {
        static uint8_t freed[0x10000];
        memset(freed, 0, r->nids);
        uint32_t s = r->free_head;
        for (uint32_t i = 0; i < r->nfree; i++, s = r->slots[s].next) {
            CHECK(s < r->nids, "free list entry %u: slot %u of %u", i, s, r->nids);
            CHECK(!freed[s], "slot %u twice in the free list", s);
            freed[s] = 1;
            CHECK(r->fds[s] < 0 && !r->slots[s].busy, "free slot %u: fd %d busy %d",
                  s, r->fds[s], r->slots[s].busy);
        }
        for (s = 0; s < r->nids; s++) {
            uint32_t k = g_owner[s];
            CHECK(k < g_n && SLOT(g_c[k].id) == s, "slot %u has no connection", s);
            conn *c = &g_c[k];
            CHECK(rx_id(r, s) == c->id, "slot %u: id %u, its connection's %u", s, rx_id(r, s), c->id);
            int open = !c->failed && !c->rxclosed;
            CHECK((r->fds[s] >= 0) == open, "fds[%u]=%d but model open=%d", s, r->fds[s], open);
            if (open) CHECK(r->fds[s] == c->rxfd, "fds[%u]=%d != %d", s, r->fds[s], c->rxfd);
            if (open) CHECK(!freed[s], "slot %u of open id %u free", s, c->id);
        }
        for (unsigned i = 0; i < r->nrearm; i++)
            CHECK(r->rearm[i] < r->nids && r->slots[r->rearm[i]].busy,
                  "rearm[%u]=%u not a busy slot", i, r->rearm[i]);
    }
#else
    CHECK(r->nids == g_n, "nids %u != model %u", r->nids, g_n);
#endif
    CHECK(r->nrearm <= r->nids, "nrearm %u > nids %u", r->nrearm, r->nids);
    for (unsigned i = 0; i < r->nrearm; i++) {
        CHECK(r->rearm[i] < r->nids, "rearm[%u]=%u out of range", i, r->rearm[i]);
        for (unsigned j = 0; j < i; j++)
            CHECK(r->rearm[i] != r->rearm[j], "id %u noted twice for re-arming", r->rearm[i]);
    }
    unsigned q = *r->sq_tail - __atomic_load_n(r->sq_head, __ATOMIC_ACQUIRE);
    CHECK(q <= UR_SQ, "sq holds %u", q);
    CHECK(r->to_submit <= q, "to_submit %u > queued %u", r->to_submit, q);
#ifndef RX_SLOT_BITS
    for (uint32_t id = 0; id < g_n; id++) {
        conn *c = &g_c[id];
        int open = !c->failed && !c->rxclosed;
        CHECK((r->fds[id] >= 0) == open, "fds[%u]=%d but model open=%d", id, r->fds[id], open);
        if (open) CHECK(r->fds[id] == c->rxfd, "fds[%u]=%d != %d", id, r->fds[id], c->rxfd);
    }
#endif
}

static int g_fdreuse_ok = -1;
static int g_hold[64], g_nhold;
static int sq_names_fd(int fd) {
    rx *r = g_rx;
    for (unsigned q = __atomic_load_n(r->sq_head, __ATOMIC_ACQUIRE); q != *r->sq_tail; q++)
        if (r->sqes[r->sq_array[q & *r->sq_mask]].fd == fd) return 1;
    return 0;
}
static void hold_fd(int fd) {
    if (g_fdreuse_ok < 0) g_fdreuse_ok = getenv("NETFUZZ_FDREUSE") != NULL;
    if (g_fdreuse_ok || !sq_names_fd(fd) || g_nhold == 64) return;
    int z = open("/dev/null", O_RDONLY | O_CLOEXEC);
    if (z != fd) {
        CHECK(dup2(z, fd) == fd, "dup2");
        close(z);
    }
    g_hold[g_nhold++] = fd;
}
static void release_holds(int all) {
    int k = 0;
    for (int i = 0; i < g_nhold; i++) {
        if (!all && sq_names_fd(g_hold[i])) g_hold[k++] = g_hold[i];
        else close(g_hold[i]);
    }
    g_nhold = k;
}

static void do_rx_close(uint32_t k) {
    conn *c = &g_c[k];
    int fd = c->rxfd;
    if (c->failed) return;
    lean_object *res = livebft_rx_close((size_t)g_rx, c->id);
    CHECK(lean_io_result_is_ok(res), "rx_close error");
    lean_dec(res);
    if (!c->rxclosed) {
        VLOG("rx_close k=%u id=%u fd=%d (to_submit %u, noted %d)\n", k, c->id, c->rxfd,
             g_rx->to_submit, in_rearm(c->id));
        c->rxclosed = 1;
        c->closed_in = g_npolls;
        c->rxfd = -1;
        hold_fd(fd);
    }
}

static void add_conn(int tcp, int prewrite, int preeof, int smallbuf) {
    if (g_n >= MAXCONN) return;
    int rxfd, peer;
    if (tcp) {
        make_listener();
        peer = socket(AF_INET, SOCK_STREAM | SOCK_CLOEXEC, 0);
        if (smallbuf) {
            int v = 4096;
            setsockopt(peer, SOL_SOCKET, SO_SNDBUF, &v, sizeof v);
        }
        CHECK(connect_retry(peer, (struct sockaddr *)&g_laddr, sizeof g_laddr) == 0,
              "connect: %s", strerror(errno));
        rxfd = accept_retry(g_lfd);
        CHECK(rxfd >= 0, "accept: %s", strerror(errno));
        int one = 1;
        setsockopt(peer, IPPROTO_TCP, TCP_NODELAY, &one, sizeof one);
    } else {
        int sv[2];
        CHECK(socketpair(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC, 0, sv) == 0,
              "socketpair: %s", strerror(errno));
        rxfd = sv[0];
        peer = sv[1];
        if (smallbuf) {
            int v = 4096;
            setsockopt(peer, SOL_SOCKET, SO_SNDBUF, &v, sizeof v);
        }
    }
    set_nb(peer);
    uint32_t id = g_n++;
    conn *c = &g_c[id];
    memset(c, 0, sizeof *c);
    c->tcp = tcp;
    c->peer = peer;
    c->rxfd = rxfd;
    if (prewrite) {
        fill_pat(g_wbuf, id, 0, (size_t)prewrite);
        ssize_t w = send(peer, g_wbuf, (size_t)prewrite, MSG_NOSIGNAL);
        if (w > 0) c->written = (uint64_t)w;
    }
    if (preeof) { shutdown(peer, SHUT_WR); c->peer_eof = 1; }
    uint32_t nids0 = g_rx->nids;
    lean_object *res = livebft_rx_add((size_t)g_rx, (uint32_t)rxfd);
    if (!lean_io_result_is_ok(res)) {
        fail("rx_add(fd %d) answered an error (k %u, nids %u, to_submit %u)",
             rxfd, id, g_rx->nids, g_rx->to_submit);
    }
    uint32_t got = lean_unbox_uint32(lean_io_result_get_value(res));
    lean_dec(res);
    c->id = got;
#ifdef RX_SLOT_BITS
    CHECK(got != RX_WAKE && SLOT(got) < RX_SLOTS, "rx_add answered id %#x", got);
    for (uint32_t k = 0; k < id; k++)
        CHECK(g_c[k].failed || g_c[k].id != got, "rx_add answered id %u, connection %u's", got, k);
    if (SLOT(got) < nids0) {
        conn *p = &g_c[g_owner[SLOT(got)]];
        CHECK(p->rxclosed && p->closed_in < g_npolls,
              "id %u reuses connection %u's slot (id %u), which is %s", got,
              g_owner[SLOT(got)], p->id, !p->rxclosed ? "open" : "closed since the last poll began");
    } else
        CHECK(got == nids0 && g_rx->nids == nids0 + 1, "rx_add answered id %u, a new slot "
              "but not the next (%u)", got, nids0);
    g_owner[SLOT(got)] = id;
    g_reused += got != id;
#else
    CHECK(got == id, "rx_add answered id %u, expected %u", got, id);
    g_owner[SLOT(got)] = id;
#endif
    VLOG("add k=%u id=%u fd=%d tcp=%d pre=%d eof=%d\n", id, got, rxfd, tcp, prewrite, preeof);
}

static conn *pick(inbuf *b, uint32_t *idp) {
    if (!g_n) return NULL;
    uint32_t id = in_u16(b) % g_n;
    *idp = id;
    return &g_c[id];
}

static size_t len_of(inbuf *b) {
    uint8_t x = in_u8(b);
    switch (x >> 6) {
    case 0: return x & 63;
    case 1: return (size_t)(x & 63) * 256 + in_u8(b);
    case 2: return (size_t)((x & 63) + 1) * 2048 + in_u8(b);
    default: return (size_t)((x & 63) + 1) * 16384;
    }
}

static void peer_write(uint32_t id, size_t len) {
    conn *c = &g_c[id];
    if (c->peer < 0 || c->peer_eof) return;
    if (g_in_bytes + len > MAXBYTES) return;
    g_in_bytes += len;
    while (len) {
        size_t k = len < sizeof g_wbuf ? len : sizeof g_wbuf;
        fill_pat(g_wbuf, id, c->written, k);
        ssize_t w = send(c->peer, g_wbuf, k, MSG_NOSIGNAL);
        if (w <= 0) break;
        c->written += (uint64_t)w;
        len -= (size_t)w;
    }
}

static void handle_event(lean_object *ev, int *woken) {
    CHECK(lean_is_sarray(ev), "event is not a ByteArray");
    size_t sz = lean_sarray_size(ev);
    CHECK(sz >= RX_HDR, "event of %zu bytes", sz);
    const uint8_t *p = lean_sarray_cptr(ev);
    uint32_t id = (uint32_t)p[0] << 24 | p[1] << 16 | p[2] << 8 | p[3];
    uint32_t kind = (uint32_t)p[4] << 24 | p[5] << 16 | p[6] << 8 | p[7];
    uint32_t num = (uint32_t)p[8] << 24 | p[9] << 16 | p[10] << 8 | p[11];
    g_stat_events++;
    if (kind == RX_WOKEN) {
        CHECK(id == RX_WAKE && num == 0 && sz == RX_HDR, "bad WOKEN %u/%u/%zu", id, num, sz);
        CHECK(++g_nwoken <= g_nkicks, "WOKEN number %lu, after only %lu eventfd writes",
              (unsigned long)g_nwoken, (unsigned long)g_nkicks);
        CHECK(!*woken, "two WOKEN in one poll");
        *woken = 1;
        g_kicks = 0;
        return;
    }
    CHECK(kind == RX_DATA || kind == RX_END, "bad kind %u", kind);
    uint32_t rid = id;
    conn *c = conn_of(rid, &id);
    CHECK(c, "event for id %u, never handed out", rid);
    CHECK(!c->failed, "event for id %u whose add failed", id);
    CHECK(!c->rxclosed, "%s for id %u after rx_close", kind == RX_DATA ? "DATA" : "END", id);
    CHECK(!c->ended, "%s for id %u after its END", kind == RX_DATA ? "DATA" : "END", id);
    if (kind == RX_DATA) {
        size_t len = sz - RX_HDR;
        CHECK(num == 0, "DATA num %u", num);
        CHECK(len > 0, "empty DATA for id %u", id);
        CHECK(len <= UR_BUFSZ, "DATA of %zu bytes", len);
        CHECK(c->delivered + len <= c->written,
              "id %u: DATA beyond what the peer wrote (delivered %lu + %zu > written %lu)",
              id, (unsigned long)c->delivered, len, (unsigned long)c->written);
        size_t i = diff_pat(p + RX_HDR, id, c->delivered, len);
        if (i < len) {
                long from = -1;
                for (uint64_t k = 0; k + 8 <= c->written && from < 0; k++) {
                    size_t m = 0;
                    while (m < 8 && m < len - i && p[RX_HDR + i + m] == pat(id, k + m)) m++;
                    if (m == 8 || m == len - i) from = (long)k;
                }
                fail("id %u: DATA byte %zu (stream offset %lu) is not the peer's "
                     "(chunk of %zu; its bytes there match stream offset %ld; written %lu)",
                     id, i, (unsigned long)(c->delivered + i), len, from,
                     (unsigned long)c->written);
        }
        c->delivered += len;
        g_stat_bytes += len;
        return;
    }
    CHECK(sz == RX_HDR, "END with %zu bytes", sz);
    if (num == 0) {
        CHECK(c->peer_eof, "id %u: END 0 but the peer has not closed", id);
        if (!(c->reset && c->tcp))
            CHECK(c->delivered == c->written, "id %u: END 0 with %lu of %lu bytes delivered",
                  id, (unsigned long)c->delivered, (unsigned long)c->written);
    } else {
        CHECK(c->reset && num == ECONNRESET, "id %u: END errno %u (%s), reset=%d",
              id, num, strerror((int)num), c->reset);
        if (!c->tcp)
            CHECK(c->delivered == c->written, "id %u: unix reset END with %lu of %lu bytes",
                  id, (unsigned long)c->delivered, (unsigned long)c->written);
    }
    c->ended = 1;
    VLOG("END id=%u num=%u delivered=%lu\n", id, num, (unsigned long)c->delivered);
    do_rx_close(id);
}

static int event_due(void) {
    if (g_kicks) return 1;
    if (*g_rx->cq_head != __atomic_load_n(g_rx->cq_tail, __ATOMIC_ACQUIRE)) return 1;
    for (uint32_t id = 0; id < g_n; id++) {
        conn *c = &g_c[id];
        if (live(c) && !in_rearm(c->id) && (c->delivered < c->written || c->peer_eof)) return 1;
    }
    return 0;
}

static void do_poll(int wait) {
    if (wait && !event_due()) wait = 0;
    if (wait) wd_arm("rx_poll(wait)", 5000);
    VLOG("poll(%d) to_submit %u\n", wait, g_rx->to_submit);
    unsigned b_sub = g_rx->to_submit, b_ch = *g_rx->cq_head, b_ct = *g_rx->cq_tail,
             b_sh = *g_rx->sq_head, b_st = *g_rx->sq_tail;
    g_npolls++;
    lean_object *res = livebft_rx_poll((size_t)g_rx, (uint8_t)wait);
    wd_disarm();
    CHECK(lean_io_result_is_ok(res), "rx_poll answered an error (to_submit %u nrearm %u)",
          g_rx->to_submit, g_rx->nrearm);
    lean_object *a = lean_io_result_get_value(res);
    CHECK(lean_is_array(a), "poll answer not an array");
    size_t n = lean_array_size(a);
    int woken = 0;
    if (getenv("NETFUZZ_TRACEPOLL"))
        fprintf(stderr, "poll(%d): before sub %u sq %u..%u cq %u..%u; after sub %u sq %u..%u "
                "cq %u..%u nrearm %u; %zu events\n", wait, b_sub, b_sh, b_st, b_ch, b_ct,
                g_rx->to_submit, *g_rx->sq_head, *g_rx->sq_tail, *g_rx->cq_head,
                *g_rx->cq_tail, g_rx->nrearm, n);
    for (size_t i = 0; i < n; i++) handle_event(lean_array_get_core(a, i), &woken);
    lean_dec(res);
    if (g_rx->nrearm) g_stat_enobufs_paths++;
    release_holds(0);
}

static void churn(unsigned n, uint8_t g) {
    uint32_t nids0 = g_rx->nids;
    unsigned made = 0;
    for (unsigned i = 0; i < n && g_n < MAXCONN; i++, made++) {
        add_conn(0, 0, 0, 0);
        uint32_t k = g_n - 1;
        if (g & (1u << (i & 7))) { do_poll(0); check_invariants(); }
        do_rx_close(k);
        close(g_c[k].peer);
        g_c[k].peer = -1;
        g_c[k].peer_eof = 1;
        do_poll(0);
        check_invariants();
    }
#ifdef RX_SLOT_BITS
    CHECK(g_rx->nids <= nids0 + 8 + made / 4, "churn of %u connections grew the tables "
          "from %u to %u slots", made, nids0, g_rx->nids);
    VLOG("churn of %u: %u -> %u slots\n", made, nids0, g_rx->nids);
    if (getenv("NETFUZZ_CHURNSTAT"))
        fprintf(stderr, "churn of %u: +%u slots\n", made, g_rx->nids - nids0);
#else
    (void)nids0;
#endif
}

static void do_reset(uint32_t id) {
    conn *c = &g_c[id];
    if (c->peer < 0) return;
    if (c->tcp) {
        struct linger lg = { 1, 0 };
        setsockopt(c->peer, SOL_SOCKET, SO_LINGER, &lg, sizeof lg);
    } else {
        if (c->rxfd < 0) return;
        uint8_t z = 0;
        if (send(c->rxfd, &z, 1, MSG_NOSIGNAL) != 1) return;
    }
    close(c->peer);
    c->peer = -1;
    c->peer_eof = 1;
    c->reset = 1;
}

static void setup(void) {
    g_nmaps = 0;
    lean_object *res = livebft_waker_new(lean_box(0));
    CHECK(lean_io_result_is_ok(res), "waker_new");
    g_w = (waker *)lean_unbox_usize(lean_io_result_get_value(res));
    lean_dec(res);
    res = livebft_rx_new((size_t)g_w);
    CHECK(lean_io_result_is_ok(res), "rx_new");
    g_rx = (rx *)lean_unbox_usize(lean_io_result_get_value(res));
    lean_dec(res);
    g_n = 0;
    g_npolls = 0;
    g_sleeping = 0;
    g_kicks = 0;
    g_nkicks = g_nwoken = 0;
    g_in_bytes = 0;
}

static void teardown(void) {
    for (uint32_t id = 0; id < g_n; id++) {
        conn *c = &g_c[id];
        if (c->failed && c->rxfd >= 0) close(c->rxfd);
        else do_rx_close(id);
        if (c->peer >= 0) close(c->peer);
    }
    for (uint32_t id = 0; id < g_n; id++) do_rx_close(id);
    release_holds(1);
    close(g_rx->ring);
    for (int i = 0; i < g_nmaps; i++) munmap(g_maps[i].p, g_maps[i].n);
    free(g_rx->bufs);
    free(g_rx->fds);
#ifdef RX_SLOT_BITS
    free(g_rx->slots);
#endif
    free(g_rx->rearm);
    free(g_rx);
    close(g_w->efd);
    free(g_w);
    g_rx = NULL;
    g_w = NULL;
}

static void drain(void) {
    for (uint32_t id = 0; id < g_n; id++) {
        conn *c = &g_c[id];
        if (live(c) && !c->peer_eof) { shutdown(c->peer, SHUT_WR); c->peer_eof = 1; }
    }
    uint64_t t0 = now_ns(), seen = 0;
    for (;;) {
        do_poll(0);
        check_invariants();
        int left = 0;
        for (uint32_t id = 0; id < g_n; id++) if (live(&g_c[id])) left++;
        if (!left && !g_kicks) return;
        uint64_t prog = g_stat_events + g_stat_bytes;
        if (prog != seen) { seen = prog; t0 = now_ns(); }
        if (now_ns() - t0 > (uint64_t)ENDWAIT_MS * 1000000ull) {
            for (uint32_t id = 0; id < g_n; id++) {
                conn *c = &g_c[id];
                if (live(c)) {
                    int inq = -1, outq = -1;
                    ioctl(c->rxfd, FIONREAD, &inq);
                    if (c->peer >= 0) ioctl(c->peer, SIOCOUTQ, &outq);
                    fprintf(stderr, "  stalled id %u fd %d tcp %d: delivered %lu of %lu, "
                            "reset %d, noted for re-arm %d; unread in its socket %d, "
                            "in the peer's send queue %d\n", id, c->rxfd, c->tcp,
                            (unsigned long)c->delivered, (unsigned long)c->written,
                            c->reset, in_rearm(c->id), inq, outq);
                }
            }
            {
                rx *r = g_rx;
                unsigned h = __atomic_load_n(r->sq_head, __ATOMIC_ACQUIRE), t = *r->sq_tail;
                fprintf(stderr, "  sq head %u tail %u to_submit %u cq head %u tail %u\n",
                        h, t, r->to_submit, *r->cq_head, *r->cq_tail);
                for (unsigned i = h; i != t && i - h < 4; i++) {
                    struct io_uring_sqe *q = &r->sqes[r->sq_array[i & *r->sq_mask]];
                    fprintf(stderr, "  sqe[%u] op %u fd %d user_data %llu flags %#x\n", i,
                            q->opcode, q->fd, (unsigned long long)q->user_data, q->flags);
                }
                errno = 0;
                int n = ur_enter(r->ring, r->to_submit, 0, IORING_ENTER_GETEVENTS);
                fprintf(stderr, "  a direct io_uring_enter(%u): %d (%s); sq head now %u, cq tail %u\n",
                        r->to_submit, n, strerror(errno), *r->sq_head, *r->cq_tail);
            }
            fail("liveness: %d connection(s) %s not ended %d ms after their peers shut "
                 "down (kicks pending %d, to_submit %u, nrearm %u, sq_flags %#x)",
                 left, left == 1 ? "has" : "have", ENDWAIT_MS, g_kicks, g_rx->to_submit,
                 g_rx->nrearm, *g_rx->sq_flags);
        }
        usleep(200);
    }
}

int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size) {
    if (!g_c) {
        g_c = calloc(MAXCONN, sizeof *g_c);
        if (getenv("NETFUZZ_ENDWAIT_MS")) ENDWAIT_MS = (unsigned)atoi(getenv("NETFUZZ_ENDWAIT_MS"));
    }
    make_listener();
    int fds0 = count_fds();
    inbuf b = { data, size, 0 };
    setup();
    int ops = 0;
    while (!in_done(&b) && ops++ < 4000) {
        uint8_t op = in_u8(&b);
        uint32_t id;
        conn *c;
        switch (op % 16) {
        case 0: add_conn(0, 0, 0, 0); break;
        case 1: { uint8_t f = in_u8(&b); add_conn(f & 1, f & 2 ? (f >> 2) * 64 : 0, f & 4, f & 8); break; }
        case 2: if ((c = pick(&b, &id))) peer_write(id, len_of(&b)); else len_of(&b); break;
        case 3: if ((c = pick(&b, &id)) && c->peer >= 0 && !c->peer_eof) {
                    shutdown(c->peer, SHUT_WR); c->peer_eof = 1; }
                break;
        case 4: if ((c = pick(&b, &id)) && c->peer >= 0) {
                    close(c->peer); c->peer = -1; c->peer_eof = 1; }
                break;
        case 5: if ((c = pick(&b, &id))) do_reset(id); break;
        case 6: if ((c = pick(&b, &id))) {
                    do_rx_close(id);
                    if (in_u8(&b) & 1 && c->peer >= 0) { close(c->peer); c->peer = -1; c->peer_eof = 1; }
                }
                break;
        case 7: case 8: do_poll(0); break;
        case 9: do_poll(1); break;
        case 10: {
            uint8_t on = in_u8(&b) & 1;
            livebft_waker_sleeping((size_t)g_w, on);
            g_sleeping = on;
            break;
        }
        case 11:
            livebft_waker_wake((size_t)g_w);
            if (g_sleeping) { g_kicks++; g_nkicks++; }
            g_sleeping = 0;
            break;
        case 12: {
            uint8_t f = in_u8(&b);
            unsigned n = f & 0x80 ? 64u * ((f & 7) + 1) : (f & 0x7f) + 1;
            uint8_t g = in_u8(&b);
            if ((f & 0xc0) == 0xc0) { churn(n, g); break; }
            for (unsigned i = 0; i < n; i++)
                add_conn(g & 1 ? (i % 3 == 0) : 0, g & 2 ? 1 + (g >> 3) * 7 : 0, g & 4, 0);
            break;
        }
        case 13: {
            size_t len = len_of(&b);
            for (uint32_t i = 0; i < g_n; i++) if (live(&g_c[i])) peer_write(i, len);
            break;
        }
        case 14: usleep(in_u8(&b) * 2u); break;
        case 15: {
            uint8_t x = in_u8(&b);
            if (x & 1) {
                livebft_waker_close((size_t)g_w);
                g_kicks++;
                g_nkicks++;
                lean_object *res = livebft_waker_closed((size_t)g_w);
                CHECK(lean_unbox(lean_io_result_get_value(res)) == 1, "waker_closed");
                lean_dec(res);
            } else {
                do_poll(0);
            }
            break;
        }
        }
        check_invariants();
    }
    drain();
    teardown();
    int fds1 = count_fds();
    CHECK(fds0 == fds1, "fd leak: %d open before the input, %d after", fds0, fds1);
    return 0;
}
