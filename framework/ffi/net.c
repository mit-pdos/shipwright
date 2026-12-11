#define _GNU_SOURCE
#include <lean/lean.h>
#include <errno.h>
#include <fcntl.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <arpa/inet.h>
#include <stdio.h>
#include <poll.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/uio.h>
#include <unistd.h>

static lean_obj_res io_errno(int e) {
    return lean_io_result_mk_error(lean_decode_io_error(e, NULL));
}

static lean_obj_res io_fd(int fd) {
    return lean_io_result_mk_ok(lean_box_uint32((uint32_t)fd));
}

static socklen_t sockaddr_of(uint8_t v6, b_lean_obj_arg addr, uint16_t port,
                             struct sockaddr_storage *ss) {
    memset(ss, 0, sizeof *ss);
    if (v6) {
        struct sockaddr_in6 *a = (struct sockaddr_in6 *)ss;
        a->sin6_family = AF_INET6;
        a->sin6_port = htons(port);
        memcpy(&a->sin6_addr, lean_sarray_cptr(addr), 16);
        return sizeof *a;
    }
    struct sockaddr_in *a = (struct sockaddr_in *)ss;
    a->sin_family = AF_INET;
    a->sin_port = htons(port);
    memcpy(&a->sin_addr, lean_sarray_cptr(addr), 4);
    return sizeof *a;
}

lean_obj_res livebft_tcp_listen(uint8_t v6, b_lean_obj_arg addr, uint16_t port,
                                uint32_t backlog) {
    struct sockaddr_storage ss;
    socklen_t len = sockaddr_of(v6, addr, port, &ss);
    int fd = socket(ss.ss_family, SOCK_STREAM | SOCK_CLOEXEC, 0);
    if (fd < 0) return io_errno(errno);
    int one = 1;
    setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &one, sizeof one);
    if (bind(fd, (struct sockaddr *)&ss, len) < 0 || listen(fd, (int)backlog) < 0) {
        int e = errno;
        close(fd);
        return io_errno(e);
    }
    return io_fd(fd);
}

lean_obj_res livebft_tcp_accept(uint32_t lfd) {
    int fd;
    do fd = accept4((int)lfd, NULL, NULL, SOCK_CLOEXEC);
    while (fd < 0 && (errno == EINTR || errno == ECONNABORTED));
    if (fd < 0) return io_errno(errno);
    return io_fd(fd);
}

lean_obj_res livebft_tcp_peer(uint32_t fd) {
    struct sockaddr_storage ss;
    socklen_t len = sizeof ss;
    char host[INET6_ADDRSTRLEN] = "?", out[INET6_ADDRSTRLEN + 16];
    if (getpeername((int)fd, (struct sockaddr *)&ss, &len) < 0)
        return lean_io_result_mk_ok(lean_mk_string("?"));
    if (ss.ss_family == AF_INET6) {
        struct sockaddr_in6 *a = (struct sockaddr_in6 *)&ss;
        inet_ntop(AF_INET6, &a->sin6_addr, host, sizeof host);
        snprintf(out, sizeof out, "[%s]:%u", host, ntohs(a->sin6_port));
    } else {
        struct sockaddr_in *a = (struct sockaddr_in *)&ss;
        inet_ntop(AF_INET, &a->sin_addr, host, sizeof host);
        snprintf(out, sizeof out, "%s:%u", host, ntohs(a->sin_port));
    }
    return lean_io_result_mk_ok(lean_mk_string(out));
}

lean_obj_res livebft_tcp_connect(uint8_t v6, b_lean_obj_arg addr, uint16_t port,
                                 uint32_t timeout_ms) {
    struct sockaddr_storage ss;
    socklen_t len = sockaddr_of(v6, addr, port, &ss);
    int fd = socket(ss.ss_family, SOCK_STREAM | SOCK_CLOEXEC | SOCK_NONBLOCK, 0);
    if (fd < 0) return io_errno(errno);
    int e = 0;
    if (connect(fd, (struct sockaddr *)&ss, len) < 0) {
        if (errno != EINPROGRESS) {
            e = errno;
        } else {
            struct pollfd p = { .fd = fd, .events = POLLOUT };
            int r;
            do r = poll(&p, 1, (int)timeout_ms);
            while (r < 0 && errno == EINTR);
            if (r == 0) {
                close(fd);
                return lean_io_result_mk_error(
                    lean_mk_io_user_error(lean_mk_string("i/o timeout")));
            }
            socklen_t elen = sizeof e;
            if (r < 0) e = errno;
            else if (getsockopt(fd, SOL_SOCKET, SO_ERROR, &e, &elen) < 0) e = errno;
        }
    }
    if (e) {
        close(fd);
        return io_errno(e);
    }
    int flags = fcntl(fd, F_GETFL);
    fcntl(fd, F_SETFL, flags & ~O_NONBLOCK);
    int one = 1;
    setsockopt(fd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof one);
    return io_fd(fd);
}

lean_obj_res livebft_tcp_recv(uint32_t fd, lean_obj_arg buf, size_t pos, size_t max) {
    size_t size = lean_sarray_size(buf);
    if (pos > size) pos = size;
    size_t keep = size - pos;
    lean_object *r;
    if (lean_is_exclusive(buf) && lean_sarray_capacity(buf) >= keep + max) {
        r = buf;
        if (pos) memmove(lean_sarray_cptr(r), lean_sarray_cptr(r) + pos, keep);
    } else {
        r = lean_alloc_sarray(1, keep, keep + max);
        memcpy(lean_sarray_cptr(r), lean_sarray_cptr(buf) + pos, keep);
        lean_dec(buf);
    }
    lean_to_sarray(r)->m_size = keep;
    ssize_t n;
    do n = recv((int)fd, lean_sarray_cptr(r) + keep, max, 0);
    while (n < 0 && errno == EINTR);
    if (n < 0) {
        int e = errno;
        lean_dec(r);
        return io_errno(e);
    }
    lean_to_sarray(r)->m_size = keep + (size_t)n;
    return lean_io_result_mk_ok(r);
}

static int send_frames(int fd, b_lean_obj_arg frames, int flags, size_t *written) {
    enum { BATCH = 64 };
    size_t n = lean_array_size(frames);
    size_t i = 0, off = 0;
    size_t total = 0;
    while (i < n) {
        struct iovec iov[BATCH];
        int k = 0;
        size_t asked = 0;
        for (size_t j = i; j < n && k < BATCH; j++) {
            lean_object *f = lean_array_get_core(frames, j);
            size_t skip = j == i ? off : 0;
            size_t len = lean_sarray_size(f) - skip;
            if (len == 0) continue;
            iov[k].iov_base = lean_sarray_cptr(f) + skip;
            iov[k].iov_len = len;
            asked += len;
            k++;
        }
        if (k == 0) break;
        struct msghdr msg = { .msg_iov = iov, .msg_iovlen = (size_t)k };
        ssize_t w = sendmsg(fd, &msg, flags);
        if (w < 0) {
            if (errno == EINTR) continue;
            if ((flags & MSG_DONTWAIT) && (errno == EAGAIN || errno == EWOULDBLOCK))
                break;
            *written = total;
            return errno;
        }
        total += (size_t)w;
        size_t left = (size_t)w;
        while (i < n) {
            size_t len = lean_sarray_size(lean_array_get_core(frames, i)) - off;
            if (left < len) { off += left; break; }
            left -= len;
            i++;
            off = 0;
        }
        if ((flags & MSG_DONTWAIT) && (size_t)w < asked) break;
    }
    *written = total;
    return 0;
}

lean_obj_res livebft_tcp_send(uint32_t fd, b_lean_obj_arg frames) {
    size_t written;
    int e = send_frames((int)fd, frames, MSG_NOSIGNAL, &written);
    if (e) return io_errno(e);
    return lean_io_result_mk_ok(lean_box(0));
}

lean_obj_res livebft_tcp_send_nb(uint32_t fd, b_lean_obj_arg frames) {
    size_t written;
    int e = send_frames((int)fd, frames, MSG_NOSIGNAL | MSG_DONTWAIT, &written);
    if (e) return io_errno(e);
    return lean_io_result_mk_ok(lean_box_usize(written));
}

lean_obj_res livebft_tcp_close(uint32_t fd) {
    shutdown((int)fd, SHUT_RDWR);
    close((int)fd);
    return lean_io_result_mk_ok(lean_box(0));
}

lean_obj_res livebft_tcp_shutdown(uint32_t fd) {
    shutdown((int)fd, SHUT_RDWR);
    return lean_io_result_mk_ok(lean_box(0));
}

#include <stdlib.h>
#include <sys/eventfd.h>
#include <sys/mman.h>
#include <sys/syscall.h>
#include <linux/io_uring.h>
#include <linux/sockios.h>
#include <sys/ioctl.h>
#include <time.h>

enum { RX_DATA = 1, RX_END = 2, RX_WOKEN = 3 };
enum { RX_HDR = 12 };
#define RX_WAKE 0xffffffffu

enum { UR_SQ = 64, UR_CQ = 4096, UR_NBUF = 64, UR_BUFSZ = 1 << 14, UR_BGID = 0 };

#define RX_SLOT_BITS 16
#define RX_SLOT_MASK ((1u << RX_SLOT_BITS) - 1)
#define RX_SLOTS RX_SLOT_MASK

typedef struct {
    int efd;
    int sleeping;
    int closed;
} waker;

lean_obj_res livebft_waker_new(lean_obj_arg w) {
    (void)w;
    waker *k = calloc(1, sizeof *k);
    if (!k) return io_errno(ENOMEM);
    k->efd = eventfd(0, EFD_CLOEXEC);
    if (k->efd < 0) return io_errno(errno);
    return lean_io_result_mk_ok(lean_box_usize((size_t)k));
}

static void waker_kick(waker *k) {
    uint64_t one = 1;
    ssize_t r;
    do r = write(k->efd, &one, sizeof one);
    while (r < 0 && errno == EINTR);
}

lean_obj_res livebft_waker_wake(size_t h) {
    waker *k = (waker *)h;
    if (__atomic_exchange_n(&k->sleeping, 0, __ATOMIC_SEQ_CST)) waker_kick(k);
    return lean_io_result_mk_ok(lean_box(0));
}

lean_obj_res livebft_waker_sleeping(size_t h, uint8_t on) {
    waker *k = (waker *)h;
    __atomic_store_n(&k->sleeping, on, __ATOMIC_SEQ_CST);
    return lean_io_result_mk_ok(lean_box(0));
}

lean_obj_res livebft_waker_close(size_t h) {
    waker *k = (waker *)h;
    __atomic_store_n(&k->closed, 1, __ATOMIC_SEQ_CST);
    waker_kick(k);
    return lean_io_result_mk_ok(lean_box(0));
}

lean_obj_res livebft_waker_closed(size_t h) {
    waker *k = (waker *)h;
    return lean_io_result_mk_ok(
        lean_box(__atomic_load_n(&k->closed, __ATOMIC_SEQ_CST) ? 1 : 0));
}

typedef struct {
    uint32_t next;
    uint16_t gen;
    uint8_t busy;
    uint8_t ended;
    uint8_t suspect;
} rx_slot;

typedef struct {
    int ring;
    int efd;
    uint64_t efdval;
    int *fds;
    rx_slot *slots;
    uint32_t nids, cap;
    uint32_t free_head, free_tail, nfree, nready;
    unsigned *sq_head, *sq_tail, *sq_mask, *sq_array, *sq_flags;
    unsigned *cq_head, *cq_tail, *cq_mask;
    struct io_uring_sqe *sqes;
    struct io_uring_cqe *cqes;
    unsigned to_submit;
    struct io_uring_buf_ring *br;
    uint8_t *bufs;
    uint16_t br_tail;
    uint32_t *rearm;
    unsigned nrearm;
    int rewake;
    uint64_t swept;
} rx;

static int ur_setup(unsigned entries, struct io_uring_params *p) {
    return (int)syscall(__NR_io_uring_setup, entries, p);
}
static int ur_enter(int fd, unsigned submit, unsigned min, unsigned flags) {
    return (int)syscall(__NR_io_uring_enter, fd, submit, min, flags, NULL, 0);
}
static int ur_register(int fd, unsigned op, void *arg, unsigned n) {
    return (int)syscall(__NR_io_uring_register, fd, op, arg, n);
}

enum { UR_BUSY_TRIES = 16 };

static int ur_flush(rx *r, unsigned min) {
    int tries = 0;
    for (;;) {
        int n = ur_enter(r->ring, r->to_submit, min, IORING_ENTER_GETEVENTS);
        if (n >= 0) {
            r->to_submit -= (unsigned)n < r->to_submit ? (unsigned)n : r->to_submit;
            return 0;
        }
        if (errno == EINTR) {
            if (min) continue;
            return 0;
        }
        if (errno != EAGAIN && errno != EBUSY) return errno;
        if (*r->cq_head != __atomic_load_n(r->cq_tail, __ATOMIC_ACQUIRE)) return EBUSY;
        if (++tries >= UR_BUSY_TRIES) return EBUSY;
    }
}

static struct io_uring_sqe *ur_sqe(rx *r) {
    unsigned tail = *r->sq_tail;
    while (tail - __atomic_load_n(r->sq_head, __ATOMIC_ACQUIRE) > *r->sq_mask) {
        int e = ur_flush(r, 0);
        if (e) {
            errno = e;
            return NULL;
        }
    }
    unsigned i = tail & *r->sq_mask;
    struct io_uring_sqe *s = &r->sqes[i];
    memset(s, 0, sizeof *s);
    r->sq_array[i] = i;
    __atomic_store_n(r->sq_tail, tail + 1, __ATOMIC_RELEASE);
    r->to_submit++;
    return s;
}

static int ur_arm_wake(rx *r) {
    struct io_uring_sqe *s = ur_sqe(r);
    if (!s) return errno;
    s->opcode = IORING_OP_READ;
    s->fd = r->efd;
    s->addr = (uint64_t)(uintptr_t)&r->efdval;
    s->len = sizeof r->efdval;
    s->user_data = RX_WAKE;
    return 0;
}

static int ur_arm_recv(rx *r, uint32_t id) {
    struct io_uring_sqe *s = ur_sqe(r);
    if (!s) return errno;
    s->opcode = IORING_OP_RECV;
    s->fd = r->fds[id];
    s->ioprio = IORING_RECV_MULTISHOT;
    s->flags = IOSQE_BUFFER_SELECT;
    s->buf_group = UR_BGID;
    s->user_data = id;
    return 0;
}

static void rx_free(rx *r, uint32_t id) {
    if (r->nfree) r->slots[r->free_tail].next = id;
    else r->free_head = id;
    r->free_tail = id;
    r->nfree++;
}

static void rx_done(rx *r, uint32_t id) {
    if (!r->slots[id].busy) return;
    r->slots[id].busy = 0;
    if (r->fds[id] < 0) rx_free(r, id);
}

static uint32_t rx_id(rx *r, uint32_t id) {
    return (uint32_t)r->slots[id].gen << RX_SLOT_BITS | id;
}

static uint32_t rx_slot_of(rx *r, uint32_t cid) {
    uint32_t id = cid & RX_SLOT_MASK;
    return id < r->nids && rx_id(r, id) == cid ? id : r->nids;
}

static int ur_arm_noted(rx *r) {
    if (r->rewake) {
        int e = ur_arm_wake(r);
        if (e) return e == EBUSY ? 0 : e;
        r->rewake = 0;
    }
    unsigned i = 0;
    while (i < r->nrearm) {
        uint32_t id = r->rearm[i];
        if (r->fds[id] >= 0) {
            int e = ur_arm_recv(r, id);
            if (e) {
                if (e != EBUSY) return e;
                memmove(r->rearm, r->rearm + i, (r->nrearm - i) * sizeof *r->rearm);
                r->nrearm -= i;
                return 0;
            }
        } else rx_done(r, id);
        i++;
    }
    r->nrearm = 0;
    return 0;
}

static void ur_give_buf(rx *r, uint16_t bid) {
    struct io_uring_buf *b = &r->br->bufs[r->br_tail & (UR_NBUF - 1)];
    b->addr = (uint64_t)(uintptr_t)(r->bufs + (size_t)bid * UR_BUFSZ);
    b->len = UR_BUFSZ;
    b->bid = bid;
    r->br_tail++;
    __atomic_store_n(&r->br->tail, r->br_tail, __ATOMIC_RELEASE);
}

static void ur_unqueue_recv(rx *r, uint32_t id) {
    for (unsigned q = __atomic_load_n(r->sq_head, __ATOMIC_ACQUIRE); q != *r->sq_tail; q++) {
        struct io_uring_sqe *s = &r->sqes[r->sq_array[q & *r->sq_mask]];
        if (s->opcode == IORING_OP_RECV && s->user_data == id) {
            memset(s, 0, sizeof *s);
            s->opcode = IORING_OP_NOP;
            s->user_data = id;
        }
    }
}

lean_obj_res livebft_rx_new(size_t w) {
    rx *r = calloc(1, sizeof *r);
    if (!r) return io_errno(ENOMEM);
    r->efd = ((waker *)w)->efd;
    struct io_uring_params p;
    memset(&p, 0, sizeof p);
    p.flags = IORING_SETUP_CQSIZE | IORING_SETUP_SINGLE_ISSUER |
              IORING_SETUP_DEFER_TASKRUN | IORING_SETUP_TASKRUN_FLAG;
    p.cq_entries = UR_CQ;
    int fd = ur_setup(UR_SQ, &p);
    if (fd < 0) return io_errno(errno);
    if (!(p.features & IORING_FEAT_SINGLE_MMAP)) return io_errno(ENOSYS);
    size_t sqsz = p.sq_off.array + p.sq_entries * sizeof(unsigned);
    size_t cqsz = p.cq_off.cqes + p.cq_entries * sizeof(struct io_uring_cqe);
    uint8_t *m = mmap(NULL, sqsz > cqsz ? sqsz : cqsz, PROT_READ | PROT_WRITE,
                      MAP_SHARED | MAP_POPULATE, fd, IORING_OFF_SQ_RING);
    if (m == MAP_FAILED) return io_errno(errno);
    struct io_uring_sqe *sqes = mmap(NULL, p.sq_entries * sizeof *sqes,
        PROT_READ | PROT_WRITE, MAP_SHARED | MAP_POPULATE, fd, IORING_OFF_SQES);
    if (sqes == MAP_FAILED) return io_errno(errno);
    r->ring = fd;
    r->sq_head = (unsigned *)(m + p.sq_off.head);
    r->sq_tail = (unsigned *)(m + p.sq_off.tail);
    r->sq_mask = (unsigned *)(m + p.sq_off.ring_mask);
    r->sq_array = (unsigned *)(m + p.sq_off.array);
    r->sq_flags = (unsigned *)(m + p.sq_off.flags);
    r->cq_head = (unsigned *)(m + p.cq_off.head);
    r->cq_tail = (unsigned *)(m + p.cq_off.tail);
    r->cq_mask = (unsigned *)(m + p.cq_off.ring_mask);
    r->cqes = (struct io_uring_cqe *)(m + p.cq_off.cqes);
    r->sqes = sqes;
    r->br = mmap(NULL, UR_NBUF * sizeof(struct io_uring_buf), PROT_READ | PROT_WRITE,
                 MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    r->bufs = malloc((size_t)UR_NBUF * UR_BUFSZ);
    if (r->br == MAP_FAILED || !r->bufs) return io_errno(ENOMEM);
    struct io_uring_buf_reg reg;
    memset(&reg, 0, sizeof reg);
    reg.ring_addr = (uint64_t)(uintptr_t)r->br;
    reg.ring_entries = UR_NBUF;
    reg.bgid = UR_BGID;
    if (ur_register(fd, IORING_REGISTER_PBUF_RING, &reg, 1) < 0) return io_errno(errno);
    for (uint16_t b = 0; b < UR_NBUF; b++) ur_give_buf(r, b);
    int e = ur_arm_wake(r);
    if (e) return io_errno(e);
    return lean_io_result_mk_ok(lean_box_usize((size_t)r));
}

lean_obj_res livebft_rx_add(size_t h, uint32_t fd) {
    rx *r = (rx *)h;
    uint32_t id;
    if (r->nready) {
        id = r->free_head;
        r->free_head = r->slots[id].next;
        r->nfree--;
        r->nready--;
        r->slots[id].gen++;
    } else {
        if (r->nids == RX_SLOTS) return io_errno(ENOMEM);
        if (r->nids == r->cap) {
            uint32_t cap = r->cap ? 2 * r->cap : 16;
            if (cap > RX_SLOTS) cap = RX_SLOTS;
            int *fds = realloc(r->fds, cap * sizeof *fds);
            if (!fds) return io_errno(ENOMEM);
            r->fds = fds;
            rx_slot *slots = realloc(r->slots, cap * sizeof *slots);
            if (!slots) return io_errno(ENOMEM);
            r->slots = slots;
            uint32_t *rearm = realloc(r->rearm, cap * sizeof *rearm);
            if (!rearm) return io_errno(ENOMEM);
            r->rearm = rearm;
            r->cap = cap;
        }
        id = r->nids++;
        r->slots[id].gen = 0;
    }
    r->fds[id] = (int)fd;
    r->slots[id].busy = 1;
    r->slots[id].ended = 0;
    r->slots[id].suspect = 0;
    int e = ur_arm_recv(r, id);
    if (e == EBUSY) r->rearm[r->nrearm++] = id;
    else if (e) {
        r->fds[id] = -1;
        rx_done(r, id);
        return io_errno(e);
    }
    return lean_io_result_mk_ok(lean_box_uint32(rx_id(r, id)));
}

static void put_be32(uint8_t *p, uint32_t v) {
    p[0] = v >> 24; p[1] = v >> 16; p[2] = v >> 8; p[3] = v;
}

static lean_object *rx_event(uint32_t id, uint32_t kind, uint32_t num,
                             const uint8_t *data, size_t len) {
    lean_object *e = lean_alloc_sarray(1, RX_HDR + len, RX_HDR + len);
    uint8_t *p = lean_sarray_cptr(e);
    put_be32(p, id); put_be32(p + 4, kind); put_be32(p + 8, num);
    if (len) memcpy(p + RX_HDR, data, len);
    return e;
}

static uint64_t mono_ns(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (uint64_t)t.tv_sec * 1000000000u + (uint64_t)t.tv_nsec;
}

enum { RX_SWEEP_NS = 500 * 1000 * 1000, RX_SWEEP_BATCH = 256 };

static lean_object *rx_sweep(rx *r, lean_object *out) {
    uint64_t now = mono_ns();
    if (now - r->swept < RX_SWEEP_NS) return out;
    r->swept = now;
    struct pollfd pf[RX_SWEEP_BATCH];
    uint32_t ids[RX_SWEEP_BATCH];
    uint32_t id = 0;
    while (id < r->nids) {
        unsigned n = 0;
        for (; id < r->nids && n < RX_SWEEP_BATCH; id++) {
            if (r->fds[id] < 0 || !r->slots[id].busy || r->slots[id].ended)
                continue;
            pf[n].fd = r->fds[id];
            pf[n].events = POLLRDHUP;
            pf[n].revents = 0;
            ids[n++] = id;
        }
        if (n == 0) continue;
        if (poll(pf, n, 0) < 0) return out;
        for (unsigned i = 0; i < n; i++) {
            rx_slot *sl = &r->slots[ids[i]];
            int inq = 1;
            if (pf[i].revents & (POLLERR | POLLHUP | POLLRDHUP))
                if (ioctl(pf[i].fd, SIOCINQ, &inq) < 0) inq = 1;
            if (inq != 0) { sl->suspect = 0; continue; }
            if (!sl->suspect) { sl->suspect = 1; continue; }
            int err = 0;
            socklen_t len = sizeof err;
            if (getsockopt(pf[i].fd, SOL_SOCKET, SO_ERROR, &err, &len) < 0)
                err = errno;
            sl->ended = 1;
            out = lean_array_push(out,
                rx_event(rx_id(r, ids[i]), RX_END, (uint32_t)err, NULL, 0));
        }
    }
    return out;
}

lean_obj_res livebft_rx_poll(size_t h, uint8_t wait) {
    rx *r = (rx *)h;
    lean_object *out = lean_mk_empty_array();
    int e = 0;
    r->nready = r->nfree;
    if (wait || r->to_submit ||
        (__atomic_load_n(r->sq_flags, __ATOMIC_ACQUIRE) & IORING_SQ_TASKRUN))
        e = ur_flush(r, wait ? 1 : 0);
    unsigned head = *r->cq_head;
    unsigned tail = __atomic_load_n(r->cq_tail, __ATOMIC_ACQUIRE);
    if (e && (e != EBUSY || head == tail)) { lean_dec(out); return io_errno(e); }
    for (; head != tail; head++) {
        struct io_uring_cqe *c = &r->cqes[head & *r->cq_mask];
        uint32_t id = (uint32_t)c->user_data;
        int res = c->res;
        if (id == RX_WAKE) {
            r->rewake = 1;
            out = lean_array_push(out, rx_event(RX_WAKE, RX_WOKEN, 0, NULL, 0));
            continue;
        }
        int live = id < r->nids && r->fds[id] >= 0 && !r->slots[id].ended;
        if (c->flags & IORING_CQE_F_BUFFER) {
            uint16_t bid = c->flags >> IORING_CQE_BUFFER_SHIFT;
            if (live && res > 0)
                out = lean_array_push(out, rx_event(rx_id(r, id), RX_DATA, 0,
                    r->bufs + (size_t)bid * UR_BUFSZ, (size_t)res));
            ur_give_buf(r, bid);
        }
        if (c->flags & IORING_CQE_F_MORE) continue;
        if (!live) {
            if (id < r->nids) rx_done(r, id);
        } else if (res > 0 || res == -ENOBUFS) r->rearm[r->nrearm++] = id;
        else {
            r->slots[id].busy = 0;
            out = lean_array_push(out, rx_event(rx_id(r, id), RX_END, res == 0 ? 0 : -res, NULL, 0));
        }
    }
    __atomic_store_n(r->cq_head, head, __ATOMIC_RELEASE);
    e = ur_arm_noted(r);
    if (e) { lean_dec(out); return io_errno(e); }
    out = rx_sweep(r, out);
    return lean_io_result_mk_ok(out);
}

lean_obj_res livebft_rx_close(size_t h, uint32_t cid) {
    rx *r = (rx *)h;
    uint32_t id = rx_slot_of(r, cid);
    if (id < r->nids && r->fds[id] >= 0 && !r->slots[id].busy) rx_free(r, id);
    if (id < r->nids && r->fds[id] >= 0) {
        int fd = r->fds[id];
        r->fds[id] = -1;
        ur_unqueue_recv(r, id);
        shutdown(fd, SHUT_RDWR);
        close(fd);
    }
    return lean_io_result_mk_ok(lean_box(0));
}

lean_obj_res livebft_errno(uint32_t e) {
    return io_errno((int)e);
}

enum { TX_SQ = 64 };

typedef struct {
    int ring;
    unsigned *sq_head, *sq_tail, *sq_mask, *sq_array;
    unsigned *cq_head, *cq_tail, *cq_mask;
    struct io_uring_sqe *sqes;
    struct io_uring_cqe *cqes;
    struct msghdr *msgs;
    size_t nmsgs;
    struct iovec *iovs;
    size_t niovs;
} txr;

lean_obj_res livebft_tx_new(lean_obj_arg w) {
    (void)w;
    if (getenv("LIVEBFT_TX_NOURING")) return lean_io_result_mk_ok(lean_box_usize(0));
    struct io_uring_params p;
    memset(&p, 0, sizeof p);
    p.flags = IORING_SETUP_SUBMIT_ALL | IORING_SETUP_COOP_TASKRUN;
    int fd = ur_setup(TX_SQ, &p);
    if (fd < 0) return lean_io_result_mk_ok(lean_box_usize(0));
    txr *t = calloc(1, sizeof *t);
    if (!t) { close(fd); return lean_io_result_mk_ok(lean_box_usize(0)); }
    size_t sqsz = p.sq_off.array + p.sq_entries * sizeof(unsigned);
    size_t cqsz = p.cq_off.cqes + p.cq_entries * sizeof(struct io_uring_cqe);
    uint8_t *sq = mmap(NULL, sqsz, PROT_READ | PROT_WRITE,
                       MAP_SHARED | MAP_POPULATE, fd, IORING_OFF_SQ_RING);
    uint8_t *cq = mmap(NULL, cqsz, PROT_READ | PROT_WRITE,
                       MAP_SHARED | MAP_POPULATE, fd, IORING_OFF_CQ_RING);
    struct io_uring_sqe *sqes = mmap(NULL, p.sq_entries * sizeof *sqes,
        PROT_READ | PROT_WRITE, MAP_SHARED | MAP_POPULATE, fd, IORING_OFF_SQES);
    if (sq == MAP_FAILED || cq == MAP_FAILED || sqes == MAP_FAILED) {
        close(fd); free(t);
        return lean_io_result_mk_ok(lean_box_usize(0));
    }
    t->ring = fd;
    t->sq_head = (unsigned *)(sq + p.sq_off.head);
    t->sq_tail = (unsigned *)(sq + p.sq_off.tail);
    t->sq_mask = (unsigned *)(sq + p.sq_off.ring_mask);
    t->sq_array = (unsigned *)(sq + p.sq_off.array);
    t->cq_head = (unsigned *)(cq + p.cq_off.head);
    t->cq_tail = (unsigned *)(cq + p.cq_off.tail);
    t->cq_mask = (unsigned *)(cq + p.cq_off.ring_mask);
    t->cqes = (struct io_uring_cqe *)(cq + p.cq_off.cqes);
    t->sqes = sqes;
    return lean_io_result_mk_ok(lean_box_usize((size_t)t));
}

#define TX_ERR (1ull << 63)

static int tx_grow(txr *t, size_t msgs, size_t iovs) {
    if (msgs > t->nmsgs) {
        size_t n = msgs < 64 ? 64 : 2 * msgs;
        void *m = realloc(t->msgs, n * sizeof *t->msgs);
        if (!m) return ENOMEM;
        t->msgs = m; t->nmsgs = n;
    }
    if (iovs > t->niovs) {
        size_t n = iovs < 256 ? 256 : 2 * iovs;
        void *v = realloc(t->iovs, n * sizeof *t->iovs);
        if (!v) return ENOMEM;
        t->iovs = v; t->niovs = n;
    }
    return 0;
}

lean_obj_res livebft_tx_send(size_t h, b_lean_obj_arg fds, b_lean_obj_arg frames) {
    txr *t = (txr *)h;
    size_t n = lean_array_size(fds);
    uint64_t *res = calloc(n ? n : 1, sizeof *res);
    if (!res) return io_errno(ENOMEM);
    if (!t) {
        for (size_t i = 0; i < n; i++) {
            size_t w = 0;
            int fd = (int)lean_unbox_uint32(lean_array_get_core(fds, i));
            int e = send_frames(fd, lean_array_get_core(frames, i),
                                MSG_NOSIGNAL | MSG_DONTWAIT, &w);
            res[i] = e ? (TX_ERR | (uint64_t)e) : (uint64_t)w;
        }
    } else {
        size_t total_iov = 0;
        for (size_t i = 0; i < n; i++)
            total_iov += lean_array_size(lean_array_get_core(frames, i));
        int e = tx_grow(t, n ? n : 1, total_iov + 1);
        if (e) { free(res); return io_errno(e); }
        size_t iv = 0;
        for (size_t i = 0; i < n; i++) {
            lean_object *fs = lean_array_get_core(frames, i);
            size_t k = lean_array_size(fs);
            struct msghdr *m = &t->msgs[i];
            memset(m, 0, sizeof *m);
            m->msg_iov = &t->iovs[iv];
            size_t used = 0;
            for (size_t j = 0; j < k && used < 1024; j++) {
                lean_object *f = lean_array_get_core(fs, j);
                size_t len = lean_sarray_size(f);
                if (len == 0) continue;
                t->iovs[iv + used].iov_base = lean_sarray_cptr(f);
                t->iovs[iv + used].iov_len = len;
                used++;
            }
            m->msg_iovlen = used;
            iv += k;
        }
        size_t done = 0;
        while (done < n) {
            unsigned batch = (unsigned)((n - done) < TX_SQ ? (n - done) : TX_SQ);
            unsigned tail = *t->sq_tail;
            unsigned mask = *t->sq_mask;
            for (unsigned j = 0; j < batch; j++) {
                size_t i = done + j;
                unsigned idx = (tail + j) & mask;
                struct io_uring_sqe *s = &t->sqes[idx];
                memset(s, 0, sizeof *s);
                s->opcode = IORING_OP_SENDMSG;
                s->fd = (int)lean_unbox_uint32(lean_array_get_core(fds, i));
                s->addr = (uint64_t)(uintptr_t)&t->msgs[i];
                s->len = 1;
                s->msg_flags = MSG_NOSIGNAL | MSG_DONTWAIT;
                s->user_data = i;
                t->sq_array[idx] = idx;
            }
            __atomic_store_n(t->sq_tail, tail + batch, __ATOMIC_RELEASE);
            unsigned submit = batch, reaped = 0;
            while (reaped < batch) {
                int r = ur_enter(t->ring, submit, batch - reaped,
                                 IORING_ENTER_GETEVENTS);
                if (r < 0 && errno != EINTR && errno != EAGAIN && errno != EBUSY) {
                    free(res); return io_errno(errno);
                }
                if (r > 0) submit -= (unsigned)r < submit ? (unsigned)r : submit;
                unsigned head = *t->cq_head;
                unsigned ctail = __atomic_load_n(t->cq_tail, __ATOMIC_ACQUIRE);
                while (head != ctail) {
                    struct io_uring_cqe *c = &t->cqes[head & *t->cq_mask];
                    size_t i = (size_t)c->user_data;
                    if (c->res >= 0) res[i] = (uint64_t)c->res;
                    else if (c->res == -EAGAIN) res[i] = 0;
                    else res[i] = TX_ERR | (uint64_t)(-c->res);
                    head++;
                    reaped++;
                }
                __atomic_store_n(t->cq_head, head, __ATOMIC_RELEASE);
            }
            done += batch;
        }
    }
    lean_object *out = lean_alloc_array(n, n);
    for (size_t i = 0; i < n; i++)
        lean_array_set_core(out, i, lean_box_uint64(res[i]));
    free(res);
    return lean_io_result_mk_ok(out);
}
