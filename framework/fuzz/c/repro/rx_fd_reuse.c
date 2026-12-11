#include "../common.h"
#include <fcntl.h>
#include <sys/socket.h>
#include "../../../ffi/net.c"

const char *__asan_default_options(void) { return "detect_leaks=0"; }

int LLVMFuzzerTestOneInput(const uint8_t *d, size_t n) { (void)d; (void)n; return 0; }

static size_t ok_usize(lean_object *res) {
    if (!lean_io_result_is_ok(res)) { fprintf(stderr, "IO error\n"); exit(2); }
    size_t v = lean_unbox_usize(lean_io_result_get_value(res));
    lean_dec(res);
    return v;
}
static uint32_t ok_u32(lean_object *res) {
    if (!lean_io_result_is_ok(res)) { fprintf(stderr, "IO error\n"); exit(2); }
    uint32_t v = lean_unbox_uint32(lean_io_result_get_value(res));
    lean_dec(res);
    return v;
}

static size_t until_end(rx *r, uint32_t want, size_t *dead_bytes, uint32_t dead) {
    size_t got = 0;
    for (;;) {
        lean_object *res = livebft_rx_poll((size_t)r, 1);
        if (!lean_io_result_is_ok(res)) { fprintf(stderr, "poll error\n"); exit(2); }
        lean_object *a = lean_io_result_get_value(res);
        int ended = 0;
        if (getenv("REPRO_TRACE"))
            for (size_t i = 0; i < lean_array_size(a); i++) {
                const uint8_t *p = lean_sarray_cptr(lean_array_get_core(a, i));
                fprintf(stderr, "  event id %u kind %u num %u len %zu\n",
                        (uint32_t)p[0] << 24 | p[1] << 16 | p[2] << 8 | p[3], p[7], p[11],
                        lean_sarray_size(lean_array_get_core(a, i)) - RX_HDR);
            }
        for (size_t i = 0; i < lean_array_size(a); i++) {
            const uint8_t *p = lean_sarray_cptr(lean_array_get_core(a, i));
            size_t sz = lean_sarray_size(lean_array_get_core(a, i));
            uint32_t id = (uint32_t)p[0] << 24 | p[1] << 16 | p[2] << 8 | p[3];
            uint32_t kind = p[7];
            if (id == want && kind == RX_DATA) got += sz - RX_HDR;
            if (id == want && kind == RX_END) ended = 1;
            if (id == dead) *dead_bytes += sz - RX_HDR;
        }
        lean_dec(res);
        if (ended) return got;
    }
}

static int case1(void) {
    size_t w = ok_usize(livebft_waker_new(lean_box(0)));
    rx *r = (rx *)ok_usize(livebft_rx_new(w));
    int a[2], b[2];
    socketpair(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC, 0, a);
    uint32_t ida = ok_u32(livebft_rx_add((size_t)r, (uint32_t)a[0]));
    printf("case 1: A fd %d id %u queued (to_submit %u); rx_close(A)\n", a[0], ida, r->to_submit);
    lean_dec(livebft_rx_close((size_t)r, ida));
    socketpair(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC, 0, b);
    uint32_t idb = ok_u32(livebft_rx_add((size_t)r, (uint32_t)b[0]));
    printf("        B fd %d id %u (A's number: %s)\n", b[0], idb, b[0] == a[0] ? "yes" : "no");
    if (write(b[1], "hello", 5) != 5) return 2;
    close(b[1]);
    size_t dead = 0;
    size_t got = until_end(r, idb, &dead, ida);
    printf("        B's peer wrote 5 bytes and closed; B delivered %zu before its END\n", got);
    close(a[1]);
    return got != 5;
}

static int case2(void) {
    size_t w = ok_usize(livebft_waker_new(lean_box(0)));
    rx *r = (rx *)ok_usize(livebft_rx_new(w));
    enum { N = 65 };
    int s[N][2];
    uint32_t id[N];
    for (int i = 0; i < N; i++) {
        socketpair(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC, 0, s[i]);
        id[i] = ok_u32(livebft_rx_add((size_t)r, (uint32_t)s[i][0]));
    }
    lean_dec(livebft_rx_poll((size_t)r, 0));
    static char big[65536];
    for (int i = 0; i < N; i++) if (write(s[i][1], big, sizeof big) != sizeof big) return 2;
    int victim = -1;
    for (int tries = 0; tries < 100 && victim < 0; tries++) {
        lean_object *res = livebft_rx_poll((size_t)r, 0);
        if (getenv("REPRO_TRACE"))
            fprintf(stderr, "  poll: %zu events, to_submit %u, sq %u..%u\n",
                    lean_array_size(lean_io_result_get_value(res)), r->to_submit,
                    *r->sq_head, *r->sq_tail);
        lean_dec(res);
        usleep(1000);
        unsigned h = *r->sq_head, t = *r->sq_tail;
        for (unsigned q = h; q != t && victim < 0; q++) {
            struct io_uring_sqe *e = &r->sqes[r->sq_array[q & *r->sq_mask]];
            if (e->opcode == IORING_OP_RECV)
                for (int i = 0; i < N; i++) if (id[i] == e->user_data) victim = i;
        }
    }
    if (victim < 0) { printf("case 2: no re-arm was queued (kernel did not ENOBUFS)\n"); return 0; }
    printf("case 2: id %u (fd %d) is queued for re-arming (to_submit %u); rx_close it\n",
           id[victim], s[victim][0], r->to_submit);
    lean_dec(livebft_rx_close((size_t)r, id[victim]));
    int b[2];
    socketpair(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC, 0, b);
    uint32_t idb = ok_u32(livebft_rx_add((size_t)r, (uint32_t)b[0]));
    printf("        B fd %d id %u (the closed one's number: %s)\n", b[0], idb,
           b[0] == s[victim][0] ? "yes" : "no");
    if (write(b[1], "hello", 5) != 5) return 2;
    close(b[1]);
    size_t dead = 0;
    size_t got = until_end(r, idb, &dead, id[victim]);
    printf("        B's peer wrote 5 bytes and closed; B delivered %zu before its END\n", got);
    return got != 5;
}

int main(void) {
    setvbuf(stdout, NULL, _IONBF, 0);
    lean_initialize_runtime_module();
    int bad1 = case1(), bad2 = case2();
    printf("%s\n", bad1 || bad2 ? "LOST: bytes of a new connection went to a closed id's recv"
                                : "no loss");
    return bad1 || bad2;
}
