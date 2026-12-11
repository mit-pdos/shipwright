#include "../common.h"
#include <sys/socket.h>
#include "../../../ffi/net.c"

const char *__asan_default_options(void) { return "detect_leaks=0"; }
int LLVMFuzzerTestOneInput(const uint8_t *d, size_t n) { (void)d; (void)n; return 0; }

int main(int argc, char **argv) {
    setvbuf(stdout, NULL, _IONBF, 0);
    lean_initialize_runtime_module();
    struct rlimit rl;
    getrlimit(RLIMIT_NOFILE, &rl);
    rl.rlim_cur = rl.rlim_max;
    setrlimit(RLIMIT_NOFILE, &rl);
    int n = argc > 1 ? atoi(argv[1]) : 4500;
    int waitlast = argc > 2;
    lean_object *res = livebft_waker_new(lean_box(0));
    size_t w = lean_unbox_usize(lean_io_result_get_value(res));
    lean_dec(res);
    res = livebft_rx_new(w);
    rx *r = (rx *)lean_unbox_usize(lean_io_result_get_value(res));
    lean_dec(res);
    int *peer = calloc((size_t)n, sizeof *peer);
    int nadd_err = 0, maxrearm = 0;
    for (int i = 0; i < n; i++) {
        int sv[2];
        if (socketpair(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC, 0, sv)) { perror("socketpair"); return 2; }
        if (write(sv[1], "x", 1) != 1) return 2;
        shutdown(sv[1], SHUT_WR);
        peer[i] = sv[1];
        res = livebft_rx_add((size_t)r, (uint32_t)sv[0]);
        if (!lean_io_result_is_ok(res)) nadd_err++;
        lean_dec(res);
        if ((int)r->nrearm > maxrearm) maxrearm = (int)r->nrearm;
    }
    printf("added %d (errors %d); noted for arming at most %d; cq %u..%u; sq_flags %#x "
           "(CQ_OVERFLOW %d)\n", n, nadd_err, maxrearm, *r->cq_head, *r->cq_tail, *r->sq_flags,
           !!(*r->sq_flags & IORING_SQ_CQ_OVERFLOW));
    int ended = 0, data = 0, polls = 0, errs = 0;
    uint64_t t0 = now_ns();
    while (ended < n && now_ns() - t0 < 2000000000ull) {
        int wait = waitlast && now_ns() - t0 > 1000000000ull;
        res = livebft_rx_poll((size_t)r, (uint8_t)wait);
        polls++;
        if (!lean_io_result_is_ok(res)) { errs++; lean_dec(res); usleep(1000); continue; }
        lean_object *a = lean_io_result_get_value(res);
        size_t k = lean_array_size(a);
        for (size_t i = 0; i < k; i++) {
            uint8_t kind = lean_sarray_cptr(lean_array_get_core(a, i))[7];
            if (kind == RX_END) ended++;
            if (kind == RX_DATA) data++;
        }
        if (k || polls < 4)
            printf("poll %d%s: %zu events (data %d, ended %d of %d); to_submit %u nrearm %u "
                   "sq_flags %#x\n", polls, wait ? " (wait)" : "", k, data, ended, n,
                   r->to_submit, r->nrearm, *r->sq_flags);
        lean_dec(res);
        usleep(200);
    }
    printf("%s: %d of %d ended, %d bytes, in %d polls (%d poll errors); sq_flags %#x\n",
           ended == n && data == n ? "ok" : "STALLED", ended, n, data, polls, errs,
           *r->sq_flags);
    return ended != n || data != n;
}
