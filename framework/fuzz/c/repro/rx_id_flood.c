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

enum { N = 100000, OPEN = 32, BATCH = 8 };
static struct { uint32_t id; int peer; int ended; } g_open[OPEN];
static int g_nopen;

static void poll_once(rx *r) {
    lean_object *res = livebft_rx_poll((size_t)r, 0);
    if (!lean_io_result_is_ok(res)) { fprintf(stderr, "poll error\n"); exit(2); }
    lean_object *a = lean_io_result_get_value(res);
    for (size_t i = 0; i < lean_array_size(a); i++) {
        const uint8_t *p = lean_sarray_cptr(lean_array_get_core(a, i));
        uint32_t id = (uint32_t)p[0] << 24 | p[1] << 16 | p[2] << 8 | p[3];
        if (p[7] != RX_END) continue;
        for (int j = 0; j < g_nopen; j++) if (g_open[j].id == id) g_open[j].ended = 1;
    }
    lean_dec(res);
}

int main(void) {
    lean_initialize_runtime_module();
    waker *w = (waker *)ok_usize(livebft_waker_new(lean_box(0)));
    rx *r = (rx *)ok_usize(livebft_rx_new((size_t)w));
    int bad = 0;
    for (unsigned i = 0; i < N; i++) {
        int sv[2];
        if (socketpair(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC, 0, sv) < 0) { perror("socketpair"); return 2; }
        fcntl(sv[1], F_SETFL, O_NONBLOCK);
        if (i % 3 == 0) (void)!write(sv[1], "hello", 5);
        lean_object *res = livebft_rx_add((size_t)r, (uint32_t)sv[0]);
        if (!lean_io_result_is_ok(res)) { fprintf(stderr, "rx_add error at %u\n", i); return 2; }
        uint32_t id = lean_unbox_uint32(lean_io_result_get_value(res));
        lean_dec(res);
        for (int j = 0; j < g_nopen; j++)
            if (g_open[j].id == id) {
                if (!bad) fprintf(stderr, "rx_add answered id %u, of a connection still open\n", id);
                bad = 1;
            }
        if (i % 4 == 1) {
            livebft_rx_close((size_t)r, id);
            close(sv[1]);
            continue;
        }
        if (i % 4 == 2) shutdown(sv[1], SHUT_WR);
        g_open[g_nopen].id = id;
        g_open[g_nopen].peer = sv[1];
        g_open[g_nopen].ended = 0;
        g_nopen++;
        if (g_nopen == OPEN || i % BATCH == 0) {
            poll_once(r);
            int k = 0;
            for (int j = 0; j < g_nopen; j++) {
                if (g_open[j].ended || (j & 1) || g_nopen == OPEN) {
                    livebft_rx_close((size_t)r, g_open[j].id);
                    close(g_open[j].peer);
                } else g_open[k++] = g_open[j];
            }
            g_nopen = k;
        }
        if (i % 10000 == 0 && i)
            printf("%6u connections: tables of %u slots (room for %u)\n", i, r->nids, r->cap);
    }
    for (int j = 0; j < g_nopen; j++) { livebft_rx_close((size_t)r, g_open[j].id); close(g_open[j].peer); }
    for (int j = 0; j < 4; j++) poll_once(r);
    size_t bytes = (size_t)r->cap * (sizeof *r->fds + sizeof *r->rearm);
#ifdef RX_SLOT_BITS
    bytes += (size_t)r->cap * sizeof *r->slots;
#endif
    printf("%u connections: tables of %u slots (room for %u, %zu bytes)\n", N, r->nids, r->cap, bytes);
    if (r->nids > 256) { printf("GREW: the tables have a slot for every connection\n"); bad = 1; }
    else if (!bad) printf("bounded\n");
    return bad;
}
