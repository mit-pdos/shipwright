#define _GNU_SOURCE
#include <lean/lean.h>
#include <pthread.h>
#include <string.h>
#include <time.h>
#include <stdio.h>

lean_obj_res livebft_set_thread_name(b_lean_obj_arg name) {
    char buf[16];
    strncpy(buf, lean_string_cstr(name), sizeof buf - 1);
    buf[sizeof buf - 1] = 0;
    pthread_setname_np(pthread_self(), buf);
    return lean_box(0);
}

uint64_t livebft_thread_cpu_ns(void) {
    struct timespec ts;
    uint64_t ns = 0;
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &ts) == 0)
        ns = (uint64_t)ts.tv_sec * 1000000000u + (uint64_t)ts.tv_nsec;
    return ns;
}

uint64_t livebft_process_cpu_ns(void) {
    struct timespec ts;
    uint64_t ns = 0;
    if (clock_gettime(CLOCK_PROCESS_CPUTIME_ID, &ts) == 0)
        ns = (uint64_t)ts.tv_sec * 1000000000u + (uint64_t)ts.tv_nsec;
    return ns;
}

#include <stdlib.h>

typedef struct {
    lean_object **slots;
    size_t cap, used;
} seen_set;

static size_t ptr_hash(lean_object *o) {
    size_t h = (size_t)o >> 3;
    h ^= h >> 17; h *= 0xed5ad4bbu; h ^= h >> 11;
    return h;
}

static int seen_add(seen_set *s, lean_object *o) {
    if (2 * (s->used + 1) > s->cap) {
        size_t ncap = s->cap ? 2 * s->cap : 1024;
        lean_object **ns = calloc(ncap, sizeof *ns);
        if (!ns) return -1;
        for (size_t i = 0; i < s->cap; i++) {
            lean_object *p = s->slots[i];
            if (!p) continue;
            size_t j = ptr_hash(p) & (ncap - 1);
            while (ns[j]) j = (j + 1) & (ncap - 1);
            ns[j] = p;
        }
        free(s->slots);
        s->slots = ns;
        s->cap = ncap;
    }
    size_t j = ptr_hash(o) & (s->cap - 1);
    while (s->slots[j]) {
        if (s->slots[j] == o) return 0;
        j = (j + 1) & (s->cap - 1);
    }
    s->slots[j] = o;
    s->used++;
    return 1;
}

typedef struct {
    lean_object **items;
    size_t len, cap;
} obj_stack;

static int stack_push(obj_stack *st, lean_object *o) {
    if (o == NULL || lean_is_scalar(o) || lean_is_persistent(o)) return 0;
    if (st->len == st->cap) {
        size_t ncap = st->cap ? 2 * st->cap : 1024;
        lean_object **ni = realloc(st->items, ncap * sizeof *ni);
        if (!ni) return -1;
        st->items = ni;
        st->cap = ncap;
    }
    st->items[st->len++] = o;
    return 0;
}

lean_obj_res livebft_footprint(b_lean_obj_arg x) {
    seen_set seen = {0};
    obj_stack st = {0};
    uint64_t objs = 0, bytes = 0;
    int oom = stack_push(&st, x);
    while (!oom && st.len) {
        lean_object *o = st.items[--st.len];
        if (o->m_rc != 1 && o->m_rc != -1) {
            int fresh = seen_add(&seen, o);
            if (fresh < 0) { oom = 1; break; }
            if (!fresh) continue;
        }
        objs++;
        bytes += lean_object_byte_size(o);
        uint8_t tag = lean_ptr_tag(o);
        if (tag <= LeanMaxCtorTag) {
            unsigned n = lean_ctor_num_objs(o);
            for (unsigned i = 0; i < n && !oom; i++)
                oom = stack_push(&st, lean_ctor_get(o, i));
        } else if (tag == LeanClosure) {
            unsigned n = lean_closure_num_fixed(o);
            for (unsigned i = 0; i < n && !oom; i++)
                oom = stack_push(&st, lean_closure_get(o, i));
        } else if (tag == LeanArray) {
            size_t n = lean_array_size(o);
            for (size_t i = 0; i < n && !oom; i++)
                oom = stack_push(&st, lean_array_get_core(o, i));
        } else if (tag == LeanThunk) {
            oom = stack_push(&st, lean_to_thunk(o)->m_value);
        } else if (tag == LeanRef) {
            oom = stack_push(&st, lean_to_ref(o)->m_value);
        }
    }
    free(seen.slots);
    free(st.items);
    if (oom) objs = bytes = 0;
    lean_object *r = lean_alloc_ctor(0, 0, 16);
    lean_ctor_set_uint64(r, 0, objs);
    lean_ctor_set_uint64(r, 8, bytes);
    return r;
}

lean_obj_res livebft_persist(b_lean_obj_arg x) {
    char buf[512];
    if (lean_is_scalar(x) || lean_is_persistent(x)) {
        snprintf(buf, sizeof buf, "nothing to mark (scalar or already persistent)");
        return lean_mk_string(buf);
    }
    seen_set seen = {0};
    obj_stack st = {0};
    uint64_t n[7] = {0}, objs = 0, bytes = 0, mt = 0, mut = 0, other = 0;
    int oom = stack_push(&st, x);
    while (!oom && st.len) {
        lean_object *o = st.items[--st.len];
        if (o->m_rc != 1) {
            int fresh = seen_add(&seen, o);
            if (fresh < 0) { oom = 1; break; }
            if (!fresh) continue;
        }
        objs++;
        if (o->m_rc < 0) mt++;
        bytes += lean_object_byte_size(o);
        uint8_t tag = lean_ptr_tag(o);
        if (tag <= LeanMaxCtorTag) {
            n[0]++;
            unsigned k = lean_ctor_num_objs(o);
            for (unsigned i = 0; i < k && !oom; i++)
                oom = stack_push(&st, lean_ctor_get(o, i));
        } else if (tag == LeanClosure) {
            n[1]++;
            unsigned k = lean_closure_num_fixed(o);
            for (unsigned i = 0; i < k && !oom; i++)
                oom = stack_push(&st, lean_closure_get(o, i));
        } else if (tag == LeanArray) {
            n[2]++;
            size_t k = lean_array_size(o);
            for (size_t i = 0; i < k && !oom; i++)
                oom = stack_push(&st, lean_array_get_core(o, i));
        } else if (tag == LeanScalarArray) n[3]++;
        else if (tag == LeanString) n[4]++;
        else if (tag == LeanMPZ) n[5]++;
        else if (tag == LeanExternal) n[6]++;
        else if (tag == LeanRef || tag == LeanTask || tag == LeanPromise ||
                 tag == LeanThunk) mut++;
        else other++;
    }
    free(seen.slots);
    free(st.items);
    const char *verdict = oom ? "NOT marked: out of memory while checking"
        : mt ? "NOT marked: multi-threaded objects reachable"
        : mut ? "NOT marked: refs, tasks, promises or thunks reachable"
        : other ? "NOT marked: objects of an unknown kind reachable"
        : "marked";
    snprintf(buf, sizeof buf,
        "%s: %llu objects, %llu bytes (ctor %llu, closure %llu, array %llu, "
        "scalar array %llu, string %llu, bignum %llu, external %llu; "
        "multi-threaded %llu, mutable %llu, unknown %llu)",
        verdict, (unsigned long long)objs, (unsigned long long)bytes,
        (unsigned long long)n[0], (unsigned long long)n[1],
        (unsigned long long)n[2], (unsigned long long)n[3],
        (unsigned long long)n[4], (unsigned long long)n[5],
        (unsigned long long)n[6], (unsigned long long)mt,
        (unsigned long long)mut, (unsigned long long)other);
    if (!oom && !mt && !mut && !other) lean_mark_persistent(x);
    return lean_mk_string(buf);
}

static __thread lean_object **dl_items;
static __thread size_t dl_len, dl_cap;

lean_obj_res livebft_drop_later(lean_obj_arg x, lean_obj_arg y) {
    if (lean_is_scalar(x)) return y;
    if (dl_len == dl_cap) {
        size_t ncap = dl_cap ? 2 * dl_cap : 1024;
        lean_object **ni = realloc(dl_items, ncap * sizeof *ni);
        if (!ni) { lean_dec_ref(x); return y; }
        dl_items = ni;
        dl_cap = ncap;
    }
    dl_items[dl_len++] = x;
    return y;
}

size_t livebft_drain_garbage(size_t budget) {
    size_t n = 0;
    while (n < budget && dl_len) {
        lean_dec_ref(dl_items[--dl_len]);
        n++;
    }
    return n;
}

size_t livebft_pending_garbage(void) { return dl_len; }
