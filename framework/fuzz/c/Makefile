ifndef LEAN
LEAN    := $(shell lean --print-prefix)
endif
ifeq ($(origin CC),default)
CC      := $(if $(shell command -v clang),clang,gcc)
endif
IS_CLANG := $(shell $(CC) --version 2>/dev/null | grep -c clang)
SAN     := -fsanitize=address,undefined -fno-sanitize-recover=undefined
COVFLAG := $(if $(filter-out 0,$(IS_CLANG)),-fsanitize=fuzzer-no-link,)
CFLAGS  := -g -O1 -fno-omit-frame-pointer -Wall -Wextra -Wno-unused-parameter \
           -Wno-unused-function -Wno-attributes -I$(LEAN)/include $(SAN)
ifeq ($(IS_CLANG),0)
RTDIR   := $(abspath bin/rt)
CFLAGS  += -Wl,-rpath,$(RTDIR)
endif
LEANLIBS := -L$(LEAN)/lib/lean -Wl,--start-group -lInit -lleanrt -Wl,--end-group \
            $(LEAN)/lib/libc++.a $(LEAN)/lib/libc++abi.a $(LEAN)/lib/libuv.a \
            $(LEAN)/lib/libgmp.a -lpthread -ldl -lm

FUZZ_TIME ?= 900
JOBS      ?= 4
FUZZFLAGS := -timeout=10 -rss_limit_mb=4096 -max_total_time=$(FUZZ_TIME) \
             -jobs=$(JOBS) -workers=$(JOBS) -print_final_stats=1
NAMES  := rx send tx
BIN    := bin
RINGSRC := ../../ffi/lbsig.c ../../ffi/lbsig_lean.c ../../ffi/crypto.c
RINGDEP := fuzz_ring.c common.h ../../ffi/poolring.c $(RINGSRC) ../../ffi/lbsig.h
RINGINC := -I../../ffi -I../../ffi/donna
RINGENV := ASAN_OPTIONS=fast_unwind_on_malloc=0:malloc_context_size=64 \
           LSAN_OPTIONS=suppressions=$(abspath lsan-ring.supp)

.PHONY: build replay clean
ifeq ($(IS_CLANG),0)
build: $(foreach n,$(NAMES) ring,$(BIN)/replay_$(n))
else
build: $(foreach n,$(NAMES) ring,$(BIN)/fuzz_$(n) $(BIN)/replay_$(n))
endif

$(BIN)/fuzz_ring: $(RINGDEP) | $(BIN)
	$(CC) $(CFLAGS) $(RINGINC) -fsanitize=fuzzer fuzz_ring.c $(RINGSRC) -o $@ $(LEANLIBS) -lcrypto

$(BIN)/replay_ring: $(RINGDEP) | $(BIN)
	$(CC) $(CFLAGS) $(RINGINC) $(COVFLAG) -DREPLAY_MAIN fuzz_ring.c $(RINGSRC) -o $@ $(LEANLIBS) -lcrypto

$(BIN)/tsan_ring: $(RINGDEP) | $(BIN)
	$(CC) $(subst $(SAN),-fsanitize=thread,$(CFLAGS)) $(RINGINC) -DREPLAY_MAIN fuzz_ring.c $(RINGSRC) -o $@ $(LEANLIBS) -lcrypto

$(BIN)/fuzz_%: fuzz_%.c common.h ../../ffi/net.c | $(BIN)
	$(CC) $(CFLAGS) -fsanitize=fuzzer $< -o $@ $(LEANLIBS)

$(BIN)/replay_%: fuzz_%.c common.h ../../ffi/net.c | $(BIN)
	$(CC) $(CFLAGS) $(COVFLAG) -DREPLAY_MAIN $< -o $@ $(LEANLIBS)

$(BIN):
	mkdir -p $@ corpus/rx corpus/send corpus/tx corpus/ring artifacts
ifeq ($(IS_CLANG),0)
	mkdir -p $(RTDIR)
	for l in asan ubsan tsan; do \
	  f=$$(realpath $$($(CC) -print-file-name=lib$$l.so)) && \
	  so=$$(objdump -p $$f | awk '/SONAME/ {print $$2}') && \
	  ln -sf $$f $(RTDIR)/$$so; done
endif

run-ring: $(BIN)/fuzz_ring
	mkdir -p corpus/ring artifacts/ring
	cd artifacts/ring && $(RINGENV) ../../$(BIN)/fuzz_ring $(FUZZFLAGS) \
	    -artifact_prefix=./ ../../corpus/ring ../../seeds/ring

RING_CONFIGS := RINGFUZZ_GRACE_US=20 \
                RINGFUZZ_GRACE_US=200000 \
                RINGFUZZ_GRACE_US=0,RINGFUZZ_THREADS=1,RINGFUZZ_INGRESS=0 \
                RINGFUZZ_SPIN_US=200,RINGFUZZ_SPINNERS=1,RINGFUZZ_THREADS=4
RING_START ?= 1
.PHONY: stress-ring tsan-ring replay-ring
stress-ring: $(BIN)/replay_ring
	for c in $(RING_CONFIGS); do echo "== $$c"; \
	  env $$(echo $$c | tr , ' ') $(RINGENV) $(BIN)/replay_ring -seeds 100000000 \
	    -len 2000 -start $(RING_START) -time $(FUZZ_TIME) || exit 1; done
tsan-ring: $(BIN)/tsan_ring
	for c in $(RING_CONFIGS); do echo "== $$c"; \
	  env $$(echo $$c | tr , ' ') TSAN_OPTIONS="halt_on_error=1 suppressions=$(abspath tsan-ring.supp)" \
	    $(BIN)/tsan_ring -seeds 100000000 -len 2000 -start $(RING_START) \
	    -time $(FUZZ_TIME) || exit 1; done

$(BIN)/crypto_diff: crypto_diff.c ../../ffi/crypto.c | $(BIN)
	$(CC) $(CFLAGS) crypto_diff.c ../../ffi/crypto.c -o $@ $(LEANLIBS) -lcrypto
.PHONY: crypto-diff
crypto-diff: $(BIN)/crypto_diff
	python3 crypto_diff.py --time $(FUZZ_TIME) --bin $(BIN)/crypto_diff

replay-ring: $(BIN)/replay_ring
	for c in $(RING_CONFIGS); do echo "== $$c"; \
	  env $$(echo $$c | tr , ' ') $(RINGENV) sh -c '\
	    ls corpus/ring/* seeds/ring/* repro/ring-* 2>/dev/null | xargs -r -n 200 $(BIN)/replay_ring >/dev/null && \
	    $(BIN)/replay_ring -seeds 100 -len 1200' || exit 1; done

run-%: $(BIN)/fuzz_%
	mkdir -p corpus/$* artifacts/$*
	cd artifacts/$* && ../../$(BIN)/fuzz_$* $(FUZZFLAGS) -artifact_prefix=./ \
	    ../../corpus/$* ../../seeds/$*

replay: build
	for n in $(NAMES); do \
	  ls corpus/$$n/* seeds/$$n/* repro/$$n-* 2>/dev/null | xargs -r -n 200 $(BIN)/replay_$$n >/dev/null || exit 1; \
	  $(BIN)/replay_$$n -seeds 300 -len 600 || exit 1; done
	$(MAKE) --no-print-directory replay-ring

clean:
	rm -rf $(BIN)

REPROS := $(patsubst repro/%.c,$(BIN)/repro_%,$(wildcard repro/*.c))
.PHONY: repro
repro: $(REPROS)
	for p in $(REPROS); do echo "== $$p"; $$p; done; true
$(BIN)/repro_%: repro/%.c common.h ../../ffi/net.c | $(BIN)
	$(CC) $(CFLAGS) $< -o $@ $(LEANLIBS)

.PHONY: cov
cov: $(BIN)/cov_rx $(BIN)/cov_send
	for n in $(NAMES); do \
	  rm -f $(BIN)/$$n.profraw; \
	  ls corpus/$$n/* seeds/$$n/* repro/$$n-* 2>/dev/null | \
	    LLVM_PROFILE_FILE=$(BIN)/$$n-%p.profraw xargs -r -n 100 $(BIN)/cov_$$n >/dev/null; \
	  llvm-profdata merge -o $(BIN)/$$n.profdata $(BIN)/$$n-*.profraw && rm -f $(BIN)/$$n-*.profraw; \
	  llvm-cov report $(BIN)/cov_$$n -instr-profile=$(BIN)/$$n.profdata ../../ffi/net.c; \
	done
$(BIN)/cov_%: fuzz_%.c common.h ../../ffi/net.c | $(BIN)
	$(CC) -g -O0 -I$(LEAN)/include -fprofile-instr-generate -fcoverage-mapping -DREPLAY_MAIN $< -o $@ $(LEANLIBS)
