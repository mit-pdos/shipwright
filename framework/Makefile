LAKE	:= lake
PYTHON	:= python3
TICK	:= 60

RUN	:= $(PYTHON) tools/lean-run.py --tick $(TICK)
VERIFYTOOL := $(PYTHON) tools/lean-verify.py

OUTDIR	:= verify

LINK	:= Framework.Link.Implementation
TOP_THEOREMS := FrameworkTest.Top:framework_proof,Framework.VerifyMemo:VerifyMemo.Cache.lookup_sound
THEOREMS := $(TOP_THEOREMS)
PANIC_RUNS := 'node|FrameworkTest.Node:main|' \
	'zeroext|FrameworkTest.ZeroExtensionNode:main|'
PANIC_KEEP = $(if $(filter 1,$(KEEP_GOING)),--keep-going,)
PANIC_DEMO := FrameworkTest.PanicDemo:PanicDemo
PANIC_DEMOS := 'bang|$(PANIC_DEMO).firstOrZero_empty|$(PANIC_DEMO).firstOrZero|panicdemo' \
	'partial|$(PANIC_DEMO).countDown_eq|$(PANIC_DEMO).countDown|' \
	'while|$(PANIC_DEMO).drain_eq|$(PANIC_DEMO).drain|'

FMT_FILES := $(shell find Framework FrameworkTest tools -name '*.lean') \
	Framework.lean FrameworkTest.lean lakefile.lean
FMTFLAGS :=

SMOKE	:= .lake/build/bin/frameworksmoke
NODE	:= .lake/build/bin/frameworknode
ZEROEXT	:= .lake/build/bin/frameworkzeroextension
KEYGEN	:= .lake/build/bin/keygen
NODEDIR	:= test
NODES	:= 3
NODEPORT := 19600
ZEROEXTNODES := 4
ZEROEXTPORT := 19650
ZEROEXTDIR := $(NODEDIR)/zero-extension

FUZZ_TIME ?= 60
ifndef FUZZ_SEED
FUZZ_SEED := $(shell od -An -N2 -tu2 /dev/urandom | tr -d ' ')
endif
FUZZDIR	:= fuzz/out/make
CMAKE	:= env -u MAKEFLAGS -u MFLAGS -u MAKELEVEL make --no-print-directory -C fuzz/c
FUZZRUN	= $(PYTHON) tools/fuzz-run.py --out $(FUZZDIR) --time $(FUZZ_TIME) \
	$(if $(filter 1,$(KEEP_GOING)),--keep-going,)

.DEFAULT_GOAL := verify
.PHONY: setup verify verify-scan test smoke-test node-test zero-extension-test tcb-test keygen fuzz fmt clean

setup:
	./setup.sh

verify-scan:
	@mkdir -p $(OUTDIR)
	@$(VERIFYTOOL) --outdir $(OUTDIR) --root Framework --root FrameworkTest --scan-only

verify:
	@mkdir -p $(OUTDIR)
	@$(RUN) --label verify -- \
		$(VERIFYTOOL) --outdir $(OUTDIR) --root Framework --root FrameworkTest \
			--theorems $(THEOREMS)
	@fail=0; for r in $(PANIC_RUNS); do \
		n=$$(echo $$r | cut -d'|' -f1); e=$$(echo $$r | cut -d'|' -f2); \
		x=$$(echo $$r | cut -d'|' -f3); \
		$(PYTHON) tools/panic-gate.py --name $$n --theorems $(TOP_THEOREMS) \
			--exec $$e $${x:+--exe $$x} --outdir $(OUTDIR) $(PANIC_KEEP) || \
			{ fail=1; [ "$(KEEP_GOING)" = 1 ] || exit 1; }; done; \
	for r in $(PANIC_DEMOS); do \
		n=$$(echo $$r | cut -d'|' -f1); t=$$(echo $$r | cut -d'|' -f2); \
		e=$$(echo $$r | cut -d'|' -f3); x=$$(echo $$r | cut -d'|' -f4); \
		$(PYTHON) tools/panic-gate.py --name $$n --theorems $$t --exec $$e \
			$${x:+--exe $$x} --outdir $(OUTDIR)/panic-demo --expect-fail \
			> $(OUTDIR)/panic-demo-$$n.log 2>&1 && \
			tail -1 $(OUTDIR)/panic-demo-$$n.log || \
			{ cat $(OUTDIR)/panic-demo-$$n.log; fail=1; \
			  [ "$(KEEP_GOING)" = 1 ] || exit 1; }; done; \
	exit $$fail

test: smoke-test node-test zero-extension-test tcb-test

tcb-test:
	$(PYTHON) tools/tcb-lines-test.py

smoke-test:
	$(LAKE) build frameworksmoke
	$(SMOKE)

keygen:
	$(LAKE) build keygen

node-test:
	$(LAKE) build frameworknode keygen
	@rm -rf $(NODEDIR); mkdir -p $(NODEDIR)
	$(KEYGEN) --num $(NODES) --outdir $(NODEDIR)/keys
	@pids=""; for i in $$(seq 0 $$(( $(NODES) - 1 ))); do \
		extra=""; [ $$i = 1 ] && extra="--pool 2"; [ $$i = 2 ] && extra="--profile"; \
		timeout 30 ./$(NODE) --num $(NODES) --port $(NODEPORT) --id $$i --timeout 3 \
			--key $(NODEDIR)/keys/node$$i.key --pubkeys $(NODEDIR)/keys/pub.json \
			--outdir $(NODEDIR) $$extra > $(NODEDIR)/node$$i.out 2> $(NODEDIR)/node$$i.err & \
		pids="$$pids $$!"; \
	done; rc=0; for p in $$pids; do wait $$p || rc=1; done; \
	ok=$$(grep -l 'latch ok' $(NODEDIR)/node*.out | wc -l); \
	echo "node-test: $$ok/$(NODES) nodes latch ok"; \
	[ $$rc = 0 ] && [ $$ok = $(NODES) ]

zero-extension-test:
	$(LAKE) build frameworkzeroextension keygen
	@rm -rf $(ZEROEXTDIR); mkdir -p $(ZEROEXTDIR)
	$(KEYGEN) --num $(ZEROEXTNODES) --outdir $(ZEROEXTDIR)/keys
	@pids=""; for i in $$(seq 0 $$(( $(ZEROEXTNODES) - 1 ))); do \
		timeout 30 ./$(ZEROEXT) --num $(ZEROEXTNODES) --port $(ZEROEXTPORT) \
			--id $$i --timeout 3 --key $(ZEROEXTDIR)/keys/node$$i.key \
			--pubkeys $(ZEROEXTDIR)/keys/pub.json \
			--outdir $(ZEROEXTDIR) > $(ZEROEXTDIR)/node$$i.out 2> $(ZEROEXTDIR)/node$$i.err & \
		pids="$$pids $$!"; \
	done; rc=0; for p in $$pids; do wait $$p || rc=1; done; \
	ok=$$(grep -l -E '(member|zero) ok' $(ZEROEXTDIR)/node*.out | wc -l); \
	members=$$(grep -l 'member ok' $(ZEROEXTDIR)/node*.out | wc -l); \
	echo "zero-extension-test: $$ok/$(ZEROEXTNODES) nodes ok, $$members members"; \
	[ $$rc = 0 ] && [ $$ok = $(ZEROEXTNODES) ] && \
		[ $$members = $$(( ($(ZEROEXTNODES) + 1) / 2 )) ]

fuzz:
	$(LAKE) build fuzzunit fuzznet fuzznode keygen
	@$(CMAKE) build
	@rm -rf $(FUZZDIR); mkdir -p $(FUZZDIR)
	@echo "fuzz: framework, FUZZ_TIME=$(FUZZ_TIME) s a fuzzer, FUZZ_SEED=$(FUZZ_SEED)"
	@T=$(FUZZ_TIME); S=$(FUZZ_SEED); R=$$(( T / 4 > 10 ? T / 4 : 10 )); \
	U=.lake/build/bin/fuzzunit; N=.lake/build/bin/fuzznet; \
	units=$$($$U list 2>&1) && nets=$$($$N list 2>&1) || exit 1; \
	[ -n "$$units" ] && [ -n "$$nets" ] || { echo "fuzz: no targets listed"; exit 1; }; set --; \
	for t in $$(echo "$$units" | cut -d: -f1); do \
		set -- "$$@" "unit-$$t|1|$$U $$t --time $$T --seed $$S"; done; \
	for t in $$(echo "$$nets" | cut -d: -f1); do \
		set -- "$$@" "net-$$t|1|$$N $$t --time $$T --seed $$S"; done; \
	set -- "$$@" "net-reader-pool|1|FUZZNET_POOL=1 $$N reader --time $$T --seed $$S" \
		"cluster|1|CLUSTER_OUT=$(abspath $(FUZZDIR))/cluster $(PYTHON) fuzz/cluster.py --time $$T --seed $$S --stop-on-fail" \
		"c-rx|1|cd fuzz/c && NETFUZZ_FDREUSE=1 bin/replay_rx -seeds 100000000 -len 600 -start $$S -time $$T" \
		"c-send|1|cd fuzz/c && bin/replay_send -seeds 100000000 -len 600 -start $$S -time $$T" \
		"c-tx|1|cd fuzz/c && bin/replay_tx -seeds 100000000 -len 600 -start $$S -time $$T" \
		"c-ring|1|$(CMAKE) stress-ring FUZZ_TIME=$$R RING_START=$$S" \
		"c-ring-tsan|1|$(CMAKE) tsan-ring FUZZ_TIME=$$R RING_START=$$S" \
		"c-crypto-diff|1|$(CMAKE) crypto-diff FUZZ_TIME=$$T" \
		"c-replay|1|$(CMAKE) replay"; \
	$(FUZZRUN) "$$@"

fmt:
	$(PYTHON) tools/lean-fmt.py $(FMTFLAGS) $(FMT_FILES)

clean:
	rm -rf $(OUTDIR) $(NODEDIR) $(FUZZDIR)
