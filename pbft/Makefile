LAKE	:= lake
PYTHON	:= python3
PLOTPYTHON := $(firstword $(wildcard $(abspath ..)/.venv/bin/python) $(PYTHON))
ROOT	:= Lib4 Server
CORES	:= $(shell nproc 2>/dev/null || echo 4)
TICK	:= 60

RUN	:= $(PYTHON) ../framework/tools/lean-run.py --tick $(TICK)
VERIFYTOOL := $(PYTHON) ../framework/tools/lean-verify.py
FMT_FILES := $(shell find Lib4 Server tools -name '*.lean') Lib4.lean \
	lakefile.lean
FMTFLAGS :=

OUTDIR	:= verify

CACHE_THMS := Framework.VerifyMemo:VerifyMemo.Cache.lookup_sound

SERVER_THMS := Server.Proof:Server.kv_topLevel_proof,Server.Proof:Server.payments_topLevel_proof

TOP_THEOREMS := Lib4.Top.Proof:rsm_topLevel_proof,$(SERVER_THMS),Lib4.Top.Proof:rsm_payments_proof,Lib4.Top.Proof:simplePayments_topLevel_proof,Lib4.Top.Proof:topLevel_proof,Lib4.Top.Proof:broadcast_topLevel_proof,$(CACHE_THMS)
THEOREMS := $(TOP_THEOREMS)

TCB_P	:= Lib4.Top.Proof
TCB_LINKS := Server.Rsm:Server.Rsm.check_eq,Server.Rsm:Server.Rsm.config_eq
include ../framework/tools/tcb.mk
TCB_BENCH := $(TCB_BENCH_FRAMEWORK),Server.PayNode.Test,Server.Bench,Server.generatePayment,Server.showBalances,Server.nullApplication,Server.nullReply
TCB_PERIPHERAL := $(TCB_PERIPHERAL_FRAMEWORK),Server.Report,Server.PayNode.showParams
TCB_SETUP := $(TCB_SETUP_FRAMEWORK),Server.Flags.ServerConfig,Server.Flags.instHasRuntimeServerConfig,Server.Flags.flagTable,Server.Flags.nsPerMs,Server.Rsm.config,Server.Main.Choice,Server.Main.select,Server.generateBalances,Server.PayNode.initial,Server.PayNode.balances,Server.PayNode.config
TCB_ROLES := --role setup=$(TCB_SETUP) --role bench=$(TCB_BENCH) --role peripheral=$(TCB_PERIPHERAL)
TCB_RUNS = \
	'rsm_topLevel|$(SERVER_THMS),$(CACHE_THMS)|Server.Main:main||$(TCB_LINKS)|$(TCB_CUT_SERVER)|$(TCB_EXCLUDE_CONFIG)' \
	'rsm_interface|$(TCB_P):rsm_topLevel_proof,$(CACHE_THMS)|Server.Main:main,Framework.Server.Node:Server.Node.Load.offer|r|$(TCB_LINKS)|$(TCB_CUT_RSM)|$(TCB_EXCLUDE_APP),$(TCB_EXCLUDE_CONFIG)' \
	'rsm_payments|$(TCB_P):rsm_payments_proof|Lib4.Pbft3.PaymentsMain:PaymentsMain.makeRecord,Lib4.Pbft3.RSMBuild:RSMMain.build,Lib4.Pbft3.PaymentsBuild:TopLevel.simplePaymentsProgram|p||$(TCB_CUT)||rsm_interface' \
	'simple_payments|$(TCB_P):simplePayments_topLevel_proof|Server.PayNode:main|s||$(TCB_CUT)|$(TCB_EXCLUDE_PAY)|rsm_interface' \
	'topLevel|$(TCB_P):topLevel_proof|Lib4.Pbft3.OptionalBroadcastMain:OptionalBroadcastMain.build,Lib4.Pbft3.OptionalBroadcastMain:OptionalBroadcastMain.makeRecord|*||$(TCB_CUT)' \
	'broadcast_topLevel|$(TCB_P):broadcast_topLevel_proof|Lib4.Pbft3.BroadcastMain:BroadcastMain.build,Lib4.Pbft3.BroadcastMain:BroadcastMain.makeRecord|*||$(TCB_CUT)'
TCB_NOTE := the executable code is the Lib4/Pbft3 program's (what its build and \
	makeRecord reach), not the server's: the server code is not currently \
	integrated with this theorem.
TCB_NOTE_RSM := the executable code is the server's, with the application \
	(TCB_EXCLUDE_APP) and the protocol's flags (TCB_EXCLUDE_CONFIG) excluded: \
	the theorem is for every application and every configuration its check \
	accepts, which are its parameters, in no cell.
TCB_NOTE_PAYMENTS := the executable code is the Lib4 payments stack's program (what \
	PaymentsMain.makeRecord, RSMMain.build and TopLevel.simplePaymentsProgram reach), not \
	the server's: the server's payments mode does not run this program.
TCB_NOTE_SIMPLE := the executable code is the simple payments' driver's \
	(Server/PayNode.lean, which runs PaymentsMain.build on the framework's \
	runner), with its codecs (TCB_EXCLUDE_PAY) excluded: the theorem is for \
	every invertible codec, which is its parameter, in no cell.
TCB_CODECS := Server.encodeTransaction,Server.decodeTransaction,Server.encodeBalances,Server.decodeBalances,Server.encodeReceipt,Server.decodeReceipt,Server.encodeKVOp,Server.decodeKVOp,Server.encodeKVStore,Server.decodeKVStore,Server.encodeKVResult,Server.decodeKVResult
TCB_CUT	:= RSMMain.Priv,OptionalBroadcastMain.checkParameters,BroadcastMain.checkParameters,OptionalBroadcastMain.Priv,BroadcastMain.Priv,RSMImplementation.Private,OptionalBroadcastImplementation.Private,BroadcastImplementation.Private,RSMMain.build,RSMMain.makeRecord,RSMMain.checkParameters,RSMMain.Node,PaymentsMain.makeRecord,PaymentsMain.checkParameters,PaymentsMain.build,PaymentsMain.Node,PaymentsAPI.executor,PaymentLatchImplementation.Node,OptionalBroadcastMain.build,OptionalBroadcastMain.makeRecord,OptionalBroadcastMain.Node,BroadcastMain.build,BroadcastMain.makeRecord,BroadcastMain.Node,ProgramBuilder.build,ProgramBuilder.Runnable.build
TCB_CUT_SERVER := $(TCB_CODECS),VerifyMemo.Cache.lookup,$(TCB_CUT)
TCB_CUT_RSM := VerifyMemo.Cache.lookup,$(TCB_CUT)
TCB_EXCLUDE_CONFIG := Server.Flags.privFlags,Server.Flags.defaultPriv
TCB_EXCLUDE_PAY := Server.PayCodec
TCB_EXCLUDE_APP := Server.Apps,Server.Rsm.toApp,Server.Rsm.makeUpdate,Server.Rsm.makeCodec,Server.Bench.payWorkload,Server.Bench.nullWorkload,Server.Bench.kvWorkload,Server.Main.maxbal
TCBDIR	:= tcb
PANIC_THEOREMS := $(TOP_THEOREMS)
PANIC_EXEC := Server.Main:main,Lib4.Pbft3.RSMBuild:RSMMain.build,Lib4.Pbft3.PaymentsMain:PaymentsMain.makeRecord,Lib4.Pbft3.PaymentsBuild:TopLevel.simplePaymentsProgram,Lib4.Pbft3.PaymentsBuild:PaymentsMain.build,Lib4.Pbft3.OptionalBroadcastMain:OptionalBroadcastMain.build,Lib4.Pbft3.OptionalBroadcastMain:OptionalBroadcastMain.makeRecord,Lib4.Pbft3.BroadcastMain:BroadcastMain.build,Lib4.Pbft3.BroadcastMain:BroadcastMain.makeRecord
TCB_LEAN_OPTIONS := autoImplicit=false,relaxedAutoImplicit=false,linter.unusedVariables.funArgs=false

SERVER	:= .lake/build/bin/server
KEYGEN	:= ../framework/.lake/build/bin/keygen

NODES	:= 4
CLIENTS := 0
NSAMPLES := 10
PORT	:= 19000
LEANPAYPORT := $(PORT)
LEANKVPORT  := $(shell expr $(PORT) + 100)
PAYNODEPORT := $(shell expr $(PORT) + 200)

CDURATION := 1000
VDURATION := 100000
ALLOTMENT := 16
CAPACITY := $(shell expr 2 \* $(ALLOTMENT) \* $(NODES))
PERIOD := 8
WINDOW := 24

PAY_SECONDS := 30
KV_SECONDS := 20
GRACE	:= 60

TESTDIR	:= test

LB_NODES := 4 7 10
LB_LOADS := 2 4 8 16
LB_IMPLS := lean
LB_WORKLOADS := kv pay

LB_MODES := serial parallel
LB_POOL := $(CORES)

LB_RATE :=

LB_KV_SECONDS := 20
LB_KV_PER := 0.2
LB_PAY_SECONDS := 12
LB_PAY_PER := 0.8

LB_SETS := short long
LB_LONG_NODES := 4 10
LB_LONG_IMPLS := $(LB_IMPLS)
LB_LONG_WORKLOADS := $(LB_WORKLOADS)
LB_LONG_MODES := $(LB_MODES)
LB_LONG_REPEATS := 1
LB_LONG_SECONDS := 25
LB_LONG_WINDOW := 50
LB_LONG_KV_FRAC := 0.5
LB_LONG_RATE := 200
LB_PERIOD_PER_NODE := 32
LB_WINDOW_PER_NODE := 64
LB_PERIOD := 0
LB_WINDOW := 0

LB_MAX_RSS_MB := 8192

LB_PROFILE :=
LB_PROFILE_NODES := 0 1
LB_PROFILE_FREQ := 499

LB_FLAGS :=

BENCHDIR := bench/results
LOCALDIR := $(BENCHDIR)/local
LBTOOL	:= $(PYTHON) tools/localbench.py
PROFTOOL := $(PYTHON) ../framework/tools/leanprof.py

include bench/remote.mk

define bench
	@echo
	@echo "== $(1): $(NODES) nodes ($(CLIENTS) of them clients) on the loopback interface,"
	@echo "         $(NSAMPLES) operations each,"
	@echo "         ports $(3)..$$(( $(3) + $(NODES) - 1 )), about $(4)s"
	@mkdir -p $(TESTDIR)/$(1)
	@$(KEYGEN) --num $(NODES) --outdir $(TESTDIR)/$(1)/keys
	@start=$$(date +%s); pids=""; rc=0; \
	for i in $$(seq 0 $$(( $(NODES) - 1 ))); do \
		timeout $$(( $(4) + $(GRACE) )) ./$(2) \
			--num $(NODES) --port $(3) --id $$i \
			--key $(TESTDIR)/$(1)/keys/node$$i.key \
			--pubkeys $(TESTDIR)/$(1)/keys/pub.json \
			--nsamples $(NSAMPLES) --timeout $(4) \
			--cduration $(CDURATION) --vduration0 $(VDURATION) \
			--capacity $(CAPACITY) --allotment $(ALLOTMENT) \
			--period $(PERIOD) --window $(WINDOW) \
			--clients $(CLIENTS) \
			--outdir $(TESTDIR)/$(1) $(5) \
			> $(TESTDIR)/$(1)/node$$i.out \
			2> $(TESTDIR)/$(1)/node$$i.err & \
		pids="$$pids $$!"; \
	done; \
	for p in $$pids; do wait $$p || rc=1; done; \
	echo "         done in $$(( $$(date +%s) - start ))s"; \
	exit $$rc
endef

setup:
	$(LAKE) exe cache get

.DEFAULT_GOAL := verify
.PHONY: setup all verify verify-scan server keygen wirecheck test paynode-test localbench profile netbench \
	netbench-nodes netbench-compare netbench-compare-calibrate netbench-calibrate netbench-profile netbench-capacity \
	netbench-data netbench-report netplot \
	netbench-shutdown tcb fuzz fmt clean

all: verify wirecheck test

verify-scan:
	@mkdir -p $(OUTDIR)
	@$(VERIFYTOOL) --outdir $(OUTDIR) $(addprefix --root ,$(ROOT)) --scan-only

verify:
	@mkdir -p $(OUTDIR)
	@$(RUN) --label verify -- \
		$(VERIFYTOOL) --outdir $(OUTDIR) $(addprefix --root ,$(ROOT)) \
			--theorems $(THEOREMS)
	@$(PYTHON) ../framework/tools/panic-gate.py --name pbft \
		--theorems $(PANIC_THEOREMS) --exec $(PANIC_EXEC) \
		--cut $(TCB_CUT_SERVER) --exe server --outdir $(OUTDIR) \
		$(if $(filter 1,$(KEEP_GOING)),--keep-going,)

LINK_ORDER ?= $(LIVEBFT_LINK_ORDER)
LINK_ORDER_STATE := .lake/link-order.state

server:
	@set -e; o=; if [ -n "$(strip $(LINK_ORDER))" ]; then \
	  mkdir -p .lake/link-order; \
	  o=$$(pwd)/.lake/link-order/$$(sha256sum < '$(strip $(LINK_ORDER))' | cut -c1-16).txt; \
	  cp '$(strip $(LINK_ORDER))' $$o; fi; \
	r=; [ "$$o" = "$$(cat $(LINK_ORDER_STATE) 2>/dev/null)" ] || r=-R; \
	echo "$(LAKE) $$r $${o:+-K linkOrder=$$o} build server"; \
	$(LAKE) $$r $${o:+-K linkOrder=$$o} build server; \
	mkdir -p .lake; echo "$$o" > $(LINK_ORDER_STATE)
	@echo "built $(SERVER)"

keygen:
	$(MAKE) -C ../framework keygen

wirecheck:
	$(LAKE) build wirecheck
	.lake/build/bin/wirecheck

test: server keygen
	@rm -rf $(TESTDIR)
	@mkdir -p $(TESTDIR)
	$(call bench,lean-pay,$(SERVER),$(LEANPAYPORT),$(PAY_SECONDS),--pay)
	$(call bench,lean-kv,$(SERVER),$(LEANKVPORT),$(KV_SECONDS),)
	@{ \
		echo "pbft3 local benchmark: $(NODES) nodes ($(CLIENTS) of them clients) on the loopback interface,"; \
		echo "$(NSAMPLES) operations a node, capacity $(CAPACITY), allotment $(ALLOTMENT),"; \
		echo "client retry $(CDURATION)ms, request timer $(VDURATION)ms,"; \
		echo "checkpoint every $(PERIOD) slots, window $(WINDOW)"; \
		for run in lean-pay lean-kv; do \
			echo; \
			case $$run in \
			*-pay) echo "$$run -- closed loop, the payments application:" ;; \
			*-kv) echo "$$run -- open loop, key-value writes:" ;; \
			esac; \
			sed -n 's/^node-/  committed node-/p' $(TESTDIR)/$$run/node*.out; \
			for dat in $(TESTDIR)/$$run/node*.dat; do \
				awk -F, '{ d = ($$2 - $$1) / 1000; n += 1; s += d; \
					   if (d > hi) hi = d } \
					 END { if (n) \
						 printf "  %s: %d samples, mean %.0f ms, max %.0f ms\n", \
							FILENAME, n, s / n, hi; \
					       else \
						 printf "  %s: no samples\n", FILENAME }' $$dat; \
			done; \
		done; \
	} | tee $(TESTDIR)/summary.txt

PAYNODEDIR := $(TESTDIR)/paynode
paynode-test: keygen
	$(LAKE) build paynode
	@rm -rf $(PAYNODEDIR); mkdir -p $(PAYNODEDIR)
	@$(KEYGEN) --num $(NODES) --outdir $(PAYNODEDIR)/keys > /dev/null
	@pids=""; for i in $$(seq 0 $$(( $(NODES) - 1 ))); do \
		timeout 60 .lake/build/bin/paynode --num $(NODES) \
			--port $(PAYNODEPORT) --id $$i --timeout 8 --outdir $(PAYNODEDIR) \
			--key $(PAYNODEDIR)/keys/node$$i.key \
			--pubkeys $(PAYNODEDIR)/keys/pub.json \
			> $(PAYNODEDIR)/node$$i.out 2> $(PAYNODEDIR)/node$$i.err & \
		pids="$$pids $$!"; \
	done; rc=0; for p in $$pids; do wait $$p || rc=1; done; \
	ok=$$(grep -l "pay ok" $(PAYNODEDIR)/node*.out | wc -l); \
	echo "paynode-test: $$ok/$(NODES) nodes pay ok"; \
	[ $$rc = 0 ] && [ $$ok = $(NODES) ]

localbench: server keygen
	@rm -rf $(LOCALDIR)
	@mkdir -p $(LOCALDIR)
	@$(LBTOOL) --outdir $(LOCALDIR) \
		--lean $(SERVER) --keygen $(KEYGEN) \
		--impls $(LB_IMPLS) --workloads $(LB_WORKLOADS) \
		--nodes $(LB_NODES) --loads $(LB_LOADS) \
		--modes $(LB_MODES) --pool $(LB_POOL) \
		$(if $(LB_RATE),--rate $(LB_RATE),) \
		--port $(PORT) \
		--cduration $(CDURATION) --vduration0 $(VDURATION) \
		--kv-seconds $(LB_KV_SECONDS) --kv-per $(LB_KV_PER) \
		--pay-seconds $(LB_PAY_SECONDS) --pay-per $(LB_PAY_PER) \
		--sets $(LB_SETS) \
		--long-nodes $(LB_LONG_NODES) --long-impls $(LB_LONG_IMPLS) \
		--long-workloads $(LB_LONG_WORKLOADS) --long-modes $(LB_LONG_MODES) \
		--long-repeats $(LB_LONG_REPEATS) \
		--long-seconds $(LB_LONG_SECONDS) --long-window $(LB_LONG_WINDOW) \
		--long-kv-frac $(LB_LONG_KV_FRAC) --long-rate $(LB_LONG_RATE) \
		--period-per-node $(LB_PERIOD_PER_NODE) --window-per-node $(LB_WINDOW_PER_NODE) \
		--period $(LB_PERIOD) --window $(LB_WINDOW) \
		--max-rss-mb $(LB_MAX_RSS_MB) \
		$(if $(LB_PROFILE),--profile --profile-freq $(LB_PROFILE_FREQ) \
			$(if $(strip $(LB_PROFILE_NODES)),--profile-nodes $(LB_PROFILE_NODES),--profile-nodes),) \
		--grace $(GRACE) --note 'Lib4 RSMMain, $(shell cat lean-toolchain)' $(LB_FLAGS)

profile:
	@$(PROFTOOL) sweep $(LOCALDIR)

tcb:
	$(LAKE) build Lib4 Server server paynode
	@rm -rf $(TCBDIR)
	@mkdir -p $(TCBDIR)
	@$(TCB_VENDORED) Framework > $(TCBDIR)/vendored.txt
	@for run in $(TCB_RUNS); do \
		name=$$(echo "$$run" | cut -d'|' -f1); \
		thms=$$(echo "$$run" | cut -d'|' -f2); \
		exec=$$(echo "$$run" | cut -d'|' -f3); \
		star=$$(echo "$$run" | cut -d'|' -f4); \
		links=$$(echo "$$run" | cut -d'|' -f5); \
		cuts=$$(echo "$$run" | cut -d'|' -f6); \
		excl=$$(echo "$$run" | cut -d'|' -f7); \
		cmp=$$(echo "$$run" | cut -d'|' -f8); \
		dir=$(TCBDIR)/$$name; \
		if [ "$$star" = p ]; then \
			set -- --exec-note "$(TCB_NOTE_PAYMENTS)"; \
		elif [ "$$star" = s ]; then \
			set -- --exec-note "$(TCB_NOTE_SIMPLE)"; \
		elif [ "$$star" = r ]; then \
			set -- --exec-note "$(TCB_NOTE_RSM)"; \
		elif [ -n "$$star" ]; then \
			set -- --exec-note "$(TCB_NOTE)"; else set --; fi; \
		if [ -n "$$links" ]; then set -- "$$@" --link "$$links"; fi; \
		if [ -n "$$excl" ]; then set -- "$$@" --exclude "$$excl"; fi; \
		if [ -z "$$star" ] || [ "$$star" = r ] || [ "$$star" = s ]; then set -- "$$@" \
			$(TCB_C_FRAMEWORK) --vendored-file $(TCBDIR)/vendored.txt; fi; \
		if [ -n "$$cmp" ]; then \
			set -- "$$@" --compare "$$cmp=$(TCBDIR)/$$cmp"; fi; \
		$(LAKE) env lean --run ../framework/tools/LeanTcb.lean \
			--theorems $$thms --exec $$exec --cut $$cuts \
			--outdir $$dir --statement-dir $$dir/statement \
			--lean-options $(TCB_LEAN_OPTIONS) $(TCB_ROLES) "$$@" \
			> /dev/null || exit 1; \
		{ echo "== $$name"; cat $$dir/table.txt; echo; \
		  head -1 $$dir/statement/check.txt; echo; } >> $(TCBDIR)/table.txt; \
	done
	@cat $(TCBDIR)/table.txt

FUZZ_TIME ?= 60
ifndef FUZZ_SEED
FUZZ_SEED := $(shell od -An -N2 -tu2 /dev/urandom | tr -d ' ')
endif
FUZZDIR	:= fuzz/out/make
FUZZPBFT := .lake/build/bin/fuzzpbft

fuzz:
	$(LAKE) build fuzzpbft e2enode
	@$(MAKE) --no-print-directory -C ../framework keygen
	@rm -rf $(FUZZDIR); mkdir -p $(FUZZDIR)
	@echo "fuzz: pbft, FUZZ_TIME=$(FUZZ_TIME) s a fuzzer, FUZZ_SEED=$(FUZZ_SEED)"
	@T=$(FUZZ_TIME); S=$(FUZZ_SEED); F=$(FUZZPBFT); O=$(FUZZDIR)/fuzzpbft; \
	$(PYTHON) ../framework/tools/fuzz-run.py --out $(FUZZDIR) --time $$T \
		$(if $(filter 1,$(KEEP_GOING)),--keep-going,) --info pbft-natprobe \
		"pbft-replica|1|$$F run --seed $$S --rounds 4000 --time $$T --out $$O" \
		"pbft-clients|1|$$F run --seed $$((S + 1)) --clients 2 --rounds 4000 --time $$T --out $$O" \
		"pbft-byz-client|1|$$F run --seed $$((S + 2)) --clients 2 --byz-client --rounds 4000 --time $$T --out $$O" \
		"pbft-ledger|1|$$F ledger --seed $$S --time $$T" \
		"pbft-natprobe|1|$$F natprobe --seed $$S --isolate --maxlog 22 --time $$T --out $$O" \
		"e2e|2|E2E_OUT=$(abspath $(FUZZDIR))/e2e $(PYTHON) fuzz/e2e.py --time $$T --seed $$S --stop-on-fail"

fmt:
	$(PYTHON) ../framework/tools/lean-fmt.py $(FMTFLAGS) $(FMT_FILES)

clean:
	@rm -rf $(OUTDIR) $(TESTDIR) $(TCBDIR) $(FUZZDIR) $(LOCALDIR) $(NETDIR) $(SWEEPDIR) \
		$(BC_DIR) $(NB_MERGED_BOOK)
