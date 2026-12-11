LAKE	:= lake
PYTHON	:= python3
ROOT	:= Lib4H ServerH
TICK	:= 60

RUN	:= $(PYTHON) ../framework/tools/lean-run.py --tick $(TICK)
VERIFYTOOL := $(PYTHON) ../framework/tools/lean-verify.py
FMT_FILES := $(shell find Lib4H ServerH -name '*.lean' 2>/dev/null) \
	Lib4H.lean lakefile.lean
FMTFLAGS :=

OUTDIR	:= verify

CACHE_THMS := Framework.VerifyMemo:VerifyMemo.Cache.lookup_sound

TCB_P	:= Lib4H.Top.Proof
TOP_THEOREMS := $(TCB_P):HotStuffTopLevel.hotstuff_topLevel_proof,$(TCB_P):HotStuffTopLevel.hotstuff_payments_proof
LEAF_THEOREMS := Lib4H.RClients.Proof:RClientsRemoveNetwork.proof_from
THEOREMS := $(TOP_THEOREMS),$(LEAF_THEOREMS),$(CACHE_THMS)

TCB_LINKS := Lib4H.HotStuff.HotStuffMain:HotStuffMain.buildStep_eq,ServerH.Hs:ServerH.Hs.check_eq,ServerH.Hs:ServerH.Hs.config_eq
include ../framework/tools/tcb.mk
TCB_BENCH := $(TCB_BENCH_FRAMEWORK),Server.Bench,Server.generatePayment,Server.showBalances,Server.nullApplication,Server.nullReply
TCB_PERIPHERAL := $(TCB_PERIPHERAL_FRAMEWORK),Server.Report,ServerH.Report
TCB_SETUP := $(TCB_SETUP_FRAMEWORK),Server.Flags.ServerConfig,Server.Flags.instHasRuntimeServerConfig,Server.Flags.flagTable,Server.Flags.nsPerMs,Server.Rsm.config,ServerH.Hs.config,ServerH.Main.Choice,ServerH.Main.select,Server.generateBalances
TCB_ROLES := --role setup=$(TCB_SETUP) --role bench=$(TCB_BENCH) --role peripheral=$(TCB_PERIPHERAL)
TCB_RUNS = \
	'hotstuff_topLevel|$(TCB_P):HotStuffTopLevel.hotstuff_topLevel_proof,$(CACHE_THMS)|ServerH.Main:main,Framework.Server.Node:Server.Node.Load.offer|r|$(TCB_LINKS)|$(TCB_CUT_SERVER)|$(TCB_EXCLUDE_APP),$(TCB_EXCLUDE_CONFIG)|' \
	'hotstuff_payments|$(TCB_P):HotStuffTopLevel.hotstuff_payments_proof|Lib4.Pbft3.PaymentsMain:PaymentsMain.makeRecord,Lib4H.HotStuff.HotStuffMain:HotStuffMain.build,Lib4.Pbft3.PaymentsBuild:TopLevel.simplePaymentsProgram|p||$(TCB_CUT)||hotstuff_topLevel'
TCB_NOTE_RSM := the executable code is the server's, with the application \
	(TCB_EXCLUDE_APP) and the protocol's flags (TCB_EXCLUDE_CONFIG) excluded: \
	the theorem is for every application and every configuration its check \
	accepts, which are its parameters, in no cell.
TCB_NOTE_PAYMENTS := the executable code is the Lib4 payments stack's program over \
	HotStuff (what PaymentsMain.makeRecord, HotStuffMain.build and \
	TopLevel.simplePaymentsProgram reach), not the server's: the server's payments \
	mode does not run this program.
TCB_CUT	:= RSMMain.Priv,RSMImplementation.Private,RSMMain.build,RSMMain.makeRecord,RSMMain.checkParameters,RSMMain.Node,PaymentsMain.makeRecord,PaymentsMain.checkParameters,PaymentsMain.build,PaymentsMain.Node,PaymentsAPI.executor,PaymentLatchImplementation.Node,ProgramBuilder.build,ProgramBuilder.Runnable.build,HotStuffMain.build,HotStuffMain.Node
TCB_CUT_SERVER := VerifyMemo.Cache.lookup,$(TCB_CUT)
TCB_EXCLUDE_CONFIG := Server.Flags.privFlags,Server.Flags.defaultPriv
TCB_EXCLUDE_APP := Server.Apps,Server.Rsm.toApp,Server.Rsm.makeUpdate,Server.Rsm.makeCodec,Server.Bench.payWorkload,Server.Bench.nullWorkload,Server.Bench.kvWorkload,ServerH.Main.maxbal
TCB_LEAN_OPTIONS := autoImplicit=false,relaxedAutoImplicit=false,linter.unusedVariables.funArgs=false
TCBDIR	:= tcb

SERVER	:= .lake/build/bin/hsserver
KEYGEN	:= ../framework/.lake/build/bin/keygen

NODES	:= 4
NSAMPLES := 10
PORT	:= 19200
LEANPAYPORT := $(PORT)
LEANKVPORT  := $(shell expr $(PORT) + 100)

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
CLIENTS := 0

define bench
	@echo
	@echo "== $(1): $(NODES) nodes on the loopback interface, $(NSAMPLES) operations each,"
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
			--outdir $(TESTDIR)/$(1) $(5) \
			> $(TESTDIR)/$(1)/node$$i.out \
			2> $(TESTDIR)/$(1)/node$$i.err & \
		pids="$$pids $$!"; \
	done; \
	for p in $$pids; do wait $$p || rc=1; done; \
	echo "         done in $$(( $$(date +%s) - start ))s"; \
	exit $$rc
endef

.DEFAULT_GOAL := verify
.PHONY: all setup verify verify-scan server keygen wirecheck test tcb fmt clean

all: verify wirecheck test

setup:
	./setup.sh

verify-scan:
	@mkdir -p $(OUTDIR)
	@$(VERIFYTOOL) --outdir $(OUTDIR) $(addprefix --root ,$(ROOT)) --scan-only

verify:
	@mkdir -p $(OUTDIR)
	@$(RUN) --label verify -- \
		$(VERIFYTOOL) --outdir $(OUTDIR) $(addprefix --root ,$(ROOT)) \
			--theorems $(THEOREMS)

server:
	$(LAKE) build hsserver
	@echo "built $(SERVER)"

keygen:
	$(MAKE) -C ../framework keygen

wirecheck:
	$(LAKE) build hswirecheck
	.lake/build/bin/hswirecheck

test: server keygen
	@rm -rf $(TESTDIR)
	@mkdir -p $(TESTDIR)
	$(call bench,lean-pay,$(SERVER),$(LEANPAYPORT),$(PAY_SECONDS),--pay --clients $(CLIENTS))
	$(call bench,lean-kv,$(SERVER),$(LEANKVPORT),$(KV_SECONDS),--clients $(CLIENTS))
	@{ \
		echo "hotstuff local benchmark: $(NODES) nodes ($(CLIENTS) of them clients) on the loopback interface,"; \
		echo "$(NSAMPLES) operations a node, capacity $(CAPACITY), allotment $(ALLOTMENT),"; \
		echo "client retry $(CDURATION)ms, request timer $(VDURATION)ms"; \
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

tcb:
	$(LAKE) build Lib4H ServerH hsserver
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
		elif [ "$$star" = r ]; then \
			set -- --exec-note "$(TCB_NOTE_RSM)"; else set --; fi; \
		if [ -n "$$links" ]; then set -- "$$@" --link "$$links"; fi; \
		if [ -n "$$excl" ]; then set -- "$$@" --exclude "$$excl"; fi; \
		if [ -z "$$star" ] || [ "$$star" = r ]; then set -- "$$@" \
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

fmt:
	$(PYTHON) ../framework/tools/lean-fmt.py $(FMTFLAGS) $(FMT_FILES)

clean:
	@rm -rf $(OUTDIR) $(TESTDIR) bench $(TCBDIR)
