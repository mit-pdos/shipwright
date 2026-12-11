LAKE	:= lake
PYTHON	:= python3
TICK	:= 60

RUN	:= $(PYTHON) ../framework/tools/lean-run.py --tick $(TICK)
VERIFYTOOL := $(PYTHON) ../framework/tools/lean-verify.py

OUTDIR	:= verify

THEOREMS := PB.Top.Proof:PBTopLevel.pb_topLevel_proof
THEOREMS := $(THEOREMS),PB.LB.Top.Proof:LBTopLevel.lb_topLevel_proof

FMT_FILES := $(shell find PB PBTest -name '*.lean') PB.lean PBTest.lean \
	lakefile.lean
FMTFLAGS :=

SMOKE	:= .lake/build/bin/pbsmoke
NODEDIR	:= test
NODES	:= 4
NODEPORT := 19700
KEYGEN	:= ../framework/.lake/build/bin/keygen

tcb_cut = $(1).build,$(1).makeParameters,$(1).checkParameters,$(1).Node
TCB_RUNS := \
	'pb_topLevel|PB.Top.Proof:PBTopLevel.pb_topLevel_proof|PBTest.PBNode:main|$(call tcb_cut,PBMain)' \
	'lb_topLevel|PB.LB.Top.Proof:LBTopLevel.lb_topLevel_proof|PBTest.LBNode:main|$(call tcb_cut,LBMain)'
TCB_CUT	:= Async.ProgramBuilder.build
TCB_LINKS := Async.Server.Runner:Async.Server.Runner.paramsOfKey_eq
include ../framework/tools/tcb.mk
TCB_BENCH := $(TCB_BENCH_FRAMEWORK),Async.Server.Runner.OneShot,PBNode.test,LBNode.test
TCB_PERIPHERAL := $(TCB_PERIPHERAL_FRAMEWORK),PBNode.showParams,LBNode.showParams
TCB_SETUP := $(TCB_SETUP_FRAMEWORK),PBNode.deployment,LBNode.deployment
TCB_ROLES = --role setup=$(TCB_SETUP) --role bench=$(TCB_BENCH) --role peripheral=$(TCB_PERIPHERAL) \
	$(TCB_C_FRAMEWORK) $(TCB_C_ASYNC) --vendored-file $(TCBDIR)/vendored.txt
TCB_CUT_TYPES := Async.ProofBuilder.Leaf,Async.ProofBuilder.Edge,Async.ProofBuilder.Tree,Async.ProofBuilderImplementation.TopLevel,Async.ProgramBuilder.Leaf,Async.ProgramBuilder.Edge,Async.ProgramBuilder.Tree1,Async.ProgramBuilderSum2.Tree2
TCB_PACKAGES := --package Framework=Framework,FrameworkTest \
	--package Async=Async,AsyncTest --package PB=PB,PBTest
TCBDIR	:= tcb

.DEFAULT_GOAL := verify
.PHONY: setup verify verify-scan test smoke-test node-test tcb fmt clean

setup:
	./setup.sh

verify-scan:
	@mkdir -p $(OUTDIR)
	@$(VERIFYTOOL) --outdir $(OUTDIR) --root PB --root PBTest --scan-only

verify:
	@mkdir -p $(OUTDIR)
	@$(RUN) --label verify -- \
		$(VERIFYTOOL) --outdir $(OUTDIR) --root PB --root PBTest \
			--theorems $(THEOREMS)

test: smoke-test node-test

smoke-test:
	$(LAKE) build pbsmoke
	$(SMOKE)

node-test:
	$(LAKE) build pbnode lbnode framework/keygen
	@rm -rf $(NODEDIR); mkdir -p $(NODEDIR)
	$(KEYGEN) --num $(NODES) --outdir $(NODEDIR)/keys
	@rc=0; for proto in pb lb; do \
		dir=$(NODEDIR)/$$proto; mkdir -p $$dir; \
		port=$(NODEPORT); [ $$proto = lb ] && port=$$(( $(NODEPORT) + 50 )); \
		pids=""; for i in $$(seq 0 $$(( $(NODES) - 1 ))); do \
			timeout 30 .lake/build/bin/$${proto}node --num $(NODES) \
				--port $$port --id $$i --timeout 3 --outdir $$dir \
				--key $(NODEDIR)/keys/node$$i.key \
				--pubkeys $(NODEDIR)/keys/pub.json \
				> $$dir/node$$i.out 2> $$dir/node$$i.err & \
			pids="$$pids $$!"; \
		done; prc=0; for p in $$pids; do wait $$p || prc=1; done; \
		ok=$$(grep -l "$$proto ok" $$dir/node*.out | wc -l); \
		echo "node-test: $$ok/$(NODES) nodes $$proto ok"; \
		[ $$prc = 0 ] && [ $$ok = $(NODES) ] || rc=1; \
	done; exit $$rc

tcb:
	$(LAKE) build PB PBTest pbnode lbnode
	@rm -rf $(TCBDIR)
	@mkdir -p $(TCBDIR)
	@$(TCB_VENDORED) Framework Async > $(TCBDIR)/vendored.txt
	@for run in $(TCB_RUNS); do \
		name=$$(echo "$$run" | cut -d'|' -f1); \
		thms=$$(echo "$$run" | cut -d'|' -f2); \
		exec=$$(echo "$$run" | cut -d'|' -f3); \
		cuts=$$(echo "$$run" | cut -d'|' -f4); \
		dir=$(TCBDIR)/$$name; \
		$(LAKE) env lean --run ../framework/tools/LeanTcb.lean \
			--theorems $$thms --exec $$exec --cut $$cuts,$(TCB_CUT) \
			--cut-type $(TCB_CUT_TYPES) --link $(TCB_LINKS) $(TCB_PACKAGES) $(TCB_ROLES) \
			--outdir $$dir > /dev/null || exit 1; \
		{ echo "== $$name"; cat $$dir/table.txt; echo; } >> $(TCBDIR)/table.txt; \
	done
	@cat $(TCBDIR)/table.txt

fmt:
	$(PYTHON) ../framework/tools/lean-fmt.py $(FMTFLAGS) $(FMT_FILES)

clean:
	rm -rf $(OUTDIR) $(NODEDIR) $(TCBDIR)
