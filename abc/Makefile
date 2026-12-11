LAKE	:= lake
PYTHON	:= python3
TICK	:= 60

RUN	:= $(PYTHON) ../framework/tools/lean-run.py --tick $(TICK)
VERIFYTOOL := $(PYTHON) ../framework/tools/lean-verify.py

OUTDIR	:= verify

ACP	:= ABC.AC.Properties:Async.AbstractAC
BCP	:= ABC.Consensus.Properties:Async.AbstractConsensus
ABCP	:= ABC.ABC.Properties:Async.AbstractABC
THEOREMS := ABC.AC.Top.Proof:ACTopLevel.ac_topLevel_proof
THEOREMS := $(THEOREMS),ABC.ABC.Top.Proof:ABCTopLevel.abc_topLevel_proof
THEOREMS := $(THEOREMS),$(ACP).inv_init,$(ACP).inv_step
THEOREMS := $(THEOREMS),$(ACP).validity,$(ACP).agreement,$(ACP).detection
THEOREMS := $(THEOREMS),$(ACP).detection_checkable
THEOREMS := $(THEOREMS),$(ACP).confirmed_stable,$(ACP).detected_stable
THEOREMS := $(THEOREMS),$(ACP).submitted_of_offer
THEOREMS := $(THEOREMS),$(ACP).terminating_convergence,$(ACP).accountability
THEOREMS := $(THEOREMS),$(ACP).terminating_convergence_temporal
THEOREMS := $(THEOREMS),$(ACP).accountability_temporal
THEOREMS := $(THEOREMS),$(BCP).inv_init,$(BCP).inv_next
THEOREMS := $(THEOREMS),$(BCP).agreement,$(BCP).leader_validity
THEOREMS := $(THEOREMS),$(BCP).weak_validity,$(BCP).termination
THEOREMS := $(THEOREMS),$(BCP).termination_temporal
THEOREMS := $(THEOREMS),$(ABCP).inv_init,$(ABCP).inv_next
THEOREMS := $(THEOREMS),$(ABCP).agreement,$(ABCP).leader_validity
THEOREMS := $(THEOREMS),$(ABCP).weak_validity,$(ABCP).detection
THEOREMS := $(THEOREMS),$(ABCP).detection_checkable,$(ABCP).termination
THEOREMS := $(THEOREMS),$(ABCP).decided_stable,$(ABCP).detected_stable
THEOREMS := $(THEOREMS),$(ABCP).proposal_of_input
THEOREMS := $(THEOREMS),$(ABCP).next_proposal_mono
THEOREMS := $(THEOREMS),$(ABCP).convergence,$(ABCP).accountability
THEOREMS := $(THEOREMS),$(ABCP).termination_temporal
THEOREMS := $(THEOREMS),$(ABCP).accountability_temporal

FMT_FILES := $(shell find ABC ABCTest -name '*.lean') ABC.lean ABCTest.lean \
	lakefile.lean
FMTFLAGS :=

SMOKE	:= .lake/build/bin/abcsmoke
NODEDIR	:= test
NODES	:= 4
NODEPORT := 19800
NODE_PROTOS := ac abc
KEYGEN	:= ../framework/.lake/build/bin/keygen

tcb_cut = $(1).build,$(1).makeParameters,$(1).checkParameters,$(1).Node
TCB_RUNS := \
	'ac_topLevel|ABC.AC.Top.Proof:ACTopLevel.ac_topLevel_proof|ABCTest.ACNode:main|$(call tcb_cut,ACMain)' \
	'abc_topLevel|ABC.ABC.Top.Proof:ABCTopLevel.abc_topLevel_proof|ABCTest.ABCNode:main|$(call tcb_cut,ABCMain)'
TCB_CUT	:= Async.ProgramBuilder.build
TCB_LINKS := Async.Server.Runner:Async.Server.Runner.paramsOfKey_eq
include ../framework/tools/tcb.mk
TCB_BENCH := $(TCB_BENCH_FRAMEWORK),Async.Server.Runner.OneShot,ACNode.test,ABCNode.test
TCB_PERIPHERAL := $(TCB_PERIPHERAL_FRAMEWORK),ACNode.showParams,ABCNode.showParams
TCB_SETUP := $(TCB_SETUP_FRAMEWORK),ACNode.deployment,ABCNode.deployment
TCB_ROLES = --role setup=$(TCB_SETUP) --role bench=$(TCB_BENCH) --role peripheral=$(TCB_PERIPHERAL) \
	$(TCB_C_FRAMEWORK) $(TCB_C_ASYNC) --vendored-file $(TCBDIR)/vendored.txt
TCB_CUT_TYPES := Async.ProofBuilder.Leaf,Async.ProofBuilder.Edge,Async.ProofBuilder.Tree,Async.ProofBuilderImplementation.TopLevel,Async.ProgramBuilder.Leaf,Async.ProgramBuilder.Edge,Async.ProgramBuilder.Tree1,Async.ProgramBuilderSum2.Tree2
TCB_PACKAGES := --package Framework=Framework,FrameworkTest \
	--package Async=Async,AsyncTest --package ABC=ABC,ABCTest
TCBDIR	:= tcb

.DEFAULT_GOAL := verify
.PHONY: setup verify verify-scan test smoke-test node-test tcb fmt clean

setup:
	./setup.sh

verify-scan:
	@mkdir -p $(OUTDIR)
	@$(VERIFYTOOL) --outdir $(OUTDIR) --root ABC --root ABCTest --scan-only

verify:
	@mkdir -p $(OUTDIR)
	@$(RUN) --label verify -- \
		$(VERIFYTOOL) --outdir $(OUTDIR) --root ABC --root ABCTest \
			--theorems $(THEOREMS)

test: smoke-test node-test

smoke-test:
	$(LAKE) build abcsmoke
	$(SMOKE)

node-test:
	$(LAKE) build $(addsuffix node,$(NODE_PROTOS)) framework/keygen
	@rm -rf $(NODEDIR); mkdir -p $(NODEDIR)
	$(KEYGEN) --num $(NODES) --outdir $(NODEDIR)/keys
	@rc=0; for proto in $(NODE_PROTOS); do \
		dir=$(NODEDIR)/$$proto; mkdir -p $$dir; \
		port=$(NODEPORT); [ $$proto = abc ] && port=$$(( $(NODEPORT) + 50 )); \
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
	$(LAKE) build ABC ABCTest acnode abcnode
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
