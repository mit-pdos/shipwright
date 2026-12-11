LAKE	:= lake
PYTHON	:= python3
TICK	:= 60

RUN	:= $(PYTHON) ../framework/tools/lean-run.py --tick $(TICK)
VERIFYTOOL := $(PYTHON) ../framework/tools/lean-verify.py

OUTDIR	:= verify

THEOREMS := AsyncTest.Top:framework_proof

FMT_FILES := $(shell find Async AsyncTest -name '*.lean') Async.lean \
	AsyncTest.lean lakefile.lean
FMTFLAGS :=

.DEFAULT_GOAL := verify
.PHONY: setup verify verify-scan test fmt clean

setup:
	./setup.sh

verify-scan:
	@mkdir -p $(OUTDIR)
	@$(VERIFYTOOL) --outdir $(OUTDIR) --root Async --root AsyncTest --scan-only

verify:
	@mkdir -p $(OUTDIR)
	@$(RUN) --label verify -- \
		$(VERIFYTOOL) --outdir $(OUTDIR) --root Async --root AsyncTest \
			--theorems $(THEOREMS)

test:
	$(LAKE) build asynccryptotest
	.lake/build/bin/asynccryptotest

fmt:
	$(PYTHON) ../framework/tools/lean-fmt.py $(FMTFLAGS) $(FMT_FILES)

clean:
	rm -rf $(OUTDIR)
