SUBMAKE := $(MAKE) --no-print-directory

define each
rc=0; for t in $(1); do \
	$(SUBMAKE) -C $${t%%:*} $${t#*:} $(2) || rc=1; \
	if [ $$rc != 0 ] && [ "$(KEEP_GOING)" != 1 ]; then exit 1; fi; \
done; exit $$rc
endef

PKGS := framework pbft async pbcast abc hotstuff

DNF_PACKAGES := git gcc make binutils glibc-devel kernel-headers openssl \
	openssl-devel python3 python3-pip tar gzip zstd unzip curl perf \
	openssh-clients coreutils
PIP_PACKAGES := matplotlib==3.9.2

.DEFAULT_GOAL := verify
.PHONY: verify test tcb fuzz netbench netbench-compare deps setup data clean

verify:
	@$(call each,$(PKGS:%=%:verify-scan))
	@$(call each,$(PKGS:%=%:verify))

test:
	@$(call each,framework:test pbft:wirecheck pbft:test pbft:paynode-test \
		async:test pbcast:test abc:test hotstuff:wirecheck hotstuff:test)

tcb:
	@$(call each,framework:tcb-test pbft:tcb pbcast:tcb abc:tcb hotstuff:tcb)

FUZZ_TIME ?= 60
ifndef FUZZ_SEED
FUZZ_SEED := $(shell od -An -N2 -tu2 /dev/urandom | tr -d ' ')
endif

fuzz:
	@$(call each,framework:fuzz pbft:fuzz,FUZZ_TIME=$(FUZZ_TIME) FUZZ_SEED=$(FUZZ_SEED))

netbench netbench-compare:
	@$(SUBMAKE) -C pbft $@

deps:
	sudo dnf install -y $(DNF_PACKAGES)
	@command -v elan >/dev/null || command -v $(HOME)/.elan/bin/elan >/dev/null || \
		curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | \
		sh -s -- -y --default-toolchain none
	@command -v lake >/dev/null || echo "deps: elan is in ~/.elan/bin: put it on PATH (. ~/.elan/env)"

SETUP_BFTSMART := 1
setup:
	@framework/tools/check-deps.sh
	@$(call each,pbft:setup framework:setup async:setup pbcast:setup abc:setup \
		hotstuff:setup,KEEP_GOING=0)
	@[ -x .venv/bin/python ] || python3 -m venv .venv
	@.venv/bin/python -c 'import matplotlib' 2>/dev/null || \
		.venv/bin/python -m pip install -q $(PIP_PACKAGES)
ifeq ($(SETUP_BFTSMART),1)
	@pbft/bench/bftsmart/setup.sh
endif
	@echo "setup: done; next: make verify (SETUP)"

DATA_DIR := data
DATA_ARCHIVE := data.tar.gz
DATA_PKGS := pbft hotstuff pbcast abc
DATA_SRC_pbft := framework pbft
DATA_SRC_hotstuff := framework pbft hotstuff
DATA_SRC_pbcast := framework async pbcast
DATA_SRC_abc := framework async abc
data_srcs = $(wildcard $(shell git ls-files -co --exclude-standard -- $(DATA_SRC_$(1)) | \
	grep -E '\.lean$$|Makefile$$|\.mk$$|\.sh$$|lake-manifest\.json$$|lean-toolchain$$'))
DATA_STAMPS := $(foreach p,$(DATA_PKGS),$(p)/tcb/.data-stamp)
DATA_SCRIPTS := paperdata/render.py paperdata/README.md pbft/bench/benchplot.py \
	pbft/bench/evalreport.py pbft/bench/evalmeasure.py

data:
ifeq ($(CODEBASE_ONLY),1)
	@$(SUBMAKE) $(DATA_STAMPS)
	@rm -rf $(DATA_DIR)
	@mkdir -p $(DATA_DIR)
	@python3 paperdata/derive.py --root . --codebase-only --out $(DATA_DIR)
	@cp paperdata/README.md $(DATA_DIR)/
else
	@python3 paperdata/derive.py --root . --check-only
	@$(SUBMAKE) $(DATA_STAMPS)
	@rm -rf $(DATA_DIR)
	@mkdir -p $(DATA_DIR)
	@python3 paperdata/derive.py --root . --out $(DATA_DIR)
	@cp $(DATA_SCRIPTS) $(DATA_DIR)/
	@tar --sort=name --mtime=@0 --owner=0 --group=0 --numeric-owner -cf - $(DATA_DIR) \
		| gzip -9n > $(DATA_ARCHIVE)
	@echo "data: $(DATA_ARCHIVE) ($(DATA_DIR)/: $$(ls $(DATA_DIR) | tr '\n' ' '))"
endif

define data_tcb
$(1)/tcb/.data-stamp: $(call data_srcs,$(1))
	@$$(SUBMAKE) -C $(1) tcb > /dev/null
	@touch $$@
endef
$(foreach p,$(DATA_PKGS),$(eval $(call data_tcb,$(p))))

clean:
	@$(call each,$(PKGS:%=%:clean))
