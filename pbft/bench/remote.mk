NB_REPLICA_BOOK := ../addrbook0.json
NB_CLIENT_BOOK := ../addrbook.json
NB_MERGED_BOOK := $(BENCHDIR)/addrbook-merged.json
NB_ADDRBOOK := $(if $(wildcard $(NB_REPLICA_BOOK)),$(NB_MERGED_BOOK),$(NB_CLIENT_BOOK))
NB_SSH_KEY := $(HOME)/.ssh/consensus-key.pem
NB_SSH_USER := ec2-user
NB_NODES :=
NB_WORKLOADS := pay kv
NB_MODES := serial parallel
NB_POOL :=
NB_TRIALS := 3
NB_SECONDS := 300
NB_KV_RATE := 25
NB_BUCKET := 10
NB_FETCH := 30
NB_PROFILE_RUN := pay-serial
NB_SCREEN_REPS := 3
NB_SCREEN_TOL := 0.10
NB_SCREEN :=
NB_PORT := 19000
NB_SHUTDOWN :=
NB_FLAGS :=
NETDIR	:= $(BENCHDIR)/net
NBTOOL	:= $(PYTHON) bench/netbench.py
NB_SSH	:= --addrbook $(NB_ADDRBOOK) --ssh-key $(NB_SSH_KEY) \
	--ssh-user $(NB_SSH_USER)
export NB_SSH_KEY NB_SSH_USER

$(NB_MERGED_BOOK): $(NB_REPLICA_BOOK) $(NB_CLIENT_BOOK)
	@mkdir -p $(dir $@)
	@$(PYTHON) -c 'import json, sys; r, c = (json.load(open(f)) for f in sys.argv[1:3]); \
	  json.dump(r + c, open(sys.argv[3], "w"), indent=1); \
	  print("%s: %d replica hosts (%s), then %d client hosts (%s)" % (sys.argv[3], len(r), sys.argv[1], len(c), sys.argv[2]))' \
	  $(NB_REPLICA_BOOK) $(NB_CLIENT_BOOK) $@
export EVAL_ADDRBOOK := $(abspath $(NB_ADDRBOOK))
NB_BOOK_DEP := $(filter $(NB_MERGED_BOOK),$(NB_ADDRBOOK))

netbench-nodes: server keygen $(NB_BOOK_DEP)
	@rm -rf $(NETDIR)
	@mkdir -p $(NETDIR)
	@$(NBTOOL) --outdir $(NETDIR) --server $(SERVER) --keygen $(KEYGEN) \
		$(NB_SSH) \
		$(if $(strip $(NB_NODES)),--nodes $(NB_NODES),) \
		--screen-reps $(NB_SCREEN_REPS) \
		--screen-tolerance $(NB_SCREEN_TOL) \
		$(if $(filter 0,$(NB_SCREEN)),--no-screen,) \
		--workloads $(NB_WORKLOADS) --modes $(NB_MODES) \
		$(if $(NB_POOL),--pool $(NB_POOL),) \
		--trials $(NB_TRIALS) --seconds $(NB_SECONDS) \
		--kv-rate $(NB_KV_RATE) --bucket $(NB_BUCKET) \
		--fetch-every $(NB_FETCH) --profile-run '$(NB_PROFILE_RUN)' \
		--port $(NB_PORT) \
		--cduration $(CDURATION) --vduration0 $(VDURATION) \
		--period-per-node $(LB_PERIOD_PER_NODE) \
		--window-per-node $(LB_WINDOW_PER_NODE) \
		--grace $(GRACE) $(if $(NB_SHUTDOWN),--shutdown,) $(NB_FLAGS)

netplot:
	@$(NBTOOL) --report-only --outdir $(NETDIR)

netbench-shutdown: $(NB_BOOK_DEP)
	@$(NBTOOL) --shutdown-only $(NB_SSH)

CB_ARGS	:= --server $(SERVER) --keygen $(KEYGEN) \
	$(NB_SSH) --cduration $(CDURATION) --vduration0 $(VDURATION)
CBTOOL	:= $(PYTHON) bench/clientbench.py $(CB_ARGS)
NBMONTOOL := $(PYTHON) $(abspath bench)/netbenchmon.py $(CB_ARGS)
REPORTDIR := bench/reports
NB_ALL_PAIRS := 1
NETPROBE := $(PYTHON) bench/netprobe.py $(NB_SSH) $(if $(NB_ALL_PAIRS),--all-pairs,)

SW_REPLICAS := 4
SW_CLIENTS := 1600 800 400 200 100 10 1
SW_TRIALS := 5
SW_SECONDS := 120
SW_RAMP	:= 15
SW_POOL	:= 4
SW_FLAGS := --node-flags=--sparse-clients
SWEEPDIR := $(BENCHDIR)/sweep

CALIBRATE ?= 1
CALIBRATE_DRYRUN ?=
PROFILE ?=
CAL_ON = $(if $(or $(strip $(PROFILE)),$(strip $(CALIBRATE))),1,)
CAL_SIZES := 0/0 1024/1024
CAL_SECONDS := 90
CAL_PERF_HOSTS := 0 1 2 3
CAL_PERF_DELAY := 40
CAL_PERF_SECONDS := 30
CAL_PERF_FREQ := 999
CALTOOL	= $(PYTHON) $(abspath bench)/calibrate.py
CAL_FLAGS = --seconds $(CAL_SECONDS) --perf-hosts $(CAL_PERF_HOSTS) \
	--perf-delay $(CAL_PERF_DELAY) --perf-seconds $(CAL_PERF_SECONDS) \
	--perf-freq $(CAL_PERF_FREQ)

define calibrated
	@set -e; c=$(1)/calibration; mkdir -p $$c; \
	if [ -n "$(strip $(PROFILE))" ]; then \
	  [ -f $$c/order.txt ] || cp '$(abspath $(PROFILE))' $$c/order.txt; \
	  src='$(abspath $(PROFILE))'; \
	else \
	  $(CALTOOL) run --outdir $$c --server $(abspath $(SERVER)) $(CAL_FLAGS) $(2); \
	  src=calibration; \
	fi; \
	if [ ! -x $$c/bin/server ]; then \
	  $(MAKE) --no-print-directory server LINK_ORDER=$$c/order.txt; \
	  mkdir -p $$c/bin; cp $(SERVER) $$c/bin/server; \
	  for s in args env flags; do if [ -f $(dir $(SERVER))$$s/server ]; then \
	    mkdir -p $$c/bin/$$s; cp $(dir $(SERVER))$$s/server $$c/bin/$$s/; fi; done; \
	  $(MAKE) --no-print-directory server LINK_ORDER=; \
	fi; \
	$(CALTOOL) record --sweep-dir $(1) --order $$c/order.txt --server $$c/bin/server \
	  --summary $$c/summary.json --source "$$src"
endef

define calibrated_dry
	@c=$(1)/calibration; \
	if [ -n "$(strip $(PROFILE))" ]; then \
	  echo "# PROFILE: cp $(abspath $(PROFILE)) $$c/order.txt (no calibration runs)"; \
	else $(CALTOOL) run --dry-run --outdir $$c --server $(abspath $(SERVER)) $(CAL_FLAGS) $(2); fi; \
	echo; echo "# relink with the ordering, keep that binary, link the plain one again:"; \
	echo "$(MAKE) server LINK_ORDER=$$c/order.txt  # lake -R -K linkOrder=.lake/link-order/<sha>.txt build server"; \
	echo "cp $(SERVER) $$c/bin/server; $(MAKE) server LINK_ORDER="; \
	echo "$(CALTOOL) record --sweep-dir $(1) --order $$c/order.txt --server $$c/bin/server --summary $$c/summary.json"; \
	echo; echo "# the sweep, on that binary:"; echo '$(3)'
endef

SW_CAL_CLIENTS = $(shell printf "%s\n" $(SW_CLIENTS) | sort -n | tail -1)
SW_RUN_ARGS = --replicas $(SW_REPLICAS) --ramp-up $(SW_RAMP) --ramp-down $(SW_RAMP) \
	--pool $(SW_POOL) --port $(NB_PORT) $(SW_FLAGS)
SW_CAL_ARGS = --bench netbench --clients $(SW_CAL_CLIENTS) -- $(CB_ARGS) $(SW_RUN_ARGS)
SW_SERVER = $(if $(CAL_ON),--server $(abspath $(SWEEPDIR))/calibration/bin/server,)
SW_SWEEP = NB_PACK=1 $(NBMONTOOL) --outdir $(SWEEPDIR) --label sweep --clients $(SW_CLIENTS) \
	--trials $(SW_TRIALS) --seconds $(SW_SECONDS) $(SW_RUN_ARGS) $(SW_SERVER)

netbench: $(if $(CALIBRATE_DRYRUN),,server keygen) $(NB_BOOK_DEP)
ifneq ($(CALIBRATE_DRYRUN),)
	$(call calibrated_dry,$(abspath $(SWEEPDIR)),$(SW_CAL_ARGS),$(SW_SWEEP))
else
	-@$(NETPROBE) --outdir $(SWEEPDIR)
	$(if $(CAL_ON),$(call calibrated,$(abspath $(SWEEPDIR)),$(SW_CAL_ARGS)))
	@$(SW_SWEEP)
	@$(MAKE) --no-print-directory netbench-data
	@$(MAKE) --no-print-directory netbench-report
endif

SW_DATA	:= $(SWEEPDIR)/sweep-data.json
SW_REPORT_FLAGS :=

netbench-data:
	@$(PYTHON) bench/clientbench.py --report-only --outdir $(SWEEPDIR) \
		--ramp-up $(SW_RAMP) --ramp-down $(SW_RAMP) > /dev/null

netbench-report:
	@test -f $(SW_DATA) || { echo "no $(SW_DATA): make netbench-data first" >&2; exit 1; }
	@$(PLOTPYTHON) bench/benchreport.py sweep --data $(SW_DATA) \
		--out $(REPORTDIR)/netbench $(SW_REPORT_FLAGS)

EV_CLIENTS := 1600 800 400 200 100 10 1
EV_POOL	:= 4
export OURS_POOL := $(EV_POOL)
EV_MAXB_0_0 := 800
EV_MAXB_1024_1024 := 400
export OURS_MAX_BATCH_0_0 := $(EV_MAXB_0_0)
export OURS_MAX_BATCH_1024_1024 := $(EV_MAXB_1024_1024)
EV_PPSPEC_0_0 := 1
EV_PPSPEC_1024_1024 := 2
export OURS_PPSPECULATE_0_0 := $(EV_PPSPEC_0_0)
export OURS_PPSPECULATE_1024_1024 := $(EV_PPSPEC_1024_1024)
EV_REMOTE_ENV := MIMALLOC_PURGE_DELAY=-1
export OURS_REMOTE_ENV := $(EV_REMOTE_ENV)
EV_TRIALS := 5
EV_DIR	:= $(abspath $(BENCHDIR))/compare
EV_RAW	:= $(EV_DIR)
EV_REPORT := $(REPORTDIR)/compare
EV_HIST	:= 1600
EVALDIR	:= $(abspath bench)
EV_DATA	:= $(REPORTDIR)/compare/compare-data.json
EV_REPORT_CMD = $(PLOTPYTHON) $(EVALDIR)/evalreport.py \
	--raw $(wildcard $(EV_RAW) $(CAP_DIR)) --data $(abspath $(EV_DATA)) \
	--out $(EV_REPORT) --hist-clients $(EV_HIST)
CAP_DIR	:= $(EV_DIR)/../capacity
CAP_SIZE := 1024/1024
CAP_CLIENTS := 2400 3200 4800 6400 8000
CAP_TRIALS := 5
CAP_BASE = $(EV_DIR)/ours-null-$(subst /,-,$(CAP_SIZE))/ours-null-$(subst /,-,$(CAP_SIZE))-c1600-t1/eval.json
netbench-capacity: $(NB_BOOK_DEP)
	@REQ=$(word 1,$(subst /, ,$(CAP_SIZE))) REP=$(word 2,$(subst /, ,$(CAP_SIZE))) \
	  SERVER=$(EV_DIR)/calibration/bin/server DATA=$(abspath $(EV_DATA)) TRIALS=$(CAP_TRIALS) \
	  $(EVALDIR)/capacity.sh $(abspath $(CAP_DIR)) $(CAP_BASE) $(CAP_CLIENTS)
	@$(EV_REPORT_CMD)

BC_LOCAL :=
BC_REPLICAS := 4
BC_CLIENTS := 1 10 50 200
BC_SIZES := 0/0 1024/1024
BC_MODES := macs macs-rsa signed
BC_TRIALS := 1
BC_SECONDS := 30
BC_RAMP_UP := 8
BC_RAMP_DOWN := 4
BC_POOL := 1
BC_ALLOTMENT := 16
BC_CAPACITY := 0
BC_PERIOD := 100000000
BC_WINDOW := 200000000
BC_CDURATION := 40000
BC_PORT := 21000
BC_DIR := $(BENCHDIR)/bftsmart
BC_FLAGS :=
BC_BFTSMART := $(wildcard $(addprefix $(abspath ../../..)/bft-smart-repl/results/,\
	fig4.jsonl fig5.jsonl bcsig.jsonl))
BC_PLOT_ONLY :=

EV_CAL_CLIENTS := 1600
EV_CAL_ARGS = --bench ours --clients $(EV_CAL_CLIENTS) --sizes $(CAL_SIZES)
EV_SERVER = $(if $(CAL_ON),$(EV_DIR)/calibration/bin/server,$(abspath $(SERVER)))
EV_SWEEP = SERVER=$(EV_SERVER) DATA=$(abspath $(EV_DATA)) $(EVALDIR)/sweep.sh $(EV_DIR) $(EV_TRIALS) $(EV_CLIENTS)

netbench-compare-calibrate: server keygen $(NB_BOOK_DEP)
	@mkdir -p $(EV_DIR)
	$(call calibrated,$(EV_DIR),$(EV_CAL_ARGS))

netbench-calibrate: server keygen $(NB_BOOK_DEP)
	$(call calibrated,$(abspath $(SWEEPDIR)),$(SW_CAL_ARGS))

PROF_CLIENTS := 1600
PROF_DIR := $(abspath $(BENCHDIR))/profile-$(PROF_CLIENTS)
netbench-profile: $(NB_BOOK_DEP)
	@CMP_SERVER=$(EV_DIR)/calibration/bin/server SW_SERVER=$(abspath $(SWEEPDIR))/calibration/bin/server \
	  SW_ARGS="$(CB_ARGS) $(SW_RUN_ARGS)" SSH_KEY=$(NB_SSH_KEY) SSH_USER=$(NB_SSH_USER) \
	  $(EVALDIR)/profile5.sh $(PROF_DIR) $(PROF_CLIENTS)

netbench-compare: $(if $(or $(BC_PLOT_ONLY),$(CALIBRATE_DRYRUN)),,server keygen) $(NB_BOOK_DEP)
ifneq ($(BC_PLOT_ONLY),)
	@$(EV_REPORT_CMD)
else ifneq ($(BC_LOCAL),)
	@$(PYTHON) bench/bftsmartcompare.py --local --outdir $(BC_DIR)/local \
		--bftsmart $(BC_BFTSMART) \
		--server $(SERVER) --keygen $(KEYGEN) --replicas $(BC_REPLICAS) \
		--clients $(BC_CLIENTS) --sizes $(BC_SIZES) --modes $(BC_MODES) \
		--trials $(BC_TRIALS) --seconds $(BC_SECONDS) \
		--ramp-up $(BC_RAMP_UP) --ramp-down $(BC_RAMP_DOWN) \
		--pool $(BC_POOL) --allotment $(BC_ALLOTMENT) \
		--capacity $(BC_CAPACITY) --period $(BC_PERIOD) \
		--window $(BC_WINDOW) --port $(BC_PORT) --cduration $(BC_CDURATION) \
		--append $(BC_FLAGS)
else ifneq ($(CALIBRATE_DRYRUN),)
	@echo "# first: netprobe, and bsbench.py --setup (BFT-SMaRt; perf on the replica hosts 0-3)"
	$(call calibrated_dry,$(EV_DIR),$(EV_CAL_ARGS),$(EV_SWEEP))
else
	@mkdir -p $(EV_DIR)
	-@$(NETPROBE) --outdir $(EV_DIR)/network
	@$(PYTHON) $(EVALDIR)/bsbench.py --setup $(NB_SSH)
	$(if $(CAL_ON),$(call calibrated,$(EV_DIR),$(EV_CAL_ARGS)))
	@$(EV_SWEEP)
	@$(EV_REPORT_CMD)
endif
