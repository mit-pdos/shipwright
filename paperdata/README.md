# The artifact's experimental data

Made by `make data` in the artifact's `lean4/` (`paperdata/derive.py`).
`python3 render.py` renders it (the LaTeX tables, and the figures with the
artifact's own plotting code, `benchplot.py`, `evalreport.py` and
`evalmeasure.py`, copied here; the figures need matplotlib and numpy).

## codebase.csv, runtime.csv: lines of code

Lines of code (Lean, comments and blank lines left out), from the TCB runs
of `make tcb` in `lean4/pbft`, `lean4/hotstuff`, `lean4/pbcast` and `lean4/abc`
(`framework/tools/LeanTcb.lean`). Each run sorts every line that a
top-level theorem and its executable rest on into a cell, by package, by
whether the line is executable or logical, and by whether it is in the
theorem's statement (A), assumed (B modeled, B' foreign) or checked by Lean.
The columns:

| Column | Cell |
|---|---|
| API | A, executable: executable code in the theorem's statement |
| Spec | A, logical: logical code in the theorem's statement |
| Runtime | B and B', role driver: executable code assumed correct, not in the statement, that every deployment runs (setup, bench and peripheral code is not counted) |
| Impl. | checked, executable |
| Proof | checked, logical |

The rows, each counting the lines of one package (HotStuff: two) of one run:

| Row | Run (package) |
|---|---|
| PBFT | `rsm_interface`: the server against the replicated state machine's generic theorem (PBFT package) |
| Simple Pay | `simple_payments` minus `rsm_interface` (PBFT package); its executable is the simple payments' driver, `Server/PayNode.lean` (`lake exe paynode`), whose codecs are a parameter of the theorem and not counted |
| HotStuff | `hotstuff_topLevel`: the server against the replicated state machine's generic theorem, re-targeted to PBFT's Frontend/Replica top (HotStuff and PBFT packages). Counted on its own, as by an auditor who has not read PBFT: the PBFT package's lines it rests on (the API and theorem it shares with PBFT, the Frontend/Replica top) are counted again, so its API and Spec are close to PBFT's |
| PB | `pb_topLevel`: Provable Broadcast (PB package) |
| LB | `lb_topLevel` minus `pb_topLevel` (PB package) |
| AC | `ac_topLevel`: the Accountable Confirmer (ABC package) |
| ABC | `abc_topLevel` minus `ac_topLevel` (ABC package) |
| Lib. | the framework's lines of `rsm_interface`, and those of `simple_payments` and `hotstuff_topLevel` that `rsm_interface` does not have (each line counted by the first run that has it); its Runtime is the runtime's whole size, runtime.csv's Lean plus its C |
| Async. Lib. | the framework's and the asynchronous framework's lines of the four asynchronous runs (each line counted by the first of PB, LB, AC, ABC that has it) that Lib. does not have |

X minus B: a line of X that is in B's statement (A) counts as X's Impl.
if it is executable and as X's Proof if it is logical, because X's proof uses
B's theorem. A line in any other cell of B is already counted in B's row,
and is not counted again. A line that is in none of B's cells counts by its
cell in X.

runtime.csv: the runtime PBFT is deployed on. Lean is the framework's
Runtime lines among Lib.'s (B modeled and B' foreign, role driver: those of
`rsm_interface`, and those of `simple_payments` it does not have).
C is the lines of the framework's own C that the server links in ("C ours",
`c-sources.txt`; vendored and system libraries are not counted).

## eval-pay.csv: the load sweep (`make netbench`)

Our PBFT running the closed-loop payments workload, 4 replicas, a row a trial
(5 at each number of clients). `throughput` is in ops/s over the
measurement window. The latencies are in ms: the median, min, max and p99 of
the end-to-end latency of the window's operations in that trial. `trial`
numbers the trial.

## eval-compare.csv: ours against BFT-SMaRt (`make netbench-compare`)

The same columns, a row a valid trial, for both protocols (`PBFT`: ours;
`BFT-SMaRT`: BFT-SMaRt 2014) and both workloads (`0/0`, `1K/1K`: the
request and reply sizes, null application, signed requests).

## eval-tail.csv: each client's median latency

At 1600 clients, 1K/1K: a row per client per trial. `median-latency` is that
client's median end-to-end latency (ms) over the window. `trial` and
`client` (its node id) say whose median it is.  The histogram of median
latencies plots each protocol's representative trial: the one whose
throughput (eval-compare.csv, 1600 clients, 1K/1K) is the median of its
trials.
