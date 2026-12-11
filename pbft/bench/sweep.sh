#!/usr/bin/env bash
set -u
cd "$(dirname "$0")"
O=$1; T=$2; shift 2
SRV=${SERVER:+--server $SERVER}
pack() {  # run-dir: record the run's statistics in DATA, then pack it
  [ -n "${DATA:-}" ] && [ -d "$1" ] && [ ! -f "$1/clients.tar.zst" ] || return 0
  python3 evalreport.py --raw "$O" --data "$DATA" --out "$O/.report" --no-plots > /dev/null 2>&1
  if python3 - "$DATA" "$1" <<'EOF2'
import json, pathlib, sys
d = pathlib.Path(sys.argv[2]).resolve()
rows = json.load(open(sys.argv[1]))["rows"]
ok = any(r.get("run") == d.name and r.get("lat_mean_ms") is not None
         and (d / "stats.json").exists() for r in rows)
sys.exit(0 if ok else 1)
EOF2
  then ./packrun.sh "$1"
  else echo "sweep.sh: $1: not in $DATA with its latency; raw files kept"; fi; }
MIN_FREE_KB=${MIN_FREE_KB:-3000000}
room() {  # stop before a run when the results' disk is nearly full
  local free; free=$(df --output=avail -k "$O" | tail -1)
  if [ "$free" -lt "$MIN_FREE_KB" ]; then
    echo "sweep.sh: only ${free} KB free on the results' disk; stopping (MIN_FREE_KB=$MIN_FREE_KB)"; exit 3
  fi; }
bs() {  # C req rep trial
  [ -f $O/bs-$2-$3-c$1-t$4/result.json ] || room
  [ -f $O/bs-$2-$3-c$1-t$4/result.json ] ||
    python3 bsbench.py --clients $1 --req $2 --rep $3 --trial $4 --outdir $O
  pack $O/bs-$2-$3-c$1-t$4; }
ours() {  # C label trial app-args...
  local C=$1 L=$2 t=$3; shift 3
  [ -f $O/$L/$L-c$C-t$t/eval.json ] || room
  [ -f $O/$L/$L-c$C-t$t/eval.json ] ||
    python3 oursbench.py --clients $C --trial $t --seconds 180 --outdir $O $SRV "$@"
  pack $O/$L/$L-c$C-t$t; }
for ((t = 1; t <= T; t++)); do
  for C in "$@"; do
    bs $C 0 0 $t
    bs $C 1024 1024 $t
    ours $C ours-null-0-0 $t --app null --req-size 0 --rep-size 0
    ours $C ours-null-1024-1024 $t --app null --req-size 1024 --rep-size 1024
    if [ -n "${OURS_PAY:-}" ]; then ours $C ours-pay $t --app pay; fi
  done
done
echo SWEEP-DONE
