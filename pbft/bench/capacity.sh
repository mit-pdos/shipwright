#!/usr/bin/env bash
set -u
H=$(cd "$(dirname "$0")" && pwd)
O=$1; BASE=$2; shift 2
REQ=${REQ:-1024}; REP=${REP:-1024}
MIN_GAIN=${MIN_GAIN:-0.03}; MAX_CLIENT_CPU=${MAX_CLIENT_CPU:-70}
L=ours-null-$REQ-$REP
mkdir -p "$O"
TRIALS=${TRIALS:-1}
QR=${REQ}_${REP}
MAXB=${MAXB:-$(printenv OURS_MAX_BATCH_$QR || echo 800)}
PLANPP=${PLANPP:-$(printenv OURS_PPSPECULATE_$QR || echo 1)}
for ((t = 1; t <= TRIALS; t++)); do
prev=${BASE/-t1\//-t$t\/}
[ -f "$prev" ] || prev=$BASE
echo "CAPACITY: trial $t of $TRIALS, from $prev"
for C in "$@"; do
  secs=$(( C >= 4800 ? 240 : 180 ))
  K=$(( C / MAXB < 2 ? 2 : C / MAXB ))
  free=$(df --output=avail -k "$O" | tail -1)
  if [ "$free" -lt $(( 1500000 + C * 250 )) ]; then
    echo "CAPACITY: $C clients: only $free KB free; stopping"; break; fi
  evs=()
  pps=$PLANPP; [ "$K" -gt "$PLANPP" ] && pps="$PLANPP $K"
  for pp in $pps; do
    ev=$O/pp$pp/$L/$L-c$C-t$t/eval.json
    [ -f "$ev" ] || python3 "$H/oursbench.py" --clients "$C" --trial $t --seconds $secs --outdir "$O/pp$pp" \
        ${SERVER:+--server "$SERVER"} --app null --req-size "$REQ" --rep-size "$REP" \
        --max-batch "$MAXB" --ppspeculate "$pp" $( [ "$pp" != "$PLANPP" ] && echo "--series pipelined" )
    [ -f "$ev" ] || continue
    d=$(dirname "$ev")
    (cd "$d" && gzip -f node*.dat 2>/dev/null)
    evs+=("$ev")
    if [ -n "${DATA:-}" ]; then
      python3 "$H/evalreport.py" --raw "$O" --data "$DATA" --out "$O/.report" --no-plots > /dev/null 2>&1
      if python3 - "$DATA" "$ev" <<'EOF3'
import json, sys
ev = json.load(open(sys.argv[2]))
rows = json.load(open(sys.argv[1]))["rows"]
ok = any(r["run"] == ev["name"] and r.get("series", "") == (ev.get("series") or "")
         and r["clients"] == ev["clients"] and r.get("lat_mean_ms") is not None for r in rows)
sys.exit(0 if ok else 1)
EOF3
      then
        find "$d" -maxdepth 1 -type f -regextype posix-extended \
          -regex '.*/node([4-9]|[1-9][0-9]+)\.(out|out\.gz|dat|dat\.gz|err|time)$' -delete
        find "$d" -maxdepth 1 -type f -size 0 -name '*.prof' -delete
        echo "CAPACITY:   $(basename "$d") (ppspeculate $pp): in $DATA; clients' raw files removed"
      else
        echo "CAPACITY:   $(basename "$d") (ppspeculate $pp): not found in $DATA; raw files kept"
      fi
    fi
  done
  [ ${#evs[@]} -gt 0 ] || { echo "CAPACITY: $C clients: no result; stopping"; break; }
  out=$(python3 - "$prev" "$MIN_GAIN" "$MAX_CLIENT_CPU" "${evs[@]}" <<'EOF2'
import json, sys
p = json.load(open(sys.argv[1]))
gain, maxc = float(sys.argv[2]), float(sys.argv[3])
runs = [(f, json.load(open(f))) for f in sys.argv[4:]]
for f, r in runs:
    m = r.get("monitor", {})
    print("CAPACITY:   %d clients, ppspeculate %s: %.0f ops/s, mean %.1f ms, p99 %.1f ms; busiest replica thread %s%%, "
          "replica host CPU %s%%, client host CPU max %s%%, saturated %s, %s"
          % (r["clients"], r.get("ppspeculate"), r["throughput"], r["lat_mean_ms"], r["lat_p99_ms"],
             m.get("replica_thread_max"), m.get("replica_cpu_max"), m.get("client_cpu_max"),
             m.get("replicas_saturated"), "valid" if r.get("valid") else "INVALID: " + "; ".join(r.get("valid_reasons", []))))
ok = [(f, r) for f, r in runs if r.get("valid") and not r.get("monitor", {}).get("memory_alert")]
why = []
if not ok:
    why.append("no valid run")
    best_f, best = max(runs, key=lambda x: x[1]["throughput"])
else:
    best_f, best = max(ok, key=lambda x: x[1]["throughput"])
    m = best.get("monitor", {})
    g = best["throughput"] / p["throughput"] - 1
    if m.get("replicas_saturated"): why.append("ceiling: replicas %s saturated" % m["replicas_saturated"])
    if g < gain: why.append("ceiling: best throughput %+.1f%% over the previous count" % (100 * g))
    if any((r.get("monitor", {}).get("client_cpu_max") or 0) > maxc for _, r in runs):
        why.append("out of client hosts: busiest above %s%%" % maxc)
print("CAPACITY: %d clients: best %.0f ops/s at ppspeculate %s -> %s"
      % (best["clients"], best["throughput"], best.get("ppspeculate"), "STOP (" + "; ".join(why) + ")" if why else "continue"))
print("BEST " + best_f)
EOF2
)
  echo "$out" | grep -v '^BEST '
  case "$out" in *STOP*) break;; esac
  prev=$(echo "$out" | sed -n 's/^BEST //p')
done
done
echo CAPACITY-DONE
