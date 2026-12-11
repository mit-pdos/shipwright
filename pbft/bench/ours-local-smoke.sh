#!/usr/bin/env bash
set -euo pipefail
L=$(cd "$(dirname "$0")/../.." && pwd)         # the top level
SERVER=${SERVER:-$L/pbft/.lake/build/bin/server}
KEYGEN=${KEYGEN:-$L/framework/.lake/build/bin/keygen}
RUN=${1:-$(mktemp -d)}; C=${2:-4}; SECS=${3:-15}
R=4; N=$((R + C)); PORT=${PORT:-23000}
ALLOT=16; CAP=$((ALLOT * N + 1))

mkdir -p "$RUN"; cd "$RUN"
python3 -c "import json; print(json.dumps(['127.0.0.1:%d' % ($PORT + i) for i in range($N)]))" > addrbook.json
"$KEYGEN" --num $N --outdir keys > /dev/null
python3 -I "$L/pbft/bench/bftsmart2014keys.py" --outdir rsa --num $N --replicas $R --clients-rsa

COMMON=(--num $N --clients $C --addrbook addrbook.json --pubkeys keys/pub.json
  --timeout $SECS --cduration 40000 --vduration0 100000
  --capacity $CAP --allotment $ALLOT --period ${PERIOD:-1000} --window ${WINDOW:-2000}
  --outdir . --nsamples 100000000 ${APP:---pay} --sparse-clients
  --unsafe-macs --unsafe-rsa-requests --rsa-dir rsa ${EXTRA:-})
REPLICA=(--pool 5 --readers 1 --lazy-macs --pool-ring 3 --rsa-ring 2
  --self-precheck --ownvec 2 --max-batch 400)

pids=()
cleanup() { kill "${pids[@]}" 2>/dev/null || true; wait 2>/dev/null || true; }
trap cleanup EXIT
start() {  # id, extra flags...
  local i=$1; shift
  timeout -s KILL $((SECS + 60)) "$SERVER" --id $i --key keys/node$i.key "${COMMON[@]}" "$@" \
    > node$i.out 2> node$i.err &
  pids+=($!)
}
for ((i = 0; i < R; i++)); do start $i "${REPLICA[@]}"; done
for _ in $(seq 300); do   # until every replica listens
  n=0; for ((i = 0; i < R; i++)); do grep -q "listening for TCP" node$i.out 2>/dev/null && n=$((n+1)); done
  [ $n -eq $R ] && break; sleep 0.2
done
sleep 2
for ((i = R; i < N; i++)); do start $i; done
rc=0; for p in "${pids[@]}"; do wait $p || rc=$?; done; pids=()
echo "exit: $rc   (logs in $RUN)"
