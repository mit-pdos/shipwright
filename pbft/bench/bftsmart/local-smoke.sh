#!/usr/bin/env bash
set -euo pipefail
W=$(cd "$(dirname "$0")" && pwd)/work   # setup.sh's
B=${1:-${BFTSMART_DIR:-$W/bft-smart}}
RUN=${2:-$(mktemp -d)}
REQ=${3:-0}; REP=${4:-0}
JAVA=${BFTSMART_JDK:-$W/zulu1.7.0_51-7.3.0.4-x86lx64}/bin/java
CP=$B/bin/BFT-SMaRt.jar:$B/lib/slf4j-api-1.5.8.jar:$B/lib/slf4j-jdk14-1.5.8.jar:$B/lib/netty-3.1.1.GA.jar:$B/lib/commons-codec-1.5.jar

mkdir -p "$RUN"; cp -r "$B/config" "$RUN/"; rm -f "$RUN/config/currentView"
sed -i 's/^system.communication.useSignatures = .*/system.communication.useSignatures = 1/' "$RUN/config/system.config"
cd "$RUN"

pids=()
cleanup() { kill "${pids[@]}" 2>/dev/null || true; wait 2>/dev/null || true; }
trap cleanup EXIT
for i in 0 1 2 3; do
  "$JAVA" -cp "$CP" bftsmart.demo.microbenchmarks.ThroughputLatencyServer $i 1000 "$REP" 0 false \
      > "server$i.log" 2>&1 &
  pids+=($!)
done
sleep ${STARTUP_WAIT:-10}
timeout 120 "$JAVA" -cp "$CP" bftsmart.demo.microbenchmarks.ThroughputLatencyClient 2 1001 2000 "$REQ" 0 false false false \
    > client.log 2>&1
echo "client exit: $?   (logs in $RUN)"
