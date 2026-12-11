#!/usr/bin/env bash
set -u
H=$(cd "$(dirname "$0")" && pwd)  # run from pbft/: SW_ARGS has paths relative to it
O=$1; C=${2:-1600}
mkdir -p "$O"
KEY=${SSH_KEY:-${NB_SSH_KEY:-$HOME/.ssh/consensus-key.pem}}
SP="python3 $H/sideprof.py --addrbook $EVAL_ADDRBOOK --ssh-key $KEY --ssh-user ${SSH_USER:-${NB_SSH_USER:-ec2-user}} --hosts 0 1 2 3"
OPERF="--perf-hosts 0 1 2 3 --perf-delay 70 --perf-seconds 30 --perf-freq 999"
for s in "0 0" "1024 1024"; do
  set -- $s
  d=$O/bs-$1-$2
  if [ ! -f $d/bs-$1-$2-c$C-t1/result.json ]; then
    $SP --kind java --delay 75 --seconds 30 --perf --outdir $d/side > $d.side.log 2>&1 &
    python3 $H/bsbench.py --clients $C --req $1 --rep $2 --trial 1 --outdir $d
    wait
  fi
done
for s in "0 0" "1024 1024"; do
  set -- $s
  d=$O/ours-$1-$2
  if [ ! -f $d/ours-null-$1-$2/ours-null-$1-$2-c$C-t1/eval.json ]; then
    mkdir -p $d
    $SP --kind ours --delay 70 --seconds 30 --outdir $d/side > $d.side.log 2>&1 &
    python3 $H/oursbench.py --clients $C --trial 1 --seconds 150 --outdir $d --server "$CMP_SERVER" \
      --app null --req-size $1 --rep-size $2 $OPERF
    wait
  fi
done
d=$O/ours-pay
if [ ! -f $d/prof-c$C-t1/monitor.json ]; then
  mkdir -p $d
  $SP --kind ours --delay 50 --seconds 30 --outdir $d/side > $d.side.log 2>&1 &
  python3 $H/netbenchmon.py $SW_ARGS --server "$SW_SERVER" --outdir $d --label prof \
    --clients $C --trials 1 --seconds 120 --append \
    --perf-hosts 0 1 2 3 --perf-delay 50 --perf-seconds 30 --perf-freq 999
  wait
fi
echo PROFILE5-DONE
