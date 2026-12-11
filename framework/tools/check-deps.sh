#!/usr/bin/env bash
cd "$(dirname "$0")/../.."
missing=0

have() { command -v "$1" >/dev/null 2>&1; }
line() { printf '  %-34s %s\n' "$1" "$2"; }
check() { # what level test...
  local what=$1 level=$2; shift 2
  if "$@" >/dev/null 2>&1; then line "$what" ok
  elif [ "$level" = need ]; then line "$what" MISSING; missing=1
  else line "$what" "missing ($level)"; fi
}
header() { # a C header gcc finds
  have gcc && printf '#include <%s>\n' "$1" | gcc -x c -E - >/dev/null 2>&1
}
kernel_ok() { # Linux 6.1 or later (io_uring: DEFER_TASKRUN)
  local v; v=$(uname -r | cut -d. -f1-2)
  [ "$(printf '%s\n6.1\n' "$v" | sort -V | head -1)" = 6.1 ]
}
sanitizers() { # gcc's ASan, UBSan and TSan runtimes (fuzz/c)
  local l f
  for l in asan ubsan tsan; do
    f=$(gcc -print-file-name=lib$l.so) && [ -e "$f" ] && [ "${f#/}" != "$f" ] || return 1
  done
}
matplotlib() { [ -x .venv/bin/python ] && .venv/bin/python -c 'import matplotlib'; }

echo "verify, test, tcb:"
check "Linux >= 6.1 (io_uring)" need kernel_ok
check "elan (lake, lean)" need have lake
check "git" need have git
check "curl" need have curl
check "gcc" need have gcc
check "make" need have make
check "objdump (binutils)" need have objdump
check "linux/io_uring.h (kernel-headers)" need header linux/io_uring.h
check "openssl/evp.h (openssl-devel)" need header openssl/evp.h
check "python3" need have python3
check "tar, gzip" need sh -c 'command -v tar && command -v gzip'
echo "fuzz:"
check "gcc's sanitizer runtimes" "make fuzz" sanitizers
check "openssl (command line)" "make fuzz" have openssl
echo "benchmarks (netbench, netbench-compare, data):"
check "ssh" benchmarks have ssh
check "perf" benchmarks have perf
check "zstd" benchmarks have zstd
check "unzip, sha256sum, sha1sum" "BFT-SMaRt setup" sh -c 'command -v unzip && command -v sha256sum && command -v sha1sum'
check "matplotlib in .venv" "plots; make setup" matplotlib

if [ $missing = 1 ]; then
  echo "check-deps: missing what verify, test or tcb needs: see SETUP (make deps on Amazon Linux 2023)"
  exit 1
fi
