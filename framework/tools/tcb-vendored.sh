#!/bin/sh
set -eu
fail() { echo "tcb-vendored.sh: $*" >&2; exit 1; }
commit() {  # the commit line of a SOURCE file, "<hash> (<date>)"
  sed -n 's/^ *commit: *//p' "$1" | head -1
}
prefix=$(lean --print-prefix) || fail "no lean"
lib=$prefix/lib
first() { grep -m1 -E "$1" || true; }
for row in "$@"; do
  case $row in
  Framework)
    d=$(commit ../framework/ffi/donna/SOURCE)
    [ -n "$d" ] || fail "no commit in ffi/donna/SOURCE"
    echo "Framework=ed25519-donna $d (framework/ffi/donna/, vendored)"
    lv=$(lean --version | sed -n 's/^Lean (version \([^,]*\),.*commit \([0-9a-f]*\).*/\1 commit \2/p')
    [ -n "$lv" ] || fail "no lean version"
    echo "Framework=Lean runtime $lv (libleanrt, libleancpp; toolchain, static)"
    ossl=$(strings "$lib/libcrypto.a" | first '^OpenSSL [0-9]+\.[0-9]+\.[0-9]+ ')
    [ -n "$ossl" ] || fail "no OpenSSL version in $lib/libcrypto.a"
    echo "Framework=$ossl libcrypto (toolchain's libcrypto.a, static)"
    gmp=$(strings "$lib/libgmp.a" | first '^[0-9]+\.[0-9]+\.[0-9]+$')
    [ -n "$gmp" ] || fail "no GMP version"
    echo "Framework=GMP $gmp (toolchain, static)"
    uv=$(strings "$lib/libuv.a" | first '^[0-9]+\.[0-9]+\.[0-9]+')
    [ -n "$uv" ] || fail "no libuv version"
    echo "Framework=libuv $uv (toolchain, static)"
    mi=$(sed -n 's/^#define MI_MALLOC_VERSION *\([0-9]*\).*/\1/p' \
      "$prefix/include/lean/mimalloc.h")
    [ -n "$mi" ] || fail "no mimalloc version"
    echo "Framework=mimalloc $((mi / 10000)).$((mi / 100 % 100)).$((mi % 100)) (toolchain, static)"
    llvm=$("$prefix/bin/clang" --version | sed -n '1s/^clang version \([0-9.]*\).*/\1/p')
    [ -n "$llvm" ] || fail "no LLVM version"
    echo "Framework=LLVM libc++/libc++abi/libunwind $llvm (toolchain, static)"
    glibc=$(ldd --version | sed -n '1s/.* \([0-9][0-9.]*\)$/\1/p')
    [ -n "$glibc" ] || fail "no glibc version"
    echo "Framework=glibc $glibc (system, dynamic)"
    ;;
  Async)
    b=$(commit ../async/ffi/blst/SOURCE)
    [ -n "$b" ] || fail "no commit in ffi/blst/SOURCE"
    echo "Async=blst $b (async/ffi/blst/, vendored)"
    ;;
  *) fail "unknown row $row" ;;
  esac
done
