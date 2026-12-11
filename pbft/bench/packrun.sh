#!/usr/bin/env bash
set -u
[ -d "$1" ] || { echo "packrun: no directory $1"; exit 1; }
d=$(cd "$1" && pwd)
a=$d/clients.tar.zst
[ -f "$a" ] && { echo "packrun: $d: already packed"; exit 0; }
cd "$d" || exit 1
find . -maxdepth 1 -type f -regextype posix-extended \
  -regex '\./node([4-9]|[1-9][0-9]+)\.out\.gz$' -print0 | xargs -0 -r gunzip -f
list=$(mktemp)
trap 'rm -f "$list"' EXIT
find . -maxdepth 1 -type f -regextype posix-extended \
  -regex '\./(node([4-9]|[1-9][0-9]+)\.(dat|dat\.gz|out|out\.gz|err|time|prof)|(alloc|heap)[0-9]+\.prof)$' \
  -printf '%P\n' | sort > "$list"
find . -mindepth 1 -maxdepth 1 -type d -name 'host*' -printf '%P\n' | sort >> "$list"
n=$(wc -l < "$list")
[ "$n" -gt 0 ] || { echo "packrun: $d: nothing to pack"; exit 0; }
before=$(du -sk . | cut -f1)
if tar -cf - -T "$list" | zstd -q -T0 -"${PACK_LEVEL:-17}" --long=27 -o "$a.tmp" &&
   zstd -q -t --long=27 "$a.tmp" &&
   [ "$(zstd -dc --long=27 "$a.tmp" | tar -tf - | grep -cvE '/.')" -eq "$n" ]; then
  mv "$a.tmp" "$a"
  xargs -d '\n' rm -rf < "$list"
  echo "packrun: $d: $n entries packed, $((before / 1024)) MB -> $(( $(du -sk . | cut -f1) / 1024 )) MB"
else
  rm -f "$a.tmp"
  echo "packrun: $d: packing FAILED; raw files kept"
  exit 1
fi
