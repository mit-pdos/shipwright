#!/usr/bin/env bash
set -euo pipefail

HERE=$(cd "$(dirname "$0")" && pwd)
W=${1:-${BFTSMART_WORK:-$HERE/work}}
mkdir -p "$W" && W=$(cd "$W" && pwd)

REPO=https://github.com/bft-smart/library.git
BASE=7c7cb7b00cf3f26f71203f272c211be30d666e4d
PATCH=$HERE/0001-getReplyQuorum-f-plus-1.patch
ZULU=zulu1.7.0_51-7.3.0.4-x86lx64
ZULU_URL=https://cdn.azul.com/zulu/bin/$ZULU.zip
ZULU_SHA256=12e4a728e4dc464c506ea479230a9432264131288e3b6d9ced9814d078df8c05
ANT=apache-ant-1.9.2
ANT_URL=https://archive.apache.org/dist/ant/binaries/$ANT-bin.tar.gz
ANT_SHA1=fa2c18a27cdf407f5d8306bbc0f0b29513d915d8

step() { echo "== $*"; }

mkdir -p "$W/dl"
fetch() { # url file sum-tool sum
  local f=$W/dl/$2
  if [ ! -f "$f" ]; then step "download $1"; curl -sSfL -o "$f.part" "$1"; mv "$f.part" "$f"; fi
  echo "$4  $f" | "$3" -c --quiet - || { echo "checksum mismatch: $f" >&2; exit 1; }
}
fetch "$ZULU_URL" "$ZULU.zip" sha256sum "$ZULU_SHA256"
fetch "$ANT_URL" "$ANT-bin.tar.gz" sha1sum "$ANT_SHA1"
[ -x "$W/$ZULU/bin/java" ] || { step "unpack $ZULU"; (cd "$W" && unzip -q dl/$ZULU.zip); }
[ -x "$W/$ANT/bin/ant" ] || { step "unpack $ANT"; (cd "$W" && tar xzf dl/$ANT-bin.tar.gz); }
export JAVA_HOME=$W/$ZULU ANT_HOME=$W/$ANT
export PATH=$JAVA_HOME/bin:$ANT_HOME/bin:$PATH
"$JAVA_HOME/bin/java" -version 2>&1 | grep -q '1\.7\.0_51' || { echo "not Java 7u51: $JAVA_HOME" >&2; exit 1; }

B=$W/bft-smart
if [ ! -d "$B/.git" ]; then step "clone $REPO"; git clone -q "$REPO" "$B"; fi
cd "$B"
if git apply --reverse --check "$PATCH" 2>/dev/null && [ "$(git rev-parse HEAD)" = $BASE ]; then
  step "BFT-SMaRt at ${BASE:0:8} with the patch: already"
else
  if [ "$(git status --porcelain --untracked-files=no)" = " M src/bftsmart/tom/ServiceProxy.java" ] &&
     [ "$(git rev-parse HEAD)" = $BASE ] &&
     git diff | grep -q '^+.*return getViewManager().getCurrentViewF() + 1;'; then
    git checkout -q -- src/bftsmart/tom/ServiceProxy.java
  fi
  [ -z "$(git status --porcelain --untracked-files=no)" ] || {
    echo "$B has local changes; leaving it alone" >&2; exit 1; }
  step "check out ${BASE:0:8} and apply $(basename "$PATCH")"
  git -c advice.detachedHead=false checkout -q $BASE
  git apply "$PATCH"
fi

step "build"
rm -rf bin && mkdir bin
ant --noconfig -q > "$W/build.log" 2>&1 || { cat "$W/build.log" >&2; exit 1; }
javap -p -c -cp bin/BFT-SMaRt.jar bftsmart.tom.ServiceProxy |
  grep -A16 'getReplyQuorum()' | grep -q getCurrentViewF ||
  { echo "the built jar lacks the f+1 patch" >&2; exit 1; }

echo "== done: $B/bin/BFT-SMaRt.jar (f+1 reply quorum), Java 7u51, Ant 1.9.2"
if [ "$W" != "$HERE/work" ]; then
  echo "export BFTSMART_DIR=$B BFTSMART_JDK=$JAVA_HOME"
fi
