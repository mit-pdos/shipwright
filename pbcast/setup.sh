#!/bin/sh
set -e
cd "$(dirname "$0")"
mkdir -p .lake/packages
for p in ../pbft/.lake/packages/*; do
  name=$(basename "$p")
  [ -e ".lake/packages/$name" ] ||
    ln -s "../../../pbft/.lake/packages/$name" ".lake/packages/$name"
done
