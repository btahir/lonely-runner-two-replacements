#!/bin/sh
set -eu

source_dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
build_dir=$(mktemp -d)
trap 'rm -rf -- "$build_dir"' EXIT
for part in upper lower; do
    "${CXX:-c++}" -O3 -std=c++17 "$source_dir/$part-pair.cpp" -o "$build_dir/$part-pair"
    "$build_dir/$part-pair"
done
