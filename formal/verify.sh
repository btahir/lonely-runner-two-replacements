#!/bin/sh
set -eu
cd "$(dirname "$0")"

# Checking each certificate module in turn keeps peak memory bounded.
for n in $(seq 5 25); do
  lake build "LonelyRunner.Certificates.N$n"
done
for n in $(seq 26 10 116); do
  lake build "LonelyRunner.Certificates.Lower$n"
done
lake build
lake env lean Audit.lean
