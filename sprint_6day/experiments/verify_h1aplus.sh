#!/usr/bin/env bash
set -e
export PATH="/root/.elan/bin:$PATH"
mkdir -p /root/h1aplus_check
cp /mnt/c/Users/owner/OddCyclePlusOneH1a.lean /root/h1aplus_check/OddCyclePlusOneH1a.lean
cp /mnt/c/Users/owner/OddCyclePlusOneH1aPlus.lean /root/h1aplus_check/OddCyclePlusOneH1aPlus.lean
cd /root/h1aplus_check
echo "=== Compiling OddCyclePlusOneH1a.lean ==="
lean -o OddCyclePlusOneH1a.olean OddCyclePlusOneH1a.lean
echo "=== Compiling OddCyclePlusOneH1aPlus.lean ==="
LEAN_PATH="/root/h1aplus_check:$(lean --print-libdir)" lean -o OddCyclePlusOneH1aPlus.olean OddCyclePlusOneH1aPlus.lean
echo "H1APLUS_LEAN_EXIT=$?"
echo "=== Running lean4checker --fresh on OddCyclePlusOneH1aPlus ==="
LEAN_PATH="/root/h1aplus_check:$(lean --print-libdir)" /root/lean4checker/.lake/build/bin/lean4checker --fresh OddCyclePlusOneH1aPlus
echo "H1APLUS_CHECKER_EXIT=$?"
