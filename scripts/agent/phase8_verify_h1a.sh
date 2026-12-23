#!/bin/bash
set -e
export PATH=/root/.elan/bin:/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin
SRC_DIR=$(pwd)
mkdir -p /root/phase8_lean
cp "$SRC_DIR/OddCyclePlusOneH1a.lean" /root/phase8_lean/
cd /root/phase8_lean

echo "=== Compiling OddCyclePlusOneH1a.lean ==="
lean -o OddCyclePlusOneH1a.olean OddCyclePlusOneH1a.lean
echo "LEAN_EXIT=$?"

echo "=== Independent lean4checker --fresh replay ==="
LEAN_PATH=/root/phase8_lean /root/lean4checker/.lake/build/bin/lean4checker --fresh OddCyclePlusOneH1a
echo "CHECKER_EXIT=$?"
