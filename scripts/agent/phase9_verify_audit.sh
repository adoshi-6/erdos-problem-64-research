#!/bin/bash
set -e
export PATH=/root/.elan/bin:/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin
SRC_DIR=$(pwd)
cp "$SRC_DIR/OddCyclePlusOneH1aAudit.lean" /root/phase8_lean/
cd /root/phase8_lean

echo "=== Compiling OddCyclePlusOneH1aAudit.lean ==="
LEAN_PATH=/root/phase8_lean lean -o OddCyclePlusOneH1aAudit.olean OddCyclePlusOneH1aAudit.lean
echo "AUDIT_LEAN_EXIT=$?"

echo "=== Running lean4checker --fresh on OddCyclePlusOneH1aAudit ==="
LEAN_PATH=/root/phase8_lean /root/lean4checker/.lake/build/bin/lean4checker --fresh OddCyclePlusOneH1aAudit
echo "AUDIT_CHECKER_EXIT=$?"
