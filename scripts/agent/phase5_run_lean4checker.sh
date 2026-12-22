#!/bin/bash
set -e
export PATH=/root/.elan/bin:/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin

SRC_DIR=$(pwd)
mkdir -p /root/phase5_check
cp "$SRC_DIR/HeisenbergNonMetabelian.lean" /root/phase5_check/
cp "$SRC_DIR/HeisenbergFidelityAudit.lean" /root/phase5_check/
cp "$SRC_DIR/HeisenbergTau2.lean" /root/phase5_check/
cd /root/phase5_check

echo "=== Compiling .olean files ==="
lean -o HeisenbergNonMetabelian.olean HeisenbergNonMetabelian.lean
lean -o HeisenbergFidelityAudit.olean HeisenbergFidelityAudit.lean
lean -o HeisenbergTau2.olean HeisenbergTau2.lean

echo "=== Running lean4checker --fresh (independent kernel replay) ==="
LEAN_PATH=/root/phase5_check /root/lean4checker/.lake/build/bin/lean4checker --fresh HeisenbergNonMetabelian
echo "CHECK_HeisenbergNonMetabelian=$?"
LEAN_PATH=/root/phase5_check /root/lean4checker/.lake/build/bin/lean4checker --fresh HeisenbergFidelityAudit
echo "CHECK_HeisenbergFidelityAudit=$?"
LEAN_PATH=/root/phase5_check /root/lean4checker/.lake/build/bin/lean4checker --fresh HeisenbergTau2
echo "CHECK_HeisenbergTau2=$?"
