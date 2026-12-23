#!/bin/bash
set -e
export PATH=/root/.elan/bin:/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin
SRC_DIR=$(pwd)
mkdir -p /root/sprint_6day/lean
cp "$SRC_DIR/AbelianVoltageK4.lean" /root/sprint_6day/lean/
cd /root/sprint_6day/lean

echo "=== Compiling AbelianVoltageK4.lean ==="
lean -o AbelianVoltageK4.olean AbelianVoltageK4.lean
echo "AVK4_LEAN_EXIT=$?"

echo "=== Running lean4checker --fresh on AbelianVoltageK4 ==="
LEAN_PATH=/root/sprint_6day/lean /root/lean4checker/.lake/build/bin/lean4checker --fresh AbelianVoltageK4
echo "AVK4_CHECKER_EXIT=$?"
