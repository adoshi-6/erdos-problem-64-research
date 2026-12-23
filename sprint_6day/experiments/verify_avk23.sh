#!/usr/bin/env bash
set -e
export PATH="/root/.elan/bin:$PATH"
mkdir -p /root/avk23_check
cp /mnt/c/Users/owner/AbelianVoltageK23.lean /root/avk23_check/AbelianVoltageK23.lean
cd /root/avk23_check
echo "=== Compiling AbelianVoltageK23.lean ==="
lean -o AbelianVoltageK23.olean AbelianVoltageK23.lean
echo "AVK23_LEAN_EXIT=$?"
echo "=== Running lean4checker --fresh on AbelianVoltageK23 ==="
LEAN_PATH="/root/avk23_check:$(lean --print-libdir)" /root/lean4checker/.lake/build/bin/lean4checker --fresh AbelianVoltageK23
echo "AVK23_CHECKER_EXIT=$?"
