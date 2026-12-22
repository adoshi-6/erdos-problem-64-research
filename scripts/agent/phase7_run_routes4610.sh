#!/bin/bash
set -e
SRC_DIR=$(pwd)
mkdir -p /root/phase7
cp "$SRC_DIR/phase7_routes246_audit.py" /root/phase7/
cp "$SRC_DIR/phase7_route10_hunter.c" /root/phase7/
cd /root/phase7

echo "=== 1. Running Routes 4 & 6 Verification ==="
python3 -u phase7_routes246_audit.py

echo ""
echo "=== 2. Compiling Route 10 C Counterexample Hunter ==="
gcc -O3 -Wall -Wextra -o phase7_route10_hunter phase7_route10_hunter.c -lm

echo "=== 3. Launching 4-core Route 10 Counterexample Hunt (N = 50, 54, 58, 62; 120s each) ==="
date -u
./phase7_route10_hunter 50 120 101 &
./phase7_route10_hunter 54 120 202 &
./phase7_route10_hunter 58 120 303 &
./phase7_route10_hunter 62 120 404 &
wait
date -u
