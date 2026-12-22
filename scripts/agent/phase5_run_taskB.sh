#!/bin/bash
set -e
SRC_DIR=$(pwd)
mkdir -p /root/phase5_census
cp "$SRC_DIR/phase5_cycle_checker.c" /root/phase5_census/
cp "$SRC_DIR/phase5_enum_cayley.g" /root/phase5_census/
cd /root/phase5_census

echo "=== Compiling phase5_cycle_checker ==="
gcc -O3 -Wall -Wextra -o phase5_cycle_checker phase5_cycle_checker.c

echo "=== Running Phase 5 Task B (Class 2, |N| in [27, 81, 125, 243, 343], 8h kill-switch) ==="
date -u
timeout 28800 bash -c 'gap -q -m 1G -c "TARGET_CLASS:=2; TARGET_ORDERS:=[27,81,125,243,343]; Read(\"phase5_enum_cayley.g\"); QuitGap();" 2> /root/phase5_census/taskB_meta.txt | ./phase5_cycle_checker > /root/phase5_census/taskB_results.txt'
echo "TASKB_EXIT=$?"
date -u
echo "=== GAP Metadata ==="
cat /root/phase5_census/taskB_meta.txt
echo "=== Alerts (no C4/C8/C16) ==="
grep -E "^(ALERT|COUNTEREXAMPLE)" /root/phase5_census/taskB_results.txt || echo "NONE"
echo "=== Summary ==="
tail -n 5 /root/phase5_census/taskB_results.txt
