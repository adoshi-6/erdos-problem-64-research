#!/bin/bash
set -e
SRC_DIR=$(pwd)
cp "$SRC_DIR/phase5_universal_words.g" /root/phase5_census/
cd /root/phase5_census

echo "=== Part A: Inspect alerts & check universal words on Class 2 ==="
gap -q --quitonbreak -m 1G phase5_universal_words.g

echo ""
echo "=== Part B: Class 5 at |N| = 729 (|G| = 1458) via SemidirectProduct ==="
date -u
timeout 7200 bash -c 'gap -q --quitonbreak -m 2G -c "TARGET_CLASS:=5; TARGET_ORDERS:=[729]; Read(\"phase5_enum_semidirect.g\"); QuitGap();" 2> /root/phase5_census/taskC_c5_729_meta.txt | ./phase5_cycle_checker > /root/phase5_census/taskC_c5_729_results.txt'
echo "C5_729_EXIT=$?"
cat /root/phase5_census/taskC_c5_729_meta.txt
echo "--- Alerts (Class 5, 729) ---"
grep -E "^(ALERT|COUNTEREXAMPLE|  PROBE)" /root/phase5_census/taskC_c5_729_results.txt || echo "NONE"
tail -n 3 /root/phase5_census/taskC_c5_729_results.txt
date -u
