#!/bin/bash
set -e
SRC_DIR=$(pwd)
cp "$SRC_DIR/phase5_enum_semidirect.g" /root/phase5_census/
cd /root/phase5_census

echo "=== 1. Class 3: |N| in [81, 243] (SmallGroups) ==="
date -u
timeout 14400 bash -c 'gap -q --quitonbreak -m 2G -c "TARGET_CLASS:=3; TARGET_ORDERS:=[81,243]; Read(\"phase5_enum_cayley.g\"); QuitGap();" 2> /root/phase5_census/taskC_c3_81_243_meta.txt | ./phase5_cycle_checker > /root/phase5_census/taskC_c3_81_243_results.txt'
echo "C3_81_243_EXIT=$?"
cat /root/phase5_census/taskC_c3_81_243_meta.txt
echo "--- Alerts (Class 3, 81/243) ---"
grep -E "^(ALERT|COUNTEREXAMPLE|  PROBE)" /root/phase5_census/taskC_c3_81_243_results.txt || echo "NONE"
tail -n 3 /root/phase5_census/taskC_c3_81_243_results.txt

echo ""
echo "=== 2. Class 4: |N| in [243] (SmallGroups) ==="
date -u
timeout 14400 bash -c 'gap -q --quitonbreak -m 2G -c "TARGET_CLASS:=4; TARGET_ORDERS:=[243]; Read(\"phase5_enum_cayley.g\"); QuitGap();" 2> /root/phase5_census/taskC_c4_243_meta.txt | ./phase5_cycle_checker > /root/phase5_census/taskC_c4_243_results.txt'
echo "C4_243_EXIT=$?"
cat /root/phase5_census/taskC_c4_243_meta.txt
echo "--- Alerts (Class 4, 243) ---"
grep -E "^(ALERT|COUNTEREXAMPLE|  PROBE)" /root/phase5_census/taskC_c4_243_results.txt || echo "NONE"
tail -n 3 /root/phase5_census/taskC_c4_243_results.txt

echo ""
echo "=== 3. Class 3: |N| in [625] (Semidirect via Aut(N)) ==="
date -u
timeout 14400 bash -c 'gap -q --quitonbreak -m 2G -c "TARGET_CLASS:=3; TARGET_ORDERS:=[625]; Read(\"phase5_enum_semidirect.g\"); QuitGap();" 2> /root/phase5_census/taskC_c3_625_meta.txt | ./phase5_cycle_checker > /root/phase5_census/taskC_c3_625_results.txt'
echo "C3_625_EXIT=$?"
cat /root/phase5_census/taskC_c3_625_meta.txt
echo "--- Alerts (Class 3, 625) ---"
grep -E "^(ALERT|COUNTEREXAMPLE|  PROBE)" /root/phase5_census/taskC_c3_625_results.txt || echo "NONE"
tail -n 3 /root/phase5_census/taskC_c3_625_results.txt
date -u
