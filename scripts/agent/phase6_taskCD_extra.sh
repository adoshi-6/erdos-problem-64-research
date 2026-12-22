#!/bin/bash
set -e
SRC_DIR=$(pwd)
cp "$SRC_DIR/phase6_taskD_ext.g" /root/phase6/
cp "$SRC_DIR/phase6_taskC_deg4.g" /root/phase6/
cd /root/phase6

echo "=== Part 1: Degree-4 Even-Order SFE Lifting Test (4||G| & 5||A|) ==="
date -u
timeout 600 gap -q --quitonbreak -m 1G phase6_taskC_deg4.g
echo "DEG4_EXIT=$?"

echo ""
echo "=== Part 2: Extended Non-Solvable Simple Groups (L2(19)..M11) ==="
date -u
timeout 7200 bash -c 'gap -q --quitonbreak -m 2G phase6_taskD_ext.g 2> /root/phase6/taskD_ext_meta.txt | ./phase6_cycle_checker_big > /root/phase6/taskD_ext_results.txt'
echo "TASKD_EXT_EXIT=$?"
cat /root/phase6/taskD_ext_meta.txt
echo "=== Alerts (no C4/C8/C16) count ==="
grep -c "^ALERT" /root/phase6/taskD_ext_results.txt || echo "0"
echo "=== Counterexample candidates (no C4/C8/C16/C32) ==="
grep -E "^(COUNTEREXAMPLE|  PROBE)" /root/phase6/taskD_ext_results.txt || echo "NONE"

python3 - <<'EOF'
from collections import defaultdict
by_grp = defaultdict(lambda: {"tot":0, "c4":0, "c8":0, "c16":0, "c32":0, "np":0, "max_min_p2":0, "no4816":0, "no481632":0})
with open("/root/phase6/taskD_ext_results.txt") as f:
    for line in f:
        if not line.startswith("RESULT "): continue
        p = line.strip().split()
        g = p[1]; desc = p[4]
        c4 = int(p[5].split("=")[1]); c8 = int(p[6].split("=")[1])
        c16 = int(p[7].split("=")[1]); c32 = int(p[8].split("=")[1])
        d = by_grp[g]
        d["tot"] += 1
        d["c4"] += c4; d["c8"] += c8; d["c16"] += c16; d["c32"] += c32
        if "_np1" in desc: d["np"] += 1
        min_p2 = 4 if c4 else (8 if c8 else (16 if c16 else (32 if c32 else 999)))
        if min_p2 > d["max_min_p2"]: d["max_min_p2"] = min_p2
        if not (c4 or c8 or c16): d["no4816"] += 1
        if not (c4 or c8 or c16 or c32): d["no481632"] += 1

print("PER_GROUP_SUMMARY_EXT:")
for g, d in by_grp.items():
    print(f"  {g:8s} tot={d['tot']:5d} C4={d['c4']:5d} C8={d['c8']:5d} C16={d['c16']:5d} C32={d['c32']:5d} all_nonpow2={d['np']:5d} max_min_pow2={d['max_min_p2']} no4816={d['no4816']} no481632={d['no481632']}")
EOF
tail -n 2 /root/phase6/taskD_ext_results.txt
date -u
