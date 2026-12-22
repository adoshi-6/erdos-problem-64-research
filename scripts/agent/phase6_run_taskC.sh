#!/bin/bash
set -e
SRC_DIR=$(pwd)
mkdir -p /root/phase6
cp "$SRC_DIR/phase6_taskC_lifting.g" /root/phase6/
cd /root/phase6

echo "=== Running Phase 6 Task C: Even-Order SFE Lifting Audit ==="
date -u
timeout 36000 bash -c 'gap -q --quitonbreak -m 2G phase6_taskC_lifting.g 2> /root/phase6/taskC_meta.txt | ./phase6_sfe_checker > /root/phase6/taskC_results.txt'
echo "TASKC_EXIT=$?"
cat /root/phase6/taskC_meta.txt

python3 - <<'EOF'
cov = {}
triples = []
with open("/root/phase6/taskC_results.txt") as f:
    for line in f:
        if not line.startswith("SFE_RESULT "):
            continue
        parts = line.strip().split()
        tag = parts[1]
        n = int(parts[2].split("=")[1])
        deg = int(parts[3].split("=")[1])
        meta = parts[4]
        sfe = int(parts[5].split("=")[1])
        if tag.startswith("COV__"):
            key = tag[len("COV__"):]
            cov[key] = (n, deg, meta, sfe)
        elif tag.startswith("QUOT__"):
            rest = tag[len("QUOT__"):]
            key, a_part = rest.rsplit("__A", 1)
            triples.append((key, a_part, n, deg, meta, sfe))

stats = {
    "total": 0, "q_sfe": 0, "lift_ok": 0, "lift_fail": 0,
    "col0_q_sfe": 0, "col0_fail": 0,
    "col1_q_sfe": 0, "col1_fail": 0,
    "d45_total": 0, "d45_q_sfe": 0, "d45_fail": 0,
}
fails = []
for key, a_part, qn, qdeg, qmeta, qsfe in triples:
    cn, cdeg, cmeta, csfe = cov[key]
    col = 1 if "_col1_" in qmeta else 0
    d45 = 1 if "_d45_1" in qmeta else 0
    stats["total"] += 1
    if d45: stats["d45_total"] += 1
    if qsfe > 0:
        stats["q_sfe"] += 1
        if col == 0: stats["col0_q_sfe"] += 1
        else: stats["col1_q_sfe"] += 1
        if d45: stats["d45_q_sfe"] += 1
        if csfe > 0:
            stats["lift_ok"] += 1
        else:
            stats["lift_fail"] += 1
            if col == 0: stats["col0_fail"] += 1
            else: stats["col1_fail"] += 1
            if d45: stats["d45_fail"] += 1
            fails.append((key, a_part, cn, qn, qdeg, qmeta, qsfe, csfe))

print("LIFTING_STATS:", stats)
print(f"LIFTING_FAILURES: {len(fails)}")
for row in fails[:50]:
    print("  FAIL:", row)
EOF
date -u
