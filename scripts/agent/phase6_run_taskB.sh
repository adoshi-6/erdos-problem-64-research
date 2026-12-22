#!/bin/bash
set -e
SRC_DIR=$(pwd)
mkdir -p /root/phase6
cp "$SRC_DIR/phase6_sfe_checker.c" /root/phase6/
cp "$SRC_DIR/phase6_taskB_sfe.g" /root/phase6/
cd /root/phase6

echo "=== Extracting Burkhart arXiv:2611.05060 LaTeX source ==="
mkdir -p /root/phase6/burkhart_src
curl -sL "https://arxiv.org/e-print/2611.05060" -o /root/phase6/burkhart_src/src.tar.gz || true
cd /root/phase6/burkhart_src
tar -xzf src.tar.gz 2>/dev/null || gunzip -c src.tar.gz > main.tex 2>/dev/null || true
ls -la /root/phase6/burkhart_src/
cd /root/phase6

echo "=== Compiling phase6_sfe_checker ==="
gcc -O3 -Wall -Wextra -o phase6_sfe_checker phase6_sfe_checker.c

echo "=== Task B1: Abelian-by-C2 groups of order <= 200 ==="
date -u
timeout 10800 bash -c 'gap -q --quitonbreak -m 2G -c "MODE:=\"AB_BY_C2\"; Read(\"phase6_taskB_sfe.g\");" 2> /root/phase6/taskB1_meta.txt | ./phase6_sfe_checker > /root/phase6/taskB1_results.txt'
echo "TASKB1_EXIT=$?"
cat /root/phase6/taskB1_meta.txt
echo "--- Graphs WITHOUT SFE (Abelian-by-C2 <= 200) ---"
grep "SFE=0" /root/phase6/taskB1_results.txt || echo "NONE"
tail -n 2 /root/phase6/taskB1_results.txt

echo ""
echo "=== Task B2: Phase 5 Census (Classes 2, 3, 4, 5) ==="
date -u
timeout 10800 bash -c 'gap -q --quitonbreak -m 2G -c "MODE:=\"PHASE5_ALL\"; Read(\"phase6_taskB_sfe.g\");" 2> /root/phase6/taskB2_meta.txt | ./phase6_sfe_checker > /root/phase6/taskB2_results.txt'
echo "TASKB2_EXIT=$?"
cat /root/phase6/taskB2_meta.txt
echo "--- Graphs WITHOUT SFE (Phase 5 Classes 2-5) ---"
grep "SFE=0" /root/phase6/taskB2_results.txt || echo "NONE"
tail -n 2 /root/phase6/taskB2_results.txt
date -u
