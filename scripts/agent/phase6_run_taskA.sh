#!/bin/bash
set -e
SRC_DIR=$(pwd)
mkdir -p /root/phase6
cp "$SRC_DIR/phase6_taskA_engel.g" /root/phase6/
cd /root/phase6

echo "=== Running Phase 6 Task A: Engel-Word Simplicity Census ==="
date -u
timeout 21600 gap -q --quitonbreak -m 2G phase6_taskA_engel.g
echo "TASKA_EXIT=$?"
date -u

echo "=== Fetching Burkhart arXiv:2611.05060 for Task C audit ==="
curl -sL "https://arxiv.org/pdf/2611.05060" -o /root/phase6/burkhart_2611_05060.pdf || true
ls -lh /root/phase6/burkhart_2611_05060.pdf || true
which pdftotext || true
if which pdftotext >/dev/null 2>&1; then
  pdftotext /root/phase6/burkhart_2611_05060.pdf /root/phase6/burkhart.txt || true
  grep -n -i -C 3 "Lemma 1.2" /root/phase6/burkhart.txt | head -n 40 || true
fi
