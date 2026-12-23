#!/bin/bash
set -e
mkdir -p /root/phase9/ducoffe /root/phase9/carr

echo "=== Fetching arXiv:2609.28594 (Ducoffe-Dumitru) ==="
curl -sL "https://arxiv.org/e-print/2609.28594" -o /root/phase9/ducoffe/src.tar.gz || true
cd /root/phase9/ducoffe
tar -xzf src.tar.gz 2>/dev/null || gunzip -c src.tar.gz > main.tex 2>/dev/null || true
ls -lh /root/phase9/ducoffe/

echo "=== Fetching arXiv:2605.22844 (Carr) ==="
curl -sL "https://arxiv.org/e-print/2605.22844" -o /root/phase9/carr/src.tar.gz || true
cd /root/phase9/carr
tar -xzf src.tar.gz 2>/dev/null || gunzip -c src.tar.gz > main.tex 2>/dev/null || true
ls -lh /root/phase9/carr/

echo "=== Searching Ducoffe-Dumitru for Lemma 2.1, pentagon, C_5, 2^k+1 ==="
grep -rn -i -E "lemma|2\^|pentagon|5-cycle|C_5|contract" /root/phase9/ducoffe/*.tex 2>/dev/null | head -n 60 || true

echo "=== Searching Carr for pentagon, C_5, 2^k+1 ==="
grep -rn -i -E "pentagon|5-cycle|C_5|2\^k\s*\+\s*1|2\^.*1" /root/phase9/carr/*.tex 2>/dev/null | head -n 40 || true

echo "=== Searching Burkhart for pentagon, C_5, 2^k+1 ==="
grep -rn -i -E "pentagon|5-cycle|C_5|2\^k\s*\+\s*1" /root/phase6/burkhart_src/*.tex 2>/dev/null | head -n 30 || true
