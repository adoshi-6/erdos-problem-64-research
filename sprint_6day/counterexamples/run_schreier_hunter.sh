#!/bin/bash
set -e
SRC_DIR=$(pwd)
mkdir -p /root/sprint_6day/schreier
cp "$SRC_DIR/schreier_checker.c" /root/sprint_6day/schreier/
cp "$SRC_DIR/schreier_hunter.g" /root/sprint_6day/schreier/
cd /root/sprint_6day/schreier

gcc -O3 -Wall -Wextra -o schreier_checker schreier_checker.c
date -u
timeout 7200 bash -c 'gap -q --quitonbreak -m 2G schreier_hunter.g 2> schreier_meta.txt | ./schreier_checker > schreier_results.txt'
echo "SCHREIER_EXIT=$?"
cat schreier_meta.txt
echo "=== NO4816 / COUNTEREXAMPLE HITS ==="
grep -E "^(NO4816_HIT|COUNTEREXAMPLE|  PROBE)" schreier_results.txt | head -n 40 || echo "NONE"
tail -n 3 schreier_results.txt
date -u
