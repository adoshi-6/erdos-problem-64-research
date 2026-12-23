#!/bin/bash
set -e
SRC_DIR=$(pwd)
mkdir -p /root/phase8
cp "$SRC_DIR/phase8_exp1_h1a.py" /root/phase8/
cp "$SRC_DIR/phase8_exp2_constructions.c" /root/phase8/
cd /root/phase8

echo "=== Experiment 1: Direction 1 (Odd-Cycle-Plus-One H1a/H1b on Markstrom n=24) ==="
python3 -u phase8_exp1_h1a.py

echo ""
echo "=== Experiment 2: Direction 8 (Construction-Directed Search: GP, LCF2, LCF4, Voltage Lifts) ==="
gcc -O3 -Wall -Wextra -o phase8_exp2_constructions phase8_exp2_constructions.c
date -u
./phase8_exp2_constructions
date -u
