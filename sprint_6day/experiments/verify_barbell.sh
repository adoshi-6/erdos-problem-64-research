#!/usr/bin/env bash
set -e
export PATH="/root/.elan/bin:$PATH"
mkdir -p /root/barbell_check
cp /mnt/c/Users/owner/AbelianVoltageDyadicBarbell.lean /root/barbell_check/AbelianVoltageDyadicBarbell.lean
cd /root/barbell_check
echo "=== Compiling AbelianVoltageDyadicBarbell.lean ==="
lean -o AbelianVoltageDyadicBarbell.olean AbelianVoltageDyadicBarbell.lean
echo "BARBELL_LEAN_EXIT=$?"
echo "=== Running lean4checker --fresh on AbelianVoltageDyadicBarbell ==="
LEAN_PATH="/root/barbell_check:$(lean --print-libdir)" /root/lean4checker/.lake/build/bin/lean4checker --fresh AbelianVoltageDyadicBarbell
echo "BARBELL_CHECKER_EXIT=$?"
