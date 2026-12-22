#!/bin/bash
export PATH=/root/.elan/bin:/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin
echo "=== Compiling HeisenbergTau2.lean ==="
lean HeisenbergTau2.lean
echo "LEAN_EXIT=$?"
echo "=== Checking lean4checker tags / compatibility ==="
git ls-remote --tags https://github.com/leanprover/lean4checker.git | tail -n 10 || true
echo "=== Trying to build lean4checker with v4.37.0-rc2 ==="
cd /root/lean4checker
echo "leanprover/lean4:v4.37.0-rc2" > lean-toolchain
lake build lean4checker 2>&1 | tail -n 30
echo "CHECKER_BUILD_EXIT=$?"
