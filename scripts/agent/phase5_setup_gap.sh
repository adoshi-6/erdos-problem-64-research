#!/bin/bash
export PATH=/root/.elan/bin:/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin
echo "=== Compiling HeisenbergTau2.lean ==="
lean HeisenbergTau2.lean
echo "LEAN_EXIT=$?"
echo "=== Installing GAP and gap-smallgrp ==="
DEBIAN_FRONTEND=noninteractive apt-get update -qq
DEBIAN_FRONTEND=noninteractive apt-get install -y -qq gap gap-smallgrp
echo "=== Checking GAP ==="
gap -q -c 'Print("GAP OK: SmallGroup(27,3) class=", NilpotencyClassOfGroup(SmallGroup(27,3)), "\n"); QuitGap();'
echo "=== Checking Lean / Lake / Checker tools ==="
which lean lake elan || true
lean --version || true
ls -la /root/.elan/toolchains/ || true
