#!/bin/bash
set -e
export PATH=/root/.elan/bin:/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin
cd /root/lean4checker
sed -n '30,60p' Main.lean
