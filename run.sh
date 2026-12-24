#!/bin/sh
# Verify everything: sh run.sh   (needs Python 3.8 or later and a C compiler with __int128)
set -eu
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -f "$work/check"; rmdir "$work"' EXIT
${CC:-cc} -std=gnu11 -O2 -o "$work/check" verify/check.c
echo "== Python checker"; python3 -B verify/check.py data
echo "== C checker";      "$work/check" data
echo "== Damaged data";   python3 -B tests/test_tamper.py "$work/check"
echo "== Six tetrahedra"; python3 -B verify/six_tetrahedra.py
echo "ALL CHECKS PASSED"
