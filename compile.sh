#!/usr/bin/env bash
set -euo pipefail

rsync -ac --delete --include='*/' --include='*.v' --exclude='*' src/ _build/src/
cd _build
if [ ! -f Makefile ] || [ ! -f Makefile.conf ] || [ _CoqProject -nt Makefile ]; then
  coq_makefile -f _CoqProject -o Makefile
fi
make