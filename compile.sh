#!/usr/bin/env bash
set -euo pipefail

rsync -ac --delete --include='*/' --include='*.v' --exclude='*' src/ _build/src/
cd _build
make