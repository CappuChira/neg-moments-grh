#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
for s in verify_0*.py; do
  echo "=== Running $s ==="
  python3 -B "$s"
done
echo "ALL 9 VERIFICATION SCRIPTS PASSED."
