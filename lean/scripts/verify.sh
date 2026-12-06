#!/bin/sh
# Author: Anon. One serialized, bounded build followed by the complete audit.
set -eu
cd "$(dirname "$0")/.."
mkdir -p reports
timeout 180 lake build MertensRH AxiomsAudit > reports/build.log 2>&1
python3 scripts/audit.py
