#!/usr/bin/env bash
# The port against the pinned upstream, item by item (docs/ghost-log/snow/port-audit.md).
set -euo pipefail
cd "$(dirname "$0")/../.."
scripts/fetch_snow.sh
python3 scripts/snow/port_diff.py third_party/snow/src "$@"
