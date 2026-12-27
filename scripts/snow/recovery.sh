#!/usr/bin/env bash
# Recovery-path witnesses on unmodified snow, independent of the Verus port.
set -euo pipefail
cd "$(dirname "$0")/../.."
export CARGO_TARGET_DIR=${CARGO_TARGET_DIR:-$PWD/scripts/snow/target}
scripts/fetch_snow.sh
cargo +1.100.1 run --locked --manifest-path scripts/snow/Cargo.toml --bin recovery
