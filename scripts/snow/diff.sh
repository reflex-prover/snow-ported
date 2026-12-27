#!/usr/bin/env bash
set -euo pipefail
source "$(dirname "$0")/reflex.sh"
cd "$CASE"
scripts/fetch_snow.sh
: "${VERUS_BIN:?Set VERUS_BIN to the Verus release binary}"
vdir=$(dirname "$(realpath "$VERUS_BIN")")
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
(cd "$REFLEX" && "$VERUS_BIN" --cfg vstd_hash_wf --crate-name=snow_port --crate-type=rlib --compile \
    "$CASE_REL/src/snow_harness.rs" -o "$out/libsnow_port.rlib")
cargo +1.100.1 rustc --locked --manifest-path scripts/snow/Cargo.toml --bin diff -- \
    -L "dependency=$vdir" --extern "snow_port=$out/libsnow_port.rlib" --extern "vstd=$vdir/libvstd.rlib"
"${CARGO_TARGET_DIR:-scripts/snow/target}/debug/diff"
