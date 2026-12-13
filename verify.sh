#!/usr/bin/env bash
# Run after fetching the pinned Mathlib cache. See README.md for the two toolchains.
set -euo pipefail
cd -- "$(dirname -- "$0")"
exec python3 -IB audit/verify.py "$@"
