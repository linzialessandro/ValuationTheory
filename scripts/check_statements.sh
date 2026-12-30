#!/usr/bin/env bash
# Elaborate the reference map and sanity lemmas. Used when comparator cannot
# run, and as a cross-check that challenge statements match the library.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"
lake env lean --root=. Reference/Map.lean
lake env lean --root=. Reference/Sanity.lean
echo "statement map and sanity lemmas elaborated"
