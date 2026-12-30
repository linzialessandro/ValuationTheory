#!/usr/bin/env bash
# Build the reference map and sanity modules, then elaborate them.
# A fresh checkout has no Reference oleans, so the build step is required.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"
lake build Reference.Map Reference.Sanity
lake env lean --root=. Reference/Map.lean
lake env lean --root=. Reference/Sanity.lean
echo "statement map and sanity lemmas elaborated"
