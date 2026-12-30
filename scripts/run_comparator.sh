#!/usr/bin/env bash
# Run Lean's comparator on the flagship challenge, then the statement map.
# Challenge modules use `sorry` and are not part of `lake build`.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"

if ! command -v bwrap >/dev/null 2>&1; then
  echo "bwrap is missing; falling back to the lake-env statement check" >&2
  exec "$ROOT/scripts/check_statements.sh"
fi

set +e
python3 - <<'PY'
import subprocess, time, resource
start = time.time()
p = subprocess.run(["lake", "comparator", "--config", "Reference/comparator.json"])
elapsed = time.time() - start
rss = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
print(f"comparator_status={p.returncode}")
print(f"elapsed_sec={elapsed:.2f}")
print(f"max_rss_kb={rss}")
raise SystemExit(p.returncode)
PY
STATUS=$?
set -e

"$ROOT/scripts/check_statements.sh"
exit "$STATUS"
