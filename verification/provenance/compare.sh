#!/usr/bin/env bash
# Compare two built export environments. The second project contains this script.
set -euo pipefail
if [[ $# != 3 ]]; then
  echo 'usage: bash verification/provenance/compare.sh READABLE_PROJECT RELEASE_PROJECT EMPTY_WORK_DIR' >&2
  exit 2
fi
scripts=$(cd "$(dirname "$0")" && pwd)
old=$(cd "$1" && pwd)
new=$(cd "$2" && pwd)
mkdir -p "$3"
work=$(cd "$3" && pwd)
for p in "$old/lean-toolchain" "$new/lean-toolchain" "$old/.lake/build/lib/lean/Main.olean" "$new/.lake/build/lib/lean/GRH.olean"; do test -f "$p"; done
cmp "$old/lean-toolchain" "$new/lean-toolchain"
cmp "$old/lake-manifest.json" "$new/lake-manifest.json" || python3 - "$old" "$new" <<'PY'
import json, sys
from pathlib import Path
a,b=[json.loads((Path(p)/'lake-manifest.json').read_text())['packages'] for p in sys.argv[1:]]
assert {(p['name'],p.get('rev')) for p in a}=={(p['name'],p.get('rev')) for p in b}
PY
cd "$new"
export ELAN_TOOLCHAIN
ELAN_TOOLCHAIN=$(cat lean-toolchain)
# The imported project namespaces resolve only in the supplied original/release tree.
# LEAN_PATH contains pinned external dependencies; no project olean directory is shared.
export LEAN_PATH
LEAN_PATH=$(python3 -c 'from pathlib import Path;import os;print(os.pathsep.join(str(p.resolve()) for p in sorted(Path(".lake/packages").glob("*/.lake/build/lib/lean"))))')
lean -c "$work/CompareBodies.c" "$scripts/CompareBodies.lean"
leanc -O3 -o "$work/compare" "$work/CompareBodies.c"
"$work/compare" "$(lean --print-prefix)" "$old/.lake/build/lib/lean" "$new/.lake/build/lib/lean" "$work" "$scripts/../correspondence/modules.tsv"
python3 "$scripts/summarize.py" "$work" "$work/upstream-comparison.json"
