#!/bin/sh
# The one place this repository's checks are defined. The commit hook and CI call it.
# Usage: ./scripts/check.sh [--fast]    --fast skips the tests.
set -eu
cd "$(dirname "$0")/.."

# zig: .
(
    git ls-files -z '*.zig' '*.zon' | xargs -0 zig fmt --check
    zig build
)

if [ "${1:-}" = "--fast" ]; then
    exit 0
fi

# zig: .
(
    out=$(mktemp)
    status=0
    zig build test -Doptimize=ReleaseFast --summary all >"$out" 2>&1 || status=$?
    cat "$out"
    [ "$status" -eq 0 ] || exit "$status"
    # The tool exits 0 when it finds no tests, so a suite can disappear silently.
    grep -Eq '[1-9][0-9]*/[0-9]+ tests passed' "$out" || { echo "check: no test ran" >&2; exit 1; }
    rm -f "$out"
)
