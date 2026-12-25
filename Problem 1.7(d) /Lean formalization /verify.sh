#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
for tool in git lean lake; do
  if ! command -v "$tool" >/dev/null 2>&1; then
    printf 'Missing %s. Follow the setup in README.md, then reopen Terminal.\n' "$tool" >&2
    exit 1
  fi
done
exec lean -DwarningAsError=true --run -- Verify.lean "$@"
