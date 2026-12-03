#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0

set -e

passed=0
failed=0

run_test() {
  local name="$1"
  shift

  if "$@"; then
    passed=$((passed + 1))
  else
    local status=$?
    printf '%s: test failed (exit code %d)\n' "$name" "$status" >&2
    failed=$((failed + 1))
  fi
}

executables=$(lake query)
while IFS= read -r exe; do
  [[ -n "$exe" ]] || continue
  run_test "${exe##*/}" lake env "$exe"
done <<< "$executables"

run_test 'day2 --optimized' lake exe day2 --optimized

printf '\nTest summary: %d passed, %d failed\n' "$passed" "$failed"
exit "$((failed > 0))"
