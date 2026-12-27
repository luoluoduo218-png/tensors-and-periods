#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

lean --version
lean --version | grep -F 'version 4.19.0,' >/dev/null
lake --version

case "${1:-}" in
  --fetch)
    # The native cache executable may not load on a recent macOS.
    # Interpret the same pinned mathlib program using the Lean binary.
    MATHLIB_NO_CACHE_ON_UPDATE=1 lake build Cache.Main
    modules=$(awk '$1=="import" && $2 ~ /^Mathlib\./ {print $2}' ATG/*.lean | LC_ALL=C sort -u)
    # shellcheck disable=SC2086
    lake env lean --run .lake/packages/mathlib/Cache/Main.lean get $modules
    ;;
  "") ;;
  *) echo "Usage: bash verify.sh [--fetch]" >&2; exit 2 ;;
esac

if grep -nE '(^|[^[:alnum:]_])(sorry|admit|sorryAx|axiom|native_decide|unsafe|implemented_by|extern)([^[:alnum:]_]|$)' ATG.lean ATG/*.lean; then
  echo 'Unreviewed declaration or proof shortcut' >&2
  exit 1
fi
for f in ATG/*.lean; do
  name=${f#ATG/}
  grep -Fx "import ATG.${name%.lean}" ATG.lean >/dev/null || { echo "Missing import $f" >&2; exit 1; }
done
awk '/^(@\[.*\] )?(theorem|lemma) /{n++} END {print n,"explicit theorem/lemma statements"}' ATG/*.lean
lake build
lake env lean -t0 Audit.lean
