#!/bin/sh
# Build all Lean libraries and audit the axioms of every declaration in AxiomAudit.lean.
# Usage: lean/check.sh
set -eu
cd "$(dirname "$0")"
[ -d .lake/toolchain/bin ] && export PATH="$PWD/.lake/toolchain/bin:$PATH"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
nice -n 19 lake build
out=$(nice -n 19 lake env lean AxiomAudit.lean)
echo "$out"
# Lean wraps long axiom lists over several lines; join continuation lines (those not
# starting with a quote) onto the declaration line before parsing.
joined=$(echo "$out" | awk '/^'"'"'/ { if (l != "") print l; l = $0; next } { l = l " " $0 } END { if (l != "") print l }')
fail=0
for name in $(sed -n 's/^#print axioms //p' AxiomAudit.lean); do
  line=$(echo "$joined" | grep -F "'$name' " | head -n 1)
  if [ -z "$line" ]; then echo "missing audit output for $name" >&2; fail=1; continue; fi
  case "$line" in *"does not depend on any axioms"*) continue ;; esac
  extra=$(echo "$line" | sed 's/.*depends on axioms: \[//; s/\]$//' | tr ',' '\n' \
    | sed 's/^ *//; s/ *$//' | grep -v -x -E 'propext|Classical.choice|Quot.sound' || true)
  if [ -n "$extra" ]; then echo "$name uses unexpected axioms: $extra" >&2; fail=1; fi
done
if [ "$fail" -ne 0 ]; then echo "AXIOM AUDIT FAILED" >&2; exit 1; fi
seen=$(grep -c '^#print axioms' AxiomAudit.lean || true)
echo "AXIOM AUDIT OK ($seen declarations; only propext, Classical.choice, Quot.sound)"
