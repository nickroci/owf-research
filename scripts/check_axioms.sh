#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
# Prints the axioms of the main declarations.
# Gate: set STRICT=1 to fail on anything beyond propext, Classical.choice, Quot.sound.
THEOREMS=(
  OwfProvability.invAvgUnprovable_iff_ioStrongOWF
  OwfProvability.ioOWFExists_iff_invAvgUnprovable
  OwfProvability.invAvgUnprovable_of_ioStrongOWF
  OwfProvability.invAvg_provable_of_not_ioStrongOWF
  OwfProvability.invAvg_provable_of_worstCaseInverter
  OwfProvability.trueZero_proves_aea_of_witness
  OwfProvability.trueZero_sound
  OwfProvability.trueZero_proves_aea_of_kpt
  OwfProvability.adversary_inhabited
  OwfProvability.not_ioStrongOWF_id
  OwfProvability.not_invAvgUnprovable_id
  OwfProvability.invAvg_sound
  OwfProvability.Syn.one_le_k
  OwfProvability.zeroSlack_admissible
  OwfProvability.foolsAt_id
  OwfProvability.not_foolsAt_seedZero
  OwfProvability.exists_universalForOWF
  OwfProvability.circuit_of_fp₂_pred
  OwfProvability.uniform_circuits
  OwfProvability.uniform_circuits_of_fp
)
tmp="$(mktemp -d)"; trap 'rm -rf "$tmp"' EXIT
{ echo "import OwfProvability"; for t in "${THEOREMS[@]}"; do echo "#print axioms $t"; done; } > "$tmp/A.lean"
# A missing name is an elaboration error: lean exits non-zero, and `set -e` would otherwise stop at
# the assignment without printing anything.
if ! out="$(lake env lean "$tmp/A.lean" 2>&1)"; then
  echo "$out"
  echo "ERROR: lean failed on the axiom check (missing or misspelled declaration?)"; exit 1
fi
echo "$out"
# Every listed name must produce exactly one axioms report.
got="$(echo "$out" | grep -cE "depends on axioms:|does not depend on any axioms" || true)"
if [ "$got" != "${#THEOREMS[@]}" ]; then
  echo "ERROR: expected ${#THEOREMS[@]} axiom reports, got $got"; exit 1
fi
if [ "${STRICT:-0}" = 1 ]; then
  bad="$(echo "$out" | tr '\n' ' ' | grep -o "depends on axioms: \[[^]]*\]" | sed 's/.*\[//; s/\]//' \
    | tr ',' '\n' | tr -d ' ' | grep -v -x -E 'propext|Classical\.choice|Quot\.sound' || true)"
  if [ -n "$bad" ]; then echo "ERROR: non-standard axioms: $bad"; exit 1; fi
fi
