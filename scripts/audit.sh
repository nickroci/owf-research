#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

echo "== forbidden constructs and resource overrides =="
# `axiom` is matched only as a declaration keyword (the word occurs in prose: "an axiom of True₀").
if grep -RInE '^[[:space:]]*(private |protected |noncomputable )*axiom[[:space:]]|\b(admit|unsafe|implemented_by|native_decide)\b|set_option (maxHeartbeats|maxRecDepth)' \
    OwfProvability OwfProvability.lean; then
  echo "ERROR: forbidden construct or resource override found"; exit 1
fi

echo "== opaque, @[extern], @[csimp] (outside comments) =="
# Checked on the code with comments and docstrings blanked out (line numbers kept), so prose that
# mentions these words is allowed. Also catches `attribute [csimp] foo` and combined attribute lists.
if ! python3 - <<'PY'
import glob, re, sys
pat = re.compile(r'\bopaque\b|(@|\battribute\s*)\[[^\]]*\b(extern|csimp)\b')
bad = False
files = sorted(glob.glob('OwfProvability/**/*.lean', recursive=True)) + ['OwfProvability.lean']
for f in files:
    s = open(f, encoding='utf-8').read()
    s = re.sub(r'/-.*?-/', lambda m: re.sub(r'[^\n]', ' ', m.group(0)), s, flags=re.S)
    s = re.sub(r'--[^\n]*', ' ', s)
    for i, line in enumerate(s.split('\n'), 1):
        if pat.search(line):
            print(f"{f}:{i}: {line.strip()}")
            bad = True
sys.exit(1 if bad else 0)
PY
then
  echo "ERROR: opaque, @[extern] or @[csimp] found in code"; exit 1
fi

echo "== imports and suppressions =="
if grep -RInE '^import Mathlib$|#nolint|set_option linter\.' OwfProvability --include='*.lean'; then
  echo "ERROR: broad import or linter suppression found"; exit 1
fi

echo "== sorry register =="
# Count every `sorry` token outside comments and docstrings (catches `by sorry` and inline uses).
code=$(python3 - <<'PY'
import glob, re
n = 0
for f in glob.glob('OwfProvability/**/*.lean', recursive=True):
    s = open(f, encoding='utf-8').read()
    s = re.sub(r'/-.*?-/', ' ', s, flags=re.S)
    s = re.sub(r'--[^\n]*', ' ', s)
    n += len(re.findall(r'\bsorry\b', s))
print(n)
PY
)
reg=$(grep -cE '^\| S[0-9.]+ \|' SORRIES.md || true)
echo "sorry in code: $code; entries in SORRIES.md: $reg"
if [ "$code" != "$reg" ]; then
  echo "ERROR: sorry count does not match SORRIES.md"; exit 1
fi
echo "audit OK"
