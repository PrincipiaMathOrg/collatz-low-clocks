#!/bin/bash
# Print the main theorems' axioms and fail unless every one is among propext, Classical.choice, Quot.sound.
set -euo pipefail
out=$(lake env lean Axioms.lean 2>&1)
echo "$out"
python3 - "$out" <<'EOF'
import re, sys
out = sys.argv[1]
std = {"propext", "Classical.choice", "Quot.sound"}
flat = out.replace("\n", " ")
found = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", flat)
none = re.findall(r"'([^']+)' does not depend on any axioms", flat)
names = re.findall(r"#print axioms (\S+)", open("Axioms.lean", encoding="utf-8").read())
if len(found) + len(none) < len(names):
    sys.exit(f"axiom report incomplete: {len(found) + len(none)} of {len(names)} theorems")
bad = [(n, a) for n, a in found if set(x.strip() for x in a.split(",") if x.strip()) - std]
if bad:
    sys.exit("non-standard axioms: " + "; ".join(f"{n}: {a}" for n, a in bad))
print(f"axioms ok: {len(found)} theorems, standard axioms only")
EOF
