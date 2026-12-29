#!/usr/bin/env python3
"""Print a Lean file with proof bodies elided (for statement review)."""
import re, sys
src = open(sys.argv[1]).read().split("\n")
out, skipping = [], False
decl = re.compile(r"^(@\[.*\]\s*)?(private |protected |noncomputable )*(theorem|lemma|def|abbrev|structure|instance|inductive|class|/--|/-!|end |namespace|open|variable|section)")
for line in src:
    if decl.match(line):
        skipping = False
    if skipping:
        continue
    if re.search(r":= by\s*$", line) and re.match(r"^(theorem|lemma|private theorem|private lemma)", next((l for l in reversed(out) if re.match(r"^\S", l)), "")) or (line.rstrip().endswith(":= by") and any(re.match(r"^(private )?(theorem|lemma)", l) for l in out[-12:])):
        out.append(line.replace(":= by", ":= …"))
        skipping = True
        continue
    out.append(line)
print("\n".join(l for l in out if l.strip() or True))
