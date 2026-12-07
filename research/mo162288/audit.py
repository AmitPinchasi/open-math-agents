"""Audit research lemmas; this is not the upstream problem checker."""
import hashlib
import json
from collections import Counter
from pathlib import Path
import re
import sys

allowed = {"propext", "Classical.choice", "Quot.sound"}
log = Path(sys.argv[1]).read_text(encoding="utf-8")
sources = sorted(Path(__file__).parent.glob("*.lean"))
names = []
hashes = {}
for path in sources:
    source = path.read_text(encoding="utf-8")
    hashes[path.name] = hashlib.sha256(source.encode()).hexdigest()
    names.extend(re.findall(r"^#print axioms ([A-Za-z0-9_.]+)$", source, re.M))
if not names:
    raise RuntimeError("No named theorems to audit")
records = []
for full, count in Counter(names).items():
    matches = list(re.finditer(re.escape(full) + r"['\"]? depends on axioms:\s*\[([^]]*)\]", log))
    if len(matches) != count:
        raise RuntimeError(f"Expected {count} axiom reports for {full}, found {len(matches)}")
    all_axioms = set()
    for match in matches:
        axioms = {a.strip() for a in match.group(1).split(",") if a.strip()}
        if not axioms <= allowed:
            raise RuntimeError(f"Unapproved axioms: {full}: {sorted(axioms - allowed)}")
        all_axioms.update(axioms)
    records.append({"theorem": full, "reports_verified": count, "axioms": sorted(all_axioms)})
if "declaration uses 'sorry'" in log or "error:" in log:
    raise RuntimeError("Lean emitted an admission or error")
result = {
    "status": "all compiled declarations passed the axiom audit",
    "exact_target_verified": "OMA.solution" in names,
    "platform_acceptance_verified": False,
    "sources_sha256": hashes,
    "theorems": records,
}
Path(sys.argv[2]).write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps(result, indent=2))
