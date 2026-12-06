"""Audit the conditional research lemmas; this is not the upstream problem checker."""
import hashlib
import json
from pathlib import Path
import re
import sys

names = [
    "pairwise_eq_of_weighted_sum_le",
    "signFlip_distance_nondecreasing",
    "cross_orthogonal_of_expansion_certificate",
    "sum_inner_pos",
]
allowed = {"propext", "Classical.choice", "Quot.sound"}
log = Path(sys.argv[1]).read_text()
source = Path(__file__).with_name("SignFlipCore.lean").read_text()
records = []
for name in names:
    full = f"MO162288Research.{name}"
    match = re.search(re.escape(full) + r"['\"]? depends on axioms:\s*\[([^]]*)\]", log)
    if not match:
        raise RuntimeError(f"Missing axiom report: {full}")
    axioms = {a.strip() for a in match.group(1).split(",") if a.strip()}
    if not axioms <= allowed:
        raise RuntimeError(f"Unapproved axioms: {full}: {sorted(axioms - allowed)}")
    records.append({"theorem": full, "axioms": sorted(axioms)})
if "declaration uses 'sorry'" in log or "error:" in log:
    raise RuntimeError("Lean emitted an admission or error")
result = {
    "status": "verified conditional research certificate",
    "full_problem_solved": False,
    "missing_dependency": "Existence of positive expansion weights for an arbitrary polytope",
    "source_sha256": hashlib.sha256(source.encode()).hexdigest(),
    "theorems": records,
}
Path(sys.argv[2]).write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps(result, indent=2))
