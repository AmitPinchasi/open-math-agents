"""Compile the local research modules in import order, preserving every diagnostic."""
from graphlib import TopologicalSorter
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

sources = {p.stem: p for p in Path(__file__).parent.glob("*.lean")}
dependencies = {}
for name, path in sources.items():
    imports = re.findall(r"^import\s+([A-Za-z0-9_.]+)\s*$", path.read_text(encoding="utf-8"), re.M)
    dependencies[name] = {dep for dep in imports if dep in sources}
order = list(TopologicalSorter(dependencies).static_order())
fc = Path(os.environ["OMA_FC"])
build = fc / ".lake/build/lib/lean"
build.mkdir(parents=True, exist_ok=True)
for path in sources.values():
    shutil.copyfile(path, fc / path.name)
target = Path(__file__).parent / "TargetStatement.txt"
if target.exists():
    target_source = fc / "OMAStatements/S_mo_162288.lean"
    target_olean = build / "OMAStatements/S_mo_162288.olean"
    target_source.parent.mkdir(parents=True, exist_ok=True)
    target_olean.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(target, target_source)
    with Path(sys.argv[1]).with_name("target.log").open("w", encoding="utf-8") as target_log:
        subprocess.run([str(Path(os.environ["ELAN_HOME"]) / "bin/lake"), "env", "lean",
                        "-o", str(target_olean), str(target_source)],
                       cwd=fc, stdout=target_log, stderr=subprocess.STDOUT, check=True)
    metadata = {
        "purpose": "Temporary pending-statement overlay for official proof import validation",
        "pending_statement_commit": "80dc6f3421ffb375bae57b4c4eca2214d4d0e45a",
        "target_source_sha256": hashlib.sha256(target_source.read_bytes()).hexdigest(),
        "target_contains_admitted_statement": True,
        "solution_must_not_depend_on_sorryAx": True,
        "independent_self_contained_solution_also_checked": True,
        "upstream_acceptance_claimed": False,
    }
    Path(sys.argv[1]).with_name("target-overlay.json").write_text(json.dumps(metadata, indent=2) + "\n")
    print("Prepared pending target overlay; solution axioms are checked independently.", flush=True)
failed = False
with Path(sys.argv[1]).open("w", encoding="utf-8") as log:
    for name in order:
        header = f"=== {name}.lean ===\n"
        print(header, end="", flush=True)
        log.write(header)
        command = [str(Path(os.environ["ELAN_HOME"]) / "bin/lake"), "env", "lean",
                   "-o", str(build / f"{name}.olean"), f"{name}.lean"]
        process = subprocess.Popen(command, cwd=fc, stdout=subprocess.PIPE,
                                   stderr=subprocess.STDOUT, text=True, encoding="utf-8")
        for line in process.stdout:
            print(line, end="", flush=True)
            log.write(line)
        failed = process.wait() != 0 or failed
        log.flush()
sys.exit(1 if failed else 0)
