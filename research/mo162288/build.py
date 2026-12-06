"""Compile the local research modules in import order, preserving every diagnostic."""
from graphlib import TopologicalSorter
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
