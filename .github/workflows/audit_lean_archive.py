"""Audit Lean sources, compiling repo-local imports before their consumers."""
from collections import defaultdict
from pathlib import Path
import re
import subprocess
import sys

RESEARCH = tuple(Path("research") / (name + ".lean") for name in (
    "P1144TimeSeams", "P1144FixedCells", "P1144EndpointRelations",
    "SIPKPPairClutching",
))
BUILD = Path(".lake/build/lib/lean")
P1004 = Path("solved/P1004/P1004.lean")  # already built and audited separately


def audit_order(sources):
    by_name = defaultdict(list)
    for source in sources:
        by_name[source.stem].append(source)
    visiting, done, imported, order = set(), set(), set(), []

    def visit(source):
        if source in done:
            return
        if source in visiting:
            raise ValueError(f"Cyclic local Lean import at {source}")
        visiting.add(source)
        for line in re.findall(r"^\s*import[ \t]+([^\n]+)", source.read_text(encoding="utf-8"), re.M):
            for module in line.split("--", 1)[0].split():
                providers = by_name.get(module, [])
                if len(providers) > 1:
                    raise ValueError(f"Ambiguous local import {module} in {source}: {providers}")
                if providers:
                    imported.add(providers[0])
                    visit(providers[0])
        visiting.remove(source)
        done.add(source)
        order.append(source)

    for source in sources:
        visit(source)
    return [(source, BUILD / f"{source.stem}.olean" if source in imported else None)
            for source in order if source != P1004]


def main():
    sources = sorted(set(Path("solved").rglob("*.lean")) | set(RESEARCH))
    if P1004 not in sources:
        raise FileNotFoundError(P1004)
    if "--plan" not in sys.argv:
        BUILD.mkdir(parents=True, exist_ok=True)
    for source, output in audit_order(sources):
        print(f"Auditing {source}" + (f" -> {output.name}" if output else ""), flush=True)
        if "--plan" in sys.argv:
            continue
        command = ["lake", "env", "lean", "-DwarningAsError=true"]
        if output:
            command += ["-o", str(output)]
        result = subprocess.run(command + [str(source)], stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, text=True)
        print(result.stdout, end="", flush=True)
        if result.returncode:
            raise SystemExit(result.returncode)
        if re.search(r"sorryAx|declaration uses .sorry.", result.stdout):
            raise SystemExit(f"Unproved declaration in {source}")


if __name__ == "__main__":
    main()
