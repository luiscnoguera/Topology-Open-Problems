#!/usr/bin/env python3
"""Extract successful explicit bridge terms; replay with only Mathlib.
No output is a certificate until replay and axiom checks pass."""
import json,pathlib,re,subprocess,sys
report=json.loads(pathlib.Path(sys.argv[1]).read_text())
source=pathlib.Path(sys.argv[2]).read_text()
out=pathlib.Path(sys.argv[3])
log=report["stdout"]+"\n"+report["stderr"]
names=["compactConvergentSequence","finiteEventualIntersection"]
blocks=[]
replayed=[]
for match in re.finditer(r"Try this: exact\s+([\s\S]*?)\n'([A-Za-z]+)' (?:depends on axioms: (\[[^\n]*\])|does not depend on any axioms)",log):
    term,name,axioms=match.groups()
    if name not in names or "sorryAx" in (axioms or ""): continue
    if "error:" in term or "Try this:" in term or re.search(r"\b(?:sorry|admit|bridge_discover|bridge_search|bridge_frontier)\b",term): continue
    header=re.search(r"theorem "+name+r"\s[\s\S]*? := by\n",source).group(0)
    blocks.append(header+"  exact "+term.replace("\n","\n  ")+"\n#print axioms "+name)
    replayed.append(name)
out.write_text("import Mathlib\nopen Set Filter Topology\n\n"+"\n\n".join(blocks)+"\n")
if not replayed:
    print("No explicit successful term found; detector abstention, not a certificate.")
    sys.exit(1)
p=subprocess.run(["lake","env","lean","-DwarningAsError=true",str(out.resolve())],capture_output=True,text=True)
print(p.stdout+p.stderr)
assert p.returncode==0
for name in replayed:
    m=re.search("'"+name+r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",p.stdout)
    assert m and set((m.group(1) or "").replace(","," ").split()) <= {"propext","Classical.choice","Quot.sound"},name
print("Independent detector replays:", ", ".join(replayed))
print(out.read_text())
