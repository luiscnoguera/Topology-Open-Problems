#!/usr/bin/env python3
"""Induce a one-slot proof schema from annotated solved examples, then screen it."""
import argparse
import csv
from collections import Counter
from itertools import combinations
import json
from pathlib import Path

from screen import ledger, screen, write_tsv


def term(raw):
    if (not isinstance(raw, list) or len(raw) < 2
            or not all(isinstance(x, str) and x and not x.startswith("?") for x in raw[:2])):
        raise ValueError("Expected [sort, constructor, ...children]")
    return (*raw[:2], *(term(child) for child in raw[2:]))


def induce(a, b):
    """Typed least general generalization; repeated ordered disagreements share a slot."""
    slots = {}

    def visit(x, y):
        if x[0] != y[0]:
            raise ValueError("Incompatible sorts")
        if x == y:
            return x
        if x[1] == y[1] and len(x) == len(y) and all(
            p[0] == q[0] for p, q in zip(x[2:], y[2:])
        ):
            return (*x[:2], *(visit(p, q) for p, q in zip(x[2:], y[2:])))
        key = (x, y)
        if key not in slots:
            slots[key] = (x[0], f"?{len(slots)+1}")
        return slots[key]

    pattern = visit(a, b)
    return pattern, tuple(slots.values())


def instantiate(pattern, target):
    bindings = {}

    def visit(p, t):
        if p[0] != t[0]:
            return False
        if p[1].startswith("?"):
            return bindings.setdefault(p[1], t) == t
        return p[1] == t[1] and len(p) == len(t) and all(
            visit(x, y) for x, y in zip(p[2:], t[2:])
        )

    return bindings if visit(pattern, target) else None


def families(models, allowed_slot_sorts):
    out = {}
    for (i, a), (j, b) in combinations(sorted(models.items()), 2):
        try:
            pattern, slots = induce(a, b)
        except ValueError:
            continue
        if (pattern[1].startswith("?") or len(slots) != 1
                or slots[0][0] not in allowed_slot_sorts):
            continue
        out.setdefault(pattern, []).append((i, j))
    return out


def analyse(spec, pending, resolved, baseline):
    pending = {m: row for m, row in pending.items() if m not in resolved}
    models = {row["id"]: term(row["term"]) for row in spec["seeds"] if row["id"] in resolved}
    index = families(models, set(spec["allowed_slot_sorts"]))
    summary = []
    hits = []
    heldout = []
    for n, (pattern, pairs) in enumerate(sorted(index.items()), 1):
        fid = f"I{n:03}"
        seeds = {m for pair in pairs for m in pair}
        covered = set()
        for row in spec["examples"]:
            marginal = row["id"]
            if marginal in seeds:
                continue
            binding = instantiate(pattern, term(row["term"]))
            if binding is None:
                continue
            if marginal in resolved and row.get("control"):
                heldout.append({"family": fid, "marginal": marginal, "role": "known_positive"})
                continue
            if marginal not in pending:
                continue
            covered.add(marginal)
            hits.append(dict(family=fid, marginal=marginal, locator=pending[marginal]["locator"],
                             parameter=next(iter(binding.values()))[1],
                             baseline_hits=baseline[marginal],
                             wrapper=row["wrapper"], direction=row["direction"],
                             obligation=row["obligation"], status="conditional_reduction"))
        summary.append(dict(id=fid, pattern=pattern, seed_pairs=pairs, pending=sorted(covered)))
    routed = {r["marginal"] for r in hits}
    encoded = {r["id"] for r in spec["examples"]}
    coverage = [dict(marginal=m, baseline_hits=baseline[m],
                     status=("structured_fit" if m in routed else
                             "typed_no_fit" if m in encoded else
                             "awaiting_annotation" if baseline[m] else
                             "not_structurally_encoded"))
                for m in sorted(pending, key=lambda s: int(s[1:]))]
    return hits, summary, heldout, coverage


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    for k in ("pdf", "inventory", "ledger", "output"):
        ap.add_argument(k, type=Path)
    ap.add_argument("--annotations", type=Path, default=Path(__file__).with_name("invariant-cases.json"))
    a = ap.parse_args()
    out = a.output
    baseline_summary = screen(a.pdf, a.inventory, a.ledger, out / "keyword-screen")
    _, inv = ledger(a.inventory)
    _, records = ledger(a.ledger)
    resolved = {r["draft_marginal"] for r in records}
    pending = {r["draft_marginal"]: r for r in inv if r["draft_marginal"] not in resolved}
    with (out / "keyword-screen" / "leads.tsv").open(encoding="utf-8") as f:
        baseline = Counter(r["marginal"] for r in csv.DictReader(f, delimiter="\t"))
    spec = json.loads(a.annotations.read_text(encoding="utf-8"))
    hits, schemas, controls, coverage = analyse(spec, pending, resolved, baseline)
    write_tsv(out / "invariant-leads.tsv", ("family", "marginal", "locator", "parameter", "baseline_hits",
              "wrapper", "direction", "obligation", "status"), hits)
    write_tsv(out / "invariant-coverage.tsv", ("marginal", "baseline_hits", "status"), coverage)
    result = dict(draft_sha256=baseline_summary["pdf_sha256"], pending=len(pending),
                  typed_pending=sum(r["status"] in {"typed_no_fit", "structured_fit"} for r in coverage),
                  statuses=dict(Counter(r["status"] for r in coverage)), families=schemas,
                  resolved_controls=controls, new_resolutions=0)
    body = json.dumps(result, indent=2, ensure_ascii=False) + "\n"
    (out / "invariants.json").write_text(body, encoding="utf-8")
    print(body, end="")


if __name__ == "__main__":
    main()
