#!/usr/bin/env python3
"""Secondary proof-reuse screen. Matches are typed proof obligations, never proofs."""
import argparse
import csv
import hashlib
import json
import re
from collections import Counter
from pathlib import Path

import fitz
from draft_index import anchors, contexts

# Operator, object and premise cues are intentionally independent.
# Cues do not establish that a property is a premise rather than a conclusion.
P = {
    "continuum": r"\bcontin(?:uum|ua)\b|dendroid|fans?\b",
    "compact_metric": r"compact metr|metrizable compact|compact metric|Polish compact",
    "compact": r"\bcompact(?:um|a|ness)?\b",
    "homotopy": r"homotop|deformations?|contractib",
    "retraction": r"\bretract(?:ion|s|s? of)?\b",
    "fixed": r"fixed.point|stationary|pointwise|relative|endpoint",
    "selection": r"\bselect(?:ions?|ors?|able)\b|continuous choice",
    "mean": r"\bmeans?\s+(?:on|in)\b|commutat.{0,45}idempoten|idempoten.{0,45}commutat",
    "operation": r"binary operation|commutat|idempoten|means?\s+on",
    "homeomorphism": r"\bhomeomorph|conjuga",
    "surjection": r"maps? onto|surject|quotient imag|continuous imag",
    "orbit": r"\borbits?\b|homogene|transitiv",
    "cardinality": r"\b(?:two|three|four|exactly|finite|\d+)\b",
    "hyperspace": r"hyper.spaces?|vietoris|subcontinua",
    "marked_hyperspace": r"\bK\s*\(|C\s*\(\s*p\s*,\s*X|subcontinua.{0,55}contain",
    "graph": r"\bgraphs?\b|\btriod\b|\barcs?\b",
    "ck": r"\bc\s*[_({]?\s*k\s*[( -]|compact.open",
    "stratification": r"stratifi",
    "polish": r"polish|complet(?:e|ely) metr|separable metr",
    "product": r"\b(?:products?|productiv\w*|squares?|subproducts?)\b",
    "complement": r"complement|\\\s*[A-Z]|λ.space|lambda.space",
    "countability": r"\bcountabl|\bfinite\b",
    "connected": r"\bconnected\b|path.connected|continuum",
    "locally_compact": r"locally compact",
    "paracompact": r"paracompact",
    "sigma_compact": r"sigma.compact|σ.compact|σ.compactum",
    "functional_embedding": r"\b[CU]\s*(?:[∗*ω^]\s*)?[- ]embed|extension of (?:real|bounded|continuous)|extend.{0,65}continuous",
    "majorant": r"\bmajorant|dominat|\bU\s*(?:[ω^∞]\s*)?[- ]embed",
    "separable": r"\bseparable\b|second.countable",
}
REGEX = {key: re.compile(val,re.I) for key,val in P.items()}
# A required group is disjunctive; different groups are conjunctive.
# "want" lists additional cues useful for ranking; absence produces an explicit check.
RECIPES = (
    ("table-relative","m1061",("continuum|compact_metric","homotopy|retraction"),
     ("compact_metric","retraction","fixed"),
     "Recover a continuous map from finite assignments with one modulus.",
     "Use product with a time interval, endpoint constraints and, when required, stationary rows.",
     "Construct feasible tables at arbitrarily fine levels with one modulus; fixed-point or obstruction conclusions need a separate argument."),
    ("table-operation","m1061",("continuum|compact_metric","mean"),
     ("compact_metric","mean"),
     "Recover a continuous map from finite assignments with one modulus.",
     "Use a binary domain and impose the operation identities only when requested.",
     "Produce feasible tables with uniform control; justify passage to the limit of each identity (especially nested terms)."),
    ("table-selection","m1061",("continuum|compact_metric","selection","hyperspace"),
     ("compact_metric",),
     "Recover a continuous map with closed incidence constraints.",
     "Use hyperspace inputs and a selector value in the prescribed compact set.",
     "Prove closed incidence and construct compatible finite selections with one modulus."),
    ("table-orbit","m1061",("continuum|compact_metric","orbit","homeomorphism|cardinality"),
     ("homeomorphism","compact_metric","cardinality"),
     "Recover a homeomorphism using controls in both directions and a dense image.",
     "Prescribe the marked images or orbit representatives required by the question.",
     "Supply finite bijective approximation controls; proving distinct orbits also needs an invariant excluding unwanted maps."),
    ("table-map","m1061",("continuum|compact_metric","homeomorphism","surjection|compact_metric"),
     ("compact_metric","surjection"),
     "Recover maps with two-sided continuity controls and density.",
     "Keep only the comparison and density constraints appropriate to the requested map.",
     "Check compact metric scope, construct the finite realizations, and transport any exact equivariance or other side condition."),
    ("polish-product","m1567",("ck","stratification","product"),
     ("countability","polish"),
     "Use the published equivalence between Ck-stratifiability and Polishness on separable metrizable domains.",
     "Substitute the requested product of domains.",
     "Confirm allowed product size and both directions of the scope transfer; construct a complete compatible metric."),
    ("polish-complement","m1567",("ck","stratification","complement"),
     ("polish","compact_metric"),
     "Use the published equivalence between Ck-stratifiability and Polishness on separable metrizable domains.",
     "Substitute the complement or other specified subdomain.",
     "Prove or refute Polishness under the exact hypotheses (for subsets of a Polish ambient space, check the G-delta criterion)."),
    ("polish-direct","m1567",("ck","stratification","polish"),
     ("separable",),
     "Use the published equivalence between Ck-stratifiability and Polishness on separable metrizable domains.",
     "Select the implication asked for, without changing its quantifiers.",
     "Check separable metrizable scope and the published direction against the exact question."),
    ("marked-point","m622",("continuum","marked_hyperspace","homeomorphism"),
     ("graph","hyperspace"),
     "Recover a marked point using the family of subcontinua that contain it.",
     "Identify the marked hyperspace and the comparison continuum intrinsically.",
     "Establish compactness and demonstrate that the proposed homeomorphism identifies the right families; a Hausdorff bound is not enough on its own."),
    ("compact-escape","m1585",("surjection","locally_compact","paracompact|sigma_compact|connected"),
     ("connected","paracompact","sigma_compact"),
     "Force sigma-compactness of the source and pass it through a continuous surjection.",
     "Replace the source class and the proposed target by those of the book.",
     "Prove sigma-compactness for that source class and construct a target satisfying all book hypotheses that is not sigma-compact."),
    ("cylinder-extension","m117",("functional_embedding","product"),
     ("majorant","countability"),
     "Extend finite-coordinate approximations under a continuous error majorant.",
     "Select the target function class and the product cardinality required by the original question.",
     "Derive the majorant and finite-stage extensions from the given embedding hypotheses; neither is implicit."),
)

SECTION = re.compile(r"\b\d+\.\s+(?:Introduction|Some |Further |Function spaces|Stratifiable function spaces|References|Open problems|Related|Overview)\b", re.I)
NEXT = re.compile(r"(?<!\w)(?:Question|Problem|Conjecture|Theorem|Lemma|Proposition|Corollary|Remark|Definition)\s+\d",re.I)
HEADER = re.compile(r"(?:Question|Problem|Conjecture)\s+\d+(?:\.\d+)?(?:\([a-z0-9]+\))?\.?\s*",re.I)
COMMENT = re.compile(r"(?<=[?])\s*(?:(?:It|We|The authors?|Recently|Note|Recall|However|Given|Here|In \[)\b)",re.I)
def question_window(s):
    # Keep successive interrogatives until obvious expository prose, not just the first clause.
    start = HEADER.match(s)
    lo = start.end() if start else 0
    tails = [m.start() for p in (SECTION,NEXT,COMMENT) if (m:=p.search(s,lo))]
    inline = s[lo:min(tails,default=len(s))].strip()
    if "?" in inline:
        inline=inline[:inline.rfind("?")+1]
    return inline

def matches(s):
    cues={k for k,p in REGEX.items() if p.search(s)}
    out=[]
    for rid,seed,required,want,kernel,slot,gap in RECIPES:
        if not all(cues.intersection(group.split("|")) for group in required):
            continue
        given=[k for k in want if k in cues]
        missing=[k for k in want if k not in cues]
        out.append(dict(recipe=rid,seed=seed,score=3*len(required)+2*len(given)-len(missing),
                        cues=sorted(cues),extra_cues=given,checks=missing,kernel=kernel,
                        substitution=slot,proof_obligation=gap))
    return sorted(out,key=lambda row:(-row["score"],row["recipe"]))

def ledger(path):
    with path.open(encoding="utf-8-sig",newline="") as f:
        rows=list(csv.DictReader(f,delimiter="\t"))
    ids=[int(r["draft_marginal"][1:]) for r in rows]
    if len(ids)!=len(set(ids)) or any(i<1 or i>1613 for i in ids):
        raise ValueError(f"Duplicate or invalid marginal IDs: {path.name}")
    return ids,rows

def write_tsv(path,keys,rows):
    with path.open("w",encoding="utf-8",newline="") as f:
        w=csv.DictWriter(f,fieldnames=keys,delimiter="\t",extrasaction="ignore")
        w.writeheader(); w.writerows(rows)

def screen(pdf,inventory,resolutions,out):
    ids,inv=ledger(inventory); done,_=ledger(resolutions)
    excluded=set(done); current=set(ids)-excluded
    absent=set(range(1,1614))-(current|excluded)
    if absent:
        raise ValueError(f"{len(absent)} IDs absent from both inventory and ledger; refresh the inputs")
    with fitz.open(pdf) as doc:
        found,_=anchors(doc); ctx,_=contexts(doc,found)
    coverage=[]; leads=[]; groups={}
    for i,row in sorted(zip(ids,inv)):
        if i not in current: continue
        a=found.get(i); local=question_window(ctx.get(i,"")); entries=[]
        if not a or not local:
            state="missing_anchor_or_context"
        elif str(a[0])!=row["pdf_page"]:
            state="locator_mismatch"
        elif a[2]!=a[3]:
            # Never multiply one grouped question window into several verified applications.
            state="shared_anchor_manual_split"
            key=(a[0],a[2],a[3])
            if key not in groups:
                groups[key]=(matches(local),[],row["locator"])
            groups[key][1].append(f"m{i}")
        else:
            entries=matches(local)
            state="screen_match" if entries else "no_recipe_match"
            for m in entries:
                leads.append(dict(marginal=f"m{i}",chapter=row["chapter"],pdf_page=a[0],
                    locator=row["locator"],**m))
        coverage.append(dict(marginal=f"m{i}",chapter=row["chapter"],pdf_page=row["pdf_page"],
                locator=row["locator"],status=state,candidates=len(entries),
                top_recipe=entries[0]["recipe"] if entries else ""))
    assert len(coverage)==len(current)
    out.mkdir(parents=True,exist_ok=True)
    leads.sort(key=lambda x:(-x["score"],int(x["marginal"][1:]),x["recipe"]))
    write_tsv(out/"coverage.tsv",("marginal","chapter","pdf_page","locator","status","candidates","top_recipe"),coverage)
    keys=("marginal","chapter","pdf_page","locator","recipe","seed","score","extra_cues","checks","kernel","substitution","proof_obligation")
    write_tsv(out/"leads.tsv",keys,({**m,"checks":";".join(m["checks"]),"extra_cues":";".join(m["extra_cues"])} for m in leads))
    group_rows=[]
    for (page,lo,hi),(options,marginals,locator) in sorted(groups.items()):
        for m in options:
            group_rows.append(dict(anchor=f"m{lo}–m{hi}",pending=";".join(marginals),pdf_page=page,
                locator=locator,recipe=m["recipe"],seed=m["seed"],substitution=m["substitution"],
                proof_obligation="Split and verify each original subquestion before reuse. "+m["proof_obligation"]))
    write_tsv(out/"shared-anchor-leads.tsv",("anchor","pending","pdf_page","locator","recipe","seed",
              "substitution","proof_obligation"),group_rows)
    summary=dict(pdf_sha256=hashlib.sha256(pdf.read_bytes()).hexdigest(),
                 pending=len(current),rows_written=len(coverage),resolved_excluded=len(excluded),
                 removed_stale_entries=len(set(ids)&excluded),draft_anchors=len(found),recipes=len(RECIPES),
                 status=dict(Counter(x["status"] for x in coverage)),lead_rows=len(leads),
                 shared_anchor_groups_checked=len(groups),
                 shared_anchor_groups_with_leads=sum(bool(options) for options,_,_ in groups.values()),
                 shared_anchor_lead_rows=len(group_rows),
                 by_recipe=dict(Counter(x["recipe"] for x in leads)))
    (out/"summary.json").write_text(json.dumps(summary,indent=2,sort_keys=True)+"\n",encoding="utf-8")
    return summary

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("pdf",type=Path); p.add_argument("inventory",type=Path); p.add_argument("ledger",type=Path); p.add_argument("output",type=Path)
    a=p.parse_args(); print(json.dumps(screen(a.pdf,a.inventory,a.ledger,a.output),indent=2,sort_keys=True))

if __name__=="__main__":
    main()
