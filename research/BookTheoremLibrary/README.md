# Book Theorem Library

Searchable sources for the bridge detector, from *Open Problems in Topology II* and the associated repository. See [the index manifest](manifest.json), [reviewed transfer cards](bridge-cards.json), and [matched Lean audit evidence](audit-evidence.json).

| Layer | Coverage | How to use it |
|---|---:|---|
| Lean declaration entries | 2,711 across 80 branch tips, including different source signatures of a declaration | Retrieve a signature and its exact revision/location. Of these entries, 65 match an inspected kernel-audit report and its exact source blob; the rest are discovery leads. |
| Repository result entries | 52 | The project's README distinguishes project results, results from the literature, and partials; those labels are preserved. |
| Written proof-related headings | 36 | Navigate into the proof or counterexample. Headings may include proposed results and are not evidence on their own. |
| Draft chapter and result locators | 70 chapters, 247 numbered theorem/lemma/proposition/corollary heading matches | Look up the original theorem and hypotheses in the supplied 760-page draft. These are locators, not transferred statements or claims of exhaustive recovery. |
| Curated transfer contracts | 13 | Use the explicit input, output, proof link and limit to decide whether a bridge applies. These are human-readable contracts, not new axioms or automatically executable Lean rules. |

An indexed item is not necessarily a theorem proved at the book's generality. The Lean index preserves the source signature, which can depend on outer variables, notation and definitions in that file. The extractor is lexical, not a substitute for Lean; it will miss some unsupported declarations and can include revised or overlapping versions. A theorem name in a book chapter does not by itself label that chapter's open problems solved. Published theorems and project transfers are kept distinct.

## Use it

Run from the repository (Python 3, no dependencies to search):

```sh
python3 research/BookTheoremLibrary/catalog.py "closure network"
python3 research/BookTheoremLibrary/catalog.py "quotientWeakBase" --kind kernel_audit_matched
python3 research/BookTheoremLibrary/catalog.py --chapter 16 --kind book_locator
python3 research/BookTheoremLibrary/catalog.py "P53" --kind result
```

The search is lexical; the compressed JSONL shards and manifest can be consumed programmatically. For each Lean hit first inspect the source location. Supply reviewed rule constants and the exact formal goal to the [Lean search and replay gate](../BridgeLeanSearch.md). Do not promote raw search hits or source-only draft signatures to verified facts.

## Rebuild and provenance

The [manifest](manifest.json) fixes both the origin refs examined and the generated shards. Fetch the repository heads, then invoke `catalog.py --build --pdf /path/to/open2.pdf` for a fresh snapshot. Rebuilding the same snapshot requires the recorded Git refs and the identified draft, not merely a new copy of each moving branch. The tool checks the PDF SHA-256, uses its table of contents and records physical PDF pages separately from printed draft pages. The PDF and theorem prose from it are **not** redistributed. Repository problem IDs are not assumed to be the draft marginal numbering; use the existing [statement crosswalk](../PROGRESS-DENOMINATOR.md).
