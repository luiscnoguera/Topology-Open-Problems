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
python3 research/BookTheoremLibrary/catalog.py --chapter 8 --kind book_locator
python3 research/BookTheoremLibrary/catalog.py "P53" --kind result
```

The search is lexical; the compressed JSONL shards and manifest can be consumed programmatically. For each Lean hit first inspect the source location. Supply reviewed rule constants and the exact formal goal to the [Lean search and replay gate](../BridgeLeanSearch.md). Do not promote raw search hits or source-only draft signatures to verified facts.

## Rebuild and provenance

The [manifest](manifest.json) fixes both the origin refs examined and the generated shards. Fetch the repository heads, then invoke `catalog.py --build --pdf /path/to/open2.pdf` for a fresh snapshot. Rebuilding the same snapshot requires the recorded Git refs and the identified draft, not merely a new copy of each moving branch. The tool checks the PDF SHA-256, uses its table of contents and records physical PDF pages separately from printed draft pages. The PDF and theorem prose from it are **not** redistributed. Repository problem IDs are not assumed to be the draft marginal numbering; use the existing [statement crosswalk](../PROGRESS-DENOMINATOR.md).

## Live supplement in the main detector

Starting with this release the same search command also uses the supplement,
without a flag. See [the supplement manifest](supplement.json) for counts,
pinned snapshots, declaration status, and compressed shard digests. Exact
names and types come from Lean's imported Mathlib environment, not a
regular-expression scan of Mathlib source. Source ranges point to the pinned
upstream repository. The subset covers topology, topological/normed analysis,
order, sets, cardinals, logic and dynamics; it does not claim to index the
whole of Mathlib.

- `mathlib_imported_theorem` means a named theorem in the pinned Mathlib
  environment, with its elaborated type and source line. It does not mean the
  declaration was individually replayed or that it applies to a book target.
- `kernel_replayed_local` means the exact project source was recompiled with
  warnings as errors and the exported named declaration's axiom list checked.
  This may cover only a supporting lemma of the written result.
- Other project records retain their original source-only or literature
  status. The [supplemental transfer cards](transfer-supplement.json) list
  explicit hypotheses, conclusions and limits separately. They are searchable
  writing, not proof-engine axioms.

```sh
python3 research/BookTheoremLibrary/catalog.py --kind mathlib 'isCompact image'
python3 research/BookTheoremLibrary/catalog.py --kind kernel_replayed_local 'm460 closure'
python3 research/BookTheoremLibrary/catalog.py --kind transfer_card 'P92 lift limits'
```

The fifty-question runner still issues the same 100 logical searches in the
same order. It batches them into one catalogue process, avoiding re-reading
all the shards 100 times. The JSON shapes and mathematical route accounting
remain the same; lexical matches can change as the corpus grows.

To rebuild the supplement, run [ExportMathlib.lean](ExportMathlib.lean) in
the pinned Mathlib environment, with Lean 4.19.0, then use
`build_supplement.py --mathlib <checkout> --mathlib-export <jsonl>`.
To restore the independently replayed project layer, run
`replay_project.py --out <directory>` against the recorded project refs
with `BRIDGE_LEAN` and `LEAN_PATH` pointing to that environment, and pass
its `verified.json` as `--project-audit`. Mathlib is distributed under
[Apache 2.0](LICENSE-Mathlib); theorem names and types in the generated
shards are derived from the Mathlib contributors' work at the stated
revision, with attribution retained at their source links.

## The project's own statements

The same default search includes exact written statements from the project's
manuscripts and formal declarations from its Lean sources. For only the
written layer:

```sh
python3 research/BookTheoremLibrary/catalog.py --kind project_statement 'P92 compact-source weak character'
python3 research/BookTheoremLibrary/catalog.py --kind project_statement 'm460 occupied support cozero'
python3 research/BookTheoremLibrary/catalog.py --kind project_open_statement 'm460 P92'
```

[The statement manifest](project-statements.json) records the pinned remote
branches, input blob count, record counts and compressed shard digests.
Each record carries the verbatim extracted body (the human-facing search
prints it on one line), the Git source and line span, the source blob and
the relevant problem IDs when identified. [Reviewed source spans](project-statement-spans.json)
preserve the main recent results and scopes, including written
characterizations, archive answers, method obstructions and open premises.
The ordinary Markdown extraction is deliberately conservative: it looks for
explicit statement blocks. It does not assert that every result embedded
in unlabelled prose or every unpublished discovery has been captured.

The `project_archive_summary` entries are author-maintained index summaries,
not replacements for the individual archived statements and proofs.
`project_written_statement` and `project_counterexample_statement` are
source extracts, not new audits or proof endorsements.
`project_reviewed_partial_statement` records a reviewed source span
whose theorem does not settle the entire original problem.
`project_open_statement` is only an unresolved obligation.
A nearby proof marker is navigational. Proofs in Lean remain under the
formal catalogue statuses. No new item is injected as an automatic
search premise.

Rebuild from fetched pinned refs with
`python3 research/BookTheoremLibrary/build_project_statements.py`.

The manifest also records an exact replay of the recent P92 variable-rank,
Baire-incidence and compact-fiber stationarity modules, and the m460
negative-cover and rank modules. Those formal signatures are searchable
with `--kind kernel_replayed_local`. To attach such a replay in a later
build, pass `--formal-replay /path/to/verified.json`; the packer checks each
source blob against its recorded Git revision.

## OpenAI Math: December 12, 2026

The published external research layer comes from the
[pinned December 12 release](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/history.md#december-12-2026).
It includes all 12 new preprints across families 382 (transcendence),
383 (Diophantine problems) and 384 (Dedekind zeta functions).
Each article card records a paraphrased mathematical statement, the official
PDF proof and theorem/page locator, and a scoped list of official Lean
material when the publisher identifies any for that claim. The external layer
does not redistribute the manuscripts or import them as detector axioms.

- \`openai_preprint_claim\`: a statement as reported in an OpenAI preprint.
- \`openai_comparator_statement\`: a linked challenge statement or range, not the Lean proof.
- \`openai_proof_artifact\`: a source declaration linked to the matching
  Comparator configuration by OpenAI's formalization catalogue. An axiom
  allowance in the configuration is not an audit outcome.

The [family comparison notes and article index](OpenAI-December-2026.md)
record coverage limits. Neither these claims nor the external Lean proofs
were independently checked in this project. Source hashes in the
[structured catalogue](openai-dec2026.json.gz) identify retrieved PDFs and
proof files at the pinned revision.

\`\`\`sh
python3 research/BookTheoremLibrary/catalog.py --kind openai_math 'effective abc'
python3 research/BookTheoremLibrary/catalog.py --kind openai_preprint_claim 'Dedekind zeta critical line'
python3 research/BookTheoremLibrary/catalog.py --kind openai_proof_artifact 'Schanuel'
\`\`\`

The external records are available automatically to the existing detector
search. They remain lexical leads, not executable premises. To reproduce
ingestion, run \`build_openai_dec2026.py --cache <directory>\` with Python
and PyYAML. Search uses the checked-in catalogue without a network request.
