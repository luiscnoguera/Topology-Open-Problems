# Rapid global screening, not mathematical proof coverage
Source: authorized local PDF (August 2006 draft, 760 pages, SHA256 317ea9d39aa8df4b40f2cc7189eb03352627840e31afce17f028b68889d4a02d). Use the actual pending inventory, not final-edition numbers. Main pin c8248c34. No PDF or raw question text committed here.

## Reproduce
From the repository root, run the following with the user's copy of the PDF:
```sh
python -m pip install pymupdf scikit-learn numpy
python research/common-lemma-queue/rapid-screen/rapid_screen.py /path/to/open2.pdf research/pending-inventory/remaining.tsv ./screen
python research/common-lemma-queue/rapid-screen/focused_leads.py /path/to/open2.pdf research/pending-inventory/remaining.tsv ./screen/focused-cross-leads.tsv
```

Observed local run: 1612 unique anchors (only m732 missed, already resolved), all 1394 pending anchors located; zero duplicates, no empty local contexts. The ordered ID/chapter/page checksum was independently compared against the actual inventory and matched (FNV-1a 32-bit 7a7d9d6d). 263 pending marginal IDs share range anchors; split and verify each before using. 51 contexts have no keyword tags. 2578 cross-chapter lexical pairs at first cutoff; 997 single-anchor interrogative contexts eligible for second ranking, 423 focused pairs involving 352 unique pending IDs. Scores are not mathematical confidence and do not establish equivalent statements. They may include commentary or mathematical notation extraction errors. Range groups, untagged rows, and discarded pairs are NOT excluded from research. A separate manual audit is mandatory before any CL assignment.

[priority-index.tsv](priority-index.tsv) records all 1394 anchor locations, focused-priority membership, and current mathematical read status. [verified-cross.tsv](verified-cross.tsv) records exact-question comparisons. [Cross-family reasoning](../RAPID-SCREEN-TRANSFERS.md) includes duplicate questions, conditional transfers and rejected lexical false positives. The detailed generated TSVs and both scripts were supplied separately as an archive in the chat; regenerate them from this source if needed.

37 additional previously unread marginal questions were cross-checked. The master map now has 273 sequential-read and 41 cross-read rows = 314, and 1080 not yet read mathematically. No change to the original 29 direct conditional CL routes or assembly status. CL-009 narrowed in place; CL-007 assigned elsewhere; CL-008 retired. Next sequential m370 remains, with focused priority list used for transverse discovery.
