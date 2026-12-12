# Progress denominator and statement crosswalk

The bar covers every **numbered marginal item** in the supplied complete August 2006 prepublication of *Open Problems in Topology II*, edited by Elliott Pearl, for the 2007 volume. It is not a claim that all separately worded questions in every edition have marginal numbers, or that every remaining item is open.

## Reproducible count

The supplied file has 760 PDF pages. Its SHA-256 is `317ea9d39aa8df4b40f2cc7189eb03352627840e31afce17f028b68889d4a02d`. The PDF itself is not redistributed here. Running `pdftotext -layout` and extracting the integer tags ending in a question mark, with inclusive expansion of dash ranges, yields every marginal number from 1 through 1613. The last tag is at printed draft p. 739 (PDF page 749), chapter 70, Problem 7. Among the layout checks, 281–284? is attached to surrounding text and 732? follows punctuation without a space, so split-on-whitespace extraction alone is insufficient. A simple extraction check is:

```python
import re
from pathlib import Path

s = Path("draft-layout.txt").read_text()
tag = r"(\d{1,4})(?:[–-](\d{1,4}))?\?"
ids = {i for a, b in re.findall(tag, s)
       for i in range(int(a), int(b or a) + 1) if 1 <= i <= 1613}
assert ids == set(range(1, 1614))
```

The reduced classification below is based on the repository solution indexes, not a completed literature audit of all 70 chapters. The remainder is labelled **not yet classified as resolved here**, never simply unsolved. Project transfers are counted in the project column only, preserving published attribution. The chapter 49 results Q5.3 and Q5.5 stay in the project index but are not in these percentages, because neither has a marginal number in the supplied copy. The four clauses of the repository's grouped P1011 each have a marginal number in this source and therefore count as four numbered items for this bar only.

## Resolutions recorded for numbered items

| Category | Repository identifier → marginal number in the supplied draft | Count |
|---|---|---:|
| Project, including transfers | P18 → 17; P19 → 18; P20 → 19; P23 → 22; P26 → 25; P27 → 26; P29 → 28; P31 → 30; P35 → 34; P49 → 48; P53 → 52; P54 → 53; P55 → 54; P56 → 55; P57 → 56; P62 → 61; P63 → 62; P72 → 71; P73 → 72; P82 → 82; P83 → 83; P1004 → 1396; P1011 → 1403/1404/1405/1406; P1012 → 1410 | 27 |
| External, without project duplicates | P10 → 9; P11 → 10; P12 → 11; P13 → 12; P14 → 13; P15 → 14; P16 → 15; P17 → 16; P22 → 21; P30 → 29; P32 → 31; P52 → 51; P64 → 63; P65 → 64; P66 → 65; P67 → 66; Malykhin → 420; P995 → 970; P1002 → 1394; P1003 → 1395; P1006 → 1398; P1007 → 1399; P1009 → 1401 | 23 |
| Not yet classified as resolved here | All remaining numbered items | 1563 |

Identifiers are matched by statement, not by number alone. For example, the Lviv product bound indexed in the repository as P1004 is chapter 60, Q1.4, marginal 1396 in this copy. The dimension-preserving equivariant-completion question answered by [van Mill](https://doi.org/10.1007/s00605-008-0024-8) and indexed as P995 corresponds to chapter 43, Q2.10, marginal 970 in this copy. The supplied copy's marginal 995 is a different question. Published conditional or independence results are recorded with their scope in the [external index](../solved/previous/README.md).

The two real-harmonic fan answers match the second and third clauses of chapter 3, Q13 (draft marginals 71 and 72). The associated P70 sufficient-condition note is not counted here.

P82 and P83 are the first two questions in printed chapter 4, p. 24, with matching draft marginals 82 and 83. Each contributes one project resolution.
