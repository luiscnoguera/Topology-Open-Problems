# Problem registry — initial literature audit

Audit date: 2026-12-09. Source: [Pearl, Open Problems in Topology II (2007)](https://www.sciencedirect.com/book/9780444522085/open-problems-in-topology-ii). Descriptions are short original paraphrases, not transcriptions. IDs beginning P are book-wide numbers where verified. Chapter-qualified labels are local registry IDs, not asserted book numbers.

| ID | Book location | Problem in brief | Status | Evidence |
|---|---|---|---|---|
| P995 | Book-wide number confirmed by solution paper; chapter locator to be checked | Equivariant compactifications of the rationals: uniqueness versus dimension constraints | SOLVED-ZFC (negative) | [van Mill, 2009](https://doi.org/10.1007/s00605-008-0024-8) |
| P1002 | Ch. 60, Lviv seminar | Realize every countable ordinal as a transfinite asymptotic dimension | SOLVED-ZFC (positive) | [Wu, Zhu, Radul, 2022](https://doi.org/10.1016/j.topol.2022.108135) |
| P1003 | Ch. 60, Lviv seminar | Product preservation of asymptotic property C | SOLVED-ZFC (positive) | [Bell, Nagórko, 2018, Thm 1.1](https://doi.org/10.2140/agt.2018.18.221) |
| C23-MALYKHIN | Ch. 23, metrization of Fréchet groups | Existence of a separable nonmetrizable Fréchet–Urysohn topological group | INDEPENDENT-ZFC | [Hrušák, Ramos-García, 2014](https://doi.org/10.1016/j.aim.2014.05.009); [2022 confirmation](https://www.cambridge.org/core/journals/forum-of-mathematics-sigma/article/invariant-ideal-axiom/2476CB7A112975F78C2CB2355600D2C0) |
| C10-D / C13-Q1 | Ch. 10, local Problem 14; Ch. 13, Question 1 (hereditary variant) | Whether regular Lindelöf (respectively regular hereditarily Lindelöf) spaces are D-spaces | PRELIMINARY-CONDITIONAL | [Tsaban, 2026-09-07](https://arxiv.org/abs/2609.08039), diamond principle; author explicitly requests independent checking |
| C18-EFIMOV | Ch. 18; Ch. 10 local Problem 1 | Existence in ZFC of an Efimov compactum | OPEN-IN-REVIEWED-LITERATURE; conditional examples known | [Hart, ch. 18](https://www.sciencedirect.com/science/article/pii/B9780444522085500181); [2025–26 seminar](https://piotrkoszmider.github.io/seminar/) |
| P1004 | Ch. 60, Lviv seminar | Uniform countable ordinal bound for product trasdim when both factors have trasdim at most a prescribed countable ordinal | INTERNAL-FORMAL-PROOF-VERIFIED (affirmative); LITERATURE-STATUS-UNVERIFIED | [Original chapter](https://www.academia.edu/79534214/Problems_from_the_Lviv_topological_seminar); [archived proof and Lean](solved/P1004/README.md); [main CI](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48366703183); awaiting independent review and prior-art assessment |

| LVIV-NAGATA | Lviv chapter version labels 1006; Higes–Mitra cite 1400 | Proper coarse-equivalent metric satisfying Nagata N2_n | EXTERNAL-PREPRINT-PROOF-LOCATED; NUMBERING-AND-FORMALIZATION-PENDING | [Higes–Mitra 2008](https://arxiv.org/abs/0812.1641); [properness supplement and extraction](research/lviv-nagata-crosswalk.md) |

The P995 number and negative resolution are established by the original research article, but the book chapter needs direct confirmation. The D-space numbering follows Tsaban's reference to the published chapter; some earlier survey drafts use different local numbering.

## Status rules

SOLVED-ZFC: a published theorem or counterexample matches the problem. INDEPENDENT-ZFC: both sides have relative-consistency evidence; not a proof of either side in ZFC. CONDITIONAL: proof under an extra axiom only. PRELIMINARY: announcement or preprint with a material verification caveat. OPEN-IN-REVIEWED-LITERATURE: a dated credible source reports the question remains open; not a guarantee no later solution exists. STATUS-UNVERIFIED: no conclusion yet. CANDIDATE-PROOF: a local mathematical argument is available but has not yet passed independent or formal verification; the literature status may remain unknown. INTERNAL-PROOF-CANDIDATE: a written repository argument has been supplied but has not been independently verified and is not counted as an established solution. INTERNAL-FORMAL-PROOF-VERIFIED: an explicit theorem and its proof have passed Lean, with the mathematical statement crosswalk documented; independent review and priority research remain separate. Lean verification is recorded independently of literature status.

## Coverage

This first pass does not audit all 70 chapters. Parts 2 and 9 are represented by selected research leads, alongside P995 and related topological algebra results; the other parts remain to be reviewed. No total count of open or solved problems in the whole book is asserted. See the [publisher's chapter index](https://shop.elsevier.com/books/open-problems-in-topology-ii/pearl/978-0-444-52208-5) and the [audit protocol](literature/REFERENCES.md).
