# m1008 — One-parameter subgroups near the identity of Iso(U_1)

**Our solution — negative in ZFC, written credited adaptation.** Negative in ZFC (written proof): arbitrarily small uniform isometries of the Urysohn sphere have no m-th root for any integer m>=2, by a bounded-displacement orbit amalgam preserving an intrinsically recognizable integer shift.

Chapter 44, Pestov Question 10, [original draft p.449](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=449). [Full proof](../../research/ProofToolsCommon/ROUND-15.md) · [Finite regression](../../research/ProofToolsCommon/round15_checks.mjs).

The construction combines the displacement preservation of Round 14 with Melleray's marked-orbit amalgam (2008, Theorem 5.3), adding horizontal edges of length r to retain uniform smallness without destroying the asymptotic orbit marker. This proves the neighborhood statement, not merely the previously known global nondivisibility m1004. All mathematical steps are written; no new Lean audit, no historical priority claim. Independent review of this new adaptation remains welcome.
