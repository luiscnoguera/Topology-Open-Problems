# Closure pass f — Polish group and compact-recovery leads

Initial main c9b5954f7a12fcdcddbc4f10c2eb00a924bb025a; concurrent successor 7e4a05cf24290a935c22fd39f6ce5a9491ff8d87 verified before integration. Prior pass e added five external answers independently, retained here. P25 remains paused; no reopening of the exhausted routes.

## External answer
- [m1031](../solved/m1031/README.md): affirmative, Ding (2012), Theorem 3.4 in arXiv:1109.2283. The Polish open mapping theorem gives precisely the topological factor groups requested. No Lean reconstruction.

## Further tested directions — not counted
- m1592 (Ch.68 Q12): Sakai, *Mizokami and Lin's conjecture on sigma-CF* pseudo-bases*, Topology Appl. 157 (2010), 152–156, DOI 10.1016/j.topol.2009.04.038, explicitly announces the conjecture is true in its abstract. The accessible rendering drops mathematical symbols and the full theorem/number was not retrieved. Strong bibliographic lead, leave out of ledger until exact hypotheses and theorem can be checked.
- m1580: the 2012 An–Tuyen paper treats separable metric sources, not the unrestricted question. Luo's 2005 Example 6.1 excludes sequence-covering pi-presentations but one must still establish a quotient pi-presentation for the same example; no such bridge established.
- m1591: transferring a countable k-network along an open compact map is immediate if the map is compact-covering (the finite compact test pulls back); neither openness nor compact fibres alone have been shown here to supply a compact lift in an arbitrary aleph-zero source. The alternate sequence test uses metrizability of compact subsets of the target (countable network), but requires an infinite subsequence with lifts lying in one compact source subset. This is the unresolved recovery obligation, not a counterexample.
- m1593: compact-finite trace intersections for open families are open in a k-space by the compact closed-set test of P1012. For quasi-base families, ambient interior is not determined by the relative trace. Missing bridge: obtain a sigma-CF open base or a counterexample to metrizability without assuming the stronger k' condition. The two obvious transfers (interiors, and taking intersections of local quasi-neighbourhoods) do not establish that bridge.

Book PDF text checked; screenshot requests for its pages were unavailable in this pass. Ding's preprint theorem page was rendered and checked. No new project closure or Lean audit claimed. Ledger after integration: 49 project, 46 external, 1518 not classified.
