# Efimov: exact trace reduction and a countermodel

Status: all thirteen theorem audits passed [Lean CI run 48370464854](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48370464854) at commit 3200bd444eda9fb7739bb71d2d3abc53e9c4be84, with no sorryAx. No ZFC solution claimed. Target restricted to infinite compact Hausdorff spaces with a clopen basis. The Boolean algebra and ultrafilter approach is classical; see Hart's chapter https://www.sciencedirect.com/science/article/pii/B9780444522085500181 and Dow/Pichardo-Mendoza https://www.sciencedirect.com/science/article/pii/S0166864113003672. Splitting-number context: https://doi.org/10.1016/j.apal.2021.103043.

## Exact bridge

For any sequence s:N->X, mathlib's Ultrafilter.extend s is the continuous extension from the discrete naturals to the compact Hausdorff space of ultrafilters (the beta N model). For a clopen U, its extension value at b belongs to U iff s^{-1}(U) belongs to b. This follows because b.map s converges to the extension value, and both U and its complement are open.

If all subsets of N are traces, distinct ultrafilters are separated by a trace and hence their extension values differ. Conversely an injective extension sends the disjoint compact basic clopens indexed by A and its complement to disjoint compact, thus closed, subsets. They contain the corresponding subranges, so their closures are disjoint. Compact clopen separation produces a clopen whose trace is A. Any continuous injection of beta N is determined by its restriction to the dense principal ultrafilters, so the existence of a beta N copy is equivalent to existence of one full-trace sequence. A continuous injection from a compact space to a Hausdorff space is an embedding.

Combining with no_split_iff_converges: the zero-dimensional Efimov target is an infinite compact Hausdorff space with a clopen basis such that every injective sequence has a splitting clopen and no sequence has full traces. This is a reduction, not a proof of existence. It does not assert a reduction of arbitrary Efimov compacta to zero dimension.

## Failed extraction: finite obstruction tree

For any disjoint finite index sets I,J and any injective sequence in a compact Hausdorff space with clopen basis, the images s[I], s[J] are disjoint closed sets; compact clopen separation realizes the finite pattern. Hence all finite patterns are always feasible. A rank of failed finite patterns, in the direct style of P1004, cannot distinguish full traces from merely finite realizability.

A purely combinatorial countermodel is the Boolean algebra of sets A of naturals whose membership agrees on each pair (2n,2n+1) except for finitely many n. It contains all finite sets and is closed under complement and union. It omits the set of all even numbers, but its restriction to the even subsequence realizes every subset S of N by taking A={m: floor(m/2) in S}. Thus properness of one trace algebra is not preserved by passing to subsequences and cannot exclude beta N copies. This is not an Efimov example.

## Next mathematical obligation

Work with infinite subsets and their restrictions, rather than finite pattern feasibility. A candidate construction must simultaneously split each injective sequence and omit a trace for each such sequence, and preserve both requirements under extension of its Boolean algebra. Countable diagonal arguments and the splitting number explain why merely enumerating finitely or countably many local tests cannot settle the general problem. An explicit global preservation lemma or a counterexample is needed. No additional set-theoretic axiom is assumed in the checked Lean statements.

[Shared Lean module](../TopologyTransfers/TopologyTransfers.lean).
