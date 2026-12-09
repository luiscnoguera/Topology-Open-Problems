# Stretched cut-basis comparison

The verified cut-basis transfer admits a distortion parameter S>=0. With the same root, oriented edge coefficients, nonnegative root-normalized cut coordinates and lengths as in [CutBasis](../CutBasis/README.md), replace the budget by sum_i l_i |b_i(a)-b_i(b)| <= S d_A(a,b). Then a cone-linear pseudometric extension of norm C gives a scalar extension of norm at most CS. The proof is the same: the aggregate weighted cut pseudometric has Lipschitz bound S, so its extension has bound CS. This proves lambda <= S Lambda when the certificate exists and the input pseudometric cone is the Lipschitz cone (in particular finite A).

A spanning tree on a finite terminal set supplies root-path indicators and edge lengths; the stretch is max d_tree(a,b)/d_A(a,b). The scalar expansion telescopes along root paths. This is a mathematical application of the certificate, not a separately audited graph theorem. Convex combinations of such tree certificates may reduce the aggregate distortion; no universal stretch independent of A has been proved.

[Lean](StretchCutBasis.lean) · [CI 48402238124](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48402238124), commit 6be6d9372c5851522b3c37d5cd1b36cd8c36c805, three audits, only propext, Classical.choice and Quot.sound; no sorryAx. Partial comparison, no full P1010 resolution or priority claim.
