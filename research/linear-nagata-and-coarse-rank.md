# Next transfer: P1007 and coarse rank invariance

The chapter-version P1007 asks broadly for metric characterizations of finite asymptotic dimension; the earlier P1006 result is the Nagata N2_n existence theorem, not a converse. [Sawicki, arXiv:1309.2775](https://arxiv.org/abs/1309.2775) obtains a stronger topological and coarse remetrization result for asymptotic Assouad–Nagata dimension. It is prior art.

New extraction submitted to CI: in the laminar hierarchy, choose pair radius R=3M_k+k+2, where M_k is the accumulated mesh of prior levels. After absorption of mesh M_k, same-color separation at level k+1 is at least M_k+1. In the numerical level metric, members of the new cover have diameter <=k+1; distinct same-color members are separated by >=k+1, since any earlier common witness would imply old distance <=M_k. The cover exists at every positive integer level. The converse uses the two coarse controls to pull these covers back at arbitrarily large old scales. The new metric is on the same set but not necessarily topologically equivalent to the original; on a separated net of a proper space the previous properness construction applies. This candidate is a reconstruction/strengthening of the certificate method, not a priority claim or a completed archive until CI passes.

Coarse rank transfer: for f:X->Y with both uniform pair controls, choose a strictly increasing integer control c, pull back good covers for c[s] and preserve bad-edge insertion using injectivity of c. The rank comparison in P1004 then gives RadulLE Y alpha -> RadulLE X alpha. Coarse quasi-inverses give both inequalities. This is a known type of coarse invariance (see [Satkiewicz 2013](https://arxiv.org/abs/1310.1258)); new Lean extraction is in branch coarse-rank-invariance. No new book problem counted.

- [Linear Nagata CI](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48380853882)
- [Coarse rank CI](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/48380575181)

Coarse rank CI 48380575181 succeeded; [verified archive](../solved/derived/CoarseRank/README.md). The strengthened hierarchy remains experimental until its independent run succeeds.

**Final CI:** 48380853882 succeeded, all fifteen audits passed. [Full alternative coarse characterization and proof](../solved/P1007/README.md) archived. The earlier pending wording is historical.
