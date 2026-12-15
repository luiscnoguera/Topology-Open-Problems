# m693 — Chapter 35 Problem 5

**Visual proof**

- [m693: Five arc-lifting conditions](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/863ace3fa72c4e3fed83ab3a756af421da2fcdd7/media/proof-series/m693-visual-proof.mp4)


[Draft statement, printed p.322](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=332). **Answer in ZFC:** for classes M containing the light open maps, all five modified lifting conditions are equivalent precisely when every light member of M is confluent over arcs. In compact metric spaces this is exactly confluence over locally connected subcontinua.

[Complete common proof](../../research/ArcLifting/README.md): restricting to a dendrite makes a light arc-confluent map open because connected components over shrinking arcs shrink into the totally disconnected fibre. Whyburn's pointed light-open lift then supplies a homeomorphic copy through any prescribed point. Conversely a pointed lift of an arc witnesses surjectivity of its preimage component. The equivalences follow by dropping the marked point, restricting compact domains to continua, and using the original light-open characterization for the reverse direction. Includes a strictly larger class than light open maps. Scope is the compact metric convention of the source article.

Credit Charatonik–Krupski, *Dendrites and light mappings*, DOI https://doi.org/10.1090/S0002-9939-03-07270-8, and Whyburn. The explicit shrinking-component proof and maximal-class deduction are the project's reconstruction. No priority claim.

[Local Lean audit 49331610940](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49331610940) at bd18617176e645339b5c34305e605a96a4fe7782. Full written proof; five local kernels and independent detector replay, not full formalization.
