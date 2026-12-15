# m694 — Chapter 35 Problem 6

**Visual proof**

- [m694: A maximal class for pointed lifting](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/863ace3fa72c4e3fed83ab3a756af421da2fcdd7/media/proof-series/m694-visual-proof.mp4)


[Draft statement, printed p.322](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=332). **Answer in ZFC:** the maximal class of light maps satisfying the required pointed lifting property for every dendrite is the class confluent over arcs (equivalently over locally connected subcontinua in compact metric spaces).

[Complete proof of both directions](../../research/ArcLifting/README.md): a pointed lift on any arc A lies in the component through its prescribed preimage point and maps onto A. Conversely for a light arc-confluent map restricted to a dendrite D, the components over arcs joining convergent points shrink to the fibre and give openness. Apply Whyburn's pointed light-open lifting theorem. Every smaller class containing the light open maps inherits the result. Credit Charatonik–Krupski (2004), DOI https://doi.org/10.1090/S0002-9939-03-07270-8. No historical priority claim. This is the same proof as m693, not another independent theorem.

[Local Lean audit 49331610940](https://github.com/luiscnoguera/Topology-Open-Problems/actions/runs/49331610940) at bd18617176e645339b5c34305e605a96a4fe7782. Full written proof; five local kernels and independent detector replay, not full formalization.
