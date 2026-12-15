# m1141 · Nowhere joint continuity with two extremally disconnected factors

**Visual proof**

- [m1141: No joint continuity after Stone lifting](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/2b664eb68e37e522c296e05aee1608ddf2f33683/media/proof-series/m1141-visual-proof.mp4)


Luis Noguera · [Chapter 50 Q8.1, p. 553](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=563). Must a separately continuous real map on a Baire space times a compact Hausdorff space have a point of joint continuity?

**No.** Mykhaylyuk and Pol, [On a problem of Talagrand concerning separately continuous functions](https://arxiv.org/abs/1809.05799), construct a binary separately continuous e:E × K→{0,1} with no joint continuity point, E Baire and K compact Hausdorff. This published theorem already answers the question.

## Project strengthening by regular open lifts

We show that one may require **both** spaces to be extremally disconnected and zero-dimensional Hausdorff. Use the Stone space S of RO(E). For each y the clopen set {x : e(x,y)=1} gives a clopen coordinate on S. Take D to be all ultrafilters extending the regular open neighborhood filter of some x. As proved in [m1143](../m1143/README.md), D is dense and Baire by the countable antichain argument. On D these clopen coordinates recover e(x,·) for any such x, so the lifted map is separately continuous. Every nonempty basic relative clopen associated with b contains lifts of all x in b.

On the second side take T the Stone space of RO(K). Send v to the unique point in the intersection of the closures of its members. Compactness gives existence and regular Hausdorff separation gives uniqueness: all regular open neighborhoods of a point in the intersection must belong to v. This also proves continuity by shrinking a neighborhood before taking its clopen. Every basic clopen associated with a nonempty regular open a maps onto a set containing a by extending neighborhood filters.

Compose the lifted map with this projection on the second variable. Every nonempty basic rectangle now sees both binary values, since the original rectangle b × a did. Thus there is no joint continuity point. Both Stone spaces are extremally disconnected by completeness (the closure of a union of basic clopens is the clopen of their join). This passes to dense subspaces by intersecting closures of ambient opens with the subspace. T is compact. The strengthening uses the published example as input and is written, without a priority claim.
