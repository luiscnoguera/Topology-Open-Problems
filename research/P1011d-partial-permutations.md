# P1011(d): total permutations and singleton partial maps

**Status:** Written ZFC counterexample to each of the six transfer assertions in P1011(d). See below for the Lean boundary. Priority and independent review are open.

[Numbered question, P1011(d)](https://www.academia.edu/121845275/Problems_from_the_Lviv_topological_seminar). [Banakh–Bokalo's definition](https://www.academia.edu/174286444/On_cardinal_invariants_and_metrizability_of_topological_inverse_semigroups) takes C to be the centralizer of **all idempotents**. A maximal subgroup need not lie in C. This distinction is essential here.

## Construction

Let I be Cantor space, considered just as an index set of cardinality continuum. Let M be the seven-element discrete inverse monoid of partial bijections on {0,1}, under composition. Its units are the identity and the interchange. Its other elements are the empty map and the four rank-one maps. In M^I take the union S of

1. all unit-valued tuples (a Cantor cube H = 2^I);
2. the zero tuple and the tuples with precisely one nonzero coordinate, a rank-one map there.

Each part is closed: the second is the intersection of the coordinate conditions "nonunit" and the pair conditions that at least one coordinate of each distinct pair is zero. The union is therefore compact Hausdorff. Units preserve rank when multiplied on either side, and products of two rank-one maps have rank at most one. Thus the sparse part is an ideal. Coordinatewise inverse preserves both parts, multiplication and inversion are continuous, and uniqueness of the inverse is inherited from M^I. H is a closed subgroup and is clopen in S (testing any fixed coordinate for being a unit selects it).

## The Clifford semigroup

An idempotent is the total identity, zero, or a singleton-supported diagonal matrix unit. These commute. Conversely, test an element at i against the idempotent supported at i that fixes 0 only. Of the seven partial maps the only ones commuting with this test are the four partial identities. Hence commuting with every idempotent implies coordinatewise idempotence. Thus C = E.

The total identity is isolated in E. Each nonzero sparse idempotent is isolated by its distinguished coordinate. Basic neighborhoods of zero contain all except finitely many such atoms, and any finite collection can be excluded. So E is the disjoint union of an isolated point and the one-point compactification of the discrete set I × {0,1}. This space is scattered, hence fragmented by the discrete metric, which is lower semicontinuous on a Hausdorff space. It is therefore Radon–Nikodym compact. It is Eberlein: send the atoms to the coordinate vectors in real Hilbert space, zero to the origin and the isolated identity to a vector on a fresh coordinate. Every weak neighborhood of the origin contains cofinitely many coordinate vectors, since an ell-square vector has only finitely many coordinates exceeding any positive threshold. Individual vectors are isolated in this set by coordinate evaluation. The classical inclusions Eberlein ⇒ Gul'ko ⇒ Corson apply.

For Rosenthal compactness realize the same space by the zero function and indicators of singletons on a Polish Cantor space, indexing the atom singletons by distinct points. Such indicators are Baire class one (use shrinking clopen neighborhoods). Their pointwise topology is the one-point compactification in question. Add the constant one function as an isolated point, separated from every singleton indicator by testing two distinct coordinates.

## Six failures

* **Fragmentable.** No metric fragments the cube 2^I. If d did, recursively inside each nonempty clopen cylinder choose a nonempty relatively open piece of d-diameter < 1/n, then a smaller nonempty basic clopen cylinder within it (start at n=1). The nested cylinders fix at most countably many coordinates altogether. Their intersection contains two points differing at an unused coordinate. Those points have d-distance < 1/n for every positive n, a contradiction. Fragmentability restricts to closed subspaces.
* **Radon–Nikodym.** An RN compactum has a fragmenting lower semicontinuous metric, so the same closed cube obstructs it.
* **Corson.** Finite-support points have the all-ones point in their closure in the cube, but no countable subset does: choose an index outside the union of its supports. Corson compacta have countable tightness. For completeness, inside a sigma product of real lines take x in the closure of A. Starting with supp(x), on each countable set of coordinates accumulated so far choose countably many points of A meeting all rational basic neighborhoods of x there. Adjoin the supports of those points and repeat. The selected points have x in their closure, since coordinates outside the union vanish on x and on all selected points. This also proves the assertion for subspaces. The closed cube rules out Corson compactness of S.
* **Eberlein and Gul'ko.** Both imply Corson compactness.
* **Rosenthal.** A Polish space has a countable dense subset, so has at most continuum many continuous real functions. Every Baire-one function is a limit of a sequence of such functions. Thus a Rosenthal compactum has cardinality at most continuum, whereas H has cardinality 2^continuum. Choosing |I| = continuum also ensures the positive Rosenthal model for E above.

References for the class implications: [Orihuela–Schachermayer–Valdivia](https://webs.um.es/joseori/documentos/articulos/Radon-Nikodim%2BCorson.pdf); [fragmentability and the RN criterion](https://eprints.lib.hokudai.ac.jp/repo/huscap/all/5445/11.pdf). The earlier P1011(a,c) example used a **large diagonal cube**. Here the large cube consists of **units**, with singleton partial identities detecting every nonidentity unit. This avoids imposing any conclusion on the still-open unrestricted (b) or hereditary (c).

## Verification scope

The class implications and the models of E and H above are written mathematical arguments. Only declarations named in a successful Lean audit should be counted as formally verified.
