# Complement counts for two-block equivalences and finite singleton extensions (m1502)

Luis Noguera — 2026-12-14. Partial answer to Chapter 64 Q7, not the entire spectrum. The definition is the lattice of all quasi-uniformities on X, not just principal ones. The existence of principal complements of preorders is credited to de Jager–Künzi (2006). The counts below are derived independently here, without a historical priority claim.

## Lemma: finite quotient connectivity

Let T be the equivalence relation of a partition of X into k nonempty blocks, where k is finite and k>=2. For any reflexive relation S write G(S) for the directed graph on the blocks: an edge i->j exists iff S meets block_i × block_j. A quasi-uniformity V complements fil(T) iff:

(i) some R in V has R intersect T = Delta;
(ii) G(S) is strongly connected for every S in V.

The join is discrete exactly when (i) holds, by the intersection filter base for joins. If the meet is indiscrete but G(S) fails strong connectivity for some S, the reflexive transitive closure of T union S is a proper preorder: all its paths project to paths in G(S). Its principal quasi-uniformity is a nonindiscrete lower bound of V and fil(T), contradiction.

Conversely suppose (ii), and W is a common lower bound. For arbitrary R in W choose S in W with S^(2k+1) subset R, by the square axiom iterated and reflexivity. Then T subset S, and G(S) is strongly connected since S in V. Between any two blocks choose a directed simple path of length at most k-1. Lift the graph edges into S; use T-edges to connect representatives inside each block, including the given endpoints. This yields an S-path of length at most 2k-1 (or one within one block). Hence R=X². The meet is indiscrete. This proves the lemma.

## Theorem A: a single nonsingleton block plus finitely many singleton blocks

Let A be an infinite set, let B be a disjoint nonempty finite set of size m, put X=A disjoint union B, and let T=Delta union (A×A). Thus the quotient consists of A and m singleton blocks. The number of complements of fil(T) in q(X) is exactly |A|.

Proof of principality of every complement V. Pick R in V with R intersect T=Delta, by (i). Choose S in V with S^(2m+2) subset R, hence S subset R by reflexivity. For each b in B the strongly connected graph G(S) gives a path from the A-block to b and one back, each of length at most m. Choose simple paths, so no interior vertex is the A-block, and every other block is a singleton. Consequently these two paths lift to actual S-paths from some a_b in A to b and from b to some a'_b in A. Their concatenation gives (a_b,a'_b) in R∩(A×A)=Delta; hence a_b=a'_b.

For any S-edge (a,b) with a in A, concatenate with the fixed return path b->a_b (length at most m+1). Since the resulting endpoints belong to A, a=a_b. Likewise any S-edge (b,a) can be preceded by the fixed path a_b->b to give a=a_b. All off-diagonal edges of S are therefore contained in the finite set B×B plus the 2m possible cross edges (a_b,b),(b,a_b). There are no off-diagonal A×A edges since S subset R. Thus S minus Delta is finite.

A reflexive-relations filter containing such an S is principal: for each member of the finite set S minus Delta not in the intersection of the filter choose one entourage omitting it and intersect these finitely many entourages with S. This gives the intersection itself as an entourage. The square axiom implies this minimum entourage is a preorder. Hence every complement is principal at a preorder whose off-diagonal edges are contained in B×B and the finitely many pairs specified by the m-tuple (a_b).

There are at most |A|^m · 2^(m²+2m)=|A| possibilities. For each a in A, the preorder T_a=Delta union ((B union {a})×(B union {a})) gives a distinct complement by the lemma: it is disjoint from T off Delta and its quotient graph is strongly connected. Thus the count is exactly |A|. In the special case m=1 these are all complements, explicitly.

## Theorem B: two nontrivial blocks

Let X be infinite and let A,B form a partition with |A|>=2 and |B|>=2. Put T=(A×A) union (B×B). Then fil(T) has exactly 2^(2^|X|) complements.

Choose a0 in A, b0 in B, and put P=(A minus {a0})×(B minus {b0}), which has cardinal |X|. For any proper filter F on P, use the entourage base
  Delta union {(b0,a0)} union Q, Q in F.
Each base relation is a preorder: non-diagonal Q-edges cannot compose with each other (different layers), and neither endpoint can compose with the fixed reverse edge because a0 and b0 were excluded. The base has nonempty Q, so its quotient graph always contains both directions. It has no within-block non-diagonal edges. By the finite quotient lemma, it defines a complement. Distinct filters yield distinct quasi-uniformities by restricting to P. The classical independent-family construction in ATOM-COMPLEMENTS.md supplies 2^(2^|P|) distinct proper filters. The total number of filters on X² is at most 2^(2^|X|), proving equality.

## Consequences for the spectrum

On every infinite X of cardinal kappa, the spectrum of possible complement counts contains 0, 1, kappa, 2^(2^kappa). The value 0 uses the published existence of noncomplemented quasi-uniformities on infinite X (e.g. the Pervin quasi-uniformity of the discrete topology); 1 is the discrete/indiscrete pair. Theorem A and B give the other two values. We do NOT assert these are all possible cardinals. In particular the general spectrum Q7 remains open in this project.

These arguments also show that every complement of the equivalence in Theorem A is transitive/principal, whereas the maximal count in Theorem B can already be achieved by quasi-uniformities with transitive bases. This is a restricted positive family for Q6, not a solution of Q6 in general.
