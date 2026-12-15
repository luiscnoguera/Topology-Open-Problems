# Complements of a principal anti-atom (m1502, partial)

Luis Noguera, 2026-12-14. This is a new exact case of the complement-count question, not a complete spectrum. The existence of complements of proximally nondiscrete anti-atoms is credited to de Jager–Künzi, *Atoms, anti-atoms and complements in the lattice of quasi-uniformities* (2006), Proposition 7. The characterization below concerns a principal anti-atom and includes nonprincipal complements.

Let a,b be distinct points of X, Delta the diagonal, K=fil(Delta union {(a,b)}), and P=Delta union (X×{a}) union ({b}×X). The relation P is a preorder (its non-diagonal arrows go into a or out of b, and composition preserves that property).

**Theorem.** A quasi-uniformity V complements K iff every entourage of V contains P and some entourage omits (a,b). In particular, on an infinite X of cardinal kappa the exact number of complements of K is 2^(2^kappa).

## Proof of the characterization

The join is discrete iff some V-entourage omits (a,b), by intersecting with the principal generator of K. If every entourage of V contains P, every entourage R in any common lower bound W of V and K contains both P and (a,b). For arbitrary R in W choose S in W with S³ subset R, using two square-root steps and reflexivity. For arbitrary x,y the chain x->a->b->y is in S, so R=X². Thus the meet is indiscrete.

For necessity of P, fix R in V. Choose a descending sequence R_n in V with R_0=R and R_(n+1)² subset R_n. Put
  W_n=R_n union (R_n^{-1}(a) × R_n(b)),
where R_n^{-1}(a)={x:(x,a) in R_n} and R_n(b)={y:(b,y) in R_n}. The W_n form a decreasing reflexive base. To check W_(n+1)² subset W_n, there are four cases:
- two R-edges compose inside R_n;
- an R-edge followed by an added edge gives x R_(n+1) y R_(n+1) a and b R_(n+1) z, hence x R_n a and b R_n z;
- an added edge followed by an R-edge is dual;
- two added edges give x R_(n+1) a and b R_(n+1) z directly, irrespective of the intermediate vertex.
Thus W_n defines a quasi-uniformity W. Each W_n contains R_n and the extra edge (a,b), so W is a common lower bound of V,K. If V is a complement, W is indiscrete, implying W_0=X². For (x,a) in W_0 the first alternative is x R a and the second also explicitly requires x R a. Likewise (b,y) in W_0 implies b R y. Hence P subset R. Since R was arbitrary this proves necessity.

## Counting on infinite X

Put Y=X minus {a,b}, of cardinal kappa. Any quasi-uniformity Q on Y defines a quasi-uniformity V_Q on X with base P union S, S in Q, viewing S as a relation on Y. Such relations are reflexive and omit (a,b). If S'² subset S then (P union S')² subset P union S: P is transitive; a mixed composition with an S'-edge can only produce an arrow out of b or into a, since S' stays in Y. Hence V_Q is a complement by the theorem. Restricting to Y recovers Q (P restricts to Delta_Y), so this map is injective.

There are exactly 2^(2^kappa) quasi-uniformities on an infinite Y: the upper bound counts all filters on Y²; the lower bound comes from splitting Y into two nonempty parts A,B with |A×B|=kappa and using arbitrary proper filters on A×B as bases Delta_Y union F. These are transitive because two non-diagonal A-to-B edges cannot compose. The independent-family construction in ../StoneEdgeComposition/ATOM-COMPLEMENTS.md gives 2^(2^kappa) such filters. Therefore the complements of K attain the maximum possible cardinality.

This adds an exact case to m1502, but the general spectrum remains open here. It also confirms m1501 for these anti-atoms directly (take V=fil(P)), a case already covered by published results. The proof is written; the current ScaleCore audit is for the independent rank/label results, not this complement characterization.
