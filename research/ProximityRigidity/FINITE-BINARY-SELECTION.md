# Finite binary-test selection without finite chromaticity

Luis Noguera — 2026-12-14. Partial m1501 (Chapter 64 Q6). Unlike the finite-active classification in FINITE-ACTIVE-SUPPORT.md, this theorem does not require a finitely colourable entourage. It uses countability of the ground set and a comparability condition on the finite active proximity support. The selection is by summable vertex budgets, not by sup-separability of the function space. Uses the standard quasi-pseudometric generation theorem (Fletcher–Lindgren) and the exact functional meet test. No historical priority claim.

## The theorem

Let X be countable and U a quasi-uniformity with a complement V. Let C be the finite nonempty set of ultrafilters occurring in some off-diagonal proximity pair for U, using Q_U from FINITE-ACTIVE-SUPPORT.md. Suppose Q_U restricted to C is total: any two members are comparable in at least one direction. Then U has a principal complement.

More generally the same conclusion holds if, for the given V, the persistent incoming/outgoing contacts I_t,O_t defined below satisfy: for every t in X, some r in I_t and s in O_t obey s Q_U r. This includes arbitrary finite active support if those contacts can be shown to have the stated comparability. The proof does not require all contacts to be comparable.

In particular the result covers the case when the only off-diagonal proximity pair is one directed pair (p,q), as well as the symmetric single-class case (already stronger in FINITE-ACTIVE-SUPPORT.md). It can cover U with proximally discrete extra edge noise and no finite proper colouring.

## 1. Forced persistent contacts

Every f:X->[0,1] whose ultrafilter limits are constant on C belongs to F(U), by the exact proximity functional test. For each t and S in V there is p in C with S(t) in p, and q in C with S^{-1}(t) in q. The proof is the contact argument of FINITE-ACTIVE-SUPPORT.md: otherwise a separating quasi-pseudometric of V gives a nonconstant bounded one-sided function with all its limits on C equal (using clipped distance from or to t), contradicting the indiscrete meet.

Put
 I_t={p in C: S^{-1}(t) in p for every S in V},
 O_t={q in C: S(t) in q for every S in V}.
Both sets are nonempty: if, for example, every p failed persistence for incoming contact, intersect finitely many offending V-entourages, one per p, to contradict the preceding contact assertion. This is the precise use of finite active support.

Choose R0 in U and T0 in V with R0 intersect T0=Delta. If r in I_t, s in O_t, r!=s and r Q_U s, choose S in V with S² subset T0, disjoint members A in r contained in S^{-1}(t) and B in s contained in S(t). Proximity gives an R0-edge in A×B; it is in S² and off diagonal, contradiction. Thus such a pair is impossible. Under totality, any r in I_t and s in O_t must satisfy s Q_U r (including equality). Choose once and for all one such pair (r_t,s_t) per t; the more general hypothesis only requires existence of one.

## 2. Summable vertex budgets

Take a quasi-pseudometric e on X generating a coarsening of V and delta>0 with {e<delta} subset T0, using the standard generation theorem. Enumerate the points t_n of X without repetition (finite enumeration if X finite). For each t_n select the entire two stars
  {(x,t_n): e(x,t_n)<delta*2^(-n-4)}
  {(t_n,y): e(t_n,y)<delta*2^(-n-4)}.
Their respective sections belong to every p in I_(t_n) and q in O_(t_n), because the small e-ball belongs to V. Thus these selected edges preserve all persistent contacts, not merely one witness per point.

Let E0 be their union. We shall add finitely many extra edges, each of cost less than delta/(4m) if m>=1 is their number. Let P be the reflexive transitive closure of the resulting edge set. Then P subset {e<delta}. Indeed any finite path between distinct points can be made simple by deleting cycles. Charge each star edge to one of its designated centre endpoints; a simple path uses at most two edges incident to any one vertex. Their total cost is bounded by 2*sum_(n>=0) delta*2^(-n-4)=delta/4. Each extra edge occurs at most once, so the total additional cost is at most delta/4. The triangle inequality bounds the endpoint cost by delta/2<delta. Diagonal edges cost zero. This proves separation from R0, even though whole stars rather than matchings were selected.

## 3. Reduce every common monotone function to finite tests

Suppose f belongs to F(U) and is nonincreasing on P. Put v_p=fhat(p) for p in C. Since the stars preserve all contacts,
   v_s <= f(t) <= v_r  for every r in I_t, s in O_t.
For the chosen comparable pair, s_t Q_U r_t, the U-functional test gives v_(r_t)<=v_(s_t). Hence
   f(t)=v_(r_t)=v_(s_t).
In particular f takes values in the finite set of limits indexed by C. If f nonconstant, choose a real threshold c strictly between two attained values and distinct from all v_p. Define sigma:C->{0,1} by sigma(p)=1 iff v_p>c, and define
   h_sigma(t)=sigma(r_t).
Then h_sigma is the indicator of {t:f(t)>c}, so it is nonconstant and nonincreasing on P. Because c avoids every v_p, the ultrafilter limit of this indicator at p is exactly sigma(p). The inequalities v_q<=v_p for p Q_U q imply sigma(q)<=sigma(p), so h_sigma belongs to F(U).

We can precompute the finite list of all binary vectors sigma on C for which h_sigma is nonconstant and belongs to F(U). The list depends on U and the chosen contact representatives, not on f or P. (One can test membership by the finite proximity condition on the actual limits of h_sigma; it need not hold for arbitrary sigma.) For every function on this list, complementarity implies it does not belong to F(V). Since its only positive increment is 1, every V-entourage contains an edge from a point where h_sigma=0 to a point where h_sigma=1. Choose one such edge in the small e-ball of radius delta/(4m), where m is the size of the list (if zero, choose none). These are exactly the finitely many extra edges in Section 2. Their selection is possible without knowing the original f.

Now if a nonconstant f in F(U) were nonincreasing on P, the associated h_sigma from the threshold would be on the list, and its selected edge would contradict monotonicity along P. Thus every common one-sided uniformly continuous function of U and fil(P) is constant (for the principal filter, one-sided uniform continuity is exactly monotonicity on P). The functional meet test gives U meet fil(P)=I. Separation in Section 2 gives U join fil(P)=D. This completes the proof of a principal complement.

## 4. Limits

This is not an assertion that arbitrary finite active support is total or that arbitrary complemented U satisfies the more general contact comparability condition. Nor does the countable vertex budget automatically extend to an uncountable X. For finite active total proximity on countable X, however, the reduction eliminates both the finite chromaticity and sup-separable function-space requirements. The written proof uses finite binary tests and actual persistent contacts. It is independent of the countability of a base for U. No original marginal counted.
