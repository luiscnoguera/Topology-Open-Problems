# A maximum complement theorem for rectangular ultrafilter refinements (m1501 and m1502, partial)

Luis Noguera, 2026-12-14. Chapter 64 Q6 and Q7, draft m1501–m1502, PDF pp.699–700. Let X be infinite, |X|=kappa. We prove that every nondiscrete quasi-uniformity U containing U_(F,G) for distinct ultrafilters F,G on X has a principal complement and exactly 2^(2^kappa) complements in q(X). In particular we classify the complement count of every anti-atom on an infinite set. This is a new class of nonprincipal quasi-uniformities relative to the preceding principal classification, not a determination of all complement counts. No historical priority claim.

Published inputs: de Jager–Künzi, *Atoms, anti-atoms and complements in the lattice of quasi-uniformities*, Topology Appl. 153 (2006), 3140–3156, classification of proximally nondiscrete anti-atoms and Proposition 5/Corollary 6 on absence of complements of nondiscrete proximally discrete quasi-uniformities. Their *More about complements of quasi-uniformities*, Topology Appl. 158 (2011), 2287–2293, Example 2 and Proposition 1, prove the existence of cut-atom complements for rectangular quasi-uniformities and closure of such complements under nonempty suprema. DOI 10.1016/j.topol.2011.06.028. We give the cardinal construction explicitly; it uses the published cut-complement mechanism, and does not claim that mechanism as novel.

## 1. A cut family

Recall U_(F,G) has base Delta union (A×B) with A in F, B in G. Since F != G, choose A0 in F and B0 in G disjoint. We can arrange that C=X minus (A0 union B0) has cardinal kappa. Indeed partition X into three sets each of cardinal kappa, and select one of them that belongs to neither ultrafilter (each ultrafilter selects exactly one cell). Take its complement in both ultrafilters and intersect the original disjoint choices with that complement.

For each D subset C put A_D=A0 union D and T_D=X² minus (A_D×(X minus A_D)). This is a preorder (it forbids precisely exiting the set A_D). Its principal quasi-uniformity is a cut atom. The relation Delta union (A_D×(X minus A_D)) belongs to U, since it contains Delta union (A0×B0). Thus fil(T_D) has discrete join with U.

For any nonempty family J of such D, let V_J be the filter with base all finite nonempty intersections of the T_D, D in J. All these intersections are preorders, so V_J is a quasi-uniformity. It has discrete join with U. We verify its meet with U is indiscrete, without assuming arbitrary suprema of complements are complements.

Let S in U and T be a finite nonempty intersection of the T_D. Since U is nondiscrete, its entourage S intersect (Delta union (A0×B0)) contains an off-diagonal pair (a,b), with a in A0 and b in B0. For arbitrary x,y in X, x T a because a lies in every A_D; and b T y because b lies in none. Hence every ordered pair belongs to T composed S composed T. Any entourage R of a common lower bound W of U and V_J has a cube root S' in W. Since S' belongs to U and V_J, some such finite T is contained in S', and the preceding reasoning with S=S' yields (S')³=X². Consequently R=X². Thus V_J complements U.

## 2. Independent reserve and exact count

Take an independent family I of 2^kappa subsets of C: for every finite subfamily every Boolean pattern occurs. For completeness such a family exists by the standard construction on the set of pairs (s,H), where s is a finite subset of kappa and H subset P(s); its cardinal is kappa, and for each B subset kappa use I_B={(s,H):B intersect s in H}. Distinct finitely many B's can be distinguished on some finite s, after which H selects arbitrary patterns. Transfer this family to C by a bijection.

For each nonempty J subset I take V_J as above. If D in I minus J, no finite intersection of T_E, E in J, is contained in T_D: select x in D and y outside D in C, with x and y both outside all finitely many E's. Such points exist by independence. Then (x,y) belongs to all the T_E but not T_D. Hence T_D is in V_J iff D in J. This recovers the entire chosen subfamily. There are 2^(2^kappa) nonempty subfamilies, giving that many distinct complements. The number of filters on X² is at most 2^(2^kappa), so the count is exact. Taking a singleton family also gives a principal complement.

## 3. Complete anti-atom count for m1502

On infinite X every anti-atom is either proximally discrete or proximally nondiscrete. In the first case the cited 2006 result says it has no complement. In the second case the published classification associates two distinct ultrafilters F,G such that U_(F,G) is contained in the anti-atom. By Sections 1–2 the count is exactly 2^(2^kappa). Thus every anti-atom on an infinite set has either zero or the absolute maximum number of complements, with the exact dichotomy determined by its proximity.

This covers arbitrary nonprincipal proximally nondiscrete anti-atoms and more generally all nondiscrete rectangular refinements, and is consistent with the earlier principal count. It does not settle m1501 for complemented U outside the hypothesis or m1502 for general U. The finite cut path and independent-family decoding are checked abstractly in the accompanying kernel, while the full cardinal/ultrafilter arguments are written.
