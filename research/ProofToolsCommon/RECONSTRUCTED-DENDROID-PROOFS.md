# Project proofs: five dendroid answers by compact recovery and scalar height

Luis Noguera research program, 2026-12-15. Our solutions with credited published inputs. The methods below are the project's written deductions; no historical priority or new Lean certification is claimed.

## A. m717–m719: recover fixed points by small tree retractions

Let X be a dendroid and H(X) be any of C(X), 2^X (nonempty compact sets), or F_n(X) (nonempty sets of at most n points, n≥1). Cauty's [tree approximation theorem](https://web.mst.edu/_disabled/continua/dendroides.pdf) supplies finite subtrees T_k and retractions r_k:X→T_k with sup d(r_k(x),x)<1/k. The singleton case is immediate.

Each H(X) is compact metric: 2^X is the compact Hausdorff-metric hyperspace, connectedness is preserved by Hausdorff limits, and F_n(X) is the continuous image of X^n under the map taking its set of entries. The induced map R_k(A)=r_k[A] is continuous by uniform continuity of r_k, preserves connectedness and does not increase cardinality. It retracts onto H(T_k) and d_H(A,R_k(A))≤1/k by pairing each point with its image. Given any continuous self-map f of H(X), the finite-tree case of Nadler's fixed point theorem (quoted before Problem 27) applied to R_k∘f on H(T_k) yields A_k=R_k(f(A_k)). Thus d_H(A_k,f(A_k))≤1/k. A convergent subsequence and continuity of f give A=f(A). This proves all three questions affirmatively.

Credits: Cauty, Theorem 1 and Corollary 1 (the latter already answers the first two); Nadler's smooth-dendroid hyperspace theorem; earlier direct TBE-OP-0508 for the finite symmetric products. Our proof uses the common approximate-witness recovery argument. See [first round](https://github.com/luiscnoguera/Topology-Open-Problems/blob/10c2a6a22b6e4f2dfd9331b0450b2def1768c4d7/research/ProofToolsCommon/TOP-TEN.md).

## B. m733–m734: scalar height on rooted arcs

Use the smooth dendroid X without a mean constructed in Charatonik, Omiljanowski and Prajs, [Hyperspace Retractions for Curves](https://scholarsmine.mst.edu/math_stat_facwork/207/) (1997), Example 5.52. Its existence and failure of a mean are credited inputs, not reconstructed here. We prove the positive properties needed for both negative answers using one scalar observer.

Choose a smooth root p, so x↦[p,x] is Hausdorff-continuous. A classical Whitney map w on the continuum hyperspace is zero on singletons and strictly increasing under proper inclusion. Put h(x)=w([p,x]). This is continuous, zero at p and strictly increasing along every arc rooted at p.

For any A∈C(X), h attains a minimum. This minimum occurs at a unique point a: the intersection of two rooted arcs to distinct minimizers is a rooted arc [p,c] by hereditary unicoherence, and the arc joining the minimizers passes through c. Either one minimizer lies strictly below the other or c lies strictly below both. Since A contains the arc joining its points, either case contradicts minimality. Moreover for any x∈A, a belongs to [p,x]: the same rooted-arc intersection argument would otherwise produce a point of A strictly below a.

Define s(A)=a. If A_j→A in Hausdorff distance, every subsequential limit of s(A_j) belongs to A and minimizes h there, by approximating each b∈A by points b_j∈A_j and passing to the limit in h(s(A_j))≤h(b_j). Compactness and uniqueness give continuity. The selection is rigid: if A⊂B and s(B)∈A, then s(A)=s(B). This proves m733 negative using the credited no-mean example.

To prove hereditary contractibility, fix any A∈C(X) and its unique minimum a. For x∈A and t∈[0,1], define H_A(x,t) as the unique point on [a,x] with height (1-t)h(x)+t h(a). The arc [a,x] is contained in A, and continuity and strict monotonicity of h along it give existence and uniqueness, including x=a. For x_j→x and t_j→t, any cluster point z of H_A(x_j,t_j) lies in [p,x] by smoothness and in A by closedness. Its height is (1-t)h(x)+t h(a), hence it is the unique specified point of [a,x]. Compactness gives convergence and continuity. H_A(x,0)=x, H_A(x,1)=a and H_A(a,t)=a. Every subcontinuum is therefore contractible. This gives the negative answer to m734 with the same no-mean example.

Credits: the published Example 5.52 and classical Whitney maps; Charatonik (2003), Remarks 5.10(a), already records the negative implications. The scalar-height selection and contraction argument above is our written reconstruction, not a claim of historical priority.

## Classification and scope

Five project proofs, using credited external theorems and one credited counterexample. The full construction of the no-mean dendroid is an external input. m737 remains an external existence result because only the published abstract of Naranjo-Murillo (2021) was accessed, without a reconstructed proof. No new Lean audit; these are complete written deductions from stated inputs. The earlier research reports retain their original historical labels; this document supersedes the classification of these five entries.
