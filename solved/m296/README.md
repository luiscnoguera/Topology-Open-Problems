# m296 · A sparse integer code for failure of Rothberger

**Visual proof**

- [m296: Sparse supports defeat Rothberger selection](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/333a86f4c39842ff0638277697a0221e0e8a6368/media/proof-series/m296-visual-proof.mp4)


Luis Noguera · [Chapter 9 Problem 10.5, p. 103](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=113). Can an unbounded subgroup of ℤ^ω have strong measure zero and Menger but fail Rothberger?

**Yes, consistently.** The published answer is T. Weiss, [A note on unbounded strongly measure zero subgroups of the Baer–Specker group](https://doi.org/10.1016/j.topol.2008.03.026), Theorem 9. We retain the model and scale idea of Weiss and Machura–Tsaban. The construction below codes witnesses directly in integer supports using disjoint tails and separates the unbounded coordinate. We include the smallness proof.

Use Weiss's Lemma 10 model with b = cov(M) = ℵ₁ < d and an unbounded strong measure zero subgroup L. We may take size ℵ₁ here: the construction in that lemma uses ℵ₁ generators. Alternatively in that model use the specified ℵ₁-sized Luzin family from the lemma and its generated subgroup, whose finite-word images are Rothberger by the finite-power property stated there. A Luzin family is unbounded because every eventually bounded set is meager.

Take a family r_α in ω^ω, α < ω₁, such that for every g some r_α differs from g everywhere. This uses the classical eventually-different characterization of cov(M) recalled by Weiss, closing under finite modifications. Also fix an unbounded family u_α of the same size. Assign distinct binary reals z_α. Fix a bijective coding of pairs (finite binary string, natural number) by naturals, and let π read the second entry.

Recursively choose strictly increasing sequences a_α of integers exceeding u_α pointwise and eventually exceeding every earlier a_β. Require π(a_α(n)) = r_α(n) and the first entry to be a prefix of z_α of length at least n. At each n arbitrarily large codes are available, so impose the first n earlier bounds in a countable enumeration. Their ranges A_α form a scale under enumeration and are pairwise almost disjoint because distinct reals have only finitely many common prefixes.

Let K be generated in ℤ^ω by the indicators of these ranges. Every nonzero finite combination has infinite support: on the tail of any participating range with nonzero coefficient the other terms vanish. On K minus zero, listing support in increasing order and applying π entrywise is continuous. The image contains every r_α. The covers fixing the n-th value of this image admit no Rothberger selection, by the everywhere-different property. If K were Rothberger, so would be its punctured subspace, a countable union of clopen pieces defined by a nonzero coordinate. Closed heredity follows by adjoining the complement to cover members, and countable additivity follows by partitioning rows. Therefore K fails Rothberger.

## A small hull for K

Let A in Cantor space consist of all A_α together with all finite subsets of ω. Every relative open neighborhood of the finite sets misses only countably many A_α. Indeed the complement of an ambient open representative is a compact family of infinite sets, hence its increasing enumerations are pointwise bounded by compactness. Some a_α escapes that bound infinitely often, and every later enumeration does too. Cover the finite sets with half the rows and the countably many missed points with the rest. Thus A is Rothberger.

For Hurewicz take any sequence of countable open covers. Let f_x(n) be the maximum, over rows through n, of the first indices covering x. The condition f_x(n) ≤ m is open in A. By compactness of the family of subsets of size at most n, some bound b_n works on an ambient neighborhood of this family relative to A. Hence for some h(n) the bound holds whenever x has at most n elements below h(n): otherwise points violating it with longer and longer such prefixes would have a cluster point of size at most n in the compact cube, outside the neighborhood.

Using zero-based enumeration choose α with a_α(n) > h(n) on an infinite set I. For every β ≥ α, f_{A_β}(n) ≤ b_n on all but finitely many n of I. At index k take b_n for the next n in I with n ≥ k. Since f_x is increasing in the weak sense, this eventually bounds every such f_{A_β}. Enlarge the bound diagonally for the countably many remaining points. Taking initial segments of the covers proves Hurewicz.

By the [product argument of m295](../m295/README.md), L × A^r has strong measure zero for every finite r. Uniformly continuous integer word maps and countable union therefore give strong measure zero of L × K. Interleave coordinates. This group is unbounded by L and fails Rothberger by projection onto K. Its size ℵ₁ is below d, hence it is Menger: given countable open covers record the first covering index for each point in each row. A function not eventually dominated by any of these records gives finite initial selections covering every point. Second countability supplies the countable subcovers.

The forcing and cardinal characterizations are published inputs. Written argument, no full Lean or priority claim.
