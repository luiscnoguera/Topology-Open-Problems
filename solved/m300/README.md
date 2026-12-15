# m300 · Exact versus almost linear refinements

**Visual proof**

- [m300: Linear refinements from fresh Cohen coordinates](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/333a86f4c39842ff0638277697a0221e0e8a6368/media/proof-series/m300-visual-proof.mp4)


Luis Noguera · [Chapter 9, Problem 11.2, draft PDF p. 114](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=114). Is p equal to p*, the least size of a centered family of infinite subsets of ω that cannot be refined by selecting one infinite subset of each member linearly ordered modulo finite differences?

**Independent, relative to ZFC.** The published answer is due to Machura, Shelah and Tsaban, [The linear refinement number and selection theory](https://arxiv.org/pdf/1404.2239), Definition 1.1, footnote 1 and the discussion following it. Their lr equals p*: choose for each member A a refining B almost contained in A and replace B by B ∩ A. Finite deletions preserve all almost comparisons. The converse is immediate.

## Direct countable-stage argument for the separation model

We give the argument to make explicit why the selected subsets can respect all future constraints at once. Work over CH and add ℵ₂ Cohen reals by the finite support product of finite partial functions from ω to ω. The ccc preserves cardinals. Each real has a name on countably many coordinates by countable maximal antichains. The old functions are unbounded: any name for a function lives in a countable subforcing. Enumerate its conditions paired with integer thresholds. For each pair choose a fresh integer above the threshold and extend the condition to decide the value there. Put a larger old value there. Density yields infinitely many wins. Thus b = ℵ₁ and p = ℵ₁ by p ≤ b. For the latter inequality replace a family of functions by increasing majorants and use the centered sets of pairs (n,m) with m ≥ f(n), together with the tails n ≥ k. A pseudointersection yields an eventual bound at k by the second coordinate of a chosen pair with first coordinate ≥ k. Countable centered families have pseudointersections by diagonalization.

Let (A_α : α < ω₁) be centered, repeating members if necessary. Their names together use at most ℵ₁ coordinates. Reserve distinct fresh Cohen coordinates c_α. At stage α let D_n be the decreasing finite intersections of the earlier chosen B's and A_α, exhausting these countably many constraints with A_α included throughout. Maintain centeredness of all A's together with the B's. In the intermediate extension containing the A's and earlier reserved reals, enumerate each D_n increasingly. Take the c_α(n)-th element of D_n for every n to form B_α. This is contained in A_α and almost contained in every earlier B. For each finite intersection H of A's and earlier B's, D_n ∩ H is infinite. For every bound one can prescribe an unused coordinate n of the Cohen real to pick an element of H above that bound. These dense requirements ensure the induction, even for uncountably many H. At limits every finite test already occurred. Thus p* > ℵ₁.

For equality under CH, p ≤ p* since a common pseudointersection refines by finite deletion. The following upper bound gives equality.

The consistency result and Cohen model are credited to the cited literature. The coordinate proof here gives a direct reconstruction. No scientific priority or Lean claim.

For an elementary upper bound avoiding the published inequality, take the Fubini square W of a free ultrafilter U on ω. A set belongs to W if its vertical sections belong to U for U-many indices. Any infinite set almost contained in every member would contradict the ultrafilter property by splitting that set in two. In a linear refinement all members must belong to W: otherwise a refining member almost contained in the complement of one of them contradicts comparability. For each n choose a refining member almost contained in the tail of rows beyond n. No member lies almost below all these choices since it would have only finite sections. Thus these choices are coinitial, which supplies a common pseudointersection by countable diagonalization, impossible. Consequently p* ≤ c.
