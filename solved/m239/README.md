# m239 · Two γ-sets from one chain of partial assignments

**Visual proof**

- [m239: Two gamma-sets and the disagreement map](https://raw.githubusercontent.com/luiscnoguera/Topology-Open-Problems/1dbc0b7b322a9005823571d72a7c15de49970c23/media/proof-series/m239-visual-proof.mp4)


Luis Noguera · [Chapter 9, Problem 6.5, draft p. 97](https://carmamaths.org/resources/jon/Preprints/Books/Open%20Probs%20in%20Top/open2.pdf#page=107).

If X and Y are Rothberger sets of reals and X is Hurewicz, must their product be Rothberger?

**No under CH, even with two γ-sets and a non-Menger product.** Thus the implication is not provable in ZFC. Under Borel's conjecture both factors are countable, since Rothberger implies strong measure zero by using covers of prescribed small diameters. The implication then holds. See [Laver, On the consistency of Borel's conjecture](https://doi.org/10.1007/BF02392416) for the consistency background.

## Method and antecedents

The CH result is due to Miller, published with Tsaban and Zdomskyy, [Selective covering properties of product spaces, II: γ spaces](https://u.cs.biu.ac.il/~tsaban/Pdf/PublishedBackUp/GammaprodsBU.pdf), Theorem 3.2. [Miller's proof](https://people.math.wisc.edu/~awmille1/res/prod.pdf) uses an Aronszajn tree and strong separation of incomparable conditions. We retain the two opposite completions and the disagreement map. The project argument replaces the tree by **one chain modulo finite changes**. Enlarging each test set by all finite edits allows the moving-prefix method of [m421](../m421/README.md). No priority claim.

## Construction

Work in Cantor space, identified with a compact subset of the real line. A condition p assigns bits on part of ω, leaving infinitely many coordinates D(p) free. A stronger condition q retains all but finitely many assignments of p, including their values. For i = 0,1, let c_i(p) fill the free positions with i. Let Q_i(p) consist of **all finite changes** of c_i(p), even at assigned positions.

Under CH schedule all triples consisting of a side i, a sequence of countable families of ambient open sets and a function g in ω^ω in ω₁ stages. This covers all relevant sequences on any final subspace, since relative opens have ambient representatives and ω-covers admit countable ω-subcovers by applying Lindelöfness in every finite power.

Start with the empty assignment. At each countable limit take a common strengthening. Explicitly take a cofinal sequence p_n and choose increasing cutoffs k_n so that above k_n the assignments of p_n extend those of every p_j with j ≤ n. Choose k_{n+1} large enough also to leave a free position of p_n in [k_n,k_{n+1}). Use p_n on that block. The resulting assignment is as required.

At stage α with condition p = p_α add Q_j(p) to side j for both j. Let C be the countable set accumulated on the scheduled side i. If any row of the scheduled families misses a finite test in C (no member contains that finite set), this sequence cannot be a sequence of ω-covers in the end. In that case simply thin D(p) to an infinite set whose increasing enumeration exceeds g pointwise, filling all discarded positions with i.

Otherwise enumerate C. Start a₀ = 0. In row n select U_n containing the first n points of C and every sequence obtained by putting an arbitrary prefix of length a_n before the tail of c_i(p). These are finitely many tests in C. By openness there is b_n > a_n such that every point agreeing with c_i(p) on [a_n,b_n) belongs to U_n. Choose t_n in D(p) above both b_n and g(n), and put a_{n+1} = t_n + 1. For p_{α+1} leave precisely the t_n free and fill the remaining free positions with i.

Every point added later on side i agrees with p_{α+1} on its domain except for finitely many coordinates. Hence it agrees with c_i(p) on all but finitely many tested blocks. Earlier points are covered eventually by enumeration. Thus when the rows really are ω-covers of the final side, the chosen sets cover each point eventually. Infinitely many distinct sets occur since no chosen set contains the entire side. Both final sides X and Y satisfy S₁(Ω,Γ).

## Failure on the product

For x in X and y in Y, compare the two stages of introduction. On the free set of the later condition, all but finitely many coordinates were free at the earlier stage too. Thus x and y disagree infinitely often. The increasing enumeration e(x,y) of their disagreements is continuous, since each entry is determined by a finite prefix at the given pair.

At each successor stage the two unedited opposite completions disagree exactly on the free set. The image therefore exceeds every prescribed g pointwise. In row n take the increasing open cover by e(x,y)(n) ≤ k, k in ω. Any finite selections are defeated by a pair exceeding the row maxima (use zero for an empty selection). This proves failure of Menger and hence of Rothberger.

For clarity, γ implies Rothberger: divide the original rows into infinitely many infinite blocks. If any block permits finitely many choices from distinct rows covering the space, finish immediately. Otherwise the finite unions of choices from distinct rows of a block form an ω-cover. Select a γ-cover from these block covers and unpack the choices. For Hurewicz use finite unions in each row without a finite subcover. To ensure eventual coverage by row even if equal unions recur, use the stronger indexed conclusion proved above. This gives both hypotheses, and actually both on each factor.

[Lean scope](../../research/Selection-audit.md). The CH recursion is written mathematics.
