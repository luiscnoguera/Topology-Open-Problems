# P42: compact attachments, even without a boundary selector

**Theorem.** If $Y$ is regular Hausdorff, $M$ is compact Hausdorff,
$B$ is closed in $M$ and $g:B\to Y$ is continuous, then the adjunction
$X=Y\cup_g M$ has exactly the same sr-paracompactness levels as $Y$.
This includes nonmetrizable $M$ and does not impose any selector on the
closed attaching subset. The two extensions below isolate the
mechanism on each side.

## Downward with compact attaching image

In fact this direction only requires normal Hausdorff $M$ and compact
$K=g[B]\subset Y$. If $B$ is empty, use the disjoint-sum argument;
otherwise let $\mathcal U$ be any open cover of $Y$. By regularity and
compactness of $K$, there are finitely many open sets $V_i$ covering $K$
and original labels $U_i\in\mathcal U$ with $\overline{V_i}^Y\subseteq U_i$.
Put $F_i=g^{-1}(\overline{V_i}^Y)$, closed in $M$.

For each set of indices $J$ with $\bigcap_{i\in J} F_i=\varnothing$,
the complements of those $F_i$ cover $M$. A finite closed shrink of
that cover, followed by taking complements, gives open neighborhoods
of the $F_i$ with empty intersection for this same $J$. Intersect all
these neighborhoods for each $i$, including $M$ when it has no
constraint. There are only finitely many constraints. We get open
$O_i\supseteq F_i$ such that **every simultaneous intersection**
of the $O_i$ can occur only if the corresponding $F_i$ have a common
point. This is `finite_nerve_swelling` in Lean. Controlling only pairs
would not be enough.

Put $T_i=O_i\cap(M\setminus(B\setminus g^{-1}V_i))$ and $O=\bigcup_i T_i$,
an open neighborhood of $B$. Assign a single point shadow to every
$t\in O\setminus B$: if $J(t)=\{i:t\in T_i\}$, choose
$b_t\in\bigcap_{i\in J(t)}F_i$ and set $\sigma(j(t))=g(b_t)$.
Then the shadow belongs to **all** $U_i$ for $t\in T_i$.
Use the identity on $Y$, and choose any shadow in $Y$ outside $O$.
No continuity of this shadow is claimed or needed.

For the fenced cover construction of
[P42-metrizable-adjunction.md](P42-metrizable-adjunction.md), choose
the same $B\subset G_0,\ldots,G_m$ with $\overline G_m\subset O$.
The paired sets now have parts $V_i$ and $T_i\cap G_0$ and so shadow
into $U_i$. Cover the remaining base by the open sets $U\setminus K$,
$U\in\mathcal U$, with empty attachment parts; they also stay in the
initial layer and shadow correctly. The good attachment-only labels
are the open subsets of individual $T_i$; the bad labels are again
outside $\overline G_m$. Impose the same finite layer guards.
The guarded path lemma then applies verbatim with this new shadow.
Restrict the locally finite refinement to $Y$ at the original level.

## Upward with compact fibers of a closed attaching map

More generally, suppose $M$ is paracompact Hausdorff and
$g:B\to Y$ is closed with countably compact fibers (empty fibers
allowed). The upward transfer holds with no selector. Start with
the open pieces $V_i$ on the base and their assigned ambient targets
$D_i$ as in the metrizable adjunction proof. Construct the same
locally finite open expansion $A_i$ of $L_i=g^{-1}V_i$ in $M$.
Use
$$
 T_i=A_i\cap (M\setminus (B\setminus L_i))\cap j^{-1}D_i
$$
to get the correct open traces. These pieces do not necessarily have
their closures controlled along all of $B$, so the earlier
local-finiteness proof does not apply unchanged.

At each $y$, the countably compact set $g^{-1}(y)$ meets only
finitely many $\overline{T_i}$ since these are locally finite. Indeed,
otherwise choose distinct indices and a point of the fiber for each.
No point belongs to infinitely many closures, and the resulting
infinite set in the fiber has no accumulation point, a contradiction.
Take a finite set $I_0$ including these indices and the ones that meet
a chosen small base neighborhood $Q_0$ of $y$. Form the closed set
$L=\bigcup_{i\notin I_0}\overline{T_i}$. Shrink the base neighborhood to
$Q=Q_0\setminus g[L\cap B]$. The image removed is closed and misses $y$.
As before the paired neighborhood with attachment part
$M\setminus((B\setminus g^{-1}Q)\cup L)$ now meets only $I_0$.
The residual attachment-only family is supplied by the same
paracompact refinement with subordinate closures disjoint from the
attaching subset. This proves the upward direction. In the theorem
above the attaching map is closed with compact fibers by compactness
and Hausdorffness.

## A real difference from the selector theorem

Take $M=\beta\mathbb N$ and $B=\beta\mathbb N\setminus\mathbb N$.
A set-theoretic retraction onto $B$ continuous at every point of $B$
would be continuous everywhere, since the remaining points are
isolated. Its image would be separable (the image of the dense
$\mathbb N$ is dense in the image). But $B$ has an uncountable
pairwise disjoint family of nonempty clopens: take the images of
an infinite almost disjoint family indexed by binary branches
(each branch gives the set of its finite initial segments).
Thus no such selector exists, and the compact attachment theorem
goes beyond the earlier sufficient condition.

Consequently a compact, possibly nonmetrizable, gluing cannot
produce the strict jump at 3 or any higher level over a $5/2$-sr base.
This still does not decide P42 without a construction hypothesis.
Lean checks the finite simultaneous swelling and the previous
guarded recovery lemmas; the adjunction theorem is a written proof.

## Further extension: closed attaching maps, with no compactness requirement

**Theorem.** Let $M$ be paracompact Hausdorff, let $B$ be closed in $M$,
and let $g:B\to Y$ be continuous and closed into a Hausdorff base.
Then $Y\cup_g M$ and $Y$ have exactly the same levels. In particular
neither a noncompact attachment nor noncompact fibers alone escape
the invariance. We use the classical theorem that a closed continuous
image of a paracompact Hausdorff space in a Hausdorff space is
paracompact (also stated in [Ishii, p. 760](https://www.jstage.jst.go.jp/article/pjab1945/43/8/43_8_757/_pdf#page=4)).
Thus the closed seam image $K=g[B]$ is paracompact Hausdorff.
The following gives both transfers, neither using fiber compactness.

**Locally finite swelling with a common witness.** For a locally
finite indexed family of closed sets $(F_i)$ in $M$, let
$H_t=M\setminus\bigcup_{i:t\notin F_i}F_i$. This is open, contains
$t$, and meets no $F_i$ missing $t$. Take an open star refinement
$\mathcal R$ of the cover by the $H_t$, which exists in a
paracompact Hausdorff space. Put $O_i=E_{\mathcal R}(F_i)$.
For any $z$, take $R_0\in\mathcal R$ containing $z$, and choose
$t$ for which $E_{\mathcal R}(R_0)\subseteq H_t$. For **every** $i$
with $z\in O_i$, some member of $\mathcal R$ containing $z$ meets
$F_i$ and belongs to this star; therefore $t\in F_i$.
This is one simultaneous witness, even if the index set is large.
Only the finite normal-space version of this swelling is audited
in the accompanying Lean module.

**Downward.** For an arbitrary base cover $\mathcal U$, use
paracompactness and regularity of $K$ to choose a locally finite open
cover $(W_i)$ of $K$ with $\overline W_i^K\subseteq U_i\cap K$,
$U_i\in\mathcal U$. To obtain this, first choose small open neighborhoods
with subordinate closures, then take a locally finite refinement.
Extend each $W_i$ to an open $V_i\subseteq U_i$ in $Y$ with trace
$W_i$ on $K$. The family of $\overline W_i^K$ is locally finite;
pulling back and using that $B$ is closed gives a locally finite
closed family $F_i=g^{-1}(\overline W_i^K)$ in $M$.
Use the swelling just proved in place of the finite swelling.
Set $T_i=O_i\cap(M\setminus(B\setminus g^{-1}W_i))$.
At each point of $\bigcup_i T_i\setminus B$, the common witness
is in all corresponding $F_i$ and thus in $B$ (at least one
index occurs). This defines the same point shadow as before.
The fenced proof now needs only the same finitely many **layers**,
not finitely many labels. The sets $U\setminus K$ cover the rest of
the base and have empty attachment parts.

**Upward.** Use $(V_i)$ for the locally finite base refinement with
assigned ambient star targets $D_i$. On $K$ shrink its restriction to
an open cover $(W_i)$ satisfying $\overline W_i^K\subseteq V_i\cap K$.
This is the ordinary shrinking lemma for a locally finite open cover
of a normal space. Replace $V_i$ by
$V_i'=V_i\setminus(K\setminus W_i)$. These pieces still cover $Y$,
lie in $D_i$, and agree with $V_i$ away from $K$.
As before take a locally finite open expansion $A_i$ in $M$
of the traces $L_i=g^{-1}W_i$. By normality choose open $N_i$
containing $g^{-1}(\overline W_i^K)$ with closure disjoint from the
closed set $B\setminus g^{-1}V_i$. The attachment parts
$$
 T_i=A_i\cap N_i\cap (M\setminus(B\setminus L_i))\cap j^{-1}D_i
$$
now have the required trace and satisfy
$\overline T_i\cap B\subseteq g^{-1}V_i$. At $y$, choose $Q$ meeting
only finitely many **original** $V_i$. The closed union of all other
$\overline T_i$ misses $g^{-1}Q$, and the paired neighborhood from the
previous proof again controls local finiteness. The residual is
handled by subordinate closures off $B$, exactly as before.
This finishes the all-cover proof without a continuous retraction,
a boundary selector, or a compactness hypothesis.

**Detector replay.** On the finite closed shrinking step used in
`finite_nerve_swelling`, the typed detector at `dd9b452a` found
`exists_iUnion_eq_closed_subset` at rank 1 and Lean checked the
term. Exact goal and output are in `P42CompactAttachment.detector.txt`.
