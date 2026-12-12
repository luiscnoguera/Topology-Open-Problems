# P42: finite star levels are invariant under metrizable adjunctions

## Statement and scope

Let $M$ be metrizable, $B$ a closed subset, $g:B\to Y$ continuous,
and $X=Y\cup_g M$ the adjunction with the quotient topology. At every
positive integer point-centred level and at every half-integer
cover-member-centred level, $X$ is sr-paracompact at that level if and
only if $Y$ is. No retraction $X\to Y$ and no open map are assumed.
An arbitrary disjoint sum of metrizable attachments is allowed, since the
topological sum of metrizable spaces is metrizable.

More generally the result holds for paracompact Hausdorff $M$ if
there is a set-theoretic retraction $s:M\to B$ continuous **at every
point of $B$**. It need not be continuous on any entire neighborhood
of $B$. When $B=\varnothing$ this is simply a disjoint sum with a
paracompact space, handled separately. The two directions are proved
below for actual locally finite **open** refinements and arbitrary
open covers. In particular no strict higher level of P42 can arise by
attaching metric cells to an already $5/2$-sr base.

## Conventions and metric selector

Write $j:M\to X$ for the canonical map and identify $Y$ with its
closed embedded copy. An open set of $X$ is equivalently a pair of
opens $Q\subseteq Y$, $T\subseteq M$ with $T\cap B=g^{-1}Q$;
the actual set is $Q\cup j[T\setminus B]$.
In particular $M\setminus B$ embeds as the open complement of $Y$.
For a given open $Q\subseteq Y$ its trace extends by taking
$T=M\setminus(B\setminus g^{-1}Q)$, proving the embedding assertion.

For $b\in B$, put $s(b)=b$; elsewhere in the metric case choose
$s(t)\in B$ with $d(t,s(t))<2d(t,B)$. At a boundary point $b\in B$
the inequality $d(s(t),b)\le 3d(t,b)$ proves continuity there.
The shadow map $\sigma:X\to Y$, identity on $Y$ and given by
$g(s(t))$ at $j(t)$ outside $Y$, is a set map, not a claimed
continuous retraction.

For an open cover $\mathcal U$, $E_{\mathcal U}(A)$ is the union
of members meeting $A$; a level $m$ uses $E^m(\{x\})$ and a
level $m+1/2$ uses $E^m(C)$ for $C\in\mathcal U$.

## Downward: finite fences prevent false shortcuts

Given an arbitrary open cover $\mathcal U$ of $Y$, let $O$
be the union of the open sets $T\subseteq M$ with
$(g\circ s)[T]\subseteq U$ for some $U\in\mathcal U$.
Continuity at $B$ implies $B\subseteq O$. Choose opens
$G_0,\ldots,G_m$ in $M$ with $B\subseteq G_0$,
$\overline G_i\subseteq G_{i+1}$ for $i<m$, and
$\overline G_m\subseteq O$. This uses normality of $M$ a finite
number of times. Let $\widehat G_i=Y\cup j[G_i\setminus B]$.

Create an open cover $\mathcal H$ of $X$ as follows:

1. For each $U\in\mathcal U$, include the paired open set with
   base part $U$ and attachment part
   $G_0\cap\operatorname{int}_M((g\circ s)^{-1}U)$. The trace is
   exactly $g^{-1}U$ by continuity at $B$. Its shadow is in $U$.
2. Cover $M\setminus B$ by all open sets $Q\subseteq M\setminus B$
   satisfying both requirements:
   * Either $Q$ lies in a single open set from the definition of $O$,
     or $Q\subseteq M\setminus\overline G_m$.
   * For each $i<m$, either $Q\subseteq G_{i+1}$ or
     $Q\subseteq M\setminus\overline G_i$.
   Include their images $j[Q]$. These requirements are simultaneous
   refinements of finitely many genuine open covers of $M\setminus B$,
   so the chosen sets still cover that whole subspace.

A member of $\mathcal H$ that meets $\widehat G_i$, $i<m$,
stays in $\widehat G_{i+1}$, and its entire shadow lies in one
$U\in\mathcal U$. A member meeting $\widehat G_m$ also has its
entire shadow in some $U\in\mathcal U$. These statements follow
from the two guards; the paired sets already lie in $\widehat G_0$.

Now follow an $m$-step star path starting at $y\in Y$ back
towards its centre. The $k$-th step ends in $\widehat G_k$.
Mapping the path by $\sigma$ preserves each of its steps in
$\mathcal U$. Thus for a point centre $a\in X$,
$Y\cap E_{\mathcal H}^m(\{a\})\subseteq
E_{\mathcal U}^m(\{\sigma(a)\})$.
For a member centre $C\in\mathcal H$, if
$Y\cap E_{\mathcal H}^m(C)\ne\varnothing$, then $C$ meets
$\widehat G_m$, so its **whole** shadow lies in a single
$U_C\in\mathcal U$. This gives
$Y\cap E_{\mathcal H}^m(C)\subseteq E_{\mathcal U}^m(U_C)$.
In particular the member centre does not cost an additional star
step or a separate target for each path.

Apply the given level on $X$ to $\mathcal H$, restrict the open
locally finite refinement to $Y$, and drop empty restrictions.
This proves the downward direction without a continuous quotient
map, a closed-map theorem, or any bound on the glued fibers.

## Upward: extend the old pieces before adding new ones

Fix an open cover of $X$ and use the level on $Y$ for its
restriction to $Y$. Any star path in the restriction lifts to a
path in the original cover without increasing its length; choose
an original member for each restricted member used. Thus the result
is a locally finite open cover $(V_i)$ of $Y$ and for each $i$
an assigned open ambient target $D_i\subseteq X$ at the same level,
with $V_i\subseteq D_i\cap Y$. For a half level choose an original
cover member for the restricted centre as well.

Put $L_i=g^{-1}V_i\subseteq B$. This indexed family is locally
finite in $B$. In $M$, since $B$ is closed, the open
neighborhoods meeting only finitely many $L_i$ cover $M$.
Take a locally finite open refinement $(R_k)$ of that cover.
Define $A_i=\bigcup\{R_k:R_k\cap L_i\ne\varnothing\}$.
Then $A_i$ is open, contains $L_i$, and the family $(A_i)$ is
locally finite: near any point only finitely many $R_k$ occur,
and each of those meets only finitely many $L_i$.

Set
$$
 T_i=A_i\cap\operatorname{int}_M(s^{-1}L_i)\cap j^{-1}D_i.
$$
Continuity at $B$ gives $T_i\cap B=L_i$ and
$\overline{T_i}\cap B\subseteq\overline{L_i}^{B}$.
Indeed, at $b\in B\setminus\overline{L_i}^{B}$, the map $s$
sends some neighborhood of $b$ into $B\setminus\overline{L_i}^{B}$.
The paired opens $\widetilde V_i=V_i\cup j[T_i\setminus B]$
therefore extend exactly $V_i$, remain inside $D_i$, and cover $Y$.

Local finiteness in the open complement of $Y$ comes from the
local finiteness of $(A_i)$. At $y\in Y$, choose an open
$Q\subseteq Y$ meeting only the finite set $I_0$ of indices
of $(V_i)$. The closed set
$K=\bigcup_{i\notin I_0}\overline{T_i}$ misses $g^{-1}Q$:
that latter set is open in $B$ and misses all $L_i$ with
$i\notin I_0$. The union is closed because the closures are
locally finite. Hence the paired neighborhood with parts $Q$
and $M\setminus((B\setminus g^{-1}Q)\cup K)$ meets only the
$I_0$ pieces. This step controls all points glued over a
neighborhood at once.

Finally cover $M$ by $\bigcup_i T_i$ together with
$j^{-1}U\setminus B$ for the original covering sets $U$.
In regular paracompact $M$ choose a locally finite open cover
whose **closures** refine these sets (first choose small open
neighborhoods with subordinate closures, then apply paracompactness).
Keep the pieces assigned to a set $j^{-1}U\setminus B$ and take
their images under $j$. They cover every still uncovered point,
and their closures in $M$ have closed union missing $B$.
They are therefore locally finite on the open complement and
miss one entire open neighborhood of $Y$. Each retained piece
lies in an original cover member $U$, which itself lies in every
allowed level at a suitable seed (for a point centre choose any
point of nonempty $U$, and use $m\ge 1$). This finishes the
upward direction.

## Consequences and controls

* The statement is genuinely beyond retractions. Glue an interval
  along its two endpoints to the two distinct points of a discrete
  base. The resulting space is an interval, so no retraction onto
  those two points exists. Without the finite fence, a middle open
  interval can meet both collars and manufacture a false short path.
  This is a method control, not a strict sr example.
* If $Y$ is Tychonoff, so is $X$. Points are closed by the quotient
  criterion. To separate $y\in Y$ from a closed $F\subset X$,
  first separate $y$ and $F\cap Y$ by a continuous function on
  $Y$. Prescribe its composition with $g$ on $B$, and zero
  on $j^{-1}F$. These agree on the overlap and paste continuously
  on the closed union, so Tietze extension on $M$ gives the
  function there. For a point outside $Y$, put zero on $Y$,
  and prescribe zero on $B\cup j^{-1}F$ and one at the point
  in $M\setminus B$, again using Tietze. This shows the theorem
  applies inside the class in P42.
* **Iterated upper bound.** Start with $Y_0$ at a given level, attach
  such spaces at each successor, and at a limit equip the increasing
  union with the final topology of its stages. The resulting space
  still has that level. Fix one open cover of the entire union;
  at stage zero assign centres in it by the restriction/lift argument.
  At successors use the upward proof with the fixed assigned
  targets restricted to the stage; new pieces lie in a member of
  the fixed cover. Every old piece keeps its exact trace and every
  new piece misses the old stage. At a limit take unions of the
  extensions of each indexed piece. They are open by the final
  topology and have the prescribed traces. To see local finiteness
  at a point born at a stage, pick an open neighborhood meeting
  only a finite set of indices there. At each successor the
  displayed paired neighborhood extends exactly that trace, avoids
  all other extended pieces, and can also avoid the new family
  by deleting its closed union of closures in the attachment
  (which misses $B$). Take unions of these compatible open
  neighborhoods at limits. The eventual neighborhood still meets
  only the original finite set. This includes relative CW-style
  constructions with their final topology. No downward assertion
  is being made here for arbitrary transfinite adjunctions.

## Lean audit and unresolved question

`P42MetrizableAdjunction.lean` verifies the guarded path induction,
point- and member-centred recovery at the same iteration count, and
the global avoidance of locally finite closed contacts. The quotient
topology, construction of metric shadows, locally finite extension,
and iteration arguments above are written proofs, not claimed as
fully formalized.

This excludes another way of producing a space that is 3-sr but not
5/2-sr. It does **not** settle that jump for arbitrary Tychonoff spaces.
To find a strict example by gluing, one must break at least one of
the actual recovery mechanisms: the attachment's paracompactness or
control of shadows at the attaching subset (or use a different
topology than the adjunction topology).

The detector's typed mode was run on the two actual seam-management
goals (preservation of local finiteness by closures and closedness of
the locally finite union). At detector revision
`dd9b452a46879e386812957fa04b52b9cfdd921f`, both returned a checked
first-ranked Mathlib term; the exact goals and output are stored in
`P42MetrizableAdjunction.detector.txt`. It supplied packaging lemmas,
not the adjunction theorem.
