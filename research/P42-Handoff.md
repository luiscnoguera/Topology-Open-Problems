
## P42: relative finiteness checkpoint

See research/P42-relative-finiteness.md (P42 remains partial). Closed
surjections onto paracompact bases yield 5/2-sr with merely relatively
feebly compact (ambiently bounded) fibers. A countable ambient decomposition
gives 7/2-sr, or 5/2-sr with countable paracompactness. The quotient transfer
at all levels extends to countably compact fibers by counting closure
contacts, not just pointwise label contacts. No new unrestricted strict
level is decided.

## Compact factors and open perfect maps

Read P42-compact-product.md. Every half-integer level is preserved and
reflected by open perfect maps; the upward direction, including the
full all-cover statement, is Lean audited. The compact product iff
is also Lean audited. Finite fibers preserve the integer levels by
finite splitting of the inverse image of the point center (written).
A fixed horizontal integer star need not lift to any nonempty
open vertical patch at the same level. This fixed-cover obstruction
is not a space-level strict example. The witness at 3 versus 5/2
must still be constructed or ruled out without additional hypotheses.

## Metrizable adjunctions (no open map or retraction needed)

See P42-metrizable-adjunction.md. Both directions preserve **every** level
when a metrizable space is attached along a closed subset to the base.
The general condition is a paracompact Hausdorff attachment with a
set-theoretic selector continuous at every attaching point. Downward:
a finite fence controls all star paths at the original depth and preserves
point versus member centres; upward: exact open trace extensions and
a closed-contact buffer allow local finiteness across the entire seam.
Upward also iterates in the final topology along arbitrary ordinal chains.
Lean verifies the fence recovery and the closed-contact buffer, not the
whole quotient argument. This blocks metric-cell gluing as a way to
manufacture the 3 versus 5/2 gap over a 5/2-sr base. Try constructions
with a nonparacompact attachment or without a boundary-continuous selector.
