# P84: audited conditional solution under transitive contact

This is a conditional ZFC result, not a solution to unrestricted P84.
It builds on [the cross-fiber limit criterion](P84CrossFiberLimits.md).

Let f:M → Y be a continuous closed surjection from a metric space to a
Hausdorff space, with each noncompact fiber already countable (the mixed
normal form). In a fiber at y, join a to b when they are equal, or when
(a,b) is a limit in M² of pairs in the same fiber with label different
from y. Assume this relation is transitive on each noncompact fiber.

**Result.** There is a closed continuous countable-to-one metric
presentation of Y. In the separable-source case the result, including
the metrizability of the constructed source, is checked within Lean.
Without separability Lean checks the Hausdorff perfect factor and
the countable-to-one closed map; classical perfect-image metrization
completes the written proof.

## Construction and audit boundary

* Collapse every compact fiber to one point.
* Inside each noncompact fiber use the classes of the reflexive
  transitive joint-contact relation. Joint contact is symmetric.
  When a sequence of partners of a converging sequence comes from this
  closure relation, approximate each pair by a genuine pair over a label
  different from y. Closedness of f gives a convergent subsequence of the
  lifted partners. This recovers a contact pair in the same fiber.
  In particular, each relation class is compact.
* Closedness of the collapse is checked on a saturation. For limits
  across fibers, the two lifts from each common label converge along
  a subsequence to a contact pair; inside one fiber, compactness or the
  contact subsequence argument gives the needed witness. Hence the
  quotient is perfect and Hausdorff. The induced map is continuous,
  closed and onto; each compact original fiber contributes one class
  and each countable noncompact fiber contributes at most countably many.
* For a second-countable metric source, take finite unions of elements of
  a countable base, and use as quotient neighborhoods the labels whose
  entire compact fiber lies in such a union. Compactness gives a countable
  base downstairs. Normality descends by saturated open shrinkage, and
  Urysohn metrization supplies the metric in Lean. Every separable metric
  source is second-countable.
* In general, use Stone--Morita--Hanai, as stated in Ceder,
  [Some generalizations of metric spaces, Theorem 7.1](https://msp.org/pjm/1961/11-1/pjm-v11-n1-p08-s.pdf#page=12).
  The boundary of every collapse fiber is a closed subset of a compact
  class and hence compact. The collapse is closed, continuous and onto,
  so the theorem applies. This general metrization step is not asserted
  to be formalized in this file.

A sufficient test for the hypothesis is also checked in Lean: if for
every epsilon>0 only finitely many original fibers have diameter at least
epsilon, all cross-contacts are diagonal. This test applies to the
rational-vertex decoration from [the staged construction](P84StagedRecovery.md).
For an instance that genuinely compresses an uncountable compact fiber,
attach one copy of Cantor space at an irrational point of the metric main
copy in that example. Identify one Cantor point with the original lift
of the irrational and send the whole attached Cantor space to that label.
The source remains separable metrizable (the wedge of metric spaces at
one point), and the two closed pieces of the source give a closed map.
This adds just one exceptional fiber to every diameter test, so the
hypothesis still holds. The Cantor fiber is collapsed to one point.
The rational vertices still preclude a sigma-closed-discrete ambient
G-delta hull. The example is a written instantiation, not a formalized
construction of the decorated space.

## Lean declarations

* `P84_hausdorff_perfect_factor`: Hausdorff perfect collapse and
  continuous closed countable-to-one surjection, for a general metric source.
* `P84_metrizable_factor_of_secondCountable`: the induced source is
  metrizable and the induced map is continuous, closed, surjective and
  countable-to-one, under the same contact hypothesis and a
  second-countable source.
* `transitive_contact_of_finitely_many_large_fibers`: a concrete
  sufficient hypothesis for transitivity.

Replay with the repository's pinned Lean/Mathlib setup:

```bash
export P84_BUILD="$(mktemp -d)"
lake env bash -c '
  export LEAN_PATH="$P84_BUILD:$LEAN_PATH"
  lean --root=research/P84 -DwarningAsError=true \
    -o "$P84_BUILD/P84CompactCapture.olean" research/P84/P84CompactCapture.lean
  lean --root=research/P84 -DwarningAsError=true research/P84/P84TransitiveContact.lean
'
```

The seven printed declarations and the second-countable end-to-end
declaration use only propext, Classical.choice and Quot.sound.
Transitivity is not automatic; the adjacent-arm chain in the preceding
paper still prevents promotion of P84 as an unrestricted solution.
