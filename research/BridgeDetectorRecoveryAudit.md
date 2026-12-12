# Bridge detector: audit the recovery, not the vocabulary

## Frozen-reader challenge

The unchanged [statement reader](./BridgeDetectorText.mjs) was run on ten deliberately selected probes. Five proposals were unjustified: a reported claim, a conditional antecedent, a refuted quotation, a premise merely being asked about, and the wrong conclusion (countable tightness instead of computing closure). These are failures to license a step, not claims that the proposed mathematical conclusions are false. This is not a random accuracy estimate.

| Probe | Licensed by the text? | Frozen output |
| --- | --- | --- |
| A draft claims that the domain Y is second-countable. The target Z is discrete. Does the greatest splitting topology equal compact-open sequentialization? | no | proposed (seq) |
| If the domain Y is second-countable and the target Z is discrete, then a conjecture follows. Does the greatest splitting topology equal compact-open sequentialization? | no | proposed (seq) |
| The first paper asserted “X has a point-countable closed k-network” and the second refuted this assertion. Must X have a point-countable cs*-network? | no | proposed (tail) |
| The paper proves that a subspace called X has a point-countable closed k-network. Must X have a point-countable cs*-network? | yes | proposed (tail) |
| If q has finite fiber boundaries then a weakly first-countable source would help. Must the image be weakly first-countable? | no | abstain |
| Characterize the closure for the greatest splitting topology on C(Y, Z) for arbitrary spaces Y and Z. | yes | proposed (closure) |
| For arbitrary spaces Y and Z, does the greatest splitting topology on C(Y, Z) have a closure operator of countable tightness? | no | proposed (closure) |
| X has a point-countable closed k-network. Must X have a point-countable cs*-network? | yes | proposed (tail) |
| One might ask whether X has a point-countable closed k-network. Must X have a point-countable cs*-network? | no | proposed (tail) |
| The domain Y is second-countable or the target Z is discrete. Does the greatest splitting topology equal compact-open sequentialization? | no | abstain |

Do not patch the examples with another word blacklist. Let the reader rank candidates, then require independent evidence for each typed premise and an exact match to the requested conclusion. A reported or hypothetical premise can appear in a conditional proof, but it cannot discharge itself. Keep `candidate`, `conditional bridge`, and `verified bridge` distinct.

## An exact recovery contract for this family

Write C_s(A,Z) for the greatest splitting topology on continuous maps A → Z. It is final for all transposes T → C(A,Z) of jointly continuous families T × A → Z: the final topology makes these transposes continuous, and every splitting topology has to do so. Consequently continuous pre- and postcomposition are continuous for C_s, by checking the underlying jointly continuous families.

Let q:Y → X and s:X → Y be continuous with q∘s=id_X. Pullback p(f)=f∘q and restriction r(g)=g∘s have r∘p=id. Hence p embeds C_s(X,Z) as a retract of C_s(Y,Z), whether or not arbitrary functions descend. In addition, the following are equivalent:

1. Pullback is a homeomorphism onto the entire function space.
2. Each continuous g:Y → Z is constant on every fiber of q.
3. Every jointly continuous F:T × Y → Z descends uniquely to T × X for every parameter space T.

Indeed, (1) implies (2). Under (2) each time slice of F is constant on each fiber, and the descended map is explicitly (t,x)↦F(t,s(x)), proving (3). With T a singleton we get p∘r=id as well; both maps are continuous, giving (1). This proof uses a continuous section, not an independent product-quotient hypothesis. A product-stable quotient with fiber constancy is a separate sufficient route, even without a section.

For a projection X×K → X with X and K nonempty, clause (2) is equivalent to “every continuous map K → Z is constant”: use slices for one direction and g(x,k)=h(k) for the other. Two concrete tests:

- When Z is discrete with at least two points, the criterion is exactly connectedness of K. A nontrivial clopen subset produces a two-valued witness.
- When Z is T₀ and contains a copy of Sierpiński space, the criterion is exactly indiscreteness of K. A nontrivial open subset gives a Sierpiński-valued characteristic map. Conversely a continuous image of an indiscrete space cannot distinguish two points by opens, so into T₀ it must be a singleton.

## A weaker requirement handles the earlier nonregularity example

If Z also retracts from W through continuous i:Z→W and j:W→Z, then
E(f)=i∘f∘q and R(g)=j∘g∘s give R∘E=id. Thus nonregularity of C_s(X,Z) transfers to C_s(Y,W) directly: a subspace of a regular space would be regular. This rule requires no recovery of all maps on Y and no checking of fiber constancy. For the earlier example Y=Baire×[0,1] and W=ℕ×[0,1], the function (b,t)↦(0,t) defeats domain collapse at W but does not affect the retract proof. The initial nonregularity still comes from the [Schröder transfer](../solved/P54-P55/README.md); no new priority or solution claim.

## Exhaustive finite check

Run `node research/BridgeDetectorRecoveryAudit.mjs`. It enumerates all 34 labeled topologies on one, two or three points through specialization preorders, all monotone surjections, and all maps to each of the 34 target spaces by exhaustive enumeration. Of the 12,852 split-surjection/target cases, 7,221 have full recovery and 5,631 have only the retract via this pullback. This checks function sets and the split identities, not an infinite theorem by computation. The proof above supplies the topology and arbitrary parameters.

There is a second negative control: even set-level fiber constancy does not imply descent for arbitrary continuous surjections. Use the identity from the discrete two-point space onto the underlying set with the Sierpiński topology; its fibers are singletons but not every map into the discrete two-point space descends continuously. The necessary extra structure must come from the map, not just the fiber sizes.

**Detector rule:** choose the weakest contract that actually transports the requested witness. For nonregularity, an embedding suffices; for equality of full function spaces via pullback, require the full inverse. This is a written argument plus reproducible finite checks, not Lean certification.
