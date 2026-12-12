# Compositional bridge reader

The preceding scoped replay used keyed, human translations. This entry point accepts a small controlled prose grammar and sorted predicates without an ID or exact-statement lock. It splits implications, equivalences, premise alternatives and conjunctive conclusions into explicit obligations; it refuses ambiguous or only partly recognized syntax. Elementary quantified noun phrases introduce fresh, bound witnesses. It does not infer unstated book-chapter conventions from the wording.

The search instantiates reusable theorem templates backward from the goal, not by looking up the question title. Space, map and family names have separate sorts. When a theorem concerns a map or family already given in the statement, an anchor binds the actual map endpoints or owning space. The planner returns a trace with evidence, obligations and assumptions; it does not run Lean. Its statuses distinguish unsupported intake, parsed without a catalogue route, open premises, inconsistent inputs, and explicit resource bounds. A route conditional only on the query's given premises is not an independent certification of the source cards.

## Run it

```sh
node research/BridgeCompositional.mjs 'If U owns A and A is compact-finite and A is a family of closed sets and U is a k-space, must A be closure-preserving?'
node research/BridgeCompositional.mjs 'hcp(A) iff closurePreserving(A)'
node --test research/BridgeCompositional.test.mjs research/BridgeScopedIntake.test.mjs
git show cb55356d29f14ac4530c8860436e05f0ff72899f:research/FiftyRecoveryRegister.json > /tmp/bridge-fifty.json
node research/BridgeCompositional.mjs --register /tmp/bridge-fifty.json
```

### Using another domain

Supply a trusted JSON file to `--knowledge FILE`. It has a `vocabulary` mapping each predicate to an ordered list of argument sorts and a `templates` array. Each template has `id`, `hyps`, `out`, `source` and `evidence`. Prefix template variables with `$`; question symbols are plain names. Templates are vetted mathematical inputs, not claims extracted from arbitrary uploaded text. No registry can change the logic of splitting cases.

```json
{
  "vocabulary": { "divides": ["integer", "integer"] },
  "templates": [{
    "id": "div.trans",
    "hyps": ["divides($a,$b)", "divides($b,$c)"],
    "out": "divides($a,$c)",
    "source": "If b=am and c=bn, then c=a(mn).",
    "evidence": "elementary proof"
  }]
}
```

`node research/BridgeCompositional.mjs --knowledge divisibility.json 'divides(A,B) and divides(B,C) => divides(A,C)'`

### Elementary rules

- A k-network whose members are closed is a closed k-network; both predicates refer to the same family.
- In a k-space, a set is closed if its trace on each compact subspace is relatively closed. Agreement of the trace with a closed ambient set implies this relative closedness.
- An open continuous surjection is quotient: the image of the open preimage of a saturated set is the set itself. The input predicate `openClosedSurjection` denotes a continuous surjection.

## Measured limits

In the initial replay at commit 2d07c06, 9 of the frozen fifty raw statements parse without hand-chosen question IDs. P60, P82, P83 and P92 have open-premise routes. P85, P86, P87, P89 and P90 parse but lack a route to the whole query in this registry. The other 41 are unsupported here. The earlier 18 routes used manually reviewed translations, including partial targets, and are not comparable as automatic text coverage. This patch does not supersede those routes or add a numbered solution.

The 37 new tests include different names, map and family mismatches, direction, unsupported logic, resource bounds, composition through two quotients and independent registries for divisibility and graph reachability. These are regression controls, not a blind research benchmark. For the integrated cohort and updated counts, see [Pro intake](BridgeProIntake.md). Broader quantifier alternation, existential conclusions, contextual axioms, and selecting independently validated theorem schemas from the entire catalogue are still outside the automated prose reader.

## Incidence diagnostics in the ordinary reader

The usual prose command returns a separate `incidenceAudit` when the typed
P92 map, source and conclusion agree, or when it recognizes the m460
question. This replays a reviewed finite control. It never adds a fact,
licenses a route, or changes an unsupported intake into a parsed proof
obligation. For m460 in particular the note is available even though the
proof grammar does not cover the problem's cardinal and filter conditions.

The same command also accepts a quoted JSON `bridge-incidence.v1` packet in
place of the prose query. See [the incidence audit](BridgeIncidence.md) for
the input contract and the distinction between model controls and proofs.
