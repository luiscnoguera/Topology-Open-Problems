import { createHash } from 'node:crypto';
import { plan } from './BridgePlanner.mjs';

// The bridge planner accepts grounded predicates. This adapter adds checked
// syntax, explicit provenance, and separate outcomes for intake and search.
// It never promotes natural-language hits or unreviewed premises into facts.
const atomPattern = /^[A-Za-z][A-Za-z0-9]*\((?:[A-Za-z][A-Za-z0-9_]*)(?:,[A-Za-z][A-Za-z0-9_]*)*\)$/;
const checkAtom = a => {
  if (typeof a !== 'string' || !atomPattern.test(a)) throw Error('Invalid grounded atom: '+a);
  return a;
};
export const fingerprint = text => createHash('sha256').update(text,'utf8').digest('hex');

export function runScoped(query, cards) {
  if (!query || !Array.isArray(query.cases) || !query.cases.length) throw Error('Expected at least one explicitly scoped case');
  return query.cases.map(q => {
    checkAtom(q.goal);
    if (!['original-implication','reduced-obligation','special-case','component','known-control'].includes(q.scope)) {
      throw Error('Missing or unknown goal scope');
    }
    if (!q.label || !Array.isArray(q.facts) || !Array.isArray(q.askable)) throw Error('Incomplete case');
    const facts = q.facts.map(f => ({ ...f, atom:checkAtom(f.atom) }));
    const licensedInputs = new Set(facts.filter(f=>['assumed','established'].includes(f.status)).map(f=>f.atom));
    const askable = q.askable.map(checkAtom).filter(a=>!licensedInputs.has(a));
    if (askable.includes(q.goal)) throw Error('The goal itself cannot be proposed as its missing premise');
    const seen = new Set();
    const instances = cards.map(c => {
      if (!c.id || seen.has(c.id) || !c.source || !c.evidence || !Array.isArray(c.hyps)) throw Error('Invalid bridge card');
      seen.add(c.id);
      c.hyps.forEach(checkAtom);
      checkAtom(c.out);
      return c;
    });
    const result = plan(q.goal, facts, askable, instances);
    const provenance = new Map(instances.map(c => [c.id,c.evidence]));
    function annotate(tree) {
      if (!tree.theorem) return tree;
      return { ...tree, evidence:provenance.get(tree.theorem), children:tree.children.map(annotate) };
    }
    return {
      label:q.label, scope:q.scope, state:result.state,
      goal:result.goal, note:q.note ?? null,
      conflicts:result.conflicts ?? [],
      candidates:(result.candidates ?? []).map(c => ({ ...c, proof:annotate(c.proof) }))
    };
  });
}

export function runRegister(rows, scopes, cards) {
  if (new Set(rows.map(r=>r.id)).size !== rows.length) throw Error('Duplicate problem ID');
  return rows.map(row => {
    const entry = scopes[row.id];
    if (!entry) return {id:row.id,state:'unsupported-intake',reason:'no reviewed goal translation'};
    if (entry.statementSHA256 !== fingerprint(row.statement)) {
      return {id:row.id,state:'unsupported-intake',reason:'statement differs from the reviewed input'};
    }
    const cases = runScoped(entry,cards);
    return {id:row.id,state:'scoped-search',intake:'manually-reviewed, exact-statement lock',cases};
  });
}
