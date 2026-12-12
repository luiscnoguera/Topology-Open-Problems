import gzip
import hashlib
import json
from pathlib import Path
import unittest

import catalog
from build_project_statements import digest, normalize, spans

ROOT=Path(__file__).resolve().parent


class Extractor(unittest.TestCase):
    def test_inline_and_multiline_with_proof_boundary(self):
        text="""# Ordinary title

**Theorem.** Let X be regular and Hausdorff. Every closed subspace is regular.

Proof. Do not index this proof paragraph.

## Lemma — finite cut
Let a nonempty compact family have the finite intersection property.
Then its total intersection is nonempty.

### Proof.
This proof must not be part of the extracted statement.
"""
        one,two=list(spans(text))
        self.assertEqual(one['l'],3)
        self.assertEqual(one['proof_line'],5)
        self.assertNotIn('paragraph',one['body'])
        self.assertIn('total intersection',two['body'])
        self.assertNotIn('must not',two['body'])
        self.assertEqual(two['proof_line'],11)

    def test_open_obligations_and_code_are_not_theorems(self):
        text="""# Work in progress
~~~
**Theorem.** Let X be a space. This text is inside a fenced example, not a claim.
~~~
**First missing lemma:** Prove that the closed compact fiber admits a countable family of stationary envelopes.
"""
        [r]=spans(text)
        self.assertEqual(r['status'],'project_open_statement')


class PublishedStatements(unittest.TestCase):
    def test_payload_hashes_and_scope(self):
        manifest=json.loads((ROOT/'project-statements.json').read_text())
        records=[]
        for f in manifest['files']:
            blob=(ROOT/f['name']).read_bytes()
            self.assertEqual(hashlib.sha256(blob).hexdigest(),f['sha256'])
            rows=list(map(json.loads,gzip.decompress(blob).decode().splitlines()))
            self.assertEqual(len(rows),f['records'])
            records.extend(rows)
        self.assertEqual(len(records),manifest['records'])
        self.assertEqual(sum(r['format']=='reviewed-source-span' for r in records),manifest['reviewed_spans'])
        for r in records:
            self.assertEqual(digest(r['statement']),r['body_sha256'])
            self.assertEqual(normalize(r['statement']),r['s'])
            self.assertLessEqual(r['l'],r['end'])
            self.assertRegex(r['blob'],r'^[0-9a-f]{40}$')
        self.assertTrue(any(r['n'].startswith('m460: exact intermediate-cover') and '(iii)' in r['statement'] for r in records))
        self.assertTrue(any('P92' in r['p'] and r['status']=='project_open_statement' and 'weak character' in r['statement'] for r in records))
        self.assertTrue(any(r['p']==['P83'] and r['status']=='project_archived_answer' for r in records))

    def test_formal_replay_keeps_exact_revision_and_standard_axioms(self):
        m=json.loads((ROOT/'project-statements.json').read_text())['formal_replay']
        data=(ROOT/m['name']).read_bytes()
        self.assertEqual(hashlib.sha256(data).hexdigest(),m['sha256'])
        rows=json.loads(data)
        self.assertEqual(len(rows),m['records'])
        self.assertTrue(any('compact_fiber_weak_character_iff' in r['n'] for r in rows))
        self.assertTrue(any('M460Rank.' in r['n'] for r in rows))
        for r in rows:
            self.assertEqual(r['status'],'kernel_replayed_local')
            self.assertTrue(set(r['axioms'])<={'propext','Classical.choice','Quot.sound'})
            self.assertRegex(r['blob'],r'^[0-9a-f]{40}$')

    def test_record_search_uses_project_statements_automatically(self):
        q=['m460 exact intermediate cover criterion occupied Stone support','P92 compact-source equivalence ambient fiber weak character']
        results=catalog.search_many(ROOT,q,kind='project_statement',limit=8)
        self.assertTrue(any('M460RankRecovery.md#L13-L16' in h for h in results[0]))
        self.assertTrue(any('P92-variable-rank-incidence.md#L130-L132' in h for h in results[1]))
        all_layers=catalog.search_many(ROOT,[q[0]],limit=8)[0]
        self.assertTrue(any('M460RankRecovery.md#L13-L16' in h for h in all_layers))


if __name__=='__main__': unittest.main()
