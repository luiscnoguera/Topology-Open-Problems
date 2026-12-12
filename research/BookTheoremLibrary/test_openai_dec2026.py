import gzip
import json
from pathlib import Path
import unittest

import catalog

ROOT=Path(__file__).resolve().parent


class OpenAIDecemberRelease(unittest.TestCase):
    def setUp(self):
        with gzip.open(ROOT/'openai-dec2026.json.gz','rt') as f:
            self.data=json.load(f)
        self.records=self.data['records']
        self.pinned=f'https://github.com/openai/math/blob/{self.data["revision"]}/'

    def test_release_coverage_and_evidence_are_separate(self):
        a=self.data
        self.assertEqual(a['date'],'2026-12-12')
        self.assertEqual(a['counts'],{'openai_preprint_claim':12,'openai_comparator_statement':43,'openai_proof_artifact':63})
        self.assertEqual(len(a['challenge_artifacts']),27)
        self.assertEqual({e['family'] for e in self.records},{382,383,384})
        self.assertTrue(all(e['local_replay'] is False and e['source_url'].startswith(self.pinned) for e in self.records))
        claims=[e for e in self.records if e['status']=='openai_preprint_claim']
        self.assertEqual(len({e['paper_url'] for e in claims}),12)
        for e in claims:
            self.assertRegex(e['source_url'],r'/paper\.pdf#page=\d+$')
            self.assertRegex(e['paper_sha256'],r'^[0-9a-f]{64}$')
            self.assertTrue(all(c in a['challenge_artifacts'] for c in e['lean_artifacts']))
        for e in self.records:
            if e['status']=='openai_comparator_statement':
                self.assertRegex(e['source_url'],r'/ComparatorChallenges/[^/]+\.lean#L\d+')
            if e['status']=='openai_proof_artifact':
                self.assertIn('/lean/OAI/',e['source_url'])
                self.assertRegex(e['sha256'],r'^[0-9a-f]{64}$')

    def test_explicit_formal_exclusions(self):
        by_title={e['n']:e for e in self.records if e['status']=='openai_preprint_claim'}
        for name in ['Arithmetic tensor geometry','Adelic comparison for tensors and Hodge filtrations',
                     'Monodromy and algebraic relations among periods','The Mumford–Tate conjecture for abelian varieties']:
            self.assertFalse(by_title[name]['lean_artifacts'],name)
        self.assertIn('decidability',by_title["Schanuel's conjecture"]['formal_scope'])

    def test_default_and_filtered_search_return_pinned_sources(self):
        default=catalog.search_many(ROOT,['OpenAI abc conjecture explicit cutoff'],limit=8)[0]
        self.assertTrue(any('openai_preprint_claim | The abc conjecture' in hit and self.pinned in hit for hit in default))
        filtered=catalog.search_many(ROOT,['Schanuel'],kind='openai_proof_artifact',limit=8)[0]
        self.assertTrue(any('/lean/OAI/NumberTheory/Transcendence/Schanuel.lean' in hit for hit in filtered))
        grh=catalog.search_many(ROOT,['Dedekind zeta Riemann'],kind='openai_preprint_claim',limit=3)[0]
        self.assertTrue(any('Dedekind zeta functions' in hit and '/paper.pdf#page=1' in hit for hit in grh))


if __name__=='__main__': unittest.main()
