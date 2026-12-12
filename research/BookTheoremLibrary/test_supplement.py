import hashlib
import json
from collections import Counter
from pathlib import Path
import unittest

import catalog

ROOT=Path(__file__).resolve().parent


class LibrarySupplement(unittest.TestCase):
    def test_all_shards_and_mathlib_records(self):
        m=json.loads((ROOT/'supplement.json').read_text())
        for shard in m['shards']:
            self.assertEqual(hashlib.sha256((ROOT/shard['name']).read_bytes()).hexdigest(),shard['sha256'])
        self.assertEqual(hashlib.sha256((ROOT/'manifest.json').read_bytes()).hexdigest(),
                         m['supplement_base_sha256'])
        entries=list(catalog.library_entries(ROOT))
        upstream={e['n']:e for e in entries if e['k']=='mathlib'}
        self.assertEqual(len(upstream),m['coverage']['mathlib_theorems'])
        self.assertEqual(len(set(e['module'] for e in upstream.values())),m['coverage']['mathlib_modules'])
        self.assertIn('IsCompact.image',upstream)
        self.assertTrue(all(e['l']>0 and e['r']==m['mathlib']['revision'] and
                            e['status']=='mathlib_imported_theorem' for e in upstream.values()))
        self.assertTrue(all(e['axioms']==[] or set(e['axioms'])<=
                            {'propext','Classical.choice','Quot.sound'}
                            for e in entries if e.get('status')=='kernel_replayed_local'))
        counts=Counter(e['k'] for e in entries)
        self.assertEqual(counts['book_locator'],247)
        self.assertEqual(counts['transfer_card'],13)

    def test_batch_matches_single_and_filters_still_work(self):
        queries=['isCompact image','m460 countable closure','cast_card countable','P92 lift limits']
        r=catalog.search_many(ROOT,queries,limit=5)
        for q,hits in zip(queries,r):
            self.assertEqual(catalog.search_many(ROOT,[q],limit=5),[hits])
        self.assertTrue(any('mathlib_imported_theorem' in hit and
                            'leanprover-community/mathlib4/blob/' in hit for hit in r[0]))
        for q,kind in [('m460 closure','kernel_replayed_local'),('P92 lift limits','transfer_card')]:
            hits=catalog.search_many(ROOT,[q],kind=kind,limit=5)[0]
            self.assertTrue(hits)
            self.assertTrue(all(hit.startswith(kind+' |') or hit.startswith('written_transfer_contract |')
                                for hit in hits))


if __name__=='__main__':
    unittest.main()
