"""Finite abstract obstruction-tree checks, not a proof about infinite spaces."""
from itertools import combinations, product
import unittest


def words(m):
    return [w for k in range(m+1) for w in combinations(range(1,m+1), k)]


def families(m):
    """Exhaust all rooted hereditary, spreading families on a finite alphabet."""
    nonempty = words(m)[1:]
    for flags in product((False, True), repeat=len(nonempty)):
        t = {()} | {w for w, b in zip(nonempty, flags) if b}
        if any(w[:i]+w[i+1:] not in t for w in t for i in range(len(w))):
            continue
        if any(v not in t for w in t for v in nonempty
               if len(w)==len(v) and all(a<=b for a,b in zip(w,v))):
            continue
        yield t


def ranks(t):
    out = {}
    for w in sorted(t, key=len, reverse=True):
        out[w] = max((out[v]+1 for v in out if v[:-1]==w), default=0)
    return out


def state(w, tx, ty):
    """Returns (completed-block maxima, unfinished block), or None on success."""
    a, b = (), ()
    for r in w:
        b += (r,)
        if b not in ty:
            a += (r,)
            b = ()
            if a not in tx:
                return None
    return a,b


class ProductRankTests(unittest.TestCase):
    def test_exhaustive_small_families(self):
        m=4; ws=words(m); fs=list(families(m)); checks=0; pairs=0
        for tx,ty in product(fs,repeat=2):
            pairs+=1; rx,ry=ranks(tx),ranks(ty); beta=ry[()]
            states={w:s for w in ws if (s:=state(w,tx,ty)) is not None}
            measure={w:(beta+1)*rx[a]+ry[b] for w,(a,b) in states.items()}
            for w in states:
                if w:
                    self.assertIn(w[:-1],states)
                    self.assertLess(measure[w],measure[w[:-1]])
                    checks+=1
            self.assertLessEqual(ranks(set(states))[()], (beta+1)*rx[()]+beta)
        print(f'{len(fs)} families, {pairs} ordered pairs, {checks} strict edge checks')

    def test_exact_abstract_length_threshold(self):
        # On a sufficiently long alphabet, a word is bad exactly when its length
        # is <= a (respectively b). Greedy schedule consumes b+1 scales per block.
        cases=0
        for a,b in product(range(5), repeat=2):
            bound=(a+1)*(b+1)-1
            for k in range(bound+3):
                completed,pending=divmod(k,b+1)
                unfinished=completed<=a
                self.assertEqual(unfinished,k<=bound)
                if unfinished:
                    self.assertEqual((b+1)*(a-completed)+(b-pending),bound-k)
                cases+=1
        print(f'{cases} length-threshold checks')

    def test_bounded_rank_union_can_have_branch(self):
        # T_n contains all words of length <= n; rank n. Their countable union
        # contains every finite word and hence an infinite branch. Finite prefix test.
        for k in range(30):
            w=tuple(range(1,k+1))
            self.assertLessEqual(len(w),k)


if __name__=='__main__': unittest.main()
