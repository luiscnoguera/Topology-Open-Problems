"""Finite rational models only. No graph-limit or topological oracle."""
from fractions import Fraction as F
from itertools import product
import unittest


def fold(x, c, shrink):
    u = x-c
    a = abs(u)
    if a >= 2:
        return x
    v = shrink*a if a <= 1 else shrink+(2-shrink)*(a-1)
    return c + (v if u >= 0 else -v)


class Routing(unittest.TestCase):
    def test_two_pivots(self):
        # Same physical tracks, child anchored midway. Left expands
        # toward t=1 and right contracts from t=0.
        for n in (2, 11, 53):
            for c, p in [(-3, 1), (3, 0)]:
                def slope(t):
                    return 1-abs(t-p)*(1-F(1,n))
                for k in range(-8,9):
                    y = c+F(k,8)
                    parent = fold(y,c,slope(p))
                    marked = fold(parent,c,slope(F(1,2)))
                    for j in range(9):
                        t = F(j,8)
                        self.assertEqual(c+(marked-c)*slope(t)/slope(F(1,2)),
                                         fold(y,c,slope(t)))

    def test_disjoint_union(self):
        grid = [F(k,8) for k in range(-48,49)]
        h = lambda x: fold(x,-3,F(1,5)) if x < 0 else fold(x,3,F(1,7))
        self.assertTrue(all(h(x)<h(y) for x,y in zip(grid,grid[1:])))
        self.assertTrue(all(h(x)==x for x in grid if abs(x)<=1))

    def test_triangle_orientation(self):
        def det(a,b,c):
            return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
        v = [(0,0),(2,0),(2,2),(0,2)]
        for x,y in product(range(-2,11), repeat=2):
            p = F(x,4),F(y,4)
            areas = [det(a,b,p) for a,b in zip(v,v[1:]+v[:1])]
            self.assertEqual(sum(areas),8)
            self.assertEqual(min(areas)>0,0<x<8 and 0<y<8)

    def test_hidden_shear(self):
        # Equal vertices, separated mid-edge. Full boundary detects it.
        for n in range(1,33):
            def wave(x):
                return 2*min(x*n%1,1-x*n%1)
            self.assertTrue(all(wave(F(i,n))==0 for i in range(n+1)))
            self.assertEqual(wave(F(1,2*n)),1)



# A closed obstacle cell is represented by its incident mesh vertices.
# Duplicate indices give distinct pieces at the same level.
def dual(blocks, inside, seeds, lows):
    forced = set(seeds)
    while True:
        more = {b for b, (j, w) in enumerate(blocks)
                if any(inside(blocks[a][0], j) and blocks[a][1] & w
                       for a in forced)}
        if more <= forced:
            break
        forced |= more
    if forced & lows:
        return "pin"
    for a, b in product(forced, repeat=2):
        i, v = blocks[a]
        j, w = blocks[b]
        if v & w and not (inside(i, j) or inside(j, i)):
            return "fork"
    return "clear"


def column(rows, mask):
    # Levels 0,1,... from bottom to top. Column strictly inside laterally.
    blocks = [(i, {y, y+1}) for i, y in mask]
    return dual(blocks, lambda i,j: i >= j,
                {k for k, (_, v) in enumerate(blocks) if rows in v},
                {k for k, (_, v) in enumerate(blocks) if 0 in v})


class ObstructionSearch(unittest.TestCase):
    def test_minimal_three_level_chain(self):
        from itertools import combinations
        cells = list(product(range(3), repeat=2))
        bad = []
        for size in range(1, 4):
            for mask in combinations(cells, size):
                if column(3, mask) == "clear":
                    continue
                if all(column(3, [z for z in mask if z[0] != i]) == "clear"
                       for i in range(3)):
                    bad.append(mask)
        print("pairwise feasible minimal chains", bad)
        self.assertEqual(bad, [((0, 0), (1, 1), (2, 2))])

    def test_shared_neck(self):
        self.assertEqual(column(2, [(0, 0), (1, 1)]), "pin")
        self.assertEqual(column(2, [(0, 1), (1, 0)]), "clear")
        self.assertEqual(column(2, [(0, 0)]), "clear")
        self.assertEqual(column(2, [(1, 1)]), "clear")

    def test_incomparable_fork(self):
        self.assertEqual(dual([(0,{0,1}), (1,{1,2})],
                              lambda i,j: i == j, {0,1}, set()), "fork")

    def test_exhaustive_against_vertex_bits(self):
        # All two-level masks on a column of four cells. Vertex height
        # is the number of high bits, inner high implies outer high.
        cells = list(product(range(2), range(4)))
        for flags in product([0, 1], repeat=len(cells)):
            mask = [c for c, flag in zip(cells, flags) if flag]
            def feasible(mid):
                h = (0,) + mid + (2,)
                return all((h[y] > i) == (h[y+1] > i) for i,y in mask)
            self.assertEqual(column(4, mask) == "clear",
                             any(map(feasible, product(range(3), repeat=3))))



def hit(cuts, selected):
    return all(set(c) & selected for c in cuts)


def span(values):
    return max(values)-min(values)


class WindowRepair(unittest.TestCase):
    def test_joint_window_exhaustive(self):
        # Two variable windows. Mandatory token 0 in each, diameter <= 2.
        # Each atom requires both of its observations. Test all families
        # of nonempty supports on three atoms, including empty family.
        atoms = [(-2, 0), (1, -1), (0, 2)]
        subsets = [{i for i in range(3) if bits >> i & 1} for bits in range(8)]
        windows = [set(range(a, a+3)) for a in (-2,-1,0)]
        for flags in product((0, 1), repeat=7):
            cuts = [c for c, f in zip(subsets[1:], flags) if f]
            direct = any(hit(cuts, {i for i,(x,y) in enumerate(atoms)
                                    if x in w and y in v})
                         for w,v in product(windows, repeat=2))
            via_hits = any(hit(cuts, s) and all(
                span([0]+[atoms[i][j] for i in s]) <= 2 for j in range(2))
                for s in subsets)
            self.assertEqual(direct, via_hits)

    def test_minimal_chain_repair(self):
        mask = [(0,0), (1,1), (2,2)]
        self.assertEqual(column(3, mask), "pin")
        self.assertEqual(column(3, [mask[0],mask[2]]), "clear")
        # Two separated columns in one tile. Opposite mandatory
        # choices: either repair alone fits, the union does not.
        self.assertTrue(all(span([0,u]) < 10 for u in (-6,6)))
        self.assertGreaterEqual(span([-6,0,6]), 10)

    def test_pairwise_window_hits_do_not_compose(self):
        # Three cuts, each allows two colors, no color in all three.
        colors = [{0,1}, {1,2}, {0,2}]
        self.assertTrue(all(a & b for a,b in product(colors,repeat=2)))
        self.assertFalse(set.intersection(*colors))

    def test_fork_survives_wrong_change(self):
        blocks = [(0,{0,1}), (1,{1,2}), (2,{3})]
        for bs in (blocks, blocks[:2]):
            self.assertEqual(dual(bs, lambda i,j: i==j, {0,1}, set()), "fork")


if __name__ == "__main__":
    unittest.main()
