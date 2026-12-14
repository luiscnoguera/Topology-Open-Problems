"""Compare the finite component invariant with brute-force conjugacy."""
from itertools import product, permutations

def ranks(words):
    index = {w:i for i,w in enumerate(sorted(set(words)))}
    return tuple(index[w] for w in words)

def signature(f):
    n = len(f)
    colors = (0,)*n
    history = []
    while True:
        words = [(colors[v], tuple(sorted(colors[i] for i,t in enumerate(f) if t==v)))
                 for v in range(n)]
        refined = ranks(words)
        history.append(tuple(sorted(set(words))))
        if refined == colors:
            break
        colors = refined
    cycles = {}
    for v in range(n):
        path = []
        while v not in path:
            path.append(v)
            v = f[v]
        cycle = path[path.index(v):]
        w = tuple(colors[i] for i in cycle)
        cycles[min(cycle)] = min(w[i:]+w[:i] for i in range(len(w)))
    return tuple(history), tuple(sorted(cycles.values()))

for n in range(6):
    by_code, by_graph = {}, {}
    for f in product(range(n), repeat=n):
        code = signature(f)
        graph = min(tuple(p.index(f[i]) for i in p) for p in permutations(range(n)))
        assert by_code.setdefault(code, graph) == graph
        assert by_graph.setdefault(graph, code) == code
    print(n, n**n, len(by_code))
