"""Exact rational cloud-to-interval-mesh reconstruction."""
from fractions import Fraction
from math import ceil


def reconstruct(samples, error, tolerance):
    """Return component chains; a singleton chain represents a point."""
    if error <= 0 or tolerance <= 0 or not samples:
        raise ValueError("nonempty samples and positive budgets required")
    p = sorted(set(map(Fraction, samples)))
    groups = [[p[0]]]
    for x in p[1:]:
        if x-groups[-1][-1] > 2*error:
            groups.append([])
        groups[-1].append(x)
    meshes = []
    for g in groups:
        a,b = g[0],g[-1]
        if a == b:
            meshes.append((a,))
        else:
            m = max(1,ceil((b-a)/tolerance))
            meshes.append(tuple(a+(b-a)*Fraction(i,m) for i in range(m+1)))
    return tuple(meshes)
