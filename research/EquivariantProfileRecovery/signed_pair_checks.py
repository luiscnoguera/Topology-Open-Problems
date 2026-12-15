"""Exact finite regression; not a proof of the infinite-dimensional statements."""
from itertools import product
from fractions import Fraction

def main():
    n = 10
    radii = [4**(n-1-i) for i in range(n)]
    count = 0
    for signs in product((-1, 1), repeat=n):
        for i in range(n):
            for j in range(i+1, n):
                assert abs(signs[i]*radii[i] - signs[j]*radii[j]) <= 2*abs(radii[i]-radii[j])
                count += 1
    n = 8
    radii = [4**(n-1-i) for i in range(n)]
    count2, minimum = 0, Fraction(1)
    for coeff in product(range(-2, 3), repeat=n):
        weighted = sum(abs(a)*b for a,b in zip(coeff,radii))
        if not weighted:
            continue
        mass = norm = 0
        for i in range(n):
            mass += coeff[i]
            norm += abs(mass)*(radii[i]-(radii[i+1] if i+1<n else 0))
        assert weighted <= 2*norm and norm <= weighted
        minimum = min(minimum, Fraction(norm, weighted))
        count2 += 1
    print({"sign_pair_checks": count, "nonzero_integer_vectors": count2, "minimum_norm_ratio": str(minimum)})

if __name__ == "__main__":
    main()
