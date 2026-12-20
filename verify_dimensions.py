#!/usr/bin/env python3
"""Finite check of Theorem 11 (section 9): vertex hits in every dimension.

For a box with positive integer sides a_1, ..., a_d, the closed unit cube with
lower corner q meets the diagonal {t a : 0 <= t <= 1} exactly at the times
L <= t <= R, where L = max q_i / a_i and R = min (q_i + 1) / a_i (section 8.1).
With M = lcm(a) and m_i = M / a_i, all these times are integers on the scale
of M.  A vertex of the cube lies on the diagonal at the time T exactly when
T / m_i is an integer for every axis i; such a time can only be L or R.

The program counts cube by cube
  V = cubes with a vertex on the diagonal,
  T = cubes whose intersection with the diagonal is a single vertex,
without using lattice points of the diagonal or the gcd, and compares them with
  V = 2 + 2^d (g - 1) - delta g,   T = (2^d - 2)(g - 1),
where g = gcd(a) and delta = 1 when all sides are equal (and for d = 1).

Standard library only, exact integers, no network access.
Run with assertions enabled:  python3 -B verify_dimensions.py
"""
from itertools import product
from math import gcd, lcm
from functools import reduce

# dimension -> largest side length; every box with sides 1..max is checked
RANGES = {1: 24, 2: 16, 3: 10, 4: 5, 5: 4, 6: 3, 7: 2, 8: 2}
EXAMPLES = [(3, 3, 3, 3), (3, 3, 3, 6), (2, 4, 6, 8), (3,) * 8, (3,) * 7 + (6,)]


def count(a):
    """V and T for the box with sides a, by direct inspection of every cube."""
    M = reduce(lcm, a)
    m = [M // x for x in a]
    V = T = 0
    for q in product(*(range(x) for x in a)):
        lo = max(qi * mi for qi, mi in zip(q, m))
        hi = min((qi + 1) * mi for qi, mi in zip(q, m))
        if lo > hi:
            continue                      # the cube misses the diagonal
        at_lo = all(lo % mi == 0 for mi in m)
        at_hi = all(hi % mi == 0 for mi in m)
        if at_lo or at_hi:
            V += 1
            if lo == hi:
                T += 1                    # one point, and it is a vertex
    return V, T


def formula(a):
    d, g = len(a), reduce(gcd, a)
    delta = 1 if len(set(a)) == 1 else 0
    return 2 + 2 ** d * (g - 1) - delta * g, (2 ** d - 2) * (g - 1)


def main():
    total_boxes = total_cubes = 0
    for d, top in RANGES.items():
        boxes = cubes = sV = sT = 0
        for a in product(range(1, top + 1), repeat=d):
            got, want = count(a), formula(a)
            assert got == want, (a, got, want)
            boxes += 1
            cubes += reduce(lambda x, y: x * y, a)
            sV += got[0]
            sT += got[1]
        total_boxes += boxes
        total_cubes += cubes
        print(f"d={d}  sides 1-{top}  boxes {boxes:,}  cubes {cubes:,}  V total {sV:,}  T total {sT:,}  mismatches 0")
    for a in EXAMPLES:
        got, want = count(a), formula(a)
        assert got == want, (a, got, want)
        total_boxes += 1
        total_cubes += reduce(lambda x, y: x * y, a)
        print(f"example {'x'.join(map(str, a))}  V {got[0]}  T {got[1]}")
    print(f"all: boxes {total_boxes:,}  cubes {total_cubes:,}  mismatches 0")


if __name__ == "__main__":
    main()
