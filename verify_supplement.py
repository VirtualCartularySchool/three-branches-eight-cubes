#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Finite checks for section 8 of "Three Branches and Eight Cubes".

Python 3.10 or later, standard library only, exact integers and fractions, no network.
The program does not run Lean.

Notation as in the paper: d = (l, m, n), the diagonal D is the set of points t*d with
0 <= t <= 1, and C(q) is the closed unit cube with lower corner q.

Part A  Every unit cube is classified from its entry and exit times, and the statements of
        section 8 are checked at every crossing point.
Part B  Every unit cube is classified a second time by walking along the diagonal with exact
        fractions. Entry and exit times are not used. The two classifications are compared.
Part C  The formulas of section 8 are summed over the 13,840 boxes of Reproduction_v2.md
        and compared with the totals printed there.
Part D  If lean_table.txt lies beside this program, or its path is given as the only argument,
        each of its lines is compared with part B. That file is the output of
        ThreeBranchesSupplementCheck.lean, which evaluates the definitions of the Lean file.

A finite check is separate evidence. It does not replace the proofs or the Lean build.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd
from pathlib import Path
import sys

LIMIT = 12
EXTRA = [(8, 12, 15), (6, 10, 15), (10, 15, 21), (12, 18, 24), (16, 16, 16), (20, 30, 12), (30, 42, 70)]
EXAMPLES = [(2, 3, 5), (2, 4, 5), (8, 12, 15), (2, 2, 4), (4, 6, 8)]

# The boxes and totals of Reproduction_v2.md (its section 3.2) and verify.py.
PAPER_SIDE = 24
PAPER_EXTRA = [
    (1, 1, 4096), (1, 997, 13), (2, 2, 62), (7, 14, 49), (16, 16, 16), (17, 34, 51), (30, 42, 66),
    (101, 101, 101), (1, 1, 997), (100, 100, 100), (127, 254, 381), (200, 300, 500), (211, 223, 227),
    (997, 997, 997), (1008, 1008, 2016), (1001, 1002, 1003), (4096, 4096, 4096),
]
PAPER_TOTALS = {"boxes": 13840, "vertex_only": 64284, "interior": 458891, "closed": 607631, "edge_only": 84456}


def crossing_points(d):
    """Parameters 0 < s < 1 at which some coordinate of s*d is an integer, each with the set K(s) of those directions."""
    pts = {}
    for h in range(3):
        for j in range(1, d[h]):
            pts.setdefault(F(j, d[h]), set()).add(h)
    return pts


def cubes_containing(P, d):
    """All unit cubes of the box that contain P, found by testing the 27 neighbouring corners."""
    base = [c.numerator // c.denominator for c in P]
    found = set()
    for off in product((-1, 0, 1), repeat=3):
        q = tuple(base[h] + off[h] for h in range(3))
        if all(0 <= q[h] <= d[h] - 1 and q[h] <= P[h] <= q[h] + 1 for h in range(3)):
            found.add(q)
    return found


def formulas(d):
    """The counts stated in section 8: (through, touch, touch at a vertex, touch inside an edge, one, two, three circles)."""
    l, m, n = d
    g = gcd(gcd(l, m), n)
    s2 = gcd(l, m) + gcd(m, n) + gcd(n, l)
    return (l + m + n - s2 + g, 2 * s2 - 6, 6 * (g - 1), 2 * (s2 - 3 * g), l + m + n - 2 * s2 + 3 * g, s2 - 3 * g, g)


def check_box(d):
    """Part A. Entry and exit times, then the statements of section 8 at every crossing point."""
    l, m, n = d
    g = gcd(gcd(l, m), n)
    s2 = gcd(l, m) + gcd(m, n) + gcd(n, l)
    L = l * m * n
    w = (L // l, L // m, L // n)          # q[h] / d[h] = q[h] * w[h] / L

    # Lemma 5: t*d lies in C(q) exactly for a(q) <= t <= b(q). Here a and b are kept as numerators over L.
    through, touch, V = set(), {}, 0
    for q in product(range(l), range(m), range(n)):
        a = max(q[h] * w[h] for h in range(3))
        b = min((q[h] + 1) * w[h] for h in range(3))
        if a < b:
            through.add(q)                # the diagonal runs through the inside
        elif a == b:
            touch[q] = F(a, L)            # the diagonal meets the cube in one point only
        if any(v[0] * m == v[1] * l and v[1] * n == v[2] * m
               for v in product(*[(q[h], q[h] + 1) for h in range(3)])):
            V += 1                        # some vertex of the cube lies on the diagonal

    pts = crossing_points(d)

    # Theorem 8: the formula, the union of the three sets, and the number of crossing points plus one
    A = [{F(j, d[h]) for j in range(1, d[h] + 1)} for h in range(3)]
    for i, j in combinations(range(3), 2):
        assert len(A[i] & A[j]) == gcd(d[i], d[j]), d
    assert len(A[0] & A[1] & A[2]) == g, d
    assert len(through) == l + m + n - s2 + g == len(A[0] | A[1] | A[2]) == len(pts) + 1, d

    # Lemma 6 and Theorem 7 at every crossing point
    by_k = {1: 0, 2: 0, 3: 0}
    through_seen, touch_seen = set(), set()
    for s, K in pts.items():
        K = sorted(K)
        k = len(K)
        by_k[k] += 1
        P = [s * d[h] for h in range(3)]
        cand = {}
        for eps in product((0, 1), repeat=k):      # eps = 1: the cube lies on the smaller side in that direction
            q = [P[h].numerator // P[h].denominator for h in range(3)]
            for e, h in zip(eps, K):
                q[h] = int(P[h]) - e
            cand[tuple(q)] = eps
        assert len(cand) == 2 ** k and set(cand) == cubes_containing(P, d), (d, s)
        for q, eps in cand.items():
            lowest = min(eps)
            normal_form = tuple(e - lowest for e in eps)
            if not any(normal_form):               # normal form zero: passed through
                assert q in through, (d, s, eps)
                through_seen.add(q)
            else:                                  # normal form not zero: touched at this point only
                assert touch.get(q) == s, (d, s, eps)
                assert q not in touch_seen, (d, s, eps)
                touch_seen.add(q)
    assert touch_seen == set(touch), d             # Theorem 9: every touching cube arises exactly once
    assert through_seen == through or d == (1, 1, 1), d

    # Corollary 10: crossing points by number of crossing directions
    assert by_k[1] == l + m + n - 2 * s2 + 3 * g and by_k[2] == s2 - 3 * g and by_k[3] == g - 1, d
    t_edge = sum(1 for s in touch.values() if len(pts[s]) == 2)
    t_vertex = sum(1 for s in touch.values() if len(pts[s]) == 3)
    assert t_edge == 2 * (s2 - 3 * g) and t_vertex == 6 * (g - 1) and len(touch) == 2 * s2 - 6, d

    # Consistency with Theorem 1 of the paper
    assert t_vertex == 6 * (g - 1) and V == (7 if l == m == n else 8) * g - 6, d

    return dict(g=g, cubes=L, points=len(pts), k1=by_k[1], k2=by_k[2], k3=by_k[3], through=len(through),
                touch=len(touch), vertex=t_vertex, edge=t_edge)


def sweep_box(d):
    """Part B. Walk along the diagonal. No entry or exit time of a cube is computed.

    The times at which the diagonal meets a grid plane cut it into pieces. The midpoint of a piece
    lies inside exactly one cube: that cube is passed through. At each of those times, the cubes
    that contain the point are listed from the integer parts of its coordinates.
    Returns (through, touch, touch at a vertex, touch inside an edge, one, two, three circles).
    """
    events = sorted({F(j, d[h]) for h in range(3) for j in range(d[h] + 1)})
    assert events[0] == 0 and events[-1] == 1

    def integral(t):
        return sum(1 for h in range(3) if (t * d[h]).denominator == 1)

    left_at = {}                                   # cube passed through -> index of the time at which it is left
    for a in range(len(events) - 1):
        mid = (events[a] + events[a + 1]) / 2
        q = tuple(int(mid * d[h]) for h in range(3))
        assert all(q[h] < mid * d[h] < q[h] + 1 for h in range(3)) and q not in left_at, d
        left_at[q] = a + 1
    meets = {}                                     # cube -> indices of the times at which it contains the point
    for a, t in enumerate(events):
        choices = []
        for h in range(3):
            c = t * d[h]
            near = [int(c) - 1, int(c)] if c.denominator == 1 else [c.numerator // c.denominator]
            choices.append([x for x in near if 0 <= x <= d[h] - 1])
        for q in product(*choices):
            meets.setdefault(q, []).append(a)
    for q, a in left_at.items():                   # a cube passed through holds the two ends of its piece
        assert meets[q] == [a - 1, a], (d, q)
    touched = {q: at for q, at in meets.items() if q not in left_at}
    assert all(len(at) == 1 for at in touched.values()), d
    vertex = sum(1 for at in touched.values() if integral(events[at[0]]) == 3)
    edge = sum(1 for at in touched.values() if integral(events[at[0]]) == 2)
    assert vertex + edge == len(touched), d
    circles = [0, 0, 0, 0]
    for a in left_at.values():                     # number of grid planes through the point at which the cube is left
        circles[integral(events[a])] += 1
    assert circles[0] == 0, d
    return (len(left_at), len(touched), vertex, edge, circles[1], circles[2], circles[3])


def paper_boxes():
    boxes = set(product(range(1, PAPER_SIDE + 1), repeat=3)) | set(PAPER_EXTRA)
    return sorted(boxes)


def main():
    here = Path(__file__).resolve().parent

    # Part A, with part B on the same boxes
    keys = ("cubes", "points", "k1", "k2", "k3", "through", "touch", "vertex", "edge")
    total = dict.fromkeys(keys, 0)
    boxes = 0
    for d in product(range(1, LIMIT + 1), repeat=3):
        r = check_box(d)
        s = sweep_box(d)
        assert s == formulas(d) and s[:4] == (r["through"], r["touch"], r["vertex"], r["edge"]), d
        assert s[4:] == (r["k1"], r["k2"], r["k3"] + 1), d      # the last cube lies in all three circles
        boxes += 1
        for key in keys:
            total[key] += r[key]
    print(f"Part A and part B, all boxes with sides 1 to {LIMIT}: {boxes} boxes, {total['cubes']} unit cubes")
    print(f"  crossing points {total['points']}: one direction {total['k1']}, two directions {total['k2']}, three directions {total['k3']}")
    print(f"  cubes passed through {total['through']}, cubes touched at one point only {total['touch']}"
          f" (at a vertex {total['vertex']}, inside an edge {total['edge']})")
    print("  the two classifications agree in every box, and both agree with the formulas")
    for d in EXTRA:
        r = check_box(d)
        s = sweep_box(d)
        assert s == formulas(d) and s[:4] == (r["through"], r["touch"], r["vertex"], r["edge"]), d
        print(f"Larger box {d[0]}x{d[1]}x{d[2]}: {r['cubes']} cubes, passed through {r['through']}, touched only {r['touch']}"
              f" (vertex {r['vertex']}, edge {r['edge']}), points {r['k1']}/{r['k2']}/{r['k3']}")
    print("Examples (box, g, points with 1/2/3 crossing directions, passed through, touched only):")
    for d in EXAMPLES:
        r = check_box(d)
        print(f"  {d[0]}x{d[1]}x{d[2]}  g={r['g']}  {r['k1']}/{r['k2']}/{r['k3']}  {r['through']}  {r['touch']}")

    # Part C: the formulas summed over the boxes of Reproduction_v2.md
    pb = paper_boxes()
    sums = {"boxes": len(pb), "vertex_only": 0, "interior": 0, "edge_only": 0}
    for d in pb:
        f = formulas(d)
        sums["interior"] += f[0]
        sums["vertex_only"] += f[2]
        sums["edge_only"] += f[3]
    sums["closed"] = sums["interior"] + sums["vertex_only"] + sums["edge_only"]
    assert sums == PAPER_TOTALS, (sums, PAPER_TOTALS)
    print(f"Part C, the {sums['boxes']} boxes of the reproduction guide, by the formulas: interior crossings {sums['interior']},"
          f" vertex-only contacts {sums['vertex_only']}, edge-only contacts {sums['edge_only']}, closed intersections {sums['closed']}")
    print("  equal to the totals printed in the reproduction guide")

    # Part D: the table printed by the Lean definitions
    table = Path(sys.argv[1]) if len(sys.argv) == 2 else here / "lean_table.txt"
    if table.exists():
        lines = [x for x in table.read_text(encoding="ascii").splitlines() if x.strip()]
        for line in lines:
            v = tuple(int(x) for x in line.split())
            assert len(v) == 10, line
            assert sweep_box(v[:3]) == v[3:] == formulas(v[:3]), line
        print(f"Part D, lean_table.txt: {len(lines)} boxes, every line equal to part B and to the formulas")
    else:
        print("Part D skipped: lean_table.txt was not found")
    print("Finite checks passed. This program does not run Lean; the Lean build is recorded separately.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
