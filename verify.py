"""Finite checks for Three Branches and Eight Cubes, v2.

Python 3.10 or later. No dependencies outside the standard library.
The program only reads files beside itself. It never executes the Lean source.
All counts use a segment from zero to a positive integer triple.
"""

from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
from itertools import product
from math import gcd, lcm, prod
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
BITS = tuple(product((0, 1), repeat=3))
EXTRA_SCAN = (
    (1, 1, 4096), (1, 997, 13), (2, 2, 62), (7, 14, 49),
    (16, 16, 16), (17, 34, 51), (30, 42, 66), (101, 101, 101),
)
EXTRA_SWEEP = (
    (1, 1, 997), (100, 100, 100), (127, 254, 381), (200, 300, 500),
    (211, 223, 227), (997, 997, 997), (1008, 1008, 2016),
    (1001, 1002, 1003), (4096, 4096, 4096),
)


def check_integrity():
    """Check the files in the supplied manifest, excluding the manifest itself."""
    entries = (ROOT / "SHA256SUMS").read_text(encoding="ascii").splitlines()
    seen = set()
    for entry in entries:
        expected, name = entry.split("  ", 1)
        p = (ROOT / name).resolve()
        if p.parent != ROOT or p.name != name or name in seen:
            raise ValueError("Invalid manifest entry")
        seen.add(name)
        if sha256(p.read_bytes()).hexdigest() != expected:
            raise ValueError("Digest mismatch for " + name)
    print("Files matching the supplied SHA-256 manifest:", len(seen))


def rational_intervals(d):
    """Directly test both endpoints of a nonempty time intersection."""
    times = [[(Fraction(k, a), Fraction(k + 1, a)) for k in range(a)] for a in d]
    v = t = 0
    for intervals in product(*times):
        left = max(i[0] for i in intervals)
        right = min(i[1] for i in intervals)
        if left > right:
            continue
        if any(all(s in j for j in intervals) for s in (left, right)):
            v += 1
            t += left == right
    return v, t


def corner_scan(d):
    """Find hit corners by cross products. Mark interior cubes by midpoints."""
    a, b, c = d
    points = set()
    for x in range(a + 1):
        y, ry = divmod(b * x, a)
        z, rz = divmod(c * x, a)
        if ry == rz == 0:
            points.add((x, y, z))
    ticks = lcm(*d)
    strides = tuple(ticks // n for n in d)
    timeline = sorted({t for step in strides for t in range(0, ticks + 1, step)})
    inside = {tuple((t + u) // (2 * step) for step in strides)
              for t, u in zip(timeline, timeline[1:])}
    vertices, closed = set(), set()
    sx, sy, sz = strides
    for x, y, z in product(*(range(n) for n in d)):
        # A closed cell can meet the segment only during this common interval.
        lower = max(x * sx, y * sy, z * sz)
        upper = min((x + 1) * sx, (y + 1) * sy, (z + 1) * sz)
        if lower > upper:
            continue
        q = (x, y, z)
        closed.add(q)
        if any((x + i, y + j, z + k) in points for i, j, k in BITS):
            vertices.add(q)
    return vertices, inside, closed


def sweep(d, flip=(0, 0, 0)):
    """Use a product time scale, including all closed neighbours at each event."""
    scale = prod(d)
    events = sorted({k * (scale // n) for n in d for k in range(n + 1)})
    vertices, inside, closed = set(), set(), set()
    for t in events:
        choices = []
        is_vertex = True
        for n, reverse in zip(d, flip):
            x, r = divmod(n * (scale - t if reverse else t), scale)
            if r:
                choices.append((x,))
                is_vertex = False
            else:
                choices.append(tuple(i for i in (x - 1, x) if 0 <= i < n))
        for q in product(*choices):
            closed.add(q)
            if is_vertex:
                vertices.add(q)
    for t, u in zip(events, events[1:]):
        k = t + u
        q = tuple(n * (2 * scale - k if rev else k) // (2 * scale)
                  for n, rev in zip(d, flip))
        inside.add(q)
    return vertices, inside, closed


def counts(sets):
    """V, T, interior crossings, closed intersections, isolated edge contacts."""
    vertices, inside, closed = sets
    assert vertices | inside <= closed
    return (len(vertices), len(vertices - inside), len(inside), len(closed),
            len(closed - vertices - inside))


def check_reflections(d, original):
    for flip in BITS[1:]:
        for group, reflected in zip(original, sweep(d, flip)):
            expected = {tuple(n - 1 - i if r else i for n, i, r in zip(d, q, flip))
                        for q in group}
            assert reflected == expected, (d, flip)


def cube_checks():
    small = set(product(range(1, 10), repeat=3))
    cases_a = set(product(range(1, 16), repeat=3)) | set(EXTRA_SCAN)
    cases_b = set(product(range(1, 25), repeat=3)) | set(EXTRA_SWEEP)
    assert (len(small), sum(map(prod, small))) == (729, 91125)
    assert (len(cases_a), len(cases_b)) == (3383, 13833)
    assert cases_a & cases_b == set(product(range(1, 16), repeat=3)) | {(16, 16, 16)}
    results = {}
    for d in sorted(cases_a | cases_b):
        first = corner_scan(d) if d in cases_a else None
        second = sweep(d) if d in cases_b else None
        if d in small:
            assert rational_intervals(d) == counts(first)[:2], d
            check_reflections(d, second)
        if first is not None and second is not None:
            assert first == second, d
        row = counts(first if first is not None else second)
        # Only now use the gcd to compare the computed sets with Theorem 1.
        g = gcd(*d)
        predicted = ((7 if d[0] == d[1] == d[2] else 8) * g - 6, 6 * (g - 1))
        assert row[:2] == predicted, (d, row, predicted)
        results[d] = row
    totals = tuple(sum(column) for column in zip(*results.values()))
    assert len(results) == 13840 and results[(1, 2, 2)] == (2, 0, 2, 4, 2)
    assert totals == (107798, 64284, 458891, 607631, 84456)
    print("Intervals 729, collinearity 3383, sweep 13833, shared 3376, union 13840")
    print("Union totals in the five-column order:", totals)
    return results


def tables():
    """Enumerate all four-symbol extensions with the prescribed products."""
    elements = range(4)
    e, a, b, c = elements
    fixed = {(e, x): x for x in elements}
    fixed.update({(x, e): x for x in elements})
    fixed.update({(a, b): e, (b, c): e})
    free = sorted(set(product(elements, repeat=2)) - set(fixed))
    assert len(free) == 7
    failed = 0
    for values in product(elements, repeat=7):
        tab = fixed | dict(zip(free, values))
        left = tab[tab[a, b], c]
        right = tab[a, tab[b, c]]
        assert left == c and right == a
        failed += left != right
    assert failed == 16384
    print("Nonassociative completions on four fixed distinct symbols:", failed)


def one_sided():
    elements = tuple(product(range(3), range(2)))
    for left in (True, False):
        def star(p, q):
            return ((p[0] + q[0]) % 3, q[1] if left else p[1])
        e, a, b, c = (0, 0), (1, 1), (2, 0), (1, 0)
        if not left:
            a, c = c, a
        assert a != c and star(a, b) == star(b, c) == e
        assert all(star(e, x) == x for x in elements) == left
        assert all(star(x, e) == x for x in elements) != left
        for x, y, z in product(elements, repeat=3):
            assert star(star(x, y), z) == star(x, star(y, z))
    print("Associative one-sided examples: 216 triples each")


def normalize(p):
    low = min(p)
    return tuple(x - low for x in p)


@lru_cache(maxsize=None)
def add(p, q):
    return normalize(tuple(x + y for x, y in zip(p, q)))


def normal_forms():
    for low, high in [(-1, 2), (0, 3), (-2, 2)]:
        domain = tuple(product(range(low, high + 1), repeat=3))
        for p in domain:
            h = normalize(p)
            assert min(h) == 0 and normalize(h) == h
            assert (p[0] - p[2], p[1] - p[2]) == (h[0] - h[2], h[1] - h[2])
        for p, q, r in product(domain, repeat=3):
            assert add(add(p, q), r) == add(p, add(q, r))
        print("Normalized sum, coordinates", low, "to", high, "triples", len(domain)**3)
        add.cache_clear()
    a, b, c = (1, 0, 0), (0, 1, 0), (0, 0, 1)
    assert add(a, b) == (1, 1, 0) and add(add(a, b), c) == (0, 0, 0)
    assert add(add(a, a), b) == (2, 1, 0)


if __name__ == "__main__":
    if sys.version_info < (3, 10) or not __debug__:
        raise SystemExit("Use Python 3.10 or later without optimization.")
    check_integrity()
    cube_checks()
    tables()
    one_sided()
    normal_forms()
    print("Finite checks passed. The general proof is in section 3. Lean was not run.")

