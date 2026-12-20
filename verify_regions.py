"""Check Figure 4 and its relation to events in Theorem 8. Python 3.10+.

The two original Python programs and the Lean sources are unchanged.
This separate finite check reads the evaluation table. It does not run Lean.
"""
from collections import Counter
from functools import lru_cache
from fractions import Fraction
from itertools import product
from math import gcd, lcm, prod
from pathlib import Path
import sys

import verify
import verify_supplement as sec


@lru_cache(maxsize=None)
def tokens(n):
    """Occurrence j of the prime p is the pair (p,j)."""
    assert n >= 1
    result = set()
    m, p = n, 2
    while p*p <= m:
        j = 0
        while m % p == 0:
            j += 1
            result.add((p,j))
            m //= p
        p += 1
    if m > 1:
        result.add((m,1))
    assert weight(result) == n
    return frozenset(result)


def weight(s):
    return prod(p for p,j in s)


def check(d, row):
    x,y,z = d
    a,b,c = map(tokens,d)
    full = gcd(x,y),gcd(y,z),gcd(z,x)
    xy,yz,zx = full
    g = gcd(x,y,z)
    s = sum(full)
    # Partition by the three membership bits. A missing region has weight 1.
    values = [1]*8
    for token in a | b | c:
        mask = (token in a) + 2*(token in b) + 4*(token in c)
        values[mask] *= token[0]
    u,v,w,h,j,k,t = factors = tuple(values[i] for i in (1,2,4,3,6,5,7))
    assert min(factors) >= 1
    assert (u*h*k*t,v*h*j*t,w*j*k*t) == d
    assert (h*t,j*t,k*t) == full and t == g
    assert (x//lcm(xy,zx), y//lcm(yz,xy), z//lcm(zx,yz)) == (u,v,w)
    assert prod(factors) == lcm(*d)
    # On a common time scale L, collect the exit axes for each positive event.
    L = lcm(*d)
    events = {}
    for axis,n in enumerate(d):
        for tick in range(L//n, L+1, L//n):
            events[tick] = events.get(tick,0) | (1 << axis)
    assert events[L] == 7 and 0 not in events
    masks = Counter(events.values())
    # Each nonempty selection of axes: full intersection, including the centre.
    for mask in range(1,8):
        assert sum(masks[i] for i in range(1,8) if i & mask == mask) == \
               prod(values[i] for i in range(1,8) if i & mask == mask)
    # A pair-only time set omits the common g events.
    assert (masks[3], masks[6], masks[5]) == tuple(g*(u-1) for u in (h,j,k))
    assert x+y+z-g*(h+j+k)+g == len(events)
    one,two,three = masks[1]+masks[2]+masks[4],masks[3]+masks[5]+masks[6],masks[7]-1
    assert (one,two,three) == (x+y+z-2*s+3*g,s-3*g,g-1)
    V,T,I,K,edge = row
    assert (I,T,edge) == (len(events),6*three,2*two)
    assert I == x+y+z-s+g
    assert K == I + T + edge == I + 2*s - 6
    assert V == (7 if x==y==z else 8)*g-6
    return factors


def main():
    if sys.version_info < (3,10) or not __debug__:
        raise SystemExit("Use Python 3.10+ with assertions enabled.")
    verify.check_integrity()
    for n,l in ((72,360),(48,240)):
        a,b = tokens(60),tokens(n)
        assert weight(a & b) == 12 and weight(a | b) == l
    assert weight(set()) == 1
    rows = verify.cube_checks()
    assert set(rows) == set(sec.paper_boxes())
    for d,row in rows.items():
        check(d,row)
    print("All 13840 ordered boxes: seven products, exit-time intersections and cube counts agree.")
    for d,target in [
        ((2,3,5),(2,3,5,1,1,1,1)),
        ((2,4,5),(1,2,5,2,1,1,1)),
        ((12,8,15),(1,2,5,4,1,3,1)),
        ((4,6,8),(1,3,2,1,1,2,2)),
    ]:
        assert check(d,rows[d]) == target
        print("XYZ / X Y Z XY YZ ZX XYZ / V T I closed edge", d,target,rows[d])
    dims = (8,12,15)
    assert verify.rational_intervals(dims) == (2,0)
    interior = closed = 0
    for corner in product(*map(range, dims)):
        low = max(Fraction(q,n) for q,n in zip(corner,dims))
        high = min(Fraction(q+1,n) for q,n in zip(corner,dims))
        interior += low < high
        closed += low <= high
    assert (interior,closed) == (28,38)
    tab = Path(__file__).with_name("lean_table.txt")
    lines = [tuple(map(int,x.split())) for x in tab.read_text().splitlines()]
    expected = list(product(range(1,9),repeat=3)) + sec.EXTRA
    assert [x[:3] for x in lines] == expected and len(set(expected))==519
    for line in lines:
        assert sec.sweep_box(line[:3]) == line[3:]
    print("1440 rational intervals checked. Lean table: all 519 expected inputs and all rows agree.")
    print("Finite checks only. No Lean invocation.")


if __name__ == "__main__":
    main()
