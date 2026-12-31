"""Exact sample checks, using the recurrences rather than their closed forms."""

from fractions import Fraction as Q
from math import isqrt
from itertools import product


def require(ok):
    if not ok:
        raise AssertionError("sample check failed")


def reflect(x, y):
    return (x, -y) if x == 0 else (x, y)


def step(x, y):
    x, y = reflect(x, y)
    return x + y, y + 1


def back(x, y):
    return reflect(x - y + 1, y - 1)


def multiplier(a, y):
    return Q(1) if y in (-a, a) else (a - y) / (a + y)


def lift(a, x, y, z):
    if x == 0:
        y, z = -y, 1 - z
    return x + y, y + 1, multiplier(a, y) * z


def inverse(a, x, y, z):
    x, y = x - y + 1, y - 1
    z /= multiplier(a, y)
    return (x, -y, 1 - z) if x == 0 else (x, y, z)


def planar():
    p = (0, 0)
    visits = []
    for n in range(10001):
        k = isqrt(n)
        j = n - k*k
        x, y = p
        if not x:
            visits.append(n)
        if not j:
            require(p == (0, k))
        else:
            require(2*x == j*(j-1-2*k) and y == j-k)
        require(back(*step(*p)) == p and step(*back(*p)) == p)
        p = step(*p)
    require(visits == [k*k for k in range(101)])
    print("Plane, n = 0..10000:", len(visits), "visits. First ten:", visits[:10])


def lifted(a):
    for x, y, z in product(range(-3, 4), [0, -1, 1, a, -a], [Q(-2), Q(0), Q(1, 2)]):
        p = (x, y, z)
        require(inverse(a, *lift(a, *p)) == p and lift(a, *inverse(a, *p)) == p)
    p = (0, 0, Q(0))
    hits, samples = [], {}
    for n in range(10001):
        x, y, z = p
        k = isqrt(n - 1) if n else -1
        require((z == 0) == bool(k % 2))
        hits.append(z == 0)
        if a == Q(1, 2):
            require(z * ((2*y-1)**2 * (z*z-1) + 8*x) == 0)
        if z and -3 <= y <= 3:
            if (k - 2, y) in samples:
                r = multiplier(a, 1-k) * multiplier(a, -k)
                require(samples[k-2, y] * r == z)
            samples[k, y] = z
        p = lift(a, *p)
    print("a =", a, "zero hits through 10000:", sum(hits),
          "nonzero samples at |y| <= 3:", len(samples))
    return hits


def signatures():
    # r_a has one zero at a and one pole at -a. Combine by integer translates.
    rows = [Q(1, 3), Q(1, 5), Q(1, 2)]
    cols = [Q(1, 3), Q(1, 5), Q(4, 3), Q(1, 2), Q(-1, 3)]
    matrix = [[int((a-b) % 1 == 0) - int((-a-b) % 1 == 0) for a in cols] for b in rows]
    require(matrix == [[1, 0, 1, 0, -1], [0, 1, 0, 0, 0], [0, 0, 0, 0, 0]])
    print("Selected divisor rows:", matrix)


def periodic_samples(hits):
    # Optimise over every periodic set of each period, one residue at a time.
    n = len(hits)
    best = []
    for d in range(1, 10):
        counts = [hits[i::d] for i in range(d)]
        best.append(sum(min(sum(v), len(v)-sum(v)) for v in counts))
    print("Least mismatches over", n, "times for periods 1..9:", best)


def uniformity():
    def swapped(p):
        x, y = p
        if x == 0 and y in (0, 1):
            y = 1-y
        return x+1, 2*y

    for m in (0, 1, 2, 19, 1000):
        p = (-m, 0)
        for n in range(m+31):
            require(p == ((n-m, 0) if n <= m else (n-m, 2**(n-m))))
            p = swapped(p)
    print("Two-point modification: checked prefixes through length 1001.")


if __name__ == "__main__":
    planar()
    hits = lifted(Q(1, 3))
    require(hits == lifted(Q(1, 2)))
    signatures()
    periodic_samples(hits)
    uniformity()
