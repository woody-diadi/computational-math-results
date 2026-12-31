"""Exact position-space checks. Requires only Python 3.9+.
Coordinates are rational in the basis 1, sqrt(5), X, X*sqrt(5), Y, ...
with X^2 and Y^2 prescribed in Q(sqrt(5)). No Fourier transform is used.
"""
from fractions import Fraction as Q
from itertools import product

ZERO = (Q(0),) * 8
ONE = (Q(1),) + ZERO[1:]


def add(x, y):
    return tuple(a+b for a, b in zip(x, y))


def neg(x):
    return tuple(-a for a in x)


def lin(comps):
    return tuple(Q(comps.get(i, 0)) for i in range(8))


def base_mul(x, y):
    a, b = x
    c, d = y
    return a*c+5*b*d, a*d+b*c


def multiplier(c, xx, yy):
    """Sparse linear map for multiplication by c, including the three reduction rules."""
    entries = [[] for _ in range(8)]
    for i, coefficient in enumerate(c):
        if not coefficient:
            continue
        for j in range(8):
            term = (coefficient, Q(0))
            if i & j & 1:
                term = base_mul(term, (Q(5), Q(0)))
            if i & j & 2:
                term = base_mul(term, xx)
            if i & j & 4:
                term = base_mul(term, yy)
            s = i ^ j
            entries[s].append((j, term[0]))
            if term[1]:
                entries[s ^ 1].append((j, term[1] * (5 if s & 1 else 1)))

    def apply(v):
        if v == ZERO:
            return ZERO
        return tuple(sum((c*v[k] for k, c in row if c), Q(0)) for row in entries)
    return apply


def imaginary_coin(bias):
    """Diagonal entries X and -X, off-diagonal entries Y and -Y."""
    a, b = bias
    return ((-a, -b), (1-a, -b),
            (lin({2: 1}), lin({4: 1}), lin({4: -1}), lin({2: -1})))


def sporadic_coin():
    # a = 1/2 - sqrt(-15)/6 and |off diagonal| = 1/sqrt(3).
    return ((Q(-15), Q(0)), (Q(1,3), Q(0)),
            (lin({0: Q(1,2), 2: Q(-1,6)}), lin({4: 1}), lin({4: -1}),
             lin({0: Q(1,2), 2: Q(1,6)})))


def check(lens, p, q, coin, expected):
    points = list(product(*(range(n) for n in lens)))
    index = {x: i for i, x in enumerate(points)}
    pulls = [[index[tuple((u+v) % n for u,v,n in zip(x,d,lens))] for x in points]
             for d in (p,q)]
    xx, yy, entries = coin
    A, B, C, D = (multiplier(v, xx, yy) for v in entries)
    count = len(points)
    # Translation invariance reduces the full basis to its two spin columns at the origin.
    left = [ZERO] * count
    right = [ZERO] * count
    left[0] = ONE
    initial = ((tuple(left),tuple(right)),(tuple(right),tuple(left)))
    state = initial
    for t in range(1, expected+1):
        new = []
        for f, g in state:
            left = tuple(add(A(f[j]), B(g[j])) for j in pulls[0])
            right = tuple(add(C(f[j]), D(g[j])) for j in pulls[1])
            new.append((left, right))
        state = tuple(new)
        if state == initial:
            if t != expected:
                raise ValueError(f"First identity at {t}, expected {expected}")
            return t
    raise ValueError(f"No identity through {expected}")


def main():
    half = (Q(1,2), Q(0))
    third = (Q(1,3), Q(0))
    plus = (Q(1,2), Q(1,10))
    minus = (Q(1,2), Q(-1,10))
    cases = [(2,half,4), (3,third,12), (4,half,8), (5,minus,60),
             (5,plus,60), (6,third,12), (8,half,24), (10,minus,60), (10,plus,60)]
    for n, r, t in cases:
        period = check((n,), (1,), (-1,), imaginary_coin(r), t)
        print(f"C{n:02}  bias {r[0]} + ({r[1]}) sqrt(5)  first return {period}")
    for n in (3, 6):
        print(f"C{n:02}  golden trace triple  first return",
              check((n,), (1,), (-1,), sporadic_coin(), 30))
    print("Z/5 x Z/7, jumps (1,1) and (0,1), first return",
          check((5,7), (1,1), (0,1), imaginary_coin(minus), 420))


if __name__ == "__main__":
    main()
