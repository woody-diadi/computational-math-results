#!/usr/bin/env python3
"""Verify all-parity formulas by exact grid-frontier enumeration."""
from math import comb, factorial
import sys

def formula(a, b):
    """Actual board dimensions; return (minimum, count), or None."""
    a, b = sorted((a, b))
    if a < 1:
        raise ValueError("Both dimensions must be positive")
    if a % 2 and b % 2:
        return None
    m = a // 2
    if a % 2:
        s = (b - a + 1) // 2
        e = m % 2
        return 2*m + s + e, factorial(m)**2 * (m+1)**(s+e)
    if m % 2 == 0:
        return a, factorial(m)**2
    return b, factorial(m-1)**2 * reciprocal_coefficients(m, b-a+2)[b-a+2]


def reciprocal_coefficients(m, maximum):
    """Coefficients of 1/B_m(t); B_m(t)=((1+t)(1-t*t)^m-1)/t."""
    c = [1]
    for j in range(1, maximum+1):
        c.append(sum((-1)**(ell+1) * comb(m, ell)
                     * ((c[j-2*ell+1] if j-2*ell+1 >= 0 else 0)
                        + (c[j-2*ell] if j-2*ell >= 0 else 0))
                     for ell in range(1, m+1)))
    return c


def transfer_values(m, maximum_k):
    """Original plateau matrix identity, valid algebraically for all m."""
    a = 2*m
    v = [1] * a
    for _ in range(maximum_k+1):
        h = [sum(v[j] for j in range(a)
                 if min(i, j) % 2 == 0 and max(i, j) % 2 == 1)
             for i in range(a)]
        yield sum(h)
        # Row-vector multiplication by C: h[k] + h[k+1].
        v = [h[k] + (h[k+1] if k+1 < a else 0) for k in range(a)]


def verify_generating_function(emit=False):
    """Compare the exact coefficient and original matrix values."""
    tested = 0
    if emit:
        print("m\tk\tcoefficient\ttransfer_matrix")
    for m in range(1, 16):
        c = reciprocal_coefficients(m, 62)
        for k, transfer in enumerate(transfer_values(m, 60)):
            if c[k+2] != transfer:
                raise ValueError((m, k, c[k+2], transfer))
            if emit:
                print(m, k, c[k+2], transfer, sep="\t")
            tested += 1
    assert tested == 915


def grid(width, height):
    """Process cells in row-major order; masks encode already occupied cells."""
    frontier = {0: (0, 1)}
    for cell in range(width * height):
        row, col = divmod(cell, width)
        edges = []
        if col + 1 < width:
            edges.append((1, 1))
        if row + 1 < height:
            edges.append((width, 1))
            if col + 1 < width:
                edges.append((width + 1, 0))
        next_frontier = {}
        for mask, (cost, count) in frontier.items():
            choices = [(mask >> 1, cost)] if mask & 1 else [
                ((mask | (1 << delta)) >> 1, cost + straight)
                for delta, straight in edges if not mask & (1 << delta)
            ]
            for dest, value in choices:
                old_cost, old_count = next_frontier.get(dest, (float("inf"), 0))
                if value < old_cost:
                    next_frontier[dest] = value, count
                elif value == old_cost:
                    next_frontier[dest] = value, old_count + count
        frontier = next_frontier
    return frontier.get(0)



def main():
    print("rows\tcolumns\tminimum_straight\tminimizers")
    tested = 0
    for a in range(1, 12):
        for b in range(a, 18):
            actual, expected = grid(a, b), formula(a, b)
            if actual != expected:
                raise ValueError((a, b, actual, expected))
            print(a, b, *(actual if actual is not None else ("impossible", 0)), sep="\t")
            tested += 1
    assert tested == 132
    verify_generating_function()

if __name__ == "__main__":
    if sys.argv[1:] == ["--generating-function"]:
        verify_generating_function(emit=True)
    elif not sys.argv[1:]:
        main()
    else:
        raise SystemExit("usage: verify.py [--generating-function]")

