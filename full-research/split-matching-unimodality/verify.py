"""Independent exact checks for maximal matchings of complete split graphs.
Run with Python 3.8+ using only the standard library.
"""
from math import comb, factorial


def direct_from_edges(b, c):
    """Enumerate every matching once, then test maximality on the actual graph."""
    n = b + c
    neighbours = [0] * n
    for x in range(n):
        for y in range(x + 1, n):
            if x >= b or y >= b:
                neighbours[x] |= 1 << y
                neighbours[y] |= 1 << x
    out = [0] * (n // 2 + 1)

    def visit(remaining, uncovered, size):
        if not remaining:
            if all(not (uncovered & (1 << x) and neighbours[x] & uncovered)
                   for x in range(n)):
                out[size] += 1
            return
        first = remaining & -remaining
        x = first.bit_length() - 1
        rest = remaining ^ first
        visit(rest, uncovered | first, size)
        partners = rest & neighbours[x]
        while partners:
            partner = partners & -partners
            partners ^= partner
            visit(rest ^ partner, uncovered, size + 1)

    visit((1 << n) - 1, 0, 0)
    return out


def by_vertex_recursion(b, c):
    """Sweep the labelled left vertices by the number of cross edges used."""
    cross = [1]
    for _ in range(b):
        nxt = [0] * (min(c, len(cross)) + 1)
        for j, ways in enumerate(cross):
            nxt[j] += ways
            if j < c:
                nxt[j+1] += (c-j) * ways
        cross = nxt
    # pair[q] counts perfect pairings if q is even and maximal pairings
    # with one uncovered clique vertex if q is odd.
    pair = [1] * (c + 1)
    for q in range(2, c + 1):
        pair[q] = (q if q % 2 else q-1) * pair[q-2]
    out = [0] * ((b+c)//2 + 1)
    for j, ways in enumerate(cross):
        q = c-j
        if q % 2 == 0 or j == b:
            out[j + q//2] += ways * pair[q]
    return out


def by_uncovered_set(b, c):
    """Closed-form coefficients, indexed from zero through floor((b+c)/2)."""
    out = []
    cf = factorial(c)
    for k in range((b+c)//2 + 1):
        u = b+c-2*k
        count = 0
        rem = c-(b-u)
        if u <= b and rem >= 0 and rem % 2 == 0:
            p = rem//2
            count += comb(b, u) * cf // (2**p * factorial(p))
        if u == 1 and c > b and (c-b-1) % 2 == 0:
            p = (c-b-1)//2
            count += cf // (2**p * factorial(p))
        out.append(count)
    return out


def main():
    checked = 0
    for b in range(11):
        for c in range(11-b):
            direct = direct_from_edges(b, c)
            assert direct == by_vertex_recursion(b, c) == by_uncovered_set(b, c)
            checked += 1
    print(f"Independent labelled-edge enumeration: {checked} part-size pairs, b+c <= 10.")

    b, c = 62, 227
    result = by_vertex_recursion(b, c)
    assert result == by_uncovered_set(b, c)
    scale, remainder = divmod(factorial(c), 2**85 * factorial(85))
    assert scale > 0 and remainder == 0
    triple = (6471002, 6429400, 6511680)
    assert result[142:145] == [scale*x for x in triple]
    assert result[142] > result[143] < result[144]
    print(f"Witness: all {len(result)} coefficients agree by both methods.")
    print(f"m[142:145] / F = {triple}; F = 227!/(2^85 * 85!) > 0.")

    for factor in (0, 1, 2, 10, 1000, 10**6):
        t = 200*(factor+1)
        b, h = t**3+5, t**5
        low = comb(b, 5)
        mid = comb(b, 3)*2*(h+3)
        high = (b+2*(h+1))*2*(h+2)*2*(h+3)
        assert mid > 0 and factor*mid < min(low, high)
    print("Six parameter substitutions agree with the universal Lean theorem.")


if __name__ == "__main__":
    main()
