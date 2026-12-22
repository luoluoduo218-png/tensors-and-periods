# /// script
# requires-python = ">=3.10"
# dependencies = []
# ///
"""Exact checks for Integral bond dimensions on a triangle."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd, log2


def require(test, name):
    if not test:
        raise ArithmeticError(name)


def coefficient(i, j, k, n, p):
    # A nonconstant coordinate sets at least one XOR bit.
    same = n - ((i ^ j) | (j ^ k)).bit_count()
    return p ** (2 * same)


def matching(x, y, n):
    return n - (x ^ y).bit_count()


def cuts_and_maps(n, p):
    d = 2**n
    row_gcd = [Counter() for _ in range(3)]
    used_columns = [set() for _ in range(3)]
    for i, j, k in product(range(d), repeat=3):
        expected = coefficient(i, j, k, n, p)
        out = ((i, j), (j, k), (k, i))
        for site, row in enumerate(out):
            col = out[:site] + out[site + 1 :]
            require(col not in used_columns[site], "overlapping flattening rows")
            used_columns[site].add(col)
            row_gcd[site][row] = gcd(row_gcd[site][row], expected)
        u, v, w = matching(i, j, n), matching(j, k, n), matching(k, i, n)
        require(
            Fraction(p**u, p**n) * p**v * p**w == expected, "rational diagonal maps"
        )
        require(u + v + w >= n and p ** (u + v + w - n) == expected, "agreement counts")
        # Modulo p, the nonzero subblocks follow subset inclusion.
        S, R = (d - 1) ^ (i ^ j), k ^ j
        require((expected % p != 0) == (S & R == S), "subset support")
    for rows in row_gcd:
        require(
            len(rows) == d * d and set(rows.values()) == {1}, "nonzero Smith factors"
        )


def contract(n, p, counters):
    """Contract the local maps for each of the two integer constructions."""
    d = 2**n
    result = Counter()
    for i, j, k in product(range(d), repeat=3):
        if counters:
            for u, v in product(range(n + 1), repeat=2):
                if u != matching(i, j, n) or v != matching(j, k, n):
                    continue
                exponent = u + v + matching(k, i, n) - n
                if exponent >= 0:
                    result[(i, j), (j, k), (k, i)] += p**exponent
        else:
            for extra in range(d):
                if i == extra:
                    result[(i, j), (j, k), (k, i)] += coefficient(extra, j, k, n, p)
    target = {
        ((i, j), (j, k), (k, i)): coefficient(i, j, k, n, p)
        for i, j, k in product(range(d), repeat=3)
    }
    require(result == target, "coefficientwise contraction")


def binary_rank(rows):
    pivots = {}
    for x in rows:
        while x:
            index = x.bit_length()
            if index not in pivots:
                pivots[index] = x
                break
            x ^= pivots[index]
    return len(pivots)


def count_minor(n):
    """Test the feasible count triples used in the restricted lower bound."""
    m = n // 3
    for a in range(m + 1):
        for b in range(a + 1):
            # Types in order: constant, only ij equal, only jk equal, only ki equal.
            t, x, y, z = a - b, a + b, m - a + b, n - m - a - b
            require(min(t, x, y, z) >= 0 and t + x + y + z == n, "infeasible counts")
            i, j, k = 0, ((1 << (y + z)) - 1) << x, ((1 << (x + y)) - 1)
            u, v, w = matching(i, j, n), matching(j, k, n), matching(k, i, n)
            require((u, v, w) == (2 * a, m, n - m - 2 * b), "count submatrix")
            require(
                coefficient(i, j, k, n, 2) % 2 == int(a == b), "unit upper triangular"
            )


def undo_at_c(columns):
    """Reshape the four columns of the inverse at C and sum ranks over j."""
    total = 0
    for j in range(2):
        rows = [0] * 4
        for i, k in product(range(2), repeat=2):
            if i == j == k:
                continue
            vector = columns[2 * k + i]
            for a in range(2):
                rows[2 * i + a] |= ((vector >> (2 * a)) & 3) << (2 * k)
        total += binary_rank(rows)
    return total


def main():
    for n in range(1, 6):
        for p in (2, 3):
            cuts_and_maps(n, p)
            if n <= 4:
                for counters in (False, True):
                    contract(n, p, counters)
    print("Cuts and maps through n=5. Both integer contractions through n=4.")
    for n in range(1, 101):
        count_minor(n)
    print("Count-only triangular minors checked through n=100.")
    histogram = Counter(
        undo_at_c(cols)
        for cols in product(range(1, 16), repeat=4)
        if binary_rank(cols) == 4
    )
    require(
        sum(histogram.values()) == 20160 and min(histogram) == 4, "binary lower bound"
    )
    print(
        "Basis changes in GL(4, F_2):",
        sum(histogram.values()),
        "rank histogram:",
        dict(sorted(histogram.items())),
    )
    for n in (1, 16, 256, 1024):
        print(
            f"n={n:4d}  Extra bits per copy on AB: 1 with two fixed bonds. "
            f"Two counters use {2 * log2(n + 1) / n:.6f} bits per copy."
        )


if __name__ == "__main__":
    main()
